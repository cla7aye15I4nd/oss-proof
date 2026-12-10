import Logic.Notation
import Logic.Heap.PcmRA
import Logic.Heap.Frame
import Logic.Lang
import Logic.Soundness.MemSound
import Logic.Soundness.StepRel

/-!
# Ghost state of the C logic and its state interpretation (`Logic.Heap.Ghost`)

* The resource is `Auth (PcmR Heaplet)`: the heaplet monoid of `Logic.Soundness.HeapPCM` as an
  Iris camera. The authoritative element is the heaplet that describes the whole memory; a
  fragment is the part a proof owns.
* The state interpretation ties the authoritative heaplet to the machine state with the existing
  relation `Heaplet.Holds`, and keeps the signal state empty (`NoSig`): a proof starts in a fresh
  process image and the rules never install a handler.
* `lift P` reads any assertion of the first-order logic (`Heaplet → Prop`) as an Iris
  proposition: ownership of some fragment that satisfies `P`.
* **Frame tokens.** `Mem.popFrame` gives a unit of stack depth back only if the depth is positive,
  which no heaplet records. A second instance of the camera (name `γf`) counts the frames the
  proof has pushed: its authoritative element is bounded by `Mem.stackDepth`, a call mints
  `frameTok`, and a return consumes it to learn that the depth is positive.
* `stInterp_open`, `stInterp_push`, `stInterp_pop` are the three ways a rule uses the state
  interpretation: learn that the owned fragment holds with some frame, then re-establish it for
  the next state with any fragment compatible with the same frame.
-/

namespace Logic

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic.Soundness
open Logic.Interface (SepAlg)

local stepindex Nat

/-- The camera of C memory resources. -/
abbrev HeapR := Auth (PcmR Heaplet)
/-- `HeapR` as a (constant) camera functor. -/
abbrev HeapF : COFE.OFunctorPre := constOF HeapR

/-- Ghost state of the C logic: Iris's invariants and two instances of the heaplet camera, `γ` for
memory and `γf` for the frames of the call stack. -/
class CGS (hlc : outParam HasLC) (GF : BundledGFunctors) where
  [invGS : InvGS_gen hlc GF]
  [heapG : ElemG GF HeapF]
  γ : GName
  γf : GName

attribute [reducible, instance] CGS.heapG
attribute [reducible, instance] CGS.invGS

noncomputable section

section names

variable {GF : BundledGFunctors} [ElemG GF HeapF]

local bi (IProp GF)

/-- The authoritative heaplet under ghost name `γ`. -/
def authAt (γ : GName) (H : Heaplet) : IProp GF :=
  iOwn (F := HeapF) γ (● (PcmR.ok H))

/-- A heaplet fragment under ghost name `γ`. -/
def fragAt (γ : GName) (h : Heaplet) : IProp GF :=
  iOwn (F := HeapF) γ (◯ (PcmR.ok h))

private theorem frag_ok_op {h1 h2 : Heaplet} (hc : Heaplet.compat h1 h2) :
    (◯ (PcmR.ok (Heaplet.op h1 h2)) : HeapR) = (◯ (PcmR.ok h1) : HeapR) • ◯ (PcmR.ok h2) := by
  rw [← Auth.frag_op]; congr 1
  exact (PcmR.mul_ok_of_compat (H := Heaplet) hc).symm

/-- A fragment that is a compatible composition splits, and two such fragments merge. -/
theorem fragAt_op (γ : GName) {h1 h2 : Heaplet} (hc : Heaplet.compat h1 h2) :
    fragAt (GF := GF) γ (Heaplet.op h1 h2) ⊣⊢ fragAt γ h1 ∗ fragAt γ h2 := by
  unfold fragAt
  rw [frag_ok_op hc]
  exact iOwn_op

/-- Two owned fragments are compatible. -/
theorem fragAt_combine (γ : GName) (h1 h2 : Heaplet) :
    iprop(fragAt (GF := GF) γ h1 ∗ fragAt γ h2) ⊢
      iprop(⌜Heaplet.compat h1 h2⌝ ∗ fragAt γ (Heaplet.op h1 h2)) := by
  unfold fragAt
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %hv
  have hc : Heaplet.compat h1 h2 := by
    have hv' := Auth.frag_op_valid.mp hv
    obtain ⟨a, b, ha, hb, hc⟩ := PcmR.valid_mul_iff.mp hv'
    cases PcmR.ok_inj ha; cases PcmR.ok_inj hb; exact hc
  isplitr
  · ipureintro; exact hc
  · rw [frag_ok_op hc]
    iapply iOwn_op.mpr; iframe

/-- The authoritative heaplet extends every owned fragment by a compatible frame. -/
theorem at_agree (γ : GName) (H h : Heaplet) :
    iprop(authAt (GF := GF) γ H ∗ fragAt γ h) ⊢
      iprop(⌜∃ F, Heaplet.compat h F ∧ H = Heaplet.op h F⌝ ∗ authAt γ H ∗ fragAt γ h) := by
  unfold authAt fragAt
  iintro ⟨Ha, Hf⟩
  icombine Ha Hf gives %hv
  iframe
  ipureintro
  obtain ⟨⟨z, hz⟩, _⟩ := Auth.auth_both_valid_discrete.mp hv
  have hval : PcmR.IsValid (PcmR.mul (PcmR.ok h) z) := by
    have : PcmR.mul (PcmR.ok h) z = PcmR.ok H := hz.symm
    rw [this]; rfl
  obtain ⟨a, F, ha, rfl, hc⟩ := PcmR.valid_mul_iff.mp hval
  cases PcmR.ok_inj ha
  refine ⟨F, hc, ?_⟩
  have : PcmR.ok H = PcmR.mul (PcmR.ok h) (PcmR.ok F) := hz
  rw [PcmR.mul_ok_of_compat hc] at this
  exact PcmR.ok_inj this

/-- **Opening a fragment.** The owned fragment `h` has a frame `F` in the authoritative heaplet,
and any fragment `h'` compatible with `F` may take its place. `F` is the largest frame of `h`
(`Logic.sharedPart`), so a fact of the form
`compat h F → Holds g m (h • F) → ∃ h', compat h' F ∧ Holds g m' (h' • F)` — the shape in which
`Logic.Soundness` states every memory operation — becomes a ghost update without a
frame-preservation argument of its own. -/
theorem at_open (γ : GName) (H h : Heaplet) :
    iprop(authAt (GF := GF) γ H ∗ fragAt γ h) ⊢
      iprop(∃ F : Heaplet, ⌜Heaplet.compat h F ∧ H = Heaplet.op h F⌝ ∗
        (∀ h' : Heaplet, ⌜Heaplet.compat h' F⌝ -∗
          |==> (authAt γ (Heaplet.op h' F) ∗ fragAt γ h'))) := by
  iintro ⟨Ha, Hf⟩
  icases at_agree γ H h $$ [$Ha $Hf] with ⟨%hF, Ha, Hf⟩
  obtain ⟨F0, hc0, rfl⟩ := hF
  have hpF0 : Heaplet.compat (sharedPart h) F0 := sharedPart_compat hc0
  obtain ⟨hcF, heF⟩ := sharedPart_frame hc0
  iexists (Heaplet.op (sharedPart h) F0)
  isplitr
  · ipureintro; exact ⟨hcF, heF.symm⟩
  iintro %h' %hc'
  obtain ⟨hc'p, hc'pF0⟩ := PcmR.compat_assoc_rev (H := Heaplet) hpF0 hc'
  have hfp : ∀ c, Heaplet.compat h c → Heaplet.op h c = Heaplet.op h F0 →
      Heaplet.compat (Heaplet.op h' (sharedPart h)) c ∧
        Heaplet.op (Heaplet.op h' (sharedPart h)) c =
          Heaplet.op (Heaplet.op h' (sharedPart h)) F0 := by
    intro c hc he
    have hpc : Heaplet.compat (sharedPart h) c := sharedPart_compat hc
    have hpe := sharedPart_op_eq hc hc0 he
    have hc'c : Heaplet.compat h' (Heaplet.op (sharedPart h) c) := by rw [hpe]; exact hc'
    obtain ⟨_, h2⟩ := PcmR.compat_assoc_rev (H := Heaplet) hpc hc'c
    refine ⟨h2, ?_⟩
    rw [Heaplet.op_assoc _ _ _ hc'p h2, Heaplet.op_assoc _ _ _ hc'p hc'pF0, hpe]
  have hupd : ((PcmR.ok (Heaplet.op h F0), PcmR.ok h) : PcmR Heaplet × PcmR Heaplet) ~l~>
      (PcmR.ok (Heaplet.op h' (Heaplet.op (sharedPart h) F0)),
        PcmR.mul (PcmR.ok h') (PcmR.ok (sharedPart h))) := by
    rw [← Heaplet.op_assoc _ _ _ hc'p hc'pF0, PcmR.mul_ok_of_compat (H := Heaplet) hc'p]
    exact PcmR.local_update (H := Heaplet) hc'pF0 hfp
  unfold authAt fragAt
  icombine Ha Hf as Hb
  imod iOwn_update (Auth.auth_update hupd) $$ Hb with Hb
  icases iOwn_op.mp $$ Hb with ⟨Ha, Hf⟩
  rw [show (◯ (PcmR.mul (PcmR.ok h') (PcmR.ok (sharedPart h))) : HeapR) =
    (◯ (PcmR.ok h') : HeapR) • ◯ (PcmR.ok (sharedPart h)) from Auth.frag_op]
  icases iOwn_op.mp $$ Hf with ⟨Hf, -⟩
  imodintro
  iframe

/-- A fragment compatible with the whole authoritative heaplet can be added to it. -/
theorem at_alloc (γ : GName) (H h' : Heaplet) (hc : Heaplet.compat h' H) :
    authAt (GF := GF) γ H ⊢ iprop(|==> (authAt γ (Heaplet.op h' H) ∗ fragAt γ h')) := by
  have hupd : ((PcmR.ok H, UORA.unit) : PcmR Heaplet × PcmR Heaplet) ~l~>
      (PcmR.ok (Heaplet.op h' H), PcmR.ok h') := by
    have h0 := PcmR.local_update (H := Heaplet) (h := Heaplet.empty) (h' := h') (F := H) hc
      (fun c _ he => by
        have hcH : c = H := by
          rw [show SepAlg.op Heaplet.empty c = c from Heaplet.op_emp_left c,
            show SepAlg.op Heaplet.empty H = H from Heaplet.op_emp_left H] at he
          exact he
        subst hcH; exact ⟨hc, rfl⟩)
    rw [show SepAlg.op Heaplet.empty H = H from Heaplet.op_emp_left H] at h0
    exact h0
  unfold authAt fragAt
  iintro Ha
  imod iOwn_update (Auth.auth_update_alloc hupd) $$ Ha with Hb
  icases iOwn_op.mp $$ Hb with ⟨Ha, Hf⟩
  imodintro
  iframe

end names

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]

local bi (IProp GF)

/-- The heaplet of the whole memory. Owned by the state interpretation only. -/
def ownAuth (H : Heaplet) : IProp GF := authAt (CGS.γ (GF := GF)) H

/-- Ownership of the heaplet fragment `h`. -/
def ownFrag (h : Heaplet) : IProp GF := fragAt (CGS.γ (GF := GF)) h

/-- One frame of the call stack pushed by the proof: the right to pop it. -/
def frameTok : IProp GF := fragAt (CGS.γf (GF := GF)) (Heaplet.ofStackFuel 1)

/-- State interpretation: some heaplet holds in the machine state, no signal handler is
installed or running, the frames counted under `γf` are on the stack, and every string literal
of `prog` is live in `σ.m.strPool`. -/
def stInterp {prog : Program} (σ : CState prog) : IProp GF :=
  iprop(∃ H D : Heaplet, ownAuth H ∗ authAt (CGS.γf (GF := GF)) D ∗
    ⌜Heaplet.Holds σ.g σ.m H ∧ NoSig σ.os ∧ D.stackFuel ≤ σ.m.stackDepth ∧
      Eval.StaticInitOk prog σ.m⌝)

/-- An assertion of the first-order logic (`Heaplet → Prop`) as an Iris proposition. -/
def lift (P : Heaplet → Prop) : IProp GF :=
  iprop(∃ h : Heaplet, ⌜P h⌝ ∗ ownFrag h)

instance cStateInterp {prog : Program} : StateInterp (CState prog) Unit GF where
  stateInterp σ _ _ _ := stInterp σ

@[reducible] instance cIris {prog : Program} {ext : ExtFn} : IrisGS_gen hlc (CExpr prog ext) GF where
  invGS := CGS.invGS
  numLatersPerStep _ := 0
  forkPost _ := iprop(True)
  stateInterp_mono σ ns obs nt := by
    iintro $

theorem stateInterp_eq {prog : Program} (σ : CState prog) (ns : Nat) (obs : List Unit) (nt : Nat) :
    stateInterp (GF := GF) σ ns obs nt = stInterp σ := rfl

theorem stInterp_noSig {prog : Program} (σ : CState prog) :
    stInterp (GF := GF) σ ⊢ iprop(⌜NoSig σ.os⌝ ∗ stInterp σ) := by
  unfold stInterp
  iintro ⟨%H, %D, Ha, Hd, %h⟩
  isplitr
  · ipureintro; exact h.2.1
  · iexists H, D; iframe; ipureintro; exact h

/-- Mint ownership of a read-only string literal `bs ∈ Core.collectProgStrs prog` directly from
the state interpretation (via `StaticInitOk` and `Heaplet.holds_add_roStr`). -/
theorem stInterp_alloc_roStr {prog : Program} (bs : List UInt8)
    (hbs : bs ∈ Core.collectProgStrs prog) (σ : CState prog) :
    stInterp (GF := GF) σ ⊢
      iprop(|==> ∃ b : Nat, ownFrag (Heaplet.ofRoStr b bs) ∗ stInterp σ) := by
  unfold stInterp ownAuth ownFrag
  iintro ⟨%H, %D, Ha, Hd, %hσ⟩
  obtain ⟨b, hro⟩ := hσ.2.2.2 bs hbs
  obtain ⟨hc, hholds'⟩ := Heaplet.holds_add_roStr hσ.1 hro
  imod at_alloc _ H (Heaplet.ofRoStr b bs) hc $$ Ha with ⟨Ha, Hf⟩
  imodintro
  iexists b
  isplitl [Hf]; · iexact Hf
  iexists (Heaplet.op (Heaplet.ofRoStr b bs) H), D
  iframe; ipureintro; exact ⟨hholds', hσ.2.1, hσ.2.2.1, hσ.2.2.2⟩

/-! ## Fragments -/

/-- A fragment that is a compatible composition splits, and two fragments merge. -/
theorem ownFrag_op {h1 h2 : Heaplet} (hc : Heaplet.compat h1 h2) :
    ownFrag (GF := GF) (Heaplet.op h1 h2) ⊣⊢ ownFrag h1 ∗ ownFrag h2 :=
  fragAt_op _ hc

/-- Two owned fragments are compatible. -/
theorem ownFrag_combine (h1 h2 : Heaplet) :
    iprop(ownFrag (GF := GF) h1 ∗ ownFrag h2) ⊢
      iprop(⌜Heaplet.compat h1 h2⌝ ∗ ownFrag (Heaplet.op h1 h2)) :=
  fragAt_combine _ h1 h2

/-- `lift` commutes with separating conjunction. -/
theorem lift_sep (P Q : Heaplet → Prop) :
    lift (GF := GF) (@Logic.Interface.IProp.sep Heaplet _ P Q) ⊣⊢ lift P ∗ lift Q := by
  unfold lift
  constructor
  · iintro ⟨%h, %hp, Hh⟩
    obtain ⟨h1, h2, hc, rfl, hP, hQ⟩ := hp
    icases (ownFrag_op hc).mp $$ Hh with ⟨H1, H2⟩
    isplitl [H1]
    · iexists h1; iframe; ipureintro; exact hP
    · iexists h2; iframe; ipureintro; exact hQ
  · iintro ⟨⟨%h1, %hP, H1⟩, ⟨%h2, %hQ, H2⟩⟩
    icases ownFrag_combine h1 h2 $$ [$H1 $H2] with ⟨%hc, H⟩
    iexists (Heaplet.op h1 h2)
    iframe
    ipureintro; exact ⟨h1, h2, hc, rfl, hP, hQ⟩

/-- `lift` is monotone in the assertion. -/
theorem lift_mono {P Q : Heaplet → Prop} (h : ∀ x, P x → Q x) :
    lift (GF := GF) P ⊢ lift Q := by
  unfold lift
  iintro ⟨%x, %hp, Hx⟩
  iexists x; iframe; ipureintro; exact h x hp

/-- A fact that follows from the assertion in every heap fragment. -/
theorem lift_pure {P : Heaplet → Prop} {φ : Prop} (h : ∀ x, P x → φ) :
    lift (GF := GF) P ⊢ iprop(⌜φ⌝) := by
  unfold lift
  iintro ⟨%x, %hp, -⟩
  ipureintro; exact h x hp

/-! ## Using the state interpretation -/

/-- What a rule learns about the state `σ` from the owned fragment `h` and its frame `F`. -/
def Opened {prog : Program} (σ : CState prog) (h F : Heaplet) : Prop :=
  Heaplet.compat h F ∧ Heaplet.Holds σ.g σ.m (Heaplet.op h F) ∧ NoSig σ.os ∧
    Eval.StaticInitOk prog σ.m

/-- **A step at constant stack depth.** The fragment `h` holds in `σ` with a frame `F`; the state
interpretation is re-established for any `σ'` and `h'` that hold with the same frame. -/
theorem stInterp_open {prog : Program} (σ : CState prog) (h : Heaplet) :
    iprop(stInterp (GF := GF) σ ∗ ownFrag h) ⊢
      iprop(∃ F : Heaplet, ⌜Opened σ h F⌝ ∗
        (∀ (σ' : CState prog) (h' : Heaplet),
          ⌜Opened σ' h' F ∧ σ.m.stackDepth ≤ σ'.m.stackDepth⌝ -∗
          |==> (stInterp σ' ∗ ownFrag h'))) := by
  unfold stInterp ownAuth ownFrag
  iintro ⟨⟨%H, %D, Ha, Hd, %hσ⟩, Hf⟩
  icases at_open _ H h $$ [$Ha $Hf] with ⟨%F, %hF, Hupd⟩
  obtain ⟨hc, rfl⟩ := hF
  iexists F
  isplitr
  · ipureintro; exact ⟨hc, hσ.1, hσ.2.1, hσ.2.2.2⟩
  iintro %σ' %h' %hσ'
  imod Hupd $$ %h' %hσ'.1.1 with ⟨Ha, Hf⟩
  imodintro
  iframe
  ipureintro; exact ⟨hσ'.1.2.1, hσ'.1.2.2.1, Nat.le_trans hσ.2.2.1 hσ'.2, hσ'.1.2.2.2⟩

/-- **A step that pushes a frame**: as `stInterp_open`, and a `frameTok` is minted. -/
theorem stInterp_push {prog : Program} (σ : CState prog) (h : Heaplet) :
    iprop(stInterp (GF := GF) σ ∗ ownFrag h) ⊢
      iprop(∃ F : Heaplet, ⌜Opened σ h F⌝ ∗
        (∀ (σ' : CState prog) (h' : Heaplet),
          ⌜Opened σ' h' F ∧ σ.m.stackDepth + 1 ≤ σ'.m.stackDepth⌝ -∗
          |==> (stInterp σ' ∗ ownFrag h' ∗ frameTok))) := by
  unfold stInterp ownAuth ownFrag frameTok
  iintro ⟨⟨%H, %D, Ha, Hd, %hσ⟩, Hf⟩
  icases at_open _ H h $$ [$Ha $Hf] with ⟨%F, %hF, Hupd⟩
  obtain ⟨hc, rfl⟩ := hF
  iexists F
  isplitr
  · ipureintro; exact ⟨hc, hσ.1, hσ.2.1, hσ.2.2.2⟩
  iintro %σ' %h' %hσ'
  imod Hupd $$ %h' %hσ'.1.1 with ⟨Ha, Hf⟩
  imod at_alloc _ D (Heaplet.ofStackFuel 1) (compat_ofStackFuel_left 1 D) $$ Hd with ⟨Hd, Ht⟩
  imodintro
  iframe
  ipureintro
  refine ⟨hσ'.1.2.1, hσ'.1.2.2.1, ?_, hσ'.1.2.2.2⟩
  have h1 := hσ.2.2.1
  have h2 := hσ'.2
  simp only [Heaplet.op, Heaplet.ofStackFuel, Heaplet.empty]
  omega

/-- **A step that pops a frame**: `frameTok` shows that the stack depth is positive, and is
consumed. -/
theorem stInterp_pop {prog : Program} (σ : CState prog) (h : Heaplet) :
    iprop(stInterp (GF := GF) σ ∗ ownFrag h ∗ frameTok) ⊢
      iprop(∃ F : Heaplet, ⌜Opened σ h F ∧ 0 < σ.m.stackDepth⌝ ∗
        (∀ (σ' : CState prog) (h' : Heaplet),
          ⌜Opened σ' h' F ∧ σ.m.stackDepth ≤ σ'.m.stackDepth + 1⌝ -∗
          |==> (stInterp σ' ∗ ownFrag h'))) := by
  unfold stInterp ownAuth ownFrag frameTok
  iintro ⟨⟨%H, %D, Ha, Hd, %hσ⟩, Hf, Ht⟩
  icases at_open _ H h $$ [$Ha $Hf] with ⟨%F, %hF, Hupd⟩
  obtain ⟨hc, rfl⟩ := hF
  icases at_open _ D (Heaplet.ofStackFuel 1) $$ [$Hd $Ht] with ⟨%E, %hE, Hdupd⟩
  obtain ⟨_, rfl⟩ := hE
  have hD : (Heaplet.op (Heaplet.ofStackFuel 1) E).stackFuel = 1 + E.stackFuel := by
    simp only [Heaplet.op, Heaplet.ofStackFuel, Heaplet.empty]
  have hpos := hσ.2.2.1
  rw [hD] at hpos
  iexists F
  isplitr
  · ipureintro; exact ⟨⟨hc, hσ.1, hσ.2.1, hσ.2.2.2⟩, by omega⟩
  iintro %σ' %h' %hσ'
  imod Hupd $$ %h' %hσ'.1.1 with ⟨Ha, Hf⟩
  imod Hdupd $$ %Heaplet.empty %(Heaplet.compat_emp_left E) with ⟨Hd, -⟩
  imodintro
  iframe
  ipureintro
  refine ⟨hσ'.1.2.1, hσ'.1.2.2.1, ?_, hσ'.1.2.2.2⟩
  have h2 := hσ'.2
  rw [Heaplet.op_emp_left]
  omega

end

end Logic
