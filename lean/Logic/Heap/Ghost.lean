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
-/

namespace Logic

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic.Soundness
open Logic.Interface (SepAlg)

local stepindex Nat

/-- The camera of C memory resources. -/
abbrev HeapR := Auth (PcmR Heaplet)
/-- `HeapR` as a (constant) camera functor. -/
abbrev HeapF : COFE.OFunctorPre := constOF HeapR

/-- Ghost state of the C logic: Iris's invariants and the heaplet camera under the name `γ`. -/
class CGS (hlc : outParam HasLC) (GF : BundledGFunctors) where
  [invGS : InvGS_gen hlc GF]
  [heapG : ElemG GF HeapF]
  γ : GName

attribute [reducible, instance] CGS.heapG
attribute [reducible, instance] CGS.invGS

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]

local bi (IProp GF)

/-- The heaplet of the whole memory. Owned by the state interpretation only. -/
def ownAuth (H : Heaplet) : IProp GF :=
  iOwn (F := HeapF) (CGS.γ (GF := GF)) (● (PcmR.ok H))

/-- Ownership of the heaplet fragment `h`. -/
def ownFrag (h : Heaplet) : IProp GF :=
  iOwn (F := HeapF) (CGS.γ (GF := GF)) (◯ (PcmR.ok h))

/-- State interpretation: some heaplet holds in the machine state, and no signal handler is
installed or running. -/
def stInterp (σ : CState) : IProp GF :=
  iprop(∃ H : Heaplet, ownAuth H ∗ ⌜Heaplet.Holds σ.g σ.m H ∧ NoSig σ.os⌝)

/-- An assertion of the first-order logic (`Heaplet → Prop`) as an Iris proposition. -/
def lift (P : Heaplet → Prop) : IProp GF :=
  iprop(∃ h : Heaplet, ⌜P h⌝ ∗ ownFrag h)

instance cStateInterp : StateInterp CState Unit GF where
  stateInterp σ _ _ _ := stInterp σ

@[reducible] instance cIris {prog : Program} {ext : ExtFn} : IrisGS_gen hlc (CExpr prog ext) GF where
  invGS := CGS.invGS
  numLatersPerStep _ := 0
  forkPost _ := iprop(True)
  stateInterp_mono σ ns obs nt := by
    iintro $

theorem stateInterp_eq (σ : CState) (ns : Nat) (obs : List Unit) (nt : Nat) :
    stateInterp (GF := GF) σ ns obs nt = stInterp σ := rfl

theorem stInterp_noSig (σ : CState) :
    stInterp (GF := GF) σ ⊢ iprop(⌜NoSig σ.os⌝ ∗ stInterp σ) := by
  unfold stInterp
  iintro ⟨%H, Ha, %h⟩
  isplitr
  · ipureintro; exact h.2
  · iexists H; iframe; ipureintro; exact h

/-! ## Fragments -/

theorem frag_ok_op {h1 h2 : Heaplet} (hc : Heaplet.compat h1 h2) :
    (◯ (PcmR.ok (Heaplet.op h1 h2)) : HeapR) = (◯ (PcmR.ok h1) : HeapR) • ◯ (PcmR.ok h2) := by
  rw [← Auth.frag_op]; congr 1
  exact (PcmR.mul_ok_of_compat (H := Heaplet) hc).symm

/-- A fragment that is a compatible composition splits, and two fragments merge. -/
theorem ownFrag_op {h1 h2 : Heaplet} (hc : Heaplet.compat h1 h2) :
    ownFrag (GF := GF) (Heaplet.op h1 h2) ⊣⊢ ownFrag h1 ∗ ownFrag h2 := by
  unfold ownFrag
  rw [frag_ok_op hc]
  exact iOwn_op

/-- Two owned fragments are compatible. -/
theorem ownFrag_combine (h1 h2 : Heaplet) :
    iprop(ownFrag (GF := GF) h1 ∗ ownFrag h2) ⊢
      iprop(⌜Heaplet.compat h1 h2⌝ ∗ ownFrag (Heaplet.op h1 h2)) := by
  unfold ownFrag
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

/-- The heaplet of the whole memory extends every owned fragment by a compatible frame. -/
theorem own_agree (H h : Heaplet) :
    iprop(ownAuth (GF := GF) H ∗ ownFrag h) ⊢
      iprop(⌜∃ F, Heaplet.compat h F ∧ H = Heaplet.op h F⌝ ∗ ownAuth H ∗ ownFrag h) := by
  unfold ownAuth ownFrag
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

/-- **Opening a fragment.** The owned fragment `h` has a frame `F` in the heaplet of the whole
memory, and any fragment `h'` compatible with `F` may take its place. `F` is the largest frame of
`h` (`Logic.sharedPart`), so a fact of the form
`compat h F → Holds g m (h • F) → ∃ h', compat h' F ∧ Holds g m' (h' • F)` — the shape in which
`Logic.Soundness` states every memory operation — becomes a ghost update without a
frame-preservation argument of its own. -/
theorem own_open (H h : Heaplet) :
    iprop(ownAuth (GF := GF) H ∗ ownFrag h) ⊢
      iprop(∃ F : Heaplet, ⌜Heaplet.compat h F ∧ H = Heaplet.op h F⌝ ∗
        (∀ h' : Heaplet, ⌜Heaplet.compat h' F⌝ -∗
          |==> (ownAuth (Heaplet.op h' F) ∗ ownFrag h'))) := by
  iintro ⟨Ha, Hf⟩
  icases own_agree H h $$ [$Ha $Hf] with ⟨%hF, Ha, Hf⟩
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
  unfold ownAuth ownFrag
  icombine Ha Hf as Hb
  imod iOwn_update (Auth.auth_update hupd) $$ Hb with Hb
  icases iOwn_op.mp $$ Hb with ⟨Ha, Hf⟩
  rw [show (◯ (PcmR.mul (PcmR.ok h') (PcmR.ok (sharedPart h))) : HeapR) =
    (◯ (PcmR.ok h') : HeapR) • ◯ (PcmR.ok (sharedPart h)) from Auth.frag_op]
  icases iOwn_op.mp $$ Hf with ⟨Hf, -⟩
  imodintro
  iframe

end

end Logic
