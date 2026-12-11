import Logic.Heap.Ghost

/-!
# From `Semantics.stepStmt` to Iris's weakest precondition (`Logic.WP.Lift`)

`wp_lift_run` is the only place that unfolds Iris's `WP` for a running thread: it turns one
`Semantics.stepStmt`, under an arbitrary oracle and in an arbitrary state that satisfies the state
interpretation, into one step of the weakest precondition. Every rule of the logic is derived
from it (or from `wp_step_congr`, which transports a weakest precondition between two threads
whose next step is the same).

This is the lemma that changes when threads are added: a forking step then returns the new
thread, and the lemma asks for its weakest precondition as well.
-/

namespace Logic

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic.Soundness

local stepindex Nat

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
variable {prog : Program} {ext : ExtFn}

local bi (IProp GF)

/-- Without installed or running signal handlers, `step` is `stepStmt`. -/
theorem step_noSig {o : Oracle} {s : Stmt} {fr : Frame} {rest : List Frame}
    {g : GlobalAddrEnv} {m : Mem} {os : OSState} (h : NoSig os) :
    step prog ext o (.running s (fr :: rest) g m os) = stepStmt prog ext o s fr rest g m os := by
  have h1 : (o.sig.bind (deliverSignal prog o · s fr rest g m os)) = none := by
    cases hs : o.sig with
    | none => rfl
    | some n => simp [deliverSignal_noSig h]
  simp [step, h1, sigCtxOk_noSig h]

/-- **The lifting lemma.** One `stepStmt` under an arbitrary oracle `o`, in an arbitrary state
`σ` that satisfies the state interpretation. -/
theorem wp_lift_run (s : Stmt) (fr : Frame) (rest : List Frame) (Φ : CVal → IProp GF) :
    iprop(▷ (∀ (σ : CState prog) (o : Oracle), stInterp σ ==∗
        ∃ (e' : CExpr prog ext) (σ' : CState prog),
          ⌜ofRun σ (stepStmt prog ext o s fr rest σ.g σ.m σ.os) = (e', σ')⌝ ∗
          stInterp σ' ∗ WP e' {{ Φ }}))
    ⊢ WP (CExpr.run s (fr :: rest) : CExpr prog ext) {{ Φ }} := by
  iintro H
  iapply wp_lift_step (by rfl)
  iintro %σ %ns %obs %nt Hσ
  rw [stateInterp_eq]
  icases stInterp_noSig σ $$ Hσ with ⟨%hns, Hσ⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hcl
  isplitr
  · ipureintro; exact run_reducible _ _ _
  iintro !> %e₂ %σ₂ %efs %ob %obs' %hobs %hstep Hcred
  obtain ⟨rfl, rfl, s', fs', o, he, hof⟩ := primStep_iff.mp hstep
  cases he
  rw [step_noSig hns] at hof
  imod Hcl
  imod H $$ %σ %o Hσ with ⟨%e', %σ', %heq, Hσ', Hwp⟩
  imodintro
  cases (hof.symm.trans heq)
  rw [stateInterp_eq]
  iframe
  iapply BigSepL.bigSepL_nil; itrivial

/-- A step that neither inspects nor changes the state. -/
theorem wp_pure_step {s : Stmt} {fr : Frame} {rest : List Frame} {s' : Stmt} {fs' : List Frame}
    {Φ : CVal → IProp GF}
    (h : ∀ o g m os, stepStmt prog ext o s fr rest g m os = .running s' fs' g m os) :
    iprop(▷ WP (CExpr.run s' fs' : CExpr prog ext) {{ Φ }})
    ⊢ WP (CExpr.run s (fr :: rest) : CExpr prog ext) {{ Φ }} := by
  iintro H
  iapply wp_lift_run
  iintro !> %σ %o Hσ !>
  iexists (CExpr.run s' fs'), σ
  rw [h]
  iframe
  ipureintro; rfl

/-- Two threads whose next `stepStmt` coincides in every state have the same weakest
precondition. No step is taken, so no `▷` is removed. -/
theorem wp_step_congr {s1 s2 : Stmt} {fr1 fr2 : Frame} {rest1 rest2 : List Frame}
    {Φ : CVal → IProp GF}
    (h : ∀ o g m os, stepStmt prog ext o s1 fr1 rest1 g m os = stepStmt prog ext o s2 fr2 rest2 g m os) :
    iprop(WP (CExpr.run s2 (fr2 :: rest2) : CExpr prog ext) {{ Φ }})
    ⊢ WP (CExpr.run s1 (fr1 :: rest1) : CExpr prog ext) {{ Φ }} := by
  iintro H
  rw [wp_unfold.to_eq, wp_unfold.to_eq]
  unfold wp.pre
  have e1 : toVal (CExpr.run s1 (fr1 :: rest1) : CExpr prog ext) = none := rfl
  have e2 : toVal (CExpr.run s2 (fr2 :: rest2) : CExpr prog ext) = none := rfl
  simp only [e1, e2]
  iintro %σ %ns %obs %nt Hσ
  rw [stateInterp_eq]
  icases stInterp_noSig σ $$ Hσ with ⟨%hns, Hσ⟩
  imod H $$ %σ %ns %obs %nt Hσ with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro; exact run_reducible _ _ _
  iintro %e₂ %σ₂ %efs %ob %obs' %hobs %hstep
  have hstep' : PrimStep.primStep ((CExpr.run s2 (fr2 :: rest2) : CExpr prog ext), σ) ob (e₂, σ₂, efs) := by
    obtain ⟨rfl, rfl, s', fs', o, he, hof⟩ := primStep_iff.mp hstep
    cases he
    rw [step_noSig hns, h, ← step_noSig (prog := prog) (ext := ext) hns] at hof
    exact primStep_iff.mpr ⟨rfl, rfl, _, _, o, rfl, hof⟩
  iapply H $$ %e₂ %σ₂ %efs %ob %obs' %hobs %hstep'

/-- Zero-step introduction of a read-only string literal `bs ∈ Core.collectProgStrs prog` into
the proof context as `ownFrag (Heaplet.ofRoStr b bs)` for some block `b`. -/
theorem wp_intro_roStr {s : Stmt} {fr : Frame} {rest : List Frame} {Φ : CVal → IProp GF}
    (bs : List UInt8) (hbs : bs ∈ Core.collectProgStrs prog) :
    iprop(∀ b : Nat, ownFrag (Heaplet.ofRoStr b bs) -∗
      WP (CExpr.run s (fr :: rest) : CExpr prog ext) {{ Φ }})
    ⊢ WP (CExpr.run s (fr :: rest) : CExpr prog ext) {{ Φ }} := by
  iintro H
  rw [wp_unfold.to_eq]
  unfold wp.pre
  have e0 : toVal (CExpr.run s (fr :: rest) : CExpr prog ext) = none := rfl
  simp only [e0]
  iintro %σ %ns %obs %nt Hσ
  rw [stateInterp_eq]
  imod stInterp_alloc_roStr bs hbs σ $$ Hσ with ⟨%b, Hro, Hσ⟩
  ispecialize H $$ %b Hro
  rw [← stateInterp_eq (GF := GF) σ ns obs nt]
  iapply H $$ %σ %ns %obs %nt Hσ

/-- Zero-step introduction of a read-only `const` global array `g ∈ prog.globals` into the proof
context as `ownFrag (ofRoGlobalMeta g.sym b bm)` for some block `b` and metadata `bm`. -/
theorem wp_intro_roGlobal {s : Stmt} {fr : Frame} {rest : List Frame} {Φ : CVal → IProp GF}
    {g : GlobalDef} {ubs : List UInt8}
    (hg : g ∈ prog.globals) (hgc : g.isConst = true) (hgtc : g.ty.isConst = false)
    (hubs : evalPureConstBytes prog.tags g = some ubs) :
    iprop(∀ (b : BlockId) (bm : BlockMeta),
      ⌜bm.size = max 1 (sizeofTy prog.tags g.ty) ∧ bm.perm = .ro⌝ -∗
      ownFrag (ofRoGlobalMeta g.sym b bm) -∗
      WP (CExpr.run s (fr :: rest) : CExpr prog ext) {{ Φ }})
    ⊢ WP (CExpr.run s (fr :: rest) : CExpr prog ext) {{ Φ }} := by
  iintro H
  rw [wp_unfold.to_eq]
  unfold wp.pre
  have e0 : toVal (CExpr.run s (fr :: rest) : CExpr prog ext) = none := rfl
  simp only [e0]
  iintro %σ %ns %obs %nt Hσ
  rw [stateInterp_eq]
  imod stInterp_alloc_roGlobal hg hgc hgtc hubs σ $$ Hσ with ⟨%b, %bm, %hbm, Hro, Hσ⟩
  ispecialize H $$ %b %bm %hbm Hro
  rw [← stateInterp_eq (GF := GF) σ ns obs nt]
  iapply H $$ %σ %ns %obs %nt Hσ

/-- Zero-step introduction of any read-only `const` global table `g ∈ prog.globals` with pure
`MemByte` initializer `mbs` (including `fnPtr` vtables) as `ownFrag (ofRoGlobalMeta g.sym b bm)`. -/
theorem wp_intro_roMemGlobal {s : Stmt} {fr : Frame} {rest : List Frame} {Φ : CVal → IProp GF}
    {g : GlobalDef} {mbs : List MemByte}
    (hg : g ∈ prog.globals) (hgc : g.isConst = true) (hgtc : g.ty.isConst = false)
    (hmbs : evalPureConstMemBytes prog.tags g = some mbs) :
    iprop(∀ (b : BlockId) (bm : BlockMeta),
      ⌜bm.size = max 1 (sizeofTy prog.tags g.ty) ∧ bm.perm = .ro⌝ -∗
      ownFrag (ofRoGlobalMeta g.sym b bm) -∗
      WP (CExpr.run s (fr :: rest) : CExpr prog ext) {{ Φ }})
    ⊢ WP (CExpr.run s (fr :: rest) : CExpr prog ext) {{ Φ }} := by
  iintro H
  rw [wp_unfold.to_eq]
  unfold wp.pre
  have e0 : toVal (CExpr.run s (fr :: rest) : CExpr prog ext) = none := rfl
  simp only [e0]
  iintro %σ %ns %obs %nt Hσ
  rw [stateInterp_eq]
  imod stInterp_alloc_roMemGlobal hg hgc hgtc hmbs σ $$ Hσ with ⟨%b, %bm, %hbm, Hro, Hσ⟩
  ispecialize H $$ %b %bm %hbm Hro
  rw [← stateInterp_eq (GF := GF) σ ns obs nt]
  iapply H $$ %σ %ns %obs %nt Hσ

/-! ## Facts the proof's resources establish about the state

A rule that only inspects the state — evaluating an expression, reading memory — must not consume
the resources that justify the inspection. Such a premise is stated as `Reads φ` on the left of a
non-separating conjunction: the same resources prove the fact and the rest of the rule. -/

/-- `φ` holds of every state that satisfies the state interpretation together with the resources
proving `Reads φ`. -/
def Reads {prog : Program} (φ : CState prog → Prop) : IProp GF :=
  iprop(∀ σ : CState prog, stInterp σ -∗ ⌜φ σ⌝)

theorem reads_pure {φ : CState prog → Prop} (h : ∀ σ, φ σ) : ⊢ Reads (GF := GF) φ := by
  unfold Reads
  iintro %σ _
  ipureintro; exact h σ

theorem reads_mono {φ ψ : CState prog → Prop} (h : ∀ σ, φ σ → ψ σ) :
    Reads (GF := GF) φ ⊢ Reads ψ := by
  unfold Reads
  iintro H %σ Hσ
  icases H $$ %σ Hσ with %hφ
  ipureintro; exact h σ hφ

private theorem reads_elim {φ : CState prog → Prop} (σ : CState prog) :
    iprop(Reads (GF := GF) φ ∗ stInterp σ) ⊢ iprop(⌜φ σ⌝) := by
  unfold Reads
  iintro ⟨H, Hσ⟩
  iapply H $$ Hσ

theorem reads_and {φ ψ : CState prog → Prop} :
    iprop(Reads (GF := GF) φ ∧ Reads ψ) ⊢ Reads (fun σ => φ σ ∧ ψ σ) := by
  conv => rhs; unfold Reads
  refine forall_intro fun σ => wand_intro ?_
  refine pure_elim (φ σ) ((sep_mono_left and_elim_l).trans (reads_elim σ)) fun h1 => ?_
  refine pure_elim (ψ σ) ((sep_mono_left and_elim_r).trans (reads_elim σ)) fun h2 => ?_
  exact pure_intro ⟨h1, h2⟩

/-- A fact that follows from an owned assertion holding in the state. -/
theorem reads_lift {P : Heaplet → Prop} {φ : CState prog → Prop}
    (h : ∀ σ hh F, P hh → Opened (CGS.errnoBlk (GF := GF)) σ hh F → φ σ) : lift (GF := GF) P ⊢ Reads φ := by
  unfold Reads lift
  iintro ⟨%hh, %hP, Hf⟩ %σ Hσ
  icases stInterp_open σ hh $$ [$Hσ $Hf] with ⟨%F, %hop, -⟩
  ipureintro; exact h σ hh F hP hop

/-- Use a `Reads` conjunct in a state, keeping the other conjunct. -/
theorem stInterp_read {φ : CState prog → Prop} {B : IProp GF} (σ : CState prog) :
    iprop((Reads φ ∧ B) ∗ stInterp σ) ⊢ iprop(⌜φ σ⌝ ∗ B ∗ stInterp σ) := by
  refine pure_elim (φ σ) ((sep_mono_left and_elim_l).trans (reads_elim σ)) (fun h => ?_)
  refine (sep_mono_left and_elim_r).trans ?_
  iintro ⟨HB, Hσ⟩
  iframe
  ipureintro; exact h

private theorem later_read {A X Y : IProp GF} :
    iprop(A ∧ (X ∗ ▷ Y)) ⊢ iprop(▷ (A ∧ (X ∗ Y))) :=
  (and_mono later_intro ((sep_mono_left later_intro).trans later_sep.mpr)).trans later_and.mpr

/-! ## Steps that use the state

Every rule of the logic that inspects or changes the state is an instance of one of the four
lemmas below, applied to a fact about `stepStmt` that is stated over `Heaplet.Holds`. -/

/-- **A step that reads the state.** Under the fact `φ` the step leads to a thread satisfying
`Post` and leaves the state unchanged. -/
theorem wp_step_read {s : Stmt} {fr : Frame} {rest : List Frame} {Φ : CVal → IProp GF}
    (φ : CState prog → Prop) (Post : CExpr prog ext → Prop)
    (hstep : ∀ (o : Oracle) (σ : CState prog), φ σ → ∃ e' : CExpr prog ext,
      ofRun σ (stepStmt prog ext o s fr rest σ.g σ.m σ.os) = (e', σ) ∧ Post e') :
    iprop(Reads φ ∧ ▷ (∀ e' : CExpr prog ext, ⌜Post e'⌝ -∗ WP e' {{ Φ }}))
    ⊢ WP (CExpr.run s (fr :: rest) : CExpr prog ext) {{ Φ }} := by
  iintro H
  iapply wp_lift_run
  icases (and_mono_left later_intro).trans later_and.mpr $$ H with H
  iintro !> %σ %o Hσ
  icases stInterp_read (GF := GF) (φ := φ)
    (B := iprop(∀ e' : CExpr prog ext, ⌜Post e'⌝ -∗ WP e' {{ Φ }})) σ $$ [$H $Hσ]
    with ⟨%hφ, HB, Hσ⟩
  obtain ⟨e', heq, hpost⟩ := hstep o σ hφ
  imodintro
  iexists e', σ
  iframe
  isplitr
  · ipureintro; exact heq
  · iapply HB $$ %e' %hpost

/-- **A step justified by an owned fragment.** In every state that satisfies `φ` and in which the
fragment `h` holds with a frame `F`, the step leads to a state in which some `h'` holds with the
same frame. -/
theorem wp_step_frag {s : Stmt} {fr : Frame} {rest : List Frame} {Φ : CVal → IProp GF}
    (φ : CState prog → Prop) (P : Heaplet → Prop) (Post : CExpr prog ext → Heaplet → Prop)
    (hstep : ∀ (o : Oracle) (σ : CState prog) (h F : Heaplet), φ σ → P h →
      Opened (CGS.errnoBlk (GF := GF)) σ h F →
      ∃ (e' : CExpr prog ext) (σ' : CState prog) (h' : Heaplet),
        ofRun σ (stepStmt prog ext o s fr rest σ.g σ.m σ.os) = (e', σ') ∧
        Opened (CGS.errnoBlk (GF := GF)) σ' h' F ∧ σ.m.stackDepth ≤ σ'.m.stackDepth ∧ Post e' h') :
    iprop(Reads φ ∧ (lift P ∗
      ▷ (∀ (e' : CExpr prog ext) (h' : Heaplet), ⌜Post e' h'⌝ -∗ ownFrag h' -∗ WP e' {{ Φ }})))
    ⊢ WP (CExpr.run s (fr :: rest) : CExpr prog ext) {{ Φ }} := by
  iintro H
  iapply wp_lift_run
  unfold lift
  icases later_read $$ H with H
  iintro !> %σ %o Hσ
  icases stInterp_read (GF := GF) (φ := φ)
    (B := iprop((∃ h : Heaplet, ⌜P h⌝ ∗ ownFrag h) ∗
      (∀ (e' : CExpr prog ext) (h' : Heaplet), ⌜Post e' h'⌝ -∗ ownFrag h' -∗ WP e' {{ Φ }})))
    σ $$ [$H $Hσ] with ⟨%hφ, ⟨⟨%h, %hP, Hf⟩, H⟩, Hσ⟩
  icases stInterp_open σ h $$ [$Hσ $Hf] with ⟨%F, %hop, Hupd⟩
  obtain ⟨e', σ', h', heq, hop', hsd, hpost⟩ := hstep o σ h F hφ hP hop
  imod Hupd $$ %σ' %h' %⟨hop', hsd⟩ with ⟨Hσ', Hf'⟩
  imodintro
  iexists e', σ'
  iframe
  isplitr
  · ipureintro; exact heq
  · iapply H $$ %e' %h' %hpost Hf'

/-- **A step that pushes a frame**: as `wp_step_frag`; the stack grows and the proof receives a
`frameTok`. -/
theorem wp_step_push {s : Stmt} {fr : Frame} {rest : List Frame} {Φ : CVal → IProp GF}
    (φ : CState prog → Prop) (P : Heaplet → Prop) (Post : CExpr prog ext → Heaplet → Prop)
    (hstep : ∀ (o : Oracle) (σ : CState prog) (h F : Heaplet), φ σ → P h →
      Opened (CGS.errnoBlk (GF := GF)) σ h F →
      ∃ (e' : CExpr prog ext) (σ' : CState prog) (h' : Heaplet),
        ofRun σ (stepStmt prog ext o s fr rest σ.g σ.m σ.os) = (e', σ') ∧
        Opened (CGS.errnoBlk (GF := GF)) σ' h' F ∧ σ.m.stackDepth + 1 ≤ σ'.m.stackDepth ∧ Post e' h') :
    iprop(Reads φ ∧ (lift P ∗
      ▷ (∀ (e' : CExpr prog ext) (h' : Heaplet),
        ⌜Post e' h'⌝ -∗ ownFrag h' -∗ frameTok -∗ WP e' {{ Φ }})))
    ⊢ WP (CExpr.run s (fr :: rest) : CExpr prog ext) {{ Φ }} := by
  iintro H
  iapply wp_lift_run
  unfold lift
  icases later_read $$ H with H
  iintro !> %σ %o Hσ
  icases stInterp_read (GF := GF) (φ := φ)
    (B := iprop((∃ h : Heaplet, ⌜P h⌝ ∗ ownFrag h) ∗
      (∀ (e' : CExpr prog ext) (h' : Heaplet),
        ⌜Post e' h'⌝ -∗ ownFrag h' -∗ frameTok -∗ WP e' {{ Φ }})))
    σ $$ [$H $Hσ] with ⟨%hφ, ⟨⟨%h, %hP, Hf⟩, H⟩, Hσ⟩
  icases stInterp_push σ h $$ [$Hσ $Hf] with ⟨%F, %hop, Hupd⟩
  obtain ⟨e', σ', h', heq, hop', hsd, hpost⟩ := hstep o σ h F hφ hP hop
  imod Hupd $$ %σ' %h' %⟨hop', hsd⟩ with ⟨Hσ', Hf', Ht⟩
  imodintro
  iexists e', σ'
  iframe
  isplitr
  · ipureintro; exact heq
  · iapply H $$ %e' %h' %hpost Hf' Ht

/-- **A step that pops a frame**: `frameTok` is consumed, and the step may rely on a positive
stack depth. -/
theorem wp_step_pop {s : Stmt} {fr : Frame} {rest : List Frame} {Φ : CVal → IProp GF}
    (φ : CState prog → Prop) (P : Heaplet → Prop) (Post : CExpr prog ext → Heaplet → Prop)
    (hstep : ∀ (o : Oracle) (σ : CState prog) (h F : Heaplet), φ σ → P h →
      Opened (CGS.errnoBlk (GF := GF)) σ h F →
      0 < σ.m.stackDepth →
      ∃ (e' : CExpr prog ext) (σ' : CState prog) (h' : Heaplet),
        ofRun σ (stepStmt prog ext o s fr rest σ.g σ.m σ.os) = (e', σ') ∧
        Opened (CGS.errnoBlk (GF := GF)) σ' h' F ∧ σ.m.stackDepth ≤ σ'.m.stackDepth + 1 ∧ Post e' h') :
    iprop(Reads φ ∧ ((lift P ∗ frameTok) ∗
      ▷ (∀ (e' : CExpr prog ext) (h' : Heaplet), ⌜Post e' h'⌝ -∗ ownFrag h' -∗ WP e' {{ Φ }})))
    ⊢ WP (CExpr.run s (fr :: rest) : CExpr prog ext) {{ Φ }} := by
  iintro H
  iapply wp_lift_run
  unfold lift
  icases later_read $$ H with H
  iintro !> %σ %o Hσ
  icases stInterp_read (GF := GF) (φ := φ)
    (B := iprop(((∃ h : Heaplet, ⌜P h⌝ ∗ ownFrag h) ∗ frameTok) ∗
      (∀ (e' : CExpr prog ext) (h' : Heaplet), ⌜Post e' h'⌝ -∗ ownFrag h' -∗ WP e' {{ Φ }})))
    σ $$ [$H $Hσ] with ⟨%hφ, ⟨⟨⟨%h, %hP, Hf⟩, Ht⟩, H⟩, Hσ⟩
  icases stInterp_pop σ h $$ [$Hσ $Hf $Ht] with ⟨%F, %hop, Hupd⟩
  obtain ⟨e', σ', h', heq, hop', hsd, hpost⟩ := hstep o σ h F hφ hP hop.1 hop.2
  imod Hupd $$ %σ' %h' %⟨hop', hsd⟩ with ⟨Hσ', Hf'⟩
  imodintro
  iexists e', σ'
  iframe
  isplitr
  · ipureintro; exact heq
  · iapply H $$ %e' %h' %hpost Hf'

end

end Logic

