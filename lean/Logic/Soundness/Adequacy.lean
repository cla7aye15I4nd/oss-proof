import Semantics
import Spec.ContractSafety
import Logic.Interface

/-!
# Soundness Bridge & Adequacy (`Logic.Soundness.Adequacy`)

THE ONLY layer permitted to import both `Semantics/` and `Logic.Interface/`.
Instantiates `CProgramLogic` against `Semantics.Step` and proves `adequacy`:
any upper proof establishing `AllContractsHold (c99Logic pol ext) tus`
(proved strictly against the opaque `Logic.Interface`) implies concrete
`Spec.ContractSafety tus pol ext`.

When `Semantics/` changes, ONLY `Logic/Soundness/` is re-proved.
-/

namespace Logic.Soundness

open Core Semantics Spec Logic.Interface

/-- Minimal separation algebra instance (Phase 0 base; expanded to full byte-granular
fractional PCM in Phase 2 without changing `Logic.Interface` or upper proofs). -/
instance unitSepAlg : SepAlg Unit where
  emp := ()
  compat _ _ := True
  op _ _ := ()
  compat_symm _ _ _ := trivial
  compat_emp_left _ := trivial
  op_emp_left _ := rfl
  op_comm _ _ _ := rfl
  compat_assoc _ _ _ _ _ := ⟨trivial, trivial⟩
  op_assoc _ _ _ _ _ := rfl

private theorem star_head_inv {α : Type} {R : α → α → Prop} {x z : α}
    (h : Star R x z) : x = z ∨ ∃ y, R x y ∧ Star R y z := by
  induction h with
  | refl => exact .inl rfl
  | tail _ hyz ih =>
    rcases ih with rfl | ⟨w, hxw, hwy⟩
    · exact .inr ⟨_, hyz, .refl _⟩
    · exact .inr ⟨w, hxw, .tail hwy hyz⟩

private theorem safe_of_step {prog : Program} {pol : SemPolicy} {ext : ExtHandler}
    {s : RunState} (hnub : ¬ s.isUB)
    (hnext : ∀ s', Step prog pol ext s s' → Safe prog pol ext s') :
    Safe prog pol ext s := by
  intro sEnd hstar
  rcases star_head_inv hstar with rfl | ⟨s', hstep, hrest⟩
  · exact hnub
  · exact hnext s' hstep sEnd hrest

private theorem safe_returned {prog : Program} {pol : SemPolicy} {ext : ExtHandler}
    {v : Val} {m : Mem} {os : OSState} :
    Safe prog pol ext (.returned v m os) := by
  refine safe_of_step Bool.false_ne_true ?_
  intro s' hstep
  cases hstep

/-- Concrete weakest precondition behind the opaque barrier. -/
private def c99WP (pol : SemPolicy) (ext : ExtHandler) (prog : Program)
    (fn : SymRef) (retTy : CTy) (s : Stmt)
    (Q : Assert Unit) (_R : AbsVal → IProp Unit) (env : String → Option AbsVal) : IProp Unit :=
  fun _ =>
    ∀ (fr : Frame) (globals : GlobalAddrEnv) (m : Mem) (os : OSState),
      fr.fnSym = fn →
      fr.retTy = retTy →
      (∀ fr' m' os', fr'.fnSym = fn → fr'.retTy = retTy → fr'.rest = fr.rest →
        Q env () → Safe prog pol ext (.running .skip [fr'] globals m' os')) →
      Safe prog pol ext (.running s [fr] globals m os)

/-- Concrete instance of the opaque `CProgramLogic` interface backed by `Semantics.Step`. -/
def c99Logic (pol : SemPolicy) (ext : ExtHandler) : CProgramLogic where
  Heap := Unit
  sepAlg := unitSepAlg
  wp := c99WP pol ext
  ContractHolds := fun prog c => ∀ globals, ContractCallSafe prog pol ext globals c
  wp_skip := by
    intro prog fn retTy Q R env h hQ fr globals m os hfn hret hcont
    exact hcont fr m os hfn hret rfl hQ
  wp_seq := by
    intro prog fn retTy s1 s2 Q R env h h1 fr globals m os hfn hret hcont
    refine safe_of_step Bool.false_ne_true ?_
    intro s' hstep
    cases hstep with
    | seq =>
      apply h1 { fr with rest := s2 :: fr.rest } globals m os hfn hret
      intro fr' m' os' hfn' hret' hrest' hwp2
      refine safe_of_step Bool.false_ne_true ?_
      intro s'' hstep2
      cases hstep2 with
      | skip hfr =>
        rw [hrest'] at hfr
        cases hfr
        exact hwp2 { fr' with rest := fr.rest } globals m' os' hfn' hret' hcont
  wp_conseq := by
    intro prog fn retTy s Q1 Q2 R1 R2 env hQ _ h hwp1 fr globals m os hfn hret hcont
    exact hwp1 fr globals m os hfn hret fun fr' m' os' hfn' hret' hrest' hq1 =>
      hcont fr' m' os' hfn' hret' hrest' (hQ env () hq1)
  wp_return_int := by
    intro prog fn k v Q R env hrange h hR fr globals m os hfn hret _
    refine safe_of_step Bool.false_ne_true ?_
    intro s' hstep
    cases hstep with
    | return_top_ok => exact safe_returned
    | return_top_ub hbad =>
      let bv := BitVec.ofInt k.bits v
      have he : Eval.evalExpr pol prog fr.locals fr.addrLocals globals m (.intLit k v) =
          some (.int k bv) := by
        simp only [Eval.evalExpr, Eval.ofIntExact, bv]
        cases hs : k.signed
        · rfl
        · simp [hrange]
      have hcast : Eval.evalCast fr.retTy (.int k bv) = some (.int k bv) := by
        rw [hret]
        simp only [Eval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, Eval.ofIntCast]
        cases hs : k.signed
        · simp [BitVec.ofInt_natCast, BitVec.ofNat_toNat]
        · simp [BitVec.ofInt_toInt]
      exact False.elim (hbad _ he hcast)
  contract_of_wp_trivial_post := by
    intro prog fn c hfind hret hparams hpost hwp globals
    refine ⟨fn, hfind, fun m os args hstack hlen _ => ?_⟩
    have hpush : m.pushFrame = some { m with stackDepth := m.stackDepth + 1 } := by
      simp [Mem.pushFrame, hstack]
    have hal : (args.length == fn.params.length) = true := by
      simp [hlen, hparams]
    let m' : Mem := { m with stackDepth := m.stackDepth + 1 }
    let fr : Frame := {
      fnSym := fn.sym
      retTy := fn.retTy
      locals := (fn.params.map (·.1)).zip args
      addrLocals := []
      stackBlks := []
      retDst? := none
      rest := []
    }
    refine ⟨.running fn.body [fr] globals m' os, ?_, ?_, ?_⟩
    · simp [entryState, hpush, hal, guard, Option.bind, pure, Pure.pure, m', fr]
    · apply hwp (fun _ => none) () rfl fr globals m' os rfl rfl
      intro fr' m'' os'' _ _ hrest' _
      refine safe_of_step Bool.false_ne_true ?_
      intro s' hstep
      cases hstep with
      | skip hnil => rw [hrest'] at hnil; cases hnil
    · intro rv m'' os'' _
      rw [hpost]
      trivial

/-- Adequacy Theorem: any project whose DSL contracts are verified strictly against
the opaque `Logic.Interface` satisfies concrete `Spec.ContractSafety`. -/
theorem adequacy (tus : List TranslationUnit) (pol : SemPolicy) (ext : ExtHandler)
    (h : AllContractsHold (c99Logic pol ext) tus) :
    ContractSafety tus pol ext := by
  intro globals c hc
  exact h c hc globals

end Logic.Soundness
