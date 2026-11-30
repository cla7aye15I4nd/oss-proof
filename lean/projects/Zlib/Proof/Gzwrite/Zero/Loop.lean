import Zlib.Proof.Gzwrite.Zero.VC1

/-! # `gz_zero`, segment 4: `first = 1; do { ... } while (state->skip); return 0;`
(`Zlib.Proof.GzwriteZeroLoop`)

The loop rule for an abstract iteration relation `IF` and invariant `LI`; the body is a continuation hypothesis
(`HB`) and termination is the single hypothesis `HT` (a measure decreasing on every iteration that leaves
`state->skip ≠ 0`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzZeroRegsV (gz : BlockId) (n ret first : Val) : RegEnv :=
  [("strm", .ptr gz 136, gzwStrmTy), ("n", n, .int .u32), ("ret", ret, .int .i32),
   ("first", first, .int .i32), ("state", .ptr gz 0, gzwStateTy)]

theorem gzZeroRegsV_inj {gz gz' : BlockId} {n r f n' r' f' : Val}
    (he : gzZeroRegsV gz n r f = gzZeroRegsV gz' n' r' f') : gz = gz' := by
  simp only [gzZeroRegsV, List.cons.injEq, Prod.mk.injEq, Val.ptr.injEq] at he
  exact he.1.2.1.1

def gzZeroLoopInv (LI : BlockId → Mem → OSState → Mem → OSState → BitVec 32 → Prop)
    (μ : BlockId → Mem → OSState → Nat) : SymState → Nat → SymState → Prop := fun s0 n s =>
  ∀ gz, s0.regs = gzZeroRegsV gz .undef .undef (.int .i32 1) → n = μ gz s.mem s.os ∧ s.stack = [] ∧
    ∃ (nv rv : Val) (f : BitVec 32), s.regs = gzZeroRegsV gz nv rv (.int .i32 f) ∧ LI gz s0.mem s0.os s.mem s.os f

def gzZeroMeas (μ : BlockId → Mem → OSState → Nat) (s : SymState) : Nat :=
  match s.regs.lookup "state" with
  | some (.ptr g _, _) => μ g s.mem s.os
  | _ => 0

def gzZeroLoopAnn (LI : BlockId → Mem → OSState → Mem → OSState → BitVec 32 → Prop) (μ : BlockId → Mem → OSState → Nat) : LoopAnn :=
  ⟨gzZeroLoopInv LI μ, gzZeroMeas μ⟩

/-- The `gz_zero` loop body. -/
def gzZeroIterBody (cfg : AnnConfig) : AnnStmt :=
  match (gzZeroBodyList cfg).drop 6 with
  | AnnStmt.doWhileLoop b _ _ _ :: _ => b
  | _ => .nop

theorem gzZero_loop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none) (hgl : ∀ i, cfg.gotoLoops i = none)
    {LI : BlockId → Mem → OSState → Mem → OSState → BitVec 32 → Prop} {μ : BlockId → Mem → OSState → Nat}
    {IF : BlockId → Mem → OSState → Mem → OSState → BitVec 64 → Prop}
    (hl0 : cfg.loops 0 = some (gzZeroLoopAnn LI μ))
    {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {mm : Mem} {osm : OSState}
    (hrefl : LI gz mm osm mm osm 1)
    (HB : ∀ m os nv rv (f : BitVec 32), LI gz mm osm m os f → ∀ kk : ContPost, kk.onReturn = K.onReturn →
      (∀ m' os' nv' rv' (f' : BitVec 32) (vals : FieldVals) (sk : BitVec 64), IF gz m os m' os' sk → LI gz mm osm m' os' f' →
        StructAt prog.tags m' gz 0 gzStateSchema true vals → vals "skip" = some (.int .i64 sk) →
        kk.normal { regs := (gzZeroRegsV gz nv' rv' (.int .i32 f')), stack := [], mem := m', os := os' }) →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk
        { regs := (gzZeroRegsV gz nv rv (.int .i32 f)), stack := [], mem := m, os := os } (gzZeroIterBody cfg))
    (HT : ∀ m os (f : BitVec 32) m' os' (sk : BitVec 64), LI gz mm osm m os f → IF gz m os m' os' sk → sk ≠ 0 →
      μ gz m' os' < μ gz m os)
    (HX : ∀ m' os' (f : BitVec 32) (vals : FieldVals), LI gz mm osm m' os' f → StructAt prog.tags m' gz 0 gzStateSchema true vals →
      vals "skip" = some (.int .i64 0) → K.onReturn (.int .i32 0) m' os') :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzZeroRegs gz, stack := [], mem := mm, os := osm } ((gzZeroBodyList cfg).drop 5) := by
  unfold gzZeroIterBody at HB
  unfold gzZeroBodyList at HB ⊢
  dsimp only [gzwriteTU_fn_gz_zero, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at HB ⊢
  simp only [List.drop, hjoins, hgl, hl0] at HB ⊢
  -- first = 1;
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzZeroRegs]
  rw [vcDiscardAssignVarCont_some, vcExprR_lit_mk]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
    ↓reduceIte, Sem.assignOpToBin?]
  refine ⟨rfl, vcCast_int rfl ⟨vst_int _, fun bv hbv => ?_⟩⟩
  subst hbv
  try dsimp only [RegEnv.set, String.reduceBEq, ↓reduceIte, Sem.ofIntCast, valIntNum, IntKind.signed]
  -- the loop
  rw [vcStmtListGen_cons_mk, vcStmtGen_doWhileLoop_mk]
  simp only [gzZeroLoopAnn, ↓reduceIte]
  refine ⟨fun gz' he => ?_, ?_⟩
  · have := gzZeroRegsV_inj he; subst this
    exact ⟨rfl, rfl, _, _, _, he, hrefl⟩
  intro n s1 hinv
  obtain ⟨r1, st1, m1, os1⟩ := s1
  obtain ⟨hn, hst, nv, rv, fv, hr, hli⟩ := hinv gz rfl
  dsimp only at hn hst hr hli
  subst hst hr
  refine HB m1 os1 nv rv fv hli _ rfl (fun m' os' nv' rv' fv' vals sk hif hli' hsat hsk => ?_)
  dsimp only
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _)
    (by decide) (fun _ hp => by cases hp) hsk ?_
  by_cases h0 : sk = 0
  · subst h0
    refine vcBranch_int_eq_zero rfl ?_
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
    refine vcReturn_int rfl ?_
    dsimp only [SymState.exitFn, freeStack_nil]
    exact HX m' os' _ vals hli' hsat hsk
  · refine vcBranch_int_ne_zero h0 ⟨?_, fun gz' he => ?_⟩
    · rw [hn]; exact HT m1 os1 fv m' os' sk hli hif h0
    · have := gzZeroRegsV_inj he; subst this
      exact ⟨rfl, rfl, _, _, _, rfl, hli'⟩

end Zlib.Proof
