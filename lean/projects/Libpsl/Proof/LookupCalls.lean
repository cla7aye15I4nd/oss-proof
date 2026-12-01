import Libpsl.Proof.Callees
import Libpsl.Proof.LookupState

/-! Calls in the DAFSA walk, with the driver's stack frame. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

private theorem call_named {prog : Prog} {bt : BlockId} (hP : ProgFacts prog bt)
    {baseEnv : Env}
    {specs : SpecEnv prog strictPointerConfig libcExt} {fn : FnDef} {P Q}
    (hSpec : ∃ sp, specs fn.name = some sp ∧ SpecIs sp fn P Q)
    (hname : fn.name ∈ lookupFunctionNames)
    (hbase : baseEnv.lookup fn.name = none)
    {s : SymState} (hr : s.regs.lookup fn.name = none) (hs : s.stack.lookup fn.name = none)
    (hp : prog.fnProtos fn.name = some (fn.retTy, fn.params.map (·.ty), fn.variadic))
    {args : List CExpr} {vals : List (Val × CTy)} {coerced : List Val}
    (hargs : ∀ kont, kont s vals →
    vcCallArgs prog strictPointerConfig specs.toContracts baseEnv s [] [] args [] kont)
    (hco : coerceCallArgs s.mem (fn.params.map (·.ty)) fn.variadic vals = some coerced)
    (hpre : P s.mem coerced) {K}
    (hpost : ∀ rv m', Q s.mem coerced rv m' → K rv fn.retTy {s with mem := m'} [] []) :
    vcExprR prog strictPointerConfig specs.toContracts baseEnv s [] [] (.call (.var fn.name) args) K := by
  obtain ⟨sp, hsp, hsym, hpt, hrt, hva, hprec, hpostc⟩ := hSpec
  cases s with
  | mk regs stack m os =>
    rw [vcExprR_call_mk, vcExprR_var_mk, hr, vcVarCont_fn hs hbase (hP.enum_none_of_mem hname) hp]
    simp only [CTy.unqual, SpecEnv.toContracts_apply, hsp, Option.map_some]
    refine ⟨hsym, hrt.symm, congrArg (List.map CTy.unqual) hpt.symm, hva.symm, hargs _ ?_⟩
    dsimp only [CallSpec.toCallContract]
    rw [hpt, hva, hco, hprec, hpostc, hrt]
    exact ⟨hpre, fun rv m' _ ⟨rfl, hq⟩ => hpost rv m' hq⟩

theorem gno_call {prog : Prog} {bt : BlockId} {baseEnv : Env} (hP : ProgFacts prog bt)
    (hno : ∀ name, name ∈ lookupFunctionNames → baseEnv.lookup name = none)
    {specs : SpecEnv prog strictPointerConfig libcExt} (hS : LkSpecs specs bt)
    (V : LkVars) {m : Mem} {os : OSState} {p o : Nat}
    (hshape : GNOShape m V.pB V.oB V.gb V.g0 V.L p o) {K}
    (hk : ∀ rv m', gnoPost m [.ptr V.pB 0, bp V.gb V.g0 V.L, .ptr V.oB 0] rv m' →
      K rv (.int .i32) {regs := V.regs, stack := V.stk, mem := m', os := os} [] []) :
    vcExprR prog strictPointerConfig specs.toContracts baseEnv
      {regs := V.regs, stack := V.stk, mem := m, os := os} [] [] gnoCall K := by
  let vals : List (Val × CTy) := [(.ptr V.pB 0, u8p.ptr), (bp V.gb V.g0 V.L, u8p), (.ptr V.oB 0, u8p.ptr)]
  apply call_named (fn := lookupTU_fn_GetNextOffset) (vals := vals) hP hS.gno
    (by change "GetNextOffset" ∈ lookupFunctionNames; simp [lookupFunctionNames])
    (hno "GetNextOffset"
      (by change "GetNextOffset" ∈ lookupFunctionNames; simp [lookupFunctionNames]))
    rfl rfl
    (by rw [hP.proto_of_mem (by change "GetNextOffset" ∈ lookupFunctionNames; simp [lookupFunctionNames])]; rfl)
    _ _ ⟨_, _, _, _, _, _, _, rfl, hshape⟩ hk
  · intro kont hv
    simp only [LkVars.regs, LkVars.stk, bp, u8p]
    iterate 6 vc_unfold
    exact hv
  · rfl

/-- Reading the end-of-label marker preserves all memory blocks. -/
theorem eol_call {prog : Prog} {bt : BlockId} {baseEnv : Env} (hP : ProgFacts prog bt)
    (hno : ∀ name, name ∈ lookupFunctionNames → baseEnv.lookup name = none)
    {specs : SpecEnv prog strictPointerConfig libcExt} (hS : LkSpecs specs bt)
    (V : LkVars) (dc : BitVec IntKind.i32.bits) {m : Mem} {os : OSState} {p o j : Nat} {mb : Val}
    (hst : V.State bt m p o j mb) {K}
    (hk : ∀ r m', MemUnchanged m m' →
      K (.int .i32 r) (.int .i32) {regs := V.bregs dc, stack := V.stk, mem := m', os := os} [] []) :
    vcExprR prog strictPointerConfig specs.toContracts baseEnv
      {regs := V.bregs dc, stack := V.stk, mem := m, os := os} [] [] eolCall K := by
  obtain ⟨hg, -, -, -, hcO, -, -, -, -, ho, -⟩ := hst
  let vals : List (Val × CTy) := [(bp V.gb V.g0 o, u8p), (bp V.gb V.g0 V.L, u8p)]
  apply call_named (fn := lookupTU_fn_IsEOL) (vals := vals) hP hS.eol
    (by change "IsEOL" ∈ lookupFunctionNames; simp [lookupFunctionNames])
    (hno "IsEOL"
      (by change "IsEOL" ∈ lookupFunctionNames; simp [lookupFunctionNames]))
    rfl rfl
    (by rw [hP.proto_of_mem (by change "IsEOL" ∈ lookupFunctionNames; simp [lookupFunctionNames])]; rfl)
    _ _ ⟨_, _, _, _, hg, ho, rfl⟩
    (fun _ m' ⟨heq, r, hr⟩ => hr ▸ hk r m' heq)
  · intro kont hv
    simp only [LkVars.bregs, LkVars.regs, LkVars.stk, bp, u8p]
    iterate 4 vc_unfold
    obtain ⟨blk, hb, _, _, _, hrd⟩ := hcO
    refine ⟨⟨blk, hb⟩, ?_⟩
    rw [hrd prog.tags]
    iterate 4 vc_unfold
    exact hv
  · rfl

private def matchFn (last : Bool) : FnDef :=
  if last then lookupTU_fn_IsEndCharMatch else lookupTU_fn_IsMatch

/-- Either match predicate can succeed only before the end of the graph. -/
theorem match_call {prog : Prog} {bt : BlockId} {baseEnv : Env} (hP : ProgFacts prog bt)
    (hno : ∀ name, name ∈ lookupFunctionNames → baseEnv.lookup name = none)
    {specs : SpecEnv prog strictPointerConfig libcExt} (hS : LkSpecs specs bt)
    (V : LkVars) (dc : BitVec IntKind.i32.bits) (last : Bool) {m : Mem} {os : OSState}
    {p o j : Nat} {mb : Val} (hst : V.State bt m p o j mb) (hj : j < V.KL) {K}
    (hk : ∀ r m', MemUnchanged m m' → (r ≠ 0 → o < V.L) →
      K (.int .i32 r) (.int .i32) {regs := V.bregs dc, stack := V.stk, mem := m', os := os} [] []) :
    vcExprR prog strictPointerConfig specs.toContracts baseEnv
      {regs := V.bregs dc, stack := V.stk, mem := m, os := os} [] []
      (if last then iecmCall else isMatchCall) K := by
  obtain ⟨hg, hkey, ht, -, hcO, hcK, hcM, hmb, -, ho, -⟩ := hst
  let vals : List (Val × CTy) := [(bp V.gb V.g0 o, u8p), (bp V.gb V.g0 V.L, u8p),
    (bp V.kb V.k0 j, i8p), (mb, i8p)]
  have hspec : ∃ sp, specs (matchFn last).name = some sp ∧
      SpecIs sp (matchFn last) (matchPre bt) matchPost := by cases last <;> first | exact hS.ism | exact hS.iecm
  have hcall : (if last then iecmCall else isMatchCall) = (.call (.var (matchFn last).name)
      [.var "offset", .var "end", .var "key", .var "multibyte_start"]) := by cases last <;> rfl
  rw [hcall]
  have hm : NullOrPtr mb := by rcases hmb with rfl | ⟨i, _, rfl⟩ <;> first | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩
  have hname : (matchFn last).name ∈ lookupFunctionNames := by
    cases last <;> change _ ∈ lookupFunctionNames <;> decide
  refine call_named (fn := matchFn last) (vals := vals) hP hspec hname
    (hno (matchFn last).name hname)
    (by cases last <;> rfl) (by cases last <;> rfl)
    (by rw [hP.proto_of_mem hname]; cases last <;> rfl)
    ?_ ?_ ⟨ht, _, _, _, _, _, _, _, _, mb, rfl, hg, ho, hkey, hj, hm⟩ ?_
  · intro kont hv
    simp only [LkVars.bregs, LkVars.regs, LkVars.stk, bp, u8p, i8p]
    iterate 4 vc_unfold
    obtain ⟨bo, hbo, _, _, _, hro⟩ := hcO
    obtain ⟨bk, hbk, _, _, _, hrk⟩ := hcK
    obtain ⟨bm, hbm, _, _, _, hrm⟩ := hcM
    refine ⟨⟨bo, hbo⟩, ?_⟩
    rw [hro prog.tags]
    iterate 5 vc_unfold
    refine ⟨⟨bk, hbk⟩, ?_⟩
    rw [hrk prog.tags]
    iterate 4 vc_unfold
    refine ⟨⟨bm, hbm⟩, ?_⟩
    rw [hrm prog.tags]
    iterate 4 vc_unfold
    exact hv
  · cases last <;> rcases hm with rfl | ⟨b, o, rfl⟩ <;> rfl
  · intro rv m' hpost
    obtain ⟨heq, r, rfl, hlt⟩ := hpost
    have hret : (matchFn last).retTy = .int .i32 := by cases last <;> rfl
    rw [hret]
    apply hk r m' heq
    intro hn
    obtain ⟨_, _, _, _, he, hlt⟩ := hlt hn
    simp only [bp, List.cons.injEq, Val.ptr.injEq] at he
    obtain ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩, _⟩ := he
    rw [hg.toInt ho, hg.toInt (Nat.le_refl V.L)] at hlt
    omega

theorem np_call {prog : Prog} {bt : BlockId} {baseEnv : Env} (hP : ProgFacts prog bt)
    (hno : ∀ name, name ∈ lookupFunctionNames → baseEnv.lookup name = none)
    {specs : SpecEnv prog strictPointerConfig libcExt} (hS : LkSpecs specs bt)
    (V : LkVars) (dc : BitVec IntKind.i32.bits) {m : Mem} {os : OSState}
    (hp : nextPosPre bt m [.ptr V.oB 0, .ptr V.kB 0, .ptr V.mB 0]) {K}
    (hk : ∀ rv m', nextPosPost bt m [.ptr V.oB 0, .ptr V.kB 0, .ptr V.mB 0] rv m' →
      K rv .void {regs := V.bregs dc, stack := V.stk, mem := m', os := os} [] []) :
    vcExprR prog strictPointerConfig specs.toContracts baseEnv
      {regs := V.bregs dc, stack := V.stk, mem := m, os := os} [] [] npCall K := by
  let vals : List (Val × CTy) := [(.ptr V.oB 0, u8p.ptr), (.ptr V.kB 0, i8p.ptr), (.ptr V.mB 0, i8p.ptr)]
  apply call_named (fn := lookupTU_fn_NextPos) (vals := vals) hP hS.np
    (by change "NextPos" ∈ lookupFunctionNames; simp [lookupFunctionNames])
    (hno "NextPos"
      (by change "NextPos" ∈ lookupFunctionNames; simp [lookupFunctionNames]))
    rfl rfl
    (by rw [hP.proto_of_mem (by change "NextPos" ∈ lookupFunctionNames; simp [lookupFunctionNames])]; rfl)
    _ _ hp hk
  · intro kont hv
    simp only [LkVars.bregs, LkVars.regs, LkVars.stk]
    iterate 6 vc_unfold
    exact hv
  · rfl

theorem grv_call {prog : Prog} {bt : BlockId} {baseEnv : Env} (hP : ProgFacts prog bt)
    (hno : ∀ name, name ∈ lookupFunctionNames → baseEnv.lookup name = none)
    {specs : SpecEnv prog strictPointerConfig libcExt} (hS : LkSpecs specs bt)
    (V : LkVars) (dc : BitVec IntKind.i32.bits) {m : Mem} {os : OSState} {p o j : Nat} {mb : Val}
    (hst : V.State bt m p o j mb) {rb : BlockId} (hcell : ICell m rb) {K}
    (hk : ∀ rv m', grvPost m [bp V.gb V.g0 o, bp V.gb V.g0 V.L, mb, .ptr rb 0] rv m' →
      K rv (.int .i32) {regs := V.bregs dc, stack := ("return_value", rb, .int .i32) :: V.stk, mem := m', os := os} [] []) :
    vcExprR prog strictPointerConfig specs.toContracts baseEnv
      {regs := V.bregs dc, stack := ("return_value", rb, .int .i32) :: V.stk, mem := m, os := os}
      [] [] grvCall K := by
  obtain ⟨hg, -, -, -, hcO, -, hcM, hmb, -, ho, -⟩ := hst
  have hm : NullOrPtr mb := by rcases hmb with rfl | ⟨i, _, rfl⟩ <;> first | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩
  let vals : List (Val × CTy) := [(bp V.gb V.g0 o, u8p), (bp V.gb V.g0 V.L, u8p),
    (mb, i8p), (.ptr rb 0, (CTy.int .i32).ptr)]
  refine call_named (fn := lookupTU_fn_GetReturnValue) (vals := vals) hP hS.grv
    (by change "GetReturnValue" ∈ lookupFunctionNames; simp [lookupFunctionNames])
    (hno "GetReturnValue"
      (by change "GetReturnValue" ∈ lookupFunctionNames; simp [lookupFunctionNames]))
    rfl rfl
    (by rw [hP.proto_of_mem (by change "GetReturnValue" ∈ lookupFunctionNames; simp [lookupFunctionNames])]; rfl)
    ?_ ?_ ⟨_, _, _, _, mb, rb, rfl, hg, ho, hm, hcell⟩ hk
  · intro kont hv
    simp only [LkVars.bregs, LkVars.regs, LkVars.stk, bp, u8p, i8p]
    iterate 4 vc_unfold
    obtain ⟨bo, hbo, _, _, _, hro⟩ := hcO
    obtain ⟨bm, hbm, _, _, _, hrm⟩ := hcM
    refine ⟨⟨bo, hbo⟩, ?_⟩
    rw [hro prog.tags]
    iterate 5 vc_unfold
    refine ⟨⟨bm, hbm⟩, ?_⟩
    rw [hrm prog.tags]
    iterate 4 vc_unfold
    exact hv
  · rcases hm with rfl | ⟨b, off, rfl⟩ <;> rfl

theorem key_test {prog : Prog} {bt : BlockId} {baseEnv : Env}
    {specs : SpecEnv prog strictPointerConfig libcExt} (V : LkVars) (dc : BitVec IntKind.i32.bits)
    {m : Mem} {os : OSState} {p o j : Nat} {mb : Val} (hst : V.State bt m p o j mb) (eq : Bool)
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : K (.int .i32 (if decide (j = V.KL) == eq then 1 else 0)) (.int .i32)
      {regs := V.bregs dc, stack := V.stk, mem := m, os := os} [] []) :
    vcExprR prog strictPointerConfig specs.toContracts baseEnv
      {regs := V.bregs dc, stack := V.stk, mem := m, os := os} [] []
      (.binary (if eq then .eq else .ne) (.var "key") (.var "key_end")) K := by
  obtain ⟨-, hkey, -, -, -, hcK, -, -, -, -, hj⟩ := hst
  obtain ⟨blk, hb, _, _, _, hrd⟩ := hcK
  have hcmp := hkey.bp_beq hj (Nat.le_refl V.KL)
  simp only [LkVars.bregs, LkVars.regs, LkVars.stk, bp, i8p]
  iterate 4 vc_unfold
  refine ⟨⟨blk, hb⟩, ?_⟩
  rw [hrd prog.tags]
  simp only [bp]
  cases eq <;> iterate 4 vc_unfold
  all_goals rw [hcmp]; by_cases he : j = V.KL <;> simpa [he, LkVars.bregs, LkVars.regs, LkVars.stk, bp, i8p] using hk

/-- `NextPos` advances the graph by exactly one and keeps every cursor valid. -/
theorem advance_call {prog : Prog} {bt : BlockId} {baseEnv : Env} (hP : ProgFacts prog bt)
    (hno : ∀ name, name ∈ lookupFunctionNames → baseEnv.lookup name = none)
    {specs : SpecEnv prog strictPointerConfig libcExt} (hS : LkSpecs specs bt)
    (V : LkVars) (dc : BitVec IntKind.i32.bits) {m : Mem} {os : OSState}
    {p o j : Nat} {mb : Val} (hD : V.Distinct bt) (hs : V.State bt m p o j mb)
    (ho : o < V.L) (hj : j < V.KL) {K}
    (hk : ∀ m' j' mb', Frame m m' V.cells → V.State bt m' p (o + 1) j' mb' →
      K {regs := V.bregs dc, stack := V.stk, mem := m', os := os} [] []) :
    vcExprDiscard prog strictPointerConfig specs.toContracts baseEnv
      {regs := V.bregs dc, stack := V.stk, mem := m, os := os} [] [] npCall K := by
  rw [show npCall = CExpr.call _ _ from rfl, vcExprDiscard_call_mk]
  apply np_call hP hno hS V dc
    ⟨hs.2.2.1, _, _, _, rfl, _, _, _, _, _, _, _, _, _, hs.npShape hD ho hj⟩
  intro rv m' hq
  obtain ⟨hf, j', mb', hs'⟩ := hs.after_np hD ho hj hq
  exact hk m' j' mb' hf hs'

end Libpsl.Proof
