import Zlib.Proof.Gzread.Load.VC13

/-! # `gz_load`: `gz_error(state, Z_ERRNO, zstrerror());` (`Zlib.Proof.GzreadLoadVC14`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem coerceCallArgs_gz_error_ptr {m : Mem} (gzBid sb : BlockId) {stateTy : CTy} :
    Sem.coerceCallArgs m (Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) false
      [(.ptr gzBid 0, stateTy), (.int .i32 (BitVec.ofInt 32 (-1)), .int .i32), (.ptr sb 0, .ptr (.int .i8))] =
      some [.ptr gzBid 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] := by
  dsimp only [Zlib.Gzlib.gzlibTU_fn_gz_error, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, valIntNum,
    Sem.ofIntCast, IntKind.signed, IntKind.bits, List.map, List.zip, List.length]
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]; rfl

/-- `strerror(errno)` against a contract whose precondition follows from `StrerrorPre`. -/
theorem vcExprR_call_strerror_errno' {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {cfg : PointerConfig} {contracts : ContractEnv} {c : CallContract}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)} {e : BitVec 32}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hc : contracts "strerror" = some c) (hsym : c.sym = "strerror") (hret : c.retTy = .ptr (.int .i8))
    (hpt : c.paramTys = [.int .i32]) (hva : c.variadic = false)
    (hpre : StrerrorPre s.mem s.os [.int .i32 e] → c.pre s.mem s.os [.int .i32 e]) (hpost : c.post = StrerrorPost)
    (hreg : s.regs.lookup "strerror" = none) (hstk : s.stack.lookup "strerror" = none)
    (hreg_e : s.regs.lookup "errno" = none) (hstk_e : s.stack.lookup "errno" = none)
    (hblk : (s.mem.blocks os0.errnoBlk).isSome = true)
    (hmh : ∀ p ∈ mh, p.1 ≠ os0.errnoBlk)
    (hrd : Sem.readVal prog.tags s.mem os0.errnoBlk 0 (.int .i32) = some (.int .i32 e))
    (hold : ∀ old, s.os.strerrorBlk = some old → ∃ sblk, s.mem.blocks old = some sblk ∧ sblk.kind ≠ .stack)
    (hk : ∀ rv m' os', StrerrorPost s.mem s.os [.int .i32 e] rv m' os' →
      K rv (.ptr (.int .i8)) { s with mem := m', os := os' } [] []) :
    vcExprR prog cfg contracts gEnv s mv mh (.call (.var "strerror") [.var "errno"]) K := by
  unfold vcExprR
  refine vcExprR_var_fnProto h.base hreg hstk (by decide) (by decide) h.prog_fnProtos_strerror ?_
  simp only [CTy.unqual]
  rw [hc]
  refine ⟨hsym, hret.symm, by rw [hpt], hva.symm, ?_⟩
  unfold vcCallArgs
  refine vcExprR_var_errno h hreg_e hstk_e hblk hmh hrd ?_
  unfold vcCallArgs
  simp only [List.nil_append]
  rw [hpt, hva]; erw [coerceCallArgs_strerror]
  dsimp only
  rw [hpost, hret]
  exact ⟨hpre ⟨⟨e, rfl⟩, hold⟩, hk⟩

/-- The statement `gz_error(state, -1, strerror(errno));`. -/
theorem gzLoad_gz_error_stmt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {c2 c3 : CallContract}
    {gz : BlockId} {bufP : Val} {len : BitVec 32} {hb : BlockId} {hoff : Int64} {g r : Val} {mc : Mem} {osc : OSState}
    {e : BitVec 32}
    (hc2 : contracts "gz_error" = some c2) (hsym2 : c2.sym = "gz_error") (hret2 : c2.retTy = .void)
    (hpt2 : c2.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva2 : c2.variadic = false)
    (hc3 : contracts "strerror" = some c3) (hsym3 : c3.sym = "strerror") (hret3 : c3.retTy = .ptr (.int .i8))
    (hpt3 : c3.paramTys = [.int .i32]) (hva3 : c3.variadic = false)
    (hpre3 : StrerrorPre mc osc [.int .i32 e] → c3.pre mc osc [.int .i32 e]) (hpost3 : c3.post = StrerrorPost)
    (hblk : (mc.blocks os0.errnoBlk).isSome = true)
    (hrd : Sem.readVal prog.tags mc os0.errnoBlk 0 (.int .i32) = some (.int .i32 e))
    (hold : ∀ old, osc.strerrorBlk = some old → ∃ sblk, mc.blocks old = some sblk ∧ sblk.kind ≠ .stack)
    (H : ∀ sb m' os', StrerrorPost mc osc [.int .i32 e] (.ptr sb 0) m' os' →
      c2.pre m' os' [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] ∧
      ∀ rv2 m'' os'', c2.post m' os' [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] rv2 m'' os'' →
        K.normal (SymState.mk (gzLoadRegsL gz bufP len hb hoff g r) [] m'' os'')) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      (SymState.mk (gzLoadRegsL gz bufP len hb hoff g r) [] mc osc)
      (.expr ((CExpr.var "gz_error").call
        [CExpr.var "state", (CExpr.unary UnOp.neg (CExpr.lit 1)).paren, (CExpr.var "strerror").call [CExpr.var "errno"]])) := by
  rw [show (SymState.mk (gzLoadRegsL gz bufP len hb hoff g r) [] mc osc) =
    { regs := gzLoadRegsL gz bufP len hb hoff g r, stack := [], mem := mc, os := osc } from rfl, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_error ?_
  simp only [CTy.unqual]
  rw [hc2]
  refine ⟨hsym2, by rw [hret2]; rfl, by rw [hpt2], by rw [hva2]; rfl, ?_⟩
  unfold vcCallArgs
  unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
  unfold vcCallArgs
  refine vcExprR_call_strerror_errno' h hc3 hsym3 hret3 hpt3 hva3 hpre3 hpost3 rfl rfl rfl rfl hblk
    (fun _ hp => by cases hp) hrd hold fun rv m' os' hpo => ?_
  have hpo0 := hpo
  obtain ⟨_, sb, _, _, hrv, _⟩ := hpo
  subst hrv
  unfold vcCallArgs
  simp only [List.nil_append, List.cons_append, CTy.decay]
  rw [hpt2, hva2]; erw [coerceCallArgs_gz_error_ptr]
  dsimp only
  obtain ⟨hp2, hk2⟩ := H sb m' os' hpo0
  exact ⟨hp2, fun rv2 m'' os'' hpo2 => hk2 rv2 m'' os'' hpo2⟩

end Zlib.Proof
