import Zlib.Proof.Gzread.Dc.IterJ
import Zlib.Proof.Gzlib.SeekBase

/-! # `gz_decomp` iteration, segment (d1)/(d2): the `Z_STREAM_ERROR || Z_NEED_DICT` and `Z_MEM_ERROR` tests
(`Zlib.Proof.GzreadDcIterD`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

/-- `ret == (-n)` evaluates purely. -/
theorem gzd_ret_eq_neg {prog : Prog} {contracts : ContractEnv} {gEnv : Env} {gz : BlockId} {had : Val}
    {m : Mem} {os : OSState} {r : BitVec 32} {n : Int} (h1 : -2 ^ 31 ≤ -n) (h2 : -n < 2 ^ 31) (h3 : -2 ^ 31 ≤ n)
    (h4 : n < 2 ^ 31) :
    vcExprR prog zlibPointerConfig contracts gEnv
      { regs := gzrDecompRegs gz had (.int .i32 r), stack := [], mem := m, os := os } [] []
      (.binary .eq (.var "ret") (.paren (.unary .neg (.lit n))))
      (fun v _ s1 _ _ => v = .int .i32 (if decide (r.toInt = (BitVec.ofInt 32 (-n)).toInt) then 1 else 0) ∧
        s1 = { regs := gzrDecompRegs gz had (.int .i32 r), stack := [], mem := m, os := os }) := by
  unfold vcExprR
  unfold vcExprR; dsimp only [gzrDecompRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
    ↓reduceIte]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcExprR_neg_lit_paren h1 h2 h3 h4 ?_
  exact vcBinary_i32_eq (a' := r) (ha := ⟨rfl⟩) ⟨rfl, rfl⟩

/-- `ret == n` evaluates purely. -/
theorem gzd_ret_eq_lit {prog : Prog} {contracts : ContractEnv} {gEnv : Env} {gz : BlockId} {had : Val}
    {m : Mem} {os : OSState} {r : BitVec 32} {n : Int} :
    vcExprR prog zlibPointerConfig contracts gEnv
      { regs := gzrDecompRegs gz had (.int .i32 r), stack := [], mem := m, os := os } [] []
      (.binary .eq (.var "ret") (.lit n))
      (fun v _ s1 _ _ => v = .int .i32 (if decide (r.toInt = (BitVec.ofInt 32 n).toInt) then 1 else 0) ∧
        s1 = { regs := gzrDecompRegs gz had (.int .i32 r), stack := [], mem := m, os := os }) := by
  unfold vcExprR
  unfold vcExprR; dsimp only [gzrDecompRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
    ↓reduceIte]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  exact vcBinary_i32_eq (a' := r) (ha := ⟨rfl⟩) ⟨rfl, rfl⟩


/-- `gz_error` argument coercion for an `int` code `-n`. -/
abbrev GzdErrCoerce (n : Int) : Prop :=
  ∀ (mm : Mem) (gzBid sb : BlockId) (t : CTy),
    Sem.coerceCallArgs mm (Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) false
      [(.ptr gzBid 0, t), (.int .i32 (BitVec.ofInt 32 (-n)), .int .i32), (.ptr sb 0, .ptr (.const_ (.int .i8)))] =
      some [.ptr gzBid 0, .int .i32 (BitVec.ofInt 32 (-n)), .ptr sb 0]

theorem gzd_coerce_m2 : GzdErrCoerce 2 := fun mm gzBid sb t => by
  dsimp only [Zlib.Gzlib.gzlibTU_fn_gz_error, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, valIntNum,
    Sem.ofIntCast, IntKind.signed, IntKind.bits, List.map, List.zip, List.length]
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]; rfl

theorem gzd_coerce_m4 : GzdErrCoerce 4 := fun _ gzBid sb _ => coerceCallArgs_gz_error_m4 gzBid sb

theorem gzd_coerce_m3 : GzdErrCoerce 3 := fun _ gzBid sb _ => coerceCallArgs_gz_error_m3 gzBid sb

/-- The `gz_error` call obligation with a string literal, continuing with `Q`. -/
def GzdErrCall (c2 : CallContract) (m : Mem) (os : OSState) (gz : BlockId) (n : Int) (str : String)
    (Q : Mem → OSState → Prop) : Prop :=
  ∀ (hsz : str.utf8ByteSize + 1 < ptrDiffLimit) (sb : BlockId) (hle : m.nextBlock ≤ sb) (base : UInt64),
    c2.pre (allocAt m sb hle (str.utf8ByteSize + 1) 1 .ro .global base
        (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os
      [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-n)), .ptr sb 0] ∧
    ∀ rv m'' os'', c2.post (allocAt m sb hle (str.utf8ByteSize + 1) 1 .ro .global base
        (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os
        [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-n)), .ptr sb 0] rv m'' os'' → Q m'' os''

/-- `{ gz_error(state, (-n), "str"); break; }`. -/
theorem gzd_errBlock {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c2 : CallContract} {K : ContPost} {gz : BlockId} {had ret : Val}
    {m : Mem} {os : OSState} {n : Int} {str : String}
    (h1 : -2 ^ 31 ≤ -n) (h2 : -n < 2 ^ 31) (h3 : -2 ^ 31 ≤ n) (h4 : n < 2 ^ 31) (hco : GzdErrCoerce n)
    (hstr : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hc2 : contracts "gz_error" = some c2) (hsym2 : c2.sym = "gz_error") (hret2 : c2.retTy = .void)
    (hpt2 : c2.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva2 : c2.variadic = false)
    (HE : GzdErrCall c2 m os gz n str fun m'' os'' =>
      K.onBreak { regs := gzrDecompRegs gz had ret, stack := [], mem := m'', os := os'' }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrDecompRegs gz had ret, stack := [], mem := m, os := os }
      (.block [.expr (.call (.var "gz_error") [.var "state", .paren (.unary .neg (.lit n)), .strLit str]),
        .breakStmt]) := by
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_error ?_
  simp only [CTy.unqual]
  rw [hc2]
  refine ⟨hsym2, by rw [hret2]; rfl, by rw [hpt2], by rw [hva2]; rfl, ?_⟩
  unfold vcCallArgs
  unfold vcExprR; dsimp only [gzrDecompRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  refine vcExprR_neg_lit_paren h1 h2 h3 h4 ?_
  unfold vcCallArgs
  rw [vcExprR_strLit_mk]
  refine ⟨hstr, fun sb hle base => ?_⟩
  unfold vcCallArgs
  simp only [List.nil_append, List.cons_append, CTy.decay]
  rw [hpt2, hva2]; erw [hco]
  dsimp only
  obtain ⟨hp2, hk2⟩ := HE hstr sb hle base
  refine ⟨hp2, fun rv2 m'' os'' hpo2 => ?_⟩
  try dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
  dsimp only
  rw [gzd_exitBlockR]
  exact hk2 rv2 m'' os'' hpo2

abbrev gzdCorruptStr : String := "internal error: inflate stream corrupt"
abbrev gzdOomStr : String := "out of memory"

/-- Segment (d1)+(d2): `if (ret == Z_STREAM_ERROR || ret == Z_NEED_DICT) {…; break;}`
`if (ret == Z_MEM_ERROR) {…; break;}`. -/
theorem gzd_segD {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c2 : CallContract} {K : ContPost} {gz : BlockId} {had : Val}
    {m : Mem} {os : OSState} {r : BitVec 32}
    (hc2 : contracts "gz_error" = some c2) (hsym2 : c2.sym = "gz_error") (hret2 : c2.retTy = .void)
    (hpt2 : c2.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva2 : c2.variadic = false)
    (H1 : (r.toInt = -2 ∨ r.toInt = 2) → GzdErrCall c2 m os gz 2 gzdCorruptStr fun m'' os'' =>
      K.onBreak { regs := gzrDecompRegs gz had (.int .i32 r), stack := [], mem := m'', os := os'' })
    (H2 : r.toInt = -4 → GzdErrCall c2 m os gz 4 gzdOomStr fun m'' os'' =>
      K.onBreak { regs := gzrDecompRegs gz had (.int .i32 r), stack := [], mem := m'', os := os'' })
    (HN : r.toInt ≠ -2 → r.toInt ≠ 2 → r.toInt ≠ -4 →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzrDecompRegs gz had (.int .i32 r), stack := [], mem := m, os := os } (gzdIterList.drop 6)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrDecompRegs gz had (.int .i32 r), stack := [], mem := m, os := os } (gzdIterList.drop 4) := by
  dsimp only [gzdIterList, gzrDecompLoopBody, gzrDecompBodyList, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, gzrDecompCfg, gzreadTU_fn_gz_decomp] at HN ⊢
  simp only [List.drop, ↓reduceIte] at HN ⊢
  have e2 : (BitVec.ofInt 32 (-2)).toInt = -2 := by decide
  have e2' : (BitVec.ofInt 32 2).toInt = 2 := by decide
  rw [vcStmtListGen_cons_mk]
  refine vcStmt_if_logOr_pure (P := decide (r.toInt = (BitVec.ofInt 32 (-2)).toInt))
    (Q := decide (r.toInt = (BitVec.ofInt 32 2).toInt))
    (gzd_ret_eq_neg (by decide) (by decide) (by decide) (by decide)) (fun _ => gzd_ret_eq_lit) (fun hpq => ?_)
    (fun hp hq => ?_)
  · refine gzd_errBlock h (by decide) (by decide) (by decide) (by decide) gzd_coerce_m2 (by decide)
      hc2 hsym2 hret2 hpt2 hva2 (H1 ?_)
    rcases hpq with hp | hq
    · exact Or.inl ((of_decide_eq_true hp).trans e2)
    · exact Or.inr ((of_decide_eq_true hq).trans e2')
  · have n1 : r.toInt ≠ -2 := fun he => by rw [he, e2] at hp; simp at hp
    have n2 : r.toInt ≠ 2 := fun he => by rw [he, e2'] at hq; simp at hq
    dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
    refine vcExprR_mono (fun v _ s1 _ _ ⟨hv, hs1⟩ => ?_)
      (gzd_ret_eq_neg (n := 4) (r := r) (by decide) (by decide) (by decide) (by decide))
    subst hv hs1
    by_cases h4 : r.toInt = -4
    · have : decide (r.toInt = (BitVec.ofInt 32 (-4)).toInt) = true := by simp [h4]
      rw [this]
      refine vcBranch_int_ne_zero (by decide) ?_
      exact gzd_errBlock h (by decide) (by decide) (by decide) (by decide) gzd_coerce_m4 (by decide)
        hc2 hsym2 hret2 hpt2 hva2 (H2 h4)
    · have : decide (r.toInt = (BitVec.ofInt 32 (-4)).toInt) = false := by simp [h4]
      rw [this]
      refine vcBranch_int_eq_zero rfl ?_
      exact HN n1 n2 h4

end Zlib.Proof.GzreadDc
