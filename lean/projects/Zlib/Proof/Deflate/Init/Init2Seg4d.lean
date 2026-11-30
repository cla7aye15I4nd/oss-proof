import Zlib.Proof.Deflate.Init.Init2Seg4c

/-!
# `deflateInit2_` segment 4 building blocks (`Zlib.Proof.DeflateInit2Seg4d`): `high_water`, `lit_bufsize`, `pending_buf_size`
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

local macro "set_simp_r" : tactic => `(tactic|
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "cast_r" : tactic => `(tactic|
  first
  | rfl
  | (simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum,
      dend_ofInt_bmod]))

local macro "lk_simp" : tactic => `(tactic|
  simp only [List.lookup, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "set_simp" : tactic => `(tactic|
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "rd_arrow " hs:term " , " hv:term : tactic => `(tactic| (
  apply sh1_vcExprR_arrow $hs
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  focus (intro _p _hp; cases _hp)
  focus exact $hv))

local macro "wr_arrow " hs:term : tactic => `(tactic| (
  apply sh1_vcExprDiscard_assign_arrow $hs
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide))

local macro "cast_tac" : tactic => `(tactic|
  first
  | rfl
  | (simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed, IntKind.bits, valIntNum, BitVec.ofInt_ofNat,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl)
  | (simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]))

local macro "typed_tac" : tactic => `(tactic|
  (simp only [ValScalarTyped, CTy.unqual]
   first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inl trivial | exact Or.inr ⟨_, _, rfl⟩ | exact True.intro))

local macro "rl_simp" : tactic => `(tactic|
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "eq2z " sh:term " , " fld:term " , " hz:term : tactic => `(tactic| (
  apply d3_eq2Z $sh $hz (fld := $fld)
  focus deflate_schema_field_tac
  focus dz_tac
  focus rfl
  focus rfl
  focus decide
  focus (intro _ hp; cases hp)
  focus cast_tac
  focus typed_tac))

local macro "eq1z " sh:term " , " fld:term " , " hz:term : tactic => `(tactic| (
  apply d3_eq1Z $sh $hz (fld := $fld)
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (intro _ hp; cases hp)
  focus cast_tac
  focus typed_tac))

local macro "eq2 " sh:term " , " fld:term : tactic => `(tactic| (
  apply d3_eq2 $sh (fld := $fld)
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (intro _ hp; cases hp)
  focus cast_tac
  focus typed_tac))

local macro "eq1 " sh:term " , " fld:term : tactic => `(tactic| (
  apply d3_eq1 $sh (fld := $fld)
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (intro _ hp; cases hp)
  focus cast_tac
  focus typed_tac))



theorem d4_add6 : ∀ n : Nat, n ≤ 9 →
    (BitVec.ofInt IntKind.i32.bits (n : Int) + BitVec.ofInt IntKind.i32.bits 6).toInt = (n : Int) + 6 := by decide

/-- `s->high_water = 0; s->lit_bufsize = 1 << (memLevel + 6);` -/
theorem d4_hwlb {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (mI mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (me ml st ss : BitVec IntKind.i32.bits)
    (vb : BlockId) (voff : Int64) (lv' wb' wr : BitVec IntKind.i32.bits)
    (stBid : BlockId) (v1 v2 : FieldVals) (w1 w2 : List String)
    (sh : SymHeap2 prog.tags mI os mc os sb soff zStreamSchema v1 w1 stBid 0 internalStateSchema v2 w2
      (fun _ => False))
    (hz : DZ mc stBid)
    (hm1 : 1 ≤ ml.toInt) (hm9 : ml.toInt ≤ 9) (K : ContPost)
    (hK : ∀ (m'' : Mem) (c1 c2 : Val), DZ m'' stBid → c1 = .int .u64 0 →
      c2 = .int .u32 (BitVec.ofNat 32 (2 ^ (ml.toInt + 6).toNat)) →
      SymHeap2 prog.tags mI os m'' os sb soff zStreamSchema v1 w1 stBid 0 internalStateSchema
        ((v2.set "high_water" c1).set "lit_bufsize" c2) ("lit_bufsize" :: "high_water" :: w2) (fun _ => False) →
      K.normal { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid, stack := [], mem := m'', os := os }) :
    vcStmtListGen true prog zlibPointerConfig
      (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts
      (prog.fnStatics "deflateInit2_" ++ prog.globalEnv) (.int .i32) K
      { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid, stack := [], mem := mc, os := os }
      (((((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11).drop 3).take 2) := by
  dsimp only [di2Stmts, deflateInit2Ann, deflateTU_fn_deflateInit2_, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.take, List.drop]
  simp only [di2Regs3]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow sh.s2
  rw [vcExprR_lit_mk]
  eq2z sh , "high_water" , hz
  intro m1 sh1 z1
  dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  wr_arrow sh1.s2
  vc_steps
  have hadd : (ml + BitVec.ofInt IntKind.i32.bits 6).toInt = ml.toInt + 6 := by
    have e : ml = BitVec.ofInt IntKind.i32.bits ((ml.toInt.toNat : Nat) : Int) := by
      rw [Int.toNat_of_nonneg (by omega), BitVec.ofInt_toInt]
    have h9 : ml.toInt.toNat ≤ 9 := by omega
    rw [e, d4_add6 _ h9, BitVec.toInt_ofInt]
    generalize ml.toInt.toNat = k at h9 ⊢; revert k; decide
  have e1 : (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 := by decide
  have e6 : (BitVec.ofInt IntKind.i32.bits 6).toInt = 6 := by decide
  rw [hadd, e1, e6, d2_minVal, d2_maxVal]
  have hk : (ml.toInt + 6).toNat ≤ 15 := by omega
  have hpow : (1 : Int) * 2 ^ (ml.toInt + 6).toNat ≤ 2147483647 := by
    generalize (ml.toInt + 6).toNat = k at hk ⊢; revert k; decide
  have hpow0 : -2147483648 ≤ (1 : Int) * 2 ^ (ml.toInt + 6).toNat := by
    generalize (ml.toInt + 6).toNat = k at hk ⊢; revert k; decide
  simp only [decide_eq_true_eq]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega, by decide, hpow0, hpow⟩, ?_⟩
  eq2z sh1 , "lit_bufsize" , z1
  intro m2 sh2 z2
  dsimp only at sh2 ⊢
  exact hK m2 _ _ z2 (by decide) (d3_L1 _ (by omega)) sh2

/-- `s->pending_buf_size = (ulg)s->lit_bufsize * 4;` -/
theorem d4_pbs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (mI mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (me ml st ss : BitVec IntKind.i32.bits)
    (vb : BlockId) (voff : Int64) (lv' wb' wr : BitVec IntKind.i32.bits)
    (stBid : BlockId) (v1 v2 : FieldVals) (w1 w2 : List String)
    (sh : SymHeap2 prog.tags mI os mc os sb soff zStreamSchema v1 w1 stBid 0 internalStateSchema v2 w2
      (fun _ => False))
    (hz : DZ mc stBid)
    (n : Nat) (hn : n ≤ 16) (hlb : v2 "lit_bufsize" = some (.int .u32 (BitVec.ofNat 32 (2 ^ n)))) (K : ContPost)
    (hK : ∀ (m'' : Mem) (c : Val), DZ m'' stBid → c = .int .u64 (BitVec.ofNat 64 (4 * 2 ^ n)) →
      SymHeap2 prog.tags mI os m'' os sb soff zStreamSchema v1 w1 stBid 0 internalStateSchema
        (v2.set "pending_buf_size" c) ("pending_buf_size" :: w2) (fun _ => False) →
      K.normal { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid, stack := [], mem := m'', os := os }) :
    vcStmtListGen true prog zlibPointerConfig
      (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts
      (prog.fnStatics "deflateInit2_" ++ prog.globalEnv) (.int .i32) K
      { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid, stack := [], mem := mc, os := os }
      (((((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11).drop 6).take 1) := by
  dsimp only [di2Stmts, deflateInit2Ann, deflateTU_fn_deflateInit2_, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.take, List.drop]
  simp only [di2Regs3]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  wr_arrow sh.s2
  rw [vcExprR_binary_mk, vcExprR_cast_mk]
  rd_arrow sh.s2 , hlb
  vc_steps
  refine vcCast_of_pure (rv := .int .u64 (BitVec.ofNat 64 (2 ^ n))) ?_ ?_
  · simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
    have hn' := hn; generalize n = k at hn' ⊢; revert k; decide
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u64.usualArith IntKind.i32 = IntKind.u64 from rfl]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  eq2z sh , "pending_buf_size" , hz
  intro m2 sh2 z2
  dsimp only at sh2 ⊢
  refine hK m2 _ z2 ?_ sh2
  have hn' := hn; generalize n = k at hn' ⊢; revert k; decide

end Zlib.Proof
