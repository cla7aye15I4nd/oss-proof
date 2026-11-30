import Zlib.Proof.Gzwrite.Wr.SmallA
import Zlib.Proof.Gzwrite.PtrArith
import Zlib.Proof.Gzread.StrmLayout

/-! # `gz_write`, small-write loop body, part 2 (`Zlib.Proof.GzwriteWrSmallB`)

`have = (unsigned)((next_in + avail_in) - in); copy = state->size - have; if (copy > len) copy = (unsigned)len;`
with the tight input clause: `have = o + a ≤ size`, `copy = min(size - have, len)`. -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Read of `state->strm.fld` for any non-aggregate `z_stream_s` field. -/
theorem gzww_vcExprR_member_arrow_strm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {x fld : String} {b : BlockId} {vals : FieldVals}
    {fd : FieldDesc} {v : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop} (h : InitLibzAllProps prog gEnv m0 os0)
    (hx : r.lookup x = some (.ptr b 0, .typedef "gz_statep" (.ptr gzStateAnonTy))) (hnmv : x ∉ mv)
    (hs : StructAt prog.tags m b 136 zStreamSchema true vals) (hf : zStreamSchema.field? fld = some fd)
    (hna : isNonAggRvalTy fd.ty = true)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (Int64.toInt 136 + fd.off)).toInt ∨
      (Int64.ofInt (Int64.toInt 136 + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hv : vals fld = some v) (hk : K v fd.ty.decay { regs := r, stack := stk, mem := m, os := os } mv mh) :
    vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh
      (.member (.arrow (.var x) "strm") fld) K := by
  unfold vcExprR; unfold vcExprL; unfold vcExprR; rw [hx]; refine ⟨rfl, hnmv, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [fieldLayout?_gzStateAnon_of_field h (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)]
  dsimp only; rw [gzStrm_fieldLayout h hf]
  have h136 : Int64.ofInt (Int64.toInt 0 + (136 : Nat)) = (136 : Int64) := rfl; rw [h136]
  exact StructAt.vc_read_match (s := { regs := r, stack := stk, mem := m, os := os }) hs hf hna hmh hv hk

theorem gzww_vcCast_i64_u32 {m : Mem} {ty : CTy} (hty : ty.unqual = .int .u32) {v : BitVec 64}
    {K : Val → CTy → Prop} (hk : K (.int .u32 (BitVec.ofInt 32 v.toInt)) ty) : vcCast m ty (.int .i64 v) K :=
  vcCast_int hty (by simpa only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, ↓reduceIte] using hk)

/-- The small-loop body statements from `memcpy` on. -/
def gzwwSmallBodyRest5 (L : Nat → Option LoopAnn) : List AnnStmt :=
  match gzwwSmallBody L with
  | .block ss => ss.drop 5
  | _ => []

theorem gzww_small_s2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {L : Nat → Option LoopAnn}
    {P : GzwwHeadRel} (hl0 : L 0 = some (gzwwSmallAnn prog.tags P))
    {bufPtr : Val} {l len : BitVec 64} {roomV : Val} {m1 : Mem} {oss : OSState} {k' : ContPost}
    {gz ib : BlockId} {blk : Block} {sz o a : Nat}
    (hsat0 : StructAt prog.tags m1 gz 0 gzStateSchema true FieldVals.empty)
    (hz0 : StructAt prog.tags m1 gz 136 zStreamSchema true FieldVals.empty)
    (hinb : GzwwInBuf prog.tags m1 gz ib sz o a)
    (hin : readField? prog.tags m1 (.ptr gz 0) "gz_state" "in" = some (.ptr ib 0))
    (hszf : readNatField? prog.tags m1 (.ptr gz 0) "gz_state" "size" = some sz)
    (hblk : m1.blocks ib = some blk) (h2sz : 2 * sz ≤ blk.size)
    (H3 : ∀ hv cp : BitVec 32, hv.toNat = o + a → cp.toNat = min (sz - (o + a)) l.toNat →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k'
        { regs := gzwwSRegs gz bufPtr l len roomV (.int .u32 hv) (.int .u32 cp), stack := [], mem := m1, os := oss }
        (gzwwSmallBodyRest5 L)) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k'
      { regs := gzwwSRegs gz bufPtr l len roomV .undef .undef, stack := [], mem := m1, os := oss }
      (gzwwSmallBodyRest2 L) := by
  obtain ⟨hav, hni, hoa, _, _⟩ := hinb
  have hok_g := gzStateLayoutOK_of_init h
  have hok_s := zStreamLayoutOK_of_init h
  have hz := (hz0.withField (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)
      (readVal_of_readField?_schema hok_s rfl (by gz_schema_field_tac) hni)).withField
    (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
      (readVal_u32_of_readNatField?_schema hok_s rfl (by gz_schema_field_tac) rfl hav).2
  have hsat := (hsat0.withField (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
      (readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac) hin)).withField
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
      (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl hszf).2
  have hav_lt := readNatField?_u32_lt hok_s rfl (by gz_schema_field_tac) rfl hav
  have hav_nat : (BitVec.ofNat IntKind.u32.bits a).toNat = a := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hav_lt
  unfold gzwwSmallBodyRest5 gzwwSmallBody gzwwSmall at H3
  unfold gzwwSmallBodyRest2 gzwwSmallBody gzwwSmall
  dsimp only [gzwwRest6, gzwwCfg, gzwriteTU_fn_gz_write, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop] at H3 ⊢
  simp only [hl0, List.drop] at H3 ⊢
  -- have = (unsigned)((next_in + avail_in) - in);
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_paren_mk,
    vcExprR_binary_mk]
  refine gzww_vcExprR_member_arrow_strm h rfl (by decide) hz (by gz_schema_field_tac) rfl (fun _ hp => by cases hp)
    (by vc_field_vals_tac) ?_
  refine vcExprR_member_arrow_strm_avail_in h rfl (by decide) hz (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  dsimp only [CTy.decay]
  have hsz_lt := readNatField?_u32_lt hok_g rfl (by gz_schema_field_tac) rfl hszf
  have hel : max 1 (sizeofTy prog.tags (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).const_) = 1 := by
    rw [← sizeofTy_unqual]; show max 1 (sizeofTy prog.tags (.int .u8)) = 1; rw [sizeofTy_int]; rfl
  have hav32 : (BitVec.ofNat IntKind.u32.bits a : BitVec 32).toNat = a := hav_nat
  refine vcBinary_ptr_add_byte_u32 rfl hel hblk (by simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt hav_lt]; omega) ?_
  gz_read h, hsat, "in"
  rw [show (Val.ptr ib 0) = Val.ptr ib (Int64.ofNat 0) from rfl]
  refine vcBinary_ptr_sub_byte hel hblk (by simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt hav_lt]; omega) (by omega) ?_
  refine gzww_vcCast_i64_u32 rfl ?_
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
    ↓reduceIte, Sem.assignOpToBin?]
  refine ⟨rfl, gzww_vcCast_u32_u32 rfl ⟨vst_int _, gzww_vcBindVal_u32 fun hv hhv => ?_⟩⟩
  have hhvN : hv.toNat = o + a := by
    rw [hhv]
    simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt hav_lt]
    have e1 : (BitVec.ofInt 64 (((o + a : Nat) : Int) - ((0 : Nat) : Int))).toInt = ((o + a : Nat) : Int) := by
      rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [e1, BitVec.toNat_ofInt]; omega
  dsimp only [RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, Bool.false_eq_true]
  -- copy = state->size - have;
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_binary_mk]
  gz_read h, hsat, "size"
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine gzww_vcBinary_u32_sub_t rfl ?_
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
    ↓reduceIte, Sem.assignOpToBin?]
  refine ⟨rfl, gzww_vcCast_u32_u32 rfl ⟨vst_int _, gzww_vcBindVal_u32 fun cp0 hcp0 => ?_⟩⟩
  have hcp0N : cp0.toNat = sz - (o + a) := by
    rw [hcp0]
    show (BitVec.ofNat 32 sz - hv).toNat = sz - (o + a)
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hhvN, Nat.mod_eq_of_lt hsz_lt]; omega
  dsimp only [RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, Bool.false_eq_true]
  -- if (copy > len) copy = (unsigned)len;
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine gzww_vcBinary_u32_u64_gt rfl (fun hlt => ?_) (fun hge => ?_)
  · refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcDiscardAssignVarCont_some, vcExprR_cast_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    refine GzwriteApi.gzwa_vcCast_u64_u32 rfl ?_
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
      ite_bool_false, ↓reduceIte, Sem.assignOpToBin?]
    refine ⟨rfl, gzww_vcCast_u32_u32 rfl ⟨vst_int _, gzww_vcBindVal_u32 fun v1 hv1 => ?_⟩⟩
    dsimp only [RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    refine H3 hv v1 hhvN ?_
    rw [hv1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · refine vcBranch_int_eq_zero rfl ?_
    exact H3 hv cp0 hhvN (by omega)

end Zlib.Proof.GzwriteWr
