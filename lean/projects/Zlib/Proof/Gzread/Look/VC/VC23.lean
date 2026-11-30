import Zlib.Proof.Gzread.Look.VC.VC16

/-! # `gz_look`, raw copy: `if (state->x.have < strm->avail_in) gz_error(state, Z_DATA_ERROR, "position overflow");`
(`Zlib.Proof.GzreadLookVC23`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem vcBinary_u32_u32_lt_look {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : BitVec 32} {t1 t2 : CTy}
    (ht1 : t1.intKind? = some .u32) (ht2 : t2.intKind? = some .u32) {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd .lt (a.toNat : Int) (b.toNat : Int) then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .lt (.int .u32 a) t1 (.int .u32 b) t2 K := by
  have hua : IntKind.u32.usualArith IntKind.u32 = .u32 := rfl
  unfold vcBinary; rw [ht1, ht2]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact ⟨trivial, hk⟩

theorem coerceCallArgs_gz_error_m3 {m : Mem} (gzBid sb : BlockId) {stateTy : CTy} :
    Sem.coerceCallArgs m (Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) false
      [(.ptr gzBid 0, stateTy), (.int .i32 (BitVec.ofInt 32 (-3)), .int .i32), (.ptr sb 0, .ptr (.const_ (.int .i8)))] =
      some [.ptr gzBid 0, .int .i32 (BitVec.ofInt 32 (-3)), .ptr sb 0] := by
  dsimp only [Zlib.Gzlib.gzlibTU_fn_gz_error, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, valIntNum,
    Sem.ofIntCast, IntKind.signed, IntKind.bits, List.map, List.zip, List.length]
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]; rfl

abbrev gzLookOvfStr : String := "position overflow"

theorem gzLook_overflow {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {c2 : CallContract} {m : Mem} {os : OSState} {gz : BlockId}
    {fvals : FieldVals} {r a : BitVec 32}
    (hc2 : contracts "gz_error" = some c2) (hsym2 : c2.sym = "gz_error") (hret2 : c2.retTy = .void)
    (hpt2 : c2.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva2 : c2.variadic = false)
    (hfs : StructAt prog.tags m gz 0 gzFileSchema true fvals) (hvh : fvals "have" = some (.int .u32 r))
    (hav : readField? prog.tags m (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "avail_in" = some (.int .u32 a))
    (HT : r.toNat < a.toNat →
      ∀ (hsz : gzLookOvfStr.utf8ByteSize + 1 < ptrDiffLimit) (sb : BlockId) (hle : m.nextBlock ≤ sb) (base : UInt64),
        c2.pre (allocAt m sb hle (gzLookOvfStr.utf8ByteSize + 1) 1 .ro .global base
            (fun i => .byte ((gzLookOvfStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os
          [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-3)), .ptr sb 0] ∧
        ∀ rv m'' os'', c2.post (allocAt m sb hle (gzLookOvfStr.utf8ByteSize + 1) 1 .ro .global base
            (fun i => .byte ((gzLookOvfStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os
            [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-3)), .ptr sb 0] rv m'' os'' →
          vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
            { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
                ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m'', os := os'' } (gzLookBodyList.drop 10))
    (HE : ¬ r.toNat < a.toNat →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os } (gzLookBodyList.drop 10)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os } (gzLookBodyList.drop 9) := by
  dsimp only [gzLookBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gz_look] at HT HE ⊢
  simp only [List.drop] at HT HE ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  unfold vcExprR
  refine vcExprR_member_arrow_gzFile h rfl (by decide) hfs
    (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) (by decide) (fun _ hp => by cases hp) hvh ?_
  refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "avail_in") (stTag := "z_stream_s")
    (pty := gzLookStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
    (b := gz) (off := Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) (v := .int .u32 a)
    (zStreamLayoutOK_of_init h) rfl (hrf := hav) (hk := ?_)
  refine vcBinary_u32_u32_lt_look rfl rfl ?_
  by_cases hlt : r.toNat < a.toNat
  · have hc : Sem.cmpOrd .lt (r.toNat : Int) (a.toNat : Int) = true := by simp [Sem.cmpOrd]; omega
    simp only [hc, ↓reduceIte]
    refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcStmtGen_expr_mk]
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
    rw [vcExprR_strLit_mk]
    refine ⟨by decide, fun sb hle base => ?_⟩
    unfold vcCallArgs
    simp only [List.nil_append, List.cons_append, CTy.decay]
    rw [hpt2, hva2]; erw [coerceCallArgs_gz_error_m3]
    dsimp only
    obtain ⟨hp2, hk2⟩ := HT hlt (by decide) sb hle base
    refine ⟨hp2, fun rv2 m'' os'' hpo2 => ?_⟩
    try dsimp only
    exact hk2 rv2 m'' os'' hpo2
  · have hc : Sem.cmpOrd .lt (r.toNat : Int) (a.toNat : Int) = false := by simp [Sem.cmpOrd]; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    refine vcBranch_int_eq_zero rfl ?_
    exact HE hlt

end Zlib.Proof
