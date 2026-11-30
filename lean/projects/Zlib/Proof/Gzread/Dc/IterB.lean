import Zlib.Proof.Gzread.Dc.IterA
import Zlib.Proof.Gzread.Look.VC.VC16

/-! # `gz_decomp` iteration, segment (b):
`if (strm->avail_in == 0) { if (!state->again) gz_error(state, Z_BUF_ERROR, "unexpected end of file"); break; }`
(`Zlib.Proof.GzreadDcIterB`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_coerceCallArgs_gz_error_m5 {m : Mem} (gzBid sb : BlockId) {stateTy : CTy} :
    Sem.coerceCallArgs m (Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) false
      [(.ptr gzBid 0, stateTy), (.int .i32 (BitVec.ofInt 32 (-5)), .int .i32), (.ptr sb 0, .ptr (.const_ (.int .i8)))] =
      some [.ptr gzBid 0, .int .i32 (BitVec.ofInt 32 (-5)), .ptr sb 0] := by
  dsimp only [Zlib.Gzlib.gzlibTU_fn_gz_error, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, valIntNum,
    Sem.ofIntCast, IntKind.signed, IntKind.bits, List.map, List.zip, List.length]
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]; rfl

theorem gzd_exitBlockR (gz : BlockId) (had ret : Val) (m : Mem) (os : OSState) (r0 : Val) :
    ({ regs := gzrDecompRegs gz had ret, stack := [], mem := m, os := os } : SymState).exitBlock
      (gzrDecompRegs gz had r0).length ([] : Env).length =
      { regs := gzrDecompRegs gz had ret, stack := [], mem := m, os := os } := by
  rw [symState_exitBlock_mk]; rfl

abbrev gzdEofStr : String := "unexpected end of file"

theorem gzd_bv_ofInt_beq_zero {ag : Int} (h1 : -2 ^ 31 ≤ ag) (h2 : ag < 2 ^ 31) :
    (BitVec.ofInt 32 ag == 0) = decide (ag = 0) := by
  by_cases h0 : ag = 0
  · subst h0; rfl
  · have hne : BitVec.ofInt 32 ag ≠ 0 := fun hz => h0 (by
      have := congrArg BitVec.toInt hz
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at this; simpa using this)
    have hb : (BitVec.ofInt 32 ag == 0) = false := beq_eq_false_iff_ne.mpr hne
    rw [hb]; simp [h0]

/-- Segment (b). `HN`: `avail_in != 0`; `HA`: `avail_in == 0` with `again != 0` (break); `HE`: `again == 0`
(`gz_error` with the string literal, then break). -/
theorem gzd_segB {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c2 : CallContract} {K : ContPost} {gz : BlockId} {had ret : Val}
    {m : Mem} {os : OSState} {a : Nat} {vals : FieldVals} {ag : Int}
    (hc2 : contracts "gz_error" = some c2) (hsym2 : c2.sym = "gz_error") (hret2 : c2.retTy = .void)
    (hpt2 : c2.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva2 : c2.variadic = false)
    (hav : readField? prog.tags m (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "avail_in" = some (.int .u32 (BitVec.ofNat 32 a))) (ha : a < 2 ^ 32)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals)
    (hvag : vals "again" = some (.int .i32 (BitVec.ofInt 32 ag))) (hag1 : -2 ^ 31 ≤ ag) (hag2 : ag < 2 ^ 31)
    (HN : a ≠ 0 → vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrDecompRegs gz had ret, stack := [], mem := m, os := os } (gzdIterList.drop 2))
    (HA : a = 0 → ag ≠ 0 → K.onBreak { regs := gzrDecompRegs gz had ret, stack := [], mem := m, os := os })
    (HE : a = 0 → ag = 0 → ∀ (hsz : gzdEofStr.utf8ByteSize + 1 < ptrDiffLimit) (sb : BlockId) (hle : m.nextBlock ≤ sb)
      (base : UInt64),
      c2.pre (allocAt m sb hle (gzdEofStr.utf8ByteSize + 1) 1 .ro .global base
          (fun i => .byte ((gzdEofStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os
        [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-5)), .ptr sb 0] ∧
      ∀ rv m'' os'', c2.post (allocAt m sb hle (gzdEofStr.utf8ByteSize + 1) 1 .ro .global base
          (fun i => .byte ((gzdEofStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os
          [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-5)), .ptr sb 0] rv m'' os'' →
        K.onBreak { regs := gzrDecompRegs gz had ret, stack := [], mem := m'', os := os'' }) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrDecompRegs gz had ret, stack := [], mem := m, os := os } (gzdIterList.drop 1) := by
  dsimp only [gzdIterList, gzrDecompLoopBody, gzrDecompBodyList, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, gzrDecompCfg, gzreadTU_fn_gz_decomp] at HN ⊢
  simp only [List.drop, ↓reduceIte] at HN ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  unfold vcExprR
  refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "avail_in") (stTag := "z_stream_s")
    (pty := gzLookStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
    (b := gz) (off := Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) (v := .int .u32 (BitVec.ofNat 32 a))
    (zStreamLayoutOK_of_init h) rfl (hrf := hav) (hk := ?_)
  rw [vcExprR_lit_mk]
  refine vcBinary_u32_lit_cmp (n := 0) (Or.inl rfl) ha (by decide) rfl ?_
  by_cases h0 : a ≠ 0
  · have hc0 : Sem.cmpOrd .eq (a : Int) ((0 : Nat) : Int) = false := by simp [Sem.cmpOrd, h0]
    rw [hc0]
    refine vcBranch_int_eq_zero rfl ?_
    exact HN h0
  have h0' : a = 0 := Classical.byContradiction h0
  have hc0 : Sem.cmpOrd .eq (a : Int) ((0 : Nat) : Int) = true := by simp [Sem.cmpOrd, h0']
  rw [hc0]
  refine vcBranch_int_ne_zero (by decide) ?_
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_unary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "again" = some _)
    (by decide) (fun _ hp => by cases hp) hvag ?_
  rw [vcUnary_int_mk .logNot .i32 (BitVec.ofInt 32 ag)]
  refine ⟨trivial, ?_⟩
  dsimp only [vcUnBody]
  by_cases hg : ag = 0
  · subst hg
    refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcStmtGen_expr_mk]
    unfold vcExprDiscard
    unfold vcExprR
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_error ?_
    simp only [CTy.unqual]
    rw [hc2]
    refine ⟨hsym2, by rw [hret2]; rfl, by rw [hpt2], by rw [hva2]; rfl, ?_⟩
    unfold vcCallArgs
    unfold vcExprR; dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    unfold vcCallArgs
    refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
    unfold vcCallArgs
    rw [vcExprR_strLit_mk]
    refine ⟨by decide, fun sb hle base => ?_⟩
    unfold vcCallArgs
    simp only [List.nil_append, List.cons_append, CTy.decay]
    rw [hpt2, hva2]; erw [gzd_coerceCallArgs_gz_error_m5]
    dsimp only
    obtain ⟨hp2, hk2⟩ := HE h0' rfl (by decide) sb hle base
    refine ⟨hp2, fun rv2 m'' os'' hpo2 => ?_⟩
    try dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
    dsimp only
    rw [gzd_exitBlockR]
    exact hk2 rv2 m'' os'' hpo2
  · have hne : BitVec.ofInt 32 ag ≠ 0 := fun hz => hg (by
      have := congrArg BitVec.toInt hz
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at this; simpa using this)
    refine vcBranch_int_eq_zero (by
      split
      · rename_i hc; exact absurd (beq_iff_eq.mp hc) hne
      · rfl) ?_
    rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
    dsimp only
    rw [gzd_exitBlockR]
    exact HA h0' hg

end Zlib.Proof.GzreadDc
