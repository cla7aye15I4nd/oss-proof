import Zlib.Proof.Deflate.Blocks.Rle.TallyDist

/-!
# `deflate_rle` `_tr_tally_dist`: `dist--` and the `dyn_ltree` / `dyn_dtree` index expressions
(`Zlib.Proof.DeflateBlocksRleTallyDist2`)
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

theorem rl_dist_dec {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {gEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hl : r.lookup "dist" = some (.int .u16 (BitVec.ofNat 16 1), CTy.typedef "ush" (CTy.int IntKind.u16)))
    (hk : K (SymState.mk (RegEnv.set r "dist" (.int .u16 (BitVec.ofNat 16 0)) (CTy.typedef "ush" (CTy.int IntKind.u16)))
      stk m os) ["dist"] []) :
    vcExprDiscard prog cfg contracts gEnv { regs := r, stack := stk, mem := m, os := os } [] []
      (.incDec .postDec (.var "dist")) K := by
  rw [vcExprDiscard_incDec_mk, vcExprR_incDec_var_mk, hl, vcIncDecVarCont_some]
  refine ⟨List.not_mem_nil, Val.noConfusion, rfl, ?_⟩
  unfold vcBinary vcIntBinOp; dsimp only [CTy.intKind?, CTy.unqual, CTy.decay]
  rw [show IntKind.u16.usualArith IntKind.i32 = .i32 from rfl]
  refine ⟨fun _ => by first | rfl | decide, ?_⟩
  refine vcCast_int_pure (k2 := .u16) rfl ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv; exact hk

theorem rl_dcode0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {cfg : PointerConfig}
    {contracts : ContractEnv} {r : RegEnv} {m : Mem} {os : OSState}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hl : r.lookup "dist" = some (.int .u16 (BitVec.ofNat 16 0), CTy.typedef "ush" (CTy.int IntKind.u16)))
    (hdc_none : r.lookup "_dist_code" = none)
    (hk : K (.int .u8 (BitVec.ofNat 8 0)) (.int .u8) { regs := r, stack := [], mem := m, os := os } [] []) :
    vcExprR prog cfg contracts gEnv { regs := r, stack := [], mem := m, os := os } [] []
      (.paren (.cond (.binary .lt (.paren (.var "dist")) (.lit 256))
        (.index (.var "_dist_code") (.var "dist"))
        (.index (.var "_dist_code") (.binary .add (.lit 256) (.paren (.binary .shr (.paren (.var "dist")) (.lit 7))))))) K := by
  obtain ⟨b_dc, blk_dc, hlu_dc, hm0_dc, hro_dc, _, hsz_dc, _, _, hrd_dc⟩ := h._dist_code_prop
  have hm_dc : m.blocks b_dc = some blk_dc := libGlobals_ro_block_eq h hlib hm0_dc hro_dc
  have hsz_el : sizeofTy prog.tags (CTy.const_ (.typedef "uch" (.int .u8))) = 1 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u8
  obtain ⟨bv0, hrv0, hbv0, _⟩ := hrd_dc 0 (by decide)
  have hbv0' : bv0 = BitVec.ofNat 8 0 := by rw [hbv0]; decide
  subst hbv0'
  rw [vcExprR_paren_mk, vcExprR_cond_mk, vcExprR_binary_mk, vcExprR_paren_mk]
  refine vcR_var hl rfl Val.noConfusion ?_
  rw [vcExprR_lit_mk]; unfold vcBinary vcIntBinOp
  dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
  rw [show IntKind.u16.usualArith IntKind.i32 = .i32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by first | rfl | decide))]
  dsimp only [vcBranch, vcTruthy]
  refine ⟨fun _ => ?_, fun hc => absurd (by decide) hc⟩
  refine vcExprR_arr_elem (baseOff := 0) (idx := 0) (el := CTy.const_ (.typedef "uch" (.int .u8))) (elemSz := 1)
    rfl hsz_el (by decide) hm_dc (by omega) (by omega)
    (vcExprR_var_global_array hdc_none rfl hlu_dc ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (vcR_var hl rfl Val.noConfusion ⟨rfl, rfl, rfl, .u16, _, rfl, rfl⟩)
    (by rw [readVal_eq_of_blocks_eq prog.tags (hm_dc.trans hm0_dc.symm)]; exact hrv0) hk

/-- The `_length_code[len] + 256 + 1` literal/length slot of the match length `ml`. -/
def rlLIdx (ml : Nat) : Nat := (BitVec.ofInt 8 Zlib.Tables.treesH_vals__length_code[ml - 3]!).toNat + 257

theorem rle_tally_dist_tail_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {Kb : ContPost}
    {r : RegEnv} {m3 : Mem} {os : OSState} {stBid : BlockId} {sblk : Machine.Block} {ml oldL oldD : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m3 os)
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hdc_none : r.lookup "_dist_code" = none) (hlc_none : r.lookup "_length_code" = none)
    (hsb : m3.blocks stBid = some sblk) (hk0 : sblk.kind = .heap) (hrw : sblk.perm = .rw) (hsz : 5968 ≤ sblk.size)
    (hba : sblk.baseAddr.toNat % 8 = 0) (h3 : 3 ≤ ml) (h258 : ml ≤ 258)
    (hrdL : Sem.readVal prog.tags m3 stBid (Int64.ofNat (212 + 4 * rlLIdx ml + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldL))) (hL : oldL + 1 < 65536)
    (hrdD : Sem.readVal prog.tags m3 stBid (Int64.ofNat (2504 + 4 * 0 + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldD))) (hD : oldD + 1 < 65536)
    (hres : ∀ m5, BlkMut m3 m5 stBid
        (fun i => (212 + 4 * rlLIdx ml ≤ i ∧ i < 212 + 4 * rlLIdx ml + 2) ∨ (2504 ≤ i ∧ i < 2506)) →
      Sem.readVal prog.tags m5 stBid (Int64.ofNat (212 + 4 * rlLIdx ml + 0)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (oldL + 1))) →
      Sem.readVal prog.tags m5 stBid (Int64.ofNat (2504 + 4 * 0 + 0)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (oldD + 1))) →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv huffRetTy Kb
        { regs := ("dist", .int .u16 (BitVec.ofNat 16 0), CTy.typedef "ush" (CTy.int IntKind.u16)) ::
            ("len", .int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) :: r,
          stack := [], mem := m5, os := os } [rlBflushStmt]) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv huffRetTy Kb
      { regs := ("dist", .int .u16 (BitVec.ofNat 16 1), CTy.typedef "ush" (CTy.int IntKind.u16)) ::
          ("len", .int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) :: r,
        stack := [], mem := m3, os := os }
      [.expr (.incDec .postDec (.var "dist")), rlLtreeInc, rlDtreeInc, rlBflushStmt] := by
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine rl_dist_dec (by simp only [RegEnv.lookup_cons, beq_self_eq_true, ↓reduceIte]) ?_
  have hset : RegEnv.set (("dist", .int .u16 (BitVec.ofNat 16 1), CTy.typedef "ush" (CTy.int IntKind.u16)) ::
      ("len", .int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) :: r) "dist"
      (.int .u16 (BitVec.ofNat 16 0)) (CTy.typedef "ush" (CTy.int IntKind.u16)) =
      ("dist", .int .u16 (BitVec.ofNat 16 0), CTy.typedef "ush" (CTy.int IntKind.u16)) ::
        ("len", .int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) :: r := by
    simp [RegEnv.set_cons]
  rw [hset]
  let rD : RegEnv := ("dist", .int .u16 (BitVec.ofNat 16 0), CTy.typedef "ush" (CTy.int IntKind.u16)) ::
    ("len", .int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) :: r
  have hs_rD : RegEnv.lookup rD "s" = some (.ptr stBid 0, huffSPtrTy) := by
    simp only [rD, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_r
  have hd_l : RegEnv.lookup rD "dist" = some (.int .u16 (BitVec.ofNat 16 0), CTy.typedef "ush" (CTy.int IntKind.u16)) := by
    simp only [rD, RegEnv.lookup_cons, beq_self_eq_true, ↓reduceIte]
  have hl_l : RegEnv.lookup rD "len" = some (.int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) := by
    simp only [rD, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte, beq_self_eq_true]
  have hdc_rD : RegEnv.lookup rD "_dist_code" = none := by
    simp only [rD, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hdc_none
  have hlc_rD : RegEnv.lookup rD "_length_code" = none := by
    simp only [rD, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hlc_none
  show vcStmtListGen true prog zlibPointerConfig contracts gEnv huffRetTy Kb
    { regs := rD, stack := [], mem := m3, os := os } [rlLtreeInc, rlDtreeInc, rlBflushStmt]
  -- `s->dyn_ltree[_length_code[len] + LITERALS + 1].Freq++`
  rw [vcStmtListGen_cons_mk]; unfold rlLtreeInc; rw [vcStmtGen_expr_mk]
  obtain ⟨b_lc, blk_lc, hlu_lc, hm0_lc, hro_lc, _, hsz_lc, _, _, hrd_lc⟩ := h._length_code_prop
  have hm3_lc : m3.blocks b_lc = some blk_lc := libGlobals_ro_block_eq h hlib hm0_lc hro_lc
  obtain ⟨bv_lc, hrv_lc0, hbv_lc_eq, hbv_lt⟩ := hrd_lc (ml - 3) (by omega)
  have hsz_ct : sizeofTy prog.tags (.structTy "ct_data_s") = 4 := by rw [h.prog_tags_eq]; exact sizeofTy_ct_data_s
  have hlidx : rlLIdx ml = bv_lc.toNat + 257 := by unfold rlLIdx; rw [hbv_lc_eq]
  have hlidx_lt : rlLIdx ml < 286 := by omega
  refine vcD_ctData_inc_u16 (baseOff := 212) (idx := rlLIdx ml) (foff := 0) (oldV := oldL)
    h.prog_tags_eq rfl hsz_ct hsb hrw (by omega) (by decide) (by omega) (by omega)
    (Or.inl ⟨rfl, Or.inr rfl, rfl⟩) hL
    (vcExprR_arrow_array h.prog_tags_eq hs_rD hsb fd_dyn_ltree rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (by
      have hsz_u8 : sizeofTy prog.tags (CTy.const_ (.typedef "uch" (.int .u8))) = 1 := by
        rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u8
      rw [vcExprR_binary_mk, vcExprR_binary_mk]
      refine vcExprR_arr_elem (baseOff := 0) (idx := ml - 3) (el := CTy.const_ (.typedef "uch" (.int .u8)))
        (elemSz := 1) rfl hsz_u8 (by decide)
        hm3_lc (by omega) (by omega) (vcExprR_var_global_array hlc_rD rfl hlu_lc ⟨rfl, rfl, rfl, rfl, rfl⟩)
        (vcR_var hl_l rfl Val.noConfusion ⟨rfl, rfl, rfl, .u8, _, rfl, by
          show ((BitVec.ofNat 8 (ml - 3)).toNat : Int) = _
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]⟩)
        (by rw [Nat.zero_add, Nat.one_mul, readVal_eq_of_blocks_eq prog.tags (hm3_lc.trans hm0_lc.symm)]; exact hrv_lc0) ?_
      rw [vcExprR_lit_mk]
      refine vcBin_i32_arith (a := (bv_lc.toNat : Int)) (b := 256) (res := ((bv_lc.toNat + 256 : Nat) : Int))
        (Or.inl ⟨rfl, by omega⟩) rfl rfl rfl
        (by simp [valIntNum, show IntKind.u8.signed = false from rfl])
        rfl (by omega) (by decide) (by omega) ?_
      rw [vcExprR_lit_mk]
      refine vcBin_i32_arith (a := ((bv_lc.toNat + 256 : Nat) : Int)) (b := 1) (res := (rlLIdx ml : Int))
        (Or.inl ⟨rfl, by omega⟩) rfl rfl rfl
        (by dsimp only [valIntNum, IntKind.signed]; exact bv32_ti_ofNat (n := bv_lc.toNat + 256) (by omega))
        rfl (by omega) (by decide) (by omega) ?_
      exact ⟨rfl, rfl, rfl, .i32, _, rfl, by
        dsimp only [IntKind.signed]; exact bv32_ti_ofNat (n := rlLIdx ml) (by omega)⟩)
    hrdL (fun m4 hbm34 hrd4 => ?_)
  dsimp only at hbm34 ⊢
  -- `s->dyn_dtree[d_code(dist)].Freq++` with `dist = 0`
  rw [vcStmtListGen_cons_mk]; unfold rlDtreeInc; rw [vcStmtGen_expr_mk]
  obtain ⟨sblk4, hsb4, hms4, _⟩ := hbm34.blkRel sblk hsb
  have hlib4 := hbm34.libGlobalsOk hsb hk0 hlib
  have hrdD4 : Sem.readVal prog.tags m4 stBid (Int64.ofNat (2504 + 4 * 0 + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldD)) := by
    rw [hbm34.readVal_nat_unchanged hsb (by omega) (fun j hj => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hrdD
  refine vcD_ctData_inc_u16 (baseOff := 2504) (idx := 0) (foff := 0) (oldV := oldD)
    h.prog_tags_eq rfl hsz_ct hsb4 (hms4.2.2.1.trans hrw) (by rw [hms4.2.2.2.2]; omega) (by decide)
    (by rw [hms4.1]; omega) (by omega) (Or.inl ⟨rfl, Or.inr rfl, rfl⟩) hD
    (vcExprR_arrow_array h.prog_tags_eq hs_rD hsb4 fd_dyn_dtree rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (rl_dcode0 h hlib4 hd_l hdc_rD ⟨rfl, rfl, rfl, .u8, _, rfl, rfl⟩)
    hrdD4 (fun m5 hbm45 hrd5 => ?_)
  dsimp only at hbm45 ⊢
  refine hres m5 ((hbm34.trans hbm45).mono (fun i hi => by
    rcases hi with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩)) ?_ hrd5
  rw [hbm45.readVal_nat_unchanged hsb4 (by omega) (fun j hj => by
    rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
  exact hrd4

end Zlib.Proof
