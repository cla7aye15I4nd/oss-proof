import Zlib.Proof.Inflate.Main.Macros

/-!
# `Zlib.Proof.InflateMainMsgLit` — G29b: the `msg` literal is a C string

`vc_bad_msgS`: `vc_bad_msg` (`strm->msg = "…"; state->mode = BAD; break;`) whose `break`
continuation also gets `CString s'.mem (.ptr bid 0)` for the literal's fresh block (from the
literal's bytes: `str.toUTF8` then a `0` at index `utf8ByteSize`, `ifl_strlen_of_zero`).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (CodeVal CodeCellAt u8ConstPtrTy strmParamTy infStatePtrTy
  vcStmtGen_doWhileZero)

private theorem ifl_allocAt_roExt (m : Mem) (bid : BlockId) (hle : m.nextBlock ≤ bid)
    (sz al : Nat) (base : UInt64) (init : Nat → MemByte)
    (hsz : sz < ptrDiffLimit) (hal : al > 0) (hba : base.toNat % al = 0) :
    ROExt m (allocAt m bid hle sz al .ro .global base init hsz hal hba) := by
  refine ⟨by rw [allocAt_nextBlock]; exact Nat.le_trans hle (Nat.le_succ bid),
    fun b hb => allocAt_blocks_ne m bid hle sz al .ro .global base init hsz hal hba
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hle)),
    fun b blk hge hs => ?_⟩
  by_cases heq : b = bid
  · subst heq; rw [allocAt_blocks_eq] at hs; injection hs with hblk; subst hblk; exact ⟨rfl, rfl⟩
  · rw [allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ heq, m.fresh b hge] at hs; cases hs

/-- A block whose bytes are all initialized and contain a `0` has a C string at offset 0. -/
theorem ifl_strlen_of_zero {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk)
    (hby : ∀ i < blk.size, ∃ u, blk.bytes i = .byte u) (hz : ∃ j < blk.size, blk.bytes j = .byte 0) :
    ∃ len, m.strlenAt b 0 = some len := by
  obtain ⟨j, hj, hj0⟩ := hz
  unfold Mem.strlenAt; rw [hb]
  have h0 : (0 : Int64).toInt = 0 := rfl
  have hg : (0 ≤ (0 : Int64).toInt && decide ((0 : Int64).toInt.toNat ≤ blk.size)) = true := by
    simp [h0]
  dsimp only [bind, Option.bind, pure, Pure.pure, guard]
  have hrec : ∀ rem pos, pos + rem = j → ∃ len, Mem.strlenAt.go blk 0 pos = some len := by
    intro rem
    induction rem with
    | zero =>
      intro pos hsum
      have hpj : pos = j := by omega
      subst hpj
      unfold Mem.strlenAt.go
      simp only [hj, ↓reduceDIte, hj0]
      exact ⟨_, rfl⟩
    | succ r ih =>
      intro pos hsum
      unfold Mem.strlenAt.go
      have hlt : pos < blk.size := by omega
      simp only [hlt, ↓reduceDIte]
      obtain ⟨u, hu⟩ := hby pos hlt
      rw [hu]
      split
      · exact ⟨_, rfl⟩
      · exact ih (pos + 1) (by omega)
      · rename_i _ hne2; exact False.elim (hne2 u rfl)
  simpa [h0, hg] using hrec j 0 (by omega)

theorem vc_bad_msgS {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {str : String}
    (hsz_str : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hc : IfCore ctx rv sf sv s)
    (hk_brk : ∀ s' bid,
      IfCore ctx rv { sf with mode := BitVec.ofNat 32 M_BAD } sv s' →
      s'.os = s.os → s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s.mem.blocks bid = none → ctx.mIn.blocks bid = none →
      readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) →
      (∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) →
      CString s'.mem (.ptr bid 0) →
      k.onBreak s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      [ .expr (.assign .eq (.arrow (.var "strm") "msg")
          (.cast (.ptr (.const_ (.int .i8))) (.strLit str))),
        .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")),
        .breakStmt ] := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_strm : (mkIfRegs ctx rv).lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy) := rfl
  rw [hlu_strm]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl_msg : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "msg" =
      some (48, .ptr (.const_ (.int .i8))) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "msg" = some _)
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_msg]
  try dsimp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_cast_mk, vcExprR_strLit_mk]
  unfold vcStrLit
  refine ⟨hsz_str, fun bid hle base => ?_⟩
  let m1 := allocAt m bid hle (str.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz_str (by decide) (Nat.mod_one _)
  have hro1 : ROExt m m1 := ifl_allocAt_roExt m bid hle _ 1 base _ hsz_str (by decide) (Nat.mod_one _)
  have hc1 := hc.step_roExt hro1
  try dsimp only [vcCast, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, vcAssignPlaceFinish,
    Sem.assignOpToBin?]
  obtain ⟨sblk1, hsb1, hsp1, h0, hsize, hal1⟩ := hc1.strm_bounds
  have hsz := sblk1.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have ho48 : (Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int))).toInt = ctx.soff.toInt + 48 :=
    int64_ofInt_toInt (by omega) (by omega)
  have hsz_p : sizeofTy ctx.prog.tags (.ptr (.const_ (.int .i8))) = 8 := sizeofTy_ptr _ _
  have hal_p : alignofTy ctx.prog.tags (.ptr (.const_ (.int .i8))) = 8 := by
    unfold alignofTy alignofAux; rfl
  have hin48 : Mem.inBounds sblk1 (Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int)))
      (sizeofTy ctx.prog.tags (.ptr (.const_ (.int .i8)))) = true := by
    rw [inBounds_iff, ho48, hsz_p]; omega
  have hal48 : Mem.isAligned sblk1 (Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int)))
      (alignofTy ctx.prog.tags (.ptr (.const_ (.int .i8)))) = true := by
    rw [hal_p]
    unfold Mem.isAligned at hal1 ⊢
    rw [ho48]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal1 ⊢
    omega
  obtain ⟨m2, hwr_msg, hrd_msg, hmut_msg⟩ :=
    Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
      (off := Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int))) (ty := .ptr (.const_ (.int .i8)))
      (v := .ptr bid 0) hsb1 hsp1 hin48 hal48 rfl (Or.inr ⟨bid, 0, rfl⟩)
  have htn48 : (Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int))).toInt.toNat =
      ctx.soff.toInt.toNat + 48 := by rw [ho48]; omega
  rw [htn48, hsz_p] at hmut_msg
  have hc2 := hc1.step_sb_mut hmut_msg (by omega) (by omega) (Or.inl (by omega))
  refine ⟨⟨sblk1, hsb1⟩, (fun _ hp => by cases hp), Or.inr ⟨bid, 0, rfl⟩, ?_⟩
  rw [hwr_msg]
  try dsimp only
  have hlu_bad_r : (mkIfRegs ctx rv).lookup "BAD" = none := rfl
  have hlu_bad_s : ctx.stkEnv.lookup "BAD" = none := rfl
  have hlu_bad_g : ctx.baseEnv.lookup "BAD" = none := by
    simp only [IfCtx.baseEnv, List.cons_append, List.nil_append]
    rw [lookup_cons_ne _ (by decide)]
    exact ctx.h.base.gEnv_lookup_none "BAD" (by decide)
  have henum_bad : Sem.enumConst? ctx.prog.tags "BAD" = some ((M_BAD : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_BAD
  rw [vcStmtListGen_cons_mk]
  refine vc_set_mode hc2 hlu_bad_r hlu_bad_s hlu_bad_g henum_bad (by decide)
    (fun s3 hc3 hos3 hblk3 => ?_)
  rcases s3 with ⟨regs3, stk3, m3, os3⟩
  have hr3 : regs3 = mkIfRegs ctx rv := hc3.regs_eq
  have hs3 : stk3 = ctx.stkEnv := hc3.stack_eq
  subst hr3 hs3
  try dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
  have hbid_m : m.blocks bid = none := m.fresh bid hle
  have hbid_in : ctx.mIn.blocks bid = none :=
    ctx.mIn.fresh bid (Nat.le_trans hc.frame.next_le hle)
  obtain ⟨stblk0, hstb0, _⟩ := hc.base.st_meta
  obtain ⟨sblk0, hsb0, _⟩ := hc.strm_bounds
  have hbid_st : bid ≠ ctx.iw.stBid := by
    intro h; rw [h] at hbid_m; change m.blocks ctx.iw.stBid = none at hbid_m
    rw [hbid_m] at hstb0; cases hstb0
  have hbid_sb : bid ≠ ctx.sb := by
    intro h; rw [h] at hbid_m; change m.blocks ctx.sb = none at hbid_m
    rw [hbid_m] at hsb0; cases hsb0
  have hm3_bid : m3.blocks bid = m2.blocks bid := hblk3 bid hbid_st
  have hm2_bid : m2.blocks bid = m1.blocks bid := hmut_msg.2.1 bid hbid_sb
  have hrd_msg3 : readField? ctx.prog.tags m3 ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) := by
    have hsb3 : m3.blocks ctx.sb = m2.blocks ctx.sb := hblk3 _ ctx.sb_ne_st
    rw [show ctx.strm = .ptr ctx.sb ctx.soff from rfl, readField?_congr_block _ hsb3]
    rw [show (Val.ptr ctx.sb ctx.soff) = ctx.strm from rfl, readField?_strm_eq]
    exact hrd_msg
  have hb3 : m3.blocks bid = some ⟨str.utf8ByteSize + 1, 1, .ro, .global, base,
      fun i => .byte ((str.toUTF8[i]?).getD 0), hsz_str, by decide, Nat.mod_one _⟩ := by
    rw [hm3_bid, hm2_bid]; exact allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨len, hlen⟩ := ifl_strlen_of_zero hb3 (fun i _ => ⟨_, rfl⟩)
    ⟨str.utf8ByteSize, Nat.lt_succ_self _, by simp⟩
  exact hk_brk _ bid hc3 hos3 rfl rfl hbid_m hbid_in hrd_msg3 ⟨_, hb3, rfl, rfl⟩ ⟨bid, 0, len, rfl, hlen⟩


end Zlib.Proof.InflateMain
