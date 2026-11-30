import Zlib.Proof.Inflate.Main.Head.Dict
import Zlib.Proof.Inflate.Main.Return
import Zlib.Proof.Inflate.Main.Leave1

/-!
# `Zlib.Proof.InflateMainHeadDictRet` — the `Z_NEED_DICT` return of `case DICT:`

`if (state->havedict == 0) { RESTORE(); strm->total_in += in - strm->avail_in; return Z_NEED_DICT; }`

`if_dict_return` discharges `vc_dict_case`'s `hret` from `IfRetK` (the loop rule's return
obligation) and the post `hpost` (`IfCallPost ctx 2 …`, i.e. `FrozenInflatePostL` with return code
`Z_NEED_DICT`) at the state after `RESTORE()` and the `total_in` update.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy u8ConstPtrTy)

set_option maxRecDepth 200000

def hdDictBlock : List AnnStmt :=
  match dictRetAnn with
  | .ifStmt _ (.block l) _ => l
  | _ => []

def hdDictRestore : AnnStmt := hdDictBlock.headD .nop

def hdTotalInStmt : AnnStmt :=
  .expr (.assign .addEq (.arrow (.var "strm") "total_in") (.binary .sub (.var "in")
    (.arrow (.var "strm") "avail_in")))

theorem hd_dictRetAnn_eq : dictRetAnn =
    .ifStmt (.binary .eq (.arrow (.var "state") "havedict") (.lit 0))
      (.block [hdDictRestore, hdTotalInStmt, .returnStmt (some (.lit 2))]) none := rfl

theorem IfStateAt.hd_rd_havedict {ctx : IfCtx} {m : Mem} {sf : IfFields} (h : IfStateAt ctx m sf) :
    Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 24) (.int .i32) = some (.int .i32 sf.havedict) :=
  h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.head _))))))

private theorem hdRP_of {prog : Prog} {s : SymState} {mv : List String} {b : BlockId} {off : Int64}
    {ty : CTy} {v : Val} {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hna : isNonAggRvalTy ty = true) (hua : ∀ a n, ty.unqual ≠ .array a n)
    (hblk : ∃ blk, s.mem.blocks b = some blk)
    (hrd : Sem.readVal prog.tags s.mem b off ty = some v) (hK : K v ty.decay s mv []) :
    vcReadHeapPlace prog s mv [] b off ty K := by
  unfold vcReadHeapPlace
  split
  · rename_i a n h; exact absurd h (hua a n)
  · exact ⟨hna, hblk, fun _ h => absurd h List.not_mem_nil, by rw [hrd]; exact hK⟩

abbrev hdULongTy : CTy := .typedef "uLong" (.int .u64)

theorem hd_vcBinary_add_u64_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (a : BitVec IntKind.u64.bits) (b : BitVec IntKind.u32.bits) {K : Val → CTy → Prop}
    (hK : K (.int .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u64 a) +
      BitVec.ofInt IntKind.u64.bits (valIntNum .u32 b))) (.int .u64)) :
    vcBinary cfg tags m .add (.int .u64 a) hdULongTy (.int .u32 b) (.int .u32) K :=
  show _ ∧ _ from ⟨fun h => Bool.noConfusion h, hK⟩

theorem hd_vcCast_ulong (m : Mem) (bv : BitVec 64) (K : Val → CTy → Prop) :
    vcCast m hdULongTy (.int .u64 bv) K = K (.int .u64 bv) hdULongTy := by
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
    Sem.ofIntCast, valIntNum, IntKind.signed, BitVec.ofInt_natCast]
  show K (.int .u64 (BitVec.ofNat 64 bv.toNat)) _ = _
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem hd_tot_restore {ctx : IfCtx} {m m' : Mem} (h : IfTotals ctx m) (hfr : IfRestoreFrame ctx m m') :
    IfTotals ctx m' := by
  obtain ⟨⟨ti, h1⟩, ⟨to_, h2⟩, hacc⟩ := h
  have e1 := hfr.strm_tin
  have e2 := hfr.strm_hi "total_out" _ (by zlib_schema_field_tac) (by decide)
  have f1 := hfr.strm_tin
  have f2 := hfr.strm_hi "total_out" _ (by zlib_schema_field_tac) (by decide)
  have f3 := hfr.strm_hi "adler" _ (by zlib_schema_field_tac) (by decide)
  have f4 := hfr.strm_hi "data_type" _ (by zlib_schema_field_tac) (by decide)
  rw [readField?_strm_eq, readField?_strm_eq] at e1 e2
  refine ⟨⟨ti, e1.trans h1⟩, ⟨to_, e2.trans h2⟩, fun hA => ?_⟩
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hacc hA
  refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩, ⟨c, ?_⟩, ⟨d, ?_⟩⟩
  · unfold readNatField? at ha ⊢; rw [f1]; exact ha
  · unfold readNatField? at hb ⊢; rw [f2]; exact hb
  · unfold readNatField? at hc ⊢; rw [f3]; exact hc
  · unfold readIntField? at hd ⊢; rw [f4]; exact hd

/-- The facts at the `return Z_NEED_DICT;` (after `RESTORE()` and the `total_in` update) from
which `FrozenInflatePostL` (return code 2) has to be shown. -/
def HdDictRetPre (ctx : IfCtx) (rv : IfRegs) (sf : IfFields) (sv : IfStkVals) (s' : SymState) : Prop :=
  ∃ s2 : SymState, IfCore ctx rv (restoreFields rv sf) sv s2 ∧ IfRestored ctx rv s2.mem ∧
    InflateStateInv ctx.prog.tags ctx.gEnv s2.mem ctx.strm ctx.iw ∧ IfMsgOk ctx s2.mem ∧
    sf.head = ctx.head0 ∧ sf.wsize.toNat = ctx.wsize0 ∧ IfTotals ctx s'.mem ∧
    IfOutUnch ctx rv s'.mem ∧ IfMsgC ctx s'.mem ∧ s'.regs = s2.regs ∧ s'.stack = s2.stack ∧ s'.os = s2.os ∧
    ∃ lo hi, MemMutRange s2.mem s'.mem ctx.sb lo hi ∧ ctx.soff.toInt.toNat + 16 ≤ lo ∧
      hi ≤ ctx.soff.toInt.toNat + 24

set_option linter.unusedSimpArgs false in
/-- `hret` of `vc_dict_case`. -/
theorem if_dict_return {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s) (hR : IfRetKG ctx k)
    (hput : rv.put = .null ∨ ∃ b o, rv.put = .ptr b o)
    (hnxt : rv.next = .null ∨ ∃ b o, rv.next = .ptr b o)
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw) (hmsg : IfMsgOk ctx s.mem)
    (hhd : sf.head = ctx.head0) (hws0 : sf.wsize.toNat = ctx.wsize0)
    (htot0 : IfTotals ctx s.mem) (hou : IfOutUnch ctx rv s.mem) (hmc : IfMsgC ctx s.mem)
    (hpost : ∀ s', HdDictRetPre ctx rv sf sv s' →
      IfCallPostG ctx (.int .i32 (BitVec.ofInt IntKind.i32.bits 2)) s'.exitFn s'.os) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32)
      { k with normal := fun s' => s' = s } s dictRetAnn := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hfl_hd : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "havedict" = some (24, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "havedict" = some _)
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  rw [hd_dictRetAnn_eq, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk,
    hlu_st, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual, infStatePtrTy]
  rw [hfl_hd]
  try dsimp only
  have h24 : Int64.ofInt ((0 : Int64).toInt + ((24 : Nat) : Int)) = Int64.ofNat 24 := rfl
  rw [h24]
  refine hdRP_of rfl (fun a n h => by simp [CTy.unqual] at h) ⟨stblk, hstb⟩
    hc.state_at.hd_rd_havedict ?_
  rw [vcExprR_lit_mk]
  try dsimp only [CTy.decay, Sem.ofIntCast]
  erw [Zlib.Proof.Infback.vcBinary_eq_i32_i32]
  refine ⟨trivial, ?_⟩
  unfold vcBranch vcTruthy
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  -- `RESTORE();`
  rw [vcStmtGen_block_cons_mk]
  refine if_seq1 (fun s2 => IfCore ctx rv (restoreFields rv sf) sv s2 ∧ s2.regs = mkIfRegs ctx rv ∧
      s2.stack = ctx.stkEnv ∧ s2.os = os ∧ IfRestored ctx rv s2.mem ∧
      InflateStateInv ctx.prog.tags ctx.gEnv s2.mem ctx.strm ctx.iw ∧ IfMsgOk ctx s2.mem ∧
      IfTotals ctx s2.mem ∧ HdOutFr ctx m s2.mem)
    (fun _ => rfl) (fun _ => rfl)
    (vc_restore_inv hc hput hnxt hinv (fun s' a b c d e f g =>
      ⟨a, b, c, d, e, f, IfMsgOk.of_restore hc hmsg g, hd_tot_restore htot0 g,
        HdOutFr.of_oth hc (fun b _ h1 h2 _ => g.others b h2 h1)
          (g.strm_hi "msg" _ (by zlib_schema_field_tac) (by decide))⟩)) ?_
  rintro s2 ⟨hc2, hr2, hs2, ho2, hrest2, hinv2, hmsg2, htot2, hfo2⟩
  obtain ⟨t, hrdt⟩ := htot2.1
  rcases s2 with ⟨regs2, stk2, m2, os2⟩
  dsimp only at hr2 hs2 ho2 hrdt hrest2
  subst hr2 hs2 ho2
  -- `strm->total_in += in - strm->avail_in;`
  have hlu_strm : (mkIfRegs ctx rv).lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy) := rfl
  have hlu_in : (mkIfRegs ctx rv).lookup "in" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.in_), .int .u32) := rfl
  have hfl_ti : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "total_in" =
      some (16, hdULongTy) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "total_in" = some _)
  have hfl_ai : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "avail_in" =
      some (8, .typedef "uInt" (.int .u32)) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
  obtain ⟨sblk, hsb, hsp, h0, hsize, hal1⟩ := hc2.strm_bounds
  refine if_seq1 (fun s3 => HdDictRetPre ctx rv sf sv s3) (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · unfold hdTotalInStmt
    rw [vcStmtGen_expr_mk]
    unfold vcExprDiscard vcExprL
    rw [vcExprR_var_mk, hlu_strm, vcVarCont_some]
    refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
    try dsimp only [CTy.decay, CTy.unqual, strmParamTy]
    rw [hfl_ti]
    simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
    rw [vcExprR_binary_mk, vcExprR_var_mk, hlu_in, vcVarCont_some]
    refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
    rw [vcExprR_arrow_mk, vcExprR_var_mk, hlu_strm, vcVarCont_some]
    refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
    try dsimp only [CTy.decay, CTy.unqual, strmParamTy]
    rw [hfl_ai]
    try dsimp only
    refine hdRP_of rfl (fun a n h => by simp [CTy.unqual] at h) ⟨sblk, hsb⟩ hrest2.2.2.2 ?_
    try dsimp only [CTy.decay]
    try rw [vcBinary_uInt_r rfl]
    erw [Zlib.Proof.Infback.vcBinary_sub_u32_u32]
    refine ⟨fun h => Bool.noConfusion h, ?_⟩
    unfold vcAssignPlaceFinish
    refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
    try dsimp only [Sem.assignOpToBin?]
    rw [hrdt]
    try dsimp only
    refine hd_vcBinary_add_u64_u32 _ _ ?_
    erw [hd_vcCast_ulong]
    refine ⟨⟨_, rfl⟩, ?_⟩
    have hszl := sblk.sizeLt
    rw [ptrDiffLimit_val] at hszl
    have ho : (Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int))).toInt = ctx.soff.toInt + 16 :=
      int64_ofInt_toInt (by omega) (by omega)
    have hsz8 : sizeofTy ctx.prog.tags hdULongTy = 8 := by rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
    have hal8 : alignofTy ctx.prog.tags hdULongTy = 8 := by rw [← alignofTy_unqual]; exact alignofTy_int _ _
    have hin : Mem.inBounds sblk (Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int)))
        (sizeofTy ctx.prog.tags hdULongTy) = true := by
      rw [inBounds_iff, ho, hsz8]; omega
    have halg : Mem.isAligned sblk (Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int)))
        (alignofTy ctx.prog.tags hdULongTy) = true := by
      rw [hal8]
      unfold Mem.isAligned at hal1 ⊢
      rw [ho]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal1 ⊢
      refine ⟨⟨by omega, by decide⟩, ?_⟩
      have h1 : (sblk.baseAddr.toNat + ctx.soff.toInt.toNat) % 8 = 0 := hal1.2
      have h2 : (ctx.soff.toInt + (16 : Int)).toNat = ctx.soff.toInt.toNat + 16 := by omega
      rw [h2]; omega
    obtain ⟨m3, hwr, hrb, hmut⟩ :=
      Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
        (off := Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int))) (ty := hdULongTy)
        (v := .int .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u64 t) +
          BitVec.ofInt IntKind.u64.bits (valIntNum .u32 (BitVec.ofNat IntKind.u32.bits rv.in_ -
            BitVec.ofNat IntKind.u32.bits rv.have_))))
        hsb hsp hin halg rfl ⟨_, rfl⟩
    have htn : (Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int))).toInt.toNat =
        ctx.soff.toInt.toNat + 16 := by rw [ho]; omega
    rw [htn, hsz8] at hmut
    erw [hwr]
    try dsimp only
    have ho40 : (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int))).toInt = ctx.soff.toInt + 40 :=
      int64_ofInt_toInt (by omega) (by omega)
    obtain ⟨to_, hto2⟩ := htot2.2.1
    have hbB : ∃ blk, m2.blocks ctx.sb = some blk ∧ 0 ≤ ctx.soff.toInt ∧
        ctx.soff.toInt.toNat + 112 ≤ blk.size := ⟨sblk, hsb, h0, hsize⟩
    have htot3 : IfTotals ctx m3 := ⟨⟨_, hrb⟩, ⟨to_, by
      rw [Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hsb (by rw [ho40]; omega)
        (by rw [hsz8, ho40]; omega) (Or.inl (by rw [ho40]; omega))]
      exact hto2⟩, fun hA => by
      obtain ⟨_, ⟨b, hb⟩, ⟨c, hc'⟩, ⟨d, hd⟩⟩ := htot2.2.2 hA
      have hti3 : ∃ a, readNatField? ctx.prog.tags m3 ctx.strm "z_stream_s" "total_in" = some a := by
        unfold readNatField?
        rw [readField?_strm_eq (fd := ⟨"total_in", 16, .typedef "uLong" (.int .u64), 8, 8⟩)]
        erw [hrb]
        exact ⟨_, rfl⟩
      refine ⟨hti3, ⟨b, ?_⟩, ⟨c, ?_⟩, ⟨d, ?_⟩⟩
      · unfold readNatField? at hb ⊢
        rw [ifacc_rf_pres (fld := "total_out") (by zlib_schema_field_tac) hmut hbB (by dsimp only; omega)]; exact hb
      · unfold readNatField? at hc' ⊢
        rw [ifacc_rf_pres (fld := "adler") (by zlib_schema_field_tac) hmut hbB (by dsimp only; omega)]; exact hc'
      · unfold readIntField? at hd ⊢
        rw [ifacc_rf_pres (fld := "data_type") (by zlib_schema_field_tac) hmut hbB (by dsimp only; omega)]; exact hd⟩
    have hfo3 : HdOutFr ctx m m3 := hfo2.trans
      ⟨fun b hpos hpb => hmut.2.1 b (fun e => (ctx.out_foreign hpos b hpb).2.1 e),
        ifacc_rf_pres (fld := "msg") (by zlib_schema_field_tac) hmut hbB (by dsimp only; omega),
        fun b blk hb hk hp => hmut.2.1 b (fun e => by
          subst e
          obtain ⟨_, _, blk', hpt, hb', hperm, _⟩ := hc2.sb_tc
          cases hpt; rw [hb'] at hb; cases hb; rw [hperm] at hp; cases hp)⟩
    exact ⟨⟨mkIfRegs ctx rv, ctx.stkEnv, m2, _⟩, hc2, hrest2, hinv2, hmsg2, hhd, hws0, htot3,
      hfo3.ou hou rfl, hfo3.mc hmc, rfl, rfl, rfl, _, _, hmut,
      Nat.le_refl _, Nat.le_refl _⟩
  intro s3 hs3
  have hs3' := hs3
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hr3, hst3, ho3, _⟩ := hs3'
  rcases s3 with ⟨regs3, stk3, m3, os3⟩
  dsimp only at hr3 hst3 ho3
  subst hr3 hst3 ho3
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
  simp only [CTy.isVoid, CTy.unqual, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast]
  erw [vcCast_i32_id]
  exact hR _ _ _ (hpost _ hs3)

/-- `case DICT:` with the `Z_NEED_DICT` return reduced to `hpost`. -/
theorem vc_dict_case_ret {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hctr : IfHdrContracts ctx contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (h : HdrState ctx n rv sf sv s) (hmode : sf.mode.toNat = 16190) (hR : IfRetKG ctx k)
    (hput : rv.put = .null ∨ ∃ b o, rv.put = .ptr b o)
    (hnxt : rv.next = .null ∨ ∃ b o, rv.next = .ptr b o)
    (hpost : ∀ s', HdDictRetPre ctx rv sf sv s' →
      IfCallPostG ctx (.int .i32 (BitVec.ofInt IntKind.i32.bits 2)) s'.exitFn s'.os)
    (hnext : ∀ s', ifMeas ctx s' < n → IfLoopInvS ctx (ifMeas ctx s') s' →
      (∀ rv' sf' sv', IfCore ctx rv' sf' sv' s' → sf'.mode.toNat = 16191) →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' rest) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (dictTail ++ rest) :=
  vc_dict_case hctr hrest h hmode (if_dict_return h.core hR hput hnxt h.inv h.msg h.headC h.ws h.headOk.2 h.ou h.mc hpost) hnext

end Zlib.Proof.InflateMain
