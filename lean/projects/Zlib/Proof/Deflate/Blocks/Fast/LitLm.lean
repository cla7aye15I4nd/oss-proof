import Zlib.Proof.Deflate.Blocks.Fast.Top

/-!
# `deflate_fast`: the literal arm after `longest_match` returned `< MIN_MATCH`
(`Zlib.Proof.DeflateBlocksFastLitLm`)

Copy of `fastLitIns_holds` over the frame `dbC1_Frame m mC` (pre-insert `m`; the current memory differs in
the head/prev blocks and the state bytes of `ins_h`, `match_length`, `match_start`), with the invariant
step through `deflateStateInv_emitInsD` (match_start in the exception list).
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

def dbC1_Frame (mo m : Mem) (dw : DeflateWitness) : Prop :=
  (∀ b, b ≠ dw.stBid → b ≠ dw.headBid → b ≠ dw.prevBid → m.blocks b = mo.blocks b) ∧
  (∀ s0, mo.blocks dw.stBid = some s0 → ∃ s1, m.blocks dw.stBid = some s1 ∧ BlockMetaEq s0 s1 ∧
    ∀ i, ¬ ((128 ≤ i ∧ i < 132) ∨ (160 ≤ i ∧ i < 164) ∨ (176 ≤ i ∧ i < 180)) → s1.bytes i = s0.bytes i)

theorem dbC1_Frame.readVal_st {tags : TypeEnv} {mo m : Mem} {dw : DeflateWitness}
    (hfr : dbC1_Frame mo m dw) {s0 : Block} (hs0 : mo.blocks dw.stBid = some s0)
    {off : Nat} {ty : CTy} (hlt : off < 2 ^ 63)
    (hd : ∀ j < sizeofTy tags ty, ¬ ((128 ≤ off + j ∧ off + j < 132) ∨ (160 ≤ off + j ∧ off + j < 164) ∨ (176 ≤ off + j ∧ off + j < 180))) :
    Sem.readVal tags m dw.stBid (Int64.ofNat off) ty = Sem.readVal tags mo dw.stBid (Int64.ofNat off) ty := by
  obtain ⟨s1, hs1, hmeta, hby⟩ := hfr.2 s0 hs0
  exact readVal_eq_of_bytes_agree hs0 hs1 hmeta.1 hmeta.2.2.2.2 (fun j hj => by
    rw [TreesBuild.int64_ofNat_toInt off hlt, Int.toNat_natCast]; exact hby _ (hd j hj))

theorem dbC1_Frame.readField?_st {tags : TypeEnv} {mo m : Mem} {dw : DeflateWitness} {s0 : Block} {fld : String}
    (hfr : dbC1_Frame mo m dw)
    (hok : StructLayoutOK tags internalStateSchema)
    (hcomp : StructSchemaComplete tags internalStateSchema)
    (hs0 : mo.blocks dw.stBid = some s0)
    (hdisj : ∀ fd ∈ internalStateSchema.fields, fd.name = fld →
      ∀ j < fd.sz, ¬ ((128 ≤ fd.off + j ∧ fd.off + j < 132) ∨ (160 ≤ fd.off + j ∧ fd.off + j < 164) ∨ (176 ≤ fd.off + j ∧ fd.off + j < 180))) :
    readField? tags m (.ptr dw.stBid 0) "internal_state" fld =
      readField? tags mo (.ptr dw.stBid 0) "internal_state" fld := by
  obtain ⟨s1, hs1, hmeta, hby⟩ := hfr.2 s0 hs0
  unfold readField?
  cases hfl : fieldLayout? tags (.structTy "internal_state") fld with
  | none => rfl
  | some p =>
    rcases p with ⟨foff, fty⟩
    obtain ⟨fd, hfd_mem, hname, rfl, rfl⟩ := hcomp fld foff fty hfl
    have hsz : sizeofTy tags fd.ty = fd.sz := (hok.fieldSizesAligns fd hfd_mem).1
    have hoff_nat : (Int64.ofInt ((0 : Int64).toInt + (fd.off : Int))).toInt.toNat = fd.off := by
      have h0 : (0 : Int64).toInt = 0 := rfl
      rw [h0, Int.zero_add]
      have hlt63 : (fd.off : Int) < 2 ^ 63 := by
        have : ∀ f ∈ internalStateSchema.fields, f.off < 5968 := by decide
        have := this fd hfd_mem; omega
      rw [int64_ofInt_toInt (by omega) hlt63]; exact Int.toNat_natCast fd.off
    dsimp only [bind, Option.bind]
    refine readVal_eq_of_bytes_agree hs0 hs1 hmeta.1 hmeta.2.2.2.2 (fun j hj => ?_)
    rw [hoff_nat]
    exact hby _ (hdisj fd hfd_mem hname j (hsz ▸ hj))

theorem dbC1_fif_fields_disjoint :
    internalStateSchema.fields.all (fun f =>
      decide (f.name = "ins_h") || decide (f.name = "match_length") || decide (f.name = "match_start") ||
      decide (f.off + f.sz ≤ 128) || (decide (132 ≤ f.off) && decide (f.off + f.sz ≤ 160)) ||
      (decide (164 ≤ f.off) && decide (f.off + f.sz ≤ 176)) || decide (180 ≤ f.off)) = true := by
  decide

theorem dbC1_fif_field_untouched {fld : String} (hnf : fld ∉ (["ins_h", "match_length", "match_start"] : List String)) :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz,
      ¬ ((128 ≤ fd.off + j ∧ fd.off + j < 132) ∨ (160 ≤ fd.off + j ∧ fd.off + j < 164) ∨
        (176 ≤ fd.off + j ∧ fd.off + j < 180)) := by
  intro fd hmem hname j hj hmod
  subst hname
  have := List.all_eq_true.mp dbC1_fif_fields_disjoint fd hmem
  have hn1 : fd.name ≠ "ins_h" := fun e => hnf (by simp [e])
  have hn2 : fd.name ≠ "match_length" := fun e => hnf (by simp [e])
  have hn3 : fd.name ≠ "match_start" := fun e => hnf (by simp [e])
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hn1, hn2, hn3, false_or] at this
  omega

theorem dbC1_huff_tally_vcF {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {K : ContPost}
    {r : RegEnv} {mo m : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {sn se ss look : Nat}
    (hs_r : r.lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy))
    (hinv : DeflateStateInv prog.tags gEnv mo (.ptr sb soff) dw)
    (hfr : dbC1_Frame mo m dw)
    (hsn : readNatField? prog.tags mo (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn)
    (hse : readNatField? prog.tags mo (.ptr dw.stBid 0) "internal_state" "sym_end" = some se)
    (hroom : sn + 3 ≤ se)
    (hss : readNatField? prog.tags mo (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hlk : readNatField? prog.tags mo (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hlk1 : 1 ≤ look)
    (hres : ∀ (m4 : Mem) (ccv : BitVec IntKind.u8.bits) (litBuf : Nat) (pblk0 : Machine.Block),
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf →
      m.blocks dw.pbufBid = some pblk0 →
      TwoBlkMut m m4 dw.stBid dw.pbufBid
        (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * ccv.toNat ≤ i ∧ i < 212 + 4 * ccv.toNat + 2))
        (fun i => litBuf + sn ≤ i ∧ i < litBuf + sn + 3) →
      Sem.readVal prog.tags m4 dw.stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (sn + 3))) →
      Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (212 + 4 * ccv.toNat + 0)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk0 litBuf (sn / 3) ccv.toNat + 1))) →
      (∀ pblk4, m4.blocks dw.pbufBid = some pblk4 →
        pblk4.bytes (litBuf + sn) = .byte (UInt8.ofNat 0) ∧ pblk4.bytes (litBuf + sn + 1) = .byte (UInt8.ofNat 0) ∧
        pblk4.bytes (litBuf + sn + 2) = .byte (UInt8.ofNat ccv.toNat)) →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv huffRetTy
        { normal := fun s' => K.normal (s'.exitBlock r.length 0),
          onBreak := fun s' => K.onBreak (s'.exitBlock r.length 0),
          onContinue := fun s' => K.onContinue (s'.exitBlock r.length 0), onReturn := K.onReturn,
          onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock r.length 0) }
        { regs := ("cc", .int .u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r, stack := [], mem := m4, os := os }
        [.expr (.assign .eq (.var "bflush")
          (.paren (.binary .eq (.arrow (.var "s") "sym_next") (.arrow (.var "s") "sym_end"))))]) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv huffRetTy K
      { regs := r, stack := [], mem := m, os := os } huffTallyBlock := by
  have hok := internalStateLayoutOK_of_init h
  have hne := DeflateStateInvCore.stBid_ne_pbufBid hinv.1
  have hcs := internalStateSchemaComplete_of_init h
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  obtain ⟨sblkO, hsbO, hkO, hrwO, hszO, _⟩ := hinv.1.2.1
  have hbaO : sblkO.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsbO (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  have hRf : ∀ fld, fld ∉ (["ins_h", "match_length", "match_start"] : List String) → readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags mo (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => hfr.readField?_st hok hcs hsbO (dbC1_fif_field_untouched hf)
  have hRn : ∀ fld, fld ∉ (["ins_h", "match_length", "match_start"] : List String) → readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags mo (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hRf fld hf]
  -- window read
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, winSize, _, _, _, _, _, _, _, _, _, r_win, hwinrw,
    _, _, _, _, _,
    _, _, _, _, ssS, _, lkS, _, _, _, _, _, _, _, hwS, wblk, _, _, _, _, q5, _, q7, _, _, _, _, _, _, _, q15,
    _, e2, e3, e4, _, _, _, _, _, _, _, _, hwb, hwbytes⟩
  have e5 : ssS = ss := Option.some.inj (q5.symm.trans hss)
  have e7 : lkS = look := Option.some.inj (q7.symm.trans hlk)
  subst e5 e7
  obtain ⟨hss32, hss_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl
    ((hRn _ (by decide)).trans hss)
  have r_winM := (hRf _ (by decide)).trans r_win
  unfold huffTallyBlock
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk,
    vcExprR_paren_mk, vcExprR_index_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_winM ?_
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hss_rf ?_
  obtain ⟨wblk', hwb', _, _, hwsz, _⟩ := hwinrw
  rw [hwb] at hwb'; cases hwb'
  have hwbO := hwb
  have hwb : m.blocks dw.winBid = some wblk :=
    (hfr.1 _ (Ne.symm hnd.1.1) hnd.2.1.2.1 hnd.2.1.1).trans hwbO
  obtain ⟨u, hu⟩ := hwbytes ssS (by omega)
  have hss_tn : (BitVec.ofNat IntKind.u32.bits ssS).toNat = ssS := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hss32
  simp only [CTy.decay, CTy.unqual, Sem.valAsInt?, IntKind.signed, Bool.false_eq_true,
    ↓reduceIte, hss_tn]
  rw [show (0 : Int64) = Int64.ofNat 0 from rfl,
    hb_evalPtrAdd_u8 (el := CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))) hwb rfl
      (Nat.zero_le _) (by omega) (by omega)]
  dsimp only
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, CTy.decay]
  refine ⟨rfl, ⟨wblk, hwb⟩, ?_⟩
  refine ⟨fun p hp => absurd hp List.not_mem_nil, ?_⟩
  obtain ⟨v, hrv⟩ := hb_readVal_u8 (tags := prog.tags)
    (ty := CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))) rfl hwb (k := ssS) (by omega) hu
  rw [show (((0 : Nat) : Int) + (ssS : Int)).toNat = ssS by omega, hrv]
  dsimp only
  have hsz1 : max 1 (sizeofTy prog.tags (CTy.typedef "uch" (CTy.int IntKind.u8))) < ptrDiffLimit := by
    rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int, ptrDiffLimit_val]; decide
  have hal1 : 0 < max 1 (alignofTy prog.tags (CTy.typedef "uch" (CTy.int IntKind.u8))) := by
    rw [← alignofTy_unqual]; simp only [CTy.unqual, alignofTy_int]; decide
  refine vcCast_int_pure (k2 := .u8) rfl ⟨hsz1, hal1, rfl, ⟨_, rfl⟩, fun v0 hv0 => ?_⟩
  subst hv0
  rw [vcDeclList_nil_mk, contPost_normal_mk]
  generalize hccv : BitVec.ofInt IntKind.u8.bits (valIntNum IntKind.u8 v) = ccv
  -- facts for the three `sym_buf` pushes (as in `_tr_tally`)
  obtain ⟨sblk0, hsb0, hmsO, _⟩ := hfr.2 sblkO hsbO
  have hrw0 : sblk0.perm = .rw := hmsO.2.2.1.trans hrwO
  have hsz0 : 5968 ≤ sblk0.size := hmsO.1.symm ▸ hszO
  have hba0 : sblk0.baseAddr.toNat % 8 = 0 := hmsO.2.2.2.2.symm ▸ hbaO
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨litBuf, pbufSize, _, _, sn0, se0, _, _, matches0, _, _, _, pblk0,
     hlb_m, _, _, _, _, hsymBuf_f, hsn0_m, hse0_m, _, _, hma0_m, _, _, _,
     hlb_lo, hlb_hi, hpbsz_eq, hse_eq, _, _, _, _, _, _, _, _, hp0, hpk0, hprw0, hpsz0, _, _, _⟩
  rw [hsn, Option.some.injEq] at hsn0_m; subst sn0; rw [hse, Option.some.injEq] at hse0_m; subst se0
  have hsymBuf_rd0 : Sem.readVal prog.tags m dw.stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dw.pbufBid (Int64.ofNat litBuf)) := by
    simpa using readVal_of_readField?_schema hok rfl fd_sym_buf ((hRf _ (by decide)).trans hsymBuf_f)
  obtain ⟨_, hsn_rd0_t⟩ := readVal_u32_of_readNatField?_schema hok rfl fd_sym_next rfl
    ((hRn _ (by decide)).trans hsn)
  have hsn_rd0 : Sem.readVal prog.tags m dw.stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sn)) := by
    simpa [Sem.readVal, CTy.unqual] using hsn_rd0_t
  have hp0O := hp0
  have hp0 : m.blocks dw.pbufBid = some pblk0 :=
    (hfr.1 _ hne.symm (Ne.symm hnd.2.2.2.1) (Ne.symm hnd.2.2.1.2)).trans hp0O
  have hlb_mO := hlb_m
  have hlb_m : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf :=
    (hRn _ (by decide)).trans hlb_mO
  have hs_r' : RegEnv.lookup (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r) "s" =
      some (.ptr dw.stBid 0, huffSPtrTy) := by
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_r
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_symBuf_push_byte_bl (u := 0) (k := .i32) (w := BitVec.ofInt 32 0) (by rfl) h.prog_tags_eq hne hs_r'
    hsb0 hrw0 hsz0 hba0 hp0 hprw0 (by omega) (by omega) (by omega) hsymBuf_rd0 hsn_rd0
    (fun _ => by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun m1 pblk1 htbm01 hsn_rd1 hp1 hb0_1 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  obtain ⟨sblk1, hsb1, hms1, _⟩ := htbm01.blk1Rel sblk0 hsb0
  obtain ⟨_, hp1_r, hmp1, _⟩ := htbm01.blk2Rel pblk0 hp0; rw [hp1, Option.some.injEq] at hp1_r; subst hp1_r
  have hsymBuf_rd1 : Sem.readVal prog.tags m1 dw.stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dw.pbufBid (Int64.ofNat litBuf)) := by
    rw [htbm01.readVal1_unchanged hsb0 (fun j hj => by
      rw [sizeofTy_ptr] at hj; rw [show (5888 : Int64).toInt.toNat = 5888 from rfl]; omega)]; exact hsymBuf_rd0
  refine vcD_symBuf_push_byte_bl (u := 0) (k := .i32) (w := BitVec.ofInt 32 0) (by rfl) h.prog_tags_eq hne hs_r'
    hsb1 (hms1.2.2.1.trans hrw0) (hms1.1.symm ▸ hsz0) (hms1.2.2.2.2.symm ▸ hba0)
    hp1 (hmp1.2.2.1.trans hprw0) (by rw [hmp1.1]; omega) (by omega) (by omega) hsymBuf_rd1 hsn_rd1
    (fun _ => by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun m2 pblk2 htbm12 hsn_rd2 hp2 hb1_2 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  have htbm02 := htbm01.trans htbm12
  obtain ⟨sblk2, hsb2, hms2, _⟩ := htbm02.blk1Rel sblk0 hsb0
  obtain ⟨_, hp2_r, hmp2, _⟩ := htbm02.blk2Rel pblk0 hp0; rw [hp2, Option.some.injEq] at hp2_r; subst hp2_r
  have hsymBuf_rd2 : Sem.readVal prog.tags m2 dw.stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dw.pbufBid (Int64.ofNat litBuf)) := by
    rw [htbm02.readVal1_unchanged hsb0 (fun j hj => by
      rw [sizeofTy_ptr] at hj; rw [show (5888 : Int64).toInt.toNat = 5888 from rfl]; omega)]; exact hsymBuf_rd0
  have hcc_l : RegEnv.lookup (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r) "cc" =
      some (.int .u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) := by
    simp only [RegEnv.lookup_cons, beq_self_eq_true, ↓reduceIte]
  refine vcD_symBuf_push_byte_bl (u := ccv) (k := .u8) (w := ccv)
    (by rw [show valIntNum IntKind.u8 ccv = (ccv.toNat : Int) from rfl, BitVec.ofInt_natCast,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]) h.prog_tags_eq hne hs_r'
    hsb2 (hms2.2.2.1.trans hrw0) (hms2.1.symm ▸ hsz0) (hms2.2.2.2.2.symm ▸ hba0)
    hp2 (hmp2.2.2.1.trans hprw0) (by rw [hmp2.1]; omega) (by omega) (by omega) hsymBuf_rd2 hsn_rd2
    (fun _ => by
      dsimp only
      exact vcR_var_gen_bl hcc_l rfl List.not_mem_nil Val.noConfusion ⟨rfl, rfl, rfl, rfl⟩)
    (fun m3 pblk3 htbm23 hsn_rd3 hp3 hb2_3 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  have htbm03 := htbm02.trans htbm23
  obtain ⟨sblk3, hsb3, hms3, _⟩ := htbm03.blk1Rel sblk0 hsb0
  have hsym_inv : DeflateSymTreeInv prog.tags mo dw := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only [DeflateSymTreeInv] at hsym_inv
  rcases hsym_inv with ⟨lb_s, sn_s, _, _, pb_s, hlb_s, hsn_s, _, _, hpb_s, _, _, hsn_mod, _, hlt_rd0, _, _⟩
  rw [hlb_mO, Option.some.injEq] at hlb_s; subst lb_s; rw [hsn, Option.some.injEq] at hsn_s; subst sn_s
  rw [hp0O, Option.some.injEq] at hpb_s; subst pb_s
  have hcc_lt : ccv.toNat < 256 := ccv.isLt
  have hsz_ct : sizeofTy prog.tags (.structTy "ct_data_s") = 4 := by rw [h.prog_tags_eq]; exact sizeofTy_ct_data_s
  have hF_le := symLtreeFreq_le_bl pblk0 litBuf (sn / 3) ccv.toNat
  have hrd3 : Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat (212 + 4 * ccv.toNat + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk0 litBuf (sn / 3) ccv.toNat))) := by
    rw [Nat.add_zero, htbm03.readVal1_nat_unchanged hsb0 (by omega) (fun j hj => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj
      rintro ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)]
    rw [hfr.readVal_st hsbO (by omega) (fun j hj => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hlt_rd0 _ (by omega)
  refine vcD_ctData_inc_u16 (baseOff := 212) (idx := ccv.toNat) (foff := 0)
    (oldV := symLtreeFreq pblk0 litBuf (sn / 3) ccv.toNat)
    h.prog_tags_eq rfl hsz_ct hsb3 (hms3.2.2.1.trans hrw0)
    (by rw [hms3.2.2.2.2]; omega) (by decide)
    (by rw [hms3.1]; omega) (by omega)
    (Or.inl ⟨rfl, Or.inr rfl, rfl⟩) (by omega)
    (vcExprR_arrow_array h.prog_tags_eq hs_r' hsb3 fd_dyn_ltree rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (vcR_var_gen_bl hcc_l rfl List.not_mem_nil Val.noConfusion
      ⟨rfl, rfl, rfl, .u8, ccv, rfl, by simp [IntKind.signed]⟩)
    hrd3 (fun m4 hbm34 hrd4 => ?_)
  have htbm04 := htbm03.trans (TwoBlkMut.of_blkMut1 hne hbm34)
  obtain ⟨_, hp3_2, _, hbp23⟩ := htbm23.blk2Rel pblk2 hp2; rw [hp3, Option.some.injEq] at hp3_2; subst hp3_2
  obtain ⟨_, hp2_1, _, hbp12⟩ := htbm12.blk2Rel pblk1 hp1; rw [hp2, Option.some.injEq] at hp2_1; subst hp2_1
  refine hres m4 ccv litBuf pblk0 hlb_m hp0 (htbm04.mono ?_ ?_) ?_ hrd4 ?_
  · rintro i (((h1 | h1) | h1) | h1)
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inl h1
    · obtain ⟨a1, a2⟩ := h1; exact Or.inr ⟨by omega, by omega⟩
  · rintro i (((h1 | h1) | h1) | h1)
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact h1.elim
  · rw [hbm34.readVal_unchanged hsb3 (fun j hj => by
      rw [sizeofTy_int] at hj; rw [show (5900 : Int64).toInt.toNat = 5900 from rfl]
      dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hsn_rd3
  · intro pblk4 hp4
    obtain ⟨_, hp4_3, _, hbp34⟩ := (TwoBlkMut.of_blkMut1 hne hbm34).blk2Rel pblk3 hp3
    rw [hp4, Option.some.injEq] at hp4_3; subst hp4_3
    refine ⟨?_, ?_, ?_⟩
    · rw [hbp34 _ id, hbp23 _ (by omega), hbp12 _ (by omega)]; simpa using hb0_1
    · rw [hbp34 _ id, show litBuf + sn + 1 = litBuf + (sn + 1) by omega, hbp23 _ (by omega)]; simpa using hb1_2
    · rw [hbp34 _ id, show litBuf + sn + 2 = litBuf + (sn + 1 + 1) by omega]; simpa using hb2_3


theorem dbC1_fastLitAfterLm_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (hBF : dbQ3_LmByteFrame prog gEnv m0 os0) :
    dbP1_FastLitAfterLmVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm := by
  intro K s0 n r m os stBid flush lookC ssC oldHv m3 ws v mL mC hctx _ _ _ hpostL hbmC hrdC hv3 hN
  have hmlv2 : v.toNat ≤ 2 := by omega
  have hBFm := hBF m3 os stBid _ v mL hpostL
  obtain ⟨_, _, sPtrL, cmL, strmL, dwL, _, _, _, _, msL, rL, hargsL, hsPL, _, _, _, _, _, _, _, _, hmsL, _⟩ := hpostL.1
  have hsPL' : sPtrL = .ptr stBid 0 := (List.cons.inj hargsL).1.symm
  subst hsPL'
  obtain ⟨hl1, hl2, _, _, hmid, hhh, hlkC, h3, hssC, hpost⟩ := hctx
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨hos, hs0, hregs, ⟨vbf, hbf⟩, stBid', flush', hl1', hl2', hpre, hcomp, ⟨look, hlk, hlk1⟩, hmeas, _, htyM, hgM⟩ := id hmid
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hs0 hregs hbf hpre hcomp hlk hmeas
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hs_r0 := hs_r
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨hlibm, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, hstatusA2, _, _, _, _, hpend, hsb, _, _, _, _, r_ai, _, _, _, _, _, _⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩,
      stB3, fl3, hargs3, hx⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  -- reads at `m`
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      bsS, mlS, _, maS, ssS, _, lkS, _, _, _, _, _, insS, _, _, _, q1, q2, _, q4, q5, _, q7, _, _, _, _, _, q13, _⟩
  have e7 : lkS = look := Option.some.inj (q7.symm.trans hlk)
  subst lkS
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lbS, _, _, _, snS, seS, _, _, _, _, _, _, pblkS,
      rlb, _, _, _, _, _, r7, r8, _, _, _, _, _, _, k1, _, _, k4, k5, _, _, _, _, _, _, _,
      pb1, _, _, _, _, _, pb7⟩
  obtain ⟨sblk0, hsb0, hk0, hrw0, hsz0, hal0⟩ := hinv.1.2.1
  have hba0 : sblk0.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  have hroom : snS + 3 ≤ seS := hx.2.1 snS seS r7 r8
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have ess : ssS = ssC := Option.some.inj (q5.symm.trans hssC)
  subst ess
  have h3' : 3 ≤ look := by have := Option.some.inj (hlkC.symm.trans hlk); omega
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lastFlushS, levelS, strategyS, _, _, _, r3l, r5l, _, _, r6l, _, _⟩
  have hins0 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "insert" = some 0 := by
    have := (hinv.2.1.2.2 mlS maS look levelS strategyS lastFlushS bsS ssS insS q2 q4 q7 r5l r6l r3l q1 q5 q13).2.2 h3'
    rw [← this]; exact q13
  have hpostK := hpost
  -- the insertion frame `m → m3`
  obtain ⟨wm, hm, pb, hb, pblk, hblk, W, I, m1, m2, blkP, blkH, hwm, hhm, hpv, hhd, hpb, hhb, hW, hbm, hrd1, hold, hI,
    hpb2, hbwP, hmmP, hrdP, hothP, hhb3, hbwH, hmmH, hrdH, hothH⟩ := hpost
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, _, rws, rwm, _, _, wb2, wb3, wb4, _,
    _, _, r6', hpbR, _, hpnp, hhash, _⟩
  obtain ⟨ihS, hbits, hsS, hmS, hshS, hblkS, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7, f6', hmbS, k1, k2, k3,
    k4, k5, _⟩ := hhash
  have epb : pb = dw.prevBid := by
    have := Option.some.inj (hpv.symm.trans r6'); injection this
  have ehb : hb = dw.headBid := by
    have := Option.some.inj (hhd.symm.trans f6'); injection this
  subst epb ehb
  have ehblk : hblkS = hblk := Option.some.inj (hmbS.symm.trans hhb)
  subst hblkS
  have ewm : wmask = wm := Option.some.inj (rwm.symm.trans hwm)
  have ehm : hmS = hm := Option.some.inj (f4.symm.trans hhm)
  subst ewm ehm
  obtain ⟨pblkR, hpbR', _, _, hpszR, _⟩ := hpbR
  rw [hpb, Option.some.injEq] at hpbR'; subst hpbR'
  have hpw2 : 0 < 2 ^ hbits := Nat.two_pow_pos _
  have hpw1 : 0 < 2 ^ wbits := Nat.two_pow_pos _
  have hpwb : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) wb2
  have hne_sp : dw.stBid ≠ dw.prevBid := hnd.1.2.1
  have hne_sh : dw.stBid ≠ dw.headBid := hnd.1.2.2.1
  have hne_ph : dw.prevBid ≠ dw.headBid := hnd.2.2.1.1
  have hfr : dbC1_Frame m mC dw := by
    refine ⟨fun b h1 h2 h3 => (hbmC.otherEq b h1).trans ((hBFm.otherEq b h1).trans
      ((hmmH.2.1 b h2).trans ((hmmP.2.1 b h3).trans (hbm.otherEq b h1)))), fun s0' hs0' => ?_⟩
    obtain ⟨s1, hs1, hme, hby⟩ := hbm.blkRel s0' hs0'
    have hs3 : m3.blocks dw.stBid = some s1 := (hmmH.2.1 _ hne_sh).trans ((hmmP.2.1 _ hne_sp).trans hs1)
    obtain ⟨s2, hs2, hme2, hby2⟩ := hBFm.blkRel s1 hs3
    obtain ⟨s3, hs3', hme3, hby3⟩ := hbmC.blkRel s2 hs2
    exact ⟨s3, hs3', hme.trans (hme2.trans hme3), fun i hi => by
      rw [hby3 i (fun hh => hi (Or.inr (Or.inl hh))), hby2 i (fun hh => hi (Or.inr (Or.inr hh))),
        hby i (fun hh => hi (Or.inl hh))]⟩
  obtain ⟨s1x, hs1x, _, _⟩ := hbm.blkRel sblk0 hsb0
  have hs3x : m3.blocks dw.stBid = some s1x := (hmmH.2.1 _ hne_sh).trans ((hmmP.2.1 _ hne_sp).trans hs1x)
  obtain ⟨sLx, hsLx, _, _⟩ := hBFm.blkRel s1x hs3x
  have hC1 : Sem.readVal prog.tags mC dw.stBid (Int64.ofNat 128) (.int .u32) =
      Sem.readVal prog.tags m1 dw.stBid (Int64.ofNat 128) (.int .u32) := by
    rw [hbmC.readVal_nat_unchanged hsLx (by decide) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hBFm.readVal_nat_unchanged hs3x (by decide) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      readVal_eq_of_blocks_eq prog.tags ((hmmH.2.1 _ hne_sh).trans (hmmP.2.1 _ hne_sp))]
  have hmsC : readNatField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "match_start" = some msL := by
    unfold readNatField? at hmsL ⊢
    rw [hbmC.readField?_unchanged hok hcs hsLx (fun fd hmem hname j hj hP => by
      have := List.all_eq_true.mp ml_untouched_bl fd hmem
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with (h1 | h1) | h1
      · rw [hname] at h1; exact absurd h1 (by decide)
      all_goals omega)]
    exact hmsL
  obtain ⟨sA, hsA, hmA, _⟩ := hfr.2 sblk0 hsb0
  have hrfA : ∀ fld, fld ∉ (["ins_h", "match_length", "match_start"] : List String) →
      readField? prog.tags mC (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    hfr.readField?_st hok hcs hsb0 (dbC1_fif_field_untouched hf)
  have hmlm := q2
  have hrdA : Sem.readVal prog.tags mC dw.stBid (Int64.ofNat 160) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 v.toNat)) := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hrdC
  have hnA : ∀ fld, fld ∉ (["ins_h", "match_length", "match_start"] : List String) →
      readNatField? prog.tags mC (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrfA fld hf]
  -- registers after `hash_head = …`
  have hs_rH : (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy).lookup "s" =
      some (.ptr dw.stBid 0, huffSPtrTy) := (RegEnv.lookup_set_ne r _ _ (by decide)).trans hs_r0
  have hbfH : (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy).lookup "bflush" =
      some (vbf, .int .i32) := (RegEnv.lookup_set_ne r _ _ (by decide)).trans hbf
  have htyH : ScratchTyped fastScratch s0
      { regs := RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy, stack := [], mem := mC, os := os } :=
    scratchTyped_set htyM hhh
  have hregsH : ∀ x, x ∉ fastScratch →
      (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy).lookup x = s0.regs.lookup x := fun x hx' =>
    (RegEnv.lookup_set_ne r _ _ (fun e => hx' (by rw [← e]; decide))).trans (hregs x hx')
  have hlenH : (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy).length = r.length := by simp
  generalize hrH : RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy = rH at hs_rH hbfH htyH hregsH hlenH ⊢
  -- the inline tally
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine dbC1_huff_tally_vcF h hs_rH hinv hfr r7 r8 hroom q5 hlk hlk1
    (fun m4 ccv litBuf pblk0 hlb hpb0 htbm hsn4 hfreq4 hbytes4 => ?_)
  -- `bflush = (s->sym_next == s->sym_end)`
  have hbf' : RegEnv.lookup (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: rH) "bflush" =
      some (vbf, .int .i32) := by
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hbfH
  have hs_r' : RegEnv.lookup (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: rH) "s" =
      some (.ptr dw.stBid 0, huffSPtrTy) := by
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_rH
  have hsA_some : mC.blocks dw.stBid = some sA := hsA
  have hcc256 : ccv.toNat < 256 := ccv.isLt
  have hcc573 : ccv.toNat < 573 := by omega
  have hsn4n : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "sym_next" = some (snS + 3) :=
    readNatField?_of_readVal_u32_bl hok fd_sym_next rfl hsn4 (by omega)
  have hse4 : readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "sym_end" =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_end" :=
    (htbm.readField?1_unchanged hok hcs hsA_some (fun fd hmem hname j hj hP =>
      huffEmit_field_untouched hcc573 (by decide) fd hmem hname j hj (by
        unfold HuffEmitMod; rcases hP with h1 | h1 <;> omega))).trans (hrfA _ (by decide))
  obtain ⟨hse32, hse_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl fd_sym_end rfl r8
  obtain ⟨hsn32, hsn_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl fd_sym_next rfl hsn4n
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hbf',
    vcDiscardAssignVarCont_some, vcExprR_paren_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hsn_rf ?_
  refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) (hse4.trans hse_rf) ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl _ hsn32, u32_rt_bl _ hse32]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  first | rw [hbf', vcDiscardAssignStepCont_some] | (dsimp only; rw [hbf', vcDiscardAssignStepCont_some])
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int_pure (k2 := .i32) rfl ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv
  -- the new `bflush` value
  generalize hbfv : BitVec.ofInt IntKind.i32.bits
    (valIntNum IntKind.i32 (if cmpOrd BinOp.eq ((snS + 3 : Nat) : Int) (seS : Int) = true then 1 else 0)) = bfv
  have hbfv_prop : bfv.toInt ≠ 0 ↔ snS + 3 = seS := by
    subst hbfv
    by_cases hq : snS + 3 = seS
    · rw [cmpOrd_eq_true (by omega)]; simp only [↓reduceIte, hq, iff_true]; decide
    · rw [cmpOrd_eq_false (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte, hq, iff_false]; decide
  have hex : SymState.exitBlock
      { regs := RegEnv.set (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: rH) "bflush" (.int .i32 bfv) (.int .i32),
        stack := [], mem := m4, os := os } rH.length 0 =
      { regs := rH.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m4, os := os } := by
    simp [SymState.exitBlock, RegEnv.set_cons]
  rw [hex]
  have hs_rB : (rH.set "bflush" (.int .i32 bfv) (.int .i32)).lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) :=
    (RegEnv.lookup_set_ne rH _ _ (by decide)).trans hs_rH
  -- block facts at `m4`
  obtain ⟨s4, hs4, hm4, _⟩ := htbm.blk1Rel sA hsA
  have hlk_rd : Sem.readVal prog.tags m dw.stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 look)) := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hlk
    simpa [Sem.readVal, CTy.unqual] using h1
  have hss_rd : Sem.readVal prog.tags m dw.stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ssS)) := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q5
    simpa [Sem.readVal, CTy.unqual] using h1
  have hlk32 : look < 2 ^ 32 := (readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hlk).1
  have hss32 : ssS < 2 ^ 32 := (readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q5).1
  have hlk_rd4 : Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 look)) := by
    rw [htbm.readVal1_nat_unchanged hsA (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rcases hP with h1 | h1 <;> omega),
      hfr.readVal_st hsb0 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hlk_rd
  -- `s->lookahead--`
  have hlk_tn : (BitVec.ofNat 32 look).toNat = look := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlk32]
  have hlkpos : 1 ≤ (BitVec.ofNat 32 look).toNat := by omega
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vc_stField_postDec_u32 (fld := "lookahead") (off := 180) (oldV := BitVec.ofNat 32 look) hs_rB
    (fl_state_bl h (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hs4 (hm4.2.2.1.trans (hmA.2.2.1.trans hrw0)) (by rw [hm4.1, hmA.1]; exact hsz0)
    (by rw [hm4.2.2.2.2, hmA.2.2.2.2]; exact hba0) hlk_rd4
    hlkpos (fun m5 hbm5 hrd5 => ?_)
  dsimp only
  obtain ⟨s5, hs5, hm5, _⟩ := hbm5.blkRel s4 hs4
  have hss_rd5 : Sem.readVal prog.tags m5 dw.stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ssS)) := by
    rw [hbm5.readVal_nat_unchanged hs4 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      htbm.readVal1_nat_unchanged hsA (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rcases hP with h1 | h1 <;> omega),
      hfr.readVal_st hsb0 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hss_rd
  -- `s->strstart++`
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  refine vc_stField_postInc_u32 (fld := "strstart") (off := 172) (oldV := BitVec.ofNat 32 ssS) hs_rB
    (fl_state_bl h (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hs5 (hm5.2.2.1.trans (hm4.2.2.1.trans (hmA.2.2.1.trans hrw0))) (by rw [hm5.1, hm4.1, hmA.1]; exact hsz0)
    (by rw [hm5.2.2.2.2, hm4.2.2.2.2, hmA.2.2.2.2]; exact hba0) hss_rd5 (fun m6 hbm6 hrd6 => ?_)
  dsimp only
  show K.normal (SymState.exitBlock _ _ 0)
  rw [SymState.exitBlock_self_bl _ (by simp [hlenH]) (show List.length ([] : Env) = 0 from rfl)]
  refine hN _ (by simp [hlenH]) rfl ?_
  -- composed footprint `m → m6`
  have hne := DeflateStateInvCore.stBid_ne_pbufBid hinv.1
  have hpb0m : m.blocks dw.pbufBid = some pblk0 :=
    (hfr.1 _ (Ne.symm hne) (Ne.symm hnd.2.2.2.1) (Ne.symm hnd.2.2.1.2)).symm.trans hpb0
  have hlb_m : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf :=
    (hnA _ (by decide)).symm.trans hlb
  have T6 := (htbm.trans (TwoBlkMut.of_blkMut1 hne hbm5)).trans (TwoBlkMut.of_blkMut1 hne hbm6)
  have Tt : TwoBlkMut mC m6 dw.stBid dw.pbufBid (HuffEmitMod ccv.toNat)
      (fun i => litBuf + snS ≤ i ∧ i < litBuf + snS + 3) :=
    T6.mono (fun i hi => by unfold HuffEmitMod; rcases hi with ((h1 | h1) | h1) | h1 <;> omega)
      (fun i hi => by rcases hi with (h1 | h1) | h1 <;> first | exact h1.elim | exact h1)
  have T46 := (TwoBlkMut.of_blkMut1 hne hbm5).trans (TwoBlkMut.of_blkMut1 hne hbm6)
  have hrv46 : ∀ off ty, off < 2 ^ 63 → (∀ j < sizeofTy prog.tags ty, ¬ ((180 ≤ off + j ∧ off + j < 184) ∨
      (172 ≤ off + j ∧ off + j < 176))) →
      Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat off) ty :=
    fun off ty hlt hd => T46.readVal1_nat_unchanged hs4 hlt (fun j hj hP => hd j hj (by
      rcases hP with h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1))
  have hrfE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h", "match_start"] : List String) →
      readField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hnf
    have hnf5 : fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree"] : List String) := by
      intro hm'; apply hnf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm' ⊢
      rcases hm' with h' | h' | h' | h' | h' <;> simp [h']
    have hins : fld ∉ (["ins_h", "match_length", "match_start"] : List String) := by
      intro hm'; apply hnf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm' ⊢
      rcases hm' with h' | h' | h' <;> simp [h']
    exact (Tt.readField?1_unchanged hok hcs hsA
      (fun fd hmem hname j hj => huffEmit_field_untouched hcc573 hnf5 fd hmem hname j hj)).trans (hrfA fld hins)
  have hnE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h", "match_start"] : List String) →
      readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrfE fld hf]
  have hiE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h", "match_start"] : List String) →
      readIntField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrfE fld hf]
  -- the four changed fields at `m6`
  have hml6 : readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "match_length" = some v.toNat := by
    refine readNatField?_of_readVal_u32_bl hok (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ (v.isLt)
    rw [hrv46 160 _ (by decide) (fun j hj hP => by rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      htbm.readVal1_nat_unchanged hsA (by decide) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rcases hP with h1 | h1 <;> omega)]
    exact hrdA
  have hms6 : readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "match_start" = some msL := by
    unfold readNatField? at hmsC ⊢
    rw [Tt.readField?1_unchanged hok hcs hsA (fun fd hmem hname j hj =>
      huffEmit_field_untouched hcc573 (by decide) fd hmem hname j hj)]
    exact hmsC
  have hlk6 : readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - 1) := by
    refine readNatField?_of_readVal_u32_bl hok (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ (by omega)
    rw [hbm6.readVal_nat_unchanged (off := 180) hs5 (by decide) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega), hrd5]
    exact congrArg (fun x => some (Val.int IntKind.u32 (BitVec.ofNat 32 (x - 1)))) hlk_tn
  have hss6 : readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ssS + 1) := by
    have hlt : ssS + 1 < 2 ^ 32 := by
      obtain ⟨wbits, wsize, _, winSize, _, _, _, _, _, w6, w7, _, w9, _, _, _, _, _, _, _, _, _, _, _, ssX, _, lkX,
        _, _, _, _, _, _, _, _, _, _, _, _, _, q5', _, q7', _, _, _, _, _, _, _, _, _, e2', _⟩ :=
        hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
      have e5' : ssX = ssS := Option.some.inj (q5'.symm.trans q5)
      have hpw : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) w6
      omega
    refine readNatField?_of_readVal_u32_bl hok (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ hlt
    rw [hrd6]
    exact congrArg (fun x => some (Val.int IntKind.u32 x)) (BitVec.ofNat_add_ofNat (n := 32) ssS 1)
  have hsn6 : readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "sym_next" = some (snS + 3) := by
    refine readNatField?_of_readVal_u32_bl hok fd_sym_next rfl ?_ (by omega)
    rw [hrv46 5900 _ (by decide) (fun j hj hP => by rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hsn4
  -- frames for the emission lemmas
  obtain ⟨s6, hs6, hm6', _⟩ := Tt.blk1Rel sA hsA
  have hm6 : BlockMetaEq sblk0 s6 := hmA.trans hm6'
  obtain ⟨p6, hp6, hmp6, hbp6⟩ := Tt.blk2Rel pblk0 hpb0
  have hRv : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 → (∀ j < sizeofTy prog.tags ty, ¬ HuffEmitMod ccv.toNat (off + j)) →
      (∀ j < sizeofTy prog.tags ty, ¬ ((128 ≤ off + j ∧ off + j < 132) ∨ (160 ≤ off + j ∧ off + j < 164) ∨ (176 ≤ off + j ∧ off + j < 180))) →
      Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty :=
    fun off ty hlt hd hd2 => (Tt.readVal1_nat_unchanged hsA hlt hd).trans (hfr.readVal_st hsb0 hlt hd2)
  have hsym_inv : DeflateSymTreeInv prog.tags m dw := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsym_inv' := hsym_inv
  dsimp only [DeflateSymTreeInv] at hsym_inv'
  rcases hsym_inv' with ⟨lb_s, sn_s, _, _, pb_s, hlb_s, hsn_s, hol, hsl, hpb_s, hol0, hsl0, hsn_mod, _, hlt_rd0, hdt_rd0, _⟩
  rw [hlb_m, Option.some.injEq] at hlb_s; subst lb_s; rw [r7, Option.some.injEq] at hsn_s; subst sn_s
  rw [hpb0m, Option.some.injEq] at hpb_s; subst pb_s
  subst hol0 hsl0
  have hlbE : lbS = litBuf := Option.some.inj (rlb.symm.trans hlb_m)
  subst hlbE
  have hpbE : pblkS = pblk0 := Option.some.inj (pb1.symm.trans hpb0m)
  subst hpbE
  have hcc_u8 : (UInt8.ofNat ccv.toNat).toNat = ccv.toNat := uint8_ofNat_toNat_bl hcc256
  have hb4 := hbytes4 p6 ((hbm5.otherEq _ (Ne.symm hne)).symm.trans ((hbm6.otherEq _ (Ne.symm hne)).symm.trans hp6))
  have hfreq6 : Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat (212 + 4 * ccv.toNat)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblkS lbS (snS / 3) ccv.toNat + 1))) := by
    rw [hrv46 _ _ (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    simpa using hfreq4
  have hsym2 : DeflateSymTreeInv prog.tags m6 dw := by
    refine deflateSymTreeInv_tally_lit (lc := UInt8.ofNat ccv.toNat) hsym_inv hlb_m r7 hpb0m
      ((hnE _ (by decide)).trans hlb_m) hsn6 ((hnE _ (by decide)).trans hol) ((hnE _ (by decide)).trans hsl) hp6
      (fun j hj => hbp6 _ (by omega)) (by simpa using hb4.1) (by simpa using hb4.2.1) hb4.2.2
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP
        rw [hcc_u8] at hne'; omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega))
      (fun v hv => ?_)
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega))
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega))
    rw [hcc_u8] at hv ⊢
    rw [hlt_rd0 _ (by omega)] at hv
    have hv2 := eq_of_heq (Val.int.inj (Option.some.inj hv)).2
    subst hv2
    rw [hfreq6, bv16_ofNat_succ]
  have hst2 : HeapRwBlock m6 dw.stBid 5968 8 :=
    ⟨s6, hs6, hm6.2.2.2.1.trans hk0, hm6.2.2.1.trans hrw0, by rw [hm6.1]; exact hsz0, by rw [hm6.2.1]; exact hal0⟩
  have hsb6 : m6.blocks sb = m.blocks sb :=
    (Tt.otherEq sb hsb'.1 hsb'.2.2.2.2).trans (hfr.1 sb hsb'.1 hsb'.2.2.2.1 hsb'.2.2.1)
  -- head / prev facts at `m6`
  have hhd63 : m6.blocks dw.headBid = m3.blocks dw.headBid :=
    (Tt.otherEq _ (Ne.symm hne_sh) hnd.2.2.2.1).trans ((hbmC.otherEq _ (Ne.symm hne_sh)).trans (hBFm.otherEq _ (Ne.symm hne_sh)))
  have hpv63 : m6.blocks dw.prevBid = m3.blocks dw.prevBid :=
    (Tt.otherEq _ (Ne.symm hne_sp) hnd.2.2.1.2).trans ((hbmC.otherEq _ (Ne.symm hne_sp)).trans (hBFm.otherEq _ (Ne.symm hne_sp)))
  have hpv32 : m3.blocks dw.prevBid = m2.blocks dw.prevBid := hmmH.2.1 _ hne_ph
  have hhd21 : m2.blocks dw.headBid = m1.blocks dw.headBid := hmmP.2.1 _ (Ne.symm hne_ph)
  have hhd10 : m1.blocks dw.headBid = m.blocks dw.headBid := hbm.otherEq _ (Ne.symm hne_sh)
  have hpv10 : m1.blocks dw.prevBid = m.blocks dw.prevBid := hbm.otherEq _ (Ne.symm hne_sp)
  have hImod : I = ssS % wsize := by
    rw [hI, wb4, wb3]
    first | exact Nat.and_two_pow_sub_one_eq_mod _ _ | exact Nat.and_pow_two_sub_one_eq_mod _ _
  have hss16 : ssS < 65536 := by
    obtain ⟨wbX, wsX, _, wzX, _, _, _, _, _, w6, w7, _, w9, _, _, _, _, _, _, _, _, _, _, _, ssX, _, lkX,
      _, _, _, _, _, _, _, _, _, _, _, _, _, q5', _, q7', _, _, _, _, _, _, _, _, _, e2', _⟩ :=
      hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e5' : ssX = ssS := Option.some.inj (q5'.symm.trans q5)
    have e7' : lkX = look := Option.some.inj (q7'.symm.trans hlk)
    have hpw : 2 ^ wbX ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) w6
    omega
  have hW32 : W.toNat < 2 ^ 32 := W.isLt
  have hih6 : readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "ins_h" = some W.toNat := by
    refine readNatField?_of_readVal_u32_bl hok (fld := "ins_h") (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ hW32
    rw [hrv46 128 _ (by decide) (fun j hj hP => by rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      htbm.readVal1_nat_unchanged hsA (by decide) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rcases hP with h1 | h1 <;> omega),
      hC1, hrd1,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]

  have hcore : DeflateStateInvCore prog.tags gEnv m6 (.ptr sb soff) dw := by
    refine deflateStateInvCore_emitInsD (k := 1) (lc := ccv.toNat) hinv.1 hinv.2.2.1 hsb6
      ((Tt.otherEq _ (Ne.symm hnd.1.1) hnd.2.1.2.2).trans (hfr.1 _ (Ne.symm hnd.1.1) hnd.2.1.2.1 hnd.2.1.1))
      (fun pblk' hp' => by
        rw [← hpv10] at hp'
        obtain ⟨b', hb', hme, _⟩ := hmmP.2.2 _ hp'
        exact ⟨b', by rw [hpv63, hpv32]; exact hb', hme⟩)
      (fun hblk' hh' => by
        rw [← hhd10, ← hhd21] at hh'
        obtain ⟨b', hb', hme, _⟩ := hmmH.2.2 _ hh'
        exact ⟨b', by rw [hhd63]; exact hb', hme⟩)
      (fun ws hws => by
        have e := Option.some.inj (rws.symm.trans hws); subst e
        have h1 : NonPtrBytes m1 dw.prevBid (2 * wsize) := hpnp.congr_block hpv10
        have h2 : NonPtrBytes m2 dw.prevBid (2 * wsize) :=
          fw_nonPtr_mut (by rw [hpv10]; exact hpb)
            (by rw [hImod]; have := Nat.mod_lt ssS (show 0 < wsize by omega); omega)
            hmmP ⟨_, hrdP⟩ h1
        exact h2.congr_block (hpv63.trans hpv32))
      hst2 hrfE hmlm hml6 hmlv2 hms6 hlk hlk6 q5 hss6 r7 hsn6 r8 hroom hlk1

      (fun bks hb => by obtain ⟨_, hmX, _, _, this⟩ := hx.2.2.1 ssS bks snS seS q5 hb r7 r8; have := Option.some.inj (hmX.symm.trans hma); push_cast; omega)
      hlvl hlvl0 hpend (fun pblk hp => ?_) hcc573
      (fun off h1 h2 ty hsz => hRv off ty (by omega) (fun j hj hP => by unfold HuffEmitMod at hP; omega)
        (fun j hj hP => by omega))
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega))
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega))
      ⟨_, hfreq6⟩ (dc := 0) (by decide)
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega))
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega))
      ⟨_, by
        rw [hRv _ _ (by omega) (fun j hj hP => by
          rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega) (fun j hj hP => by
          rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
        exact hdt_rd0 0 (by decide)⟩
      hsym2 (hix := W.toNat) (ih' := W.toNat) (oldHv := oldHv) (Nat.le_refl 1) hins0
      (fun hs' hhs' => by have e := Option.some.inj (f3.symm.trans hhs'); subst e; omega) hih6 hold
      (by rw [readVal_eq_of_blocks_eq prog.tags hhd63]; exact hrdH)
      (HB := hblk.size) (fun hs' hhs' => by have e := Option.some.inj (f3.symm.trans hhs'); subst e; exact k3)
      (fun i hi hsz => by
        rw [readVal_eq_of_blocks_eq prog.tags hhd63, hothH i hi hsz,
          readVal_eq_of_blocks_eq prog.tags (hhd21.trans hhd10)])
      (fun ws hws => by
        have e := Option.some.inj (rws.symm.trans hws); subst e
        refine ⟨by rw [readVal_eq_of_blocks_eq prog.tags (hpv63.trans hpv32), ← hImod]; exact hrdP, fun j hj hjne => ?_⟩
        rw [readVal_eq_of_blocks_eq prog.tags (hpv63.trans hpv32), hothP j (by rw [hImod]; exact hjne) (by omega),
          readVal_eq_of_blocks_eq prog.tags hpv10])
    rw [hpb0m, Option.some.injEq] at hp; subst hp

    refine ⟨p6, hp6, hmp6.2.2.2.1, hmp6.2.2.1, hmp6.1, hmp6.2.1, fun lb hlb' j hj => ?_⟩
    have elb : lb = lbS := Option.some.inj (hlb'.symm.trans hlb_m)
    subst elb
    by_cases hjs : j < snS
    · rw [hbp6 _ (by omega)]; exact pb7 j hjs
    · by_cases hj0 : j = snS
      · subst hj0; exact ⟨_, hb4.1⟩
      · by_cases hj1 : j = snS + 1
        · subst hj1; exact ⟨_, by rw [← Nat.add_assoc]; exact hb4.2.1⟩
        · have hj2 : j = snS + 2 := by omega
          subst hj2; exact ⟨_, by rw [← Nat.add_assoc]; exact hb4.2.2⟩
  have hinv6 : DeflateStateInv prog.tags gEnv m6 (.ptr sb soff) dw :=
    deflateStateInv_emitInsD hinv hcore hrfE (hix := W.toNat) (Nat.le_refl 1) (by omega) hins0
      (by rw [readVal_eq_of_blocks_eq prog.tags hhd63]; exact hrdH) hss16
      (HB := hblk.size) (fun hs' hhs' => by have e := Option.some.inj (f3.symm.trans hhs'); subst e; exact k3)
      (fun i hi hsz => by
        rw [readVal_eq_of_blocks_eq prog.tags hhd63, hothH i hi hsz,
          readVal_eq_of_blocks_eq prog.tags (hhd21.trans hhd10)])
      hmlm hml6 hmlv2 hlk hlk6 q5 hss6 hma hlvl hlvl0 hx.1

  obtain ⟨pbk, hpbk, hpk0, _⟩ := hinv.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
  rw [hpb0m, Option.some.injEq] at hpbk; subst hpbk
  obtain ⟨hbk, hhbk, hhk0, _⟩ := hinv.1.owned_heap dw.headBid (by simp [DeflateWitness.ownedList])
  obtain ⟨pvk, hpvk, hpvk0, _⟩ := hinv.1.owned_heap dw.prevBid (by simp [DeflateWitness.ownedList])
  have heff : LocalEffect m m6 os os [] (fun b => b = dw.stBid ∨ b = dw.pbufBid ∨ b = dw.headBid ∨ b = dw.prevBid)
      (fun _ => False) (fun _ => False) := by
    refine ⟨Nat.le_trans hbm.nextLe (Nat.le_trans hmmP.1 (Nat.le_trans hmmH.1 (Nat.le_trans hBFm.nextLe (Nat.le_trans hbmC.nextLe Tt.nextLe)))), rfl,
      fun b _ _ hn _ => (Tt.otherEq b (fun e => hn (Or.inl e)) (fun e => hn (Or.inr (Or.inl e)))).trans
        (hfr.1 b (fun e => hn (Or.inl e)) (fun e => hn (Or.inr (Or.inr (Or.inl e))))
          (fun e => hn (Or.inr (Or.inr (Or.inr e))))), ?_, fun _ hf => False.elim hf, ?_⟩
    · rintro b blk hb (ht | e | e | e | e) _
      · exact False.elim (touchesBlock_nil b ht)
      · subst e
        obtain ⟨s1, hs1, hme1, _⟩ := hfr.2 blk hb
        obtain ⟨s2, hs2, hme2, _⟩ := Tt.blk1Rel s1 hs1
        exact ⟨s2, hs2, hme1.trans hme2, fun hn => False.elim (hn (Or.inl rfl))⟩
      · subst e
        obtain ⟨s2, hs2, hme2, _⟩ := Tt.blk2Rel blk
          ((hfr.1 _ (Ne.symm hne) (Ne.symm hnd.2.2.2.1) (Ne.symm hnd.2.2.1.2)).trans hb)
        exact ⟨s2, hs2, hme2, fun hn => False.elim (hn (Or.inr (Or.inl rfl)))⟩
      · subst e
        rw [← hhd10, ← hhd21] at hb
        obtain ⟨b', hb', hme, _⟩ := hmmH.2.2 _ hb
        exact ⟨b', by rw [hhd63]; exact hb', hme, fun hn => False.elim (hn (Or.inr (Or.inr (Or.inl rfl))))⟩
      · subst e
        rw [← hpv10] at hb
        obtain ⟨b', hb', hme, _⟩ := hmmP.2.2 _ hb
        exact ⟨b', by rw [hpv63, hpv32]; exact hb', hme, fun hn => False.elim (hn (Or.inr (Or.inr (Or.inr rfl))))⟩
    · intro b blk hnone hsome
      have h1 : b ≠ dw.stBid := fun e => by subst e; rw [hsb0] at hnone; cases hnone
      have h2 : b ≠ dw.pbufBid := fun e => by subst e; rw [hpb0m] at hnone; cases hnone
      have h3 : b ≠ dw.headBid := fun e => by subst e; rw [hhbk] at hnone; cases hnone
      have h4 : b ≠ dw.prevBid := fun e => by subst e; rw [hpvk] at hnone; cases hnone
      rw [Tt.otherEq b h1 h2, hfr.1 b h1 h3 h4, hnone] at hsome; cases hsome
  have hlib6 : LibGlobalsOk prog gEnv m0 os0 m6 os := by
    refine LocalEffect.to_libGlobalsOk hlibm heff
      (fun x hm0x hne' => ⟨fun ht => touchesBlock_nil x ht, ?_, fun hf => hf⟩)
    rcases Option.isSome_iff_exists.mp hm0x with ⟨blk0, hblk0⟩
    have hro0 := hlibm.2.1.1 x blk0 hblk0 hne'
    have hinit := (hlibm.2.2.roGlobals x hm0x hne').trans hblk0
    rintro (e | e | e | e) <;> subst e
    · rw [hsb0, Option.some.injEq] at hinit; subst hinit; rw [hk0] at hro0; cases hro0.2
    · rw [hpb0m, Option.some.injEq] at hinit; subst hinit; rw [hpk0] at hro0; cases hro0.2
    · rw [hhbk, Option.some.injEq] at hinit; subst hinit; rw [hhk0] at hro0; cases hro0.2
    · rw [hpvk, Option.some.injEq] at hinit; subst hinit; rw [hpvk0] at hro0; cases hro0.2
  obtain ⟨hstep, hFP, hP2⟩ := emit_step_and_pre2ID (k := 1) hpre hlib6
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      exact heff)

    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      have es := hinv.1.2.2.2.2.2.2.2.1.symm.trans hinv'.1.2.2.2.2.2.2.2.1
      simp only [Option.some.injEq, Val.ptr.injEq] at es
      obtain ⟨rfl, rfl⟩ := es
      exact hinv6)
    hrfE hlk hlk6 q5 hss6 r7 hsn6 r8 (Nat.le_refl _) hlk1 (by decide)
  have hstrm_m := hinv.1.2.2.2.2.2.2.2.1
  have hai6 : readNatField? prog.tags m6 (.ptr sb soff) "z_stream_s" "avail_in" = some aI :=
    (readNatField?_congr_block _ hsb6).trans r_ai
  have hmeasE : blockLoopMeas prog.tags { regs := r, stack := [], mem := m, os := os } = look + aI :=
    blockLoopMeas_eq hs_r hlk hstrm_m r_ai
  have hmeas6 : blockLoopMeas prog.tags
      { regs := rH.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m6, os := os } = (look - 1) + aI :=
    blockLoopMeas_eq hs_rB hlk6 ((hrfE _ (by decide)).trans hstrm_m) hai6
  have hos0 : os = s0.os := hos
  refine ⟨hos, hs0, fun x hx' => (RegEnv.lookup_set_ne rH _ _ (fun e => hx' (by rw [← e]; decide))).trans (hregsH x hx'),
    dw.stBid, flush, bfv, hl1, hl2, RegEnv.lookup_set_eq _ hbfH, hFP,
    blockPostComposes_step hcomp (hos0 ▸ hpre) (hos0 ▸ hstep), by omega, fun hz => hP2 ?_, fun hnz => ?_,
    scratchTyped_set htyH hbfH, fun e a c => by
      obtain ⟨hM3, hf3⟩ := dbK3_m11_ins h hinv (hgM e a c) hpostK q5 hlk h3'
      have q5' : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "strstart" = some ssS := by
        unfold readNatField? at q5 ⊢; rw [hf3 _ (by decide)]; exact q5
      have hlk' : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look := by
        unfold readNatField? at hlk ⊢; rw [hf3 _ (by decide)]; exact hlk
      exact dbK3_m11_of_frame hM3 ((hrfE "head" (by decide)).trans (hf3 "head" (by decide)).symm)
        ((hrfE "hash_size" (by decide)).trans (hf3 "hash_size" (by decide)).symm)
        (fun a1 b1 c1 d1 r1 r2 r3 r4 => by
          rw [q5', Option.some.injEq] at r1; rw [hlk', Option.some.injEq] at r2
          rw [hss6, Option.some.injEq] at r3; rw [hlk6, Option.some.injEq] at r4
          subst r1 r2 r3 r4; omega)
        ⟨ssS, look, q5', hlk'⟩
        (fun hb hh => by
          have e1 := Option.some.inj (hh.symm.trans ((hf3 "head" (by decide)).trans (dbK3_head_of_inv hinv)))
          injection e1 with e2
          subst e2
          exact (Tt.otherEq _ (Ne.symm hne_sh) hnd.2.2.2.1).trans ((hbmC.otherEq _ (Ne.symm hne_sh)).trans
            (hBFm.otherEq _ (Ne.symm hne_sh))))
        (fun _ _ _ => ⟨s6, hs6, hm6.2.2.2.1.trans hk0⟩)⟩
  · have : ¬ (snS + 3 = seS) := fun hq => (hbfv_prop.mpr hq) hz
    omega
  · refine ⟨⟨snS + 3, hsn6, by omega⟩, ?_⟩
    obtain ⟨lf, hlf1, hlf2⟩ := hx.1
    exact ⟨⟨lf, (hiE _ (by decide)).trans hlf1, hlf2⟩,
      dbA2_loopX_emit hx.2.2.2.2 (fun fld hm => hrfE fld (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide)) r7 hsn6 q5 hss6 (by omega) hma hstatusA2⟩



noncomputable def dbC1_deflateFastSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
   
    (hPL : dbQ3_FastPrevLenClause prog gEnv m0 os0) (hBF : dbQ3_LmByteFrame prog gEnv m0 os0)
    (hHW : dbP2_MidHW prog gEnv m0 os0)
    (hE : dbB3_EntryObl prog gEnv m0 os0) (hG : dbQ4_InsLoopGlue prog gEnv m0 os0)
    (hM11 : FastBreakM11 prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  dbTop_deflateFastSpec h userExt hPL hBF hHW hE hG
    (dbC1_fastLitAfterLm_holds h userExt _ _ _ _ hBF) hM11

end Zlib.Proof
