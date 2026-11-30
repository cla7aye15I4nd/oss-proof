import Zlib.Proof.Deflate.Stored.Tail.T

/-!
# `deflate_stored` C1 slide, first part: `block_start -= w_size; strstart -= w_size;`
(`Zlib.Proof.DeflateStoredTailU`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem ds_memMut_widen {m m' : Mem} {b : BlockId} {lo hi lo' hi' : Nat} (h : MemMutRange m m' b lo hi)
    (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : MemMutRange m m' b lo' hi' := by
  refine ⟨h.1, h.2.1, fun blk hb => ?_⟩
  obtain ⟨blk', hb', hmeta, hbytes⟩ := h.2.2 blk hb
  exact ⟨blk', hb', hmeta, fun i hi => hbytes i (by omega)⟩

theorem ds_bs_sub_side (bs : Int) (w : BitVec IntKind.u32.bits) (h0 : 0 ≤ bs) (h1 : bs < 2 ^ 62) :
    (vcIntBinOp .sub .i64 (BitVec.ofInt IntKind.i64.bits bs) .u32 w).1 := by
  show IntKind.i64.signed = true → IntKind.i64.inRange
    (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits bs))) -
      valIntNum .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum .u32 w))) = true
  intro _
  have hl : w.toNat < 4294967296 := w.isLt
  have e63 : (2 : Int) ^ (IntKind.i64.bits - 1) = 2 ^ 63 := rfl
  have e1 : valIntNum .i64 (BitVec.ofInt IntKind.i64.bits bs) = bs :=
    BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)
  have e2 : valIntNum .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum .u32 w)) = (w.toNat : Int) := by
    show (BitVec.ofInt IntKind.i64.bits (w.toNat : Int)).toInt = _
    exact BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)
  rw [e1, e1, e2]
  simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq]
  show -(2 ^ 63 : Int) ≤ _ ∧ _ ≤ (2 ^ 63 : Int) - 1
  omega

theorem ds_bs_sub_val (bs : Int) (w : BitVec IntKind.u32.bits) (h0 : 0 ≤ bs) (h1 : bs < 2 ^ 62) :
    (BitVec.ofInt IntKind.i64.bits (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits
      (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits bs)) -
        BitVec.ofInt IntKind.i64.bits (valIntNum .u32 w)))).toInt = bs - w.toNat := by
  have hl : w.toNat < 4294967296 := w.isLt
  have e63 : (2 : Int) ^ (IntKind.i64.bits - 1) = 2 ^ 63 := rfl
  have e1 : valIntNum .i64 (BitVec.ofInt IntKind.i64.bits bs) = bs :=
    BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)
  have e2 : valIntNum .u32 w = (w.toNat : Int) := rfl
  have e4 : (BitVec.ofInt IntKind.i64.bits (w.toNat : Int)).toInt = (w.toNat : Int) :=
    BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)
  rw [e2, e1]
  have e3 : valIntNum .i64 (BitVec.ofInt IntKind.i64.bits bs - BitVec.ofInt IntKind.i64.bits (w.toNat : Int)) =
      bs - w.toNat := by
    show (BitVec.ofInt IntKind.i64.bits bs - BitVec.ofInt IntKind.i64.bits (w.toNat : Int)).toInt = _
    rw [BitVec.toInt_sub, BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega), e4,
      ← BitVec.toInt_ofInt, BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)]
  rw [e3]
  exact BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)

theorem ds_u32_subcast2 (x y : BitVec IntKind.u32.bits) (h : y.toNat ≤ x.toNat) :
    (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 x) -
      BitVec.ofInt IntKind.u32.bits (valIntNum .u32 y)))).toNat = x.toNat - y.toNat := by
  rw [ds_u32_cast_toNat, ds_u32_cast_id, ds_u32_cast_id]
  exact ds_toNat_sub x y h

theorem ds_sl_arith (ss bs : Int) (ssN ws wsz hw bsz : Nat) (hssN : ss = ssN) (e5 : 0 ≤ ss - bs)
    (hwb : (wsz : Int) ≤ bs) (hssle : ssN ≤ ws) (hws : ws = 2 * wsz) (hwsz : ws ≤ bsz) (hhw : ssN ≤ hw)
    (h32 : ssN < 2 ^ 32) :
    0 ≤ bs ∧ bs < 2 ^ 62 ∧ wsz ≤ ssN ∧ wsz + (ssN - wsz) ≤ bsz ∧ ssN - wsz ≤ wsz ∧
    (∀ j, j < ssN - wsz → wsz + j < hw) := by
  subst hssN
  refine ⟨by omega, by omega, by omega, by omega, by omega, fun j hj => by omega⟩

theorem dsTailSlideAVC_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : DsTailSlideAVC h userExt := by
  intro K s0 s stBid flush mb used _ _ _ h1 hc
  obtain ⟨r, stk, m, os⟩ := s
  have h1' := h1
  obtain ⟨hC, hv, ws, ssH, hH, _, _, _⟩ := h1'
  obtain ⟨hstk, hsr, _, dw, sb, soff, ai, hstd, hinv, hstrm, hai, htc, hsbo⟩ := ds_tailC_facts hC
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hoth, _⟩, _, _⟩ := hC
  simp only at hstk hsr hH hoth
  subst hstk hstd
  have hmc : r.lookup "memcpy" = none := hoth _ (by simp)
  obtain ⟨wsz, ws2, ss, look, bs, hwz, hws2, hss, hbs, w9, _, l2, e5, _⟩ := ds_inv_win hinv
  obtain ⟨ws3, hw, wblk, hws3, hwin, hwb, hwsz, _, _, hsshw, hbytes⟩ := ds_inv_win2 hinv
  have ews : ws3 = ws2 := Option.some.inj (hws3.symm.trans hws2)
  subst ws3
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, winSize, _, _, _, w4, _, _, _, _, _,
    _, ⟨blk, hblk, _, hbp, _, _⟩, _⟩
  have eblk : blk = wblk := Option.some.inj (hblk.symm.trans hwb)
  subst eblk
  have hcT := ((hc hv sb soff ai bs wsz hH hstrm hai hbs hwz).2 rfl).2
  have hok := internalStateLayoutOK_of_init h
  have hokz := zStreamLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨hss32, hss_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hss
  obtain ⟨hws32, hws_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hwz
  obtain ⟨_, _, hbs_rf⟩ := ds_rf_i64b hok rfl (by deflate_schema_field_tac) rfl hbs
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  obtain ⟨hbs0, hbs1, hwle, hsz, hle, hjb⟩ :=
    ds_sl_arith (ss : Int) bs ss ws2 wsz hw blk.size rfl e5 hcT (by omega) w9 hwsz (hsshw ss hss) hss32
  have hssT : (BitVec.ofNat IntKind.u32.bits ss).toNat = ss := ds_toNat_ofNat32 ss hss32
  have hwsT : (BitVec.ofNat IntKind.u32.bits wsz).toNat = wsz := ds_toNat_ofNat32 wsz hws32
  have hsb_st : sb ≠ dw.stBid := fun e => hsbo (by simp [e, DeflateWitness.ownedList])
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have zs := TypedCell.to_structAt_empty hokz htc
  have ss0 := ((TreesCore.DeflateStateInvCore.to_structAt_empty h hinv.1).withField (fld := "block_start")
    (by deflate_schema_field_tac) (readVal_of_readField?_schema hok rfl (by deflate_schema_field_tac) hbs_rf)).withField
    (fld := "strstart") (by deflate_schema_field_tac)
    (readVal_of_readField?_schema hok rfl (by deflate_schema_field_tac) hss_rf)
  have sh0 := SymHeap2.init (os := os) hsb_st zs ss0
  -- `s->block_start -= s->w_size;`
  rw [vcStmtListGen_cons_mk]
  unfold dsSlBs
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsr (by decide) List.not_mem_nil rfl rfl sh0.s2
    (by deflate_schema_field_tac) (by decide) ?_
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hws_rf ?_
  refine ds_sh2_compound2 (op := .subEq) (bop := .sub) (s := SymState.mk r [] m os) (fld := "block_start") sh0 rfl
    (by deflate_schema_field_tac) rfl (by decide) (by rw [FieldVals.set_ne _ _ (by decide), FieldVals.set_self])
    (fun _ hp => absurd hp List.not_mem_nil) ?_
  unfold vcBinary
  dsimp only [FieldDesc.ty, CTy.decay, CTy.unqual, CTy.intKind?]
  refine ⟨ds_bs_sub_side bs _ hbs0 hbs1, ?_⟩
  refine vcCast_of_pure rfl ?_
  refine ⟨⟨_, rfl⟩, fun m1 sh1 hmut1 => ?_⟩
  -- `s->strstart -= s->w_size;`
  have hws1 : readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits wsz)) :=
    (sh1.readField?_unchanged2 hcs rfl (by simp)).trans hws_rf
  rw [vcStmtListGen_singleton_mk]
  unfold dsSlSs
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsr (by decide) List.not_mem_nil rfl rfl sh1.s2
    (by deflate_schema_field_tac) (by decide) ?_
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hws1 ?_
  refine ds_sh2_compound2 (op := .subEq) (bop := .sub) (s := SymState.mk r [] m1 os) (fld := "strstart") sh1 rfl
    (by deflate_schema_field_tac) rfl (by decide) (by rw [FieldVals.set_ne _ _ (by decide), FieldVals.set_self])
    (fun _ hp => absurd hp List.not_mem_nil) ?_
  unfold vcBinary
  dsimp only [FieldDesc.ty, CTy.decay, CTy.unqual, CTy.intKind?]
  refine ⟨ds_s_u32 .sub _ _ (Or.inl rfl), ?_⟩
  refine vcCast_of_pure rfl ?_
  refine ⟨⟨_, rfl⟩, fun m2 sh2 hmut2 => ?_⟩
  have hrfS := sh2.s2.readField?_eq (fld := "strstart") rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
  have hrfB := sh2.s2.readField?_eq (fld := "block_start") rfl (by deflate_schema_field_tac)
    (by rw [FieldVals.set_ne _ _ (by decide), FieldVals.set_self])
  have hwb2 : m2.blocks dw.winBid = some blk :=
    (hmut2.2.1 _ (fun e => hnd.1.1 e.symm)).trans ((hmut1.2.1 _ (fun e => hnd.1.1 e.symm)).trans hwb)
  refine ⟨SymState.mk r [] m os, h1, hc, rfl, rfl, rfl, rfl, hsr, hmc, dw.winBid, wsz, ss, bs, blk, hss, hbs,
    (sh2.readField?_unchanged2 hcs rfl (by simp)).trans hwin,
    by unfold readNatField? at hwz ⊢; rw [sh2.readField?_unchanged2 hcs rfl (by simp)]; exact hwz,
    ?_, ?_, fun fld hf1 hf2 => sh2.readField?_unchanged2 hcs rfl (by simp [hf1, hf2]),
    (ds_memMut_widen hmut1 (Nat.zero_le _) (by decide)).trans (ds_memMut_widen hmut2 (Nat.zero_le _) (by decide)),
    hwb2, hbp, hsz, hle, fun j hj => hbytes _ (hjb j hj),
    ⟨m1, ds_memMut_widen hmut1 (by decide) (by decide), ds_memMut_widen hmut2 (by decide) (by decide)⟩⟩
  · unfold readNatField?; rw [hrfS]
    simp only [bind, Option.bind, ofIntCast, show (!IntKind.u32.signed) = true from rfl, ↓reduceIte]
    exact congrArg some ((ds_u32_subcast2 _ _ (by rw [hssT, hwsT]; exact hwle)).trans (by rw [hssT, hwsT]))
  · unfold readIntField?; rw [hrfB]
    simp only [bind, Option.bind, ofIntCast]
    exact congrArg some ((ds_bs_sub_val bs _ hbs0 hbs1).trans (by rw [hwsT]))

end Zlib.Proof
