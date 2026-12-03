import Zlib.Proof.Infback.Modes.Len.Len34

/-!
# `Zlib.Proof.InfbackModesLen35` — `LenFastPostVC` proved: rebuilding `IbCore` / `IbLoopInv` after
`inflate_fast` and `LOAD()`
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem lenFastPostVC_holds {ctx : IbCtx} {strict : Bool} : LenFastPostVC ctx strict := by
  intro n rv sf sv m os k hc hmo hlt hb7 hme hrf rv' m' os' hpo hbrk
  obtain ⟨hos', nIn', nOut', aIn', aOut', bts', hold', mode', ib, inOff, hlib', heff, hnx, hnIn', hai_le,
    hrd_in', hnOut', hao_le, hrd_base', hbts8, hhlt, hmode3, hprog, r_no', r_ao', r_ni', r_ai', r_h', r_b',
    r_m', hibw', hwfull, hcodes⟩ := ib_fast_out hc hrf hpo
  subst os'
  obtain ⟨hne_st, hne_win, hwin_ne_st⟩ := ctx.blocks_disj
  obtain ⟨hsn, hsh, hsl⟩ := IbFrame.sb_ne_stk ctx
  obtain ⟨htn, hth, htl⟩ := IbFrame.st_ne_stk ctx
  obtain ⟨hwn, hwh', hwl⟩ := IbFrame.win_ne_stk ctx
  have hunt : ∀ b, b ≠ ctx.sb → b ≠ ctx.ibw.winBid → b ≠ ctx.ibw.stBid → (m.blocks b).isSome = true →
      m'.blocks b = m.blocks b := fun b h1 h2 h3 hS => heff.2.2.1 b hS (fun ⟨r, hr, hrb⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hrb <;>
          first | exact h1 hrb.symm | exact h2 hrb.symm | exact h3 hrb.symm) id id
  have hallowed : ∀ b, (TouchesBlock [(ctx.sb, ctx.soff.toInt.toNat, ctx.soff.toInt.toNat + 12),
       (ctx.sb, ctx.soff.toInt.toNat + 24, ctx.soff.toInt.toNat + 36),
       (ctx.sb, ctx.soff.toInt.toNat + 48, ctx.soff.toInt.toNat + 56),
       (ctx.ibw.winBid, (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - rv.left : Nat))).toInt.toNat,
         (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - rv.left : Nat))).toInt.toNat + rv.left),
       (ctx.ibw.stBid, 8, 12), (ctx.ibw.stBid, 96, 108)] b ∨ False) →
      b = ctx.sb ∨ b = ctx.ibw.stBid ∨ b = ctx.ibw.winBid := by
    rintro b (⟨r, hr, hrb⟩ | hf)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hrb <;> subst hrb <;> simp
    · exact hf.elim
  have hf1 : IbFrame ctx m' os := IbFrame.step_localEffect hc.frame hlib' heff hallowed
  -- blocks at `m'`
  rcases hc.sb_tc with ⟨_, _, sblk, hinj, hsb, hsp, hsin, hsal⟩; cases hinj
  obtain ⟨sblk', hsb', hmeta_s, _⟩ := heff.2.2.2.1 _ _ hsb
    (Or.inl ⟨(ctx.sb, ctx.soff.toInt.toNat, ctx.soff.toInt.toNat + 12), by simp, rfl⟩) id
  obtain ⟨stblk', hstb', _⟩ := hibw'.1
  obtain ⟨⟨nblk, hnb, hn1, hn2, hn3, hn4, hn5⟩, _, hereC, lastC⟩ := hc.stk_at
  have hnb' : m'.blocks ctx.nextBid = some nblk :=
    (hunt _ (fun h => hsn h.symm) (fun h => hwn h.symm) (fun h => htn h.symm) (by rw [hnb]; rfl)).trans hnb
  subst hnOut'
  have hwb15 := hc.ibw_inv.2.2.2.2.1
  have hpw : 2 ^ ctx.ibw.wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) hwb15
  have hleft := hc.win_ok.2.1
  rcases hc.ibw_inv.2.2.2.2.2.1 with ⟨_, _, wblk, hinjw, hwb, _, hwin_b⟩
  cases hinjw
  obtain ⟨h0w, hbw⟩ := inBounds_iff.mp hwin_b
  have hwsz := wblk.sizeLt
  rw [ptrDiffLimit_val] at hwsz
  have hooff : (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - rv.left : Nat))).toInt =
      ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - rv.left : Nat) := int64_ofInt_toInt (by omega) (by omega)
  obtain ⟨X, hX⟩ : ∃ X : Int64, X = Int64.ofInt ((Int64.ofInt (ctx.ibw.winOff.toInt +
      (2 ^ ctx.ibw.wbits - rv.left : Nat))).toInt + (rv.left - aOut' : Int)) := ⟨_, rfl⟩
  rw [← hX] at r_no'
  refine ib_seq1 (fun s2 => ∃ m'', s2 = { regs := mkIbRegs ctx { rv with put := .ptr ctx.ibw.winBid X, left := aOut', have_ := aIn', hold := hold', bits := bts' }, stack := ctx.stkEnv, mem := m'', os := os } ∧
      MemMutRange m' m'' ctx.nextBid 0 8 ∧ Sem.readVal ctx.prog.tags m'' ctx.nextBid 0 u8ConstPtrTy = some nIn')
    (fun _ => rfl) (fun _ => rfl)
    (vc_load hsb' hstb' hnb' hn1 hn3 hn5 r_no' r_ao' r_ni' (Or.inr ⟨_, _, hnIn'⟩) r_ai' r_h' r_b'
      (fun m'' a b => ⟨m'', rfl, a, b⟩)) ?_
  rintro s2 ⟨m'', rfl, hmut, hrdn⟩
  rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
  have hsb_n : m''.blocks ctx.sb = m'.blocks ctx.sb := hmut.2.1 _ hsn
  have hst_n : m''.blocks ctx.ibw.stBid = m'.blocks ctx.ibw.stBid := hmut.2.1 _ htn
  have hwin_n : m''.blocks ctx.ibw.winBid = m'.blocks ctx.ibw.winBid := hmut.2.1 _ hwn
  -- frame, `strm`, `InflateBackInv`
  have hfF := hf1.step_memMutRange hmut (Or.inr (Or.inr (Or.inr (by simp [IbCtx.stkBlks]))))
  have htc' : TypedCell ctx.prog.tags m' (.ptr ctx.sb ctx.soff) (.structTy "z_stream_s") :=
    ⟨ctx.sb, ctx.soff, sblk', rfl, hsb', hmeta_s.2.2.1.trans hsp,
      by simpa [Mem.inBounds, hmeta_s.1] using hsin, by simpa [Mem.isAligned, hmeta_s.2.2.2.2] using hsal⟩
  have hibwF : InflateBackInv ctx.prog.tags m'' (.ptr ctx.sb ctx.soff) ctx.ibw :=
    InflateBackInv.congr_blocks (m1 := m') hst_n (Writable.congr_block hwin_n hibw'.2.2.2.2.2.1)
      ⟨readField?_congr_block _ hsb_n, readField?_congr_block _ hsb_n,
       readField?_congr_block _ hsb_n, readField?_congr_block _ hsb_n⟩ hibw'
  -- `IbStateAt`
  obtain ⟨stblk, hstb, _, _, hsz, _⟩ := hc.ibw_inv.1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, t1, t2, t3,
    r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩ := hc.state_at
  have hpres : ∀ (o : Nat) (ty : CTy), o + sizeofTy ctx.prog.tags ty ≤ 8328 → 12 ≤ o →
      (o + sizeofTy ctx.prog.tags ty ≤ 96 ∨ 108 ≤ o) →
      Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat o) ty =
        Sem.readVal ctx.prog.tags m ctx.ibw.stBid (Int64.ofNat o) ty := fun o ty hb h12 hmid =>
    ib_st_readVal_pres heff ⟨(ctx.ibw.stBid, 8, 12), by simp, rfl⟩ hstb hsz o ty hb (fun r hr hrb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hrb ⊢
      · exact absurd hrb hne_st
      · exact absurd hrb hne_st
      · exact absurd hrb hne_st
      · exact absurd hrb hwin_ne_st
      · omega
      · omega)
  have hm32 : mode' < 2 ^ 32 := by rcases hmode3 with h | h | h <;> rw [h] <;> decide
  have hstate' : IbStateAt ctx m' { sf with mode := mode' } :=
    ⟨hm32, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, t1, t2, t3, r_m',
      (hpres 12 _ (by rw [sizeofTy_int]; decide) (by decide) (Or.inl (by rw [sizeofTy_int]; decide))).trans r2,
      (hpres 76 _ (by rw [sizeofTy_int]; decide) (by decide) (Or.inl (by rw [sizeofTy_int]; decide))).trans r3,
      IbRdK.congr (hpres 108 _ (by rw [sizeofTy_int]; decide) (by decide) (Or.inr (by decide))) r4,
      IbRdK.congr (hpres 112 _ (by rw [sizeofTy_int]; decide) (by decide) (Or.inr (by decide))) r5,
      IbRdK.congr (hpres 116 _ (by rw [sizeofTy_int]; decide) (by decide) (Or.inr (by decide))) r6,
      IbRdK.congr (hpres 120 _ (by rw [sizeofTy_ptr]; decide) (by decide) (Or.inr (by decide))) r7,
      IbRdK.congr (hpres 128 _ (by rw [sizeofTy_ptr]; decide) (by decide) (Or.inr (by decide))) r8,
      IbRdK.congr (hpres 136 _ (by rw [sizeofTy_int]; decide) (by decide) (Or.inr (by decide))) r9,
      IbRdK.congr (hpres 140 _ (by rw [sizeofTy_int]; decide) (by decide) (Or.inr (by decide))) r10,
      IbRdK.congr (hpres 144 _ (by rw [sizeofTy_int]; decide) (by decide) (Or.inr (by decide))) r11,
      IbRdK.congr (hpres 148 _ (by rw [sizeofTy_int]; decide) (by decide) (Or.inr (by decide))) r12,
      IbRdK.congr (hpres 152 _ (by rw [sizeofTy_int]; decide) (by decide) (Or.inr (by decide))) r13,
      IbRdK.congr (hpres 156 _ (by rw [sizeofTy_int]; decide) (by decide) (Or.inr (by decide))) r14,
      IbRdK.congr (hpres 160 _ (by rw [sizeofTy_ptr]; decide) (by decide) (Or.inr (by decide))) r15⟩
  -- stack cells
  have hhereB : m''.blocks ctx.hereBid = m.blocks ctx.hereBid := by
    obtain ⟨⟨hblk, hhb, _⟩, _⟩ := hereC
    exact (hmut.2.1 _ ctx.hstk_nd.1.symm).trans
      (hunt _ (fun h => hsh h.symm) (fun h => hwh' h.symm) (fun h => hth h.symm) (by rw [hhb]; rfl))
  have hlastB : m''.blocks ctx.lastBid = m.blocks ctx.lastBid := by
    obtain ⟨⟨lblk, hlb, _⟩, _⟩ := lastC
    exact (hmut.2.1 _ ctx.hstk_nd.2.1.symm).trans
      (hunt _ (fun h => hsl h.symm) (fun h => hwl h.symm) (fun h => htl h.symm) (by rw [hlb]; rfl))
  obtain ⟨nblk'', hnb'', hmeta_n, _⟩ := hmut.2.2 nblk hnb'
  have hstkF : IbStkAt ctx m'' { sv with next := nIn' } :=
    ⟨⟨nblk'', hnb'', hmeta_n.1.trans hn1, hmeta_n.2.1.trans hn2, hmeta_n.2.2.1.trans hn3,
      hmeta_n.2.2.2.1.trans hn4, by rw [hmeta_n.2.2.2.2]; exact hn5⟩, hrdn,
      hereC.congr_block hhereB, lastC.congr_block hlastB⟩
  -- input buffer
  have hinF : IbInBuf ctx m'' aIn' nIn' := by
    refine IbInBuf.congr_blocks (m1 := m') (fun b h1 h2 h3 h4 _ _ => hmut.2.1 b
      (fun h => h4 (h ▸ by simp [IbCtx.stkBlks]))) ⟨Or.inr ⟨_, _, hnIn'⟩, ?_⟩
    by_cases h0 : aIn' = 0
    · exact Or.inl h0
    · rcases hc.in_buf with ⟨_, hz | ⟨_, ib0, io0, hnx0, _, hib_w, hib_sb, hib_st, hib_stk, hib_uw⟩⟩
      · omega
      · rw [hnx] at hnx0
        injection hnx0 with e1 e2
        subst e1 e2
        rcases hrd_in' with h | hR
        · exact absurd h h0
        · exact Or.inr ⟨by omega, ib, _, hnIn', by rw [← hnIn']; exact hR, hib_w, hib_sb, hib_st, hib_stk, hib_uw⟩
  -- window
  have hwinF : IbWin ctx m'' sf.whave aOut' (.ptr ctx.ibw.winBid X) := by
    refine IbWin.congr_win hwin_n ⟨hc.win_ok.1, by omega, ?_, ?_⟩
    · congr 1
      rw [hX]
      apply int64_eq_of_toInt_eq
      rw [hooff, int64_ofInt_toInt (by omega) (by omega), int64_ofInt_toInt (by omega) (by omega)]
      omega
    · have hbase : Int64.ofInt ((Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - rv.left : Nat))).toInt -
          ((2 ^ ctx.ibw.wbits : Nat) - rv.left : Int)) = ctx.ibw.winOff := by
        apply int64_eq_of_toInt_eq
        rw [hooff, int64_ofInt_toInt (by omega) (by omega)]
        omega
      rw [hbase] at hrd_base'
      by_cases hw0 : sf.whave = 0
      · simp only [hw0, ↓reduceIte]; exact hrd_base'
      · simp only [hw0, ↓reduceIte]
        have hwf : sf.whave = 2 ^ ctx.ibw.wbits := by
          rcases hc.win_ok.1 with h | h
          · exact absurd h hw0
          · exact h
        have hold_rd := hc.win_ok.2.2.2
        simp only [hw0, ↓reduceIte] at hold_rd
        refine hwfull ?_ hold_rd
        rw [← hwf]
        exact ib_readNat_of_readVal (k := .u32)
          (readField?_inflate_state_eq (ctx := ctx) (m := m) (fld := "whave") (by zlib_schema_field_tac)) rfl
          (by show sf.whave < 2 ^ 32; omega) r3
  have hcF : IbCore ctx strict
      { rv with put := .ptr ctx.ibw.winBid X, left := aOut', have_ := aIn', hold := hold', bits := bts' }
      { sf with mode := mode' } { sv with next := nIn' }
      { regs := mkIbRegs ctx { rv with put := .ptr ctx.ibw.winBid X, left := aOut', have_ := aIn', hold := hold', bits := bts' }, stack := ctx.stkEnv, mem := m'', os := os } :=
    ⟨rfl, rfl, hc.bud_ok, hfF, TypedCell.congr_block hsb_n htc', hibwF, hc.ret_ty, hc.len_ty, hc.from_ty, hc.copy_ty,
      by dsimp only; omega, hhlt, by dsimp only; have := hc.have_lt; omega, hstate'.congr_st hst_n, hstkF,
      hinF, hwinF⟩
  have hltF : IbLenTables ctx m'' sf := by
    obtain ⟨stblkF, hstbF, _, _, hszF, _, hbaF⟩ := st_block_meta_of_ibw hibwF
    refine IbLenTables.congr_codes (fun b hb hne => ?_) ⟨stblkF, hstbF, hszF, hbaF⟩ (fun j hj => ?_) hlt
    · obtain ⟨h1, h2, h3, h4⟩ := ib_m0_ne_core hc.frame hb hne
      have hS : (m.blocks b).isSome = true := by
        rcases Option.isSome_iff_exists.mp hb with ⟨gblk, hgblk⟩
        rw [(hc.frame.libOk.2.2.roGlobals b hb hne).trans hgblk]; rfl
      exact (hmut.2.1 b (fun h => h4 (h ▸ by simp [IbCtx.stkBlks]))).trans (hunt b h1 h3 h2 hS)
    · obtain ⟨c1, c2, c3⟩ := hcodes j hj
      exact ⟨(readVal_eq_of_blocks_eq _ hst_n _ _).trans c1, (readVal_eq_of_blocks_eq _ hst_n _ _).trans c2,
        (readVal_eq_of_blocks_eq _ hst_n _ _).trans c3⟩
  refine hbrk _ (fun hs => ?_) ⟨_, _, _, hcF, fun _ => rfl, fun _ => by dsimp only; omega, fun _ => hltF⟩
  rw [hcF.ibMeas_eq]
  have h1 := hme hs
  split
  · rename_i hact
    have hlt' : 8 * aIn' + bts' < 8 * rv.have_ + rv.bits := by
      apply hprog
      rcases hmode3 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; dsimp only at hact; rw [h] at hact; revert hact; decide
    unfold infbackProgMeas at h1 ⊢
    dsimp only
    omega
  · omega

end Zlib.Proof.Infback
