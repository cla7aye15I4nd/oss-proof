import Zlib.Proof.Infback.Modes.Len.Len27

/-!
# `Zlib.Proof.InfbackModesLen28` — `InflateFastPre` for the `inflateBack` fast path
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_fast_start (ctx : IbCtx) :
    (BitVec.ofInt IntKind.u32.bits
      (((BitVec.ofNat IntKind.u32.bits (2 ^ ctx.ibw.wbits)).toNat : Nat) : Int)).toNat = 2 ^ ctx.ibw.wbits := by
  have hwb15 : ctx.ibw.wbits ≤ 15 := by
    have := ctx.hibw0.2.2.2.2.1; exact this
  have hlt : 2 ^ ctx.ibw.wbits < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
  show (BitVec.ofInt 32 (((BitVec.ofNat 32 (2 ^ ctx.ibw.wbits)).toNat : Nat) : Int)).toNat = _
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt hlt]

theorem ib_fast_pre {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {m : Mem} {os : OSState}
    (hc : IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os })
    (hmo : sf.mode = MODE_LEN) (hlt : IbLenTables ctx m sf) (hb7 : rv.bits ≤ 7)
    (h6 : 6 ≤ rv.have_) (h258 : 258 ≤ rv.left) (hrf : RestoreFacts ctx rv sv m) :
    InflateFastPre ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os (ibFastArgs ctx) := by
  obtain ⟨r_no, r_ao, r_ni, r_ai, r_h, r_b⟩ := hrf
  have hhv := hc.have_lt
  have hwb15 := hc.ibw_inv.2.2.2.2.1
  have hpw : 2 ^ ctx.ibw.wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) hwb15
  obtain ⟨hwh, hleft, hput, hwrd⟩ := hc.win_ok
  have hl32 : rv.left < 2 ^ 32 := by omega
  have hwinW := hc.ibw_inv.2.2.2.2.2.1
  rcases id hwinW with ⟨_, _, wblk, hinj, hwb, hwp, hwin_b⟩
  cases hinj
  obtain ⟨h0w, hbw⟩ := inBounds_iff.mp hwin_b
  have hwsz := wblk.sizeLt
  rw [ptrDiffLimit_val] at hwsz
  obtain ⟨hne_st, hne_win, hwin_ne_st⟩ := ctx.blocks_disj
  -- the input buffer
  obtain ⟨hnx, hinb⟩ := hc.in_buf
  rcases hinb with h0 | ⟨_, ib, io, hnxe, hrdin, hib_w, hib_sb, hib_st, _⟩
  · omega
  have hstate := hc.ibw_inv.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    r1, -, r3, -, -, -, r7', r8', r9', r10', -, -, -, -, -⟩ := hc.state_at
  have r7 := r7' hlt.lencode_ne
  have r8 := r8' hlt.distcode_ne
  have r9 := r9' hlt.lenbits_lt
  have r10 := r10' hlt.distbits_lt
  clear r7' r8' r9' r10'
  have hlbK := hlt.lenbits_lt
  have b1 := hc.state_at.1
  have b3 := hc.state_at.2.2.1
  have hdbK := hlt.distbits_lt
  have hstart := ib_fast_start ctx
  let start : BitVec 32 := BitVec.ofInt IntKind.u32.bits
    (((BitVec.ofNat IntKind.u32.bits (2 ^ ctx.ibw.wbits)).toNat : Nat) : Int)
  have hstart' : start.toNat = 2 ^ ctx.ibw.wbits := hstart
  have hooff : (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - rv.left : Nat))).toInt =
      ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - rv.left : Nat) := int64_ofInt_toInt (by omega) (by omega)
  have hnat_z : ∀ (fld : String) (off n : Nat), n < 2 ^ 32 →
      zStreamSchema.field? fld = some ⟨fld, off, .typedef "uInt" (.int .u32), 4, 4⟩ →
      Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofNat off) (.typedef "uInt" (.int .u32)) =
        some (.int .u32 (BitVec.ofNat 32 n)) →
      readNatField? ctx.prog.tags m (.ptr ctx.sb 0) "z_stream_s" fld = some n := by
    intro fld off n hn hf hrd
    unfold readNatField?
    rw [readField?_z_stream_eq hf]
    dsimp only
    rw [hrd]
    simp [IntKind.signed]
    exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hn)
  have hnat_s : ∀ (fld : String) (off n : Nat), n < 2 ^ 32 →
      inflateStateSchema.field? fld = some ⟨fld, off, .int .u32, 4, 4⟩ →
      Sem.readVal ctx.prog.tags m ctx.ibw.stBid (Int64.ofNat off) (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 n)) →
      readNatField? ctx.prog.tags m (.ptr ctx.ibw.stBid 0) "inflate_state" fld = some n := by
    intro fld off n hn hf hrd
    unfold readNatField?
    rw [readField?_inflate_state_eq hf]
    dsimp only
    rw [hrd]
    simp [IntKind.signed]
    exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hn)
  refine ⟨hc.frame.libOk, .ptr ctx.sb 0, start, sv.next, rv.put, .ptr ctx.ibw.winBid ctx.ibw.winOff,
    .ptr ctx.ibw.stBid 0, rv.have_, rv.left, rv.bits, ctx.ibw.stBid, rfl, hc.sb_tc, hstate, rfl,
    ?_, hnat_z "avail_in" 8 _ hhv (by zlib_schema_field_tac) r_ai, ?_,
    hnat_z "avail_out" 32 _ hl32 (by zlib_schema_field_tac) r_ao, h6, by rw [hnxe]; exact hrdin, h258,
    ?_, by show rv.left ≤ start.toNat; rw [hstart']; exact hleft, ?_, ?_, ?_,
    hnat_s "bits" 104 _ (by omega) (by zlib_schema_field_tac) r_b, by omega,
    ⟨rv.hold, ?_⟩, Or.inr ?_⟩
  · rw [readField?_z_stream_eq (fld := "next_in") (by zlib_schema_field_tac)]; exact r_ni
  · rw [readField?_z_stream_eq (fld := "next_out") (by zlib_schema_field_tac)]; exact r_no
  · rw [hput]
    refine ⟨_, _, wblk, rfl, hwb, hwp, inBounds_iff.mpr ⟨by rw [hooff]; omega, by rw [hooff]; omega⟩⟩
  · refine ⟨ctx.ibw.winBid, _, hput, ?_, ?_, ⟨_, _, wblk, rfl, hwb, hwp, by rw [hstart']; exact hwin_b⟩,
      hwin_ne_st, fun b hb => ?_, fun sb' hsb' => ?_⟩
    · congr 1
      apply int64_eq_of_toInt_eq
      rw [hstart', int64_ofInt_toInt (by omega) (by omega), hooff]
      omega
    · rw [hstart']
      exact Readable.mono_len hwrd (by split <;> omega)
    · rw [hnxe] at hb
      simp only [PtrBlock, Option.some.injEq] at hb
      subst hb; exact hib_w
    · simp only [PtrBlock, Option.some.injEq] at hsb'
      subst hsb'; exact ⟨fun h => hne_win h.symm, hne_st⟩
  · intro b hb
    rw [hnxe] at hb
    simp only [PtrBlock, Option.some.injEq] at hb
    subst hb
    rintro (h | h)
    · exact hib_st h
    · simp only [PtrBlock, Option.some.injEq] at h; exact hib_sb h.symm
  · have h := hc.readNat_mode; rw [hmo] at h; exact h
  · unfold readNatField?
    rw [readField?_inflate_state_eq (fld := "hold") (by zlib_schema_field_tac)]
    dsimp only
    rw [r_h]
    simp [IntKind.signed]
    exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (ib_hold64 hc))
  · obtain ⟨_, _, _, _, ⟨lcnt, _, hldisj, _, hlpct⟩, ⟨dcnt, _, hddisj, _, hdpct⟩⟩ := hlt
    refine ⟨ctx.ibw, sf.lencode, sf.distcode, sf.lenbits, sf.distbits, lcnt, dcnt, hc.ibw_inv, rfl,
      by rw [hput]; rfl, ?_, hstart', ⟨sf.whave, hnat_s "whave" 76 _ (by omega) (by zlib_schema_field_tac) r3, ?_⟩,
      fun b hb => ?_, ?_, ?_, hnat_s "lenbits" 136 _ hlbK (by zlib_schema_field_tac) r9,
      hnat_s "distbits" 140 _ hdbK (by zlib_schema_field_tac) r10, hldisj, hddisj, hlpct.1, hdpct.1⟩
    · have e : ((2 ^ ctx.ibw.wbits - rv.left : Nat) : Int) = (2 : Int) ^ ctx.ibw.wbits - (rv.left : Int) := by
        rw [Int.ofNat_sub hleft, Int.natCast_pow]; rfl
      rw [hput, e]
    · rcases hwh with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h, ?_⟩
        have := hwrd
        rw [h] at this
        simpa using this
    · rw [hnxe] at hb
      simp only [PtrBlock, Option.some.injEq] at hb
      subst hb; exact hib_w
    · rw [readField?_inflate_state_eq (fld := "lencode") (by zlib_schema_field_tac)]; exact r7
    · rw [readField?_inflate_state_eq (fld := "distcode") (by zlib_schema_field_tac)]; exact r8

end Zlib.Proof.Infback
