import Zlib.Proof.Inflate.Main.Macros

/-!
# `Zlib.Proof.InflateMainInv` — Transporting `InflateStateInv` across `inflate()`'s writes

* `IfCtx.st_read_pres`: a `state` field read survives a write of `[lo, hi)` of the state block
  that misses it (sizes from `inflateStateSchema`).
* `CodeTableValid.of_mut_low`: a code table above `hi` survives the write.
* `InflateStateInv.of_hold_bits`: `InflateStateInv` survives a write of `[96, 108)`
  (`state->hold`, `state->bits`, i.e. `RESTORE()` and the fast path) given the new `bits ≤ 39`.
* `InflateStateInv.of_strm_mut`: survives stream-cell writes that miss `state/zalloc/zfree/opaque`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem IfCtx.st_read_pres (ctx : IfCtx) {m m' : Mem} {lo hi : Nat} {fld : String} {fd : FieldDesc}
    (hmut : MemMutRange m m' ctx.iw.stBid lo hi)
    (hstb : ∃ blk, m.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size)
    (hf : inflateStateSchema.field? fld = some fd)
    (hd : fd.off + fd.sz ≤ lo ∨ hi ≤ fd.off) :
    readField? ctx.prog.tags m' ctx.st "inflate_state" fld =
      readField? ctx.prog.tags m ctx.st "inflate_state" fld := by
  have hok := inflateStateLayoutOK_of_init ctx.h
  obtain ⟨hmem, _⟩ := StructSchema.field?_mem hf
  have hsz := (hok.fieldSizesAligns fd hmem).1
  have hmeta := hok.fieldMeta hmem
  have hS : inflateStateSchema.size = 8328 := rfl
  rw [hS] at hmeta
  rw [readField?_state_eq hf, readField?_state_eq hf]
  obtain ⟨blk, hb, hbsz⟩ := hstb
  have ho : (Int64.ofNat fd.off).toInt = (fd.off : Int) := int64_ofNat_toInt (by omega)
  exact Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hb (by rw [ho]; omega)
    (by rw [ho, hsz]; omega) (by rw [ho, hsz]; omega)

theorem IfCtx.st_readNat_pres (ctx : IfCtx) {m m' : Mem} {lo hi : Nat} {fld : String} {fd : FieldDesc}
    (hmut : MemMutRange m m' ctx.iw.stBid lo hi)
    (hstb : ∃ blk, m.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size)
    (hf : inflateStateSchema.field? fld = some fd)
    (hd : fd.off + fd.sz ≤ lo ∨ hi ≤ fd.off) :
    readNatField? ctx.prog.tags m' ctx.st "inflate_state" fld =
      readNatField? ctx.prog.tags m ctx.st "inflate_state" fld := by
  unfold readNatField?; rw [ctx.st_read_pres hmut hstb hf hd]

theorem IfCtx.st_readInt_pres (ctx : IfCtx) {m m' : Mem} {lo hi : Nat} {fld : String} {fd : FieldDesc}
    (hmut : MemMutRange m m' ctx.iw.stBid lo hi)
    (hstb : ∃ blk, m.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size)
    (hf : inflateStateSchema.field? fld = some fd)
    (hd : fd.off + fd.sz ≤ lo ∨ hi ≤ fd.off) :
    readIntField? ctx.prog.tags m' ctx.st "inflate_state" fld =
      readIntField? ctx.prog.tags m ctx.st "inflate_state" fld := by
  unfold readIntField?; rw [ctx.st_read_pres hmut hstb hf hd]

/-- A code table lying at or above `hi` in the written block (or in another block) is unchanged. -/
theorem CodeTableValid.of_mut_low {tags : TypeEnv} {m m' : Mem} {b : BlockId} {lo hi : Nat}
    {p : Val} {root count : Nat} {isDist : Bool}
    (hmut : MemMutRange m m' b lo hi)
    (hhi : ∀ off, p = .ptr b off → (hi : Int) ≤ off.toInt)
    (h : CodeTableValid tags m p root count isDist) :
    CodeTableValid tags m' p root count isDist := by
  rcases h with ⟨h1, h2, h3, h4, b', off, blk, rfl, hb, hin, hal, hslots⟩
  by_cases hbb : b' = b
  · subst hbb
    have hhi' := hhi off rfl
    obtain ⟨blk', hb', ⟨ms, ma, _, _, mba⟩, _⟩ := hmut.2.2 blk hb
    have hsz := blk.sizeLt
    rw [ptrDiffLimit_val] at hsz
    obtain ⟨hoff0, hoffsz⟩ := inBounds_iff.mp hin
    refine ⟨h1, h2, h3, h4, b', off, blk', rfl, hb', ?_, ?_, fun i hi => ?_⟩
    · rw [inBounds_iff, ms]; exact ⟨hoff0, hoffsz⟩
    · simpa [Mem.isAligned, mba] using hal
    · rcases hslots i hi with ⟨op, bits, val, r0, r1, r2, b0, b1, b2, hv⟩
      have hl : ∀ k : Nat, k ≤ 2 →
          (Int64.ofInt (off.toInt + 4 * (i : Int) + k)).toInt = off.toInt + 4 * i + k :=
        fun k _ => int64_ofInt_toInt (by omega) (by omega)
      have hl0 : (Int64.ofInt (off.toInt + 4 * (i : Int))).toInt = off.toInt + 4 * i :=
        int64_ofInt_toInt (by omega) (by omega)
      have hl1 := hl 1 (by omega)
      have hl2 := hl 2 (by omega)
      push_cast at hl1 hl2
      refine ⟨op, bits, val, ?_, ?_, ?_, b0, b1, b2, hv⟩
      · rw [Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hb (by rw [hl0]; omega)
          (by rw [hl0, sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]; omega)
          (by rw [hl0, sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]; omega)]
        exact r0
      · rw [Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hb (by rw [hl1]; omega)
          (by rw [hl1, sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]; omega)
          (by rw [hl1, sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]; omega)]
        exact r1
      · rw [Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hb (by rw [hl2]; omega)
          (by rw [hl2, sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]; omega)
          (by rw [hl2, sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]; omega)]
        exact r2
  · exact CodeTableValid.congr_block rfl (hmut.2.1 b' hbb)
      ⟨h1, h2, h3, h4, b', off, blk, rfl, hb, hin, hal, hslots⟩

theorem inflateOrder_getD_le (j : Nat) : inflateOrder[j]?.getD 0 ≤ 18 := by
  by_cases hj : j < 19
  · have h : ∀ j < 19, inflateOrder[j]?.getD 0 ≤ 18 := by decide
    exact h j hj
  · rw [List.getElem?_eq_none (by simp [inflateOrder]; omega)]; decide

/-- `InflateStateInv` survives a write of `state[96, 108)` (`hold`, `bits`), given the new
`bits ≤ 39` and a readable `hold`. -/
theorem InflateStateInv.of_hold_bits {ctx : IfCtx} {m m' : Mem}
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) ctx.iw)
    (hmut : MemMutRange m m' ctx.iw.stBid 96 108)
    (hhold : ∃ hold, readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "hold" = some hold)
    (hbits : ∃ bits, readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "bits" = some bits ∧
      bits ≤ 39) :
    InflateStateInv ctx.prog.tags ctx.gEnv m' (.ptr ctx.sb ctx.soff) ctx.iw := by
  rcases h with ⟨hh, hdisj, hs_st, hs_za, hs_zf, hs_op, hstrm, hmode, hlast, hwrap, hreqw,
    hhd, hfl, hdm, hck, htot, hhead, hwin, hsc, hnext, hcodes, hmodes⟩
  obtain ⟨stblk, hstb, hstk, hstp, hstsz, hstal⟩ := hh
  have hstb' : ∃ blk, m.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size := ⟨stblk, hstb, hstsz⟩
  have hsb_ne : ctx.sb ≠ ctx.iw.stBid := ctx.sb_ne_st
  have hsb_eq : m'.blocks ctx.sb = m.blocks ctx.sb := hmut.2.1 _ hsb_ne
  have Pf : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 96 ∨ 108 ≤ fd.off) →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_read_pres hmut hstb' hf hd
  have Pn : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 96 ∨ 108 ≤ fd.off) →
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_readNat_pres hmut hstb' hf hd
  have Pi : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 96 ∨ 108 ≤ fd.off) →
      readIntField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readIntField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_readInt_pres hmut hstb' hf hd
  have hsz := stblk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have Pv : ∀ (k : Nat) (ty : CTy), 108 ≤ k → k + sizeofTy ctx.prog.tags ty ≤ 8328 →
      Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat k) ty =
        Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat k) ty := by
    intro k ty hk hk2
    have ho : (Int64.ofNat k).toInt = (k : Int) := int64_ofNat_toInt (by omega)
    exact Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hstb (by rw [ho]; omega)
      (by rw [ho]; omega) (by rw [ho]; omega)
  have hnotst_ro : ∀ b blk, m.blocks b = some blk → blk.kind = .global → b ≠ ctx.iw.stBid := by
    intro b blk hb hk he; subst he; rw [hstb] at hb; cases hb; rw [hstk] at hk; cases hk
  have hstcode : ∀ (p : Val), (p = .ptr ctx.iw.stBid 1384 ∨
      ∃ doff : Nat, p = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * doff)) ∧ doff ≤ 1732) →
      ∀ off, p = .ptr ctx.iw.stBid off → ((108 : Nat) : Int) ≤ off.toInt := by
    intro p hp off hpo
    rcases hp with rfl | ⟨doff, rfl, hdoff⟩
    · cases hpo; decide
    · cases hpo
      rw [int64_ofNat_toInt (by omega)]; omega
  obtain ⟨stblk', hstb2, ⟨ms, ma, mp, mk, _⟩, _⟩ := hmut.2.2 stblk hstb
  refine ⟨⟨stblk', hstb2, mk.trans hstk, mp.trans hstp, by rw [ms]; exact hstsz, by rw [ma]; exact hstal⟩,
    hdisj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readField?_congr_block _ hsb_eq]; exact hs_st
  · rw [readField?_congr_block _ hsb_eq]; exact hs_za
  · rw [readField?_congr_block _ hsb_eq]; exact hs_zf
  · obtain ⟨op, h1, h2⟩ := hs_op
    exact ⟨op, by rw [readField?_congr_block _ hsb_eq]; exact h1, h2⟩
  · rw [Pf "strm" (by zlib_schema_field_tac) (by decide)]; exact hstrm
  · obtain ⟨md0, hmd0, hlo0, hhi0, hl0⟩ := hmode
    exact ⟨md0, by rw [Pn "mode" (by zlib_schema_field_tac) (by decide)]; exact hmd0, hlo0, hhi0,
      fun he => by rw [Pi "last" (by zlib_schema_field_tac) (by decide)]; exact hl0 he⟩
  · rw [Pi "last" (by zlib_schema_field_tac) (by decide)]; exact hlast
  · rw [Pi "wrap" (by zlib_schema_field_tac) (by decide)]; exact hwrap
  · rw [Pi "reqwrap" (by zlib_schema_field_tac) (by decide)]; exact hreqw
  · rw [Pi "havedict" (by zlib_schema_field_tac) (by decide)]; exact hhd
  · rw [Pi "flags" (by zlib_schema_field_tac) (by decide)]; exact hfl
  · rw [Pn "dmax" (by zlib_schema_field_tac) (by decide)]; exact hdm
  · rw [Pn "check" (by zlib_schema_field_tac) (by decide)]; exact hck
  · rw [Pn "total" (by zlib_schema_field_tac) (by decide)]; exact htot
  · rw [Pf "head" (by zlib_schema_field_tac) (by decide)]; exact hhead
  · rcases hwin with ⟨rb, wb, ws, wh, wn, wr, rwr, md,
      hrb, hwb, hws, hwh, hwn, hwr, hrwr, hmd, hrb_b, hwb_b, hrw_b, hw_b, hm_b, hmatch⟩
    refine ⟨rb, wb, ws, wh, wn, wr, rwr, md,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrb_b, hwb_b, hrw_b, hw_b, hm_b, ?_⟩
    · rw [Pn "reqbits" (by zlib_schema_field_tac) (by decide)]; exact hrb
    · rw [Pn "wbits" (by zlib_schema_field_tac) (by decide)]; exact hwb
    · rw [Pn "wsize" (by zlib_schema_field_tac) (by decide)]; exact hws
    · rw [Pn "whave" (by zlib_schema_field_tac) (by decide)]; exact hwh
    · rw [Pn "wnext" (by zlib_schema_field_tac) (by decide)]; exact hwn
    · rw [Pi "wrap" (by zlib_schema_field_tac) (by decide)]; exact hwr
    · rw [Pi "reqwrap" (by zlib_schema_field_tac) (by decide)]; exact hrwr
    · rw [Pn "mode" (by zlib_schema_field_tac) (by decide)]; exact hmd
    · cases hw_eq : ctx.iw.win? with
      | none =>
        rw [hw_eq] at hmatch
        obtain ⟨h1, h2⟩ := hmatch
        exact ⟨by rw [Pf "window" (by zlib_schema_field_tac) (by decide)]; exact h1, h2⟩
      | some winb =>
        rw [hw_eq] at hmatch
        have hwin_blk : m'.blocks winb = m.blocks winb := hmut.2.1 _ (hdisj winb hw_eq)
        rcases hmatch with ⟨h1, h2, hwf, wblk, hmb, rest⟩
        exact ⟨h1, h2, by rw [Pf "window" (by zlib_schema_field_tac) (by decide)]; exact hwf, wblk, hwin_blk ▸ hmb, rest⟩
  · rcases hsc with ⟨_, _, le, off, ex, lb, db, nc, nl, nd, hv, sn, bk, ws,
      _, _, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12b, h13, h13b, h13c, h14⟩
    obtain ⟨ho', hho'⟩ := hhold
    obtain ⟨bi', hbi', hbile⟩ := hbits
    exact ⟨ho', bi', le, off, ex, lb, db, nc, nl, nd, hv, sn, bk, ws, hho', hbi', hbile,
      by rw [Pn "length" (by zlib_schema_field_tac) (by decide)]; exact h3,
      by rw [Pn "offset" (by zlib_schema_field_tac) (by decide)]; exact h4,
      by rw [Pn "extra" (by zlib_schema_field_tac) (by decide)]; exact h5,
      by rw [Pn "lenbits" (by zlib_schema_field_tac) (by decide)]; exact h6,
      by rw [Pn "distbits" (by zlib_schema_field_tac) (by decide)]; exact h7,
      by rw [Pn "ncode" (by zlib_schema_field_tac) (by decide)]; exact h8,
      by rw [Pn "nlen" (by zlib_schema_field_tac) (by decide)]; exact h9,
      by rw [Pn "ndist" (by zlib_schema_field_tac) (by decide)]; exact h10,
      by rw [Pn "have" (by zlib_schema_field_tac) (by decide)]; exact h11,
      by rw [Pi "sane" (by zlib_schema_field_tac) (by decide)]; exact h12, h12b,
      by rw [Pi "back" (by zlib_schema_field_tac) (by decide)]; exact h13, h13b, h13c,
      by rw [Pn "was" (by zlib_schema_field_tac) (by decide)]; exact h14⟩
  · obtain ⟨ni, hni, hrd⟩ := hnext
    exact ⟨ni, hni, by rw [Pf "next" (by zlib_schema_field_tac) (by decide)]; exact hrd⟩
  · rcases hcodes with ⟨lc, dc, hlc, hdc, hcds⟩
    refine ⟨lc, dc, by rw [Pf "lencode" (by zlib_schema_field_tac) (by decide)]; exact hlc, by rw [Pf "distcode" (by zlib_schema_field_tac) (by decide)]; exact hdc, ?_⟩
    rcases hcds with ⟨rfl, doff, rfl, hdoff⟩ |
        ⟨b_lf, blk_lf, b_df, blk_df, hlu_lf, hm_lf, hk_lf, hp_lf, rfl, hlu_df, hm_df, hk_df, hp_df, rfl⟩
    · exact Or.inl ⟨rfl, doff, rfl, hdoff⟩
    · exact Or.inr ⟨b_lf, blk_lf, b_df, blk_df, hlu_lf,
        (hmut.2.1 _ (hnotst_ro _ _ hm_lf hk_lf)).trans hm_lf, hk_lf, hp_lf, rfl, hlu_df,
        (hmut.2.1 _ (hnotst_ro _ _ hm_df hk_df)).trans hm_df, hk_df, hp_df, rfl⟩
  · intro mode hmd
    rw [Pn "mode" (by zlib_schema_field_tac) (by decide)] at hmd
    obtain ⟨hm1, hm2, hm3⟩ := hmodes mode hmd
    refine ⟨?_, ?_, ?_⟩
    · intro hm
      rcases hm1 hm with ⟨nc, nl, nd, hv, h1, h2, h3, h4, b1, b2, b3, b4, b5, b6, hord⟩
      refine ⟨nc, nl, nd, hv, ?_, ?_, ?_, ?_, b1, b2, b3, b4, b5, b6, ?_⟩
      · rw [Pn "ncode" (by zlib_schema_field_tac) (by decide)]; exact h1
      · rw [Pn "nlen" (by zlib_schema_field_tac) (by decide)]; exact h2
      · rw [Pn "ndist" (by zlib_schema_field_tac) (by decide)]; exact h3
      · rw [Pn "have" (by zlib_schema_field_tac) (by decide)]; exact h4
      · intro j hj
        rcases hord j hj with ⟨v, hrv, hvle⟩
        have hoj := inflateOrder_getD_le j
        exact ⟨v, by rw [Pv _ _ (by omega) (by rw [sizeofTy_int]; simp only [IntKind.bytes, IntKind.bits]; omega)]; exact hrv, hvle⟩
    · intro hm
      rcases hm2 hm with ⟨nl, nd, hv, lb, cnt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, htab, hcnt, hdcf, hlens⟩
      refine ⟨nl, nd, hv, lb, cnt, ?_, ?_, ?_, ?_, h5, h6, h7, h8, h9, h10, ?_, hcnt,
        by rw [Pf "distcode" (by zlib_schema_field_tac) (by decide)]; exact hdcf, ?_⟩
      · rw [Pn "nlen" (by zlib_schema_field_tac) (by decide)]; exact h1
      · rw [Pn "ndist" (by zlib_schema_field_tac) (by decide)]; exact h2
      · rw [Pn "have" (by zlib_schema_field_tac) (by decide)]; exact h3
      · rw [Pn "lenbits" (by zlib_schema_field_tac) (by decide)]; exact h4
      · exact CodeTableValid.of_mut_low hmut (hstcode _ (Or.inl rfl)) htab
      · intro i hi
        rcases hlens i hi with ⟨v, hrv, hle⟩
        exact ⟨v, by rw [Pv _ _ (by omega) (by rw [sizeofTy_int]; simp only [IntKind.bytes, IntKind.bits]; omega)]; exact hrv, hle⟩
    · intro hm
      rcases hm3 hm with ⟨lc, dc, lb, db, len_, off_, ex, ws, bk,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, hlb, hdb, ⟨lcnt, hlct, hlptr⟩, ⟨dcnt, hdct⟩, pm1, pm2, pm3, pm4⟩
      refine ⟨lc, dc, lb, db, len_, off_, ex, ws, bk,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlb, hdb, ?_, ?_, pm1, pm2, pm3, pm4⟩
      · rw [Pf "lencode" (by zlib_schema_field_tac) (by decide)]; exact h1
      · rw [Pf "distcode" (by zlib_schema_field_tac) (by decide)]; exact h2
      · rw [Pn "lenbits" (by zlib_schema_field_tac) (by decide)]; exact h3
      · rw [Pn "distbits" (by zlib_schema_field_tac) (by decide)]; exact h4
      · rw [Pn "length" (by zlib_schema_field_tac) (by decide)]; exact h5
      · rw [Pn "offset" (by zlib_schema_field_tac) (by decide)]; exact h6
      · rw [Pn "extra" (by zlib_schema_field_tac) (by decide)]; exact h7
      · rw [Pn "was" (by zlib_schema_field_tac) (by decide)]; exact h8
      · rw [Pi "back" (by zlib_schema_field_tac) (by decide)]; exact h9
      · refine ⟨lcnt, ?_, hlptr⟩
        rcases hcodes with ⟨lc', _, hlc', _, hcds⟩
        rw [hlc'] at h1; cases h1
        rcases hcds with ⟨rfl, _⟩ | ⟨b_lf, blk_lf, _, _, _, hm_lf, hk_lf, _, rfl, _⟩
        · exact CodeTableValid.of_mut_low hmut (hstcode _ (Or.inl rfl)) hlct
        · refine CodeTableValid.of_mut_low hmut (fun off hpo => ?_) hlct
          cases hpo; exact absurd rfl (hnotst_ro _ _ hm_lf hk_lf)
      · refine ⟨dcnt, ?_⟩
        rcases hcodes with ⟨_, dc', _, hdc', hcds⟩
        rw [hdc'] at h2; cases h2
        rcases hcds with ⟨_, doff, rfl, hdoff⟩ | ⟨_, _, b_df, blk_df, _, _, _, _, _, _, hm_df, hk_df, _, rfl⟩
        · exact ⟨CodeTableValid.of_mut_low hmut (hstcode _ (Or.inr ⟨doff, rfl, hdoff⟩)) hdct.1, hdct.2⟩
        · refine ⟨CodeTableValid.of_mut_low hmut (fun off hpo => ?_) hdct.1, hdct.2⟩
          cases hpo; exact absurd rfl (hnotst_ro _ _ hm_df hk_df)

/-- `InflateStateInv` survives `state->last = v` (`state[12, 16)`). -/
theorem InflateStateInv.of_last {ctx : IfCtx} {m m' : Mem}
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) ctx.iw)
    (hmut : MemMutRange m m' ctx.iw.stBid 12 16)
    (hlast' : ∃ last_, readIntField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "last" = some last_)
    (hlast0 : ∀ md, readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some md →
      md = 16180 → readIntField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "last" = some 0) :
    InflateStateInv ctx.prog.tags ctx.gEnv m' (.ptr ctx.sb ctx.soff) ctx.iw := by
  rcases h with ⟨hh, hdisj, hs_st, hs_za, hs_zf, hs_op, hstrm, hmode, hlast, hwrap, hreqw,
    hhd, hfl, hdm, hck, htot, hhead, hwin, hsc, hnext, hcodes, hmodes⟩
  obtain ⟨stblk, hstb, hstk, hstp, hstsz, hstal⟩ := hh
  have hstb' : ∃ blk, m.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size := ⟨stblk, hstb, hstsz⟩
  have hsb_ne : ctx.sb ≠ ctx.iw.stBid := ctx.sb_ne_st
  have hsb_eq : m'.blocks ctx.sb = m.blocks ctx.sb := hmut.2.1 _ hsb_ne
  have Pf : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 12 ∨ 16 ≤ fd.off) →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_read_pres hmut hstb' hf hd
  have Pn : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 12 ∨ 16 ≤ fd.off) →
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_readNat_pres hmut hstb' hf hd
  have Pi : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 12 ∨ 16 ≤ fd.off) →
      readIntField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readIntField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_readInt_pres hmut hstb' hf hd
  have hsz := stblk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have Pv : ∀ (k : Nat) (ty : CTy), 16 ≤ k → k + sizeofTy ctx.prog.tags ty ≤ 8328 →
      Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat k) ty =
        Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat k) ty := by
    intro k ty hk hk2
    have ho : (Int64.ofNat k).toInt = (k : Int) := int64_ofNat_toInt (by omega)
    exact Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hstb (by rw [ho]; omega)
      (by rw [ho]; omega) (by rw [ho]; omega)
  have hnotst_ro : ∀ b blk, m.blocks b = some blk → blk.kind = .global → b ≠ ctx.iw.stBid := by
    intro b blk hb hk he; subst he; rw [hstb] at hb; cases hb; rw [hstk] at hk; cases hk
  have hstcode : ∀ (p : Val), (p = .ptr ctx.iw.stBid 1384 ∨
      ∃ doff : Nat, p = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * doff)) ∧ doff ≤ 1732) →
      ∀ off, p = .ptr ctx.iw.stBid off → ((16 : Nat) : Int) ≤ off.toInt := by
    intro p hp off hpo
    rcases hp with rfl | ⟨doff, rfl, hdoff⟩
    · cases hpo; decide
    · cases hpo
      rw [int64_ofNat_toInt (by omega)]; omega
  obtain ⟨stblk', hstb2, ⟨ms, ma, mp, mk, _⟩, _⟩ := hmut.2.2 stblk hstb
  refine ⟨⟨stblk', hstb2, mk.trans hstk, mp.trans hstp, by rw [ms]; exact hstsz, by rw [ma]; exact hstal⟩,
    hdisj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readField?_congr_block _ hsb_eq]; exact hs_st
  · rw [readField?_congr_block _ hsb_eq]; exact hs_za
  · rw [readField?_congr_block _ hsb_eq]; exact hs_zf
  · obtain ⟨op, h1, h2⟩ := hs_op
    exact ⟨op, by rw [readField?_congr_block _ hsb_eq]; exact h1, h2⟩
  · rw [Pf "strm" (by zlib_schema_field_tac) (by decide)]; exact hstrm
  · obtain ⟨md0, hmd0, hlo0, hhi0, _⟩ := hmode
    exact ⟨md0, by rw [Pn "mode" (by zlib_schema_field_tac) (by decide)]; exact hmd0, hlo0, hhi0,
      hlast0 md0 hmd0⟩
  · exact hlast'
  · rw [Pi "wrap" (by zlib_schema_field_tac) (by decide)]; exact hwrap
  · rw [Pi "reqwrap" (by zlib_schema_field_tac) (by decide)]; exact hreqw
  · rw [Pi "havedict" (by zlib_schema_field_tac) (by decide)]; exact hhd
  · rw [Pi "flags" (by zlib_schema_field_tac) (by decide)]; exact hfl
  · rw [Pn "dmax" (by zlib_schema_field_tac) (by decide)]; exact hdm
  · rw [Pn "check" (by zlib_schema_field_tac) (by decide)]; exact hck
  · rw [Pn "total" (by zlib_schema_field_tac) (by decide)]; exact htot
  · rw [Pf "head" (by zlib_schema_field_tac) (by decide)]; exact hhead
  · rcases hwin with ⟨rb, wb, ws, wh, wn, wr, rwr, md,
      hrb, hwb, hws, hwh, hwn, hwr, hrwr, hmd, hrb_b, hwb_b, hrw_b, hw_b, hm_b, hmatch⟩
    refine ⟨rb, wb, ws, wh, wn, wr, rwr, md,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrb_b, hwb_b, hrw_b, hw_b, hm_b, ?_⟩
    · rw [Pn "reqbits" (by zlib_schema_field_tac) (by decide)]; exact hrb
    · rw [Pn "wbits" (by zlib_schema_field_tac) (by decide)]; exact hwb
    · rw [Pn "wsize" (by zlib_schema_field_tac) (by decide)]; exact hws
    · rw [Pn "whave" (by zlib_schema_field_tac) (by decide)]; exact hwh
    · rw [Pn "wnext" (by zlib_schema_field_tac) (by decide)]; exact hwn
    · rw [Pi "wrap" (by zlib_schema_field_tac) (by decide)]; exact hwr
    · rw [Pi "reqwrap" (by zlib_schema_field_tac) (by decide)]; exact hrwr
    · rw [Pn "mode" (by zlib_schema_field_tac) (by decide)]; exact hmd
    · cases hw_eq : ctx.iw.win? with
      | none =>
        rw [hw_eq] at hmatch
        obtain ⟨h1, h2⟩ := hmatch
        exact ⟨by rw [Pf "window" (by zlib_schema_field_tac) (by decide)]; exact h1, h2⟩
      | some winb =>
        rw [hw_eq] at hmatch
        have hwin_blk : m'.blocks winb = m.blocks winb := hmut.2.1 _ (hdisj winb hw_eq)
        rcases hmatch with ⟨h1, h2, hwf, wblk, hmb, rest⟩
        exact ⟨h1, h2, by rw [Pf "window" (by zlib_schema_field_tac) (by decide)]; exact hwf, wblk, hwin_blk ▸ hmb, rest⟩
  · rcases hsc with ⟨ho, bi, le, off, ex, lb, db, nc, nl, nd, hv, sn, bk, ws,
      h1, h2, h2b, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12b, h13, h13b, h13c, h14⟩
    exact ⟨ho, bi, le, off, ex, lb, db, nc, nl, nd, hv, sn, bk, ws,
      by rw [Pn "hold" (by zlib_schema_field_tac) (by decide)]; exact h1,
      by rw [Pn "bits" (by zlib_schema_field_tac) (by decide)]; exact h2, h2b,
      by rw [Pn "length" (by zlib_schema_field_tac) (by decide)]; exact h3,
      by rw [Pn "offset" (by zlib_schema_field_tac) (by decide)]; exact h4,
      by rw [Pn "extra" (by zlib_schema_field_tac) (by decide)]; exact h5,
      by rw [Pn "lenbits" (by zlib_schema_field_tac) (by decide)]; exact h6,
      by rw [Pn "distbits" (by zlib_schema_field_tac) (by decide)]; exact h7,
      by rw [Pn "ncode" (by zlib_schema_field_tac) (by decide)]; exact h8,
      by rw [Pn "nlen" (by zlib_schema_field_tac) (by decide)]; exact h9,
      by rw [Pn "ndist" (by zlib_schema_field_tac) (by decide)]; exact h10,
      by rw [Pn "have" (by zlib_schema_field_tac) (by decide)]; exact h11,
      by rw [Pi "sane" (by zlib_schema_field_tac) (by decide)]; exact h12, h12b,
      by rw [Pi "back" (by zlib_schema_field_tac) (by decide)]; exact h13, h13b, h13c,
      by rw [Pn "was" (by zlib_schema_field_tac) (by decide)]; exact h14⟩
  · obtain ⟨ni, hni, hrd⟩ := hnext
    exact ⟨ni, hni, by rw [Pf "next" (by zlib_schema_field_tac) (by decide)]; exact hrd⟩
  · rcases hcodes with ⟨lc, dc, hlc, hdc, hcds⟩
    refine ⟨lc, dc, by rw [Pf "lencode" (by zlib_schema_field_tac) (by decide)]; exact hlc, by rw [Pf "distcode" (by zlib_schema_field_tac) (by decide)]; exact hdc, ?_⟩
    rcases hcds with ⟨rfl, doff, rfl, hdoff⟩ |
        ⟨b_lf, blk_lf, b_df, blk_df, hlu_lf, hm_lf, hk_lf, hp_lf, rfl, hlu_df, hm_df, hk_df, hp_df, rfl⟩
    · exact Or.inl ⟨rfl, doff, rfl, hdoff⟩
    · exact Or.inr ⟨b_lf, blk_lf, b_df, blk_df, hlu_lf,
        (hmut.2.1 _ (hnotst_ro _ _ hm_lf hk_lf)).trans hm_lf, hk_lf, hp_lf, rfl, hlu_df,
        (hmut.2.1 _ (hnotst_ro _ _ hm_df hk_df)).trans hm_df, hk_df, hp_df, rfl⟩
  · intro mode hmd
    rw [Pn "mode" (by zlib_schema_field_tac) (by decide)] at hmd
    obtain ⟨hm1, hm2, hm3⟩ := hmodes mode hmd
    refine ⟨?_, ?_, ?_⟩
    · intro hm
      rcases hm1 hm with ⟨nc, nl, nd, hv, h1, h2, h3, h4, b1, b2, b3, b4, b5, b6, hord⟩
      refine ⟨nc, nl, nd, hv, ?_, ?_, ?_, ?_, b1, b2, b3, b4, b5, b6, ?_⟩
      · rw [Pn "ncode" (by zlib_schema_field_tac) (by decide)]; exact h1
      · rw [Pn "nlen" (by zlib_schema_field_tac) (by decide)]; exact h2
      · rw [Pn "ndist" (by zlib_schema_field_tac) (by decide)]; exact h3
      · rw [Pn "have" (by zlib_schema_field_tac) (by decide)]; exact h4
      · intro j hj
        rcases hord j hj with ⟨v, hrv, hvle⟩
        have hoj := inflateOrder_getD_le j
        exact ⟨v, by rw [Pv _ _ (by omega) (by rw [sizeofTy_int]; simp only [IntKind.bytes, IntKind.bits]; omega)]; exact hrv, hvle⟩
    · intro hm
      rcases hm2 hm with ⟨nl, nd, hv, lb, cnt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, htab, hcnt, hdcf, hlens⟩
      refine ⟨nl, nd, hv, lb, cnt, ?_, ?_, ?_, ?_, h5, h6, h7, h8, h9, h10, ?_, hcnt,
        by rw [Pf "distcode" (by zlib_schema_field_tac) (by decide)]; exact hdcf, ?_⟩
      · rw [Pn "nlen" (by zlib_schema_field_tac) (by decide)]; exact h1
      · rw [Pn "ndist" (by zlib_schema_field_tac) (by decide)]; exact h2
      · rw [Pn "have" (by zlib_schema_field_tac) (by decide)]; exact h3
      · rw [Pn "lenbits" (by zlib_schema_field_tac) (by decide)]; exact h4
      · exact CodeTableValid.of_mut_low hmut (hstcode _ (Or.inl rfl)) htab
      · intro i hi
        rcases hlens i hi with ⟨v, hrv, hle⟩
        exact ⟨v, by rw [Pv _ _ (by omega) (by rw [sizeofTy_int]; simp only [IntKind.bytes, IntKind.bits]; omega)]; exact hrv, hle⟩
    · intro hm
      rcases hm3 hm with ⟨lc, dc, lb, db, len_, off_, ex, ws, bk,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, hlb, hdb, ⟨lcnt, hlct, hlptr⟩, ⟨dcnt, hdct⟩, pm1, pm2, pm3, pm4⟩
      refine ⟨lc, dc, lb, db, len_, off_, ex, ws, bk,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlb, hdb, ?_, ?_, pm1, pm2, pm3, pm4⟩
      · rw [Pf "lencode" (by zlib_schema_field_tac) (by decide)]; exact h1
      · rw [Pf "distcode" (by zlib_schema_field_tac) (by decide)]; exact h2
      · rw [Pn "lenbits" (by zlib_schema_field_tac) (by decide)]; exact h3
      · rw [Pn "distbits" (by zlib_schema_field_tac) (by decide)]; exact h4
      · rw [Pn "length" (by zlib_schema_field_tac) (by decide)]; exact h5
      · rw [Pn "offset" (by zlib_schema_field_tac) (by decide)]; exact h6
      · rw [Pn "extra" (by zlib_schema_field_tac) (by decide)]; exact h7
      · rw [Pn "was" (by zlib_schema_field_tac) (by decide)]; exact h8
      · rw [Pi "back" (by zlib_schema_field_tac) (by decide)]; exact h9
      · refine ⟨lcnt, ?_, hlptr⟩
        rcases hcodes with ⟨lc', _, hlc', _, hcds⟩
        rw [hlc'] at h1; cases h1
        rcases hcds with ⟨rfl, _⟩ | ⟨b_lf, blk_lf, _, _, _, hm_lf, hk_lf, _, rfl, _⟩
        · exact CodeTableValid.of_mut_low hmut (hstcode _ (Or.inl rfl)) hlct
        · refine CodeTableValid.of_mut_low hmut (fun off hpo => ?_) hlct
          cases hpo; exact absurd rfl (hnotst_ro _ _ hm_lf hk_lf)
      · refine ⟨dcnt, ?_⟩
        rcases hcodes with ⟨_, dc', _, hdc', hcds⟩
        rw [hdc'] at h2; cases h2
        rcases hcds with ⟨_, doff, rfl, hdoff⟩ | ⟨_, _, b_df, blk_df, _, _, _, _, _, _, hm_df, hk_df, _, rfl⟩
        · exact ⟨CodeTableValid.of_mut_low hmut (hstcode _ (Or.inr ⟨doff, rfl, hdoff⟩)) hdct.1, hdct.2⟩
        · refine ⟨CodeTableValid.of_mut_low hmut (fun off hpo => ?_) hdct.1, hdct.2⟩
          cases hpo; exact absurd rfl (hnotst_ro _ _ hm_df hk_df)

/-- `InflateStateInv` survives `state->mode = v` (`state[8, 12)`) into a mode without a
per-mode clause (outside `16197..16205`), given the `wbits` fact for modes `16181..16208`. -/
theorem InflateStateInv.of_mode {ctx : IfCtx} {m m' : Mem}
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) ctx.iw)
    (hmut : MemMutRange m m' ctx.iw.stBid 8 12)
    (mv : Nat) (hmode' : readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some mv)
    (hmv : 16180 ≤ mv ∧ mv ≤ 16211) (hmv' : ¬ (16197 ≤ mv ∧ mv ≤ 16205))
    (hwbits : ∀ wbits, readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "wbits" = some wbits →
      16181 ≤ mv ∧ mv ≤ 16208 → 8 ≤ wbits)
    (hmv0 : mv ≠ 16180 := by decide) :
    InflateStateInv ctx.prog.tags ctx.gEnv m' (.ptr ctx.sb ctx.soff) ctx.iw := by
  rcases h with ⟨hh, hdisj, hs_st, hs_za, hs_zf, hs_op, hstrm, hmode, hlast, hwrap, hreqw,
    hhd, hfl, hdm, hck, htot, hhead, hwin, hsc, hnext, hcodes, hmodes⟩
  obtain ⟨stblk, hstb, hstk, hstp, hstsz, hstal⟩ := hh
  have hstb' : ∃ blk, m.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size := ⟨stblk, hstb, hstsz⟩
  have hsb_ne : ctx.sb ≠ ctx.iw.stBid := ctx.sb_ne_st
  have hsb_eq : m'.blocks ctx.sb = m.blocks ctx.sb := hmut.2.1 _ hsb_ne
  have Pf : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 8 ∨ 12 ≤ fd.off) →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_read_pres hmut hstb' hf hd
  have Pn : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 8 ∨ 12 ≤ fd.off) →
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_readNat_pres hmut hstb' hf hd
  have Pi : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 8 ∨ 12 ≤ fd.off) →
      readIntField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readIntField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_readInt_pres hmut hstb' hf hd
  have hsz := stblk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have Pv : ∀ (k : Nat) (ty : CTy), 12 ≤ k → k + sizeofTy ctx.prog.tags ty ≤ 8328 →
      Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat k) ty =
        Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat k) ty := by
    intro k ty hk hk2
    have ho : (Int64.ofNat k).toInt = (k : Int) := int64_ofNat_toInt (by omega)
    exact Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hstb (by rw [ho]; omega)
      (by rw [ho]; omega) (by rw [ho]; omega)
  have hnotst_ro : ∀ b blk, m.blocks b = some blk → blk.kind = .global → b ≠ ctx.iw.stBid := by
    intro b blk hb hk he; subst he; rw [hstb] at hb; cases hb; rw [hstk] at hk; cases hk
  have hstcode : ∀ (p : Val), (p = .ptr ctx.iw.stBid 1384 ∨
      ∃ doff : Nat, p = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * doff)) ∧ doff ≤ 1732) →
      ∀ off, p = .ptr ctx.iw.stBid off → ((12 : Nat) : Int) ≤ off.toInt := by
    intro p hp off hpo
    rcases hp with rfl | ⟨doff, rfl, hdoff⟩
    · cases hpo; decide
    · cases hpo
      rw [int64_ofNat_toInt (by omega)]; omega
  obtain ⟨stblk', hstb2, ⟨ms, ma, mp, mk, _⟩, _⟩ := hmut.2.2 stblk hstb
  refine ⟨⟨stblk', hstb2, mk.trans hstk, mp.trans hstp, by rw [ms]; exact hstsz, by rw [ma]; exact hstal⟩,
    hdisj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readField?_congr_block _ hsb_eq]; exact hs_st
  · rw [readField?_congr_block _ hsb_eq]; exact hs_za
  · rw [readField?_congr_block _ hsb_eq]; exact hs_zf
  · obtain ⟨op, h1, h2⟩ := hs_op
    exact ⟨op, by rw [readField?_congr_block _ hsb_eq]; exact h1, h2⟩
  · rw [Pf "strm" (by zlib_schema_field_tac) (by decide)]; exact hstrm
  · exact ⟨mv, hmode', hmv.1, hmv.2, fun he => absurd he hmv0⟩
  · rw [Pi "last" (by zlib_schema_field_tac) (by decide)]; exact hlast
  · rw [Pi "wrap" (by zlib_schema_field_tac) (by decide)]; exact hwrap
  · rw [Pi "reqwrap" (by zlib_schema_field_tac) (by decide)]; exact hreqw
  · rw [Pi "havedict" (by zlib_schema_field_tac) (by decide)]; exact hhd
  · rw [Pi "flags" (by zlib_schema_field_tac) (by decide)]; exact hfl
  · rw [Pn "dmax" (by zlib_schema_field_tac) (by decide)]; exact hdm
  · rw [Pn "check" (by zlib_schema_field_tac) (by decide)]; exact hck
  · rw [Pn "total" (by zlib_schema_field_tac) (by decide)]; exact htot
  · rw [Pf "head" (by zlib_schema_field_tac) (by decide)]; exact hhead
  · rcases hwin with ⟨rb, wb, ws, wh, wn, wr, rwr, md,
      hrb, hwb, hws, hwh, hwn, hwr, hrwr, hmd, hrb_b, hwb_b, hrw_b, hw_b, hm_b, hmatch⟩
    refine ⟨rb, wb, ws, wh, wn, wr, rwr, mv,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrb_b, hwb_b, hrw_b, hw_b, fun h => hwbits wb hwb h, ?_⟩
    · rw [Pn "reqbits" (by zlib_schema_field_tac) (by decide)]; exact hrb
    · rw [Pn "wbits" (by zlib_schema_field_tac) (by decide)]; exact hwb
    · rw [Pn "wsize" (by zlib_schema_field_tac) (by decide)]; exact hws
    · rw [Pn "whave" (by zlib_schema_field_tac) (by decide)]; exact hwh
    · rw [Pn "wnext" (by zlib_schema_field_tac) (by decide)]; exact hwn
    · rw [Pi "wrap" (by zlib_schema_field_tac) (by decide)]; exact hwr
    · rw [Pi "reqwrap" (by zlib_schema_field_tac) (by decide)]; exact hrwr
    · exact hmode'
    · cases hw_eq : ctx.iw.win? with
      | none =>
        rw [hw_eq] at hmatch
        obtain ⟨h1, h2⟩ := hmatch
        exact ⟨by rw [Pf "window" (by zlib_schema_field_tac) (by decide)]; exact h1, h2⟩
      | some winb =>
        rw [hw_eq] at hmatch
        have hwin_blk : m'.blocks winb = m.blocks winb := hmut.2.1 _ (hdisj winb hw_eq)
        rcases hmatch with ⟨h1, h2, hwf, wblk, hmb, rest⟩
        exact ⟨h1, h2, by rw [Pf "window" (by zlib_schema_field_tac) (by decide)]; exact hwf, wblk, hwin_blk ▸ hmb, rest⟩
  · rcases hsc with ⟨ho, bi, le, off, ex, lb, db, nc, nl, nd, hv, sn, bk, ws,
      h1, h2, h2b, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12b, h13, h13b, h13c, h14⟩
    exact ⟨ho, bi, le, off, ex, lb, db, nc, nl, nd, hv, sn, bk, ws,
      by rw [Pn "hold" (by zlib_schema_field_tac) (by decide)]; exact h1,
      by rw [Pn "bits" (by zlib_schema_field_tac) (by decide)]; exact h2, h2b,
      by rw [Pn "length" (by zlib_schema_field_tac) (by decide)]; exact h3,
      by rw [Pn "offset" (by zlib_schema_field_tac) (by decide)]; exact h4,
      by rw [Pn "extra" (by zlib_schema_field_tac) (by decide)]; exact h5,
      by rw [Pn "lenbits" (by zlib_schema_field_tac) (by decide)]; exact h6,
      by rw [Pn "distbits" (by zlib_schema_field_tac) (by decide)]; exact h7,
      by rw [Pn "ncode" (by zlib_schema_field_tac) (by decide)]; exact h8,
      by rw [Pn "nlen" (by zlib_schema_field_tac) (by decide)]; exact h9,
      by rw [Pn "ndist" (by zlib_schema_field_tac) (by decide)]; exact h10,
      by rw [Pn "have" (by zlib_schema_field_tac) (by decide)]; exact h11,
      by rw [Pi "sane" (by zlib_schema_field_tac) (by decide)]; exact h12, h12b,
      by rw [Pi "back" (by zlib_schema_field_tac) (by decide)]; exact h13, h13b, h13c,
      by rw [Pn "was" (by zlib_schema_field_tac) (by decide)]; exact h14⟩
  · obtain ⟨ni, hni, hrd⟩ := hnext
    exact ⟨ni, hni, by rw [Pf "next" (by zlib_schema_field_tac) (by decide)]; exact hrd⟩
  · rcases hcodes with ⟨lc, dc, hlc, hdc, hcds⟩
    refine ⟨lc, dc, by rw [Pf "lencode" (by zlib_schema_field_tac) (by decide)]; exact hlc, by rw [Pf "distcode" (by zlib_schema_field_tac) (by decide)]; exact hdc, ?_⟩
    rcases hcds with ⟨rfl, doff, rfl, hdoff⟩ |
        ⟨b_lf, blk_lf, b_df, blk_df, hlu_lf, hm_lf, hk_lf, hp_lf, rfl, hlu_df, hm_df, hk_df, hp_df, rfl⟩
    · exact Or.inl ⟨rfl, doff, rfl, hdoff⟩
    · exact Or.inr ⟨b_lf, blk_lf, b_df, blk_df, hlu_lf,
        (hmut.2.1 _ (hnotst_ro _ _ hm_lf hk_lf)).trans hm_lf, hk_lf, hp_lf, rfl, hlu_df,
        (hmut.2.1 _ (hnotst_ro _ _ hm_df hk_df)).trans hm_df, hk_df, hp_df, rfl⟩
  · intro mode hmd
    rw [hmode'] at hmd; cases hmd
    exact ⟨fun h => absurd ⟨by omega, by omega⟩ hmv', fun h => absurd ⟨by omega, by omega⟩ hmv',
      fun h => absurd ⟨by omega, by omega⟩ hmv'⟩

/-- `InflateStateInv` survives `state->length = v` in a mode without a per-mode clause. -/
theorem InflateStateInv.of_length {ctx : IfCtx} {m m' : Mem}
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) ctx.iw)
    (hmut : MemMutRange m m' ctx.iw.stBid 108 112)
    (hlen' : ∃ l, readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "length" = some l)
    (hmd : ∀ mode, readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some mode →
      ¬ (16197 ≤ mode ∧ mode ≤ 16205)) :
    InflateStateInv ctx.prog.tags ctx.gEnv m' (.ptr ctx.sb ctx.soff) ctx.iw := by
  rcases h with ⟨hh, hdisj, hs_st, hs_za, hs_zf, hs_op, hstrm, hmode, hlast, hwrap, hreqw,
    hhd, hfl, hdm, hck, htot, hhead, hwin, hsc, hnext, hcodes, hmodes⟩
  obtain ⟨stblk, hstb, hstk, hstp, hstsz, hstal⟩ := hh
  have hstb' : ∃ blk, m.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size := ⟨stblk, hstb, hstsz⟩
  have hsb_ne : ctx.sb ≠ ctx.iw.stBid := ctx.sb_ne_st
  have hsb_eq : m'.blocks ctx.sb = m.blocks ctx.sb := hmut.2.1 _ hsb_ne
  have Pf : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 108 ∨ 112 ≤ fd.off) →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_read_pres hmut hstb' hf hd
  have Pn : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 108 ∨ 112 ≤ fd.off) →
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_readNat_pres hmut hstb' hf hd
  have Pi : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 108 ∨ 112 ≤ fd.off) →
      readIntField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readIntField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_readInt_pres hmut hstb' hf hd
  have hsz := stblk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have Pv : ∀ (k : Nat) (ty : CTy), 112 ≤ k → k + sizeofTy ctx.prog.tags ty ≤ 8328 →
      Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat k) ty =
        Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat k) ty := by
    intro k ty hk hk2
    have ho : (Int64.ofNat k).toInt = (k : Int) := int64_ofNat_toInt (by omega)
    exact Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hstb (by rw [ho]; omega)
      (by rw [ho]; omega) (by rw [ho]; omega)
  have hnotst_ro : ∀ b blk, m.blocks b = some blk → blk.kind = .global → b ≠ ctx.iw.stBid := by
    intro b blk hb hk he; subst he; rw [hstb] at hb; cases hb; rw [hstk] at hk; cases hk
  have hstcode : ∀ (p : Val), (p = .ptr ctx.iw.stBid 1384 ∨
      ∃ doff : Nat, p = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * doff)) ∧ doff ≤ 1732) →
      ∀ off, p = .ptr ctx.iw.stBid off → ((112 : Nat) : Int) ≤ off.toInt := by
    intro p hp off hpo
    rcases hp with rfl | ⟨doff, rfl, hdoff⟩
    · cases hpo; decide
    · cases hpo
      rw [int64_ofNat_toInt (by omega)]; omega
  obtain ⟨stblk', hstb2, ⟨ms, ma, mp, mk, _⟩, _⟩ := hmut.2.2 stblk hstb
  refine ⟨⟨stblk', hstb2, mk.trans hstk, mp.trans hstp, by rw [ms]; exact hstsz, by rw [ma]; exact hstal⟩,
    hdisj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readField?_congr_block _ hsb_eq]; exact hs_st
  · rw [readField?_congr_block _ hsb_eq]; exact hs_za
  · rw [readField?_congr_block _ hsb_eq]; exact hs_zf
  · obtain ⟨op, h1, h2⟩ := hs_op
    exact ⟨op, by rw [readField?_congr_block _ hsb_eq]; exact h1, h2⟩
  · rw [Pf "strm" (by zlib_schema_field_tac) (by decide)]; exact hstrm
  · obtain ⟨md0, hmd0, hlo0, hhi0, hl0⟩ := hmode
    exact ⟨md0, by rw [Pn "mode" (by zlib_schema_field_tac) (by decide)]; exact hmd0, hlo0, hhi0,
      fun he => by rw [Pi "last" (by zlib_schema_field_tac) (by decide)]; exact hl0 he⟩
  · rw [Pi "last" (by zlib_schema_field_tac) (by decide)]; exact hlast
  · rw [Pi "wrap" (by zlib_schema_field_tac) (by decide)]; exact hwrap
  · rw [Pi "reqwrap" (by zlib_schema_field_tac) (by decide)]; exact hreqw
  · rw [Pi "havedict" (by zlib_schema_field_tac) (by decide)]; exact hhd
  · rw [Pi "flags" (by zlib_schema_field_tac) (by decide)]; exact hfl
  · rw [Pn "dmax" (by zlib_schema_field_tac) (by decide)]; exact hdm
  · rw [Pn "check" (by zlib_schema_field_tac) (by decide)]; exact hck
  · rw [Pn "total" (by zlib_schema_field_tac) (by decide)]; exact htot
  · rw [Pf "head" (by zlib_schema_field_tac) (by decide)]; exact hhead
  · rcases hwin with ⟨rb, wb, ws, wh, wn, wr, rwr, md,
      hrb, hwb, hws, hwh, hwn, hwr, hrwr, hmd, hrb_b, hwb_b, hrw_b, hw_b, hm_b, hmatch⟩
    refine ⟨rb, wb, ws, wh, wn, wr, rwr, md,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrb_b, hwb_b, hrw_b, hw_b, hm_b, ?_⟩
    · rw [Pn "reqbits" (by zlib_schema_field_tac) (by decide)]; exact hrb
    · rw [Pn "wbits" (by zlib_schema_field_tac) (by decide)]; exact hwb
    · rw [Pn "wsize" (by zlib_schema_field_tac) (by decide)]; exact hws
    · rw [Pn "whave" (by zlib_schema_field_tac) (by decide)]; exact hwh
    · rw [Pn "wnext" (by zlib_schema_field_tac) (by decide)]; exact hwn
    · rw [Pi "wrap" (by zlib_schema_field_tac) (by decide)]; exact hwr
    · rw [Pi "reqwrap" (by zlib_schema_field_tac) (by decide)]; exact hrwr
    · rw [Pn "mode" (by zlib_schema_field_tac) (by decide)]; exact hmd
    · cases hw_eq : ctx.iw.win? with
      | none =>
        rw [hw_eq] at hmatch
        obtain ⟨h1, h2⟩ := hmatch
        exact ⟨by rw [Pf "window" (by zlib_schema_field_tac) (by decide)]; exact h1, h2⟩
      | some winb =>
        rw [hw_eq] at hmatch
        have hwin_blk : m'.blocks winb = m.blocks winb := hmut.2.1 _ (hdisj winb hw_eq)
        rcases hmatch with ⟨h1, h2, hwf, wblk, hmb, rest⟩
        exact ⟨h1, h2, by rw [Pf "window" (by zlib_schema_field_tac) (by decide)]; exact hwf, wblk, hwin_blk ▸ hmb, rest⟩
  · rcases hsc with ⟨ho, bi, le, off, ex, lb, db, nc, nl, nd, hv, sn, bk, ws,
      h1, h2, h2b, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12b, h13, h13b, h13c, h14⟩
    obtain ⟨l', hl'⟩ := hlen'
    exact ⟨ho, bi, l', off, ex, lb, db, nc, nl, nd, hv, sn, bk, ws,
      by rw [Pn "hold" (by zlib_schema_field_tac) (by decide)]; exact h1,
      by rw [Pn "bits" (by zlib_schema_field_tac) (by decide)]; exact h2, h2b,
      hl',
      by rw [Pn "offset" (by zlib_schema_field_tac) (by decide)]; exact h4,
      by rw [Pn "extra" (by zlib_schema_field_tac) (by decide)]; exact h5,
      by rw [Pn "lenbits" (by zlib_schema_field_tac) (by decide)]; exact h6,
      by rw [Pn "distbits" (by zlib_schema_field_tac) (by decide)]; exact h7,
      by rw [Pn "ncode" (by zlib_schema_field_tac) (by decide)]; exact h8,
      by rw [Pn "nlen" (by zlib_schema_field_tac) (by decide)]; exact h9,
      by rw [Pn "ndist" (by zlib_schema_field_tac) (by decide)]; exact h10,
      by rw [Pn "have" (by zlib_schema_field_tac) (by decide)]; exact h11,
      by rw [Pi "sane" (by zlib_schema_field_tac) (by decide)]; exact h12, h12b,
      by rw [Pi "back" (by zlib_schema_field_tac) (by decide)]; exact h13, h13b, h13c,
      by rw [Pn "was" (by zlib_schema_field_tac) (by decide)]; exact h14⟩
  · obtain ⟨ni, hni, hrd⟩ := hnext
    exact ⟨ni, hni, by rw [Pf "next" (by zlib_schema_field_tac) (by decide)]; exact hrd⟩
  · rcases hcodes with ⟨lc, dc, hlc, hdc, hcds⟩
    refine ⟨lc, dc, by rw [Pf "lencode" (by zlib_schema_field_tac) (by decide)]; exact hlc, by rw [Pf "distcode" (by zlib_schema_field_tac) (by decide)]; exact hdc, ?_⟩
    rcases hcds with ⟨rfl, doff, rfl, hdoff⟩ |
        ⟨b_lf, blk_lf, b_df, blk_df, hlu_lf, hm_lf, hk_lf, hp_lf, rfl, hlu_df, hm_df, hk_df, hp_df, rfl⟩
    · exact Or.inl ⟨rfl, doff, rfl, hdoff⟩
    · exact Or.inr ⟨b_lf, blk_lf, b_df, blk_df, hlu_lf,
        (hmut.2.1 _ (hnotst_ro _ _ hm_lf hk_lf)).trans hm_lf, hk_lf, hp_lf, rfl, hlu_df,
        (hmut.2.1 _ (hnotst_ro _ _ hm_df hk_df)).trans hm_df, hk_df, hp_df, rfl⟩
  · intro mode hmd'
    rw [Pn "mode" (by zlib_schema_field_tac) (by decide)] at hmd'
    have hn := hmd mode hmd'
    exact ⟨fun h => absurd ⟨by omega, by omega⟩ hn, fun h => absurd ⟨by omega, by omega⟩ hn,
      fun h => absurd ⟨by omega, by omega⟩ hn⟩

end Zlib.Proof.InflateMain
