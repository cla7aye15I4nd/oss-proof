import Zlib.Proof.Inflate.Main.Inv

/-!
# `Zlib.Proof.InflateMainTableInv` — `InflateStateInv` transport for the TABLE header

`of_ncode` / `of_nlen` / `of_ndist` / `of_shave` (stores in a mode without per-mode clause) and
`of_mode_lenlens` (mode 16197 with its clause: `ncode ≤ 19`, `nlen`/`ndist` bounds, `have = 0`).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- `InflateStateInv` survives `state->ncode = v` in a mode without a per-mode clause. -/
theorem InflateStateInv.of_ncode {ctx : IfCtx} {m m' : Mem}
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) ctx.iw)
    (hmut : MemMutRange m m' ctx.iw.stBid 144 148)
    (hlen' : ∃ l, readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "ncode" = some l)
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
      (fd.off + fd.sz ≤ 144 ∨ 148 ≤ fd.off) →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_read_pres hmut hstb' hf hd
  have Pn : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 144 ∨ 148 ≤ fd.off) →
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_readNat_pres hmut hstb' hf hd
  have Pi : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 144 ∨ 148 ≤ fd.off) →
      readIntField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readIntField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_readInt_pres hmut hstb' hf hd
  have hsz := stblk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have Pv : ∀ (k : Nat) (ty : CTy), 148 ≤ k → k + sizeofTy ctx.prog.tags ty ≤ 8328 →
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
      ∀ off, p = .ptr ctx.iw.stBid off → ((148 : Nat) : Int) ≤ off.toInt := by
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
    exact ⟨ho, bi, le, off, ex, lb, db, l', nl, nd, hv, sn, bk, ws,
      by rw [Pn "hold" (by zlib_schema_field_tac) (by decide)]; exact h1,
      by rw [Pn "bits" (by zlib_schema_field_tac) (by decide)]; exact h2, h2b,
      by rw [Pn "length" (by zlib_schema_field_tac) (by decide)]; exact h3,
      by rw [Pn "offset" (by zlib_schema_field_tac) (by decide)]; exact h4,
      by rw [Pn "extra" (by zlib_schema_field_tac) (by decide)]; exact h5,
      by rw [Pn "lenbits" (by zlib_schema_field_tac) (by decide)]; exact h6,
      by rw [Pn "distbits" (by zlib_schema_field_tac) (by decide)]; exact h7,
      hl',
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


/-- `InflateStateInv` survives `state->nlen = v` in a mode without a per-mode clause. -/
theorem InflateStateInv.of_nlen {ctx : IfCtx} {m m' : Mem}
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) ctx.iw)
    (hmut : MemMutRange m m' ctx.iw.stBid 148 152)
    (hlen' : ∃ l, readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "nlen" = some l)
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
      (fd.off + fd.sz ≤ 148 ∨ 152 ≤ fd.off) →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_read_pres hmut hstb' hf hd
  have Pn : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 148 ∨ 152 ≤ fd.off) →
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_readNat_pres hmut hstb' hf hd
  have Pi : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 148 ∨ 152 ≤ fd.off) →
      readIntField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readIntField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_readInt_pres hmut hstb' hf hd
  have hsz := stblk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have Pv : ∀ (k : Nat) (ty : CTy), 152 ≤ k → k + sizeofTy ctx.prog.tags ty ≤ 8328 →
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
      ∀ off, p = .ptr ctx.iw.stBid off → ((152 : Nat) : Int) ≤ off.toInt := by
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
    exact ⟨ho, bi, le, off, ex, lb, db, nc, l', nd, hv, sn, bk, ws,
      by rw [Pn "hold" (by zlib_schema_field_tac) (by decide)]; exact h1,
      by rw [Pn "bits" (by zlib_schema_field_tac) (by decide)]; exact h2, h2b,
      by rw [Pn "length" (by zlib_schema_field_tac) (by decide)]; exact h3,
      by rw [Pn "offset" (by zlib_schema_field_tac) (by decide)]; exact h4,
      by rw [Pn "extra" (by zlib_schema_field_tac) (by decide)]; exact h5,
      by rw [Pn "lenbits" (by zlib_schema_field_tac) (by decide)]; exact h6,
      by rw [Pn "distbits" (by zlib_schema_field_tac) (by decide)]; exact h7,
      by rw [Pn "ncode" (by zlib_schema_field_tac) (by decide)]; exact h8,
      hl',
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


/-- `InflateStateInv` survives `state->ndist = v` in a mode without a per-mode clause. -/
theorem InflateStateInv.of_ndist {ctx : IfCtx} {m m' : Mem}
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) ctx.iw)
    (hmut : MemMutRange m m' ctx.iw.stBid 152 156)
    (hlen' : ∃ l, readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "ndist" = some l)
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
      (fd.off + fd.sz ≤ 152 ∨ 156 ≤ fd.off) →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_read_pres hmut hstb' hf hd
  have Pn : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 152 ∨ 156 ≤ fd.off) →
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_readNat_pres hmut hstb' hf hd
  have Pi : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 152 ∨ 156 ≤ fd.off) →
      readIntField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readIntField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_readInt_pres hmut hstb' hf hd
  have hsz := stblk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have Pv : ∀ (k : Nat) (ty : CTy), 156 ≤ k → k + sizeofTy ctx.prog.tags ty ≤ 8328 →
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
      ∀ off, p = .ptr ctx.iw.stBid off → ((156 : Nat) : Int) ≤ off.toInt := by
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
    exact ⟨ho, bi, le, off, ex, lb, db, nc, nl, l', hv, sn, bk, ws,
      by rw [Pn "hold" (by zlib_schema_field_tac) (by decide)]; exact h1,
      by rw [Pn "bits" (by zlib_schema_field_tac) (by decide)]; exact h2, h2b,
      by rw [Pn "length" (by zlib_schema_field_tac) (by decide)]; exact h3,
      by rw [Pn "offset" (by zlib_schema_field_tac) (by decide)]; exact h4,
      by rw [Pn "extra" (by zlib_schema_field_tac) (by decide)]; exact h5,
      by rw [Pn "lenbits" (by zlib_schema_field_tac) (by decide)]; exact h6,
      by rw [Pn "distbits" (by zlib_schema_field_tac) (by decide)]; exact h7,
      by rw [Pn "ncode" (by zlib_schema_field_tac) (by decide)]; exact h8,
      by rw [Pn "nlen" (by zlib_schema_field_tac) (by decide)]; exact h9,
      hl',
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


/-- `InflateStateInv` survives `state->have = v` in a mode without a per-mode clause. -/
theorem InflateStateInv.of_shave {ctx : IfCtx} {m m' : Mem}
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) ctx.iw)
    (hmut : MemMutRange m m' ctx.iw.stBid 156 160)
    (hlen' : ∃ l, readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "have" = some l)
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
      (fd.off + fd.sz ≤ 156 ∨ 160 ≤ fd.off) →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_read_pres hmut hstb' hf hd
  have Pn : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 156 ∨ 160 ≤ fd.off) →
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_readNat_pres hmut hstb' hf hd
  have Pi : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 156 ∨ 160 ≤ fd.off) →
      readIntField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readIntField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_readInt_pres hmut hstb' hf hd
  have hsz := stblk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have Pv : ∀ (k : Nat) (ty : CTy), 160 ≤ k → k + sizeofTy ctx.prog.tags ty ≤ 8328 →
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
      ∀ off, p = .ptr ctx.iw.stBid off → ((160 : Nat) : Int) ≤ off.toInt := by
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
    exact ⟨ho, bi, le, off, ex, lb, db, nc, nl, nd, l', sn, bk, ws,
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
      hl',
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


/-- `InflateStateInv` after `state->mode = LENLENS;` at the end of the TABLE header. -/
theorem InflateStateInv.of_mode_lenlens {ctx : IfCtx} {m m' : Mem}
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) ctx.iw)
    (hmut : MemMutRange m m' ctx.iw.stBid 8 12)
    {nc nl nd : Nat}
    (hmode' : readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16197)
    (hnc : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "ncode" = some nc)
    (hnl : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "nlen" = some nl)
    (hnd : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "ndist" = some nd)
    (hhv : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "have" = some 0)
    (hb : nc ≤ 19 ∧ 257 ≤ nl ∧ nl ≤ 286 ∧ 1 ≤ nd ∧ nd ≤ 30)
    (hwbits : ∀ wbits, readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "wbits" = some wbits →
      8 ≤ wbits) :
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
  · exact ⟨16197, hmode', by decide, by decide, fun he => absurd he (by decide)⟩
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
    refine ⟨rb, wb, ws, wh, wn, wr, rwr, 16197,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrb_b, hwb_b, hrw_b, hw_b, fun _ => hwbits wb hwb, ?_⟩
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
    obtain ⟨b1, b2, b3, b4, b5⟩ := hb
    refine ⟨fun _ => ⟨nc, nl, nd, 0, by rw [Pn "ncode" (by zlib_schema_field_tac) (by decide)]; exact hnc,
      by rw [Pn "nlen" (by zlib_schema_field_tac) (by decide)]; exact hnl, by rw [Pn "ndist" (by zlib_schema_field_tac) (by decide)]; exact hnd,
      by rw [Pn "have" (by zlib_schema_field_tac) (by decide)]; exact hhv, b1, b2, b3, b4, b5, Nat.zero_le _,
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩, fun h => absurd h (by decide),
      fun h => absurd h.1 (by decide)⟩

end Zlib.Proof.InflateMain
