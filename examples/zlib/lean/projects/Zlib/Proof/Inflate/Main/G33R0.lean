import Zlib.Proof.Inflate.Main.MidInv
import Zlib.Proof.Inflate.Main.Leave1
import Zlib.Proof.Inflate.Main.MidQ

/-!
# `Zlib.Proof.InflateMainG33R0` — `InflateStateInv` transports at an arbitrary witness

Copies of `ifq_inv_of_ck`, `InflateStateInv.of_strm_mut`, `ifq_inv_of_strm_hi` for a witness other
than `ctx.iw` (the one with the freshly allocated window).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

/-- `ifq_inv_of_ck` at an arbitrary window option (the new witness). -/
theorem ifr_inv_of_ckW {ctx : IfCtx} {w : Option BlockId} {m m' : Mem} {lo hi : Nat}
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) ⟨ctx.iw.stBid, w⟩)
    (hmut : MemMutRange m m' ctx.iw.stBid lo hi) (hlo : 40 ≤ lo) (hhi : hi ≤ 56)
    (hck' : ∃ c, readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "check" = some c)
    (htot' : ∃ t, readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "total" = some t) :
    InflateStateInv ctx.prog.tags ctx.gEnv m' (.ptr ctx.sb ctx.soff) ⟨ctx.iw.stBid, w⟩ := by
  rcases h with ⟨hh, hdisj, hs_st, hs_za, hs_zf, hs_op, hstrm, hmode, hlast, hwrap, hreqw,
    hhd, hfl, hdm, hck, htot, hhead, hwin, hsc, hnext, hcodes, hmodes⟩
  obtain ⟨stblk, hstb, hstk, hstp, hstsz, hstal⟩ := hh
  have hstb' : ∃ blk, m.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size := ⟨stblk, hstb, hstsz⟩
  have hsb_ne : ctx.sb ≠ ctx.iw.stBid := ctx.sb_ne_st
  have hsb_eq : m'.blocks ctx.sb = m.blocks ctx.sb := hmut.2.1 _ hsb_ne
  have Pf : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 40 ∨ 56 ≤ fd.off) →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_read_pres hmut hstb' hf (hd.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  have Pn : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 40 ∨ 56 ≤ fd.off) →
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_readNat_pres hmut hstb' hf (hd.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  have Pi : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 40 ∨ 56 ≤ fd.off) →
      readIntField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readIntField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_readInt_pres hmut hstb' hf (hd.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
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
      ∀ off, p = .ptr ctx.iw.stBid off → ((hi : Nat) : Int) ≤ off.toInt := by
    intro p hp off hpo
    rcases hp with rfl | ⟨doff, rfl, hdoff⟩
    · cases hpo; have e : ((1384 : Int64)).toInt = 1384 := by decide
      rw [e]; omega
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
  · exact hck'
  · exact htot'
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
    · cases hw_eq : w with
      | none =>
        simp only [hw_eq] at hmatch
        obtain ⟨h1, h2⟩ := hmatch
        exact ⟨by rw [Pf "window" (by zlib_schema_field_tac) (by decide)]; exact h1, h2⟩
      | some winb =>
        simp only [hw_eq] at hmatch
        have hwin_blk : m'.blocks winb = m.blocks winb := hmut.2.1 _ (hdisj winb hw_eq)
        rcases hmatch with ⟨h1, h2, hwf, wblk, hmb, rest⟩
        exact ⟨h1, h2, by rw [Pf "window" (by zlib_schema_field_tac) (by decide)]; exact hwf, wblk, hwin_blk ▸ hmb, rest⟩
  · rcases hsc with ⟨ho', bi', le, off, ex, lb, db, nc, nl, nd, hv, sn, bk, ws,
      hho', hbi', hbile, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12b, h13, h13b, h13c, h14⟩
    exact ⟨ho', bi', le, off, ex, lb, db, nc, nl, nd, hv, sn, bk, ws,
      by rw [Pn "hold" (by zlib_schema_field_tac) (by decide)]; exact hho',
      by rw [Pn "bits" (by zlib_schema_field_tac) (by decide)]; exact hbi', hbile,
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

theorem ifr_inv_strm_lo {ctx : IfCtx} {iw : InflateWitness} {m m' : Mem} {lo hi : Nat}
    (hns : ctx.sb ∉ iw.ownedList)
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) iw)
    (hmut : MemMutRange m m' ctx.sb lo hi)
    (hsblk : ∃ sblk, m.blocks ctx.sb = some sblk ∧ sblk.perm = .rw ∧ 0 ≤ ctx.soff.toInt ∧
      ctx.soff.toInt.toNat + 112 ≤ sblk.size)
    (hhi : hi ≤ ctx.soff.toInt.toNat + 56) :
    InflateStateInv ctx.prog.tags ctx.gEnv m' (.ptr ctx.sb ctx.soff) iw := by
  obtain ⟨sblk, hsb, hsp, h0, hsize⟩ := hsblk
  have h8p : ∀ t : CTy, sizeofTy ctx.prog.tags (.ptr t) = 8 := fun t => sizeofTy_ptr _ _
  have hza : sizeofTy ctx.prog.tags (.typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
      [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)]
      false)) = 8 := by rw [← sizeofTy_unqual]; unfold sizeofTy sizeofAux; rfl
  have hzf : sizeofTy ctx.prog.tags (.typedef "free_func" (.fnPtr .void
      [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false)) = 8 := by
    rw [← sizeofTy_unqual]; unfold sizeofTy sizeofAux; rfl
  have hop : sizeofTy ctx.prog.tags (.typedef "voidpf" (.ptr .void)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_ptr _ _
  refine h.congr_blocks rfl
    (fun b hb => hmut.2.1 b (fun he => hns (he ▸ hb))) ⟨?_, ?_, ?_, ?_⟩
    (fun b blk hb _ hp => hmut.2.1 b (fun he => by
      subst he; rw [hsb] at hb; cases hb; rw [hsp] at hp; cases hp))
  · exact ctx.strm_field_pres (fd := ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩)
      hsb h0 hsize hmut (by rw [h8p]; decide) (Or.inl (by dsimp only; omega))
  · exact ctx.strm_field_pres (fd := ⟨"zalloc", 64, .typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
        [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)]
        false), 8, 8⟩)
      hsb h0 hsize hmut (by rw [hza]; decide) (Or.inl (by dsimp only; omega))
  · exact ctx.strm_field_pres (fd := ⟨"zfree", 72, .typedef "free_func" (.fnPtr .void
        [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false), 8, 8⟩)
      hsb h0 hsize hmut (by rw [hzf]; decide) (Or.inl (by dsimp only; omega))
  · exact ctx.strm_field_pres (fd := ⟨"opaque", 80, .typedef "voidpf" (.ptr .void), 8, 8⟩)
      hsb h0 hsize hmut (by rw [hop]; decide) (Or.inl (by dsimp only; omega))

theorem ifr_inv_strm_hi {ctx : IfCtx} {iw : InflateWitness} {m m' : Mem} {lo hi : Nat}
    (hns : ctx.sb ∉ iw.ownedList)
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) iw)
    (hmut : MemMutRange m m' ctx.sb lo hi)
    (hsblk : ∃ sblk, m.blocks ctx.sb = some sblk ∧ sblk.perm = .rw ∧ 0 ≤ ctx.soff.toInt ∧
      ctx.soff.toInt.toNat + 112 ≤ sblk.size)
    (hlo : ctx.soff.toInt.toNat + 88 ≤ lo) :
    InflateStateInv ctx.prog.tags ctx.gEnv m' (.ptr ctx.sb ctx.soff) iw := by
  obtain ⟨sblk, hsb, hsp, h0, hsize⟩ := hsblk
  have h8p : ∀ t : CTy, sizeofTy ctx.prog.tags (.ptr t) = 8 := fun t => sizeofTy_ptr _ _
  have hza : sizeofTy ctx.prog.tags (.typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
      [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)]
      false)) = 8 := by rw [← sizeofTy_unqual]; unfold sizeofTy sizeofAux; rfl
  have hzf : sizeofTy ctx.prog.tags (.typedef "free_func" (.fnPtr .void
      [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false)) = 8 := by
    rw [← sizeofTy_unqual]; unfold sizeofTy sizeofAux; rfl
  have hop : sizeofTy ctx.prog.tags (.typedef "voidpf" (.ptr .void)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_ptr _ _
  refine h.congr_blocks rfl
    (fun b hb => hmut.2.1 b (fun he => hns (he ▸ hb))) ⟨?_, ?_, ?_, ?_⟩
    (fun b blk hb _ hp => hmut.2.1 b (fun he => by
      subst he; rw [hsb] at hb; cases hb; rw [hsp] at hp; cases hp))
  · exact ctx.strm_field_pres (fd := ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩)
      hsb h0 hsize hmut (by rw [h8p]; decide) (Or.inr (by dsimp only; rw [h8p]; omega))
  · exact ctx.strm_field_pres (fd := ⟨"zalloc", 64, .typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
        [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)]
        false), 8, 8⟩)
      hsb h0 hsize hmut (by rw [hza]; decide) (Or.inr (by dsimp only; rw [hza]; omega))
  · exact ctx.strm_field_pres (fd := ⟨"zfree", 72, .typedef "free_func" (.fnPtr .void
        [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false), 8, 8⟩)
      hsb h0 hsize hmut (by rw [hzf]; decide) (Or.inr (by dsimp only; rw [hzf]; omega))
  · exact ctx.strm_field_pres (fd := ⟨"opaque", 80, .typedef "voidpf" (.ptr .void), 8, 8⟩)
      hsb h0 hsize hmut (by rw [hop]; decide) (Or.inr (by dsimp only; rw [hop]; omega))

end Zlib.Proof.InflateMain
