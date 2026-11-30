import Zlib.Proof.Inflate.Main.Tbl.Facts

/-!
# `Zlib.Proof.InflateMainLenInv` — `InflateStateInv` across `state->mode = LEN;` inside 16199..16205

`ln_inv_mode_len`: from a mode in `16199..16205` (whose clause carries the table facts) to
`LEN_` / `LEN` (`16199` / `16200`), which have no mode-specific sub-clause.
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl

set_option maxRecDepth 200000

theorem ln_inv_mode_len {ctx : IfCtx} {m m' : Mem} {mo mv : Nat}
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) ctx.iw)
    (hmut : MemMutRange m m' ctx.iw.stBid 8 12)
    (hmd : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some mo)
    (hmo : 16199 ≤ mo ∧ mo ≤ 16205)
    (hmd' : readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some mv)
    (hmv : mv = 16199 ∨ mv = 16200) :
    InflateStateInv ctx.prog.tags ctx.gEnv m' (.ptr ctx.sb ctx.soff) ctx.iw := by
  have hcl := tlModeCl_of_inv h
  have hh0 := h
  rcases hh0 with ⟨⟨stblk, hstb, hstk, hstp, hstsz, hstal⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hsc, hnext, hcodes, _⟩
  have hstb' : ∃ blk, m.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size := ⟨stblk, hstb, hstsz⟩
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
  have hsb_eq : m'.blocks ctx.sb = m.blocks ctx.sb := hmut.2.1 _ ctx.sb_ne_st
  obtain ⟨stblk', hstb2, ⟨ms, ma, mp, mk, _⟩, _⟩ := hmut.2.2 stblk hstb
  -- the table pointers point at the state's codes or at global (`lenfix`/`distfix`) blocks
  rcases hcodes with ⟨lc, dc, hlc, hdc, hcds⟩
  have hfar : ∀ (p : Val), (p = lc ∨ p = dc) → ∀ off, p = .ptr ctx.iw.stBid off →
      ((12 : Nat) : Int) ≤ off.toInt := by
    intro p hp off hpo
    rcases hcds with ⟨rfl, doff, rfl, hdoff⟩ |
        ⟨b_lf, blk_lf, b_df, blk_df, _, hm_lf, hk_lf, _, rfl, _, hm_df, hk_df, _, rfl⟩
    · rcases hp with rfl | rfl
      · cases hpo; decide
      · cases hpo; rw [int64_ofNat_toInt (by omega)]; omega
    · rcases hp with rfl | rfl
      · cases hpo; rw [hstb] at hm_lf; cases hm_lf; rw [hstk] at hk_lf; cases hk_lf
      · cases hpo; rw [hstb] at hm_df; cases hm_df; rw [hstk] at hk_df; cases hk_df
  refine tlInv_rebuild h ⟨stblk', hstb2, mk.trans hstk, mp.trans hstp, by rw [ms]; exact hstsz,
      by rw [ma]; exact hstal⟩
    (fun f _ => readField?_congr_block _ hsb_eq)
    (tl_keep_of_mut hmut hstb' (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩))
    (fun wb hw => hmut.2.1 wb (fun he => by
      obtain ⟨_, hne, _⟩ := h
      exact hne wb hw he))
    hmd' (by rcases hmv with rfl | rfl <;> decide)
    (fun _ w hw => InflateStateInv.wbits8 h hmd (by omega) hw) ?_ ?_ ?_ ?_
  · rcases hsc with ⟨_, _, _, _, _, lb, db, nc, nl, nd, hv, _, _, _, _, _, _, _, _, _,
      h6, h7, h8, h9, h10, h11, _⟩
    exact ⟨lb, db, nc, nl, nd, hv,
      by rw [Pn "lenbits" (by zlib_schema_field_tac) (by decide)]; exact h6,
      by rw [Pn "distbits" (by zlib_schema_field_tac) (by decide)]; exact h7,
      by rw [Pn "ncode" (by zlib_schema_field_tac) (by decide)]; exact h8,
      by rw [Pn "nlen" (by zlib_schema_field_tac) (by decide)]; exact h9,
      by rw [Pn "ndist" (by zlib_schema_field_tac) (by decide)]; exact h10,
      by rw [Pn "have" (by zlib_schema_field_tac) (by decide)]; exact h11⟩
  · obtain ⟨ni, hni, hrd⟩ := hnext
    exact ⟨ni, hni, by rw [Pf "next" (by zlib_schema_field_tac) (by decide)]; exact hrd⟩
  · refine ⟨lc, dc, by rw [Pf "lencode" (by zlib_schema_field_tac) (by decide)]; exact hlc,
      by rw [Pf "distcode" (by zlib_schema_field_tac) (by decide)]; exact hdc, ?_⟩
    have hnotst_ro : ∀ b blk, m.blocks b = some blk → blk.kind = .global → b ≠ ctx.iw.stBid := by
      intro b blk hb hk he; subst he; rw [hstb] at hb; cases hb; rw [hstk] at hk; cases hk
    rcases hcds with ⟨rfl, doff, rfl, hdoff⟩ |
        ⟨b_lf, blk_lf, b_df, blk_df, hlu_lf, hm_lf, hk_lf, hp_lf, rfl, hlu_df, hm_df, hk_df, hp_df, rfl⟩
    · exact Or.inl ⟨rfl, doff, rfl, hdoff⟩
    · exact Or.inr ⟨b_lf, blk_lf, b_df, blk_df, hlu_lf,
        (hmut.2.1 _ (hnotst_ro _ _ hm_lf hk_lf)).trans hm_lf, hk_lf, hp_lf, rfl, hlu_df,
        (hmut.2.1 _ (hnotst_ro _ _ hm_df hk_df)).trans hm_df, hk_df, hp_df, rfl⟩
  · intro mode hmd2
    rw [hmd'] at hmd2; injection hmd2 with hmd2; subst hmd2
    obtain ⟨lcode, dcode, lb, db, len, off, ex, was, back, g1, g2, g3, g4, g5, g6, g7, g8, g9,
      hlb, hdb, ⟨lcnt, hlct, hlc1332⟩, ⟨dcnt, hdct, hdlay⟩, _, _, _, _⟩ := (hcl mo hmd).2.2 hmo
    have hlce : lcode = lc := by rw [hlc] at g1; injection g1 with e; exact e.symm
    have hdce : dcode = dc := by rw [hdc] at g2; injection g2 with e; exact e.symm
    refine ⟨fun h => by rcases hmv with rfl | rfl <;> exact absurd h (by decide),
      fun h => by rcases hmv with rfl | rfl <;> exact absurd h (by decide), fun _ => ?_⟩
    refine ⟨lcode, dcode, lb, db, len, off, ex, was, back,
      by rw [Pf "lencode" (by zlib_schema_field_tac) (by decide)]; exact g1,
      by rw [Pf "distcode" (by zlib_schema_field_tac) (by decide)]; exact g2,
      by rw [Pn "lenbits" (by zlib_schema_field_tac) (by decide)]; exact g3,
      by rw [Pn "distbits" (by zlib_schema_field_tac) (by decide)]; exact g4,
      by rw [Pn "length" (by zlib_schema_field_tac) (by decide)]; exact g5,
      by rw [Pn "offset" (by zlib_schema_field_tac) (by decide)]; exact g6,
      by rw [Pn "extra" (by zlib_schema_field_tac) (by decide)]; exact g7,
      by rw [Pn "was" (by zlib_schema_field_tac) (by decide)]; exact g8,
      by rw [Pi "back" (by zlib_schema_field_tac) (by decide)]; exact g9,
      hlb, hdb, ⟨lcnt, CodeTableValid.of_mut_low hmut (hfar lcode (Or.inl hlce)) hlct, hlc1332⟩,
      ⟨dcnt, CodeTableValid.of_mut_low hmut (hfar dcode (Or.inr hdce)) hdct, hdlay⟩,
      fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      (rcases hmv with rfl | rfl <;> exact absurd h (by decide))

end Zlib.Proof.InflateMain.Len
