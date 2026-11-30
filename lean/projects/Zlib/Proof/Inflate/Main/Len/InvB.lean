import Zlib.Proof.Inflate.Main.Tbl.Inv

/-!
# `Zlib.Proof.InflateMainLenInvB` — `InflateStateInv` across a store of `state->back`

`lnInv_rebuild_back`: `tlInv_rebuild` with `back` (offset 8316) exempt from the kept fields and
its global bound `-1 ≤ back ≤ 256` supplied instead.
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl

set_option maxRecDepth 200000

/-- Fields kept by the LEN-tail stores (everything but `mode`, `[120, 8312)` and `back`). -/
def LnKeepB (off : Nat) : Prop := off < 8 ∨ (12 ≤ off ∧ off < 120) ∨ off = 8312 ∨ 8320 ≤ off

theorem lnInv_rebuild_back {ctx : IfCtx} {m m' : Mem}
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) ctx.iw)
    (hst' : HeapRwBlock m' ctx.iw.stBid 8328 8)
    (hstrm : ∀ f ∈ (["state", "zalloc", "zfree", "opaque"] : List String),
      readField? ctx.prog.tags m' (.ptr ctx.sb ctx.soff) "z_stream_s" f =
        readField? ctx.prog.tags m (.ptr ctx.sb ctx.soff) "z_stream_s" f)
    (hkeep : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      LnKeepB fd.off →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld)
    (hwinb : ∀ wb, ctx.iw.win? = some wb → m'.blocks wb = m.blocks wb)
    {mv : Nat}
    (hmode' : readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some mv)
    (hmv : 16181 ≤ mv ∧ mv ≤ 16211)
    (hwb8 : 16181 ≤ mv ∧ mv ≤ 16208 → ∀ w,
      readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "wbits" = some w → 8 ≤ w)
    (hsc' : ∃ lb db nc nl nd hv : Nat,
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "lenbits" = some lb ∧
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "distbits" = some db ∧
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "ncode" = some nc ∧
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "nlen" = some nl ∧
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "ndist" = some nd ∧
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "have" = some hv)
    (hnext' : ∃ nextIdx : Nat, nextIdx ≤ 1732 ∧
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "next" =
        some (.ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * nextIdx))))
    (hcodes' : TlCodesCl ctx.prog.tags ctx.gEnv m' ctx.iw)
    (hmodes' : TlModeCl ctx.prog.tags m' ctx.iw)
    (hback' : ∃ b : Int, readIntField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "back" = some b ∧
      -1 ≤ b ∧ b ≤ 256) :
    InflateStateInv ctx.prog.tags ctx.gEnv m' (.ptr ctx.sb ctx.soff) ctx.iw := by
  rcases h with ⟨_, hdisj, hs_st, hs_za, hs_zf, hs_op, hstrm0, _, hlast, hwrap, hreqw,
    hhd, hfl, hdm, hck, htot, hhead, hwin, hsc, _, _, _⟩
  have Pn : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      LnKeepB fd.off →
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld := by
    intro fld fd hf hd; unfold readNatField?; rw [hkeep fld hf hd]
  have Pi : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      LnKeepB fd.off →
      readIntField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readIntField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld := by
    intro fld fd hf hd; unfold readIntField?; rw [hkeep fld hf hd]
  have hk : ∀ {fd : FieldDesc}, (fd.off < 8 ∨ (12 ≤ fd.off ∧ fd.off < 120) ∨ fd.off = 8312 ∨ 8320 ≤ fd.off) →
      LnKeepB fd.off := fun h => h
  obtain ⟨bk', hb1, hb2, hb3⟩ := hback'
  refine ⟨hst', hdisj, ?_, ?_, ?_, ?_, ?_, ⟨mv, hmode', by omega, hmv.2, fun h16 => absurd h16 (by omega)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hnext', hcodes', hmodes'⟩
  · rw [hstrm "state" (by simp)]; exact hs_st
  · rw [hstrm "zalloc" (by simp)]; exact hs_za
  · rw [hstrm "zfree" (by simp)]; exact hs_zf
  · obtain ⟨op, h1, h2⟩ := hs_op
    exact ⟨op, by rw [hstrm "opaque" (by simp)]; exact h1, h2⟩
  · rw [hkeep "strm" (by zlib_schema_field_tac) (hk (by decide))]; exact hstrm0
  · rw [Pi "last" (by zlib_schema_field_tac) (hk (by decide))]; exact hlast
  · rw [Pi "wrap" (by zlib_schema_field_tac) (hk (by decide))]; exact hwrap
  · rw [Pi "reqwrap" (by zlib_schema_field_tac) (hk (by decide))]; exact hreqw
  · rw [Pi "havedict" (by zlib_schema_field_tac) (hk (by decide))]; exact hhd
  · rw [Pi "flags" (by zlib_schema_field_tac) (hk (by decide))]; exact hfl
  · rw [Pn "dmax" (by zlib_schema_field_tac) (hk (by decide))]; exact hdm
  · rw [Pn "check" (by zlib_schema_field_tac) (hk (by decide))]; exact hck
  · rw [Pn "total" (by zlib_schema_field_tac) (hk (by decide))]; exact htot
  · rw [hkeep "head" (by zlib_schema_field_tac) (hk (by decide))]; exact hhead
  · rcases hwin with ⟨rb, wb, ws, wh, wn, wr, rwr, md,
      hrb, hwb, hws, hwh, hwn, hwr, hrwr, _, hrb_b, hwb_b, hrw_b, hw_b, _, hmatch⟩
    refine ⟨rb, wb, ws, wh, wn, wr, rwr, mv,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmode', hrb_b, hwb_b, hrw_b, hw_b, fun hr => hwb8 hr wb hwb, ?_⟩
    · rw [Pn "reqbits" (by zlib_schema_field_tac) (hk (by decide))]; exact hrb
    · rw [Pn "wbits" (by zlib_schema_field_tac) (hk (by decide))]; exact hwb
    · rw [Pn "wsize" (by zlib_schema_field_tac) (hk (by decide))]; exact hws
    · rw [Pn "whave" (by zlib_schema_field_tac) (hk (by decide))]; exact hwh
    · rw [Pn "wnext" (by zlib_schema_field_tac) (hk (by decide))]; exact hwn
    · rw [Pi "wrap" (by zlib_schema_field_tac) (hk (by decide))]; exact hwr
    · rw [Pi "reqwrap" (by zlib_schema_field_tac) (hk (by decide))]; exact hrwr
    · cases hw_eq : ctx.iw.win? with
      | none =>
        rw [hw_eq] at hmatch
        obtain ⟨h1, h2⟩ := hmatch
        exact ⟨by rw [hkeep "window" (by zlib_schema_field_tac) (hk (by decide))]; exact h1, h2⟩
      | some winb =>
        rw [hw_eq] at hmatch
        rcases hmatch with ⟨h1, h2, hwf, wblk, hmb, rest⟩
        exact ⟨h1, h2, by rw [hkeep "window" (by zlib_schema_field_tac) (hk (by decide))]; exact hwf,
          wblk, (hwinb winb hw_eq) ▸ hmb, rest⟩
  · rcases hsc with ⟨ho, bi, le, off, ex, _, _, _, _, _, _, sn, _, ws,
      h1, h2, h2b, h3, h4, h5, _, _, _, _, _, _, h12, h12b, _, _, _, h14⟩
    obtain ⟨lb, db, nc, nl, nd, hv, g1, g2, g3, g4, g5, g6⟩ := hsc'
    exact ⟨ho, bi, le, off, ex, lb, db, nc, nl, nd, hv, sn, bk', ws,
      by rw [Pn "hold" (by zlib_schema_field_tac) (hk (by decide))]; exact h1,
      by rw [Pn "bits" (by zlib_schema_field_tac) (hk (by decide))]; exact h2, h2b,
      by rw [Pn "length" (by zlib_schema_field_tac) (hk (by decide))]; exact h3,
      by rw [Pn "offset" (by zlib_schema_field_tac) (hk (by decide))]; exact h4,
      by rw [Pn "extra" (by zlib_schema_field_tac) (hk (by decide))]; exact h5,
      g1, g2, g3, g4, g5, g6,
      by rw [Pi "sane" (by zlib_schema_field_tac) (hk (by decide))]; exact h12, h12b,
      hb1, hb2, hb3,
      by rw [Pn "was" (by zlib_schema_field_tac) (hk (by decide))]; exact h14⟩


/-- Fields kept by the decode-mode stores (all but `mode`, `[108, 8312)`, `back`, `was`). -/
def LnKeepD (off : Nat) : Prop := off < 8 ∨ (12 ≤ off ∧ off < 108) ∨ off = 8312 ∨ 8324 ≤ off

/-- `lnInv_rebuild_back` for the decode-mode stores (`length`, `offset`, `extra`, `back`, `was`,
`mode`, the code tables): their new reads and the new mode clause are supplied. -/
theorem lnInv_rebuild_dec {ctx : IfCtx} {m m' : Mem}
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) ctx.iw)
    (hst' : HeapRwBlock m' ctx.iw.stBid 8328 8)
    (hstrm : ∀ f ∈ (["state", "zalloc", "zfree", "opaque"] : List String),
      readField? ctx.prog.tags m' (.ptr ctx.sb ctx.soff) "z_stream_s" f =
        readField? ctx.prog.tags m (.ptr ctx.sb ctx.soff) "z_stream_s" f)
    (hkeep : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      LnKeepD fd.off →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld)
    (hwinb : ∀ wb, ctx.iw.win? = some wb → m'.blocks wb = m.blocks wb)
    {mv : Nat}
    (hmode' : readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some mv)
    (hmv : 16181 ≤ mv ∧ mv ≤ 16211)
    (hwb8 : 16181 ≤ mv ∧ mv ≤ 16208 → ∀ w,
      readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "wbits" = some w → 8 ≤ w)
    (hsc' : ∃ lb db nc nl nd hv : Nat,
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "lenbits" = some lb ∧
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "distbits" = some db ∧
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "ncode" = some nc ∧
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "nlen" = some nl ∧
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "ndist" = some nd ∧
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "have" = some hv)
    (hnext' : ∃ nextIdx : Nat, nextIdx ≤ 1732 ∧
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "next" =
        some (.ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * nextIdx))))
    (hcodes' : TlCodesCl ctx.prog.tags ctx.gEnv m' ctx.iw)
    (hmodes' : TlModeCl ctx.prog.tags m' ctx.iw)
    (hback' : ∃ b : Int, readIntField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "back" = some b ∧
      -1 ≤ b ∧ b ≤ 256)
    (hdec' : ∃ len off ex was : Nat,
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "length" = some len ∧
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "offset" = some off ∧
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "extra" = some ex ∧
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "was" = some was) :
    InflateStateInv ctx.prog.tags ctx.gEnv m' (.ptr ctx.sb ctx.soff) ctx.iw := by
  rcases h with ⟨_, hdisj, hs_st, hs_za, hs_zf, hs_op, hstrm0, _, hlast, hwrap, hreqw,
    hhd, hfl, hdm, hck, htot, hhead, hwin, hsc, _, _, _⟩
  have Pn : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      LnKeepD fd.off →
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld := by
    intro fld fd hf hd; unfold readNatField?; rw [hkeep fld hf hd]
  have Pi : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      LnKeepD fd.off →
      readIntField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readIntField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld := by
    intro fld fd hf hd; unfold readIntField?; rw [hkeep fld hf hd]
  have hk : ∀ {fd : FieldDesc}, (fd.off < 8 ∨ (12 ≤ fd.off ∧ fd.off < 108) ∨ fd.off = 8312 ∨ 8324 ≤ fd.off) →
      LnKeepD fd.off := fun h => h
  obtain ⟨len', off', ex', was', hrl', hro', hre', hrw'⟩ := hdec'
  obtain ⟨bk', hb1, hb2, hb3⟩ := hback'
  refine ⟨hst', hdisj, ?_, ?_, ?_, ?_, ?_, ⟨mv, hmode', by omega, hmv.2, fun h16 => absurd h16 (by omega)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hnext', hcodes', hmodes'⟩
  · rw [hstrm "state" (by simp)]; exact hs_st
  · rw [hstrm "zalloc" (by simp)]; exact hs_za
  · rw [hstrm "zfree" (by simp)]; exact hs_zf
  · obtain ⟨op, h1, h2⟩ := hs_op
    exact ⟨op, by rw [hstrm "opaque" (by simp)]; exact h1, h2⟩
  · rw [hkeep "strm" (by zlib_schema_field_tac) (hk (by decide))]; exact hstrm0
  · rw [Pi "last" (by zlib_schema_field_tac) (hk (by decide))]; exact hlast
  · rw [Pi "wrap" (by zlib_schema_field_tac) (hk (by decide))]; exact hwrap
  · rw [Pi "reqwrap" (by zlib_schema_field_tac) (hk (by decide))]; exact hreqw
  · rw [Pi "havedict" (by zlib_schema_field_tac) (hk (by decide))]; exact hhd
  · rw [Pi "flags" (by zlib_schema_field_tac) (hk (by decide))]; exact hfl
  · rw [Pn "dmax" (by zlib_schema_field_tac) (hk (by decide))]; exact hdm
  · rw [Pn "check" (by zlib_schema_field_tac) (hk (by decide))]; exact hck
  · rw [Pn "total" (by zlib_schema_field_tac) (hk (by decide))]; exact htot
  · rw [hkeep "head" (by zlib_schema_field_tac) (hk (by decide))]; exact hhead
  · rcases hwin with ⟨rb, wb, ws, wh, wn, wr, rwr, md,
      hrb, hwb, hws, hwh, hwn, hwr, hrwr, _, hrb_b, hwb_b, hrw_b, hw_b, _, hmatch⟩
    refine ⟨rb, wb, ws, wh, wn, wr, rwr, mv,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmode', hrb_b, hwb_b, hrw_b, hw_b, fun hr => hwb8 hr wb hwb, ?_⟩
    · rw [Pn "reqbits" (by zlib_schema_field_tac) (hk (by decide))]; exact hrb
    · rw [Pn "wbits" (by zlib_schema_field_tac) (hk (by decide))]; exact hwb
    · rw [Pn "wsize" (by zlib_schema_field_tac) (hk (by decide))]; exact hws
    · rw [Pn "whave" (by zlib_schema_field_tac) (hk (by decide))]; exact hwh
    · rw [Pn "wnext" (by zlib_schema_field_tac) (hk (by decide))]; exact hwn
    · rw [Pi "wrap" (by zlib_schema_field_tac) (hk (by decide))]; exact hwr
    · rw [Pi "reqwrap" (by zlib_schema_field_tac) (hk (by decide))]; exact hrwr
    · cases hw_eq : ctx.iw.win? with
      | none =>
        rw [hw_eq] at hmatch
        obtain ⟨h1, h2⟩ := hmatch
        exact ⟨by rw [hkeep "window" (by zlib_schema_field_tac) (hk (by decide))]; exact h1, h2⟩
      | some winb =>
        rw [hw_eq] at hmatch
        rcases hmatch with ⟨h1, h2, hwf, wblk, hmb, rest⟩
        exact ⟨h1, h2, by rw [hkeep "window" (by zlib_schema_field_tac) (hk (by decide))]; exact hwf,
          wblk, (hwinb winb hw_eq) ▸ hmb, rest⟩
  · rcases hsc with ⟨ho, bi, _, _, _, _, _, _, _, _, _, sn, _, _,
      h1, h2, h2b, _, _, _, _, _, _, _, _, _, h12, h12b, _, _, _, _⟩
    obtain ⟨lb, db, nc, nl, nd, hv, g1, g2, g3, g4, g5, g6⟩ := hsc'
    exact ⟨ho, bi, len', off', ex', lb, db, nc, nl, nd, hv, sn, bk', was',
      by rw [Pn "hold" (by zlib_schema_field_tac) (hk (by decide))]; exact h1,
      by rw [Pn "bits" (by zlib_schema_field_tac) (hk (by decide))]; exact h2, h2b,
      hrl', hro', hre',
      g1, g2, g3, g4, g5, g6,
      by rw [Pi "sane" (by zlib_schema_field_tac) (hk (by decide))]; exact h12, h12b,
      hb1, hb2, hb3,
      hrw'⟩


end Zlib.Proof.InflateMain.Len
