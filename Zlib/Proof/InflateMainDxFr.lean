import Zlib.Proof.InflateMainDxStore

/-!
# `Zlib.Proof.InflateMainDxFr` — frame of the decode-mode state stores, code tables, gap G50

* `DxFr m m'`: blocks other than the state block unchanged, and every code table lying in
  `state[1384, 8312)` (or outside the state block) survives;
* `DxG50`: **gap G50** — `InflateStateInv`'s code-table clause does not bound the end of the
  distance table built in `state->codes` (`distcode = codes + doff`, `dcount ≤ 1732`, so the
  table may reach past `sane` / `back` / `was` at 8312..8324); `inflate_table` keeps
  `doff + dcount ≤ ENOUGH = 1444`.  Needed to keep `CodeTableValid distcode` across the stores to
  `back` / `was`.
-/

namespace Zlib.Proof.InflateMain.Dx

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl

set_option maxRecDepth 200000

def DxFr (ctx : IfCtx) (m m' : Mem) : Prop :=
  (∀ b, b ≠ ctx.iw.stBid → m'.blocks b = m.blocks b) ∧
  (∀ (p : Val) (r c : Nat) (d : Bool),
    (∀ off, p = .ptr ctx.iw.stBid off → 1384 ≤ off.toInt ∧ off.toInt + 4 * c ≤ 8312) →
    CodeTableValid ctx.prog.tags m p r c d → CodeTableValid ctx.prog.tags m' p r c d)

theorem DxFr.refl (ctx : IfCtx) (m : Mem) : DxFr ctx m m := ⟨fun _ _ => rfl, fun _ _ _ _ _ h => h⟩

theorem DxFr.trans {ctx : IfCtx} {m1 m2 m3 : Mem} (h1 : DxFr ctx m1 m2) (h2 : DxFr ctx m2 m3) :
    DxFr ctx m1 m3 :=
  ⟨fun b hb => (h2.1 b hb).trans (h1.1 b hb), fun p r c d hs h => h2.2 p r c d hs (h1.2 p r c d hs h)⟩

theorem DxFr.of_eq {ctx : IfCtx} {m m' : Mem} (h : m' = m) : DxFr ctx m m' := by
  subst h; exact DxFr.refl ctx _

theorem DxFr.of_mut {ctx : IfCtx} {m m' : Mem} {lo hi : Nat}
    (hmut : MemMutRange m m' ctx.iw.stBid lo hi) (hr : hi ≤ 1384 ∨ 8312 ≤ lo) : DxFr ctx m m' :=
  ⟨fun b hb => hmut.2.1 b hb, fun p r c d hs h => dx_ctv_of_mut hmut (fun off hp => by
    have := hs off hp; omega) h⟩

/-- **Gap G50** (see the module doc). -/
def DxG50 (ctx : IfCtx) : Prop :=
  ∀ (m : Mem) (doff r c : Nat), InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw →
    readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "distcode" =
      some (.ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * doff))) →
    CodeTableValid ctx.prog.tags m (.ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * doff))) r c true →
    ∃ c', CodeTableValid ctx.prog.tags m (.ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * doff))) r c' true ∧
      doff + c' ≤ 1732

theorem dx_glob_ne_st {ctx : IfCtx} {m : Mem} {b : BlockId} {blk : Block}
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw)
    (hb : m.blocks b = some blk) (hk : blk.kind = .global) : b ≠ ctx.iw.stBid := by
  obtain ⟨⟨stblk, hstb, hstk, _⟩, _⟩ := hinv
  intro he; subst he; rw [hstb] at hb; cases hb; rw [hstk] at hk; cases hk

/-- The `htabL` / `htabD` inputs of `dxInvStep` from a `DxFr` step. -/
theorem dx_tabs {ctx : IfCtx} {m m' : Mem} (hg50 : DxG50 ctx)
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw) (hfr : DxFr ctx m m') :
    (∀ (p : Val) (r c : Nat),
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "lencode" = some p →
      CodeTableValid ctx.prog.tags m p r c false → CodeTableValid ctx.prog.tags m' p r c false) ∧
    (∀ (p : Val) (r c : Nat),
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "distcode" = some p →
      CodeTableValid ctx.prog.tags m p r c true → ∃ c', CodeTableValid ctx.prog.tags m' p r c' true) := by
  have hinv0 := hinv
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcodes, _⟩
  rcases hcodes with ⟨lc, dc, hlc, hdc, hcds⟩
  refine ⟨fun p r c hp hct => ?_, fun p r c hp hct => ?_⟩
  · rw [hlc] at hp; cases hp
    refine hfr.2 _ r c false (fun off hoff => ?_) hct
    have hc4 := hct.2.2.2.1
    rcases hcds with ⟨rfl, _⟩ | ⟨b_lf, blk_lf, _, _, _, hm_lf, hk_lf, _, rfl, _⟩
    · cases hoff; exact ⟨by decide, by
        show ((1384 : Int64).toInt) + 4 * c ≤ 8312
        have : (1384 : Int64).toInt = 1384 := by decide
        rw [this]; omega⟩
    · cases hoff; exact absurd rfl (dx_glob_ne_st hinv0 hm_lf hk_lf)
  · rw [hdc] at hp; cases hp
    rcases hcds with ⟨_, doff, rfl, hdoff⟩ | ⟨_, _, b_df, blk_df, _, _, _, _, _, _, hm_df, hk_df, _, rfl⟩
    · obtain ⟨c', hct', hle⟩ := hg50 m doff r c hinv0 hdc hct
      refine ⟨c', hfr.2 _ r c' true (fun off hoff => ?_) hct'⟩
      cases hoff
      have h1 : (Int64.ofNat (1384 + 4 * doff)).toInt = ((1384 + 4 * doff : Nat) : Int) :=
        int64_ofNat_toInt (by omega)
      rw [h1]; omega
    · exact ⟨c, hfr.2 _ r c true (fun off hoff => by cases hoff; exact absurd rfl (dx_glob_ne_st hinv0 hm_df hk_df)) hct⟩

end Zlib.Proof.InflateMain.Dx
