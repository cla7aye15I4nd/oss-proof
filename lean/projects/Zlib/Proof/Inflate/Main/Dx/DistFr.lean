import Zlib.Proof.Inflate.Main.Dx.Bad

/-!
# `Zlib.Proof.InflateMainDxDistFr` — code-table frame for `case DIST:` (the `here` / `last` cells
and `strm->msg` may change): `DxTabSafe`, `DxFrT`, `dx_tabsT`.
-/

namespace Zlib.Proof.InflateMain.Dx

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl

set_option maxRecDepth 200000

/-- Where a code table may live: inside `state->codes` (below `sane`), or in a block that is none
of the state block, the `here` / `last` cells and the stream block. -/
def DxTabSafe (ctx : IfCtx) (p : Val) (c : Nat) : Prop :=
  (∀ off, p = .ptr ctx.iw.stBid off → 1384 ≤ off.toInt ∧ off.toInt + 4 * c ≤ 8312) ∧
  (∀ b off, p = .ptr b off → b ≠ ctx.iw.stBid → b ≠ ctx.hereBid ∧ b ≠ ctx.lastBid ∧ b ≠ ctx.sb ∧
    (0 < ctx.availOut0 → PtrBlock ctx.nextOut0 ≠ some b))

def DxFrT (ctx : IfCtx) (m m' : Mem) : Prop :=
  ∀ (p : Val) (r c : Nat) (d : Bool), DxTabSafe ctx p c →
    CodeTableValid ctx.prog.tags m p r c d → CodeTableValid ctx.prog.tags m' p r c d

theorem DxFrT.refl (ctx : IfCtx) (m : Mem) : DxFrT ctx m m := fun _ _ _ _ _ h => h

theorem DxFrT.trans {ctx : IfCtx} {m1 m2 m3 : Mem} (h1 : DxFrT ctx m1 m2) (h2 : DxFrT ctx m2 m3) :
    DxFrT ctx m1 m3 := fun p r c d hs h => h2 p r c d hs (h1 p r c d hs h)

theorem DxFrT.of_eq {ctx : IfCtx} {m m' : Mem} (h : m' = m) : DxFrT ctx m m' := by
  subst h; exact DxFrT.refl ctx _

theorem dx_st_ne_here (ctx : IfCtx) : ctx.iw.stBid ≠ ctx.hereBid := by
  intro he
  obtain ⟨_, hstb0, _⟩ := ctx.hinv0.1
  have := ctx.hstk_abs.1
  rw [← he, hstb0] at this; cases this

theorem dx_st_ne_last (ctx : IfCtx) : ctx.iw.stBid ≠ ctx.lastBid := by
  intro he
  obtain ⟨_, hstb0, _⟩ := ctx.hinv0.1
  have := ctx.hstk_abs.2.1
  rw [← he, hstb0] at this; cases this

theorem DxFrT.of_blocks {ctx : IfCtx} {m m' : Mem}
    (h : ∀ b, b ≠ ctx.hereBid → b ≠ ctx.lastBid → b ≠ ctx.sb → m'.blocks b = m.blocks b) :
    DxFrT ctx m m' := by
  intro p r c d hs hct
  rcases hct with ⟨h1, h2, h3, h4, b, off, blk, rfl, hb, hin, hal, hsl⟩
  have hne : b ≠ ctx.hereBid ∧ b ≠ ctx.lastBid ∧ b ≠ ctx.sb := by
    by_cases hbs : b = ctx.iw.stBid
    · subst hbs; exact ⟨dx_st_ne_here ctx, dx_st_ne_last ctx, fun e => ctx.sb_ne_st e.symm⟩
    · exact ⟨(hs.2 b off rfl hbs).1, (hs.2 b off rfl hbs).2.1, (hs.2 b off rfl hbs).2.2.1⟩
  exact CodeTableValid.congr_block rfl (h b hne.1 hne.2.1 hne.2.2) ⟨h1, h2, h3, h4, b, off, blk, rfl, hb, hin, hal, hsl⟩

/-- A write into the output block keeps every safely placed table. -/
theorem DxFrT.of_out {ctx : IfCtx} {m m' : Mem} {ob : BlockId} {lo hi : Nat}
    (hmut : MemMutRange m m' ob lo hi) (hpos : 0 < ctx.availOut0)
    (hpb : PtrBlock ctx.nextOut0 = some ob) : DxFrT ctx m m' := by
  intro p r c d hs hct
  rcases hct with ⟨h1, h2, h3, h4, b, off, blk, rfl, hb, hin, hal, hsl⟩
  have hne : b ≠ ob := by
    by_cases hbs : b = ctx.iw.stBid
    · subst hbs
      exact fun h => (ctx.out_foreign hpos ctx.iw.stBid (by rw [h]; exact hpb)).1 ctx.st_mem_owned
    · exact fun h => (hs.2 b off rfl hbs).2.2.2 hpos (by rw [h]; exact hpb)
  exact CodeTableValid.congr_block rfl (hmut.2.1 b hne) ⟨h1, h2, h3, h4, b, off, blk, rfl, hb, hin, hal, hsl⟩

theorem DxFrT.of_mut_st {ctx : IfCtx} {m m' : Mem} {lo hi : Nat}
    (hmut : MemMutRange m m' ctx.iw.stBid lo hi) (hr : hi ≤ 1384 ∨ 8312 ≤ lo) : DxFrT ctx m m' :=
  fun p r c d hs h => dx_ctv_of_mut hmut (fun off hp => by have := hs.1 off hp; omega) h

theorem DxFrT.of_bad {ctx : IfCtx} {m m' : Mem}
    (htb : ∀ (p : Val) (r c : Nat) (d : Bool), (∀ off, p = .ptr ctx.iw.stBid off → 12 ≤ off.toInt) →
        (∀ off, p ≠ .ptr ctx.sb off) →
        CodeTableValid ctx.prog.tags m p r c d → CodeTableValid ctx.prog.tags m' p r c d) :
    DxFrT ctx m m' := by
  intro p r c d hs h
  refine htb p r c d (fun off hp => by have := hs.1 off hp; omega) (fun off hp => ?_) h
  have := hs.2 ctx.sb off hp (fun e => ctx.sb_ne_st e)
  exact this.2.2.1 rfl

theorem dx_glob_safe {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hc : IfCore ctx rv sf sv s) {b : BlockId} {blk : Block} (hb : s.mem.blocks b = some blk)
    (hk : blk.kind = .global) (hp : blk.perm = .ro) :
    b ≠ ctx.hereBid ∧ b ≠ ctx.lastBid ∧ b ≠ ctx.sb ∧
      (0 < ctx.availOut0 → PtrBlock ctx.nextOut0 ≠ some b) := by
  obtain ⟨_, ⟨⟨hblk, hhb, _, _, _, hkind, _⟩, _⟩, ⟨⟨lblk, hlb, _, _, _, lkind, _⟩, _⟩⟩ := hc.stk_at
  obtain ⟨sblk, hsb, hsp, _⟩ := hc.strm_bounds
  refine ⟨fun he => ?_, fun he => ?_, fun he => ?_, fun hA hpb => ?_⟩
  · subst he; rw [hhb] at hb; cases hb; rw [hkind] at hk; cases hk
  · subst he; rw [hlb] at hb; cases hb; rw [lkind] at hk; cases hk
  · subst he; rw [hsb] at hb; cases hb; rw [hsp] at hp; cases hp
  · rcases hc.out_buf.2.2.1 with h0 | ⟨ob, oo, oblk, hpo, hob, hperm, _⟩
    · omega
    · rw [hpo] at hpb
      simp only [PtrBlock, Option.some.injEq] at hpb
      subst hpb
      rw [hob] at hb; cases hb; rw [hperm] at hp; cases hp

/-- The `htabL` / `htabD` inputs of `dxInvStep` across a `DxFrT` step. -/
theorem dx_tabsT {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {m' : Mem}
    (_hg50 : DxG50 ctx) (hc : IfCore ctx rv sf sv s)
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw) (hfr : DxFrT ctx s.mem m') :
    (∀ (p : Val) (r c : Nat),
      readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "lencode" = some p →
      CodeTableValid ctx.prog.tags s.mem p r c false → CodeTableValid ctx.prog.tags m' p r c false) ∧
    (∀ (p : Val) (r c : Nat),
      readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "distcode" = some p →
      CodeTableValid ctx.prog.tags s.mem p r c true →
      (∀ doff : Nat, doff ≤ 1732 → p = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * doff)) → doff + c ≤ 1732) →
      CodeTableValid ctx.prog.tags m' p r c true) := by
  have hinv0 := hinv
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcodes, _⟩
  rcases hcodes with ⟨lc, dc, hlc, hdc, hcds⟩
  refine ⟨fun p r c hp hct => ?_, fun p r c hp hct hlay => ?_⟩
  · rw [hlc] at hp; cases hp
    have hc4 := hct.2.2.2.1
    rcases hcds with ⟨rfl, _⟩ | ⟨b_lf, blk_lf, _, _, _, hm_lf, hk_lf, hp_lf, rfl, _⟩
    · refine hfr _ r c false ⟨fun off hoff => ?_, fun b off hoff hne => ?_⟩ hct
      · cases hoff; exact ⟨by decide, by
          show ((1384 : Int64).toInt) + 4 * c ≤ 8312
          have : (1384 : Int64).toInt = 1384 := by decide
          rw [this]; omega⟩
      · cases hoff; exact absurd rfl hne
    · refine hfr _ r c false ⟨fun off hoff => ?_, fun b off hoff _ => ?_⟩ hct
      · cases hoff; exact absurd rfl (dx_glob_ne_st hinv0 hm_lf hk_lf)
      · cases hoff; exact dx_glob_safe hc hm_lf hk_lf hp_lf
  · rw [hdc] at hp; cases hp
    rcases hcds with ⟨_, doff, rfl, hdoff⟩ | ⟨_, _, b_df, blk_df, _, _, _, _, _, _, hm_df, hk_df, hp_df, rfl⟩
    · have hle := hlay doff hdoff rfl
      refine hfr _ r c true ⟨fun off hoff => ?_, fun b off hoff hne => ?_⟩ hct
      · cases hoff
        have h1 : (Int64.ofNat (1384 + 4 * doff)).toInt = ((1384 + 4 * doff : Nat) : Int) :=
          int64_ofNat_toInt (by omega)
        rw [h1]; omega
      · cases hoff; exact absurd rfl hne
    · refine hfr _ r c true ⟨fun off hoff => ?_, fun b off hoff _ => ?_⟩ hct
      · cases hoff; exact absurd rfl (dx_glob_ne_st hinv0 hm_df hk_df)
      · cases hoff; exact dx_glob_safe hc hm_df hk_df hp_df

end Zlib.Proof.InflateMain.Dx
