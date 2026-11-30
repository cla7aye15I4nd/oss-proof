import Zlib.Proof.Inflate.Main.Tbl.Pre

/-!
# `Zlib.Proof.InflateMainTblPost` — reading the frozen `inflate_table(CODES, ...)` post

* `tl_split`: a range-local effect inside the state block is "state-block write, then read-only
  extension" (`MemMutRange` + `ROExt`), plus the coarse `LocalEffect` form for `IfCore.step_st_local`.
* `tl_rd_eff`: state reads outside the effect's ranges are unchanged.
* `TlG40` (gap G40, named callee clause): on success of `inflate_table(CODES, ...)` with the stored
  root `7` and `lens[0..18] ≤ 7`, the new root `L ≤ 7`, `used ≤ 128`, `next = codes + used`, and the
  `CODES` table is valid.  The frozen `InflateTablePost` gives `root' ≤ root0` and
  `used ≤ 128` only under `root0 ≤ 7`, but its `root0` is tied to memory only through
  `BitVec.ofNat 32 root0`, so `root0 ≤ 7` is not derivable (fix: add `root0 ≤ 15` to
  `InflateTablePost`'s success data, as `InflateTablePre` has).
* `tl_codes_facts`: `TlCodesCallFacts` from `TlG40`.
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

set_option maxRecDepth 200000

theorem tl_split {m m' : Mem} {os : OSState} {st : BlockId} {ranges : List (BlockId × Nat × Nat)}
    {lo hi : Nat}
    (heff : LocalEffect m m' os os ranges (fun _ => False) (fun _ => False) (fun _ => False))
    (hst : ∀ r ∈ ranges, r.1 = st) (hrng : ∀ r ∈ ranges, lo ≤ r.2.1 ∧ r.2.2 ≤ hi)
    (hsome : (m.blocks st).isSome = true) :
    (∃ m3, MemMutRange m m3 st lo hi ∧ ROExt m3 m' ∧ m'.blocks st = m3.blocks st) ∧
    LocalEffect m m' os os [] (fun b => b = st) (fun _ => False) (fun _ => False) := by
  obtain ⟨hnb, _, hun, hmut, _, hnew⟩ := heff
  have hlt : st < m.nextBlock := by
    rcases Option.isSome_iff_exists.mp hsome with ⟨blk, hb⟩; exact mem_lt_nextBlock hb
  have hnt : ∀ b, b ≠ st → ¬ TouchesBlock ranges b := fun b hb ⟨r, hr, hrb⟩ =>
    hb (hrb ▸ (hst r hr).symm ▸ rfl)
  have hstpart : ∀ blk, m.blocks st = some blk → ∃ blk', m'.blocks st = some blk' ∧
      BlockMetaEq blk blk' ∧ ∀ i, (i < lo ∨ hi ≤ i) → blk'.bytes i = blk.bytes i := by
    intro blk hb
    by_cases ht : TouchesBlock ranges st
    · obtain ⟨blk', h1, hmeta, hbytes⟩ := hmut st blk hb (Or.inl ht) id
      refine ⟨blk', h1, hmeta, fun i hi' => hbytes id i ?_⟩
      rintro ⟨r, hr, _, h1, h2⟩
      have := hrng r hr; omega
    · have := hun st (by rw [hb]; rfl) ht id id
      exact ⟨blk, this.trans hb, BlockMetaEq.refl _, fun _ _ => rfl⟩
  have hother : ∀ b, b ≠ st → b < m.nextBlock → m'.blocks b = m.blocks b := by
    intro b hb hbl
    cases hmb : m.blocks b with
    | none =>
      cases hm'b : m'.blocks b with
      | none => rfl
      | some blk => exact absurd hbl (Nat.not_lt.mpr (hnew b blk hmb hm'b).1)
    | some blk => rw [hun b (by rw [hmb]; rfl) (hnt b hb) id id, hmb]
  refine ⟨⟨⟨fun b => if b = st then m'.blocks b else m.blocks b, m.nextBlock, fun b hb => ?_⟩,
    ⟨Nat.le_refl _, fun x hx => by simp [hx], fun blk hb => ?_⟩, ⟨hnb, fun b hb => ?_, fun b blk hb h => ?_⟩,
    by simp⟩, ⟨hnb, rfl, fun b hs _ hnm _ => hun b hs (hnt b hnm) id id, fun b blk hb hor _ => ?_,
      fun b h => h.elim, hnew⟩⟩
  · have hne : b ≠ st := fun h => by subst h; exact absurd hlt (Nat.not_lt.mpr hb)
    simp only [hne, ↓reduceIte]; exact m.fresh b hb
  · simpa using hstpart blk hb
  · by_cases hbs : b = st
    · subst hbs; simp
    · simp only [hbs, ↓reduceIte]; exact hother b hbs hb
  · have hne : b ≠ st := fun h => by subst h; exact absurd hlt (Nat.not_lt.mpr hb)
    have hmb : m.blocks b = none := m.fresh b hb
    rcases (hnew b blk hmb h).2.2 with h' | ⟨h', _⟩
    · exact h'
    · exact h'.elim
  · rcases hor with ⟨r, hr, _⟩ | hb'
    · cases hr
    · subst hb'
      obtain ⟨blk', h1, hmeta, _⟩ := hstpart blk hb
      exact ⟨blk', h1, hmeta, fun h => absurd rfl h⟩

theorem tl_rd_eff {tags : TypeEnv} {m m' : Mem} {os : OSState} {st : BlockId}
    {ranges : List (BlockId × Nat × Nat)} {stblk : Block}
    (heff : LocalEffect m m' os os ranges (fun _ => False) (fun _ => False) (fun _ => False))
    (hstb : m.blocks st = some stblk) (hsz : 8328 ≤ stblk.size)
    (o n : Nat) (ty : CTy) (hn : sizeofTy tags ty = n) (hb : o + n ≤ 8328)
    (hdis : ∀ r ∈ ranges, r.2.2 ≤ o ∨ o + n ≤ r.2.1) :
    Sem.readVal tags m' st (Int64.ofNat o) ty = Sem.readVal tags m st (Int64.ofNat o) ty := by
  have hlim : 8328 < ptrDiffLimit := by rw [ptrDiffLimit_val]; decide
  have ho : (Int64.ofNat o).toInt = (o : Int) := int64_ofNat_toInt (by omega)
  have hon : (Int64.ofNat o).toInt.toNat = o := by rw [ho]; rfl
  by_cases ht : TouchesBlock ranges st
  · obtain ⟨blk', hb', hmeta, hbytes⟩ := heff.2.2.2.1 _ _ hstb (Or.inl ht) id
    refine Zlib.Proof.Infback.ib_readVal_eq_of_bytes hstb hb' hmeta (by rw [ho]; omega)
      (by rw [hon, hn]; omega) ?_
    intro i hi1 hi2
    rw [hon, hn] at *
    refine hbytes id i ?_
    rintro ⟨r, hr, _, h1, h2⟩
    rcases hdis r hr with h | h <;> omega
  · exact readVal_eq_of_blocks_eq tags (heff.2.2.1 st (by rw [hstb]; rfl) ht id id) _ _

/-- Gap G40 (named callee clause, see the module doc). -/
def TlG40 (ctx : IfCtx) : Prop :=
  ∀ m os rv' m' os' (r : BitVec 32),
    FrozenInflateTablePost ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os (tlCodesArgs ctx) rv' m' os' →
    rv' = .int .i32 r → r.toInt = 0 →
    Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 160) huffCodeCTy.ptr =
      some (.ptr ctx.iw.stBid (Int64.ofNat 1384)) →
    Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 136) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 7)) →
    (∀ i < 19, ∃ v : BitVec 16,
      Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat (168 + 2 * i)) (.int .u16) =
        some (.int .u16 v) ∧ v.toNat ≤ 7) →
    ∃ L used : Nat, L ≤ 7 ∧ used ≤ 128 ∧
      Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 136) (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 L)) ∧
      Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 160) huffCodeCTy.ptr =
        some (.ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * used))) ∧
      CodeTableValid ctx.prog.tags m' (.ptr ctx.iw.stBid 1384) L used false

end Zlib.Proof.InflateMain.Tbl
