import Zlib.Proof.Inflate.Main.Len.FastD

/-!
# `Zlib.Proof.InflateMainLenFastE` — splitting `inflate_fast`'s `LocalEffect`

`ln_split3`: a `LocalEffect` whose ranges lie in three distinct existing blocks factors as three
`MemMutRange` steps followed by an `ROExt` (new read-only globals only).
`ln_rd_eff_b`: a read in block `b` disjoint from `b`'s ranges is unchanged.
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl

set_option maxRecDepth 200000

theorem ln_blk_part {m m' : Mem} {os : OSState} {ranges : List (BlockId × Nat × Nat)} {b : BlockId}
    {lo hi : Nat}
    (heff : LocalEffect m m' os os ranges (fun _ => False) (fun _ => False) (fun _ => False))
    (hr : ∀ r ∈ ranges, r.1 = b → lo ≤ r.2.1 ∧ r.2.2 ≤ hi) :
    ∀ blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧
      BlockMetaEq blk blk' ∧ ∀ i, (i < lo ∨ hi ≤ i) → blk'.bytes i = blk.bytes i := by
  obtain ⟨_, _, hun, hmut, _, _⟩ := heff
  intro blk hb
  by_cases ht : TouchesBlock ranges b
  · obtain ⟨blk', h1, hmeta, hbytes⟩ := hmut b blk hb (Or.inl ht) id
    refine ⟨blk', h1, hmeta, fun i hi' => hbytes id i ?_⟩
    rintro ⟨r, hr', hrb, h1, h2⟩
    have := hr r hr' hrb; omega
  · have := hun b (by rw [hb]; rfl) ht id id
    exact ⟨blk, this.trans hb, BlockMetaEq.refl _, fun _ _ => rfl⟩

theorem ln_split3 {m m' : Mem} {os : OSState} {ranges : List (BlockId × Nat × Nat)}
    {b1 b2 b3 : BlockId} {l1 h1 l2 h2 l3 h3 : Nat}
    (heff : LocalEffect m m' os os ranges (fun _ => False) (fun _ => False) (fun _ => False))
    (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h23 : b2 ≠ b3)
    (hr1 : ∀ r ∈ ranges, r.1 = b1 → l1 ≤ r.2.1 ∧ r.2.2 ≤ h1)
    (hr2 : ∀ r ∈ ranges, r.1 = b2 → l2 ≤ r.2.1 ∧ r.2.2 ≤ h2)
    (hr3 : ∀ r ∈ ranges, r.1 = b3 → l3 ≤ r.2.1 ∧ r.2.2 ≤ h3)
    (hrb : ∀ r ∈ ranges, r.1 = b1 ∨ r.1 = b2 ∨ r.1 = b3)
    (hs1 : b1 < m.nextBlock) (hs2 : b2 < m.nextBlock) (hs3 : b3 < m.nextBlock) :
    ∃ ma mb mc, MemMutRange m ma b1 l1 h1 ∧ MemMutRange ma mb b2 l2 h2 ∧ MemMutRange mb mc b3 l3 h3 ∧
      ROExt mc m' ∧ mc.blocks b1 = m'.blocks b1 ∧ mc.blocks b2 = m'.blocks b2 ∧
      mc.blocks b3 = m'.blocks b3 := by
  have P1 := ln_blk_part heff hr1
  have P2 := ln_blk_part heff hr2
  have P3 := ln_blk_part heff hr3
  obtain ⟨hnb, _, hun, _, _, hnew⟩ := heff
  have hnt : ∀ b, b ≠ b1 → b ≠ b2 → b ≠ b3 → ¬ TouchesBlock ranges b := fun b n1 n2 n3 ⟨r, hr, hrb'⟩ => by
    rcases hrb r hr with h | h | h
    · exact n1 (hrb'.symm.trans h)
    · exact n2 (hrb'.symm.trans h)
    · exact n3 (hrb'.symm.trans h)
  have hother : ∀ b, b ≠ b1 → b ≠ b2 → b ≠ b3 → b < m.nextBlock → m'.blocks b = m.blocks b := by
    intro b n1 n2 n3 hbl
    cases hmb : m.blocks b with
    | none =>
      cases hm'b : m'.blocks b with
      | none => rfl
      | some blk => exact absurd hbl (Nat.not_lt.mpr (hnew b blk hmb hm'b).1)
    | some blk => rw [hun b (by rw [hmb]; rfl) (hnt b n1 n2 n3) id id, hmb]
  have hne : ∀ b, m.nextBlock ≤ b → b ≠ b1 ∧ b ≠ b2 ∧ b ≠ b3 := fun b hb =>
    ⟨fun h => by subst h; exact absurd hs1 (Nat.not_lt.mpr hb),
     fun h => by subst h; exact absurd hs2 (Nat.not_lt.mpr hb),
     fun h => by subst h; exact absurd hs3 (Nat.not_lt.mpr hb)⟩
  let ma : Mem := ⟨fun b => if b = b1 then m'.blocks b else m.blocks b, m.nextBlock, fun b hb => by
    simp only [(hne b hb).1, ↓reduceIte]; exact m.fresh b hb⟩
  let mb : Mem := ⟨fun b => if b = b1 ∨ b = b2 then m'.blocks b else m.blocks b, m.nextBlock, fun b hb => by
    simp only [(hne b hb).1, (hne b hb).2.1, or_self, ↓reduceIte]; exact m.fresh b hb⟩
  let mc : Mem := ⟨fun b => if b = b1 ∨ b = b2 ∨ b = b3 then m'.blocks b else m.blocks b, m.nextBlock,
    fun b hb => by
      simp only [(hne b hb).1, (hne b hb).2.1, (hne b hb).2.2, or_self, ↓reduceIte]; exact m.fresh b hb⟩
  refine ⟨ma, mb, mc, ⟨Nat.le_refl _, fun x hx => by simp [ma, hx], fun blk hb => ?_⟩,
    ⟨Nat.le_refl _, fun x hx => ?_, fun blk hb => ?_⟩, ⟨Nat.le_refl _, fun x hx => ?_, fun blk hb => ?_⟩,
    ⟨hnb, fun b hb => ?_, fun b blk hb h => ?_⟩, by simp [mc], by simp [mc], by simp [mc]⟩
  · obtain ⟨blk', h1', hm, hby⟩ := P1 blk hb
    exact ⟨blk', by simpa [ma] using h1', hm, hby⟩
  · by_cases hx1 : x = b1
    · subst hx1; simp [ma, mb]
    · simp [ma, mb, hx1, hx]
  · have hb' : m.blocks b2 = some blk := by simpa [ma, Ne.symm h12] using hb
    obtain ⟨blk', h1', hm, hby⟩ := P2 blk hb'
    exact ⟨blk', by simpa [mb] using h1', hm, hby⟩
  · by_cases hx1 : x = b1
    · subst hx1; simp [mb, mc]
    · by_cases hx2 : x = b2
      · subst hx2; simp [mb, mc]
      · simp [mb, mc, hx1, hx2, hx]
  · have hb' : m.blocks b3 = some blk := by simpa [mb, Ne.symm h13, Ne.symm h23] using hb
    obtain ⟨blk', h1', hm, hby⟩ := P3 blk hb'
    exact ⟨blk', by simpa [mc] using h1', hm, hby⟩
  · show m'.blocks b = mc.blocks b
    by_cases hx : b = b1 ∨ b = b2 ∨ b = b3
    · simp [mc, hx]
    · simp only [not_or] at hx
      simp only [mc, hx.1, hx.2.1, hx.2.2, or_self, ↓reduceIte]
      exact hother b hx.1 hx.2.1 hx.2.2 hb
  · have hmb : m.blocks b = none := m.fresh b hb
    rcases (hnew b blk hmb h).2.2 with h' | ⟨h', _⟩
    · exact h'
    · exact h'.elim

theorem ln_rd_eff_b {tags : TypeEnv} {m m' : Mem} {os : OSState} {b : BlockId}
    {ranges : List (BlockId × Nat × Nat)} {blk : Block}
    (heff : LocalEffect m m' os os ranges (fun _ => False) (fun _ => False) (fun _ => False))
    (hb : m.blocks b = some blk) (hsz : 8328 ≤ blk.size)
    (o n : Nat) (ty : CTy) (hn : sizeofTy tags ty = n) (hbd : o + n ≤ 8328)
    (hdis : ∀ r ∈ ranges, r.1 = b → r.2.2 ≤ o ∨ o + n ≤ r.2.1) :
    Sem.readVal tags m' b (Int64.ofNat o) ty = Sem.readVal tags m b (Int64.ofNat o) ty := by
  have hlim : 8328 < ptrDiffLimit := by rw [ptrDiffLimit_val]; decide
  have ho : (Int64.ofNat o).toInt = (o : Int) := int64_ofNat_toInt (by omega)
  have hon : (Int64.ofNat o).toInt.toNat = o := by rw [ho]; rfl
  by_cases ht : TouchesBlock ranges b
  · obtain ⟨blk', hb', hmeta, hbytes⟩ := heff.2.2.2.1 _ _ hb (Or.inl ht) id
    refine Zlib.Proof.Infback.ib_readVal_eq_of_bytes hb hb' hmeta (by rw [ho]; omega)
      (by rw [hon, hn]; omega) ?_
    intro i hi1 hi2
    rw [hon, hn] at *
    refine hbytes id i ?_
    rintro ⟨r, hr, hrb, h1, h2⟩
    rcases hdis r hr hrb with h | h <;> omega
  · exact readVal_eq_of_blocks_eq tags (heff.2.2.1 b (by rw [hb]; rfl) ht id id) _ _

end Zlib.Proof.InflateMain.Len
