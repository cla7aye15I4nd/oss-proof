import VCGen.Core
import VCGen.LocalBuf

/-!
# Generic Local Footprint Effects & Modular CallSpec Lifting (`C99.Proof.LocalEffect`)

100% zlib-agnostic footprint and calling-convention abstractions over `VCGen`:
- `InMutRanges`, `TouchesBlock`: multi-span byte-range mutation predicates.
- `StackSlotExt`: bundled stack-slot extension hypotheses from `CallContract`.
- `OSLocalEffect` and `LocalEffect`: generalized local memory/OS footprint predicates supporting
  bounded byte-range writes, whole-block mutations, heap alloc/free, `.ro .global` string
  literals, `os.errnoBlk` writes, `os.strerrorBlk` rotation, and `os.readBudget` preservation,
  with `refl`, `mono`, `trans`, `post_ext`, `post_stack`, and `post_drop`.
- `CallSpec.of_vcFn_local`, `CallSafeSpec.of_vcFnSafeSplit_local`, `CallSafeSpec.of_vcFnSafe_local`.
- Zlib-agnostic `ContLift`, `RunStateLift`, `wpTerm_runStateLift_safeUntil`, and
  `WPTermFnSpec.to_callSpec`.
-/

namespace VCGen

open C99 Machine C99.Sem C99.Proof

/-! ## 1. Multi-Range Footprint & Stack-Slot Extension Predicates -/

/-- Byte offset `i` of block `b` lies inside one of the `(b', lo, hi)` spans in `ranges`. -/
def InMutRanges (ranges : List (BlockId × Nat × Nat)) (b : BlockId) (i : Nat) : Prop :=
  ∃ r ∈ ranges, r.1 = b ∧ r.2.1 ≤ i ∧ i < r.2.2

/-- Block `b` has at least one span in `ranges`. -/
def TouchesBlock (ranges : List (BlockId × Nat × Nat)) (b : BlockId) : Prop :=
  ∃ r ∈ ranges, r.1 = b

theorem InMutRanges.touchesBlock {ranges : List (BlockId × Nat × Nat)} {b : BlockId} {i : Nat}
    (h : InMutRanges ranges b i) : TouchesBlock ranges b :=
  let ⟨r, hr, hrb, _⟩ := h; ⟨r, hr, hrb⟩

theorem touchesBlock_nil (b : BlockId) : ¬ TouchesBlock [] b := by
  rintro ⟨_, h, _⟩; cases h

theorem inMutRanges_nil (b : BlockId) (i : Nat) : ¬ InMutRanges [] b i := by
  rintro ⟨_, h, _⟩; cases h

theorem touchesBlock_append {r1 r2 : List (BlockId × Nat × Nat)} {b : BlockId} :
    TouchesBlock (r1 ++ r2) b ↔ TouchesBlock r1 b ∨ TouchesBlock r2 b := by
  constructor
  · rintro ⟨r, hr, hrb⟩
    rcases List.mem_append.mp hr with h1 | h2
    · exact Or.inl ⟨r, h1, hrb⟩
    · exact Or.inr ⟨r, h2, hrb⟩
  · rintro (⟨r, hr, hrb⟩ | ⟨r, hr, hrb⟩)
    · exact ⟨r, List.mem_append_left r2 hr, hrb⟩
    · exact ⟨r, List.mem_append_right r1 hr, hrb⟩

theorem inMutRanges_append {r1 r2 : List (BlockId × Nat × Nat)} {b : BlockId} {i : Nat} :
    InMutRanges (r1 ++ r2) b i ↔ InMutRanges r1 b i ∨ InMutRanges r2 b i := by
  constructor
  · rintro ⟨r, hr, hrb, h1, h2⟩
    rcases List.mem_append.mp hr with ha | hb
    · exact Or.inl ⟨r, ha, hrb, h1, h2⟩
    · exact Or.inr ⟨r, hb, hrb, h1, h2⟩
  · rintro (⟨r, hr, hrb, h1, h2⟩ | ⟨r, hr, hrb, h1, h2⟩)
    · exact ⟨r, List.mem_append_left r2 hr, hrb, h1, h2⟩
    · exact ⟨r, List.mem_append_right r1 hr, hrb, h1, h2⟩

/-- Bundled stack-slot extension hypotheses from `CallContract` (`pre_mono`, `post_stack`, `post_drop`). -/
structure StackSlotExt (bs : List BlockId) (m_clean m : Mem) : Prop where
  next_le : m_clean.nextBlock ≤ m.nextBlock
  abs_clean : ∀ b ∈ bs, m_clean.blocks b = none
  agree : ∀ b, b ∉ bs → m.blocks b = m_clean.blocks b
  lt_next : ∀ b ∈ bs, b < m.nextBlock
  is_stack : ∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack

theorem StackSlotExt.not_mem_of_isSome {bs : List BlockId} {m_clean m : Mem}
    (h : StackSlotExt bs m_clean m) {b : BlockId} (hs : (m_clean.blocks b).isSome = true) :
    b ∉ bs := by
  intro hm
  rw [h.abs_clean b hm] at hs
  cases hs

theorem StackSlotExt.not_mem_of_some {bs : List BlockId} {m_clean m : Mem}
    (h : StackSlotExt bs m_clean m) {b : BlockId} {blk : Block} (hs : m_clean.blocks b = some blk) :
    b ∉ bs :=
  h.not_mem_of_isSome (by simp [hs])

theorem StackSlotExt.blocks_eq_of_some {bs : List BlockId} {m_clean m : Mem}
    (h : StackSlotExt bs m_clean m) {b : BlockId} {blk : Block} (hs : m_clean.blocks b = some blk) :
    m.blocks b = some blk :=
  (h.agree b (h.not_mem_of_some hs)).trans hs

theorem StackSlotExt.dropBlks_eq_clean {bs : List BlockId} {m_clean m m_after : Mem}
    (h : StackSlotExt bs m_clean m) {b : BlockId} (hnot : b ∉ bs) :
    (dropBlks m_after bs).blocks b = m_after.blocks b :=
  let _ := h
  dropBlks_blocks_not_mem m_after bs hnot

theorem StackSlotExt.not_mem_of_ge {bs : List BlockId} {m_clean m : Mem}
    (h : StackSlotExt bs m_clean m) {b : BlockId} (hge : m.nextBlock ≤ b) :
    b ∉ bs := by
  intro hm
  exact absurd (h.lt_next b hm) (Nat.not_lt_of_ge hge)

/-! ## 2. `OSLocalEffect` & `LocalEffect` -/

/-- The first `n` bytes of a block are concrete (`.byte`): an `int` cell of size `n` decodes. -/
def BytesConcrete (blk : Block) (n : Nat) : Prop := ∀ i < n, ∃ u : UInt8, blk.bytes i = .byte u

theorem BytesConcrete.of_bytes_eq {b1 b2 : Block} {n : Nat} (h : ∀ i < n, b2.bytes i = b1.bytes i)
    (hc : BytesConcrete b1 n) : BytesConcrete b2 n := fun i hi => by rw [h i hi]; exact hc i hi

/-- Generalized local footprint effect supporting OS state updates (the errno clause also keeps an
initialised `int` cell initialised when the errno block is not in the declared footprint: OS-level errno
writes, `writeErrno`, store an encoded `int`) (`os.errnoBlk` writes,
`strerror` `.global .ro` rotation, and `readBudget` consumption). -/
def OSLocalEffect (m m' : Mem) (os os' : OSState)
    (mutRanges : List (BlockId × Nat × Nat))
    (mutBlocks alloced freed : BlockId → Prop) : Prop :=
  m.nextBlock ≤ m'.nextBlock ∧
  os'.errnoBlk = os.errnoBlk ∧
  (os.readBudget.isSome = true → os'.readBudget.isSome = true) ∧
  ((os'.strerrorBlk = os.strerrorBlk) ∨
   (∃ bid blk, os'.strerrorBlk = some bid ∧ m.blocks bid = none ∧ m'.blocks bid = some blk ∧
     m.nextBlock ≤ bid ∧ bid < m'.nextBlock ∧ blk.kind = .global ∧ blk.perm = .ro ∧
     (∀ old oblk, os.strerrorBlk = some old → m.blocks old = some oblk → m'.blocks old = none))) ∧
  (∀ b, (m.blocks b).isSome → ¬ TouchesBlock mutRanges b → ¬ mutBlocks b → ¬ freed b →
    b ≠ os.errnoBlk → (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk) →
    m'.blocks b = m.blocks b) ∧
  (∀ b blk, m.blocks b = some blk → b ≠ os.errnoBlk →
    (TouchesBlock mutRanges b ∨ mutBlocks b) → ¬ freed b →
    (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk) →
    ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk' ∧
      (¬ mutBlocks b → ∀ i, ¬ InMutRanges mutRanges b i → blk'.bytes i = blk.bytes i)) ∧
  (∀ eblk, m.blocks os.errnoBlk = some eblk → ¬ freed os.errnoBlk →
    (os.strerrorBlk = some os.errnoBlk → os'.strerrorBlk = os.strerrorBlk) →
    ∃ eblk', m'.blocks os.errnoBlk = some eblk' ∧ BlockMetaEq eblk eblk' ∧
      (BytesConcrete eblk 4 → ¬ TouchesBlock mutRanges os.errnoBlk → ¬ mutBlocks os.errnoBlk →
        BytesConcrete eblk' 4)) ∧
  (∀ b, freed b → ∃ blk, m.blocks b = some blk ∧ blk.kind = .heap ∧ m'.blocks b = none) ∧
  (∀ b blk, m.blocks b = some blk → m'.blocks b = none →
    freed b ∨ (os.strerrorBlk = some b ∧ os'.strerrorBlk ≠ os.strerrorBlk)) ∧
  (∀ b blk, m.blocks b = none → m'.blocks b = some blk →
    m.nextBlock ≤ b ∧ b < m'.nextBlock ∧
    ((blk.kind = .global ∧ blk.perm = .ro) ∨
     (alloced b ∧ blk.kind = .heap ∧ blk.perm = .rw)))

/-- Pure-OS (`os' = os`, `errnoBlk` untouched unless in `mutRanges`/`mutBlocks`) local footprint effect. -/
def LocalEffect (m m' : Mem) (os os' : OSState)
    (mutRanges : List (BlockId × Nat × Nat))
    (mutBlocks alloced freed : BlockId → Prop) : Prop :=
  m.nextBlock ≤ m'.nextBlock ∧
  os' = os ∧
  (∀ b, (m.blocks b).isSome → ¬ TouchesBlock mutRanges b → ¬ mutBlocks b → ¬ freed b →
    m'.blocks b = m.blocks b) ∧
  (∀ b blk, m.blocks b = some blk → (TouchesBlock mutRanges b ∨ mutBlocks b) → ¬ freed b →
    ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk' ∧
      (¬ mutBlocks b → ∀ i, ¬ InMutRanges mutRanges b i → blk'.bytes i = blk.bytes i)) ∧
  (∀ b, freed b → ∃ blk, m.blocks b = some blk ∧ blk.kind = .heap ∧ m'.blocks b = none) ∧
  (∀ b blk, m.blocks b = none → m'.blocks b = some blk →
    m.nextBlock ≤ b ∧ b < m'.nextBlock ∧
    ((blk.kind = .global ∧ blk.perm = .ro) ∨
     (alloced b ∧ blk.kind = .heap ∧ blk.perm = .rw)))

theorem LocalEffect.to_osLocalEffect {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    (h : LocalEffect m m' os os' mr mb alloced freed) :
    OSLocalEffect m m' os os' mr mb alloced freed := by
  rcases h with ⟨hnext, hos, hpres, hmut, hfr, hall⟩
  cases hos
  refine ⟨hnext, rfl, id, Or.inl rfl, ?_, ?_, ?_, hfr, ?_, hall⟩
  · intro b hs hnt hnm hnf _ _
    exact hpres b hs hnt hnm hnf
  · intro b blk hb _ htm hnf _
    exact hmut b blk hb htm hnf
  · intro eblk he hnf _
    by_cases htm : TouchesBlock mr os.errnoBlk ∨ mb os.errnoBlk
    · obtain ⟨eblk', he', hm, _⟩ := hmut os.errnoBlk eblk he htm hnf
      exact ⟨eblk', he', hm, fun _ ht hmb => absurd htm (not_or.mpr ⟨ht, hmb⟩)⟩
    · have hnot_tm : ¬ TouchesBlock mr os.errnoBlk ∧ ¬ mb os.errnoBlk := not_or.mp htm
      rw [hpres os.errnoBlk (by simp [he]) hnot_tm.1 hnot_tm.2 hnf]
      exact ⟨eblk, he, BlockMetaEq.refl eblk, fun hc _ _ => hc⟩
  · intro b blk hb hnone
    by_cases hnf : freed b
    · exact Or.inl hnf
    · exfalso
      by_cases htm : TouchesBlock mr b ∨ mb b
      · obtain ⟨blk', hb', _⟩ := hmut b blk hb htm hnf
        rw [hnone] at hb'; cases hb'
      · have hnot_tm : ¬ TouchesBlock mr b ∧ ¬ mb b := not_or.mp htm
        rw [hpres b (by simp [hb]) hnot_tm.1 hnot_tm.2 hnf] at hnone
        rw [hb] at hnone; cases hnone

theorem OSLocalEffect.refl (m : Mem) (os : OSState) :
    OSLocalEffect m m os os [] (fun _ => False) (fun _ => False) (fun _ => False) :=
  ⟨Nat.le_refl _, rfl, id, Or.inl rfl,
   fun _ _ _ _ _ _ _ => rfl,
   fun _ blk hb _ _ _ _ => ⟨blk, hb, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩,
   fun eblk he _ _ => ⟨eblk, he, BlockMetaEq.refl eblk, fun hc _ _ => hc⟩,
   fun _ hf => False.elim hf,
   fun _ blk hb hn => False.elim (by rw [hb] at hn; cases hn),
   fun _ blk hn hs => False.elim (by rw [hn] at hs; cases hs)⟩

theorem LocalEffect.refl (m : Mem) (os : OSState) :
    LocalEffect m m os os [] (fun _ => False) (fun _ => False) (fun _ => False) :=
  ⟨Nat.le_refl _, rfl,
   fun _ _ _ _ _ => rfl,
   fun _ blk hb _ _ => ⟨blk, hb, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩,
   fun _ hf => False.elim hf,
   fun _ blk hn hs => False.elim (by rw [hn] at hs; cases hs)⟩

theorem OSLocalEffect.mono {m m' : Mem} {os os' : OSState}
    {mr1 mr2 : List (BlockId × Nat × Nat)} {mb1 mb2 a1 a2 freed : BlockId → Prop}
    (hmr : ∀ b i, InMutRanges mr1 b i → InMutRanges mr2 b i)
    (hmrt : ∀ b, TouchesBlock mr1 b → TouchesBlock mr2 b)
    (hmb : ∀ b, mb1 b → mb2 b)
    (ha : ∀ b, a1 b → a2 b)
    (h : OSLocalEffect m m' os os' mr1 mb1 a1 freed) :
    OSLocalEffect m m' os os' mr2 mb2 a2 freed := by
  rcases h with ⟨hnext, herr, hbud, hstr, hpres, hmut, herrw, hfr, hdrop, hall⟩
  refine ⟨hnext, herr, hbud, hstr, ?_, ?_, fun eblk he hnf hs => ?_, hfr, hdrop, ?_⟩
  rotate_left 2
  · obtain ⟨e', h1, h2, h3⟩ := herrw eblk he hnf hs
    exact ⟨e', h1, h2, fun hc ht2 hm2 => h3 hc (fun t => ht2 (hmrt _ t)) (fun x => hm2 (hmb _ x))⟩
  rotate_right 2
  · intro b hs hnt2 hnm2 hnf hne hse
    exact hpres b hs (fun ht1 => hnt2 (hmrt b ht1)) (fun hm1 => hnm2 (hmb b hm1)) hnf hne hse
  · intro b blk hb hne htm2 hnf hse
    by_cases htm1 : TouchesBlock mr1 b ∨ mb1 b
    · obtain ⟨blk', hb', hmeta, hbytes⟩ := hmut b blk hb hne htm1 hnf hse
      refine ⟨blk', hb', hmeta, fun hnm2 i hni2 => ?_⟩
      exact hbytes (fun hm1 => hnm2 (hmb b hm1)) i (fun hi1 => hni2 (hmr b i hi1))
    · have hnot1 : ¬ TouchesBlock mr1 b ∧ ¬ mb1 b := not_or.mp htm1
      have heq := hpres b (by simp [hb]) hnot1.1 hnot1.2 hnf hne hse
      refine ⟨blk, heq.trans hb, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩
  · intro b blk hn hs
    obtain ⟨h1, h2, hdisj⟩ := hall b blk hn hs
    refine ⟨h1, h2, hdisj.imp id fun ⟨ha1, hk, hp⟩ => ⟨ha b ha1, hk, hp⟩⟩

theorem LocalEffect.mono {m m' : Mem} {os os' : OSState}
    {mr1 mr2 : List (BlockId × Nat × Nat)} {mb1 mb2 a1 a2 freed : BlockId → Prop}
    (hmr : ∀ b i, InMutRanges mr1 b i → InMutRanges mr2 b i)
    (hmrt : ∀ b, TouchesBlock mr1 b → TouchesBlock mr2 b)
    (hmb : ∀ b, mb1 b → mb2 b)
    (ha : ∀ b, a1 b → a2 b)
    (h : LocalEffect m m' os os' mr1 mb1 a1 freed) :
    LocalEffect m m' os os' mr2 mb2 a2 freed := by
  rcases h with ⟨hnext, hos, hpres, hmut, hfr, hall⟩
  refine ⟨hnext, hos, ?_, ?_, hfr, ?_⟩
  · intro b hs hnt2 hnm2 hnf
    exact hpres b hs (fun ht1 => hnt2 (hmrt b ht1)) (fun hm1 => hnm2 (hmb b hm1)) hnf
  · intro b blk hb htm2 hnf
    by_cases htm1 : TouchesBlock mr1 b ∨ mb1 b
    · obtain ⟨blk', hb', hmeta, hbytes⟩ := hmut b blk hb htm1 hnf
      refine ⟨blk', hb', hmeta, fun hnm2 i hni2 => ?_⟩
      exact hbytes (fun hm1 => hnm2 (hmb b hm1)) i (fun hi1 => hni2 (hmr b i hi1))
    · have hnot1 : ¬ TouchesBlock mr1 b ∧ ¬ mb1 b := not_or.mp htm1
      have heq := hpres b (by simp [hb]) hnot1.1 hnot1.2 hnf
      refine ⟨blk, heq.trans hb, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩
  · intro b blk hn hs
    obtain ⟨h1, h2, hdisj⟩ := hall b blk hn hs
    refine ⟨h1, h2, hdisj.imp id fun ⟨ha1, hk, hp⟩ => ⟨ha b ha1, hk, hp⟩⟩

theorem OSLocalEffect.trans {m1 m2 m3 : Mem} {os1 os2 os3 : OSState}
    {mr1 mr2 : List (BlockId × Nat × Nat)} {mb1 mb2 a1 a2 f1 f2 : BlockId → Prop}
    (h12 : OSLocalEffect m1 m2 os1 os2 mr1 mb1 a1 f1)
    (h23 : OSLocalEffect m2 m3 os2 os3 mr2 mb2 a2 f2) :
    OSLocalEffect m1 m3 os1 os3 (mr1 ++ mr2)
      (fun b => mb1 b ∨ mb2 b ∨ ((m1.blocks b).isNone = true ∧ a1 b))
      (fun b => (a1 b ∧ ¬ f2 b) ∨ a2 b)
      (fun b => f1 b ∨ (f2 b ∧ (m1.blocks b).isSome = true)) := by
  rcases h12 with ⟨hn12, he12, hb12, hstr12, hp12, hm12, hew12, hfr12, hdr12, hal12⟩
  rcases h23 with ⟨hn23, he23, hb23, hstr23, hp23, hm23, hew23, hfr23, hdr23, hal23⟩
  have hm3_none_of_m2_none_lt : ∀ old, m2.blocks old = none → old < m2.nextBlock → m3.blocks old = none := by
    intro old hm2n hlt
    cases hm3b : m3.blocks old with
    | none => rfl
    | some blk3 =>
      have hge := (hal23 old blk3 hm2n hm3b).1
      exact absurd hlt (Nat.not_lt_of_ge hge)
  refine ⟨Nat.le_trans hn12 hn23, he23.trans he12, fun h => hb23 (hb12 h), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Clause 4: strerrorBlk
    rcases hstr23 with h23_eq | ⟨bid2, blk3, h3s, hm2n, hm3s, hle2, hlt3, hk3, hp3, hold2⟩
    · rcases hstr12 with h12_eq | ⟨bid1, blk2, h2s, hm1n, hm2s, hle1, hlt2, hk2, hp2, hold1⟩
      · exact Or.inl (h23_eq.trans h12_eq)
      · right
        have hstr3 : os3.strerrorBlk = some bid1 := h23_eq.trans h2s
        have hnf2 : ¬ f2 bid1 := by
          intro hf2
          obtain ⟨blk', hm2', hk', _⟩ := hfr23 bid1 hf2
          rw [hm2s] at hm2'; cases hm2'
          rw [hk2] at hk'; cases hk'
        have hse23 : os2.strerrorBlk = some bid1 → os3.strerrorBlk = os2.strerrorBlk := fun _ => h23_eq
        have hold_m3 : ∀ old oblk, os1.strerrorBlk = some old → m1.blocks old = some oblk → m3.blocks old = none := by
          intro old oblk hs1o hm1o
          have hm2n' := hold1 old oblk hs1o hm1o
          exact hm3_none_of_m2_none_lt old hm2n' (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hm1o) hn12)
        by_cases hne : bid1 = os2.errnoBlk
        · obtain ⟨blk3, hm3s, hmeta, _⟩ := hew23 blk2 (hne ▸ hm2s) (hne ▸ hnf2) (hne ▸ hse23)
          exact ⟨bid1, blk3, hstr3, hm1n, hne ▸ hm3s, hle1, Nat.lt_of_lt_of_le hlt2 hn23,
            hmeta.2.2.2.1.trans hk2, hmeta.2.2.1.trans hp2, hold_m3⟩
        · by_cases htm2 : TouchesBlock mr2 bid1 ∨ mb2 bid1
          · obtain ⟨blk3, hm3s, hmeta, _⟩ := hm23 bid1 blk2 hm2s hne htm2 hnf2 hse23
            exact ⟨bid1, blk3, hstr3, hm1n, hm3s, hle1, Nat.lt_of_lt_of_le hlt2 hn23,
              hmeta.2.2.2.1.trans hk2, hmeta.2.2.1.trans hp2, hold_m3⟩
          · have hnot2 := not_or.mp htm2
            have heq23 := hp23 bid1 (by simp [hm2s]) hnot2.1 hnot2.2 hnf2 hne hse23
            exact ⟨bid1, blk2, hstr3, hm1n, heq23.trans hm2s, hle1, Nat.lt_of_lt_of_le hlt2 hn23, hk2, hp2, hold_m3⟩
    · right
      have hm1n : m1.blocks bid2 = none := by
        cases hm1b : m1.blocks bid2 with
        | none => rfl
        | some blk1 =>
          exact absurd (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hm1b) (Nat.le_trans hn12 hle2))
            (Nat.lt_irrefl _)
      have hold_m3 : ∀ old oblk, os1.strerrorBlk = some old → m1.blocks old = some oblk → m3.blocks old = none := by
        intro old oblk hs1o hm1o
        rcases hstr12 with h12eq | ⟨_, _, _, _, _, _, _, _, _, hold1⟩
        · cases hm2o : m2.blocks old with
          | none => exact hm3_none_of_m2_none_lt old hm2o (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hm1o) hn12)
          | some blk2 => exact hold2 old blk2 (h12eq.trans hs1o) hm2o
        · exact hm3_none_of_m2_none_lt old (hold1 old oblk hs1o hm1o)
            (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hm1o) hn12)
      exact ⟨bid2, blk3, h3s, hm1n, hm3s, Nat.le_trans hn12 hle2, hlt3, hk3, hp3, hold_m3⟩
  · -- Clause 5: untouched preserved
    intro b hs1 hnt hnm hnf hne hse
    rw [touchesBlock_append, not_or] at hnt
    dsimp only at hnm
    simp only [not_or] at hnm
    have hnf1 : ¬ f1 b := fun h => hnf (Or.inl h)
    have hnf2 : ¬ f2 b := fun h => hnf (Or.inr ⟨h, hs1⟩)
    have hne2 : b ≠ os2.errnoBlk := he12 ▸ hne
    have hse12 : os1.strerrorBlk = some b → os2.strerrorBlk = os1.strerrorBlk := by
      intro hs1b
      by_cases heq_str : os2.strerrorBlk = os1.strerrorBlk
      · exact heq_str
      · exfalso
        rcases hstr12 with h12eq | ⟨bid1, _, h2s, _, _, hle1, _⟩
        · exact heq_str h12eq
        · cases hm1b : m1.blocks b with
          | none => simp [hm1b] at hs1
          | some blk1 =>
            have hb1lt := lt_nextBlock_of_some hm1b
            have h3eq : os3.strerrorBlk = some b := (hse hs1b).trans hs1b
            rcases hstr23 with h23eq | ⟨bid2, _, h3s, _, _, hle2, _⟩
            · rw [h23eq, h2s] at h3eq
              have hbid := Option.some.inj h3eq; subst hbid
              exact absurd (Nat.lt_of_lt_of_le hb1lt hle1) (Nat.lt_irrefl _)
            · rw [h3s] at h3eq
              have hbid := Option.some.inj h3eq; subst hbid
              exact absurd (Nat.lt_of_lt_of_le hb1lt (Nat.le_trans hn12 hle2)) (Nat.lt_irrefl _)
    have h2eq : m2.blocks b = m1.blocks b :=
      hp12 b hs1 hnt.1 hnm.1 hnf1 hne hse12
    have hse23 : os2.strerrorBlk = some b → os3.strerrorBlk = os2.strerrorBlk := by
      intro hs2b
      by_cases hs1b : os1.strerrorBlk = some b
      · rw [hse12 hs1b] at hs2b ⊢; exact hse hs1b
      · exfalso
        rcases hstr12 with h12eq | ⟨bid, _, h2s, hm1n, _, _, _⟩
        · exact hs1b (h12eq ▸ hs2b)
        · rw [h2s] at hs2b; cases hs2b; rw [hm1n] at hs1; cases hs1
    rw [hp23 b (by simpa [h2eq] using hs1) hnt.2 hnm.2.1 hnf2 hne2 hse23, h2eq]
  · -- Clause 6: mutated blocks
    intro b blk1 hb1 hne htm hnf hse
    rw [touchesBlock_append] at htm
    have hnf1 : ¬ f1 b := fun h => hnf (Or.inl h)
    have hnf2 : ¬ f2 b := fun h => hnf (Or.inr ⟨h, by simp [hb1]⟩)
    have hne2 : b ≠ os2.errnoBlk := he12 ▸ hne
    have hmb_iff : (mb1 b ∨ mb2 b ∨ ((m1.blocks b).isNone = true ∧ a1 b)) ↔ (mb1 b ∨ mb2 b) := by
      simp [hb1]
    have hse12 : os1.strerrorBlk = some b → os2.strerrorBlk = os1.strerrorBlk := by
      intro hs1b
      by_cases heq_str : os2.strerrorBlk = os1.strerrorBlk
      · exact heq_str
      · exfalso
        rcases hstr12 with h12eq | ⟨bid, _, h2s, _, _, hle1, _⟩
        · exact heq_str h12eq
        · have hlt := Nat.lt_of_lt_of_le (lt_nextBlock_of_some hb1) hle1
          have h3eq : os3.strerrorBlk = some b := (hse hs1b).trans hs1b
          rcases hstr23 with h23eq | ⟨bid2, _, h3s, _, _, hle2, _⟩
          · rw [h23eq, h2s] at h3eq
            have hbid := Option.some.inj h3eq; subst hbid
            exact absurd hlt (Nat.lt_irrefl _)
          · rw [h3s] at h3eq
            have hbid := Option.some.inj h3eq; subst hbid
            exact absurd (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hb1) (Nat.le_trans hn12 hle2)) (Nat.lt_irrefl _)
    have hse23 : os2.strerrorBlk = some b → os3.strerrorBlk = os2.strerrorBlk := by
      intro hs2b
      by_cases hs1b : os1.strerrorBlk = some b
      · rw [hse12 hs1b] at hs2b ⊢; exact hse hs1b
      · exfalso
        rcases hstr12 with h12eq | ⟨bid, _, h2s, hm1n, _, _, _⟩
        · exact hs1b (h12eq ▸ hs2b)
        · rw [h2s] at hs2b; cases hs2b; rw [hm1n] at hb1; cases hb1
    have step1 : ∃ blk2, m2.blocks b = some blk2 ∧ BlockMetaEq blk1 blk2 ∧
        (¬ mb1 b → ∀ i, ¬ InMutRanges mr1 b i → blk2.bytes i = blk1.bytes i) := by
      by_cases htm1 : TouchesBlock mr1 b ∨ mb1 b
      · exact hm12 b blk1 hb1 hne htm1 hnf1 hse12
      · have hnot1 := not_or.mp htm1
        have heq := hp12 b (by simp [hb1]) hnot1.1 hnot1.2 hnf1 hne hse12
        exact ⟨blk1, heq.trans hb1, BlockMetaEq.refl blk1, fun _ _ _ => rfl⟩
    obtain ⟨blk2, hb2, hmeta12, hbytes12⟩ := step1
    have step2 : ∃ blk3, m3.blocks b = some blk3 ∧ BlockMetaEq blk2 blk3 ∧
        (¬ mb2 b → ∀ i, ¬ InMutRanges mr2 b i → blk3.bytes i = blk2.bytes i) := by
      by_cases htm2 : TouchesBlock mr2 b ∨ mb2 b
      · exact hm23 b blk2 hb2 hne2 htm2 hnf2 hse23
      · have hnot2 := not_or.mp htm2
        have heq := hp23 b (by simp [hb2]) hnot2.1 hnot2.2 hnf2 hne2 hse23
        exact ⟨blk2, heq.trans hb2, BlockMetaEq.refl blk2, fun _ _ _ => rfl⟩
    obtain ⟨blk3, hb3, hmeta23, hbytes23⟩ := step2
    refine ⟨blk3, hb3, hmeta12.trans hmeta23, fun hnm i hni => ?_⟩
    dsimp only at hnm
    rw [hmb_iff, not_or] at hnm
    rw [inMutRanges_append, not_or] at hni
    exact (hbytes23 hnm.2 i hni.2).trans (hbytes12 hnm.1 i hni.1)
  · -- Clause 7: errnoBlk
    intro eblk he1 hnf hse
    have hnf1 : ¬ f1 os1.errnoBlk := fun h => hnf (Or.inl h)
    have hnf2 : ¬ f2 os1.errnoBlk := fun h => hnf (Or.inr ⟨h, by simp [he1]⟩)
    have hse12 : os1.strerrorBlk = some os1.errnoBlk → os2.strerrorBlk = os1.strerrorBlk := by
      intro hs1b
      by_cases heq_str : os2.strerrorBlk = os1.strerrorBlk
      · exact heq_str
      · exfalso
        rcases hstr12 with h12eq | ⟨bid, _, h2s, _, _, hle1, _⟩
        · exact heq_str h12eq
        · have hlt := Nat.lt_of_lt_of_le (lt_nextBlock_of_some he1) hle1
          have h3eq : os3.strerrorBlk = some os1.errnoBlk := (hse hs1b).trans hs1b
          rcases hstr23 with h23eq | ⟨bid2, _, h3s, _, _, hle2, _⟩
          · rw [h23eq, h2s] at h3eq
            have hbid := Option.some.inj h3eq; subst hbid
            exact absurd hlt (Nat.lt_irrefl _)
          · rw [h3s] at h3eq
            have hbid := Option.some.inj h3eq; subst hbid
            exact absurd (Nat.lt_of_lt_of_le (lt_nextBlock_of_some he1) (Nat.le_trans hn12 hle2)) (Nat.lt_irrefl _)
    have hse23 : os2.strerrorBlk = some os2.errnoBlk → os3.strerrorBlk = os2.strerrorBlk := by
      intro hs2b
      rw [he12] at hs2b
      by_cases hs1b : os1.strerrorBlk = some os1.errnoBlk
      · rw [hse12 hs1b] at hs2b ⊢; exact hse hs1b
      · exfalso
        rcases hstr12 with h12eq | ⟨bid, _, h2s, hm1n, _, _, _⟩
        · exact hs1b (h12eq ▸ hs2b)
        · rw [h2s] at hs2b; cases hs2b; rw [hm1n] at he1; cases he1
    obtain ⟨eblk2, he2, hm12', hc12⟩ := hew12 eblk he1 hnf1 hse12
    obtain ⟨eblk3, he3, hm23', hc23⟩ := hew23 eblk2 (he12 ▸ he2) (he12 ▸ hnf2) hse23
    refine ⟨eblk3, he12 ▸ he3, hm12'.trans hm23', fun hc ht hmb => ?_⟩
    rw [touchesBlock_append, not_or] at ht
    have hmb' : ¬ mb1 os1.errnoBlk ∧ ¬ mb2 os1.errnoBlk := ⟨fun h => hmb (Or.inl h), fun h => hmb (Or.inr (Or.inl h))⟩
    exact hc23 (hc12 hc ht.1 hmb'.1) (he12 ▸ ht.2) (he12 ▸ hmb'.2)
  · -- Clause 8: freed
    intro b hfb
    rcases hfb with hf1 | ⟨hf2, hs1⟩
    · obtain ⟨blk1, hb1, hk1, hb2n⟩ := hfr12 b hf1
      exact ⟨blk1, hb1, hk1, hm3_none_of_m2_none_lt b hb2n (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hb1) hn12)⟩
    · have hnf1 : ¬ f1 b := by
        intro hf1
        obtain ⟨_, _, _, hm2n⟩ := hfr12 b hf1
        obtain ⟨blk2, hm2s, _⟩ := hfr23 b hf2
        rw [hm2n] at hm2s; cases hm2s
      obtain ⟨blk2, hm2s, hk2, hm3n⟩ := hfr23 b hf2
      cases hm1b : m1.blocks b with
      | none => simp [hm1b] at hs1
      | some blk1 =>
        have hse12 : os1.strerrorBlk = some b → os2.strerrorBlk = os1.strerrorBlk := by
          intro hs1b
          by_cases heq_str : os2.strerrorBlk = os1.strerrorBlk
          · exact heq_str
          · exfalso
            rcases hstr12 with h12eq | ⟨_, _, _, _, _, _, _, _, _, hold1⟩
            · exact heq_str h12eq
            · have := hold1 b blk1 hs1b hm1b
              rw [this] at hm2s; cases hm2s
        have hmeta : BlockMetaEq blk1 blk2 := by
          by_cases hne : b = os1.errnoBlk
          · obtain ⟨blk2', hb2', hm', _⟩ := hew12 blk1 (hne ▸ hm1b) (hne ▸ hnf1) (hne ▸ hse12)
            rw [hne] at hm2s
            rw [hm2s] at hb2'
            have hbeq := Option.some.inj hb2'; subst hbeq; exact hm'
          · by_cases htm1 : TouchesBlock mr1 b ∨ mb1 b
            · obtain ⟨blk2', hb2', hm', _⟩ := hm12 b blk1 hm1b hne htm1 hnf1 hse12
              rw [hm2s] at hb2'
              have hbeq := Option.some.inj hb2'; subst hbeq; exact hm'
            · have hnot1 := not_or.mp htm1
              have heq := hp12 b (by simp [hm1b]) hnot1.1 hnot1.2 hnf1 hne hse12
              rw [heq, hm1b] at hm2s
              have hbeq := Option.some.inj hm2s; subst hbeq; exact BlockMetaEq.refl blk1
        exact ⟨blk1, by simp, hmeta.2.2.2.1.symm.trans hk2, hm3n⟩
  · -- Clause 9: dropped blocks
    intro b blk1 hb1 hm3n
    cases hm2b : m2.blocks b with
    | none =>
      rcases hdr12 b blk1 hb1 hm2b with hf1 | ⟨hs1b, hdiff12⟩
      · exact Or.inl (Or.inl hf1)
      · right
        refine ⟨hs1b, fun heq13 => ?_⟩
        rcases hstr23 with h23eq | ⟨bid2, _, h3s, _, _, hle2, _⟩
        · exact hdiff12 (h23eq.symm.trans heq13)
        · rw [← heq13, h3s] at hs1b
          have hbid := Option.some.inj hs1b; subst hbid
          exact absurd (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hb1) (Nat.le_trans hn12 hle2)) (Nat.lt_irrefl _)
    | some blk2 =>
      rcases hdr23 b blk2 hm2b hm3n with hf2 | ⟨hs2b, hdiff23⟩
      · exact Or.inl (Or.inr ⟨hf2, by simp [hb1]⟩)
      · right
        rcases hstr12 with h12eq | ⟨bid1, _, h2s, hm1n, _, _, _⟩
        · exact ⟨h12eq ▸ hs2b, h12eq ▸ hdiff23⟩
        · rw [h2s] at hs2b; cases hs2b; rw [hm1n] at hb1; cases hb1
  · -- Clause 10: newly allocated blocks
    intro b blk3 hb1n hb3s
    cases hm2b : m2.blocks b with
    | none =>
      obtain ⟨hge2, hlt3, hkind⟩ := hal23 b blk3 hm2b hb3s
      refine ⟨Nat.le_trans hn12 hge2, hlt3, ?_⟩
      exact hkind.imp id fun ⟨ha2, hk, hp⟩ => ⟨Or.inr ha2, hk, hp⟩
    | some blk2 =>
      obtain ⟨hge1, hlt2, hkind⟩ := hal12 b blk2 hb1n hm2b
      have hnf2 : ¬ f2 b := by
        intro hf2
        obtain ⟨_, _, _, hm3n⟩ := hfr23 b hf2
        rw [hb3s] at hm3n; cases hm3n
      have hse23 : os2.strerrorBlk = some b → os3.strerrorBlk = os2.strerrorBlk := by
        intro hs2b
        by_cases heq_str : os3.strerrorBlk = os2.strerrorBlk
        · exact heq_str
        · exfalso
          rcases hstr23 with h23eq | ⟨_, _, _, _, _, _, _, _, _, hold2⟩
          · exact heq_str h23eq
          · have := hold2 b blk2 hs2b hm2b
            rw [this] at hb3s; cases hb3s
      have hmeta : BlockMetaEq blk2 blk3 := by
        by_cases hne : b = os2.errnoBlk
        · obtain ⟨blk3', hb3', hm', _⟩ := hew23 blk2 (hne ▸ hm2b) (hne ▸ hnf2) (hne ▸ hse23)
          rw [hne] at hb3s
          rw [hb3s] at hb3'
          have hbeq := Option.some.inj hb3'; subst hbeq; exact hm'
        · by_cases htm2 : TouchesBlock mr2 b ∨ mb2 b
          · obtain ⟨blk3', hb3', hm', _⟩ := hm23 b blk2 hm2b hne htm2 hnf2 hse23
            rw [hb3s] at hb3'
            have hbeq := Option.some.inj hb3'; subst hbeq; exact hm'
          · have hnot2 := not_or.mp htm2
            have heq := hp23 b (by simp [hm2b]) hnot2.1 hnot2.2 hnf2 hne hse23
            rw [heq, hm2b] at hb3s
            have hbeq := Option.some.inj hb3s; subst hbeq; exact BlockMetaEq.refl blk2
      refine ⟨hge1, Nat.lt_of_lt_of_le hlt2 hn23, ?_⟩
      rcases hkind with ⟨hk, hp⟩ | ⟨ha1, hk, hp⟩
      · exact Or.inl ⟨hmeta.2.2.2.1.trans hk, hmeta.2.2.1.trans hp⟩
      · exact Or.inr ⟨Or.inl ⟨ha1, hnf2⟩, hmeta.2.2.2.1.trans hk, hmeta.2.2.1.trans hp⟩

theorem LocalEffect.trans {m1 m2 m3 : Mem} {os1 os2 os3 : OSState}
    {mr1 mr2 : List (BlockId × Nat × Nat)} {mb1 mb2 a1 a2 f1 f2 : BlockId → Prop}
    (h12 : LocalEffect m1 m2 os1 os2 mr1 mb1 a1 f1)
    (h23 : LocalEffect m2 m3 os2 os3 mr2 mb2 a2 f2) :
    LocalEffect m1 m3 os1 os3 (mr1 ++ mr2)
      (fun b => mb1 b ∨ mb2 b ∨ ((m1.blocks b).isNone = true ∧ a1 b))
      (fun b => (a1 b ∧ ¬ f2 b) ∨ a2 b)
      (fun b => f1 b ∨ (f2 b ∧ (m1.blocks b).isSome = true)) := by
  rcases h12 with ⟨hn12, hos12, hp12, hm12, hfr12, hal12⟩
  rcases h23 with ⟨hn23, hos23, hp23, hm23, hfr23, hal23⟩
  subst hos12 hos23
  have hm3_none_of_m2_none_lt : ∀ old, m2.blocks old = none → old < m2.nextBlock → m3.blocks old = none := by
    intro old hm2n hlt
    cases hm3b : m3.blocks old with
    | none => rfl
    | some blk3 =>
      have hge := (hal23 old blk3 hm2n hm3b).1
      exact absurd hlt (Nat.not_lt_of_ge hge)
  refine ⟨Nat.le_trans hn12 hn23, rfl, ?_, ?_, ?_, ?_⟩
  · intro b hs1 hnt hnm hnf
    rw [touchesBlock_append, not_or] at hnt
    dsimp only at hnm
    simp only [not_or] at hnm
    have hnf1 : ¬ f1 b := fun h => hnf (Or.inl h)
    have hnf2 : ¬ f2 b := fun h => hnf (Or.inr ⟨h, hs1⟩)
    have h2eq := hp12 b hs1 hnt.1 hnm.1 hnf1
    rw [hp23 b (by simpa [h2eq] using hs1) hnt.2 hnm.2.1 hnf2, h2eq]
  · intro b blk1 hb1 htm hnf
    rw [touchesBlock_append] at htm
    have hnf1 : ¬ f1 b := fun h => hnf (Or.inl h)
    have hnf2 : ¬ f2 b := fun h => hnf (Or.inr ⟨h, by simp [hb1]⟩)
    have hmb_iff : (mb1 b ∨ mb2 b ∨ ((m1.blocks b).isNone = true ∧ a1 b)) ↔ (mb1 b ∨ mb2 b) := by
      simp [hb1]
    have step1 : ∃ blk2, m2.blocks b = some blk2 ∧ BlockMetaEq blk1 blk2 ∧
        (¬ mb1 b → ∀ i, ¬ InMutRanges mr1 b i → blk2.bytes i = blk1.bytes i) := by
      by_cases htm1 : TouchesBlock mr1 b ∨ mb1 b
      · exact hm12 b blk1 hb1 htm1 hnf1
      · have hnot1 := not_or.mp htm1
        have heq := hp12 b (by simp [hb1]) hnot1.1 hnot1.2 hnf1
        exact ⟨blk1, heq.trans hb1, BlockMetaEq.refl blk1, fun _ _ _ => rfl⟩
    obtain ⟨blk2, hb2, hmeta12, hbytes12⟩ := step1
    have step2 : ∃ blk3, m3.blocks b = some blk3 ∧ BlockMetaEq blk2 blk3 ∧
        (¬ mb2 b → ∀ i, ¬ InMutRanges mr2 b i → blk3.bytes i = blk2.bytes i) := by
      by_cases htm2 : TouchesBlock mr2 b ∨ mb2 b
      · exact hm23 b blk2 hb2 htm2 hnf2
      · have hnot2 := not_or.mp htm2
        have heq := hp23 b (by simp [hb2]) hnot2.1 hnot2.2 hnf2
        exact ⟨blk2, heq.trans hb2, BlockMetaEq.refl blk2, fun _ _ _ => rfl⟩
    obtain ⟨blk3, hb3, hmeta23, hbytes23⟩ := step2
    refine ⟨blk3, hb3, hmeta12.trans hmeta23, fun hnm i hni => ?_⟩
    dsimp only at hnm
    rw [hmb_iff, not_or] at hnm
    rw [inMutRanges_append, not_or] at hni
    exact (hbytes23 hnm.2 i hni.2).trans (hbytes12 hnm.1 i hni.1)
  · intro b hfb
    rcases hfb with hf1 | ⟨hf2, hs1⟩
    · obtain ⟨blk1, hb1, hk1, hb2n⟩ := hfr12 b hf1
      exact ⟨blk1, hb1, hk1, hm3_none_of_m2_none_lt b hb2n (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hb1) hn12)⟩
    · have hnf1 : ¬ f1 b := by
        intro hf1
        obtain ⟨_, _, _, hm2n⟩ := hfr12 b hf1
        obtain ⟨blk2, hm2s, _⟩ := hfr23 b hf2
        rw [hm2n] at hm2s; cases hm2s
      obtain ⟨blk2, hm2s, hk2, hm3n⟩ := hfr23 b hf2
      cases hm1b : m1.blocks b with
      | none => simp [hm1b] at hs1
      | some blk1 =>
        have hmeta : BlockMetaEq blk1 blk2 := by
          by_cases htm1 : TouchesBlock mr1 b ∨ mb1 b
          · obtain ⟨blk2', hb2', hm', _⟩ := hm12 b blk1 hm1b htm1 hnf1
            rw [hm2s] at hb2'
            have hbeq := Option.some.inj hb2'; subst hbeq; exact hm'
          · have hnot1 := not_or.mp htm1
            have heq := hp12 b (by simp [hm1b]) hnot1.1 hnot1.2 hnf1
            rw [heq, hm1b] at hm2s
            have hbeq := Option.some.inj hm2s; subst hbeq; exact BlockMetaEq.refl blk1
        exact ⟨blk1, by simp, hmeta.2.2.2.1.symm.trans hk2, hm3n⟩
  · intro b blk3 hb1n hb3s
    cases hm2b : m2.blocks b with
    | none =>
      obtain ⟨hge2, hlt3, hkind⟩ := hal23 b blk3 hm2b hb3s
      refine ⟨Nat.le_trans hn12 hge2, hlt3, ?_⟩
      exact hkind.imp id fun ⟨ha2, hk, hp⟩ => ⟨Or.inr ha2, hk, hp⟩
    | some blk2 =>
      obtain ⟨hge1, hlt2, hkind⟩ := hal12 b blk2 hb1n hm2b
      have hnf2 : ¬ f2 b := by
        intro hf2
        obtain ⟨_, _, _, hm3n⟩ := hfr23 b hf2
        rw [hb3s] at hm3n; cases hm3n
      have hmeta : BlockMetaEq blk2 blk3 := by
        by_cases htm2 : TouchesBlock mr2 b ∨ mb2 b
        · obtain ⟨blk3', hb3', hm', _⟩ := hm23 b blk2 hm2b htm2 hnf2
          rw [hb3s] at hb3'
          have hbeq := Option.some.inj hb3'; subst hbeq; exact hm'
        · have hnot2 := not_or.mp htm2
          have heq := hp23 b (by simp [hm2b]) hnot2.1 hnot2.2 hnf2
          rw [heq, hm2b] at hb3s
          have hbeq := Option.some.inj hb3s; subst hbeq; exact BlockMetaEq.refl blk2
      refine ⟨hge1, Nat.lt_of_lt_of_le hlt2 hn23, ?_⟩
      rcases hkind with ⟨hk, hp⟩ | ⟨ha1, hk, hp⟩
      · exact Or.inl ⟨hmeta.2.2.2.1.trans hk, hmeta.2.2.1.trans hp⟩
      · exact Or.inr ⟨Or.inl ⟨ha1, hnf2⟩, hmeta.2.2.2.1.trans hk, hmeta.2.2.1.trans hp⟩

theorem LocalEffect.of_roExt {m m' : Mem} {os : OSState} (hro : ROExt m m') :
    LocalEffect m m' os os [] (fun _ => False) (fun _ => False) (fun _ => False) := by
  refine ⟨hro.1, rfl, ?_, ?_, fun _ hf => False.elim hf, ?_⟩
  · intro b hs _ _ _
    cases hm : m.blocks b with
    | none => simp [hm] at hs
    | some blk => exact (hro.2.1 b (lt_nextBlock_of_some hm)).trans hm
  · intro b _ _ htm _
    rcases htm with ⟨_, hmem, _⟩ | h
    · cases hmem
    · cases h
  · intro b blk hn hs
    by_cases hlt : b < m.nextBlock
    · rw [hro.2.1 b hlt, hn] at hs; cases hs
    · have hge : m.nextBlock ≤ b := Nat.le_of_not_lt hlt
      exact ⟨hge, lt_nextBlock_of_some hs, Or.inl (hro.2.2 b blk hge hs)⟩

theorem OSLocalEffect.of_roExt {m m' : Mem} {os : OSState} (hro : ROExt m m') :
    OSLocalEffect m m' os os [] (fun _ => False) (fun _ => False) (fun _ => False) :=
  (LocalEffect.of_roExt hro).to_osLocalEffect

theorem LocalEffect.of_memUnchanged {m m' : Mem} {os : OSState}
    (hle : m.nextBlock ≤ m'.nextBlock) (hblks : ∀ b, m'.blocks b = m.blocks b) :
    LocalEffect m m' os os [] (fun _ => False) (fun _ => False) (fun _ => False) :=
  ⟨hle, rfl,
   fun b _ _ _ _ => hblks b,
   fun _ _ _ htm _ => False.elim (by rcases htm with ⟨_, hmem, _⟩ | h; cases hmem; cases h),
   fun _ hf => False.elim hf,
   fun b _ hn hs => False.elim (by rw [hblks b, hn] at hs; cases hs)⟩

theorem OSLocalEffect.of_memUnchanged {m m' : Mem} {os : OSState}
    (hle : m.nextBlock ≤ m'.nextBlock) (hblks : ∀ b, m'.blocks b = m.blocks b) :
    OSLocalEffect m m' os os [] (fun _ => False) (fun _ => False) (fun _ => False) :=
  (LocalEffect.of_memUnchanged hle hblks).to_osLocalEffect

theorem LocalEffect.of_memMutRange {m m' : Mem} {os : OSState} {b : BlockId} {lo hi : Nat}
    (hmr : MemMutRange m m' b lo hi) (hblk : (m.blocks b).isSome = true) :
    LocalEffect m m' os os [(b, lo, hi)] (fun _ => False) (fun _ => False) (fun _ => False) := by
  refine ⟨hmr.1, rfl, ?_, ?_, fun _ hf => False.elim hf, ?_⟩
  · intro b' _ hnt _ _
    have hne : b' ≠ b := fun heq => hnt ⟨(b, lo, hi), List.mem_singleton_self _, heq.symm⟩
    exact hmr.2.1 b' hne
  · intro b' blk hb htm _
    rcases htm with ⟨r, hr, hrb⟩ | hf
    · simp only [List.mem_singleton] at hr
      subst hr
      dsimp only at hrb
      subst hrb
      obtain ⟨blk', hb', hmeta, hbytes⟩ := hmr.2.2 blk hb
      refine ⟨blk', hb', hmeta, fun _ i hni => ?_⟩
      exact hbytes i (by
        by_cases hlt : i < lo
        · exact Or.inl hlt
        · by_cases hge : hi ≤ i
          · exact Or.inr hge
          · exfalso
            exact hni ⟨(b, lo, hi), List.mem_singleton_self _, rfl,
              Nat.le_of_not_lt hlt, Nat.lt_of_not_ge hge⟩)
    · cases hf
  · intro b' blk hn hs
    have hne : b' ≠ b := by
      intro heq; subst heq; rw [hn] at hblk; cases hblk
    rw [hmr.2.1 b' hne, hn] at hs
    cases hs

theorem LocalEffect.to_memMutRange {m m' : Mem} {os os' : OSState} {b : BlockId} {lo hi : Nat}
    (h : LocalEffect m m' os os' [(b, lo, hi)] (fun _ => False) (fun _ => False) (fun _ => False))
    (hnone : ∀ b', m.blocks b' = none → m'.blocks b' = none) :
    MemMutRange m m' b lo hi := by
  rcases h with ⟨hnext, _, hpres, hmut, _, _⟩
  refine ⟨hnext, ?_, ?_⟩
  · intro b' hne
    cases hm : m.blocks b' with
    | none => exact hnone b' hm
    | some blk =>
      have hnt : ¬ TouchesBlock [(b, lo, hi)] b' := by
        rintro ⟨r, hr, hrb⟩
        simp only [List.mem_singleton] at hr; subst hr
        exact hne hrb.symm
      rw [hpres b' (by simp [hm]) hnt id id, hm]
  · intro blk hb
    obtain ⟨blk', hb', hmeta, hbytes⟩ := hmut b blk hb
      (Or.inl ⟨(b, lo, hi), List.mem_singleton_self _, rfl⟩) id
    refine ⟨blk', hb', hmeta, fun i hi_out => ?_⟩
    refine hbytes id i ?_
    rintro ⟨r, hr, _, h1, h2⟩
    simp only [List.mem_singleton] at hr; subst hr
    dsimp only at h1 h2
    omega

theorem OSLocalEffect.post_ext {m m1 m2 : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (h : OSLocalEffect m m1 os os' mr mb a f) :
    OSLocalEffect m m2 os os' mr mb a f := by
  rcases h with ⟨hn, he, hbud, hstr, hp, hm, hew, hfr, hdr, hal⟩
  refine ⟨Nat.le_trans hn hle, he, hbud, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hstr with heq | ⟨bid, blk, h1, h2, h3, h4, h5, h6, h7, h8⟩
    · exact Or.inl heq
    · exact Or.inr ⟨bid, blk, h1, h2, (hblks bid).trans h3, h4, Nat.lt_of_lt_of_le h5 hle, h6, h7,
        fun old oblk ho hmo => (hblks old).trans (h8 old oblk ho hmo)⟩
  · intro b hs hnt hnm hnf hne hse
    rw [hblks b]; exact hp b hs hnt hnm hnf hne hse
  · intro b blk hb hne htm hnf hse
    obtain ⟨blk', hb', hm', hbytes⟩ := hm b blk hb hne htm hnf hse
    exact ⟨blk', (hblks b).trans hb', hm', hbytes⟩
  · intro eblk he hnf hse
    obtain ⟨eblk', he', hm'⟩ := hew eblk he hnf hse
    exact ⟨eblk', (hblks os.errnoBlk).trans he', hm'⟩
  · intro b hf
    obtain ⟨blk, hb, hk, hnone⟩ := hfr b hf
    exact ⟨blk, hb, hk, (hblks b).trans hnone⟩
  · intro b blk hb hnone
    exact hdr b blk hb (by simpa [hblks b] using hnone)
  · intro b blk hn hs
    rw [hblks b] at hs
    obtain ⟨h1, h2, hdisj⟩ := hal b blk hn hs
    exact ⟨h1, Nat.lt_of_lt_of_le h2 hle, hdisj⟩

theorem LocalEffect.post_ext {m m1 m2 : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (h : LocalEffect m m1 os os' mr mb a f) :
    LocalEffect m m2 os os' mr mb a f := by
  rcases h with ⟨hn, he, hp, hm, hfr, hal⟩
  refine ⟨Nat.le_trans hn hle, he, ?_, ?_, ?_, ?_⟩
  · intro b hs hnt hnm hnf
    rw [hblks b]; exact hp b hs hnt hnm hnf
  · intro b blk hb htm hnf
    obtain ⟨blk', hb', hm', hbytes⟩ := hm b blk hb htm hnf
    exact ⟨blk', (hblks b).trans hb', hm', hbytes⟩
  · intro b hf
    obtain ⟨blk, hb, hk, hnone⟩ := hfr b hf
    exact ⟨blk, hb, hk, (hblks b).trans hnone⟩
  · intro b blk hn hs
    rw [hblks b] at hs
    obtain ⟨h1, h2, hdisj⟩ := hal b blk hn hs
    exact ⟨h1, Nat.lt_of_lt_of_le h2 hle, hdisj⟩

theorem OSLocalEffect.post_stack {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    {bs : List BlockId}
    (h : OSLocalEffect m m' os os' mr mb a f)
    (hdisj : ∀ b ∈ bs, ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ f b ∧ b ≠ os.errnoBlk ∧ os.strerrorBlk ≠ some b)
    (hstr_ns : ∀ sb sblk, os.strerrorBlk = some sb → m.blocks sb = some sblk → sblk.kind ≠ .stack) :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  rcases h with ⟨hnext, _, _, hstr, hp, hm, hew, hfr, hdr, _⟩
  refine ⟨hnext, ?_, ?_⟩
  · intro b hb blk hbm _
    obtain ⟨hnt, hnm, hnf, hne, hns⟩ := hdisj b hb
    rw [hp b (by simp [hbm]) hnt hnm hnf hne (fun hs => False.elim (hns hs)), hbm]
  · intro b blk hbm hk
    have hnf : ¬ f b := by
      intro hf
      obtain ⟨blk0, hb0, hk0, _⟩ := hfr b hf
      rw [hbm] at hb0; cases hb0; rw [hk] at hk0; cases hk0
    have hse : os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk := by
      intro hsb
      exfalso
      exact hstr_ns b blk hsb hbm hk
    by_cases hne : b = os.errnoBlk
    · subst hne
      obtain ⟨eblk', he', hmeta, _⟩ := hew blk hbm hnf (by intro hsb; exact False.elim (hstr_ns _ blk hsb hbm hk))
      exact ⟨eblk', he', hmeta.2.2.2.1.trans hk⟩
    · by_cases htm : TouchesBlock mr b ∨ mb b
      · obtain ⟨blk', hb', hmeta, _⟩ := hm b blk hbm hne htm hnf hse
        exact ⟨blk', hb', hmeta.2.2.2.1.trans hk⟩
      · have hnot := not_or.mp htm
        have heq := hp b (by simp [hbm]) hnot.1 hnot.2 hnf hne hse
        exact ⟨blk, heq.trans hbm, hk⟩

theorem LocalEffect.post_stack {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    {bs : List BlockId}
    (h : LocalEffect m m' os os' mr mb a f)
    (hdisj : ∀ b ∈ bs, ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ f b) :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  rcases h with ⟨hnext, _, hp, hm, hfr, _⟩
  refine ⟨hnext, ?_, ?_⟩
  · intro b hb blk hbm _
    obtain ⟨hnt, hnm, hnf⟩ := hdisj b hb
    rw [hp b (by simp [hbm]) hnt hnm hnf, hbm]
  · intro b blk hbm hk
    have hnf : ¬ f b := by
      intro hf
      obtain ⟨blk0, hb0, hk0, _⟩ := hfr b hf
      rw [hbm] at hb0; cases hb0; rw [hk] at hk0; cases hk0
    by_cases htm : TouchesBlock mr b ∨ mb b
    · obtain ⟨blk', hb', hmeta, _⟩ := hm b blk hbm htm hnf
      exact ⟨blk', hb', hmeta.2.2.2.1.trans hk⟩
    · have hnot := not_or.mp htm
      have heq := hp b (by simp [hbm]) hnot.1 hnot.2 hnf
      exact ⟨blk, heq.trans hbm, hk⟩

theorem OSLocalEffect.post_drop {m_clean m m_after : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (h : OSLocalEffect m m_after os os' mr mb a f)
    (hf_disj : ∀ b ∈ bs, ¬ f b) :
    OSLocalEffect m_clean (dropBlks m_after bs) os os' mr mb a f := by
  rcases h with ⟨hnext, herr, hbud, hstr, hp, hm, hew, hfr, hdr, hal⟩
  refine ⟨Nat.le_trans hslot.next_le (by rw [dropBlks_nextBlock]; exact hnext), herr, hbud, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hstr with heq | ⟨bid, blk, h1, h2, h3, h4, h5, h6, h7, h8⟩
    · exact Or.inl heq
    · have hnot_bid : bid ∉ bs := hslot.not_mem_of_ge h4
      refine Or.inr ⟨bid, blk, h1, ?_, ?_, Nat.le_trans hslot.next_le h4,
        by rw [dropBlks_nextBlock]; exact h5, h6, h7, ?_⟩
      · rw [← hslot.agree bid hnot_bid, h2]
      · rw [dropBlks_blocks_not_mem m_after bs hnot_bid, h3]
      · intro old oblk ho hco
        have hnot_old := hslot.not_mem_of_some hco
        rw [dropBlks_blocks_not_mem m_after bs hnot_old]
        exact h8 old oblk ho (hslot.blocks_eq_of_some hco)
  · intro b hsc hnt hnm hnf hne hse
    have hnot : b ∉ bs := hslot.not_mem_of_isSome hsc
    rw [dropBlks_blocks_not_mem m_after bs hnot, ← hslot.agree b hnot]
    exact hp b (by rwa [hslot.agree b hnot]) hnt hnm hnf hne hse
  · intro b blk hbc hne htm hnf hse
    have hnot : b ∉ bs := hslot.not_mem_of_some hbc
    rw [dropBlks_blocks_not_mem m_after bs hnot]
    exact hm b blk (hslot.blocks_eq_of_some hbc) hne htm hnf hse
  · intro eblk hec hnf hse
    have hnot : os.errnoBlk ∉ bs := hslot.not_mem_of_some hec
    rw [dropBlks_blocks_not_mem m_after bs hnot]
    exact hew eblk (hslot.blocks_eq_of_some hec) hnf hse
  · intro b hf
    have hnot : b ∉ bs := fun hmem => hf_disj b hmem hf
    obtain ⟨blk, hb, hk, hnone⟩ := hfr b hf
    rw [hslot.agree b hnot] at hb
    rw [← dropBlks_blocks_not_mem m_after bs hnot] at hnone
    exact ⟨blk, hb, hk, hnone⟩
  · intro b blk hbc hdrop_none
    have hnot : b ∉ bs := hslot.not_mem_of_some hbc
    rw [dropBlks_blocks_not_mem m_after bs hnot] at hdrop_none
    exact hdr b blk (hslot.blocks_eq_of_some hbc) hdrop_none
  · intro b blk hcn hdrop_some
    by_cases hmem : b ∈ bs
    · rw [dropBlks_blocks_mem m_after bs hmem] at hdrop_some; cases hdrop_some
    · rw [dropBlks_blocks_not_mem m_after bs hmem] at hdrop_some
      have hmn : m.blocks b = none := by rw [hslot.agree b hmem, hcn]
      obtain ⟨hge, hlt, hkind⟩ := hal b blk hmn hdrop_some
      exact ⟨Nat.le_trans hslot.next_le hge, by rw [dropBlks_nextBlock]; exact hlt, hkind⟩

theorem LocalEffect.post_drop {m_clean m m_after : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (h : LocalEffect m m_after os os' mr mb a f)
    (hf_disj : ∀ b ∈ bs, ¬ f b) :
    LocalEffect m_clean (dropBlks m_after bs) os os' mr mb a f := by
  rcases h with ⟨hnext, hos, hp, hm, hfr, hal⟩
  refine ⟨Nat.le_trans hslot.next_le (by rw [dropBlks_nextBlock]; exact hnext), hos, ?_, ?_, ?_, ?_⟩
  · intro b hsc hnt hnm hnf
    have hnot : b ∉ bs := hslot.not_mem_of_isSome hsc
    rw [dropBlks_blocks_not_mem m_after bs hnot, ← hslot.agree b hnot]
    exact hp b (by rwa [hslot.agree b hnot]) hnt hnm hnf
  · intro b blk hbc htm hnf
    have hnot : b ∉ bs := hslot.not_mem_of_some hbc
    rw [dropBlks_blocks_not_mem m_after bs hnot]
    exact hm b blk (hslot.blocks_eq_of_some hbc) htm hnf
  · intro b hf
    have hnot : b ∉ bs := fun hmem => hf_disj b hmem hf
    obtain ⟨blk, hb, hk, hnone⟩ := hfr b hf
    rw [hslot.agree b hnot] at hb
    rw [← dropBlks_blocks_not_mem m_after bs hnot] at hnone
    exact ⟨blk, hb, hk, hnone⟩
  · intro b blk hcn hdrop_some
    by_cases hmem : b ∈ bs
    · rw [dropBlks_blocks_mem m_after bs hmem] at hdrop_some; cases hdrop_some
    · rw [dropBlks_blocks_not_mem m_after bs hmem] at hdrop_some
      have hmn : m.blocks b = none := by rw [hslot.agree b hmem, hcn]
      obtain ⟨hge, hlt, hkind⟩ := hal b blk hmn hdrop_some
      exact ⟨Nat.le_trans hslot.next_le hge, by rw [dropBlks_nextBlock]; exact hlt, hkind⟩

theorem ROExt.post_stack_drop {bs : List BlockId} {m_clean m m_after : Mem}
    (hslot : StackSlotExt bs m_clean m) (hro : ROExt m m_after) :
    ROExt m_clean (dropBlks m_after bs) := by
  refine ⟨Nat.le_trans hslot.next_le (by rw [dropBlks_nextBlock]; exact hro.1), ?_, ?_⟩
  · intro b hlt
    by_cases hm : b ∈ bs
    · rw [dropBlks_blocks_mem m_after bs hm, hslot.abs_clean b hm]
    · rw [dropBlks_blocks_not_mem m_after bs hm, hro.2.1 b (Nat.lt_of_lt_of_le hlt hslot.next_le), hslot.agree b hm]
  · intro b blk hge hdrop
    by_cases hm : b ∈ bs
    · rw [dropBlks_blocks_mem m_after bs hm] at hdrop; cases hdrop
    · rw [dropBlks_blocks_not_mem m_after bs hm] at hdrop
      have hge_m : m.nextBlock ≤ b := by
        by_cases hlt_m : m.nextBlock ≤ b
        · exact hlt_m
        · exfalso
          have hlt_m' := Nat.lt_of_not_ge hlt_m
          rw [hro.2.1 b hlt_m', hslot.agree b hm] at hdrop
          rw [m_clean.fresh b hge] at hdrop
          cases hdrop
      exact hro.2.2 b blk hge_m hdrop

theorem ROExt.stack_pres {m m' : Mem} (hro : ROExt m m') :
    m.nextBlock ≤ m'.nextBlock ∧
    ∀ b blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk :=
  ⟨hro.1, fun b blk hb _ => by rw [hro.2.1 b (lt_nextBlock_of_some hb), hb]⟩

/-! ## 3. Local-Footprint Wrappers over `CallSpec.of_vcFn_frame` / `CallSafeSpec.of_vcFnSafe*_frame` -/

/-- Build a terminating `CallSpec` using bundled `StackSlotExt` hypotheses for `pre_mono`,
`post_stack`, and `post_drop`. -/
noncomputable def CallSpec.of_vcFn_local {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (specs : SpecEnv prog cfg ext) (fn : FnDef) (annBody : AnnStmt)
    (pre : Mem → OSState → List Val → Prop)
    (post : Mem → OSState → List Val → Val → Mem → OSState → Prop)
    (hfn : prog.fns fn.name = some fn)
    (herase : annBody.erase = fn.body)
    (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret_ty : fn.retTy.isVoid = false ∨
      (fn.retTy = .void ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' → rv = .void))
    (hpost_ext : ∀ {m0 m1 m2 : Mem} {os0 os' : OSState} {args : List Val} {rv : Val},
      m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      post m0 os0 args rv m1 os' → post m0 os0 args rv m2 os')
    (hpre_mono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → pre m os args)
    (hpost_stack : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → post m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧
      (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
        ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack))
    (hpost_drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → post m os args rv m_after os' →
      post m_clean os args rv (dropBlks m_after bs) os')
    (hvc : vcFn prog cfg specs fn annBody pre post)
    (cert : internalContractOK fn = true := by first | assumption | rfl) :
    CallSpec prog cfg ext :=
  CallSpec.of_vcFn_frame specs fn annBody pre post hfn herase hsc hret_ty
    (fun _ _ _ _ _ _ _ hle hblks hp => hpost_ext hle hblks hp)
    (fun _ h1 h2 h3 h4 h5 => hpre_mono ⟨h1, h2, h3, h4, h5⟩)
    (fun _ h1 h2 h3 h4 h5 => hpost_stack ⟨h1, h2, h3, h4, h5⟩)
    (fun _ h1 h2 h3 h4 h5 => hpost_drop ⟨h1, h2, h3, h4, h5⟩)
    hvc

/-- Build a conditionally terminating `CallSafeSpec` using bundled `StackSlotExt` hypotheses. -/
noncomputable def CallSafeSpec.of_vcFnSafeSplit_local {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (specs : SafeSpecEnv prog cfg ext) (fn : FnDef) (annSafe annTerm : AnnStmt)
    (pre : Mem → OSState → List Val → Prop)
    (post : Mem → OSState → List Val → Val → Mem → OSState → Prop)
    (hfn : prog.fns fn.name = some fn)
    (heraseSafe : annSafe.erase = fn.body)
    (heraseTerm : annTerm.erase = fn.body)
    (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret_ty : fn.retTy.isVoid = false ∨
      (fn.retTy = .void ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' → rv = .void))
    (hpost_ext : ∀ {m0 m1 m2 : Mem} {os0 os' : OSState} {args : List Val} {rv : Val},
      m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      post m0 os0 args rv m1 os' → post m0 os0 args rv m2 os')
    (hpre_mono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → pre m os args)
    (hpost_stack : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → post m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧
      (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
        ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack))
    (hpost_drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → post m os args rv m_after os' →
      post m_clean os args rv (dropBlks m_after bs) os')
    (hvc : vcFnSafeSplit prog cfg specs fn annSafe annTerm pre post)
    (cert : internalContractOK fn = true := by first | assumption | rfl) :
    CallSafeSpec prog cfg ext :=
  CallSafeSpec.of_vcFnSafeSplit_frame specs fn annSafe annTerm pre post
    hfn heraseSafe heraseTerm hsc hret_ty
    (fun _ _ _ _ _ _ _ hle hblks hp => hpost_ext hle hblks hp)
    (fun _ h1 h2 h3 h4 h5 => hpre_mono ⟨h1, h2, h3, h4, h5⟩)
    (fun _ h1 h2 h3 h4 h5 => hpost_stack ⟨h1, h2, h3, h4, h5⟩)
    (fun _ h1 h2 h3 h4 h5 => hpost_drop ⟨h1, h2, h3, h4, h5⟩)
    hvc

/-- Build a conditionally terminating `CallSafeSpec` from a single `vcFnSafe` proof using bundled
`StackSlotExt` hypotheses. -/
noncomputable def CallSafeSpec.of_vcFnSafe_local {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (specs : SafeSpecEnv prog cfg ext) (fn : FnDef) (annBody : AnnStmt)
    (pre : Mem → OSState → List Val → Prop)
    (post : Mem → OSState → List Val → Val → Mem → OSState → Prop)
    (hfn : prog.fns fn.name = some fn)
    (herase : annBody.erase = fn.body)
    (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret_ty : fn.retTy.isVoid = false ∨
      (fn.retTy = .void ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' → rv = .void))
    (hpost_ext : ∀ {m0 m1 m2 : Mem} {os0 os' : OSState} {args : List Val} {rv : Val},
      m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      post m0 os0 args rv m1 os' → post m0 os0 args rv m2 os')
    (hpre_mono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → pre m os args)
    (hpost_stack : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → post m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧
      (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
        ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack))
    (hpost_drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → post m os args rv m_after os' →
      post m_clean os args rv (dropBlks m_after bs) os')
    (hvc : vcFnSafe prog cfg specs fn annBody pre post)
    (cert : internalContractOK fn = true := by first | assumption | rfl) :
    CallSafeSpec prog cfg ext :=
  CallSafeSpec.of_vcFnSafe_frame specs fn annBody pre post hfn herase hsc hret_ty
    (fun _ _ _ _ _ _ _ hle hblks hp => hpost_ext hle hblks hp)
    (fun _ h1 h2 h3 h4 h5 => hpre_mono ⟨h1, h2, h3, h4, h5⟩)
    (fun _ h1 h2 h3 h4 h5 => hpost_stack ⟨h1, h2, h3, h4, h5⟩)
    (fun _ h1 h2 h3 h4 h5 => hpost_drop ⟨h1, h2, h3, h4, h5⟩)
    hvc

/-! ## 4. Zlib-Agnostic `ContLift`, `RunStateLift`, and `WPTermFnSpec.to_callSpec` -/

private theorem castVal_idem_local {m1 m2 : Mem} {ty : CTy} {v cv : Val}
    (h : Sem.castVal m1 ty v = some cv) : Sem.castVal m2 ty cv = some cv := by
  unfold Sem.castVal at h ⊢
  by_cases hv : ty.unqual.isVoid = true
  · simp only [hv, ↓reduceIte, Option.some.injEq] at h ⊢; exact h
  · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hk : ty.unqual.intKind? with
    | some k =>
      simp only [hk] at h ⊢
      cases v with
      | int k1 bv1 =>
        simp only [Option.some.injEq] at h; subst h
        have hself := castVal_int_self m2 k
          (BitVec.ofInt k.bits (if k1.signed then bv1.toInt else (bv1.toNat : Int)))
        unfold Sem.castVal at hself
        simp [CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast] at hself ⊢
        exact hself
      | null =>
        simp only [Option.some.injEq] at h; subst h
        have hself := castVal_int_self m2 k 0
        unfold Sem.castVal at hself
        simp [CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast] at hself ⊢
      | ptr b off =>
        cases ha : m1.addrOf b off with
        | none => simp [ha] at h
        | some a =>
          simp only [ha, Option.map_some, Option.some.injEq] at h; subst h
          have hself := castVal_int_self m2 k (BitVec.ofNat k.bits a.toNat)
          unfold Sem.castVal at hself
          simp [CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast] at hself ⊢
          exact hself
      | void | undef | fnPtr _ | vaList _ => simp at h
    | none =>
      simp only [hk] at h ⊢
      cases hu : ty.unqual <;> simp only [hu] at h ⊢
      all_goals
        cases v with
        | int _ bv =>
          first
          | (by_cases hz : bv.toNat = 0 <;> simp [hz] at h <;> subst h <;> rfl)
          | (rename_i fk _; cases fk <;> cases h <;>
              (apply congrArg Option.some; apply congrArg (Val.int _); apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; exact Nat.mod_mod _ _))
        | vaList b => cases b <;> simp at h <;> subst h <;> rfl
        | void | undef | null | ptr _ _ | fnPtr _ => simp at h <;> subst h <;> rfl

private theorem unqual_idem_local : ∀ t : CTy, t.unqual.unqual = t.unqual
  | .const_ t | .typedef _ t => unqual_idem_local t
  | .void | .int _ | .ptr _ | .array _ _ | .structTy _ | .unionTy _
  | .anonStruct _ | .anonUnion _ | .enumTy _ _ | .fnPtr _ _ _ | .vaList | .bitField _ _ _
  | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => rfl

private theorem castVal_undef_none_local {m : Mem} {ty : CTy} (hnot : ty.isVoid = false) :
    Sem.castVal m ty .undef = none := by
  have hnotu : ty.unqual.isVoid = false := by
    unfold CTy.isVoid at hnot ⊢; rw [unqual_idem_local]; exact hnot
  unfold Sem.castVal
  simp only [hnotu, Bool.false_eq_true, ↓reduceIte]
  cases hk : ty.unqual.intKind? with
  | some k => rfl
  | none =>
    cases hu : ty.unqual <;> simp only [hu, CTy.intKind?] at hk <;> try cases hk
    all_goals first | rfl | (rename_i fk; cases fk <;> rfl)

/-- Continuation correspondence between a standalone call execution (`base = .stop rt`) and
an arbitrary caller continuation (`k`). -/
inductive ContLift (env : Env) (blks : List BlockId) (rt : CTy) (fnBody : CStmt)
    (fs : List Sem.ExprFrame) (ctx : Sem.ExprCtx) (k : Sem.Cont) :
    Sem.Cont → Sem.Cont → Prop where
  | base :
      ContLift env blks rt fnBody fs ctx k
        (.callFrame [] [] rt fnBody [] .returnVal (.stop rt))
        (.callFrame env blks rt fnBody fs ctx k)
  | stmts {ss : List CStmt} {k1 k2 : Sem.Cont} :
      ContLift env blks rt fnBody fs ctx k k1 k2 →
      ContLift env blks rt fnBody fs ctx k (.stmts ss k1) (.stmts ss k2)
  | blockEnd {se : Env} {sb : List BlockId} {k1 k2 : Sem.Cont} :
      ContLift env blks rt fnBody fs ctx k k1 k2 →
      ContLift env blks rt fnBody fs ctx k (.blockEnd se sb k1) (.blockEnd se sb k2)
  | loop {c? stp? : Option CExpr} {body : CStmt} {isDo : Bool} {k1 k2 : Sem.Cont} :
      ContLift env blks rt fnBody fs ctx k k1 k2 →
      ContLift env blks rt fnBody fs ctx k (.loop c? stp? body isDo k1) (.loop c? stp? body isDo k2)
  | switchCont {k1 k2 : Sem.Cont} :
      ContLift env blks rt fnBody fs ctx k k1 k2 →
      ContLift env blks rt fnBody fs ctx k (.switchCont k1) (.switchCont k2)
  | callFrame {re : Env} {rb : List BlockId} {rt' : CTy} {fb' : CStmt}
      {fs' : List Sem.ExprFrame} {ctx' : Sem.ExprCtx} {k1 k2 : Sem.Cont} :
      ContLift env blks rt fnBody fs ctx k k1 k2 →
      ContLift env blks rt fnBody fs ctx k
        (.callFrame re rb rt' fb' fs' ctx' k1) (.callFrame re rb rt' fb' fs' ctx' k2)

theorem ContLift.topRetTy {env : Env} {blks : List BlockId} {rt : CTy} {fnBody : CStmt}
    {fs : List Sem.ExprFrame} {ctx : Sem.ExprCtx} {k k1 k2 : Sem.Cont}
    (hk : ContLift env blks rt fnBody fs ctx k k1 k2) :
    k1.topRetTy = k2.topRetTy := by
  induction hk with
  | base => rfl
  | stmts _ ih | blockEnd _ ih | loop _ ih | switchCont _ ih => exact ih
  | callFrame _ => rfl

private theorem ContLift.unwindReturn {env : Env} {blks : List BlockId} {rt : CTy} {fnBody : CStmt}
    {fs : List Sem.ExprFrame} {ctx : Sem.ExprCtx} {k : Sem.Cont}
    (m : Mem) (b : List BlockId) {k1 k2 : Sem.Cont}
    (hk : ContLift env blks rt fnBody fs ctx k k1 k2) :
    (∃ m', Sem.unwindReturn m b k1 = some ([], [], rt, m', [], .returnVal, .stop rt) ∧
        Sem.unwindReturn m b k2 = some (env, blks, rt, m', fs, ctx, k) ∧
        k1.topRetTy = rt ∧ k2.topRetTy = rt) ∨
    (∃ re rb rt' m' fs' ctx' k1' k2',
      ContLift env blks rt fnBody fs ctx k k1' k2' ∧
      Sem.unwindReturn m b k1 = some (re, rb, rt', m', fs', ctx', k1') ∧
      Sem.unwindReturn m b k2 = some (re, rb, rt', m', fs', ctx', k2')) := by
  induction hk generalizing m b with
  | base => exact Or.inl ⟨m.freeStack b, rfl, rfl, rfl, rfl⟩
  | stmts _ ih | loop _ ih | switchCont _ ih => exact ih m b
  | blockEnd _ ih => exact ih (m.freeStack b) _
  | callFrame hrest =>
    exact Or.inr ⟨_, _, _, m.freeStack b, _, _, _, _, hrest, rfl, rfl⟩

private theorem ContLift.unwindBreak {env : Env} {blks : List BlockId} {rt : CTy} {fnBody : CStmt}
    {fs : List Sem.ExprFrame} {ctx : Sem.ExprCtx} {k : Sem.Cont}
    (m : Mem) (e : Env) (b : List BlockId) {k1 k2 : Sem.Cont}
    (hk : ContLift env blks rt fnBody fs ctx k k1 k2) :
    (Sem.unwindBreak m e b k1 = none ∧ Sem.unwindBreak m e b k2 = none) ∨
    (∃ e' b' m' k1' k2',
      ContLift env blks rt fnBody fs ctx k k1' k2' ∧
      Sem.unwindBreak m e b k1 = some (e', b', m', k1') ∧
      Sem.unwindBreak m e b k2 = some (e', b', m', k2')) := by
  induction hk generalizing m e b with
  | base | callFrame _ => exact Or.inl ⟨rfl, rfl⟩
  | stmts _ ih => exact ih m e b
  | blockEnd _ ih => exact ih (m.freeStack b) _ _
  | loop hrest | switchCont hrest =>
    exact Or.inr ⟨e, b, m, _, _, hrest, rfl, rfl⟩

private theorem ContLift.unwindContinue {env : Env} {blks : List BlockId} {rt : CTy} {fnBody : CStmt}
    {fs : List Sem.ExprFrame} {ctx : Sem.ExprCtx} {k : Sem.Cont}
    (m : Mem) (e : Env) (b : List BlockId) {k1 k2 : Sem.Cont}
    (hk : ContLift env blks rt fnBody fs ctx k k1 k2) :
    (Sem.unwindContinue m e b k1 = none ∧ Sem.unwindContinue m e b k2 = none) ∨
    (∃ c? stp? body isDo e' b' m' k1' k2',
      ContLift env blks rt fnBody fs ctx k k1' k2' ∧
      Sem.unwindContinue m e b k1 = some (c?, stp?, body, isDo, e', b', m', k1') ∧
      Sem.unwindContinue m e b k2 = some (c?, stp?, body, isDo, e', b', m', k2')) := by
  induction hk generalizing m e b with
  | base | callFrame _ => exact Or.inl ⟨rfl, rfl⟩
  | stmts _ ih | switchCont _ ih => exact ih m e b
  | blockEnd _ ih => exact ih (m.freeStack b) _ _
  | loop hrest => exact Or.inr ⟨_, _, _, _, e, b, m, _, _, hrest, rfl, rfl⟩

private theorem findInStmts_nil (lbl : String) (e : Env) (b : List BlockId) (k : Sem.Cont) :
    Sem.findInStmts lbl e b k [] = none := rfl

private theorem findInStmts_cons (lbl : String) (e : Env) (b : List BlockId) (k : Sem.Cont)
    (hd : CStmt) (tl : List CStmt) :
    Sem.findInStmts lbl e b k (hd :: tl) =
      let k' := if tl.isEmpty then k else .stmts tl k
      match Sem.findInStmt lbl e b hd k' with
      | some res => some res
      | none => Sem.findInStmts lbl e b k tl := rfl

private theorem findInStmt_label (lbl : String) (e : Env) (b : List BlockId)
    (l : String) (body : CStmt) (k : Sem.Cont) :
    Sem.findInStmt lbl e b (.labelStmt l body) k =
      if l == lbl then some (body, e, b, k) else Sem.findInStmt lbl e b body k := rfl

private theorem findInStmt_block (lbl : String) (e : Env) (b : List BlockId)
    (ss : List CStmt) (k : Sem.Cont) :
    Sem.findInStmt lbl e b (.block ss) k = Sem.findInStmts lbl e [] (.blockEnd e b k) ss := rfl

private theorem findInStmt_if (lbl : String) (e : Env) (b : List BlockId)
    (c : CExpr) (t : CStmt) (f? : Option CStmt) (k : Sem.Cont) :
    Sem.findInStmt lbl e b (.ifStmt c t f?) k =
      match Sem.findInStmt lbl e b t k with
      | some res => some res
      | none => match f? with | some f => Sem.findInStmt lbl e b f k | none => none := by
  delta Sem.findInStmt CStmt.brecOn CStmt.brecOn.go Sem.findInStmt._f
  dsimp only
  cases f? <;> rfl

private theorem findInStmt_while (lbl : String) (e : Env) (b : List BlockId)
    (c : CExpr) (body : CStmt) (k : Sem.Cont) :
    Sem.findInStmt lbl e b (.whileStmt c body) k =
      Sem.findInStmt lbl e b body (.loop (some c) none body false k) := rfl

private theorem findInStmt_doWhile (lbl : String) (e : Env) (b : List BlockId)
    (body : CStmt) (c : CExpr) (k : Sem.Cont) :
    Sem.findInStmt lbl e b (.doWhileStmt body c) k =
      Sem.findInStmt lbl e b body (.loop (some c) none body true k) := rfl

private theorem findInStmt_for (lbl : String) (e : Env) (b : List BlockId)
    (i? : Option CExpr) (c? stp? : Option CExpr) (body : CStmt) (k : Sem.Cont) :
    Sem.findInStmt lbl e b (.forStmt i? c? stp? body) k =
      Sem.findInStmt lbl e b body (.loop c? stp? body false k) := rfl

private theorem findInStmt_switch (lbl : String) (e : Env) (b : List BlockId)
    (sc : CExpr) (body : CStmt) (k : Sem.Cont) :
    Sem.findInStmt lbl e b (.switchStmt sc body) k =
      Sem.findInStmt lbl e b body (.switchCont k) := rfl

private theorem findInStmt_case (lbl : String) (e : Env) (b : List BlockId)
    (v : Int) (body : CStmt) (k : Sem.Cont) :
    Sem.findInStmt lbl e b (.caseStmt v body) k = Sem.findInStmt lbl e b body k := rfl

private theorem findInStmt_default (lbl : String) (e : Env) (b : List BlockId)
    (body : CStmt) (k : Sem.Cont) :
    Sem.findInStmt lbl e b (.defaultStmt body) k = Sem.findInStmt lbl e b body k := rfl

mutual
private theorem findInStmts_lift {env : Env} {blks : List BlockId} {rt : CTy} {fnBody : CStmt}
    {fs : List Sem.ExprFrame} {ctx : Sem.ExprCtx} {k : Sem.Cont}
    (lbl : String) (e : Env) (b : List BlockId) {k1 k2 : Sem.Cont}
    (hk : ContLift env blks rt fnBody fs ctx k k1 k2) :
    ∀ ss, (Sem.findInStmts lbl e b k1 ss = none ∧ Sem.findInStmts lbl e b k2 ss = none) ∨
      (∃ s' e' b' k1' k2',
        ContLift env blks rt fnBody fs ctx k k1' k2' ∧
        Sem.findInStmts lbl e b k1 ss = some (s', e', b', k1') ∧
        Sem.findInStmts lbl e b k2 ss = some (s', e', b', k2'))
  | [] => Or.inl ⟨rfl, rfl⟩
  | hd :: tl => by
    rw [findInStmts_cons, findInStmts_cons]
    have hk' : ContLift env blks rt fnBody fs ctx k
        (if tl.isEmpty then k1 else .stmts tl k1)
        (if tl.isEmpty then k2 else .stmts tl k2) := by
      cases tl <;> simp [hk, ContLift.stmts]
    rcases findInStmt_lift lbl e b hk' hd with ⟨hn1, hn2⟩ | ⟨s', e', b', k1', k2', hk'', hs1, hs2⟩
    · simp only [hn1, hn2]
      exact findInStmts_lift lbl e b hk tl
    · simp only [hs1, hs2]
      exact Or.inr ⟨s', e', b', k1', k2', hk'', rfl, rfl⟩

private theorem findInStmt_lift {env : Env} {blks : List BlockId} {rt : CTy} {fnBody : CStmt}
    {fs : List Sem.ExprFrame} {ctx : Sem.ExprCtx} {k : Sem.Cont}
    (lbl : String) (e : Env) (b : List BlockId) {k1 k2 : Sem.Cont}
    (hk : ContLift env blks rt fnBody fs ctx k k1 k2) :
    ∀ s, (Sem.findInStmt lbl e b s k1 = none ∧ Sem.findInStmt lbl e b s k2 = none) ∨
      (∃ s' e' b' k1' k2',
        ContLift env blks rt fnBody fs ctx k k1' k2' ∧
        Sem.findInStmt lbl e b s k1 = some (s', e', b', k1') ∧
        Sem.findInStmt lbl e b s k2 = some (s', e', b', k2'))
  | .labelStmt l body => by
    rw [findInStmt_label, findInStmt_label]
    by_cases hl : l == lbl
    · simp only [hl, ↓reduceIte]; exact Or.inr ⟨body, e, b, k1, k2, hk, rfl, rfl⟩
    · simp only [hl, Bool.false_eq_true, ↓reduceIte]
      exact findInStmt_lift lbl e b hk body
  | .block ss => by
    rw [findInStmt_block, findInStmt_block]
    exact findInStmts_lift lbl e [] (ContLift.blockEnd hk) ss
  | .ifStmt _ t f? => by
    rw [findInStmt_if, findInStmt_if]
    rcases findInStmt_lift lbl e b hk t with ⟨hn1, hn2⟩ | ⟨s', e', b', k1', k2', hk', hs1, hs2⟩
    · simp only [hn1, hn2]
      cases f? with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some f => exact findInStmt_lift lbl e b hk f
    · simp only [hs1, hs2]
      exact Or.inr ⟨s', e', b', k1', k2', hk', rfl, rfl⟩
  | .whileStmt c body => by
    rw [findInStmt_while, findInStmt_while]
    exact findInStmt_lift lbl e b (ContLift.loop hk) body
  | .doWhileStmt body c => by
    rw [findInStmt_doWhile, findInStmt_doWhile]
    exact findInStmt_lift lbl e b (ContLift.loop hk) body
  | .forStmt _ c? stp? body => by
    rw [findInStmt_for, findInStmt_for]
    exact findInStmt_lift lbl e b (ContLift.loop hk) body
  | .switchStmt _ body => by
    rw [findInStmt_switch, findInStmt_switch]
    exact findInStmt_lift lbl e b (ContLift.switchCont hk) body
  | .caseStmt _ body => by
    rw [findInStmt_case, findInStmt_case]
    exact findInStmt_lift lbl e b hk body
  | .defaultStmt body => by
    rw [findInStmt_default, findInStmt_default]
    exact findInStmt_lift lbl e b hk body
  | .nop | .fallthrough | .expr _ | .decl _ | .decls _ | .breakStmt | .continueStmt | .gotoStmt _ | .returnStmt _ | .asmStmt _ _ _ _ =>
    Or.inl ⟨rfl, rfl⟩
end

private theorem ContLift.gotoInCont {env : Env} {blks : List BlockId} {rt : CTy} {fnBody : CStmt}
    {fs : List Sem.ExprFrame} {ctx : Sem.ExprCtx} {k : Sem.Cont}
    (lbl : String) (m : Mem) (e : Env) (b : List BlockId) {k1 k2 : Sem.Cont}
    (hk : ContLift env blks rt fnBody fs ctx k k1 k2) :
    (Sem.gotoInCont lbl m e b k1 = none ∧ Sem.gotoInCont lbl m e b k2 = none) ∨
    (∃ s' e' b' m' k1' k2',
      ContLift env blks rt fnBody fs ctx k k1' k2' ∧
      Sem.gotoInCont lbl m e b k1 = some (s', e', b', m', k1') ∧
      Sem.gotoInCont lbl m e b k2 = some (s', e', b', m', k2')) := by
  induction hk generalizing m e b with
  | base =>
    unfold Sem.gotoInCont
    rcases findInStmt_lift lbl e b ContLift.base fnBody with
      ⟨hn1, hn2⟩ | ⟨s', e', b', k1', k2', hk', hs1, hs2⟩
    · rw [hn1, hn2]; exact Or.inl ⟨rfl, rfl⟩
    · rw [hs1, hs2]; exact Or.inr ⟨s', e', b', m, k1', k2', hk', rfl, rfl⟩
  | @stmts ss _ _ hrest ih =>
    unfold Sem.gotoInCont
    rcases findInStmts_lift lbl e b hrest ss with
      ⟨hn1, hn2⟩ | ⟨s', e', b', k1', k2', hk', hs1, hs2⟩
    · rw [hn1, hn2]; exact ih m e b
    · rw [hs1, hs2]; exact Or.inr ⟨s', e', b', m, k1', k2', hk', rfl, rfl⟩
  | blockEnd _ ih => exact ih (m.freeStack b) _ _
  | @loop c? stp? body isDo _ _ hrest ih =>
    unfold Sem.gotoInCont
    rcases findInStmt_lift lbl e b (ContLift.loop hrest) body with
      ⟨hn1, hn2⟩ | ⟨s', e', b', k1', k2', hk', hs1, hs2⟩
    · rw [hn1, hn2]; exact ih m e b
    · rw [hs1, hs2]; exact Or.inr ⟨s', e', b', m, k1', k2', hk', rfl, rfl⟩
  | switchCont _ ih => exact ih m e b
  | @callFrame re rb rt' fb' fs' ctx' _ _ hrest =>
    unfold Sem.gotoInCont
    rcases findInStmt_lift lbl e b (ContLift.callFrame hrest) fb' with
      ⟨hn1, hn2⟩ | ⟨s', e', b', k1', k2', hk', hs1, hs2⟩
    · rw [hn1, hn2]; exact Or.inl ⟨rfl, rfl⟩
    · rw [hs1, hs2]; exact Or.inr ⟨s', e', b', m, k1', k2', hk', rfl, rfl⟩

/-- Run-state correspondence lifting standalone call termination to arbitrary caller continuations. -/
inductive RunStateLift (env : Env) (blks : List BlockId) (rt : CTy) (fnBody : CStmt)
    (fs : List Sem.ExprFrame) (ctx : Sem.ExprCtx) (k : Sem.Cont) :
    Sem.RunState → Sem.RunState → Prop where
  | inside {ctrl : Sem.Control} {e : Env} {b : List BlockId} {m : Mem} {os : OSState} {k1 k2 : Sem.Cont} :
      ContLift env blks rt fnBody fs ctx k k1 k2 →
      RunStateLift env blks rt fnBody fs ctx k
        (.running ctrl e b m os k1) (.running ctrl e b m os k2)
  | exitedVoid {m' : Mem} {os' : OSState} {rty : CTy} :
      rt.isVoid = true → (rty = .void ∨ rty = rt) →
      RunStateLift env blks rt fnBody fs ctx k
        (.running (.expr (.ret (.rval .void rty) []) .returnVal []) [] [] m' os' (.stop rt))
        (.running (.expr (.ret (.rval .void rty) fs) ctx []) env blks m' os' k)
  | exitedVal {v : Val} {m' : Mem} {os' : OSState} :
      rt.isVoid = false → Sem.castVal m' rt v = some v →
      RunStateLift env blks rt fnBody fs ctx k
        (.running (.expr (.ret (.rval v rt) []) .returnVal []) [] [] m' os' (.stop rt))
        (.running (.expr (.ret (.rval v rt) fs) ctx []) env blks m' os' k)
  | exitedUndef {m' : Mem} {os' : OSState} :
      rt.isVoid = false →
      RunStateLift env blks rt fnBody fs ctx k
        (.running (.expr (.ret (.rval .undef rt) []) .returnVal []) [] [] m' os' (.stop rt))
        (.running (.expr (.ret (.rval .undef rt) fs) ctx []) env blks m' os' k)
  | exitedStruct {bs : List MemByte} {m' : Mem} {os' : OSState} :
      (match rt.unqual with | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _ => True | _ => False) →
      RunStateLift env blks rt fnBody fs ctx k
        (.running (.expr (.ret (.structVal bs rt) []) .returnVal []) [] [] m' os' (.stop rt))
        (.running (.expr (.ret (.structVal bs rt) fs) ctx []) env blks m' os' k)

private def DetStepLift (env : Env) (blks : List BlockId) (rt : CTy) (fnBody : CStmt)
    (fs : List Sem.ExprFrame) (ctx : Sem.ExprCtx) (k : Sem.Cont) :
    Option Sem.DetStep → Option Sem.DetStep → Prop
  | none, none => True
  | some (.next s1), some d2 => ∃ s2, d2 = .next s2 ∧ RunStateLift env blks rt fnBody fs ctx k s1 s2
  | some (.readUndefInt ik rty fs' ctx' mods' e b m os k1), some d2 =>
      ∃ k2, ContLift env blks rt fnBody fs ctx k k1 k2 ∧
        d2 = .readUndefInt ik rty fs' ctx' mods' e b m os k2
  | some (.allocStr str fs' ctx' mods' e b m os k1), some d2 =>
      ∃ k2, ContLift env blks rt fnBody fs ctx k k1 k2 ∧
        d2 = .allocStr str fs' ctx' mods' e b m os k2
  | some (.allocLocal d i? rest e b m os k1), some d2 =>
      ∃ k2, ContLift env blks rt fnBody fs ctx k k1 k2 ∧
        d2 = .allocLocal d i? rest e b m os k2
  | some (.callFn sym fty args fs' ctx' e b m os k1), some d2 =>
      ∃ k2, ContLift env blks rt fnBody fs ctx k k1 k2 ∧
        d2 = .callFn sym fty args fs' ctx' e b m os k2
  | _, _ => False

private theorem stepExprPure_lift {prog : Prog} {cfg : PointerConfig}
    {env : Env} {blks : List BlockId} {rt : CTy} {fnBody : CStmt}
    {fs : List Sem.ExprFrame} {ctx : Sem.ExprCtx} {k : Sem.Cont}
    {es : Sem.ExprState} {cctx : Sem.ExprCtx} {mods : ModSet}
    {e : Env} {b : List BlockId} {m : Mem} {os : OSState} {k1 k2 : Sem.Cont}
    (hk : ContLift env blks rt fnBody fs ctx k k1 k2)
    (d1 d2 : Option Sem.DetStep)
    (hd1 : d1 = (Sem.stepExprPure prog cfg e m mods es).map
      (fun p => .next (.running (.expr p.1 cctx p.2.2) e b p.2.1 os k1)))
    (hd2 : d2 = (Sem.stepExprPure prog cfg e m mods es).map
      (fun p => .next (.running (.expr p.1 cctx p.2.2) e b p.2.1 os k2))) :
    DetStepLift env blks rt fnBody fs ctx k d1 d2 := by
  subst hd1 hd2
  cases Sem.stepExprPure prog cfg e m mods es with
  | none => trivial
  | some p => exact ⟨_, rfl, RunStateLift.inside hk⟩

private theorem stepDet_eval_rval_nonStrLit (prog : Prog) (cfg : PointerConfig)
    (ex : CExpr) (hns : ∀ s, ex ≠ .strLit s)
    (efs : List Sem.ExprFrame) (cctx : Sem.ExprCtx) (mods : ModSet)
    (e : Env) (b : List BlockId) (m : Mem) (os : OSState) (k : Sem.Cont) :
    Sem.stepDet prog cfg (.running (.expr (.eval .rval ex efs) cctx mods) e b m os k) =
      (Sem.stepExprPure prog cfg e m mods (.eval .rval ex efs)).map fun p =>
        .next (.running (.expr p.1 cctx p.2.2) e b p.2.1 os k) := by
  cases ex with
  | strLit s => exact False.elim (hns s rfl)
  | _ => unfold Sem.stepDet; dsimp only

private theorem stepDet_eval_lval (prog : Prog) (cfg : PointerConfig)
    (ex : CExpr) (efs : List Sem.ExprFrame) (cctx : Sem.ExprCtx) (mods : ModSet)
    (e : Env) (b : List BlockId) (m : Mem) (os : OSState) (k : Sem.Cont) :
    Sem.stepDet prog cfg (.running (.expr (.eval .lval ex efs) cctx mods) e b m os k) =
      (Sem.stepExprPure prog cfg e m mods (.eval .lval ex efs)).map fun p =>
        .next (.running (.expr p.1 cctx p.2.2) e b p.2.1 os k) := by
  unfold Sem.stepDet; dsimp only

private theorem stepDet_ret_rval_nil (prog : Prog) (cfg : PointerConfig)
    (v : Val) (ty : CTy) (cctx : Sem.ExprCtx) (mods : ModSet)
    (e : Env) (b : List BlockId) (m : Mem) (os : OSState) (k : Sem.Cont) :
    Sem.stepDet prog cfg (.running (.expr (.ret (.rval v ty) []) cctx mods) e b m os k) =
      match cctx with
      | .discard => some (.next (.running (.stmt .nop) e b m os k))
      | .returnVal =>
          if k.topRetTy.isVoid then some (.next (match Sem.unwindReturn m b k with
            | some (re, rb, _, m', fs, rctx, rk) => .running (.expr (.ret (.rval .void .void) fs) rctx []) re rb m' os rk
            | none => .returned .void (m.freeStack b) os))
          else (Sem.castVal m k.topRetTy v).map fun cv => .next (match Sem.unwindReturn m b k with
            | some (re, rb, _, m', fs, rctx, rk) => .running (.expr (.ret (.rval cv k.topRetTy) fs) rctx []) re rb m' os rk
            | none => .returned cv (m.freeStack b) os)
      | .varInit d rest => some (.allocLocal d (some (.rval v ty)) rest e b m os k)
      | .branch t f => (Sem.isTruthy v).map fun bv =>
          .next (.running (.stmt (if bv then t else f)) e b m os k)
      | .whileCond c body => (Sem.isTruthy v).map fun bv =>
          .next (if bv then .running (.stmt body) e b m os (.loop (some c) none body false k)
                 else .running (.stmt .nop) e b m os k)
      | .doWhileCond body c => (Sem.isTruthy v).map fun bv =>
          .next (if bv then .running (.stmt body) e b m os (.loop (some c) none body true k)
                 else .running (.stmt .nop) e b m os k)
      | .forCond c stp? body => (Sem.isTruthy v).map fun bv =>
          .next (if bv then .running (.stmt body) e b m os (.loop (some c) stp? body false k)
                 else .running (.stmt .nop) e b m os k)
      | .forStep c? stp? body =>
          some (.next (match c? with
            | some c => .running (.expr (.eval .rval c []) (.forCond c stp? body) []) e b m os k
            | none => .running (.stmt body) e b m os (.loop none stp? body false k)))
      | .switchScrut body => (Sem.valAsInt? v).map fun (_, iv) =>
          .next (match Sem.findSwitchTarget iv body with
            | some tgt => .running (.stmt tgt) e b m os (.switchCont k)
            | none => .running (.stmt .nop) e b m os k) := by
  cases v <;> rfl

private theorem stepDet_ret_rval_callArgF_nil (prog : Prog) (cfg : PointerConfig)
    (v : Val) (ty : CTy) (sym : String) (fnTy : CTy) (done : List (Val × CTy))
    (fs : List Sem.ExprFrame) (ctx : Sem.ExprCtx) (mods : ModSet)
    (e : Env) (b : List BlockId) (m : Mem) (os : OSState) (k : Sem.Cont) :
    Sem.stepDet prog cfg
        (.running (.expr (.ret (.rval v ty) (.callArgF sym fnTy done [] :: fs)) ctx mods) e b m os k) =
      some (.callFn sym fnTy (done ++ [(v, ty)]) fs ctx e b m os k) := by
  cases v <;> rfl

private theorem stepDet_ret_rval_cons_fallback (prog : Prog) (cfg : PointerConfig)
    (v : Val) (ty : CTy) (f0 : Sem.ExprFrame) (fs : List Sem.ExprFrame)
    (ctx : Sem.ExprCtx) (mods : ModSet)
    (e : Env) (b : List BlockId) (m : Mem) (os : OSState) (k : Sem.Cont)
    (h1 : ∀ ds, f0 = .callFnF ds → ds ≠ [])
    (h2 : ∀ sym fnTy done rest, f0 = .callArgF sym fnTy done rest → rest ≠ [])
    (h3 : f0 ≠ .derefF .rval) :
    Sem.stepDet prog cfg (.running (.expr (.ret (.rval v ty) (f0 :: fs)) ctx mods) e b m os k) =
      (Sem.stepExprPure prog cfg e m mods (.ret (.rval v ty) (f0 :: fs))).map
        (fun (es', m', mods') => .next (.running (.expr es' ctx mods') e b m' os k)) := by
  cases f0 with
  | callFnF ds =>
    cases ds with
    | nil => exact False.elim (h1 [] rfl rfl)
    | cons _ _ => cases v <;> rfl
  | callArgF sym fnTy done rest =>
    cases rest with
    | nil => exact False.elim (h2 sym fnTy done [] rfl rfl)
    | cons _ _ => cases v <;> rfl
  | derefF w =>
    cases w with
    | lval => cases v <;> rfl
    | rval => exact False.elim (h3 rfl)
  | _ => cases v <;> rfl

private theorem stepDet_decls_cons (prog : Prog) (cfg : PointerConfig)
    (d : VarDecl) (rest : List VarDecl)
    (e : Env) (b : List BlockId) (m : Mem) (os : OSState) (k : Sem.Cont) :
    Sem.stepDet prog cfg (.running (.stmt (.decls (d :: rest))) e b m os k) =
      if d.isStatic = true then
        some (.next (.running (.stmt (.decls rest)) e b m os k))
      else
        match d.init? with
        | none => some (.allocLocal d none rest e b m os k)
        | some (.expr ex) =>
            some (.next (.running (.expr (.eval .rval ex []) (.varInit d rest) []) e b m os k))
        | some iv =>
            let ty := Sem.resolveDeclTy d.ty (some iv)
            some (.next (.running (.expr (.eval .rval (.compoundLit ty iv) []) (.varInit { d with ty } rest) []) e b m os k)) := by
  cases d with
  | mk _ _ isSt init? =>
    cases isSt with
    | true => rfl
    | false =>
      cases init? with
      | none => rfl
      | some iv => cases iv <;> rfl

private theorem stepDet_ret_rval_callFnF_nil_nonFnPtr (prog : Prog) (cfg : PointerConfig)
    (v : Val) (hv : ∀ s, v ≠ .fnPtr s) (ty : CTy) (frest : List Sem.ExprFrame)
    (ctx : Sem.ExprCtx) (mods : ModSet) (e : Env) (b : List BlockId)
    (m : Mem) (os : OSState) (k : Sem.Cont) :
    Sem.stepDet prog cfg (.running (.expr (.ret (.rval v ty) (.callFnF [] :: frest)) ctx mods) e b m os k) =
      (Sem.stepExprPure prog cfg e m mods (.ret (.rval v ty) (.callFnF [] :: frest))).map
        (fun p => .next (.running (.expr p.1 ctx p.2.2) e b p.2.1 os k)) := by
  cases v with
  | fnPtr s => exact False.elim (hv s rfl)
  | void | undef | int _ _ | null | ptr _ _ | vaList _ => rfl

private theorem stepDet_contLift {prog : Prog} {cfg : PointerConfig}
    {env : Env} {blks : List BlockId} {rt : CTy} {fnBody : CStmt}
    {fs : List Sem.ExprFrame} {ctx : Sem.ExprCtx} {k : Sem.Cont}
    {ctrl : Sem.Control} {e : Env} {b : List BlockId} {m : Mem} {os : OSState} {k1 k2 : Sem.Cont}
    (hk : ContLift env blks rt fnBody fs ctx k k1 k2) :
    DetStepLift env blks rt fnBody fs ctx k
      (Sem.stepDet prog cfg (.running ctrl e b m os k1))
      (Sem.stepDet prog cfg (.running ctrl e b m os k2)) := by
  have ht := hk.topRetTy
  cases ctrl with
  | expr es ect mods =>
    cases es with
    | eval w ex fs' =>
      cases w with
      | lval => exact stepExprPure_lift hk _ _ (stepDet_eval_lval _ _ _ _ _ _ _ _ _ _ _) (stepDet_eval_lval _ _ _ _ _ _ _ _ _ _ _)
      | rval =>
        by_cases hstr : ∃ s, ex = .strLit s
        · obtain ⟨s, rfl⟩ := hstr
          exact ⟨k2, hk, rfl⟩
        · have hns : ∀ s, ex ≠ .strLit s := fun s h => hstr ⟨s, h⟩
          exact stepExprPure_lift hk _ _
            (stepDet_eval_rval_nonStrLit _ _ ex hns _ _ _ _ _ _ _ _)
            (stepDet_eval_rval_nonStrLit _ _ ex hns _ _ _ _ _ _ _ _)
    | ret rv fs' =>
      cases rv with
      | lval _ _ _ =>
        cases fs' with
        | nil =>
          cases ect with
          | discard => exact ⟨_, rfl, RunStateLift.inside hk⟩
          | varInit d rest => exact ⟨k2, hk, rfl⟩
          | forStep c? stp? body =>
            dsimp only [DetStepLift]
            cases c? with
            | some _ => exact ⟨_, rfl, RunStateLift.inside hk⟩
            | none => exact ⟨_, rfl, RunStateLift.inside (ContLift.loop hk)⟩
          | returnVal | branch _ _ | whileCond _ _ | doWhileCond _ _ | forCond _ _ _ | switchScrut _ =>
            trivial
        | cons _ _ =>
          exact stepExprPure_lift hk _ _ rfl rfl
      | structVal bs sty =>
        cases fs' with
        | nil =>
          cases ect with
          | discard => exact ⟨_, rfl, RunStateLift.inside hk⟩
          | varInit d rest => exact ⟨k2, hk, rfl⟩
          | forStep c? stp? body =>
            dsimp only [DetStepLift]
            cases c? with
            | some _ => exact ⟨_, rfl, RunStateLift.inside hk⟩
            | none => exact ⟨_, rfl, RunStateLift.inside (ContLift.loop hk)⟩
          | returnVal =>
            dsimp only [Sem.stepDet, DetStepLift]
            rw [ht]
            cases hq : k2.topRetTy.unqual <;> try trivial
            all_goals (
              by_cases hlen : (bs.length == sizeofTy prog.tags k2.topRetTy) = true
              · simp only [hlen, ↓reduceIte]
                rcases ContLift.unwindReturn m b hk with
                  ⟨m', hu1, hu2, _, hrt2⟩ | ⟨re, rb, rt', m', fs', ctx', k1', k2', hkl, hu1, hu2⟩
                · rw [hu1, hu2]
                  exact ⟨_, rfl, hrt2 ▸ RunStateLift.exitedStruct (by simp [hq])⟩
                · rw [hu1, hu2]
                  exact ⟨_, rfl, RunStateLift.inside hkl⟩
              · simp only [hlen, Bool.false_eq_true, ↓reduceIte])
          | branch _ _ | whileCond _ _ | doWhileCond _ _ | forCond _ _ _ | switchScrut _ =>
            trivial
        | cons _ _ =>
          exact stepExprPure_lift hk _ _ rfl rfl
      | rval v ty =>
        cases fs' with
        | cons f0 frest =>
          cases f0 with
          | callFnF ds =>
            cases ds with
            | nil =>
              by_cases hfp : ∃ s, v = .fnPtr s
              · obtain ⟨s, rfl⟩ := hfp; exact ⟨k2, hk, rfl⟩
              · have hnfp : ∀ s, v ≠ .fnPtr s := fun s h => hfp ⟨s, h⟩
                exact stepExprPure_lift hk _ _
                  (stepDet_ret_rval_callFnF_nil_nonFnPtr prog cfg v hnfp ty frest ect mods e b m os k1)
                  (stepDet_ret_rval_callFnF_nil_nonFnPtr prog cfg v hnfp ty frest ect mods e b m os k2)
            | cons a ds' =>
              exact stepExprPure_lift hk _ _
                (stepDet_ret_rval_cons_fallback prog cfg v ty (.callFnF (a :: ds')) frest ect mods e b m os k1
                  (fun _ h hnil => by cases h; cases hnil) (fun _ _ _ _ h => by cases h) (by intro h; cases h))
                (stepDet_ret_rval_cons_fallback prog cfg v ty (.callFnF (a :: ds')) frest ect mods e b m os k2
                  (fun _ h hnil => by cases h; cases hnil) (fun _ _ _ _ h => by cases h) (by intro h; cases h))
          | callArgF sym fnTy' done restArgs =>
            cases restArgs with
            | nil =>
              show DetStepLift env blks rt fnBody fs ctx k
                (Sem.stepDet prog cfg (.running (.expr (.ret (.rval v ty) (.callArgF sym fnTy' done [] :: frest)) ect mods) e b m os k1))
                (Sem.stepDet prog cfg (.running (.expr (.ret (.rval v ty) (.callArgF sym fnTy' done [] :: frest)) ect mods) e b m os k2))
              rw [stepDet_ret_rval_callArgF_nil, stepDet_ret_rval_callArgF_nil]
              exact ⟨k2, hk, rfl⟩
            | cons a rest' =>
              exact stepExprPure_lift hk _ _
                (stepDet_ret_rval_cons_fallback prog cfg v ty (.callArgF sym fnTy' done (a :: rest')) frest ect mods e b m os k1
                  (fun _ h => by cases h) (fun _ _ _ _ h hnil => by cases h; cases hnil) (by intro h; cases h))
                (stepDet_ret_rval_cons_fallback prog cfg v ty (.callArgF sym fnTy' done (a :: rest')) frest ect mods e b m os k2
                  (fun _ h => by cases h) (fun _ _ _ _ h hnil => by cases h; cases hnil) (by intro h; cases h))
          | derefF w =>
            cases w with
            | lval =>
              exact stepExprPure_lift hk _ _
                (stepDet_ret_rval_cons_fallback prog cfg v ty (.derefF .lval) frest ect mods e b m os k1
                  (fun _ h => by cases h) (fun _ _ _ _ h => by cases h) (by intro h; cases h))
                (stepDet_ret_rval_cons_fallback prog cfg v ty (.derefF .lval) frest ect mods e b m os k2
                  (fun _ h => by cases h) (fun _ _ _ _ h => by cases h) (by intro h; cases h))
            | rval =>
              cases v with
              | ptr pb poff =>
                change DetStepLift env blks rt fnBody fs ctx k
                  (match Sem.stepExprPure prog cfg e m mods (.ret (.rval (.ptr pb poff) ty) (.derefF .rval :: frest)) with
                   | some (es', m', mods') => some (.next (.running (.expr es' ect mods') e b m' os k1))
                   | none => (Sem.undefUIntDeref? cfg prog.tags m mods pb poff ty).map fun p =>
                       .readUndefInt p.1 p.2 frest ect mods e b m os k1)
                  (match Sem.stepExprPure prog cfg e m mods (.ret (.rval (.ptr pb poff) ty) (.derefF .rval :: frest)) with
                   | some (es', m', mods') => some (.next (.running (.expr es' ect mods') e b m' os k2))
                   | none => (Sem.undefUIntDeref? cfg prog.tags m mods pb poff ty).map fun p =>
                       .readUndefInt p.1 p.2 frest ect mods e b m os k2)
                cases Sem.stepExprPure prog cfg e m mods (.ret (.rval (.ptr pb poff) ty) (.derefF .rval :: frest)) with
                | some p => exact ⟨_, rfl, RunStateLift.inside hk⟩
                | none =>
                  cases Sem.undefUIntDeref? cfg prog.tags m mods pb poff ty with
                  | none => trivial
                  | some p => exact ⟨k2, hk, rfl⟩
              | void | undef | int _ _ | null | fnPtr _ | vaList _ =>
                exact stepExprPure_lift hk _ _ rfl rfl
          | _ =>
            exact stepExprPure_lift hk _ _
              (stepDet_ret_rval_cons_fallback prog cfg v ty _ frest ect mods e b m os k1
                (fun _ h => by cases h) (fun _ _ _ _ h => by cases h) (by intro h; cases h))
              (stepDet_ret_rval_cons_fallback prog cfg v ty _ frest ect mods e b m os k2
                (fun _ h => by cases h) (fun _ _ _ _ h => by cases h) (by intro h; cases h))
        | nil =>
          change DetStepLift env blks rt fnBody fs ctx k
            (Sem.stepDet prog cfg (.running (.expr (.ret (.rval v ty) []) ect mods) e b m os k1))
            (Sem.stepDet prog cfg (.running (.expr (.ret (.rval v ty) []) ect mods) e b m os k2))
          rw [stepDet_ret_rval_nil, stepDet_ret_rval_nil]
          cases ect with
          | discard => exact ⟨_, rfl, RunStateLift.inside hk⟩
          | varInit d rest => exact ⟨k2, hk, rfl⟩
          | forStep c? stp? body =>
            dsimp only [DetStepLift]
            cases c? with
            | some _ => exact ⟨_, rfl, RunStateLift.inside hk⟩
            | none => exact ⟨_, rfl, RunStateLift.inside (ContLift.loop hk)⟩
          | branch t f =>
            dsimp only [DetStepLift]
            cases Sem.isTruthy v with
            | none => trivial
            | some bv => exact ⟨_, rfl, RunStateLift.inside hk⟩
          | whileCond c body | doWhileCond body c | forCond c _ body =>
            dsimp only [DetStepLift]
            cases Sem.isTruthy v with
            | none => trivial
            | some bv =>
              cases bv with
              | false => exact ⟨_, rfl, RunStateLift.inside hk⟩
              | true => exact ⟨_, rfl, RunStateLift.inside (ContLift.loop hk)⟩
          | switchScrut body =>
            dsimp only [DetStepLift]
            cases Sem.valAsInt? v with
            | none => trivial
            | some p =>
              dsimp only [Option.map]
              cases Sem.findSwitchTarget p.2 body with
              | none => exact ⟨_, rfl, RunStateLift.inside hk⟩
              | some tgt => exact ⟨_, rfl, RunStateLift.inside (ContLift.switchCont hk)⟩
          | returnVal =>
            dsimp only [DetStepLift]
            rw [ht]
            by_cases hvoid : k2.topRetTy.isVoid = true
            · simp only [hvoid, ↓reduceIte]
              rcases ContLift.unwindReturn m b hk with
                ⟨m', hu1, hu2, _, hrt2⟩ | ⟨re, rb, rt', m', fs', ctx', k1', k2', hkl, hu1, hu2⟩
              · rw [hu1, hu2]
                have hrtv : rt.isVoid = true := hrt2 ▸ hvoid
                exact ⟨_, rfl, RunStateLift.exitedVoid hrtv (Or.inl rfl)⟩
              · rw [hu1, hu2]
                exact ⟨_, rfl, RunStateLift.inside hkl⟩
            · simp only [hvoid, Bool.false_eq_true, ↓reduceIte]
              cases hcv : Sem.castVal m k2.topRetTy v with
              | none => simp [Option.map]
              | some cv =>
                simp only [Option.map_some]
                rcases ContLift.unwindReturn m b hk with
                  ⟨m', hu1, hu2, _, hrt2⟩ | ⟨re, rb, rt', m', fs', ctx', k1', k2', hkl, hu1, hu2⟩
                · rw [hu1, hu2]
                  have hrtv : rt.isVoid = false := Bool.eq_false_iff.mpr (by rw [← hrt2]; exact hvoid)
                  have hcv_rt : Sem.castVal m rt v = some cv := by rw [← hrt2]; exact hcv
                  rw [hrt2]
                  exact ⟨_, rfl, RunStateLift.exitedVal hrtv (castVal_idem_local hcv_rt)⟩
                · rw [hu1, hu2]
                  exact ⟨_, rfl, RunStateLift.inside hkl⟩
  | stmt s =>
    unfold Sem.stepDet
    cases s with
    | nop =>
      cases hk with
      | base =>
        dsimp only [DetStepLift]
        by_cases hvoid : rt.isVoid = true
        · simp only [hvoid, ↓reduceIte]
          exact ⟨_, rfl, RunStateLift.exitedVoid hvoid (Or.inr rfl)⟩
        · have hnot : rt.isVoid = false := Bool.eq_false_iff.mpr hvoid
          simp only [hnot, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl, RunStateLift.exitedUndef hnot⟩
      | stmts hrest =>
        rename_i ss _ _
        cases ss with
        | nil => exact ⟨_, rfl, RunStateLift.inside hrest⟩
        | cons _ _ => exact ⟨_, rfl, RunStateLift.inside (ContLift.stmts hrest)⟩
      | switchCont hrest => exact ⟨_, rfl, RunStateLift.inside hrest⟩
      | blockEnd hrest => exact ⟨_, rfl, RunStateLift.inside hrest⟩
      | loop hrest =>
        rename_i c? stp? body isDo _ _
        dsimp only [DetStepLift]
        cases isDo with
        | true =>
          cases c? with
          | some _ => exact ⟨_, rfl, RunStateLift.inside hrest⟩
          | none => exact ⟨_, rfl, RunStateLift.inside (ContLift.loop hrest)⟩
        | false =>
          cases stp? with
          | some _ => exact ⟨_, rfl, RunStateLift.inside hrest⟩
          | none =>
            cases c? with
            | some _ => exact ⟨_, rfl, RunStateLift.inside hrest⟩
            | none => exact ⟨_, rfl, RunStateLift.inside (ContLift.loop hrest)⟩
      | callFrame hrest => exact ⟨_, rfl, RunStateLift.inside hrest⟩
    | expr _ | ifStmt _ _ _ | whileStmt _ _ | switchStmt _ _ | caseStmt _ _ | defaultStmt _
    | labelStmt _ _ =>
      exact ⟨_, rfl, RunStateLift.inside hk⟩
    | returnStmt r? =>
      cases r? with
      | some _ => exact ⟨_, rfl, RunStateLift.inside hk⟩
      | none =>
        dsimp only [DetStepLift]
        rw [ht]
        by_cases hvoid : k2.topRetTy.isVoid = true
        · simp only [hvoid, ↓reduceIte]
          rcases ContLift.unwindReturn m b hk with
            ⟨m', hu1, hu2, _, hrt2⟩ | ⟨re, rb, rt', m', fs', ctx', k1', k2', hkl, hu1, hu2⟩
          · rw [hu1, hu2]
            have hrtv : rt.isVoid = true := by rw [← hrt2]; exact hvoid
            exact ⟨_, rfl, RunStateLift.exitedVoid hrtv (Or.inl rfl)⟩
          · rw [hu1, hu2]
            exact ⟨_, rfl, RunStateLift.inside hkl⟩
        · simp only [hvoid, Bool.false_eq_true, ↓reduceIte]
    | decl _ => exact ⟨_, rfl, RunStateLift.inside hk⟩
    | decls ds =>
      cases ds with
      | nil => exact ⟨_, rfl, RunStateLift.inside hk⟩
      | cons d rest =>
        change DetStepLift env blks rt fnBody fs ctx k
          (Sem.stepDet prog cfg (.running (.stmt (.decls (d :: rest))) e b m os k1))
          (Sem.stepDet prog cfg (.running (.stmt (.decls (d :: rest))) e b m os k2))
        rw [stepDet_decls_cons, stepDet_decls_cons]
        dsimp only [DetStepLift]
        by_cases hs : d.isStatic = true
        · simp only [hs, ↓reduceIte]
          exact ⟨_, rfl, RunStateLift.inside hk⟩
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]
          cases d.init? with
          | none => exact ⟨k2, hk, rfl⟩
          | some iv =>
            cases iv with
            | expr _ => exact ⟨_, rfl, RunStateLift.inside hk⟩
            | list _ | intSeq _ _ | field _ _ => exact ⟨_, rfl, RunStateLift.inside hk⟩
    | block ss =>
      cases ss with
      | nil => exact ⟨_, rfl, RunStateLift.inside hk⟩
      | cons hd tl =>
        dsimp only [DetStepLift]
        cases tl with
        | nil => exact ⟨_, rfl, RunStateLift.inside (ContLift.blockEnd hk)⟩
        | cons _ _ => exact ⟨_, rfl, RunStateLift.inside (ContLift.stmts (ContLift.blockEnd hk))⟩
    | doWhileStmt _ _ => exact ⟨_, rfl, RunStateLift.inside (ContLift.loop hk)⟩
    | forStmt init? c? _ _ =>
      cases init? with
      | some _ => exact ⟨_, rfl, RunStateLift.inside hk⟩
      | none =>
        cases c? with
        | some _ => exact ⟨_, rfl, RunStateLift.inside hk⟩
        | none => exact ⟨_, rfl, RunStateLift.inside (ContLift.loop hk)⟩
    | breakStmt =>
      dsimp only [DetStepLift]
      rcases ContLift.unwindBreak m e b hk with
        ⟨hn1, hn2⟩ | ⟨e', b', m', k1', k2', hkl, hb1, hb2⟩
      · rw [hn1, hn2]; trivial
      · rw [hb1, hb2]; exact ⟨_, rfl, RunStateLift.inside hkl⟩
    | continueStmt =>
      dsimp only [DetStepLift]
      rcases ContLift.unwindContinue m e b hk with
        ⟨hn1, hn2⟩ | ⟨c?, stp?, body, isDo, e', b', m', k1', k2', hkl, hc1, hc2⟩
      · rw [hn1, hn2]; trivial
      · rw [hc1, hc2]
        cases isDo with
        | true =>
          cases c? with
          | some _ => exact ⟨_, rfl, RunStateLift.inside hkl⟩
          | none => exact ⟨_, rfl, RunStateLift.inside (ContLift.loop hkl)⟩
        | false =>
          cases stp? with
          | some _ => exact ⟨_, rfl, RunStateLift.inside hkl⟩
          | none =>
            cases c? with
            | some _ => exact ⟨_, rfl, RunStateLift.inside hkl⟩
            | none => exact ⟨_, rfl, RunStateLift.inside (ContLift.loop hkl)⟩
    | gotoStmt lbl =>
      dsimp only [DetStepLift]
      rcases ContLift.gotoInCont lbl m e b hk with
        ⟨hn1, hn2⟩ | ⟨s', e', b', m', k1', k2', hkl, hg1, hg2⟩
      · rw [hn1, hn2]; trivial
      · rw [hg1, hg2]; exact ⟨_, rfl, RunStateLift.inside hkl⟩
    | fallthrough => exact ⟨_, rfl, RunStateLift.inside hk⟩
    | asmStmt _ _ _ _ => trivial

private theorem stepDet_ret_stop_void_local (prog : Prog) (cfg : PointerConfig)
    (env : Env) (rty rt : CTy) (m : Mem) (os : OSState) (hv : rt.isVoid = true) :
    Sem.stepDet prog cfg (.running (.expr (.ret (.rval .void rty) []) .returnVal []) env [] m os (.stop rt)) =
      some (.next (.returned .void m os)) := by
  unfold Sem.stepDet
  dsimp only [bind, Option.bind]
  simp only [Sem.Cont.topRetTy, hv, ↓reduceIte, Sem.unwindReturn, freeStack_nil]

private theorem stepDet_ret_stop_val_local (prog : Prog) (cfg : PointerConfig)
    (env : Env) (rty rt : CTy) (v cv : Val) (m : Mem) (os : OSState)
    (hnot : rt.isVoid = false) (hcast : Sem.castVal m rt v = some cv) :
    Sem.stepDet prog cfg (.running (.expr (.ret (.rval v rty) []) .returnVal []) env [] m os (.stop rt)) =
      some (.next (.returned cv m os)) := by
  unfold Sem.stepDet
  dsimp only [bind, Option.bind]
  simp only [Sem.Cont.topRetTy, hnot, Bool.false_eq_true, ↓reduceIte, Sem.unwindReturn,
    hcast, Option.map_some, freeStack_nil]

private theorem stepDet_ret_stop_undef_local (prog : Prog) (cfg : PointerConfig)
    (rt : CTy) (m : Mem) (os : OSState) (hnot : rt.isVoid = false) :
    Sem.stepDet prog cfg (.running (.expr (.ret (.rval .undef rt) []) .returnVal []) [] [] m os (.stop rt)) =
      none := by
  unfold Sem.stepDet
  dsimp only [bind, Option.bind]
  simp only [Sem.Cont.topRetTy, hnot, Bool.false_eq_true, ↓reduceIte, castVal_undef_none_local hnot,
    Option.map_none]

private theorem wpTerm_not_ub {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} (h : WPTerm prog cfg ext Q .ub) : False := by
  cases h with
  | step hnot _ _ => exact absurd rfl hnot

private theorem wpTerm_returned_inv {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {v : Val} {m : Mem} {os : OSState}
    (h : WPTerm prog cfg ext Q (.returned v m os)) : Q v m os := by
  cases h with
  | returned hq => exact hq
  | step _ hex _ =>
    obtain ⟨s', hstep⟩ := hex
    exact False.elim (step_not_returned hstep)

/-- Lift a `WPTerm` execution in a standalone `.stop rt` call frame into `SafeUntil` under an
arbitrary continuation `k`. -/
theorem wpTerm_runStateLift_safeUntil {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {env : Env} {blks : List BlockId} {rt : CTy} {fnBody : CStmt}
    {fs : List Sem.ExprFrame} {ctx : Sem.ExprCtx} {k : Sem.Cont}
    (hvoid : rt.isVoid = true → rt = .void)
    {Q_bot : Val → Mem → OSState → Prop} {Q_real : Val → Mem → OSState → Prop}
    {R : Sem.RunState → Prop} {s1 s2 : Sem.RunState}
    (ht : WPTerm prog cfg ext Q_bot s1)
    (hlift : RunStateLift env blks rt fnBody fs ctx k s1 s2)
    (hdone : ∀ ret m' os', Q_bot ret m' os' →
      SafeUntil prog cfg ext Q_real R (.running (.expr (.ret (.rval ret rt) fs) ctx []) env blks m' os' k))
    (hns : (match rt.unqual with
      | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _ => ∀ m' os', ¬ Q_bot .undef m' os'
      | _ => True) := by trivial) :
    SafeUntil prog cfg ext Q_real R s2 := by
  induction ht generalizing s2 with
  | returned _ => cases hlift
  | @step s1 hnub1 hex1 hnext1 ih =>
    cases hlift with
    | @exitedStruct bs m' os' hst =>
      cases hq : rt.unqual <;> simp only [hq] at hst hns <;> try cases hst
      all_goals (
        by_cases hlen : (bs.length == sizeofTy prog.tags rt) = true
        · have hd : Sem.stepDet prog cfg (.running (.expr (.ret (.structVal bs rt) []) .returnVal []) [] [] m' os' (.stop rt)) =
              some (.next (.returned .undef m' os')) := by
            unfold Sem.stepDet; simp [Sem.Cont.topRetTy, hq, hlen, Sem.unwindReturn, freeStack_nil]
          exact False.elim (hns m' os' (wpTerm_returned_inv (hnext1 _ (.det hd))))
        · have hd : Sem.stepDet prog cfg (.running (.expr (.ret (.structVal bs rt) []) .returnVal []) [] [] m' os' (.stop rt)) = none := by
            unfold Sem.stepDet; simp [Sem.Cont.topRetTy, hq, hlen]
          exact False.elim (wpTerm_not_ub (hnext1 Sem.RunState.ub (.det_ub hd))))
    | @exitedVoid m' os' rty hrt hrty =>
      have hrt_eq : rt = .void := hvoid hrt
      subst hrt_eq
      rcases hrty with rfl | rfl <;>
        exact hdone .void m' os' (wpTerm_returned_inv (hnext1 _ (.det (stepDet_ret_stop_void_local prog cfg [] _ .void m' os' hrt))))
    | @exitedVal v m' os' hnot hcast =>
      exact hdone v m' os' (wpTerm_returned_inv (hnext1 _ (.det (stepDet_ret_stop_val_local prog cfg [] rt rt v v m' os' hnot hcast))))
    | @exitedUndef m' os' hnot =>
      exact False.elim (wpTerm_not_ub (hnext1 Sem.RunState.ub (.det_ub (stepDet_ret_stop_undef_local prog cfg rt m' os' hnot))))
    | @inside ctrl e b m os k1 k2 hk =>
      refine SafeUntil.step (fun _ _ _ hret => by cases hret) Bool.false_ne_true fun s2' hs2' => ?_
      have hd := stepDet_contLift (prog := prog) (cfg := cfg) (ctrl := ctrl)
        (e := e) (b := b) (m := m) (os := os) hk
      cases hd1 : Sem.stepDet prog cfg (.running ctrl e b m os k1) with
      | none =>
        rw [hd1] at hd
        exact False.elim (wpTerm_not_ub (hnext1 Sem.RunState.ub (.det_ub hd1)))
      | some d1 =>
        rw [hd1] at hd
        cases hd2 : Sem.stepDet prog cfg (.running ctrl e b m os k2) with
        | none => rw [hd2] at hd; exact False.elim (by cases d1 <;> exact hd)
        | some d2 =>
          rw [hd2] at hd
          dsimp only [DetStepLift] at hd
          cases d1 with
          | next s1' =>
            obtain ⟨s2_det, hd2_eq, hlift'⟩ := hd
            subst hd2_eq
            cases hs2' with
            | det hd2' =>
              rw [hd2] at hd2'; cases hd2'
              exact ih s1' (.det hd1) hlift'
            | det_ub hd2' | readUndefInt hd2' | strLit hd2' | localDecl hd2' | localDecl_ub hd2'
            | call_internal hd2' | call_internal_ub hd2' | call_ext hd2' | call_ext_ub hd2' =>
              rw [hd2] at hd2'; cases hd2'
          | readUndefInt ik rty fs' ctx' mods' e' b' m' os' k1' =>
            obtain ⟨k2', hk', hd2_eq⟩ := hd
            subst hd2_eq
            cases hs2' with
            | readUndefInt hd2' v =>
              rw [hd2] at hd2'; cases hd2'
              exact ih _ (.readUndefInt hd1 v) (RunStateLift.inside hk')
            | det hd2' | det_ub hd2' | strLit hd2' | localDecl hd2' | localDecl_ub hd2'
            | call_internal hd2' | call_internal_ub hd2' | call_ext hd2' | call_ext_ub hd2' =>
              rw [hd2] at hd2'; cases hd2'
          | allocStr str fs' ctx' mods' e' b' m' os' k1' =>
            obtain ⟨k2', hk', hd2_eq⟩ := hd
            subst hd2_eq
            cases hs2' with
            | strLit hd2' hsz halloc =>
              rw [hd2] at hd2'; cases hd2'
              exact ih _ (.strLit hd1 hsz halloc) (RunStateLift.inside hk')
            | det hd2' | det_ub hd2' | readUndefInt hd2' | localDecl hd2' | localDecl_ub hd2'
            | call_internal hd2' | call_internal_ub hd2' | call_ext hd2' | call_ext_ub hd2' =>
              rw [hd2] at hd2'; cases hd2'
          | allocLocal d i? rest e' b' m' os' k1' =>
            obtain ⟨k2', hk', hd2_eq⟩ := hd
            subst hd2_eq
            cases hs2' with
            | localDecl hd2' hsz hal hba halloc hwr =>
              rw [hd2] at hd2'; cases hd2'
              exact ih _ (.localDecl hd1 hsz hal hba halloc hwr) (RunStateLift.inside hk')
            | localDecl_ub hd2' hbad =>
              rw [hd2] at hd2'; cases hd2'
              exact False.elim (wpTerm_not_ub (hnext1 Sem.RunState.ub (.localDecl_ub hd1 hbad)))
            | det hd2' | det_ub hd2' | readUndefInt hd2' | strLit hd2'
            | call_internal hd2' | call_internal_ub hd2' | call_ext hd2' | call_ext_ub hd2' =>
              rw [hd2] at hd2'; cases hd2'
          | callFn sym fty args fs' ctx' e' b' m' os' k1' =>
            obtain ⟨k2', hk', hd2_eq⟩ := hd
            subst hd2_eq
            cases hs2' with
            | call_internal hd2' hfn hcoerce hpush =>
              rw [hd2] at hd2'; cases hd2'
              exact ih _ (.call_internal hd1 hfn hcoerce hpush)
                (RunStateLift.inside (ContLift.callFrame hk'))
            | call_internal_ub hd2' hfn hbad =>
              rw [hd2] at hd2'; cases hd2'
              exact False.elim (wpTerm_not_ub (hnext1 Sem.RunState.ub (.call_internal_ub hd1 hfn hbad)))
            | call_ext hd2' hnfn hsig hcoerce hext =>
              rw [hd2] at hd2'; cases hd2'
              rename_i out'
              cases out' with
              | ub =>
                exact False.elim (wpTerm_not_ub (hnext1 Sem.RunState.ub (.call_ext hd1 hnfn hsig hcoerce hext)))
              | ok ret m' os' =>
                exact ih _ (.call_ext hd1 hnfn hsig hcoerce hext) (RunStateLift.inside hk')
            | call_ext_ub hd2' hnfn hbad =>
              rw [hd2] at hd2'; cases hd2'
              exact False.elim (wpTerm_not_ub (hnext1 Sem.RunState.ub (.call_ext_ub hd1 hnfn hbad)))
            | det hd2' | det_ub hd2' | readUndefInt hd2' | strLit hd2' | localDecl hd2' | localDecl_ub hd2' =>
              rw [hd2] at hd2'; cases hd2'

/-- Zlib-agnostic function-body `WPTerm` specification over coerced parameter values. -/
structure WPTermFnSpec (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (fn : FnDef) where
  pre : Mem → OSState → List Val → Prop
  post : Mem → OSState → List Val → Val → Mem → OSState → Prop
  hfn : prog.fns fn.name = some fn
  hnonvar : fn.variadic = false
  hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true
  hvoid : fn.retTy.isVoid = true → fn.retTy = .void
  hret : ∀ m os args ret m' os', pre m os args → post m os args ret m' os' →
    if fn.retTy.isVoid then ret = .void else Sem.castVal m' fn.retTy ret = some ret
  hspec : ∀ (args : List Val) (env : Env) (blks : List BlockId)
    (m m1 : Mem) (os : OSState)
    (base : Nat → UInt64) (callEnv : Env) (callBlks : List BlockId)
    (fs : List Sem.ExprFrame) (ctx : Sem.ExprCtx) (k : Sem.Cont)
    (Q : Val → Mem → OSState → Prop),
    pre m os args →
    args.length = fn.params.length →
    Sem.pushCallParams prog.tags m base 0 (fn.params.zip args)
        (prog.fnStatics fn.name ++ prog.globalEnv) [] = some (callEnv, callBlks, m1) →
    (∀ ret m' os', post m os args ret m' os' →
      WPTerm prog cfg ext Q
        (.running (.expr (.ret (.rval ret fn.retTy) fs) ctx []) env blks m' os' k)) →
    WPTerm prog cfg ext Q
      (.running (.stmt fn.body) callEnv callBlks m1 os
        (.callFrame env blks fn.retTy fn.body fs ctx k))

/-- Convert a `WPTermFnSpec` together with bundled `StackSlotExt` framing hypotheses into a
terminating `CallSpec`. -/
def WPTermFnSpec.to_callSpec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {fn : FnDef}
    (wspec : WPTermFnSpec prog cfg ext fn)
    (hpre_mono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → wspec.pre m_clean os args → wspec.pre m os args)
    (hpost_stack : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → wspec.pre m_clean os args → wspec.post m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧
      (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
        ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack))
    (hpost_drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → wspec.pre m_clean os args → wspec.post m os args rv m_after os' →
      wspec.post m_clean os args rv (dropBlks m_after bs) os')
    (cert : internalContractOK fn = true := by first | assumption | rfl) :
    CallSpec prog cfg ext where
  sym := fn.name
  paramTys := fn.params.map (·.ty)
  retTy := fn.retTy
  variadic := fn.variadic
  pre := wspec.pre
  post := wspec.post
  pre_mono := fun bs h1 h2 h3 h4 h5 => hpre_mono ⟨h1, h2, h3, h4, h5⟩
  post_stack := fun bs h1 h2 h3 h4 h5 => hpost_stack ⟨h1, h2, h3, h4, h5⟩
  post_drop := fun bs h1 h2 h3 h4 h5 => hpost_drop ⟨h1, h2, h3, h4, h5⟩
  sound := by
    intro s fnTy ptys argVals args fs ctx env blks m os k Q hd hsig hptys hco hpre hcont
    obtain ⟨hlen, hvt⟩ := coerceCallArgs_scalar wspec.hsc hco
    have htake : List.take fn.params.length args = args := by
      simp only [wspec.hnonvar, Bool.false_eq_true, ↓reduceIte] at hlen
      exact List.take_of_length_le (by omega)
    have hlen' : args.length = fn.params.length := by
      simpa [wspec.hnonvar] using hlen
    have hr_init := Refines.init prog.tags (prog.fnStatics fn.name ++ prog.globalEnv) m os
    obtain ⟨cEnv0, cBlks0, cm0', hpush0⟩ := pushCallParams_exists_of_scalar prog.tags
      (prog.fnStatics fn.name ++ prog.globalEnv) []
      { regs := [], stack := [], mem := m, os := os }
      (prog.fnStatics fn.name ++ prog.globalEnv) [] m 0 hr_init rfl
      (fn.params.zip (args.take fn.params.length)) hvt
    refine WPTerm.of_call_internal hd wspec.hfn (internalContractOK.compatible cert hsig hptys) hco ⟨cEnv0, cBlks0, cm0', hpush0⟩
      fun base callEnv callBlks m1 hpush => ?_
    rw [htake] at hpush
    exact wspec.hspec args env blks m m1 os base callEnv callBlks fs ctx k Q hpre hlen' hpush hcont
  sound_safe := by
    intro s fnTy ptys argVals args fs ctx env blks m os k Q R hd hsig hptys hco hpre hcont
    obtain ⟨hlen, hvt⟩ := coerceCallArgs_scalar wspec.hsc hco
    have htake : List.take fn.params.length args = args := by
      simp only [wspec.hnonvar, Bool.false_eq_true, ↓reduceIte] at hlen
      exact List.take_of_length_le (by omega)
    have hlen' : args.length = fn.params.length := by
      simpa [wspec.hnonvar] using hlen
    have hr_init := Refines.init prog.tags (prog.fnStatics fn.name ++ prog.globalEnv) m os
    obtain ⟨cEnv0, cBlks0, cm0', hpush0⟩ := pushCallParams_exists_of_scalar prog.tags
      (prog.fnStatics fn.name ++ prog.globalEnv) []
      { regs := [], stack := [], mem := m, os := os }
      (prog.fnStatics fn.name ++ prog.globalEnv) [] m 0 hr_init rfl
      (fn.params.zip (args.take fn.params.length)) hvt
    refine SafeUntil.of_call_internal hd wspec.hfn (internalContractOK.compatible cert hsig hptys) hco ⟨cEnv0, cBlks0, cm0', hpush0⟩
      fun base callEnv callBlks m1 hpush => ?_
    rw [htake] at hpush
    have ht_bot : WPTerm prog cfg ext (fun ret m' os' => wspec.post m os args ret m' os')
        (.running (.stmt fn.body) callEnv callBlks m1 os
          (.callFrame [] [] fn.retTy fn.body [] .returnVal (.stop fn.retTy))) := by
      refine wspec.hspec args [] [] m m1 os base callEnv callBlks [] .returnVal (.stop fn.retTy)
        (fun ret m' os' => wspec.post m os args ret m' os') hpre hlen' hpush ?_
      intro ret m' os' hpo
      have hrm := wspec.hret m os args ret m' os' hpre hpo
      by_cases hv : fn.retTy.isVoid = true
      · simp only [hv, ↓reduceIte] at hrm
        subst hrm
        exact WPTerm.of_det (stepDet_ret_stop_void_local prog cfg [] fn.retTy fn.retTy m' os' hv) (.returned hpo)
      · have hnv : fn.retTy.isVoid = false := Bool.eq_false_iff.mpr hv
        simp only [hnv, Bool.false_eq_true, ↓reduceIte] at hrm
        exact WPTerm.of_det (stepDet_ret_stop_val_local prog cfg [] fn.retTy fn.retTy ret ret m' os' hnv hrm) (.returned hpo)
    exact wpTerm_runStateLift_safeUntil (env := env) (blks := blks) (rt := fn.retTy)
      (fnBody := fn.body) (fs := fs) (ctx := ctx) (k := k) wspec.hvoid ht_bot
      (RunStateLift.inside ContLift.base) hcont
      (by
        cases hq : fn.retTy.unqual <;> try trivial
        all_goals (
          intro m' os' hpo
          have hrm := wspec.hret m os args .undef m' os' hpre hpo
          simp [CTy.isVoid, hq, Sem.castVal, CTy.intKind?, CTy.unqual] at hrm))

/-! ## 5. Lifting `VCGen.CallSafeSpec` into Body Execution (`SafeUntil` / `WPTerm`) -/

/-- Canonical pre-call `RunState` whose deterministic next step is `.callFn sym fnTy argVals ...`. -/
def callEntryAtState (sym : String) (fnTy : CTy) (argVals : List (Val × CTy))
    (fs : List Sem.ExprFrame) (ctx : Sem.ExprCtx) (env : Env) (blks : List BlockId)
    (m : Mem) (os : OSState) (k : Sem.Cont) : Sem.RunState :=
  match argVals.reverse with
  | [] =>
    .running (.expr (.ret (.rval (.fnPtr sym) fnTy) (.callFnF [] :: fs)) ctx []) env blks m os k
  | (v, ty) :: revInit =>
    .running (.expr (.ret (.rval v ty) (.callArgF sym fnTy revInit.reverse [] :: fs)) ctx []) env blks m os k

theorem stepDet_callEntryAtState (prog : Prog) (cfg : PointerConfig)
    (sym : String) (fnTy : CTy) (argVals : List (Val × CTy))
    (fs : List Sem.ExprFrame) (ctx : Sem.ExprCtx) (env : Env) (blks : List BlockId)
    (m : Mem) (os : OSState) (k : Sem.Cont) :
    Sem.stepDet prog cfg (callEntryAtState sym fnTy argVals fs ctx env blks m os k) =
      some (.callFn sym fnTy argVals fs ctx env blks m os k) := by
  unfold callEntryAtState
  cases hr : argVals.reverse with
  | nil =>
    have heq : argVals = [] := by
      have := congrArg List.reverse hr
      simpa using this
    subst heq
    rfl
  | cons hd tl =>
    have heq : tl.reverse ++ [hd] = argVals := by
      have := congrArg List.reverse hr
      simpa using this.symm
    rcases hd with ⟨v, ty⟩
    rw [← heq]
    dsimp only
    cases v <;> rfl

private theorem coerceCallArgs_nonvar_len {m : Mem} {ptys : List CTy}
    {argVals : List (Val × CTy)} {coerced : List Val}
    (hco : Sem.coerceCallArgs m ptys false argVals = some coerced) :
    argVals.length = ptys.length := by
  unfold Sem.coerceCallArgs at hco
  simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hco
  by_cases h : (argVals.length == ptys.length) = true
  · exact eq_of_beq h
  · simp [h, guard] at hco

private theorem wpTerm_step_of_stepDet_callFn {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {s s' : Sem.RunState}
    {sym : String} {fnTy : CTy} {argVals : List (Val × CTy)} {fs : List Sem.ExprFrame}
    {ctx : Sem.ExprCtx} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Sem.Cont}
    (hd : Sem.stepDet prog cfg s = some (.callFn sym fnTy argVals fs ctx env blks m os k))
    (hw : WPTerm prog cfg ext Q s) (hst : Sem.Step prog cfg ext s s') :
    WPTerm prog cfg ext Q s' := by
  cases hw with
  | returned _ => cases hd
  | step _ _ hnext => exact hnext s' hst

/-- Lift a non-variadic `VCGen.CallSafeSpec` into unconditional `SafeUntil` on the
function body starting right after `Sem.pushCallParams`, given argument coercion. -/
theorem CallSafeSpec.to_safeUntil_body_of_coerce {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hspec : CallSafeSpec prog cfg ext) {fn : FnDef}
    (hfn : prog.fns hspec.sym = some fn)
    (hvar : hspec.variadic = false ∧ fn.variadic = false)
    (hret : hspec.retTy = fn.retTy)
    (hptys : List.map Sem.dispatchParameter (fn.params.map (·.ty)) = List.map Sem.dispatchParameter hspec.paramTys)
    {args : List Val} {env : Env} {blks : List BlockId}
    {m m1 : Mem} {os : OSState} {base : Nat → UInt64} {callEnv : Env} {callBlks : List BlockId}
    {fs : List Sem.ExprFrame} {ctx : Sem.ExprCtx} {k : Sem.Cont}
    {Q : Val → Mem → OSState → Prop}
    (hco : Sem.coerceCallArgs m (fn.params.map (·.ty)) false (args.map (·, .void)) = some args)
    (hpush : Sem.pushCallParams prog.tags m base 0 (fn.params.zip args)
        (prog.fnStatics hspec.sym ++ prog.globalEnv) [] = some (callEnv, callBlks, m1))
    (hpre : hspec.pre m os args)
    (hcont : ∀ ret m' os', hspec.post m os args ret m' os' →
      SafeUntil prog cfg ext Q (fun _ => False)
        (.running (.expr (.ret (.rval ret fn.retTy) fs) ctx []) env blks m' os' k))
    (cert : internalContractOK fn = true := by first | assumption | rfl) :
    SafeUntil prog cfg ext Q (fun _ => False)
      (.running (.stmt fn.body) callEnv callBlks m1 os
        (.callFrame env blks fn.retTy fn.body fs ctx k)) := by
  let fnTy := CTy.fnPtr hspec.retTy hspec.paramTys hspec.variadic
  let sEntry := callEntryAtState hspec.sym fnTy (args.map (·, .void)) fs ctx env blks m os k
  have hd : Sem.stepDet prog cfg sEntry =
      some (.callFn hspec.sym fnTy (args.map (·, .void)) fs ctx env blks m os k) :=
    stepDet_callEntryAtState prog cfg hspec.sym fnTy (args.map (·, .void)) fs ctx env blks m os k
  have hco_spec : Sem.coerceCallArgs m hspec.paramTys hspec.variadic (args.map (·, .void)) = some args := by
    rw [hvar.1, ← Refines.coerceCallArgs_of_dispatchParameters hptys]
    exact hco
  have hs0 : SafeUntil prog cfg ext Q (fun _ => False) sEntry := by
    refine hspec.sound_safe hd rfl (by simp) hco_spec hpre ?_
    intro rv m' os' hpost
    rw [hret]
    exact hcont rv m' os' hpost
  have hlen : args.length = fn.params.length := by
    have h1 := coerceCallArgs_nonvar_len (by rw [hvar.1] at hco_spec; exact hco_spec)
    have h2 : (fn.params.map (·.ty)).length = hspec.paramTys.length := by
      have := congrArg List.length hptys
      simpa using this
    simp only [List.length_map] at h1 h2
    omega
  have hstep : Sem.Step prog cfg ext sEntry
      (.running (.stmt fn.body) callEnv callBlks m1 os
        (.callFrame env blks fn.retTy fn.body fs ctx k)) :=
    Sem.Step.call_internal hd hfn (coerceInternalArgs_eq_some.mpr ⟨internalContractOK.compatible cert
      (by simp [fnTy, CTy.unqual, hret, hvar.1, hvar.2]) hptys.symm, by simpa [hvar.2] using hco⟩)
      (by rw [List.take_of_length_le (by omega)]; exact hpush)
  rcases SafeUntil.cases hs0 with hf | ⟨_, _, hnext⟩
  · exact False.elim hf
  · exact hnext _ hstep

/-- Lift a non-variadic `VCGen.CallSafeSpec` into `WPTerm` on the function body
when `os.readBudget.isSome = true`, given argument coercion. -/
theorem CallSafeSpec.to_wpTerm_body_of_coerce {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hspec : CallSafeSpec prog cfg ext) {fn : FnDef}
    (hfn : prog.fns hspec.sym = some fn)
    (hvar : hspec.variadic = false ∧ fn.variadic = false)
    (hret : hspec.retTy = fn.retTy)
    (hptys : List.map Sem.dispatchParameter (fn.params.map (·.ty)) = List.map Sem.dispatchParameter hspec.paramTys)
    {args : List Val} {env : Env} {blks : List BlockId}
    {m m1 : Mem} {os : OSState} {base : Nat → UInt64} {callEnv : Env} {callBlks : List BlockId}
    {fs : List Sem.ExprFrame} {ctx : Sem.ExprCtx} {k : Sem.Cont}
    {Q : Val → Mem → OSState → Prop}
    (hbud : os.readBudget.isSome = true)
    (hco : Sem.coerceCallArgs m (fn.params.map (·.ty)) false (args.map (·, .void)) = some args)
    (hpush : Sem.pushCallParams prog.tags m base 0 (fn.params.zip args)
        (prog.fnStatics hspec.sym ++ prog.globalEnv) [] = some (callEnv, callBlks, m1))
    (hpre : hspec.pre m os args)
    (hcont : ∀ ret m' os', hspec.post m os args ret m' os' →
      WPTerm prog cfg ext Q
        (.running (.expr (.ret (.rval ret fn.retTy) fs) ctx []) env blks m' os' k))
    (cert : internalContractOK fn = true := by first | assumption | rfl) :
    WPTerm prog cfg ext Q
      (.running (.stmt fn.body) callEnv callBlks m1 os
        (.callFrame env blks fn.retTy fn.body fs ctx k)) := by
  let fnTy := CTy.fnPtr hspec.retTy hspec.paramTys hspec.variadic
  let sEntry := callEntryAtState hspec.sym fnTy (args.map (·, .void)) fs ctx env blks m os k
  have hd : Sem.stepDet prog cfg sEntry =
      some (.callFn hspec.sym fnTy (args.map (·, .void)) fs ctx env blks m os k) :=
    stepDet_callEntryAtState prog cfg hspec.sym fnTy (args.map (·, .void)) fs ctx env blks m os k
  have hco_spec : Sem.coerceCallArgs m hspec.paramTys hspec.variadic (args.map (·, .void)) = some args := by
    rw [hvar.1, ← Refines.coerceCallArgs_of_dispatchParameters hptys]
    exact hco
  have hw0 : WPTerm prog cfg ext Q sEntry := by
    refine hspec.sound_term hbud hd rfl (by simp) hco_spec hpre ?_
    intro rv m' os' hpost
    rw [hret]
    exact hcont rv m' os' hpost
  have hlen : args.length = fn.params.length := by
    have h1 := coerceCallArgs_nonvar_len (by rw [hvar.1] at hco_spec; exact hco_spec)
    have h2 : (fn.params.map (·.ty)).length = hspec.paramTys.length := by
      have := congrArg List.length hptys
      simpa using this
    simp only [List.length_map] at h1 h2
    omega
  have hstep : Sem.Step prog cfg ext sEntry
      (.running (.stmt fn.body) callEnv callBlks m1 os
        (.callFrame env blks fn.retTy fn.body fs ctx k)) :=
    Sem.Step.call_internal hd hfn (coerceInternalArgs_eq_some.mpr ⟨internalContractOK.compatible cert
      (by simp [fnTy, CTy.unqual, hret, hvar.1, hvar.2]) hptys.symm, by simpa [hvar.2] using hco⟩)
      (by rw [List.take_of_length_le (by omega)]; exact hpush)
  exact wpTerm_step_of_stepDet_callFn hd hw0 hstep

/-- Convenience specialization of `CallSafeSpec.to_safeUntil_body_of_coerce` using
`ValScalarTyped` instead of an explicit `coerceCallArgs` hypothesis. -/
theorem CallSafeSpec.to_safeUntil_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hspec : CallSafeSpec prog cfg ext) {fn : FnDef}
    (hfn : prog.fns hspec.sym = some fn)
    (hvar : hspec.variadic = false ∧ fn.variadic = false)
    (hret : hspec.retTy = fn.retTy)
    (hptys : List.map Sem.dispatchParameter (fn.params.map (·.ty)) = List.map Sem.dispatchParameter hspec.paramTys)
    {args : List Val} {env : Env} {blks : List BlockId}
    {m m1 : Mem} {os : OSState} {base : Nat → UInt64} {callEnv : Env} {callBlks : List BlockId}
    {fs : List Sem.ExprFrame} {ctx : Sem.ExprCtx} {k : Sem.Cont}
    {Q : Val → Mem → OSState → Prop}
    (hlen : args.length = fn.params.length)
    (hvt : ∀ pv ∈ fn.params.zip args, ValScalarTyped pv.1.ty pv.2)
    (hpush : Sem.pushCallParams prog.tags m base 0 (fn.params.zip args)
        (prog.fnStatics hspec.sym ++ prog.globalEnv) [] = some (callEnv, callBlks, m1))
    (hpre : hspec.pre m os args)
    (hcont : ∀ ret m' os', hspec.post m os args ret m' os' →
      SafeUntil prog cfg ext Q (fun _ => False)
        (.running (.expr (.ret (.rval ret fn.retTy) fs) ctx []) env blks m' os' k))
    (cert : internalContractOK fn = true := by first | assumption | rfl) :
    SafeUntil prog cfg ext Q (fun _ => False)
      (.running (.stmt fn.body) callEnv callBlks m1 os
        (.callFrame env blks fn.retTy fn.body fs ctx k)) :=
  hspec.to_safeUntil_body_of_coerce hfn hvar hret hptys
    (coerceCallArgs_of_valScalarTyped hlen hvt) hpush hpre hcont

/-- Convenience specialization of `CallSafeSpec.to_wpTerm_body_of_coerce` using
`ValScalarTyped` instead of an explicit `coerceCallArgs` hypothesis. -/
theorem CallSafeSpec.to_wpTerm_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hspec : CallSafeSpec prog cfg ext) {fn : FnDef}
    (hfn : prog.fns hspec.sym = some fn)
    (hvar : hspec.variadic = false ∧ fn.variadic = false)
    (hret : hspec.retTy = fn.retTy)
    (hptys : List.map Sem.dispatchParameter (fn.params.map (·.ty)) = List.map Sem.dispatchParameter hspec.paramTys)
    {args : List Val} {env : Env} {blks : List BlockId}
    {m m1 : Mem} {os : OSState} {base : Nat → UInt64} {callEnv : Env} {callBlks : List BlockId}
    {fs : List Sem.ExprFrame} {ctx : Sem.ExprCtx} {k : Sem.Cont}
    {Q : Val → Mem → OSState → Prop}
    (hbud : os.readBudget.isSome = true)
    (hlen : args.length = fn.params.length)
    (hvt : ∀ pv ∈ fn.params.zip args, ValScalarTyped pv.1.ty pv.2)
    (hpush : Sem.pushCallParams prog.tags m base 0 (fn.params.zip args)
        (prog.fnStatics hspec.sym ++ prog.globalEnv) [] = some (callEnv, callBlks, m1))
    (hpre : hspec.pre m os args)
    (hcont : ∀ ret m' os', hspec.post m os args ret m' os' →
      WPTerm prog cfg ext Q
        (.running (.expr (.ret (.rval ret fn.retTy) fs) ctx []) env blks m' os' k))
    (cert : internalContractOK fn = true := by first | assumption | rfl) :
    WPTerm prog cfg ext Q
      (.running (.stmt fn.body) callEnv callBlks m1 os
        (.callFrame env blks fn.retTy fn.body fs ctx k)) :=
  hspec.to_wpTerm_body_of_coerce hfn hvar hret hptys hbud
    (coerceCallArgs_of_valScalarTyped hlen hvt) hpush hpre hcont

end VCGen
