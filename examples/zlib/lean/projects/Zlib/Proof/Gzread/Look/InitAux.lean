import Zlib.Proof.Gzread.Look.InitInv
import Zlib.Proof.Gzread.Look.AllocC

/-! # `gz_look` init join: auxiliary memory facts (`Zlib.Proof.GzreadLookInitAux`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- A block-local byte-range change, viewed as a `MemMutRange` into an intermediate memory. -/
theorem gzr_mut_of_bytes {m m' : Mem} {b : BlockId} {lo hi : Nat}
    (h : ∀ blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk' ∧
      ∀ i, (i < lo ∨ hi ≤ i) → blk'.bytes i = blk.bytes i)
    (hsome : (m.blocks b).isSome = true) :
    ∃ mA : Mem, MemMutRange m mA b lo hi ∧ mA.blocks b = m'.blocks b := by
  obtain ⟨blk, hb⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨blk', hb', hmeta, hby⟩ := h blk hb
  let mA : Mem :=
    { blocks := fun x => if x = b then some blk' else m.blocks x
      nextBlock := m.nextBlock
      fresh := fun x hx => by
        by_cases hxb : x = b
        · subst hxb; have := m.fresh x hx; rw [hb] at this; cases this
        · simp only [hxb, ite_false]; exact m.fresh x hx }
  refine ⟨mA, ⟨Nat.le_refl _, fun x hx => by simp [mA, hx], fun blk0 hb0 => ?_⟩, by simp [mA, hb']⟩
  rw [hb] at hb0; cases hb0
  exact ⟨blk', by simp [mA], hmeta, hby⟩

theorem gzr_initW_nodup {gw : GzWitness} {ib ob : BlockId} {iw : InflateWitness} (hnd : gw.ownedList.Nodup)
    (hin : gw.in? = none) (hout : gw.out? = none) (hst : gw.stream? = none) (hwin : iw.win? = none)
    (h1 : ib ∉ gw.ownedList) (h2 : ob ∉ gw.ownedList) (h3 : iw.stBid ∉ gw.ownedList)
    (h12 : ib ≠ ob) (h13 : ib ≠ iw.stBid) (h23 : ob ≠ iw.stBid) :
    (gzrInitW gw ib ob iw).ownedList.Nodup := by
  have e : (gzrInitW gw ib ob iw).ownedList = gw.ownedList ++ [ib, ob, iw.stBid] := by
    simp [GzWitness.ownedList, hin, hout, hst, GzWitness.streamOwnedList, InflateWitness.ownedList, hwin]
  rw [e]
  refine List.nodup_append.mpr ⟨hnd, ?_, ?_⟩
  · simp [h12, h13, h23]
  · first
      | (intro a ha b hb hab; subst hab; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
         rcases hb with rfl | rfl | rfl <;> contradiction)
      | (intro a ha hb; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
         rcases hb with rfl | rfl | rfl <;> contradiction)

theorem gzr_alloc_osEff {tags : TypeEnv} {m m4 : Mem} {os os4 : OSState} {gz ib ob : BlockId} {vals : FieldVals}
    {w : BitVec 32} (hA : GzLookAfterAlloc tags m os gz vals w (.ptr ib 0) (.ptr ob 0) m4 os4)
    (hgz : (m.blocks gz).isSome = true) (hgzE : gz ≠ os.errnoBlk) :
    OSLocalEffect m m4 os os [(gz, 40, 64), (gz, 136, 248)] (fun _ => False) (fun b => b = ib ∨ b = ob)
      (fun _ => False) := by
  obtain ⟨_, hle4, _, hkeep4, hf1, hf2, _, hnew4, hgz4, hnb⟩ := hA
  have hT : ∀ b, TouchesBlock [(gz, 40, 64), (gz, 136, 248)] b → b = gz := by
    rintro b ⟨x, hx, hxb⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl <;> exact hxb.symm
  have hkind : ∀ b blk, m.blocks b = none → m4.blocks b = some blk → (b = ib ∨ b = ob) ∧ blk.kind = .heap ∧ blk.perm = .rw := by
    intro b blk hn hs
    rcases hnew4 b hn (by rw [hs]; rfl) with h | h
    · injection h with h1 _; subst h1
      rcases hf1 with h' | ⟨b', blk', e, _, hs', hk, hp, _⟩
      · cases h'
      · injection e with e1 _; subst e1; rw [hs] at hs'; cases hs'; exact ⟨Or.inl rfl, hk, hp⟩
    · injection h with h1 _; subst h1
      rcases hf2 with h' | ⟨b', blk', e, _, hs', hk, hp, _⟩
      · cases h'
      · injection e with e1 _; subst e1; rw [hs] at hs'; cases hs'; exact ⟨Or.inr rfl, hk, hp⟩
  refine ⟨hle4, rfl, id, Or.inl rfl, fun b hs hnt _ _ _ _ => hkeep4 b (fun he => hnt ⟨(gz, 40, 64), by simp, he.symm⟩) hs,
    fun b blk hb _ htm _ _ => ?_, fun eblk he _ _ => ?_, fun _ h => h.elim, fun b blk hb hn => ?_,
    fun b blk hn hs => ?_⟩
  · rcases htm with ht | ht
    · have := hT b ht; subst this
      obtain ⟨blk', hb', hmeta, hby⟩ := hgz4 blk hb
      refine ⟨blk', hb', hmeta, fun _ i hni => hby i ?_⟩
      rcases Nat.lt_or_ge i 48 with h | h
      · exact Or.inl h
      · rcases Nat.lt_or_ge i 64 with h' | h'
        · exact absurd ⟨(b, 40, 64), by simp, rfl, by dsimp only; omega, by dsimp only; omega⟩ hni
        · exact Or.inr h'
    · exact ht.elim
  · exact ⟨eblk, (hkeep4 _ (Ne.symm hgzE) (by rw [he]; rfl)).trans he, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun hc _ _ => hc⟩
  · exfalso
    by_cases hbg : b = gz
    · subst hbg; obtain ⟨_, hb', _⟩ := hgz4 blk hb; rw [hn] at hb'; cases hb'
    · rw [hkeep4 b hbg (by rw [hb]; rfl), hb] at hn; cases hn
  · obtain ⟨ha, hk, hp⟩ := hkind b blk hn hs
    exact ⟨hnb b hn (by rw [hs]; rfl), lt_nextBlock_of_some hs, Or.inr ⟨ha, hk, hp⟩⟩

end Zlib.Proof.Gzread
