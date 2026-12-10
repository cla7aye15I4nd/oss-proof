import Logic.Soundness.MemSound

/-!
# Stack blocks of a frame (`Logic.Heap.Stack`)

A frame's address-taken locals live in stack blocks, which `Semantics.stepStmt` frees with
`Mem.freeStack` when a scope is left and when the function returns. `stackOwned blks` is the
ownership that justifies this; `holds_freeStack` frees any list of blocks each of which is owned
or already dead, which is what the frame's own list is (`Logic.LocalsAre.stk`).
-/

namespace Logic

open Core Semantics Logic.Soundness
open Logic.Interface (IProp)
open Logic.Interface.SepExpr (evalList removeFirst removeFirst_sound)

/-- Ownership of the stack block `b` with all of its bytes. -/
def stackSlot (b : Nat) : IProp Heaplet :=
  fun h => ∃ sz, IProp.sep (c99BlockOwned b .stack sz)
    (fun h' => ∃ bs : List (Option UInt8), bs.length = sz ∧ c99ByteSlice b 0 bs h') h

/-- Ownership of every stack block in `blks`. -/
def stackOwned (blks : List Nat) : IProp Heaplet := evalList stackSlot blks

theorem stackOwned_nil : stackOwned [] Heaplet.empty := rfl

theorem stackSlot_heaplet {b : Nat} {h : Heaplet} (hs : stackSlot b h) :
    ∃ (bm : BlockMeta) (raw : List MemByte), raw.length = bm.size ∧
      h = Heaplet.op (Heaplet.ofAllocBlk b .stack bm) (Heaplet.ofBytesOnly b 0 raw) := by
  obtain ⟨sz, hBlk, hSl, _, heq, ⟨bm, hbmSz, _, _, _, _, hBlkEq⟩,
    ⟨bs, hbsLen, _, raw, ⟨hrLen, _⟩, hSlEq⟩⟩ := hs
  refine ⟨bm, raw, by omega, ?_⟩
  rw [heq, hBlkEq, hSlEq]; rfl

private theorem removeFirst_of_mem {a : Nat} :
    ∀ {xs : List Nat}, a ∈ xs → ∃ rest, removeFirst a xs = some rest
  | x :: xs, h => by
    by_cases hx : x = a
    · exact ⟨xs, by simp [removeFirst, hx]⟩
    · obtain ⟨rest, hr⟩ := removeFirst_of_mem (xs := xs)
        (by rcases List.mem_cons.mp h with h | h; exact absurd h.symm hx; exact h)
      exact ⟨x :: rest, by simp [removeFirst, hx, hr]⟩

private theorem mem_removeFirst {a b : Nat} (hne : b ≠ a) :
    ∀ {xs rest : List Nat}, removeFirst a xs = some rest → b ∈ xs → b ∈ rest
  | x :: xs, rest, hr, hb => by
    by_cases hx : x = a
    · simp only [removeFirst, hx, ↓reduceIte, Option.some.injEq] at hr
      subst hr
      rcases List.mem_cons.mp hb with h | h
      · exact absurd (h.trans hx) hne
      · exact h
    · simp only [removeFirst, hx, ↓reduceIte, Option.map_eq_some_iff] at hr
      obtain ⟨rs, hrs, rfl⟩ := hr
      rcases List.mem_cons.mp hb with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_removeFirst hne hrs h)

theorem blocks_dropBlock_self (m : Mem) (b : BlockId) : (m.dropBlock b).blocks b = none := by
  simp only [Mem.dropBlock, Mem.blocks, Array.getD_eq_getD_getElem?]
  by_cases hb : b < m.blockArr.size <;> simp [hb]

theorem blocks_dropBlock_none {m : Mem} {b b' : BlockId} (h : m.blocks b' = none) :
    (m.dropBlock b).blocks b' = none := by
  simp only [Mem.dropBlock, Mem.blocks, Array.getD_eq_getD_getElem?] at h ⊢
  rw [Array.getElem?_setIfInBounds]
  split
  · split <;> simp
  · exact h

theorem freeStack_single_dead {m : Mem} {b : BlockId} (h : m.blocks b = none) :
    m.freeStack [b] = m := by
  cases m with
  | mk arr hi hinv sd msd sp =>
    have h' : arr.getD b none = none := h
    simp only [Mem.freeStack, Mem.freeStackArr, List.foldl_cons, List.foldl_nil, h']

/-- **Freeing stack blocks.** Every block of `sblks` is owned (`stackOwned S`) or already dead;
freeing them keeps the frame `F`. The ownership that is left over is returned as `h'`. -/
theorem holds_freeStack {g : GlobalAddrEnv} {F : Heaplet} :
    ∀ (sblks : List BlockId) (S : List Nat) (m : Mem) (h : Heaplet),
      stackOwned S h → Heaplet.compat h F → Heaplet.Holds g m (Heaplet.op h F) →
      (∀ b ∈ sblks, b ∈ S ∨ m.blocks b = none) →
      ∃ h', Heaplet.compat h' F ∧ Heaplet.Holds g (m.freeStack sblks) (Heaplet.op h' F) ∧
        (m.freeStack sblks).stackDepth = m.stackDepth ∧
        (∀ b' rbs, m.hasRoCStr b' rbs → (m.freeStack sblks).hasRoCStr b' rbs)
  | [], _, m, h, _, hc, hh, _ =>
    ⟨h, hc, Heaplet.holds_freeStack_nil g m _ hh, rfl, fun _ _ hro => hro⟩
  | b :: rest, S, m, h, hS, hc, hh, hin => by
    rw [Heaplet.freeStack_cons_eq]
    by_cases hb : b ∈ S
    · obtain ⟨S', hrem⟩ := removeFirst_of_mem hb
      obtain ⟨h1, h2, hc12, rfl, hslot, hS'⟩ := (removeFirst_sound stackSlot hrem).1 h hS
      obtain ⟨bm, raw, hlen, rfl⟩ := stackSlot_heaplet hslot
      have ⟨hc2F, hc1⟩ := Heaplet.compat_assoc _ h2 F hc12 hc
      have hh' : Heaplet.Holds g m (Heaplet.op
          (Heaplet.op (Heaplet.ofAllocBlk b .stack bm) (Heaplet.ofBytesOnly b 0 raw))
          (Heaplet.op h2 F)) := by
        rw [← Heaplet.op_assoc _ h2 F hc12 hc]; exact hh
      obtain ⟨blk, hblk, hdom, _, _, hdrop, hsd, hro1⟩ := Heaplet.holds_dropBlock hlen hc1 hh'
      rw [Heaplet.freeStack_singleton_eq_dropBlock hblk hdom]
      obtain ⟨h', hc', hh'', hsd', hro2⟩ := holds_freeStack rest S' (m.dropBlock b) h2 hS' hc2F hdrop
        (fun b' hb' => by
          by_cases hbb : b' = b
          · subst hbb; exact .inr (blocks_dropBlock_self m b')
          · rcases hin b' (List.mem_cons_of_mem _ hb') with hm | hd
            · exact .inl (mem_removeFirst hbb hrem hm)
            · exact .inr (blocks_dropBlock_none hd))
      exact ⟨h', hc', hh'', hsd'.trans hsd, fun b' rbs hro => hro2 b' rbs (hro1 b' rbs hro)⟩
    · have hd : m.blocks b = none := (hin b List.mem_cons_self).resolve_left hb
      rw [freeStack_single_dead hd]
      exact holds_freeStack rest S m h hS hc hh (fun b' hb' => hin b' (List.mem_cons_of_mem _ hb'))

end Logic
