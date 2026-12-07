import Semantics.Mem
import Logic.Interface.SepAlg

/-!
# Concrete Byte-Granular Heaplet & Stack-Fuel PCM (`Logic.Soundness.HeapPCM`)

Part of `Logic/Soundness/` (the ONLY layer allowed to import `Semantics/`).
Implements a real Separation Algebra (`SepAlg Heaplet`) tracking:
- Linear call-stack frame fuel (`stackFuel : Nat`) to rule out stack overflow (F-02/F-03);
- Disjoint byte-granular memory slices (`bytes : BlockId × Nat → Option MemByte`);
- Exclusive allocator-domain ownership tokens (`tokens : BlockId → Option AllocDomain`)
  to rule out cross-allocator free (F-01).

Upper proofs NEVER import this file and NEVER see `Heaplet`'s fields.
-/

namespace Logic.Soundness

open Core Semantics Logic.Interface

structure Heaplet where
  stackFuel : Nat
  bytes : BlockId × Nat → Option MemByte
  tokens : BlockId → Option AllocDomain

namespace Heaplet

def empty : Heaplet where
  stackFuel := 0
  bytes := fun _ => none
  tokens := fun _ => none

def ofStackFuel (k : Nat) : Heaplet where
  stackFuel := k
  bytes := fun _ => none
  tokens := fun _ => none

def compat (a b : Heaplet) : Prop :=
  (∀ k, a.bytes k = none ∨ b.bytes k = none) ∧
  (∀ bid, a.tokens bid = none ∨ b.tokens bid = none)

def op (a b : Heaplet) : Heaplet where
  stackFuel := a.stackFuel + b.stackFuel
  bytes := fun k => match a.bytes k with | some x => some x | none => b.bytes k
  tokens := fun bid => match a.tokens bid with | some d => some d | none => b.tokens bid

@[ext]
theorem ext {a b : Heaplet}
    (hs : a.stackFuel = b.stackFuel)
    (hb : ∀ k, a.bytes k = b.bytes k)
    (ht : ∀ bid, a.tokens bid = b.tokens bid) : a = b := by
  cases a; cases b
  simp only at hs hb ht
  subst hs
  have hb' : _ = _ := funext hb
  have ht' : _ = _ := funext ht
  subst hb' ht'
  rfl

theorem compat_symm (a b : Heaplet) (h : compat a b) : compat b a :=
  ⟨fun k => (h.1 k).symm, fun bid => (h.2 bid).symm⟩

theorem compat_emp_left (a : Heaplet) : compat empty a :=
  ⟨fun _ => .inl rfl, fun _ => .inl rfl⟩

theorem op_emp_left (a : Heaplet) : op empty a = a := by
  apply Heaplet.ext <;> simp [op, empty]

theorem op_comm (a b : Heaplet) (hc : compat a b) : op a b = op b a := by
  apply Heaplet.ext
  · exact Nat.add_comm _ _
  · intro k
    simp only [op]
    rcases hc.1 k with ha | hb
    · rw [ha]; cases b.bytes k <;> rfl
    · rw [hb]; cases a.bytes k <;> rfl
  · intro bid
    simp only [op]
    rcases hc.2 bid with ha | hb
    · rw [ha]; cases b.tokens bid <;> rfl
    · rw [hb]; cases a.tokens bid <;> rfl

theorem compat_assoc (a b c : Heaplet) (hab : compat a b) (habc : compat (op a b) c) :
    compat b c ∧ compat a (op b c) := by
  constructor
  · constructor
    · intro k
      rcases habc.1 k with hab0 | hc0
      · simp only [op] at hab0
        cases ha : a.bytes k with
        | some _ => rw [ha] at hab0; cases hab0
        | none => rw [ha] at hab0; exact .inl hab0
      · exact .inr hc0
    · intro bid
      rcases habc.2 bid with hab0 | hc0
      · simp only [op] at hab0
        cases ha : a.tokens bid with
        | some _ => rw [ha] at hab0; cases hab0
        | none => rw [ha] at hab0; exact .inl hab0
      · exact .inr hc0
  · constructor
    · intro k
      rcases hab.1 k with ha0 | hb0
      · exact .inl ha0
      · rcases habc.1 k with hab0 | hc0
        · simp only [op] at hab0
          cases ha : a.bytes k with
          | some _ => rw [ha] at hab0; cases hab0
          | none => exact .inl rfl
        · exact .inr (by simp [op, hb0, hc0])
    · intro bid
      rcases hab.2 bid with ha0 | hb0
      · exact .inl ha0
      · rcases habc.2 bid with hab0 | hc0
        · simp only [op] at hab0
          cases ha : a.tokens bid with
          | some _ => rw [ha] at hab0; cases hab0
          | none => exact .inl rfl
        · exact .inr (by simp [op, hb0, hc0])

theorem op_assoc (a b c : Heaplet) (_hab : compat a b) (_habc : compat (op a b) c) :
    op (op a b) c = op a (op b c) := by
  apply Heaplet.ext
  · exact Nat.add_assoc _ _ _
  · intro k; simp only [op]; cases a.bytes k <;> rfl
  · intro bid; simp only [op]; cases a.tokens bid <;> rfl

instance : SepAlg Heaplet where
  emp := empty
  compat := compat
  op := op
  compat_symm := compat_symm
  compat_emp_left := compat_emp_left
  op_emp_left := op_emp_left
  op_comm := op_comm
  compat_assoc := compat_assoc
  op_assoc := op_assoc

/-- Concrete interpretation of a `Heaplet` inside a machine memory `m`. -/
def Holds (m : Mem) (h : Heaplet) : Prop :=
  m.stackDepth + h.stackFuel ≤ m.maxStackDepth ∧
  (∀ b off byte, h.bytes (b, off) = some byte →
    ∃ blk, m.blocks b = some blk ∧ off < blk.size ∧ blk.bytes off = byte) ∧
  (∀ b dom, h.tokens b = some dom →
    ∃ blk, m.blocks b = some blk ∧ blk.domain = dom)

theorem holds_empty (m : Mem) (hs : m.stackDepth ≤ m.maxStackDepth) : Holds m empty := by
  refine ⟨by simpa [empty] using hs, ?_, ?_⟩
  · intro _ _ _ h; cases h
  · intro _ _ h; cases h

theorem holds_pushFrame {m m1 : Mem} {h : Heaplet}
    (hh : Holds m (op (ofStackFuel 1) h))
    (hpush : m.pushFrame = some m1) :
    Holds m1 h := by
  simp only [Mem.pushFrame] at hpush
  split at hpush
  · cases hpush
    refine ⟨?_, hh.2.1, hh.2.2⟩
    have hst := hh.1
    simp only [op, ofStackFuel] at hst
    dsimp only
    omega
  · cases hpush

theorem holds_popFrame {m : Mem} {h : Heaplet}
    (hh : Holds m h) (hpos : 0 < m.stackDepth) :
    Holds m.popFrame (op (ofStackFuel 1) h) := by
  refine ⟨?_, hh.2.1, hh.2.2⟩
  have hst := hh.1
  simp only [Mem.popFrame, op, ofStackFuel]
  omega

theorem stackFuel_split_eq (a b : Nat) :
    ofStackFuel (a + b) = op (ofStackFuel a) (ofStackFuel b) := by
  apply Heaplet.ext <;> simp [ofStackFuel, op]

theorem compat_ofStackFuel (a b : Nat) : compat (ofStackFuel a) (ofStackFuel b) :=
  ⟨fun _ => .inl rfl, fun _ => .inl rfl⟩

theorem holds_freeStack_nil (m : Mem) (h : Heaplet) (hh : Holds m h) :
    Holds (m.freeStack []) h := by
  have heq : m.freeStack [] = m := by
    cases m
    simp [Mem.freeStack]
  rwa [heq]

end Heaplet
end Logic.Soundness
