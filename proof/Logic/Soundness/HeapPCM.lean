import Semantics.Step
import Logic.Interface.SepAlg

/-!
# Concrete Byte-Granular Heaplet, Block-Metadata, Stack-Fuel & Global PCM (`Logic.Soundness.HeapPCM`)

Part of `Logic/Soundness/` (the ONLY layer allowed to import `Semantics/`).
Implements a real Separation Algebra (`SepAlg Heaplet`) tracking:
- Linear call-stack frame fuel (`stackFuel : Nat`) to rule out unbounded recursion stack overflow;
- Disjoint byte-granular memory slices (`bytes : BlockId × Nat → Option MemByte`);
- Exclusive allocator-domain ownership tokens (`tokens : BlockId → Option AllocDomain`)
  to rule out cross-allocator free;
- Persistent/agreeable read-only `.rodata` string-literal certificates
  (`roStrs : BlockId → Option (List UInt8)`);
- Persistent/agreeable block layout & permission metadata (`blkMeta : BlockId → Option BlockMeta`),
  allowing distinct fields of the same struct/array block to compose cleanly via `∗`;
- Persistent/agreeable global symbol address certificates (`globAddrs : SymRef → Option BlockId`).

Upper proofs NEVER import this file and NEVER see `Heaplet`'s fields.
-/

namespace Logic.Soundness

open Core Semantics Logic.Interface

/-- Immutable metadata of a live memory block (size, alignment, permission, base address). -/
structure BlockMeta where
  size : Nat
  align : Nat
  perm : Perm
  baseAddr : Nat
  roRanges : List (Nat × Nat) := []
  deriving DecidableEq, Repr

structure Heaplet where
  stackFuel : Nat
  bytes : BlockId × Nat → Option MemByte
  tokens : BlockId → Option AllocDomain
  roStrs : BlockId → Option (List UInt8)
  blkMeta : BlockId → Option BlockMeta
  globAddrs : SymRef → Option BlockId
  roBytes : BlockId × Nat → Option MemByte
  allocBlk : BlockId → Option (AllocDomain × BlockMeta)
  blkInfo : BlockId → Option BlockMeta := fun _ => none

namespace Heaplet

def optOp {α : Type} (x y : Option α) : Option α :=
  match x with | some v => some v | none => y

def empty : Heaplet where
  stackFuel := 0
  bytes := fun _ => none
  tokens := fun _ => none
  roStrs := fun _ => none
  blkMeta := fun _ => none
  globAddrs := fun _ => none
  roBytes := fun _ => none
  allocBlk := fun _ => none
  blkInfo := fun _ => none

def ofStackFuel (k : Nat) : Heaplet :=
  { empty with stackFuel := k }

def ofRoStr (b : BlockId) (bs : List UInt8) : Heaplet :=
  { empty with roStrs := fun x => if x == b then some bs else none }

def ofBlkMeta (b : BlockId) (bm : BlockMeta) : Heaplet :=
  { empty with blkMeta := fun x => if x == b then some bm else none }

def ofBlkInfo (b : BlockId) (bm : BlockMeta) : Heaplet :=
  { empty with blkInfo := fun x => if x == b then some bm else none }

def ofAllocBlk (b : BlockId) (dom : AllocDomain) (bm : BlockMeta) : Heaplet :=
  { empty with
    allocBlk := fun x => if x == b then some (dom, bm) else none
    blkInfo := fun x => if x == b then some bm else none }

def ofBytesOnly (b : BlockId) (off : Nat) (bs : List MemByte) : Heaplet :=
  { empty with
    bytes := fun (bid, i) =>
      if bid == b ∧ off ≤ i ∧ i < off + bs.length then bs[i - off]? else none }

def ofBytes (b : BlockId) (off : Nat) (bs : List MemByte) (bm : BlockMeta) : Heaplet :=
  { empty with
    bytes := fun (bid, i) =>
      if bid == b ∧ off ≤ i ∧ i < off + bs.length then bs[i - off]? else none
    blkInfo := fun x => if x == b then some bm else none }

def ofGlobalBytes (sym : SymRef) (b : BlockId) (bs : List MemByte) (bm : BlockMeta) : Heaplet :=
  { empty with
    bytes := fun (bid, i) =>
      if bid == b ∧ i < bs.length then bs[i]? else none
    blkMeta := fun x => if x == b then some bm else none
    globAddrs := fun s => if s = sym then some b else none }

/-- Read-only shared (agreement) snapshot of initial `.stack` bytes (disjoint from exclusive
writable `bytes`; used to back `posix_argv` ownership without turning back into write ownership). -/
def ofStackSnapshot (m : Mem) : Heaplet :=
  { empty with
    roBytes := fun (bid, i) =>
      match m.blocks bid with
      | some blk => if blk.domain == .stack && decide (i < blk.size) then some (blk.bytes i) else none
      | none => none }

def compatExt (a b : Heaplet) : Prop :=
  (∀ bid, (a.allocBlk bid = none ∨ b.allocBlk bid = none) ∧
          (a.allocBlk bid = none ∨ b.blkMeta bid = none) ∧
          (a.blkMeta bid = none ∨ b.allocBlk bid = none) ∧
          (a.allocBlk bid = none ∨ b.roStrs bid = none) ∧
          (a.roStrs bid = none ∨ b.allocBlk bid = none) ∧
          (a.allocBlk bid = none ∨ b.tokens bid = none) ∧
          (a.tokens bid = none ∨ b.allocBlk bid = none)) ∧
  (∀ k, (a.allocBlk k.1 = none ∨ b.roBytes k = none) ∧
        (a.roBytes k = none ∨ b.allocBlk k.1 = none)) ∧
  (∀ bid, a.blkInfo bid = none ∨ b.blkInfo bid = none ∨ a.blkInfo bid = b.blkInfo bid)

def compat (a b : Heaplet) : Prop :=
  (∀ k, a.bytes k = none ∨ b.bytes k = none) ∧
  (∀ bid, a.tokens bid = none ∨ b.tokens bid = none) ∧
  (∀ bid, a.roStrs bid = none ∨ b.roStrs bid = none ∨ a.roStrs bid = b.roStrs bid) ∧
  (∀ bid, a.blkMeta bid = none ∨ b.blkMeta bid = none ∨ a.blkMeta bid = b.blkMeta bid) ∧
  (∀ sym, a.globAddrs sym = none ∨ b.globAddrs sym = none ∨ a.globAddrs sym = b.globAddrs sym) ∧
  (∀ k, (a.roBytes k = none ∨ b.roBytes k = none ∨ a.roBytes k = b.roBytes k) ∧
        (a.bytes k = none ∨ b.roBytes k = none) ∧
        (a.roBytes k = none ∨ b.bytes k = none)) ∧
  compatExt a b

def op (a b : Heaplet) : Heaplet where
  stackFuel := a.stackFuel + b.stackFuel
  bytes := fun k => optOp (a.bytes k) (b.bytes k)
  tokens := fun bid => optOp (a.tokens bid) (b.tokens bid)
  roStrs := fun bid => optOp (a.roStrs bid) (b.roStrs bid)
  blkMeta := fun bid => optOp (a.blkMeta bid) (b.blkMeta bid)
  globAddrs := fun sym => optOp (a.globAddrs sym) (b.globAddrs sym)
  roBytes := fun k => optOp (a.roBytes k) (b.roBytes k)
  allocBlk := fun bid => optOp (a.allocBlk bid) (b.allocBlk bid)
  blkInfo := fun bid => optOp (a.blkInfo bid) (b.blkInfo bid)

@[ext]
theorem ext {a b : Heaplet}
    (hs : a.stackFuel = b.stackFuel)
    (hb : ∀ k, a.bytes k = b.bytes k)
    (ht : ∀ bid, a.tokens bid = b.tokens bid)
    (hr : ∀ bid, a.roStrs bid = b.roStrs bid)
    (hm : ∀ bid, a.blkMeta bid = b.blkMeta bid)
    (hg : ∀ sym, a.globAddrs sym = b.globAddrs sym)
    (hro : ∀ k, a.roBytes k = b.roBytes k)
    (ha : ∀ bid, a.allocBlk bid = b.allocBlk bid)
    (hi : ∀ bid, a.blkInfo bid = b.blkInfo bid) : a = b := by
  cases a; cases b
  simp only at hs hb ht hr hm hg hro ha hi
  subst hs
  have hb' : _ = _ := funext hb
  have ht' : _ = _ := funext ht
  have hr' : _ = _ := funext hr
  have hm' : _ = _ := funext hm
  have hg' : _ = _ := funext hg
  have hro' : _ = _ := funext hro
  have ha' : _ = _ := funext ha
  have hi' : _ = _ := funext hi
  subst hb' ht' hr' hm' hg' hro' ha' hi'
  rfl

private theorem agree_symm {α : Type} {x y : Option α}
    (h : x = none ∨ y = none ∨ x = y) : y = none ∨ x = none ∨ y = x := by
  rcases h with hx | hy | hxy
  · exact .inr (.inl hx)
  · exact .inl hy
  · exact .inr (.inr hxy.symm)

theorem compat_symm (a b : Heaplet) (h : compat a b) : compat b a :=
  ⟨fun k => (h.1 k).symm,
   fun bid => (h.2.1 bid).symm,
   fun bid => agree_symm (h.2.2.1 bid),
   fun bid => agree_symm (h.2.2.2.1 bid),
   fun sym => agree_symm (h.2.2.2.2.1 sym),
   fun k => ⟨agree_symm (h.2.2.2.2.2.1 k).1, (h.2.2.2.2.2.1 k).2.2.symm, (h.2.2.2.2.2.1 k).2.1.symm⟩,
   ⟨fun bid =>
      let e := h.2.2.2.2.2.2.1 bid
      ⟨e.1.symm, e.2.2.1.symm, e.2.1.symm, e.2.2.2.2.1.symm, e.2.2.2.1.symm,
       e.2.2.2.2.2.2.symm, e.2.2.2.2.2.1.symm⟩,
    fun k =>
      let e := h.2.2.2.2.2.2.2.1 k
      ⟨e.2.symm, e.1.symm⟩,
    fun bid => agree_symm (h.2.2.2.2.2.2.2.2 bid)⟩⟩

theorem compat_emp_left (a : Heaplet) : compat empty a :=
  ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl,
   fun _ => ⟨.inl rfl, .inl rfl, .inl rfl⟩,
   ⟨fun _ => ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl⟩,
    fun _ => ⟨.inl rfl, .inl rfl⟩,
    fun _ => .inl rfl⟩⟩

theorem op_emp_left (a : Heaplet) : op empty a = a := by
  apply Heaplet.ext <;> simp [op, optOp, empty]

private theorem optOp_comm_excl {α : Type} (x y : Option α) (h : x = none ∨ y = none) :
    optOp x y = optOp y x := by
  cases x <;> cases y <;> simp [optOp] at h ⊢

private theorem optOp_comm_agree {α : Type} (x y : Option α) (h : x = none ∨ y = none ∨ x = y) :
    optOp x y = optOp y x := by
  cases x <;> cases y <;> simp [optOp] at h ⊢
  exact h

theorem op_comm (a b : Heaplet) (hc : compat a b) : op a b = op b a := by
  apply Heaplet.ext
  · exact Nat.add_comm _ _
  · intro k; exact optOp_comm_excl _ _ (hc.1 k)
  · intro bid; exact optOp_comm_excl _ _ (hc.2.1 bid)
  · intro bid; exact optOp_comm_agree _ _ (hc.2.2.1 bid)
  · intro bid; exact optOp_comm_agree _ _ (hc.2.2.2.1 bid)
  · intro sym; exact optOp_comm_agree _ _ (hc.2.2.2.2.1 sym)
  · intro k; exact optOp_comm_agree _ _ (hc.2.2.2.2.2.1 k).1
  · intro bid; exact optOp_comm_excl _ _ (hc.2.2.2.2.2.2.1 bid).1
  · intro bid; exact optOp_comm_agree _ _ (hc.2.2.2.2.2.2.2.2 bid)

private theorem excl_assoc {α : Type} (x y z : Option α)
    (hxy : x = none ∨ y = none)
    (hxyz : optOp x y = none ∨ z = none) :
    (y = none ∨ z = none) ∧ (x = none ∨ optOp y z = none) := by
  cases x <;> cases y <;> cases z <;> simp [optOp] at hxy hxyz ⊢

private theorem agree_assoc {α : Type} (x y z : Option α)
    (hxy : x = none ∨ y = none ∨ x = y)
    (hxyz : optOp x y = none ∨ z = none ∨ optOp x y = z) :
    (y = none ∨ z = none ∨ y = z) ∧ (x = none ∨ optOp y z = none ∨ x = optOp y z) := by
  cases x <;> cases y <;> cases z <;> simp [optOp] at hxy hxyz ⊢
  · exact hxyz
  · exact hxyz
  · exact hxy
  · exact ⟨hxy.symm.trans hxyz, hxy⟩

private theorem rw_assoc {α β : Type} (wa wb wc : Option α) (ra rb rc : Option β)
    (h1 : wa = none ∨ rb = none) (h2 : ra = none ∨ wb = none)
    (h3 : optOp wa wb = none ∨ rc = none) (h4 : optOp ra rb = none ∨ wc = none) :
    ((wb = none ∨ rc = none) ∧ (rb = none ∨ wc = none)) ∧
    ((wa = none ∨ optOp rb rc = none) ∧ (ra = none ∨ optOp wb wc = none)) := by
  cases wa <;> cases wb <;> cases wc <;> cases ra <;> cases rb <;> cases rc <;>
    simp [optOp] at h1 h2 h3 h4 ⊢

theorem compat_assoc (a b c : Heaplet) (hab : compat a b) (habc : compat (op a b) c) :
    compat b c ∧ compat a (op b c) :=
  ⟨⟨fun k => (excl_assoc _ _ _ (hab.1 k) (habc.1 k)).1,
    fun bid => (excl_assoc _ _ _ (hab.2.1 bid) (habc.2.1 bid)).1,
    fun bid => (agree_assoc _ _ _ (hab.2.2.1 bid) (habc.2.2.1 bid)).1,
    fun bid => (agree_assoc _ _ _ (hab.2.2.2.1 bid) (habc.2.2.2.1 bid)).1,
    fun sym => (agree_assoc _ _ _ (hab.2.2.2.2.1 sym) (habc.2.2.2.2.1 sym)).1,
    fun k =>
      let hrw := rw_assoc (a.bytes k) (b.bytes k) (c.bytes k) (a.roBytes k) (b.roBytes k) (c.roBytes k)
        (hab.2.2.2.2.2.1 k).2.1 (hab.2.2.2.2.2.1 k).2.2 (habc.2.2.2.2.2.1 k).2.1 (habc.2.2.2.2.2.1 k).2.2
      ⟨(agree_assoc _ _ _ (hab.2.2.2.2.2.1 k).1 (habc.2.2.2.2.2.1 k).1).1, hrw.1.1, hrw.1.2⟩,
    ⟨fun bid =>
      let ea := hab.2.2.2.2.2.2.1 bid
      let ec := habc.2.2.2.2.2.2.1 bid
      let hm := rw_assoc (a.allocBlk bid) (b.allocBlk bid) (c.allocBlk bid) (a.blkMeta bid) (b.blkMeta bid) (c.blkMeta bid)
        ea.2.1 ea.2.2.1 ec.2.1 ec.2.2.1
      let hr := rw_assoc (a.allocBlk bid) (b.allocBlk bid) (c.allocBlk bid) (a.roStrs bid) (b.roStrs bid) (c.roStrs bid)
        ea.2.2.2.1 ea.2.2.2.2.1 ec.2.2.2.1 ec.2.2.2.2.1
      let ht := rw_assoc (a.allocBlk bid) (b.allocBlk bid) (c.allocBlk bid) (a.tokens bid) (b.tokens bid) (c.tokens bid)
        ea.2.2.2.2.2.1 ea.2.2.2.2.2.2 ec.2.2.2.2.2.1 ec.2.2.2.2.2.2
      ⟨(excl_assoc _ _ _ ea.1 ec.1).1, hm.1.1, hm.1.2, hr.1.1, hr.1.2, ht.1.1, ht.1.2⟩,
     fun k =>
      (rw_assoc (a.allocBlk k.1) (b.allocBlk k.1) (c.allocBlk k.1) (a.roBytes k) (b.roBytes k) (c.roBytes k)
        (hab.2.2.2.2.2.2.2.1 k).1 (hab.2.2.2.2.2.2.2.1 k).2 (habc.2.2.2.2.2.2.2.1 k).1 (habc.2.2.2.2.2.2.2.1 k).2).1,
     fun bid => (agree_assoc _ _ _ (hab.2.2.2.2.2.2.2.2 bid) (habc.2.2.2.2.2.2.2.2 bid)).1⟩⟩,
   ⟨fun k => (excl_assoc _ _ _ (hab.1 k) (habc.1 k)).2,
    fun bid => (excl_assoc _ _ _ (hab.2.1 bid) (habc.2.1 bid)).2,
    fun bid => (agree_assoc _ _ _ (hab.2.2.1 bid) (habc.2.2.1 bid)).2,
    fun bid => (agree_assoc _ _ _ (hab.2.2.2.1 bid) (habc.2.2.2.1 bid)).2,
    fun sym => (agree_assoc _ _ _ (hab.2.2.2.2.1 sym) (habc.2.2.2.2.1 sym)).2,
    fun k =>
      let hrw := rw_assoc (a.bytes k) (b.bytes k) (c.bytes k) (a.roBytes k) (b.roBytes k) (c.roBytes k)
        (hab.2.2.2.2.2.1 k).2.1 (hab.2.2.2.2.2.1 k).2.2 (habc.2.2.2.2.2.1 k).2.1 (habc.2.2.2.2.2.1 k).2.2
      ⟨(agree_assoc _ _ _ (hab.2.2.2.2.2.1 k).1 (habc.2.2.2.2.2.1 k).1).2, hrw.2.1, hrw.2.2⟩,
    ⟨fun bid =>
      let ea := hab.2.2.2.2.2.2.1 bid
      let ec := habc.2.2.2.2.2.2.1 bid
      let hm := rw_assoc (a.allocBlk bid) (b.allocBlk bid) (c.allocBlk bid) (a.blkMeta bid) (b.blkMeta bid) (c.blkMeta bid)
        ea.2.1 ea.2.2.1 ec.2.1 ec.2.2.1
      let hr := rw_assoc (a.allocBlk bid) (b.allocBlk bid) (c.allocBlk bid) (a.roStrs bid) (b.roStrs bid) (c.roStrs bid)
        ea.2.2.2.1 ea.2.2.2.2.1 ec.2.2.2.1 ec.2.2.2.2.1
      let ht := rw_assoc (a.allocBlk bid) (b.allocBlk bid) (c.allocBlk bid) (a.tokens bid) (b.tokens bid) (c.tokens bid)
        ea.2.2.2.2.2.1 ea.2.2.2.2.2.2 ec.2.2.2.2.2.1 ec.2.2.2.2.2.2
      ⟨(excl_assoc _ _ _ ea.1 ec.1).2, hm.2.1, hm.2.2, hr.2.1, hr.2.2, ht.2.1, ht.2.2⟩,
     fun k =>
      (rw_assoc (a.allocBlk k.1) (b.allocBlk k.1) (c.allocBlk k.1) (a.roBytes k) (b.roBytes k) (c.roBytes k)
        (hab.2.2.2.2.2.2.2.1 k).1 (hab.2.2.2.2.2.2.2.1 k).2 (habc.2.2.2.2.2.2.2.1 k).1 (habc.2.2.2.2.2.2.2.1 k).2).2,
     fun bid => (agree_assoc _ _ _ (hab.2.2.2.2.2.2.2.2 bid) (habc.2.2.2.2.2.2.2.2 bid)).2⟩⟩⟩

theorem op_assoc (a b c : Heaplet) (_hab : compat a b) (_habc : compat (op a b) c) :
    op (op a b) c = op a (op b c) := by
  apply Heaplet.ext
  · exact Nat.add_assoc _ _ _
  · intro k; simp only [op, optOp]; cases a.bytes k <;> rfl
  · intro bid; simp only [op, optOp]; cases a.tokens bid <;> rfl
  · intro bid; simp only [op, optOp]; cases a.roStrs bid <;> rfl
  · intro bid; simp only [op, optOp]; cases a.blkMeta bid <;> rfl
  · intro sym; simp only [op, optOp]; cases a.globAddrs sym <;> rfl
  · intro k; simp only [op, optOp]; cases a.roBytes k <;> rfl
  · intro bid; simp only [op, optOp]; cases a.allocBlk bid <;> rfl
  · intro bid; simp only [op, optOp]; cases a.blkInfo bid <;> rfl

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

/-- Concrete interpretation of a `Heaplet` inside a machine memory `m` and fixed `globals`. -/
def Holds (globals : GlobalAddrEnv) (m : Mem) (h : Heaplet) : Prop :=
  m.stackDepth + h.stackFuel ≤ m.maxStackDepth ∧
  (∀ b off byte, h.bytes (b, off) = some byte →
    ∃ blk, m.blocks b = some blk ∧ off < blk.size ∧ blk.bytes off = byte) ∧
  (∀ b dom, h.tokens b = some dom →
    ∃ blk, m.blocks b = some blk ∧ blk.domain = dom) ∧
  (∀ b bs, h.roStrs b = some bs → m.hasRoCStr b bs) ∧
  (∀ b bm, h.blkMeta b = some bm →
    ∃ blk, m.blocks b = some blk ∧ blk.size = bm.size ∧ blk.align = bm.align ∧
      blk.perm = bm.perm ∧ blk.baseAddr = bm.baseAddr ∧ blk.roRanges = bm.roRanges) ∧
  (∀ sym b, h.globAddrs sym = some b → ∃ gty, globals[sym]? = some (b, gty)) ∧
  (∀ b off byte, h.roBytes (b, off) = some byte →
    ∃ blk, m.blocks b = some blk ∧ off < blk.size ∧ blk.bytes off = byte) ∧
  (∀ b dom bm, h.allocBlk b = some (dom, bm) →
    bm.perm = .rw ∧ ∃ blk, m.blocks b = some blk ∧ blk.domain = dom ∧ blk.size = bm.size ∧
      blk.align = bm.align ∧ blk.perm = bm.perm ∧ blk.baseAddr = bm.baseAddr ∧ blk.roRanges = []) ∧
  (∀ b bm, h.blkInfo b = some bm →
    b < m.blockArr.size ∧
    ∀ blk, m.blocks b = some blk →
      blk.size = bm.size ∧ blk.align = bm.align ∧ blk.perm = bm.perm ∧
      blk.baseAddr = bm.baseAddr ∧ blk.roRanges = bm.roRanges)

theorem holds_empty (globals : GlobalAddrEnv) (m : Mem) (hs : m.stackDepth ≤ m.maxStackDepth) :
    Holds globals m empty := by
  refine ⟨by simpa [empty] using hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ h; cases h
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · intro _ _ _ h; cases h
  · intro _ _ _ h; cases h
  · intro _ _ h; cases h

theorem holds_pushFrame {globals : GlobalAddrEnv} {m m1 : Mem} {h : Heaplet}
    (hh : Holds globals m (op (ofStackFuel 1) h))
    (hpush : m.pushFrame = some m1) :
    Holds globals m1 h := by
  simp only [Mem.pushFrame] at hpush
  split at hpush
  · cases hpush
    refine ⟨?_, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1, hh.2.2.2.2.2.2.1,
      hh.2.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2⟩
    have hst := hh.1
    simp only [op, ofStackFuel, empty] at hst
    dsimp only
    omega
  · cases hpush

theorem holds_popFrame {globals : GlobalAddrEnv} {m : Mem} {h : Heaplet}
    (hh : Holds globals m h) (hpos : 0 < m.stackDepth) :
    Holds globals m.popFrame (op (ofStackFuel 1) h) := by
  refine ⟨?_, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1, hh.2.2.2.2.2.2.1,
    hh.2.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2⟩
  have hst := hh.1
  simp only [Mem.popFrame, op, ofStackFuel, empty]
  omega

theorem stackFuel_split_eq (a b : Nat) :
    ofStackFuel (a + b) = op (ofStackFuel a) (ofStackFuel b) := by
  apply Heaplet.ext <;> simp [ofStackFuel, empty, op, optOp]

theorem compat_ofStackFuel (a b : Nat) : compat (ofStackFuel a) (ofStackFuel b) :=
  ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl,
   fun _ => ⟨.inl rfl, .inl rfl, .inl rfl⟩,
   ⟨fun _ => ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl⟩,
    fun _ => ⟨.inl rfl, .inl rfl⟩,
    fun _ => .inl rfl⟩⟩

theorem op_ofBlkMeta_self (b : BlockId) (bm : BlockMeta) :
    op (ofBlkMeta b bm) (ofBlkMeta b bm) = ofBlkMeta b bm := by
  apply Heaplet.ext
  · rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro bid; simp only [op, optOp]; cases (ofBlkMeta b bm).blkMeta bid <;> rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl

theorem op_ofBlkInfo_self (b : BlockId) (bm : BlockMeta) :
    op (ofBlkInfo b bm) (ofBlkInfo b bm) = ofBlkInfo b bm := by
  apply Heaplet.ext
  · rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro bid; simp only [op, optOp]; cases (ofBlkInfo b bm).blkInfo bid <;> rfl

theorem compat_ofBlkInfo_ofAllocBlk (b : BlockId) (dom : AllocDomain) (bm : BlockMeta) :
    compat (ofAllocBlk b dom bm) (ofBlkInfo b bm) := by
  refine ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl,
    fun _ => .inl rfl, fun _ => ⟨.inl rfl, .inl rfl, .inl rfl⟩,
    ⟨fun _ => ⟨.inr rfl, .inr rfl, .inl rfl, .inr rfl, .inl rfl, .inr rfl, .inl rfl⟩,
     fun _ => ⟨.inr rfl, .inl rfl⟩,
     fun bid => .inr (.inr (by simp [ofAllocBlk, ofBlkInfo, empty]))⟩⟩

theorem op_ofAllocBlk_ofBlkInfo (b : BlockId) (dom : AllocDomain) (bm : BlockMeta) :
    op (ofAllocBlk b dom bm) (ofBlkInfo b bm) = ofAllocBlk b dom bm := by
  apply Heaplet.ext
  · rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro bid; by_cases h : bid = b <;> simp [op, optOp, ofAllocBlk, ofBlkInfo, empty, h]
  · intro bid; by_cases h : bid = b <;> simp [op, optOp, ofAllocBlk, ofBlkInfo, empty, h]

theorem compat_ofBytesOnly_ofBlkInfo (b : BlockId) (off : Nat) (bs : List MemByte) (bm : BlockMeta) :
    compat (ofBytesOnly b off bs) (ofBlkInfo b bm) :=
  ⟨fun _ => .inr rfl, fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl,
   fun _ => .inl rfl, fun _ => ⟨.inl rfl, .inr rfl, .inl rfl⟩,
   ⟨fun _ => ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl⟩,
    fun _ => ⟨.inl rfl, .inl rfl⟩,
    fun _ => .inl rfl⟩⟩

theorem ofBytes_eq_op (b : BlockId) (off : Nat) (bs : List MemByte) (bm : BlockMeta) :
    ofBytes b off bs bm = op (ofBytesOnly b off bs) (ofBlkInfo b bm) := by
  apply Heaplet.ext
  · rfl
  · intro k; simp only [op, optOp, ofBytes, ofBytesOnly, ofBlkInfo, empty]
    cases (if k.1 == b ∧ off ≤ k.2 ∧ k.2 < off + bs.length then bs[k.2 - off]? else none) <;> rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; simp [op, optOp, ofBytes, ofBytesOnly, ofBlkInfo, empty]

theorem holds_freeStack_nil (globals : GlobalAddrEnv) (m : Mem) (h : Heaplet)
    (hh : Holds globals m h) :
    Holds globals (m.freeStack []) h := by
  have heq : m.freeStack [] = m := by
    cases m
    simp [Mem.freeStack, Mem.freeStackArr]
  rwa [heq]

theorem hasRoCStr_unique {m : Mem} {b : BlockId} {bs1 bs2 : List UInt8}
    (h1 : m.hasRoCStr b bs1) (h2 : m.hasRoCStr b bs2) : bs1 = bs2 := by
  rcases h1 with ⟨_, blk1, hb1, _, _, hsz1, hby1, _⟩
  rcases h2 with ⟨_, blk2, hb2, _, _, hsz2, hby2, _⟩
  rw [hb1] at hb2; cases hb2
  have hlen : bs1.length = bs2.length := by omega
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have e1 := hby1 i hi1
  have e2 := hby2 i hi2
  exact MemByte.byte.inj (e1.symm.trans e2)

/-- Adding a read-only string certificate that already holds in `m` is compatible
with any heaplet `H` holding in `m` (by `hasRoCStr_unique` and `.rodata` domain disjointness). -/
theorem holds_add_roStr {globals : GlobalAddrEnv} {m : Mem} {H : Heaplet} {b : BlockId} {bs : List UInt8}
    (hh : Holds globals m H) (hro : m.hasRoCStr b bs) :
    compat (ofRoStr b bs) H ∧ Holds globals m (op (ofRoStr b bs) H) := by
  have hc : compat (ofRoStr b bs) H := by
    refine ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun bid => ?_, fun _ => .inl rfl, fun _ => .inl rfl,
      fun _ => ⟨.inl rfl, .inl rfl, .inl rfl⟩,
      ⟨fun bid => ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl, ?_, .inl rfl, .inl rfl⟩,
       fun _ => ⟨.inl rfl, .inl rfl⟩,
       fun _ => .inl rfl⟩⟩
    · by_cases hbe : bid = b
      · subst hbe
        cases hH : H.roStrs bid with
        | none => exact .inr (.inl rfl)
        | some bs' =>
          have hro' := hh.2.2.2.1 bid bs' hH
          have heq : bs = bs' := hasRoCStr_unique hro hro'
          exact .inr (.inr (by simp [ofRoStr, empty, heq]))
      · exact .inl (by simp [ofRoStr, empty, hbe])
    · by_cases hbe : bid = b
      · subst hbe
        right
        cases hA : H.allocBlk bid with
        | none => rfl
        | some p =>
          exfalso
          rcases hro with ⟨_, blk1, hblk1, hperm1, _, _, _, _⟩
          obtain ⟨hrw, blk2, hblk2, _, _, _, hperm2, _⟩ := hh.2.2.2.2.2.2.2.1 bid p.1 p.2 hA
          rw [hblk1] at hblk2; cases hblk2
          rw [hperm1, hrw] at hperm2; cases hperm2
      · exact .inl (by simp [ofRoStr, empty, hbe])
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [op, optOp, ofRoStr, empty] using hh.1
  · simpa [op, optOp, ofRoStr, empty] using hh.2.1
  · simpa [op, optOp, ofRoStr, empty] using hh.2.2.1
  · intro bid bs' hget
    simp only [op, optOp, ofRoStr, empty] at hget
    by_cases hbe : bid == b
    · simp only [hbe, ↓reduceIte, Option.some.injEq] at hget
      subst hget
      have hbEq : bid = b := eq_of_beq hbe
      rwa [hbEq]
    · simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hget
      exact hh.2.2.2.1 bid bs' hget
  · simpa [op, optOp, ofRoStr, empty] using hh.2.2.2.2.1
  · simpa [op, optOp, ofRoStr, empty] using hh.2.2.2.2.2.1
  · simpa [op, optOp, ofRoStr, empty] using hh.2.2.2.2.2.2.1
  · simpa [op, optOp, ofRoStr, empty] using hh.2.2.2.2.2.2.2.1
  · simpa [op, optOp, ofRoStr, empty] using hh.2.2.2.2.2.2.2.2

theorem int64_ofInt_nat {n : Nat} (hn : n < 2 ^ 63) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  have h1 : (Int64.ofInt (n : Int)).toInt = (BitVec.ofInt 64 (n : Int)).toInt := rfl
  rw [h1, BitVec.toInt_ofInt]
  change Int.bmod (n : Int) (2 ^ 64 : Nat) = (n : Int)
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

private theorem writeArr_getD (arr : Array MemByte) (off : Nat) (bs : List MemByte)
    (hbound : off + bs.length ≤ arr.size) (i : Nat) :
    (Mem.writeArr arr off bs).getD i .undef =
      if off ≤ i ∧ i < off + bs.length then bs[i - off]?.getD .undef
      else arr.getD i .undef := by
  induction bs generalizing arr off with
  | nil =>
    simp [Mem.writeArr]
    intro h1 h2; omega
  | cons b rest ih =>
    simp only [Mem.writeArr, List.length_cons] at hbound ⊢
    rw [ih (arr.setIfInBounds off b) (off + 1) (by simp; omega)]
    by_cases h1 : off + 1 ≤ i ∧ i < off + 1 + rest.length
    · have hc : off ≤ i ∧ i < off + (rest.length + 1) := by omega
      have hsub : i - off = (i - (off + 1)) + 1 := by omega
      simp [h1, hc, hsub]
    · simp only [h1, ↓reduceIte]
      by_cases hi : i = off
      · subst hi
        have hlt : i < arr.size := by omega
        simp [Array.getD, hlt]
      · have hnot : ¬ (off ≤ i ∧ i < off + (rest.length + 1)) := by omega
        simp only [hnot, ↓reduceIte, Array.getD, Array.size_setIfInBounds]
        by_cases hlt : i < arr.size
        · simp [hlt, Ne.symm hi]
        · simp [hlt]

private theorem array_getD_setIfInBounds {arr : Array (Option Block)} {b : BlockId} {v : Option Block} {x : BlockId}
    (hb : b < arr.size) :
    (arr.setIfInBounds b v).getD x none = if x = b then v else arr.getD x none := by
  simp only [Array.getD, Array.size_setIfInBounds]
  by_cases hx : x < arr.size
  · by_cases hxb : x = b
    · subst hxb; simp [hx]
    · simp [hx, hxb, Ne.symm hxb]
  · have hne : x ≠ b := fun heq => hx (heq ▸ hb)
    simp [hx, hne]

private theorem writeBytes_eq_some {m : Mem} {b : BlockId} {off : Int64} {sub : SubObj}
    {bs : List MemByte} {blk : Block}
    (hblk : m.blocks b = some blk)
    (hperm : blk.perm = .rw)
    (hro : blk.roRanges = [])
    (hsub : Mem.inSubBounds blk sub off bs.length = true) :
    ∃ m', m.writeBytes b off sub bs = some m' ∧
      m'.stackDepth = m.stackDepth ∧ m'.maxStackDepth = m.maxStackDepth ∧
      m'.strPool = m.strPool ∧ m'.blockArr.size = m.blockArr.size ∧
      (∀ x, x ≠ b → m'.blocks x = m.blocks x) ∧
      (∃ blk', m'.blocks b = some blk' ∧
        blk'.size = blk.size ∧ blk'.align = blk.align ∧ blk'.perm = blk.perm ∧
        blk'.domain = blk.domain ∧ blk'.baseAddr = blk.baseAddr ∧ blk'.roRanges = blk.roRanges ∧
        (∀ i, blk'.bytes i =
          if off.toInt.toNat ≤ i ∧ i < off.toInt.toNat + bs.length
          then bs[i - off.toInt.toNat]?.getD .undef else blk.bytes i)) := by
  have hbLt : b < m.blockArr.size := Nat.lt_of_not_ge fun hge => by
    have hnone := m.fresh b hge
    rw [hblk] at hnone; cases hnone
  have hbound : off.toInt.toNat + bs.length ≤ blk.byteArr.size := by
    simp only [Mem.inSubBounds, Bool.and_eq_true, decide_eq_true_eq] at hsub
    rw [blk.bytesLen]; omega
  have hpermB : (blk.perm == .rw) = true := by rw [hperm]; rfl
  have hcond : (blk.perm == .rw && Mem.inSubBounds blk sub off bs.length &&
      (blk.roRanges.isEmpty || blk.roRanges.all fun r => decide (off.toInt.toNat + bs.length ≤ r.1) || decide (r.2 ≤ off.toInt.toNat))) = true := by
    simp [hpermB, hsub, hro]
  let blk' : Block := {
    blk with
    byteArr := Mem.writeArr blk.byteArr off.toInt.toNat bs
    bytesLen := (Mem.writeArr_size blk.byteArr off.toInt.toNat bs).trans blk.bytesLen
  }
  cases m with
  | mk blockArr hiAddr hiAddrInv stackDepth maxStackDepth strPoolMap =>
    unfold Mem.writeBytes
    dsimp only
    split
    · rename_i hnone; simp only [Mem.blocks] at hblk; rw [hblk] at hnone; cases hnone
    · rename_i blk0 h0; simp only [Mem.blocks] at hblk; rw [hblk] at h0; cases h0
      simp only [hcond, ↓reduceIte]
      refine ⟨_, rfl, rfl, rfl, rfl, by simp, ?_, ?_⟩
      · intro x hne
        change ((blockArr.setIfInBounds b none).setIfInBounds b (some blk')).getD x none = blockArr.getD x none
        rw [array_getD_setIfInBounds (by simpa using hbLt), array_getD_setIfInBounds hbLt]; simp [hne]
      · refine ⟨blk', ?_, rfl, rfl, rfl, rfl, rfl, rfl, fun i => writeArr_getD blk.byteArr off.toInt.toNat bs hbound i⟩
        change ((blockArr.setIfInBounds b none).setIfInBounds b (some blk')).getD b none = some blk'
        rw [array_getD_setIfInBounds (by simpa using hbLt)]; simp

/-- Extract the live block and its metadata from a non-empty `ofBytes`. -/
theorem ofBytes_blk {globals : GlobalAddrEnv} {m : Mem} {F : Heaplet}
    {b : BlockId} {off : Nat} {bs : List MemByte} {bm : BlockMeta}
    (hh : Holds globals m (op (ofBytes b off bs bm) F))
    (hpos : 0 < bs.length) :
    ∃ blk, m.blocks b = some blk ∧ blk.size = bm.size ∧ blk.align = bm.align ∧
      blk.perm = bm.perm ∧ blk.baseAddr = bm.baseAddr ∧ blk.roRanges = bm.roRanges := by
  have hb0 : (op (ofBytes b off bs bm) F).bytes (b, off) = some (bs[0]'hpos) := by
    simp [op, optOp, ofBytes, hpos]
  obtain ⟨blk, hblk, _, _⟩ := hh.2.1 b off (bs[0]'hpos) hb0
  have ⟨_, hinfo⟩ := hh.2.2.2.2.2.2.2.2 b bm (by simp [op, optOp, ofBytes])
  obtain ⟨h1, h2, h3, h4, h5⟩ := hinfo blk hblk
  exact ⟨blk, hblk, h1, h2, h3, h4, h5⟩

/-- Reading the byte range owned by `ofBytes` succeeds and returns the exact stored bytes `bs`. -/
theorem readBytes_ofBytes {globals : GlobalAddrEnv} {m : Mem} {F : Heaplet}
    {b : BlockId} {off : Nat} {bs : List MemByte} {bm : BlockMeta} {sub : SubObj}
    (hh : Holds globals m (op (ofBytes b off bs bm) F))
    (hpos : 0 < bs.length)
    (hlo : sub.lo ≤ off) (hhi : off + bs.length ≤ sub.hi) (hsz : sub.hi ≤ bm.size) :
    ∃ blk, m.blocks b = some blk ∧ blk.size = bm.size ∧ blk.align = bm.align ∧
      blk.perm = bm.perm ∧ blk.baseAddr = bm.baseAddr ∧
      m.readBytes b (Int64.ofInt off) sub bs.length = some bs := by
  obtain ⟨blk, hblk, hbSz, hbAl, hbPerm, hbBase, _⟩ := ofBytes_blk hh hpos
  have hoffLt : off < 2 ^ 63 := by
    have := blk.sizeLt; simp only [ptrDiffLimit] at this; omega
  have hoffToInt : (Int64.ofInt off).toInt = (off : Int) := int64_ofInt_nat hoffLt
  have hsubOk : Mem.inSubBounds blk sub (Int64.ofInt off) bs.length = true := by
    simp only [Mem.inSubBounds, hoffToInt, Int.toNat_natCast, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by omega, by omega, by omega⟩
  refine ⟨blk, hblk, hbSz, hbAl, hbPerm, hbBase, ?_⟩
  simp only [Mem.readBytes, hblk, bind, Option.bind, guard, hsubOk, ↓reduceIte, pure, Pure.pure,
    Option.some.injEq, hoffToInt, Int.toNat_natCast]
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range]
  have hget : (op (ofBytes b off bs bm) F).bytes (b, off + i) = some (bs[i]'hi2) := by
    have hlt : off + i < off + bs.length := by omega
    have hle : off ≤ off + i := Nat.le_add_right off i
    have hsubEq : off + i - off = i := Nat.add_sub_cancel_left off i
    simp [op, optOp, ofBytes, hle, hlt, hsubEq, hi2]
  obtain ⟨blk2, hblk2, _, hbyteEq⟩ := hh.2.1 b (off + i) (bs[i]'hi2) hget
  rw [hblk] at hblk2; cases hblk2
  exact hbyteEq

/-- Writing `newBs` (of the same length) to the byte range owned by `ofBytes` succeeds,
updates ONLY `ofBytes` to `newBs`, and preserves the frame `F`, `stackDepth`, and all `.rodata` strings. -/
theorem writeBytes_ofBytes {globals : GlobalAddrEnv} {m : Mem} {F : Heaplet}
    {b : BlockId} {off : Nat} {oldBs newBs : List MemByte} {bm : BlockMeta} {sub : SubObj}
    (hcf : compat (ofBytes b off oldBs bm) F)
    (hh : Holds globals m (op (ofBytes b off oldBs bm) F))
    (hpos : 0 < oldBs.length)
    (hrw : bm.perm = .rw)
    (hro : bm.roRanges = [])
    (hlen : newBs.length = oldBs.length)
    (hlo : sub.lo ≤ off) (hhi : off + newBs.length ≤ sub.hi) (hsz : sub.hi ≤ bm.size) :
    ∃ m',
      m.writeBytes b (Int64.ofInt off) sub newBs = some m' ∧
      compat (ofBytes b off newBs bm) F ∧
      Holds globals m' (op (ofBytes b off newBs bm) F) ∧
      m'.stackDepth = m.stackDepth ∧
      (∀ b' rbs, m.hasRoCStr b' rbs → m'.hasRoCStr b' rbs) := by
  obtain ⟨blk, hblk, hbSz, hbAl, hbPerm, hbBase, hbRo⟩ := ofBytes_blk hh hpos
  have hblkRw : blk.perm = .rw := hbPerm.trans hrw
  have hblkRo : blk.roRanges = [] := hbRo.trans hro
  have hoffLt : off < 2 ^ 63 := by
    have := blk.sizeLt; simp only [ptrDiffLimit] at this; omega
  have hoffToInt : (Int64.ofInt off).toInt = (off : Int) := int64_ofInt_nat hoffLt
  have hsubOk : Mem.inSubBounds blk sub (Int64.ofInt off) newBs.length = true := by
    simp only [Mem.inSubBounds, hoffToInt, Int.toNat_natCast, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨m', hm', hsd, hmsd, hpool, hszArr, hother, blk', hblk', hsz', hal', hperm', hdom', hbase', hro', hbytes'⟩ :=
    writeBytes_eq_some hblk hblkRw hblkRo hsubOk
  have hcompat' : compat (ofBytes b off newBs bm) F := by
    refine ⟨fun k => ?_, hcf.2.1, hcf.2.2.1, hcf.2.2.2.1, hcf.2.2.2.2.1,
      fun k => ⟨.inl rfl, ?_, .inl rfl⟩, hcf.2.2.2.2.2.2⟩
    · rcases hcf.1 k with hOld | hF
      · left
        rcases k with ⟨bid, i⟩
        simp only [ofBytes, empty] at hOld ⊢
        by_cases hcond : bid == b ∧ off ≤ i ∧ i < off + oldBs.length
        · have hlt : i - off < oldBs.length := by omega
          simp [hcond, List.getElem?_eq_getElem hlt] at hOld
        · have hcond' : ¬(bid == b ∧ off ≤ i ∧ i < off + newBs.length) := by rw [hlen]; exact hcond
          simp only [hcond', ↓reduceIte]
      · exact .inr hF
    · rcases (hcf.2.2.2.2.2.1 k).2.1 with hOld | hF
      · left
        rcases k with ⟨bid, i⟩
        simp only [ofBytes, empty] at hOld ⊢
        by_cases hcond : bid == b ∧ off ≤ i ∧ i < off + oldBs.length
        · have hlt : i - off < oldBs.length := by omega
          simp [hcond, List.getElem?_eq_getElem hlt] at hOld
        · have hcond' : ¬(bid == b ∧ off ≤ i ∧ i < off + newBs.length) := by rw [hlen]; exact hcond
          simp only [hcond', ↓reduceIte]
      · exact .inr hF
  have hpresRo : ∀ bid rbs, m.hasRoCStr bid rbs → m'.hasRoCStr bid rbs := by
    intro bid rbs ⟨hp, blk2, hblk2, hperm2, hdom2, hsz2, hby2, hnul2⟩
    have hne : bid ≠ b := by
      intro hEq; subst hEq; rw [hblk] at hblk2; cases hblk2; rw [hblkRw] at hperm2; cases hperm2
    exact ⟨by rwa [hpool], blk2, by rw [hother bid hne, hblk2], hperm2, hdom2, hsz2, hby2, hnul2⟩
  refine ⟨m', hm', hcompat', ?_, hsd, hpresRo⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsd, hmsd]; simpa [op, ofBytes, empty] using hh.1
  · intro bid i byte hget
    simp only [op, optOp, ofBytes, empty] at hget
    by_cases hcond : bid == b ∧ off ≤ i ∧ i < off + newBs.length
    · rcases hcond with ⟨hbeq, hle, hlt⟩
      have hbid : bid = b := eq_of_beq hbeq
      subst hbid
      have hidx : i - off < newBs.length := by omega
      simp only [beq_self_eq_true, hle, hlt, and_self, ↓reduceIte,
        List.getElem?_eq_getElem hidx, Option.some.injEq] at hget
      subst hget
      refine ⟨blk', hblk', by omega, ?_⟩
      rw [hbytes' i, hoffToInt]
      simp [hle, hlt, hidx]
    · simp only [hcond, ↓reduceIte] at hget
      have hOldGet : (op (ofBytes b off oldBs bm) F).bytes (bid, i) = some byte := by
        have hcondOld : ¬(bid == b ∧ off ≤ i ∧ i < off + oldBs.length) := by rw [← hlen]; exact hcond
        simp only [op, optOp, ofBytes, empty, hcondOld, ↓reduceIte]
        exact hget
      obtain ⟨blk2, hblk2, hiLt, hbyteEq⟩ := hh.2.1 bid i byte hOldGet
      by_cases hbe : bid = b
      · subst hbe
        rw [hblk] at hblk2; cases hblk2
        have hnotIn : ¬(off ≤ i ∧ i < off + newBs.length) := fun hc => hcond ⟨beq_self_eq_true _, hc⟩
        refine ⟨blk', hblk', by omega, ?_⟩
        rw [hbytes' i, hoffToInt]
        simp [hnotIn, hbyteEq]
      · exact ⟨blk2, by rw [hother bid hbe, hblk2], hiLt, hbyteEq⟩
  · intro bid dom htok
    obtain ⟨blk2, hblk2, hdom⟩ := hh.2.2.1 bid dom (by simpa [op, optOp, ofBytes, empty] using htok)
    by_cases hbe : bid = b
    · subst hbe; rw [hblk] at hblk2; cases hblk2; exact ⟨blk', hblk', by rw [hdom', hdom]⟩
    · exact ⟨blk2, by rw [hother bid hbe, hblk2], hdom⟩
  · intro bid rbs hro
    exact hpresRo bid rbs (hh.2.2.2.1 bid rbs (by simpa [op, optOp, ofBytes, empty] using hro))
  · intro bid bm2 hmeta
    obtain ⟨blk2, hblk2, h1, h2, h3, h4, h5⟩ := hh.2.2.2.2.1 bid bm2 (by simpa [op, optOp, ofBytes, empty] using hmeta)
    by_cases hbe : bid = b
    · subst hbe; rw [hblk] at hblk2; cases hblk2
      exact ⟨blk', hblk', hsz'.trans h1, hal'.trans h2, hperm'.trans h3, hbase'.trans h4, hro'.trans h5⟩
    · exact ⟨blk2, by rw [hother bid hbe, hblk2], h1, h2, h3, h4, h5⟩
  · intro sym bid hga
    exact hh.2.2.2.2.2.1 sym bid (by simpa [op, optOp, ofBytes, empty] using hga)
  · intro bid i byte hroB
    have hF : F.roBytes (bid, i) = some byte := by simpa [op, optOp, ofBytes, empty] using hroB
    obtain ⟨blk2, hblk2, hiLt, hbyteEq⟩ := hh.2.2.2.2.2.2.1 bid i byte (by simpa [op, optOp, ofBytes, empty] using hF)
    by_cases hbe : bid = b
    · subst hbe
      rw [hblk] at hblk2; cases hblk2
      have hnotIn : ¬(off ≤ i ∧ i < off + newBs.length) := by
        intro ⟨hle, hlt⟩
        have hdis := (hcf.2.2.2.2.2.1 (bid, i)).2.1
        rcases hdis with hOld | hNone
        · have hidx : i - off < oldBs.length := by omega
          simp [ofBytes, empty, hle, (by omega : i < off + oldBs.length), List.getElem?_eq_getElem hidx] at hOld
        · rw [hF] at hNone; cases hNone
      refine ⟨blk', hblk', by omega, ?_⟩
      rw [hbytes' i, hoffToInt]
      simp [hnotIn, hbyteEq]
    · exact ⟨blk2, by rw [hother bid hbe, hblk2], hiLt, hbyteEq⟩
  · intro bid dom bm2 hab
    obtain ⟨hnd, blk2, hblk2, h0, h1, h2, h3, h4, h5⟩ :=
      hh.2.2.2.2.2.2.2.1 bid dom bm2 (by simpa [op, optOp, ofBytes, empty] using hab)
    by_cases hbe : bid = b
    · subst hbe; rw [hblk] at hblk2; cases hblk2
      exact ⟨hnd, blk', hblk', hdom'.trans h0, hsz'.trans h1, hal'.trans h2, hperm'.trans h3, hbase'.trans h4, hro'.trans h5⟩
    · exact ⟨hnd, blk2, by rw [hother bid hbe, hblk2], h0, h1, h2, h3, h4, h5⟩
  · intro bid bm2 hinf
    obtain ⟨hblt, hfn⟩ := hh.2.2.2.2.2.2.2.2 bid bm2 (by simpa [op, optOp, ofBytes, empty] using hinf)
    refine ⟨by rw [hszArr]; exact hblt, fun blk2 hblk2 => ?_⟩
    by_cases hbe : bid = b
    · subst hbe; rw [hblk'] at hblk2; cases hblk2
      obtain ⟨h1, h2, h3, h4, h5⟩ := hfn blk hblk
      exact ⟨hsz'.trans h1, hal'.trans h2, hperm'.trans h3, hbase'.trans h4, hro'.trans h5⟩
    · exact hfn blk2 (by rwa [hother bid hbe] at hblk2)

/-- Reading a global symbol's bytes owned by `ofGlobalBytes`. -/
theorem readBytes_ofGlobalBytes {globals : GlobalAddrEnv} {m : Mem} {F : Heaplet}
    {sym : SymRef} {b : BlockId} {bs : List MemByte} {bm : BlockMeta}
    (hh : Holds globals m (op (ofGlobalBytes sym b bs bm) F))
    (hhi : bs.length ≤ bm.size) :
    ∃ gty blk, globals[sym]? = some (b, gty) ∧
      m.blocks b = some blk ∧ blk.size = bm.size ∧ blk.align = bm.align ∧
      blk.perm = bm.perm ∧ blk.baseAddr = bm.baseAddr ∧
      m.readBytes b 0 (Mem.fullSubObj blk) bs.length = some bs := by
  have hg := hh.2.2.2.2.2.1 sym b (by simp [op, optOp, ofGlobalBytes])
  obtain ⟨gty, hgl⟩ := hg
  have hm := hh.2.2.2.2.1 b bm (by simp [op, optOp, ofGlobalBytes])
  rcases hm with ⟨blk, hblk, hbSz, hbAl, hbPerm, hbBase, _⟩
  have hz : (0 : Int64).toInt = 0 := rfl
  have hsubOk : Mem.inSubBounds blk (Mem.fullSubObj blk) 0 bs.length = true := by
    simp only [Mem.inSubBounds, Mem.fullSubObj, hz, Int.toNat_zero, Nat.zero_add,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by omega, by omega, by omega⟩
  refine ⟨gty, blk, hgl, hblk, hbSz, hbAl, hbPerm, hbBase, ?_⟩
  simp only [Mem.readBytes, hblk, bind, Option.bind, guard, hsubOk, ↓reduceIte, pure, Pure.pure,
    Option.some.injEq, hz, Int.toNat_zero, Nat.zero_add]
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range]
  have hget : (op (ofGlobalBytes sym b bs bm) F).bytes (b, i) = some (bs[i]'hi2) := by
    simp [op, optOp, ofGlobalBytes, hi2]
  obtain ⟨blk2, hblk2, _, hbyteEq⟩ := hh.2.1 b i (bs[i]'hi2) hget
  rw [hblk] at hblk2; cases hblk2
  exact hbyteEq

/-- Writing a global symbol's bytes owned by `ofGlobalBytes`. -/
theorem writeBytes_ofGlobalBytes {globals : GlobalAddrEnv} {m : Mem} {F : Heaplet}
    {sym : SymRef} {b : BlockId} {oldBs newBs : List MemByte} {bm : BlockMeta}
    (hcf : compat (ofGlobalBytes sym b oldBs bm) F)
    (hh : Holds globals m (op (ofGlobalBytes sym b oldBs bm) F))
    (hrw : bm.perm = .rw)
    (hro : bm.roRanges = [])
    (hlen : newBs.length = oldBs.length)
    (hhi : newBs.length ≤ bm.size) :
    ∃ gty blk m',
      globals[sym]? = some (b, gty) ∧
      m.blocks b = some blk ∧ blk.size = bm.size ∧ blk.align = bm.align ∧
      blk.perm = .rw ∧ blk.baseAddr = bm.baseAddr ∧
      m.writeBytes b 0 (Mem.fullSubObj blk) newBs = some m' ∧
      compat (ofGlobalBytes sym b newBs bm) F ∧
      Holds globals m' (op (ofGlobalBytes sym b newBs bm) F) ∧
      m'.stackDepth = m.stackDepth ∧
      (∀ b' rbs, m.hasRoCStr b' rbs → m'.hasRoCStr b' rbs) := by
  have hg := hh.2.2.2.2.2.1 sym b (by simp [op, optOp, ofGlobalBytes])
  obtain ⟨gty, hgl⟩ := hg
  have hm := hh.2.2.2.2.1 b bm (by simp [op, optOp, ofGlobalBytes])
  rcases hm with ⟨blk, hblk, hbSz, hbAl, hbPerm, hbBase, hbRo⟩
  have hblkRw : blk.perm = .rw := hbPerm.trans hrw
  have hblkRo : blk.roRanges = [] := hbRo.trans hro
  have hz : (0 : Int64).toInt = 0 := rfl
  have hsubOk : Mem.inSubBounds blk (Mem.fullSubObj blk) 0 newBs.length = true := by
    simp only [Mem.inSubBounds, Mem.fullSubObj, hz, Int.toNat_zero, Nat.zero_add,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨m', hm', hsd, hmsd, hpool, hszArr, hother, blk', hblk', hsz', hal', hperm', hdom', hbase', hro', hbytes'⟩ :=
    writeBytes_eq_some hblk hblkRw hblkRo hsubOk
  have hcompat' : compat (ofGlobalBytes sym b newBs bm) F := by
    refine ⟨fun k => ?_, hcf.2.1, hcf.2.2.1, hcf.2.2.2.1, hcf.2.2.2.2.1,
      fun k => ⟨.inl rfl, ?_, .inl rfl⟩, hcf.2.2.2.2.2.2⟩
    · rcases hcf.1 k with hOld | hF
      · left
        rcases k with ⟨bid, i⟩
        simp only [ofGlobalBytes, empty] at hOld ⊢
        by_cases hcond : bid == b ∧ i < oldBs.length
        · simp [hcond] at hOld
        · have hcond' : ¬(bid == b ∧ i < newBs.length) := by rw [hlen]; exact hcond
          simp only [hcond', ↓reduceIte]
      · exact .inr hF
    · rcases (hcf.2.2.2.2.2.1 k).2.1 with hOld | hF
      · left
        rcases k with ⟨bid, i⟩
        simp only [ofGlobalBytes, empty] at hOld ⊢
        by_cases hcond : bid == b ∧ i < oldBs.length
        · simp [hcond] at hOld
        · have hcond' : ¬(bid == b ∧ i < newBs.length) := by rw [hlen]; exact hcond
          simp only [hcond', ↓reduceIte]
      · exact .inr hF
  have hpresRo : ∀ bid rbs, m.hasRoCStr bid rbs → m'.hasRoCStr bid rbs := by
    intro bid rbs ⟨hp, blk2, hblk2, hperm2, hdom2, hsz2, hby2, hnul2⟩
    have hne : bid ≠ b := by
      intro hEq; subst hEq; rw [hblk] at hblk2; cases hblk2; rw [hblkRw] at hperm2; cases hperm2
    exact ⟨by rwa [hpool], blk2, by rw [hother bid hne, hblk2], hperm2, hdom2, hsz2, hby2, hnul2⟩
  refine ⟨gty, blk, m', hgl, hblk, hbSz, hbAl, hblkRw, hbBase, hm', hcompat', ?_, hsd, hpresRo⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsd, hmsd]; simpa [op, ofGlobalBytes, empty] using hh.1
  · intro bid i byte hget
    simp only [op, optOp, ofGlobalBytes, empty] at hget
    by_cases hcond : bid == b ∧ i < newBs.length
    · rcases hcond with ⟨hbeq, hlt⟩
      have hbid : bid = b := eq_of_beq hbeq
      subst hbid
      simp only [beq_self_eq_true, hlt, and_self, ↓reduceIte,
        List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
      subst hget
      refine ⟨blk', hblk', by omega, ?_⟩
      rw [hbytes' i, hz]
      simp [hlt]
    · simp only [hcond, ↓reduceIte] at hget
      have hOldGet : (op (ofGlobalBytes sym b oldBs bm) F).bytes (bid, i) = some byte := by
        have hcondOld : ¬(bid == b ∧ i < oldBs.length) := by rw [← hlen]; exact hcond
        simp only [op, optOp, ofGlobalBytes, empty, hcondOld, ↓reduceIte]
        exact hget
      obtain ⟨blk2, hblk2, hiLt, hbyteEq⟩ := hh.2.1 bid i byte hOldGet
      by_cases hbe : bid = b
      · subst hbe
        rw [hblk] at hblk2; cases hblk2
        have hnotIn : ¬(i < newBs.length) := fun hc => hcond ⟨beq_self_eq_true _, hc⟩
        refine ⟨blk', hblk', by omega, ?_⟩
        rw [hbytes' i, hz]
        simp [hnotIn, hbyteEq]
      · exact ⟨blk2, by rw [hother bid hbe, hblk2], hiLt, hbyteEq⟩
  · intro bid dom htok
    obtain ⟨blk2, hblk2, hdom⟩ := hh.2.2.1 bid dom (by simpa [op, optOp, ofGlobalBytes, empty] using htok)
    by_cases hbe : bid = b
    · subst hbe; rw [hblk] at hblk2; cases hblk2; exact ⟨blk', hblk', by rw [hdom', hdom]⟩
    · exact ⟨blk2, by rw [hother bid hbe, hblk2], hdom⟩
  · intro bid rbs hro
    exact hpresRo bid rbs (hh.2.2.2.1 bid rbs (by simpa [op, optOp, ofGlobalBytes, empty] using hro))
  · intro bid bm2 hmeta
    obtain ⟨blk2, hblk2, h1, h2, h3, h4, h5⟩ := hh.2.2.2.2.1 bid bm2 (by simpa [op, optOp, ofGlobalBytes, empty] using hmeta)
    by_cases hbe : bid = b
    · subst hbe; rw [hblk] at hblk2; cases hblk2
      exact ⟨blk', hblk', hsz'.trans h1, hal'.trans h2, hperm'.trans h3, hbase'.trans h4, hro'.trans h5⟩
    · exact ⟨blk2, by rw [hother bid hbe, hblk2], h1, h2, h3, h4, h5⟩
  · intro sym2 bid hga
    exact hh.2.2.2.2.2.1 sym2 bid (by simpa [op, optOp, ofGlobalBytes, empty] using hga)
  · intro bid i byte hroB
    have hF : F.roBytes (bid, i) = some byte := by simpa [op, optOp, ofGlobalBytes, empty] using hroB
    obtain ⟨blk2, hblk2, hiLt, hbyteEq⟩ := hh.2.2.2.2.2.2.1 bid i byte (by simpa [op, optOp, ofGlobalBytes, empty] using hF)
    by_cases hbe : bid = b
    · subst hbe
      rw [hblk] at hblk2; cases hblk2
      have hnotIn : ¬(i < newBs.length) := by
        intro hlt
        have hdis := (hcf.2.2.2.2.2.1 (bid, i)).2.1
        rcases hdis with hOld | hNone
        · simp [ofGlobalBytes, empty, (by omega : i < oldBs.length)] at hOld
        · rw [hF] at hNone; cases hNone
      refine ⟨blk', hblk', by omega, ?_⟩
      rw [hbytes' i, hz]
      simp [hnotIn, hbyteEq]
    · exact ⟨blk2, by rw [hother bid hbe, hblk2], hiLt, hbyteEq⟩
  · intro bid dom bm2 hab
    obtain ⟨hnd, blk2, hblk2, h0, h1, h2, h3, h4, h5⟩ :=
      hh.2.2.2.2.2.2.2.1 bid dom bm2 (by simpa [op, optOp, ofGlobalBytes, empty] using hab)
    by_cases hbe : bid = b
    · subst hbe; rw [hblk] at hblk2; cases hblk2
      exact ⟨hnd, blk', hblk', hdom'.trans h0, hsz'.trans h1, hal'.trans h2, hperm'.trans h3, hbase'.trans h4, hro'.trans h5⟩
    · exact ⟨hnd, blk2, by rw [hother bid hbe, hblk2], h0, h1, h2, h3, h4, h5⟩
  · intro bid bm2 hinf
    obtain ⟨hblt, hfn⟩ := hh.2.2.2.2.2.2.2.2 bid bm2 (by simpa [op, optOp, ofGlobalBytes, empty] using hinf)
    refine ⟨by rw [hszArr]; exact hblt, fun blk2 hblk2 => ?_⟩
    by_cases hbe : bid = b
    · subst hbe; rw [hblk'] at hblk2; cases hblk2
      obtain ⟨h1, h2, h3, h4, h5⟩ := hfn blk hblk
      exact ⟨hsz'.trans h1, hal'.trans h2, hperm'.trans h3, hbase'.trans h4, hro'.trans h5⟩
    · exact hfn blk2 (by rwa [hother bid hbe] at hblk2)

/-! ### Exclusive Byte-Slice (`ofBytesOnly`) & Full-Block Alloc/Free (`ofAllocBlk`) Lemmas -/

theorem writeBytes_nextBlock {m m' : Mem} {b : BlockId} {off : Int64} {sub : SubObj} {bs : List MemByte}
    (h : m.writeBytes b off sub bs = some m') : m'.nextBlock = m.nextBlock := by
  cases m with
  | mk blockArr hiAddr hiAddrInv stackDepth maxStackDepth strPoolMap =>
    unfold Mem.writeBytes at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h; simp [Mem.nextBlock]
      · cases h

theorem ofBytesOnly_nil (b : BlockId) (off : Nat) : ofBytesOnly b off [] = empty := by
  apply Heaplet.ext
  · rfl
  · intro ⟨bid, i⟩
    simp only [ofBytesOnly, empty, List.length_nil, Nat.add_zero]
    split
    · omega
    · rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl

theorem compat_ofBytesOnly_append (b : BlockId) (off : Nat) (xs ys : List MemByte) :
    compat (ofBytesOnly b off xs) (ofBytesOnly b (off + xs.length) ys) := by
  refine ⟨fun ⟨bid, i⟩ => ?_, fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl,
    fun _ => .inl rfl, fun _ => ⟨.inl rfl, .inr rfl, .inl rfl⟩,
    ⟨fun _ => ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl⟩,
     fun _ => ⟨.inl rfl, .inl rfl⟩,
     fun _ => .inl rfl⟩⟩
  by_cases h1 : bid == b ∧ off ≤ i ∧ i < off + xs.length
  · right
    have hnot : ¬(bid == b ∧ off + xs.length ≤ i ∧ i < off + xs.length + ys.length) := by omega
    simp only [ofBytesOnly, empty, hnot, ↓reduceIte]
  · left
    simp only [ofBytesOnly, empty, h1, ↓reduceIte]

theorem ofBytesOnly_append (b : BlockId) (off : Nat) (xs ys : List MemByte) :
    ofBytesOnly b off (xs ++ ys) = op (ofBytesOnly b off xs) (ofBytesOnly b (off + xs.length) ys) := by
  apply Heaplet.ext
  · rfl
  · intro ⟨bid, i⟩
    simp only [op, optOp, ofBytesOnly, empty, List.length_append]
    by_cases hb : bid == b
    · simp only [hb, true_and]
      by_cases h1 : off ≤ i ∧ i < off + xs.length
      · have hlt : i - off < xs.length := by omega
        have hlt2 : i < off + (xs.length + ys.length) := by omega
        simp [h1.1, h1.2, hlt2, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : off + xs.length ≤ i ∧ i < off + xs.length + ys.length
        · have hge : off ≤ i := by omega
          have hlt2 : i < off + (xs.length + ys.length) := by omega
          have hsub : i - off - xs.length = i - (off + xs.length) := by omega
          have hge2 : xs.length ≤ i - off := by omega
          simp [hge, hlt2, h2.1, h2.2, List.getElem?_append_right hge2, hsub]
        · have hnot : ¬(off ≤ i ∧ i < off + (xs.length + ys.length)) := by omega
          simp [hnot, h2]
    · simp [hb]
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl

theorem readBytes_ofBytesOnly {globals : GlobalAddrEnv} {m : Mem} {F : Heaplet}
    {b : BlockId} {off : Nat} {bs : List MemByte} {blk : Block} {sub : SubObj}
    (hblk : m.blocks b = some blk)
    (hh : Holds globals m (op (ofBytesOnly b off bs) F))
    (hlo : sub.lo ≤ off) (hhi : off + bs.length ≤ sub.hi) (hsz : sub.hi ≤ blk.size) :
    m.readBytes b (Int64.ofInt off) sub bs.length = some bs := by
  have hoffLt : off < 2 ^ 63 := by
    have := blk.sizeLt; simp only [ptrDiffLimit] at this; omega
  have hoffToInt : (Int64.ofInt off).toInt = (off : Int) := int64_ofInt_nat hoffLt
  have hsubOk : Mem.inSubBounds blk sub (Int64.ofInt off) bs.length = true := by
    simp only [Mem.inSubBounds, hoffToInt, Int.toNat_natCast, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by omega, by omega, by omega⟩
  simp only [Mem.readBytes, hblk, bind, Option.bind, guard, hsubOk, ↓reduceIte, pure, Pure.pure,
    Option.some.injEq, hoffToInt, Int.toNat_natCast]
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range]
  have hget : (op (ofBytesOnly b off bs) F).bytes (b, off + i) = some (bs[i]'hi2) := by
    have hlt : off + i < off + bs.length := by omega
    have hle : off ≤ off + i := Nat.le_add_right off i
    have hsubEq : off + i - off = i := Nat.add_sub_cancel_left off i
    simp [op, optOp, ofBytesOnly, empty, hle, hlt, hsubEq, hi2]
  obtain ⟨blk2, hblk2, _, hbyteEq⟩ := hh.2.1 b (off + i) (bs[i]'hi2) hget
  rw [hblk] at hblk2; cases hblk2
  exact hbyteEq

theorem writeBytes_ofBytesOnly {globals : GlobalAddrEnv} {m : Mem} {F : Heaplet}
    {b : BlockId} {off : Nat} {oldBs newBs : List MemByte} {blk : Block} {sub : SubObj}
    (hblk : m.blocks b = some blk)
    (hblkRw : blk.perm = .rw)
    (hblkRo : blk.roRanges = [])
    (hcf : compat (ofBytesOnly b off oldBs) F)
    (hh : Holds globals m (op (ofBytesOnly b off oldBs) F))
    (hlen : newBs.length = oldBs.length)
    (hlo : sub.lo ≤ off) (hhi : off + newBs.length ≤ sub.hi) (hsz : sub.hi ≤ blk.size) :
    ∃ m',
      m.writeBytes b (Int64.ofInt off) sub newBs = some m' ∧
      compat (ofBytesOnly b off newBs) F ∧
      Holds globals m' (op (ofBytesOnly b off newBs) F) ∧
      m'.stackDepth = m.stackDepth ∧
      (∀ b' rbs, m.hasRoCStr b' rbs → m'.hasRoCStr b' rbs) := by
  have hoffLt : off < 2 ^ 63 := by
    have := blk.sizeLt; simp only [ptrDiffLimit] at this; omega
  have hoffToInt : (Int64.ofInt off).toInt = (off : Int) := int64_ofInt_nat hoffLt
  have hsubOk : Mem.inSubBounds blk sub (Int64.ofInt off) newBs.length = true := by
    simp only [Mem.inSubBounds, hoffToInt, Int.toNat_natCast, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨m', hm', hsd, hmsd, hpool, hszArr, hother, blk', hblk', hsz', hal', hperm', hdom', hbase', hro', hbytes'⟩ :=
    writeBytes_eq_some hblk hblkRw hblkRo hsubOk
  have hcompat' : compat (ofBytesOnly b off newBs) F := by
    refine ⟨fun k => ?_, hcf.2.1, hcf.2.2.1, hcf.2.2.2.1, hcf.2.2.2.2.1,
      fun k => ⟨.inl rfl, ?_, .inl rfl⟩, hcf.2.2.2.2.2.2⟩
    · rcases hcf.1 k with hOld | hF
      · left; rcases k with ⟨bid, i⟩
        simp only [ofBytesOnly, empty] at hOld ⊢
        by_cases hcond : bid == b ∧ off ≤ i ∧ i < off + oldBs.length
        · have hlt : i - off < oldBs.length := by omega
          simp [hcond, List.getElem?_eq_getElem hlt] at hOld
        · have hcond' : ¬(bid == b ∧ off ≤ i ∧ i < off + newBs.length) := by rw [hlen]; exact hcond
          simp only [hcond', ↓reduceIte]
      · exact .inr hF
    · rcases (hcf.2.2.2.2.2.1 k).2.1 with hOld | hF
      · left; rcases k with ⟨bid, i⟩
        simp only [ofBytesOnly, empty] at hOld ⊢
        by_cases hcond : bid == b ∧ off ≤ i ∧ i < off + oldBs.length
        · have hlt : i - off < oldBs.length := by omega
          simp [hcond, List.getElem?_eq_getElem hlt] at hOld
        · have hcond' : ¬(bid == b ∧ off ≤ i ∧ i < off + newBs.length) := by rw [hlen]; exact hcond
          simp only [hcond', ↓reduceIte]
      · exact .inr hF
  have hpresRo : ∀ bid rbs, m.hasRoCStr bid rbs → m'.hasRoCStr bid rbs := by
    intro bid rbs ⟨hp, blk2, hblk2, hperm2, hdom2, hsz2, hby2, hnul2⟩
    have hne : bid ≠ b := by
      intro hEq; subst hEq; rw [hblk] at hblk2; cases hblk2; rw [hblkRw] at hperm2; cases hperm2
    exact ⟨by rwa [hpool], blk2, by rw [hother bid hne, hblk2], hperm2, hdom2, hsz2, hby2, hnul2⟩
  refine ⟨m', hm', hcompat', ?_, hsd, hpresRo⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsd, hmsd]; simpa [op, ofBytesOnly, empty] using hh.1
  · intro bid i byte hget
    simp only [op, optOp, ofBytesOnly, empty] at hget
    by_cases hcond : bid == b ∧ off ≤ i ∧ i < off + newBs.length
    · rcases hcond with ⟨hbeq, hle, hlt⟩
      have hbid : bid = b := eq_of_beq hbeq
      subst hbid
      have hidx : i - off < newBs.length := by omega
      simp only [beq_self_eq_true, hle, hlt, and_self, ↓reduceIte,
        List.getElem?_eq_getElem hidx, Option.some.injEq] at hget
      subst hget
      refine ⟨blk', hblk', by omega, ?_⟩
      rw [hbytes' i, hoffToInt]
      simp [hle, hlt, hidx]
    · simp only [hcond, ↓reduceIte] at hget
      have hOldGet : (op (ofBytesOnly b off oldBs) F).bytes (bid, i) = some byte := by
        have hcondOld : ¬(bid == b ∧ off ≤ i ∧ i < off + oldBs.length) := by rw [← hlen]; exact hcond
        simp only [op, optOp, ofBytesOnly, empty, hcondOld, ↓reduceIte]
        exact hget
      obtain ⟨blk2, hblk2, hiLt, hbyteEq⟩ := hh.2.1 bid i byte hOldGet
      by_cases hbe : bid = b
      · subst hbe; rw [hblk] at hblk2; cases hblk2
        have hnotIn : ¬(off ≤ i ∧ i < off + newBs.length) := fun hc => hcond ⟨beq_self_eq_true _, hc⟩
        refine ⟨blk', hblk', by omega, ?_⟩
        rw [hbytes' i, hoffToInt]; simp [hnotIn, hbyteEq]
      · exact ⟨blk2, by rw [hother bid hbe, hblk2], hiLt, hbyteEq⟩
  · intro bid dom htok
    obtain ⟨blk2, hblk2, hdom⟩ := hh.2.2.1 bid dom (by simpa [op, optOp, ofBytesOnly, empty] using htok)
    by_cases hbe : bid = b
    · subst hbe; rw [hblk] at hblk2; cases hblk2; exact ⟨blk', hblk', by rw [hdom', hdom]⟩
    · exact ⟨blk2, by rw [hother bid hbe, hblk2], hdom⟩
  · intro bid rbs hro
    exact hpresRo bid rbs (hh.2.2.2.1 bid rbs (by simpa [op, optOp, ofBytesOnly, empty] using hro))
  · intro bid bm2 hmeta
    obtain ⟨blk2, hblk2, h1, h2, h3, h4, h5⟩ := hh.2.2.2.2.1 bid bm2 (by simpa [op, optOp, ofBytesOnly, empty] using hmeta)
    by_cases hbe : bid = b
    · subst hbe; rw [hblk] at hblk2; cases hblk2
      exact ⟨blk', hblk', hsz'.trans h1, hal'.trans h2, hperm'.trans h3, hbase'.trans h4, hro'.trans h5⟩
    · exact ⟨blk2, by rw [hother bid hbe, hblk2], h1, h2, h3, h4, h5⟩
  · intro sym bid hga
    exact hh.2.2.2.2.2.1 sym bid (by simpa [op, optOp, ofBytesOnly, empty] using hga)
  · intro bid i byte hroB
    have hF : F.roBytes (bid, i) = some byte := by simpa [op, optOp, ofBytesOnly, empty] using hroB
    obtain ⟨blk2, hblk2, hiLt, hbyteEq⟩ := hh.2.2.2.2.2.2.1 bid i byte (by simpa [op, optOp, ofBytesOnly, empty] using hF)
    by_cases hbe : bid = b
    · subst hbe; rw [hblk] at hblk2; cases hblk2
      have hnotIn : ¬(off ≤ i ∧ i < off + newBs.length) := by
        intro ⟨hle, hlt⟩
        have hdis := (hcf.2.2.2.2.2.1 (bid, i)).2.1
        rcases hdis with hOld | hNone
        · have hidx : i - off < oldBs.length := by omega
          simp [ofBytesOnly, empty, hle, (by omega : i < off + oldBs.length), List.getElem?_eq_getElem hidx] at hOld
        · rw [hF] at hNone; cases hNone
      refine ⟨blk', hblk', by omega, ?_⟩
      rw [hbytes' i, hoffToInt]; simp [hnotIn, hbyteEq]
    · exact ⟨blk2, by rw [hother bid hbe, hblk2], hiLt, hbyteEq⟩
  · intro bid dom bm2 hab
    obtain ⟨hnd, blk2, hblk2, h0, h1, h2, h3, h4, h5⟩ :=
      hh.2.2.2.2.2.2.2.1 bid dom bm2 (by simpa [op, optOp, ofBytesOnly, empty] using hab)
    by_cases hbe : bid = b
    · subst hbe; rw [hblk] at hblk2; cases hblk2
      exact ⟨hnd, blk', hblk', hdom'.trans h0, hsz'.trans h1, hal'.trans h2, hperm'.trans h3, hbase'.trans h4, hro'.trans h5⟩
    · exact ⟨hnd, blk2, by rw [hother bid hbe, hblk2], h0, h1, h2, h3, h4, h5⟩
  · intro bid bm2 hinf
    obtain ⟨hblt, hfn⟩ := hh.2.2.2.2.2.2.2.2 bid bm2 (by simpa [op, optOp, ofBytesOnly, empty] using hinf)
    refine ⟨by rw [hszArr]; exact hblt, fun blk2 hblk2 => ?_⟩
    by_cases hbe : bid = b
    · subst hbe; rw [hblk'] at hblk2; cases hblk2
      obtain ⟨h1, h2, h3, h4, h5⟩ := hfn blk hblk
      exact ⟨hsz'.trans h1, hal'.trans h2, hperm'.trans h3, hbase'.trans h4, hro'.trans h5⟩
    · exact hfn blk2 (by rwa [hother bid hbe] at hblk2)

/-- Fresh allocation (`m.alloc`) yields disjoint `ofAllocBlk bid dom bm ∗ ofBytesOnly bid 0 initBs`
compatible with any existing heaplet `H` holding in `m`, preserving `H`, `stackDepth`, and `.rodata`. -/
theorem holds_alloc_block {globals : GlobalAddrEnv} {m m' : Mem} {H : Heaplet}
    {sz al : Nat} {dom : AllocDomain} {base : Nat} {init : Nat → MemByte}
    {hsz : sz < ptrDiffLimit} {hal : 0 < al} {hpos : 0 < base} {hba : base % al = 0}
    {hdisj : m.disjointAddr base sz = true}
    {bid : BlockId}
    (hh : Holds globals m H)
    (halloc : m.alloc sz al .rw dom base init hsz hal hpos hba hdisj = (bid, m')) :
    let bm : BlockMeta := ⟨sz, al, .rw, base, []⟩
    let initBs : List MemByte := (List.range sz).map init
    compat (ofAllocBlk bid dom bm) (ofBytesOnly bid 0 initBs) ∧
    compat (op (ofAllocBlk bid dom bm) (ofBytesOnly bid 0 initBs)) H ∧
    Holds globals m' (op (op (ofAllocBlk bid dom bm) (ofBytesOnly bid 0 initBs)) H) ∧
    m'.stackDepth = m.stackDepth ∧
    (∀ b rbs, m.hasRoCStr b rbs → m'.hasRoCStr b rbs) := by
  simp only [Mem.alloc, Mem.allocArr, Prod.mk.injEq] at halloc
  rcases halloc with ⟨rfl, rfl⟩
  let bm : BlockMeta := ⟨sz, al, .rw, base, []⟩
  let initBs : List MemByte := (List.range sz).map init
  have hfresh : m.blocks m.nextBlock = none := m.fresh m.nextBlock (Nat.le_refl _)
  have hnoByte : ∀ i, H.bytes (m.nextBlock, i) = none := by
    intro i; cases h : H.bytes (m.nextBlock, i) with
    | none => rfl
    | some byte => obtain ⟨blk, hblk, _, _⟩ := hh.2.1 m.nextBlock i byte h; rw [hfresh] at hblk; cases hblk
  have hnoTok : H.tokens m.nextBlock = none := by
    cases h : H.tokens m.nextBlock with
    | none => rfl
    | some d => obtain ⟨blk, hblk, _⟩ := hh.2.2.1 m.nextBlock d h; rw [hfresh] at hblk; cases hblk
  have hnoRo : H.roStrs m.nextBlock = none := by
    cases h : H.roStrs m.nextBlock with
    | none => rfl
    | some s => rcases hh.2.2.2.1 m.nextBlock s h with ⟨_, blk, hblk, _⟩; rw [hfresh] at hblk; cases hblk
  have hnoMeta : H.blkMeta m.nextBlock = none := by
    cases h : H.blkMeta m.nextBlock with
    | none => rfl
    | some bm' => obtain ⟨blk, hblk, _⟩ := hh.2.2.2.2.1 m.nextBlock bm' h; rw [hfresh] at hblk; cases hblk
  have hnoRoB : ∀ i, H.roBytes (m.nextBlock, i) = none := by
    intro i; cases h : H.roBytes (m.nextBlock, i) with
    | none => rfl
    | some byte => obtain ⟨blk, hblk, _, _⟩ := hh.2.2.2.2.2.2.1 m.nextBlock i byte h; rw [hfresh] at hblk; cases hblk
  have hnoAlloc : H.allocBlk m.nextBlock = none := by
    cases h : H.allocBlk m.nextBlock with
    | none => rfl
    | some p => obtain ⟨_, blk, hblk, _⟩ := hh.2.2.2.2.2.2.2.1 m.nextBlock p.1 p.2 h; rw [hfresh] at hblk; cases hblk
  have hnoInfo : H.blkInfo m.nextBlock = none := by
    cases h : H.blkInfo m.nextBlock with
    | none => rfl
    | some bm' =>
      obtain ⟨hlt, _⟩ := hh.2.2.2.2.2.2.2.2 m.nextBlock bm' h
      exact absurd hlt (Nat.lt_irrefl _)
  have hc1 : compat (ofAllocBlk m.nextBlock dom bm) (ofBytesOnly m.nextBlock 0 initBs) :=
    ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl,
     fun _ => ⟨.inl rfl, .inl rfl, .inl rfl⟩,
     ⟨fun _ => ⟨.inr rfl, .inr rfl, .inl rfl, .inr rfl, .inl rfl, .inr rfl, .inl rfl⟩,
      fun _ => ⟨.inr rfl, .inl rfl⟩,
      fun _ => .inr (.inl rfl)⟩⟩
  have hc2 : compat (op (ofAllocBlk m.nextBlock dom bm) (ofBytesOnly m.nextBlock 0 initBs)) H := by
    refine ⟨fun ⟨b, i⟩ => ?_, fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl,
      fun ⟨b, i⟩ => ⟨.inl rfl, ?_, .inl rfl⟩,
      ⟨fun b => ?_, fun ⟨b, i⟩ => ?_, fun b => ?_⟩⟩
    · by_cases hb : b = m.nextBlock
      · subst hb; exact .inr (hnoByte i)
      · left; simp [op, optOp, ofAllocBlk, ofBytesOnly, empty, hb]
    · by_cases hb : b = m.nextBlock
      · subst hb; exact .inr (hnoRoB i)
      · left; simp [op, optOp, ofAllocBlk, ofBytesOnly, empty, hb]
    · by_cases hb : b = m.nextBlock
      · subst hb
        exact ⟨.inr hnoAlloc, .inr hnoMeta, .inl rfl, .inr hnoRo, .inl rfl, .inr hnoTok, .inl rfl⟩
      · have hne : (op (ofAllocBlk m.nextBlock dom bm) (ofBytesOnly m.nextBlock 0 initBs)).allocBlk b = none := by
          simp [op, optOp, ofAllocBlk, ofBytesOnly, empty, hb]
        exact ⟨.inl hne, .inl hne, .inl rfl, .inl hne, .inl rfl, .inl hne, .inl rfl⟩
    · by_cases hb : b = m.nextBlock
      · subst hb; exact ⟨.inr (hnoRoB i), .inl rfl⟩
      · exact ⟨.inl (by simp [op, optOp, ofAllocBlk, ofBytesOnly, empty, hb]), .inl rfl⟩
    · by_cases hb : b = m.nextBlock
      · subst hb; exact .inr (.inl hnoInfo)
      · exact .inl (by simp [op, optOp, ofAllocBlk, ofBytesOnly, empty, hb])
  let blkNew : Block := {
    size := sz, align := al, perm := .rw, domain := dom, baseAddr := base
    byteArr := Array.ofFn (n := sz) (fun i => init i.val)
    bytesLen := Array.size_ofFn
    sizeLt := hsz, alignPos := hal, basePos := hpos, baseAligned := hba
  }
  have hblkNew_at : ∀ x, (m.blockArr.push (some blkNew)).getD x none =
      if x = m.nextBlock then some blkNew else m.blocks x := by
    intro x
    simp only [Mem.blocks, Mem.nextBlock, Array.getD, Array.size_push]
    by_cases hx : x < m.blockArr.size
    · have hx1 : x < m.blockArr.size + 1 := Nat.lt_succ_of_lt hx
      have hne : x ≠ m.blockArr.size := Nat.ne_of_lt hx
      simp [hx, hx1, hne, Array.getElem_push]
    · by_cases hxeq : x = m.blockArr.size
      · subst hxeq
        simp [Array.getElem_push]
      · have hgt : m.blockArr.size < x := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hx) (Ne.symm hxeq)
        have hge : ¬ x < m.blockArr.size + 1 := Nat.not_lt.mpr hgt
        simp [hx, hge, hxeq]
  have hblkNew_bytes : ∀ i, i < sz → blkNew.bytes i = init i := by
    intro i hi
    simp [blkNew, Block.bytes, Array.getD, hi, Array.getElem_ofFn]
  have hpresRo : ∀ b rbs, m.hasRoCStr b rbs →
      (m.alloc sz al .rw dom base init hsz hal hpos hba hdisj).2.hasRoCStr b rbs := by
    intro b rbs ⟨hp, blk, hblk, hperm, hdom, hszB, hby, hnul⟩
    have hne : b ≠ m.nextBlock := fun heq => by subst heq; rw [hfresh] at hblk; cases hblk
    exact ⟨hp, blk, by change (m.blockArr.push (some blkNew)).getD b none = some blk; rw [hblkNew_at b]; simp [hne, hblk], hperm, hdom, hszB, hby, hnul⟩
  refine ⟨hc1, hc2, ?_, rfl, hpresRo⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [op, ofAllocBlk, ofBytesOnly, empty] using hh.1
  · intro b i byte hget
    simp only [op, optOp, ofAllocBlk, ofBytesOnly, empty] at hget
    by_cases hcond : b = m.nextBlock ∧ i < initBs.length
    · rcases hcond with ⟨rfl, hlt⟩
      have hiSz : i < sz := by simp [initBs] at hlt; omega
      simp only [Mem.nextBlock, beq_self_eq_true, Nat.zero_le, Nat.zero_add, hlt, and_self, ↓reduceIte, Nat.sub_zero,
        initBs, List.getElem?_map, List.getElem?_range hiSz, Option.map_some, Option.some.injEq] at hget
      subst hget
      exact ⟨blkNew, by change (m.blockArr.push (some blkNew)).getD m.nextBlock none = some blkNew; rw [hblkNew_at m.nextBlock]; simp, hiSz, hblkNew_bytes i hiSz⟩
    · dsimp only [initBs] at hcond
      simp only [Mem.nextBlock] at hcond
      simp only [beq_iff_eq, Nat.zero_le, Nat.zero_add, true_and, hcond, ↓reduceIte] at hget
      obtain ⟨blk, hblk, hiLt, hby⟩ := hh.2.1 b i byte hget
      have hne : b ≠ m.nextBlock := fun heq => by subst heq; rw [hfresh] at hblk; cases hblk
      exact ⟨blk, by change (m.blockArr.push (some blkNew)).getD b none = some blk; rw [hblkNew_at b]; simp [hne, hblk], hiLt, hby⟩
  · intro b d htok
    have hF : H.tokens b = some d := by simpa [op, optOp, ofAllocBlk, ofBytesOnly, empty] using htok
    obtain ⟨blk, hblk, hdom⟩ := hh.2.2.1 b d hF
    have hne : b ≠ m.nextBlock := fun heq => by subst heq; rw [hfresh] at hblk; cases hblk
    exact ⟨blk, by change (m.blockArr.push (some blkNew)).getD b none = some blk; rw [hblkNew_at b]; simp [hne, hblk], hdom⟩
  · intro b s hro
    have hF : H.roStrs b = some s := by simpa [op, optOp, ofAllocBlk, ofBytesOnly, empty] using hro
    exact hpresRo b s (hh.2.2.2.1 b s hF)
  · intro b bm' hmeta
    have hF : H.blkMeta b = some bm' := by simpa [op, optOp, ofAllocBlk, ofBytesOnly, empty] using hmeta
    obtain ⟨blk, hblk, h1, h2, h3, h4, h5⟩ := hh.2.2.2.2.1 b bm' hF
    have hne : b ≠ m.nextBlock := fun heq => by subst heq; rw [hfresh] at hblk; cases hblk
    exact ⟨blk, by change (m.blockArr.push (some blkNew)).getD b none = some blk; rw [hblkNew_at b]; simp [hne, hblk], h1, h2, h3, h4, h5⟩
  · intro sym b hga
    exact hh.2.2.2.2.2.1 sym b (by simpa [op, optOp, ofAllocBlk, ofBytesOnly, empty] using hga)
  · intro b i byte hroB
    have hF : H.roBytes (b, i) = some byte := by simpa [op, optOp, ofAllocBlk, ofBytesOnly, empty] using hroB
    obtain ⟨blk, hblk, hiLt, hby⟩ := hh.2.2.2.2.2.2.1 b i byte hF
    have hne : b ≠ m.nextBlock := fun heq => by subst heq; rw [hfresh] at hblk; cases hblk
    exact ⟨blk, by change (m.blockArr.push (some blkNew)).getD b none = some blk; rw [hblkNew_at b]; simp [hne, hblk], hiLt, hby⟩
  · intro b d bm' hab
    simp only [op, optOp, ofAllocBlk, ofBytesOnly, empty] at hab
    by_cases hbeq : b == m.blockArr.size
    · simp only [hbeq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩
      have hbEq : b = m.nextBlock := eq_of_beq hbeq
      subst hbEq
      exact ⟨rfl, blkNew, by change (m.blockArr.push (some blkNew)).getD m.nextBlock none = some blkNew; rw [hblkNew_at m.nextBlock]; simp, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hab
      have hne : b ≠ m.nextBlock := fun heq => by subst heq; simp [Mem.nextBlock] at hbeq
      obtain ⟨hnd2, blk, hblk, h0, h1, h2, h3, h4, h5⟩ := hh.2.2.2.2.2.2.2.1 b d bm' hab
      exact ⟨hnd2, blk, by change (m.blockArr.push (some blkNew)).getD b none = some blk; rw [hblkNew_at b]; simp [hne, hblk], h0, h1, h2, h3, h4, h5⟩
  · intro b bm' hinf
    simp only [op, optOp, ofAllocBlk, ofBytesOnly, empty] at hinf
    by_cases hbeq : b == m.blockArr.size
    · simp only [hbeq, ↓reduceIte, Option.some.injEq] at hinf
      subst hinf
      have hbEq : b = m.nextBlock := eq_of_beq hbeq
      subst hbEq
      refine ⟨by simp [Mem.nextBlock], fun blk hblk => ?_⟩
      change (m.blockArr.push (some blkNew)).getD m.nextBlock none = some blk at hblk
      rw [hblkNew_at m.nextBlock] at hblk
      simp only [↓reduceIte, Option.some.injEq] at hblk
      subst hblk
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hinf
      have hne : b ≠ m.nextBlock := fun heq => by subst heq; simp [Mem.nextBlock] at hbeq
      obtain ⟨hlt, hfn⟩ := hh.2.2.2.2.2.2.2.2 b bm' hinf
      refine ⟨by simpa [Array.size_push] using Nat.lt_succ_of_lt hlt, fun blk hblk => ?_⟩
      change (m.blockArr.push (some blkNew)).getD b none = some blk at hblk
      rw [hblkNew_at b] at hblk
      simp only [hne, ↓reduceIte] at hblk
      exact hfn blk hblk

/-- Reclaiming a full exclusively-owned block (`ofAllocBlk b dom bm ∗ ofBytesOnly b 0 bs` with `bs.length = bm.size`)
succeeds cleanly via `m.dropBlock b`, preserves any disjoint frame `F`, `stackDepth`, and all `.rodata` strings. -/
theorem holds_dropBlock {globals : GlobalAddrEnv} {m : Mem} {F : Heaplet}
    {b : BlockId} {dom : AllocDomain} {bm : BlockMeta} {bs : List MemByte}
    (hlen : bs.length = bm.size)
    (hcf : compat (op (ofAllocBlk b dom bm) (ofBytesOnly b 0 bs)) F)
    (hh : Holds globals m (op (op (ofAllocBlk b dom bm) (ofBytesOnly b 0 bs)) F)) :
    ∃ blk, m.blocks b = some blk ∧ blk.domain = dom ∧ blk.size = bm.size ∧
      m.freeInDomain b dom = some (m.dropBlock b) ∧
      Holds globals (m.dropBlock b) F ∧
      (m.dropBlock b).stackDepth = m.stackDepth ∧
      (∀ b' rbs, m.hasRoCStr b' rbs → (m.dropBlock b).hasRoCStr b' rbs) := by
  have hab := hh.2.2.2.2.2.2.2.1 b dom bm (by simp [op, optOp, ofAllocBlk, empty])
  obtain ⟨hrw, blk, hblk, hdom, hsz, hal, hperm, hbase, _⟩ := hab
  have hbLt : b < m.blockArr.size := Nat.lt_of_not_ge fun hge => by
    have hnone := m.fresh b hge
    rw [hblk] at hnone; cases hnone
  have hdrop_ne : ∀ x, x ≠ b → (m.dropBlock b).blocks x = m.blocks x := fun x hne => by
    simpa [Mem.dropBlock, Mem.blocks, hne] using array_getD_setIfInBounds (arr := m.blockArr) (b := b) (v := none) (x := x) hbLt
  have hdrop_eq : (m.dropBlock b).blocks b = none := by
    simp [Mem.dropBlock, Mem.blocks]
  have hfree : m.freeInDomain b dom = some (m.dropBlock b) := by
    have hdd : (dom == dom) = true := by
      cases dom with
      | stack | global | libcHeap => rfl
      | customHeap s => exact beq_self_eq_true s
    simp [Mem.freeInDomain, hblk, hdom, hdd]
  have hpresRo : ∀ b' rbs, m.hasRoCStr b' rbs → (m.dropBlock b).hasRoCStr b' rbs := by
    intro b' rbs ⟨hp, blk2, hblk2, hperm2, hdom2, hsz2, hby2, hnul2⟩
    have hne : b' ≠ b := by
      intro heq; subst heq; rw [hblk] at hblk2; cases hblk2; rw [hperm2, hrw] at hperm; cases hperm
    exact ⟨hp, blk2, by rw [hdrop_ne b' hne, hblk2], hperm2, hdom2, hsz2, hby2, hnul2⟩
  have hallocSome : (op (ofAllocBlk b dom bm) (ofBytesOnly b 0 bs)).allocBlk b = some (dom, bm) := by
    simp [op, optOp, ofAllocBlk, empty]
  refine ⟨blk, hblk, hdom, hsz, hfree, ?_, rfl, hpresRo⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hst := hh.1; simp only [op, ofAllocBlk, ofBytesOnly, empty, Mem.dropBlock] at hst ⊢; omega
  · intro bid i byte hF
    have hget : (op (op (ofAllocBlk b dom bm) (ofBytesOnly b 0 bs)) F).bytes (bid, i) = some byte := by
      rcases hcf.1 (bid, i) with hL | hR
      · change optOp ((op (ofAllocBlk b dom bm) (ofBytesOnly b 0 bs)).bytes (bid, i)) (F.bytes (bid, i)) = some byte
        rw [hL, hF]; rfl
      · rw [hF] at hR; cases hR
    obtain ⟨blk2, hblk2, hiLt, hby⟩ := hh.2.1 bid i byte hget
    have hne : bid ≠ b := by
      intro heq; subst heq
      rw [hblk] at hblk2; cases hblk2
      rcases hcf.1 (bid, i) with hL | hR
      · have hiBs : i < bs.length := by omega
        simp [op, optOp, ofAllocBlk, ofBytesOnly, empty, hiBs] at hL
      · rw [hF] at hR; cases hR
    exact ⟨blk2, by rw [hdrop_ne bid hne, hblk2], hiLt, hby⟩
  · intro bid d hF
    have hne : bid ≠ b := by
      intro heq; subst heq
      rcases (hcf.2.2.2.2.2.2.1 bid).2.2.2.2.2.1 with hL | hR
      · rw [hallocSome] at hL; cases hL
      · rw [hF] at hR; cases hR
    have hget : (op (op (ofAllocBlk b dom bm) (ofBytesOnly b 0 bs)) F).tokens bid = some d := by
      simp [op, optOp, ofAllocBlk, ofBytesOnly, empty, hF]
    obtain ⟨blk2, hblk2, hdom2⟩ := hh.2.2.1 bid d hget
    exact ⟨blk2, by rw [hdrop_ne bid hne, hblk2], hdom2⟩
  · intro bid s hF
    have hget : (op (op (ofAllocBlk b dom bm) (ofBytesOnly b 0 bs)) F).roStrs bid = some s := by
      simp [op, optOp, ofAllocBlk, ofBytesOnly, empty, hF]
    exact hpresRo bid s (hh.2.2.2.1 bid s hget)
  · intro bid bm2 hF
    have hne : bid ≠ b := by
      intro heq; subst heq
      rcases (hcf.2.2.2.2.2.2.1 bid).2.1 with hL | hR
      · rw [hallocSome] at hL; cases hL
      · rw [hF] at hR; cases hR
    have hget : (op (op (ofAllocBlk b dom bm) (ofBytesOnly b 0 bs)) F).blkMeta bid = some bm2 := by
      simp [op, optOp, ofAllocBlk, ofBytesOnly, empty, hF]
    obtain ⟨blk2, hblk2, h1, h2, h3, h4, h5⟩ := hh.2.2.2.2.1 bid bm2 hget
    exact ⟨blk2, by rw [hdrop_ne bid hne, hblk2], h1, h2, h3, h4, h5⟩
  · intro sym bid hF
    exact hh.2.2.2.2.2.1 sym bid (by simp [op, optOp, ofAllocBlk, ofBytesOnly, empty, hF])
  · intro bid i byte hF
    have hne : bid ≠ b := by
      intro heq; subst heq
      rcases (hcf.2.2.2.2.2.2.2.1 (bid, i)).1 with hL | hR
      · rw [hallocSome] at hL; cases hL
      · rw [hF] at hR; cases hR
    have hget : (op (op (ofAllocBlk b dom bm) (ofBytesOnly b 0 bs)) F).roBytes (bid, i) = some byte := by
      simp [op, optOp, ofAllocBlk, ofBytesOnly, empty, hF]
    obtain ⟨blk2, hblk2, hiLt, hby⟩ := hh.2.2.2.2.2.2.1 bid i byte hget
    exact ⟨blk2, by rw [hdrop_ne bid hne, hblk2], hiLt, hby⟩
  · intro bid d bm2 hF
    have hne : bid ≠ b := by
      intro heq; subst heq
      rcases (hcf.2.2.2.2.2.2.1 bid).1 with hL | hR
      · rw [hallocSome] at hL; cases hL
      · rw [hF] at hR; cases hR
    have hget : (op (op (ofAllocBlk b dom bm) (ofBytesOnly b 0 bs)) F).allocBlk bid = some (d, bm2) := by
      simp [op, optOp, ofAllocBlk, ofBytesOnly, empty, hne, hF]
    obtain ⟨hrw2, blk2, hblk2, h0, h1, h2, h3, h4, h5⟩ := hh.2.2.2.2.2.2.2.1 bid d bm2 hget
    exact ⟨hrw2, blk2, by rw [hdrop_ne bid hne, hblk2], h0, h1, h2, h3, h4, h5⟩
  · intro bid bm2 hF
    have hget : (op (op (ofAllocBlk b dom bm) (ofBytesOnly b 0 bs)) F).blkInfo bid = some bm2 := by
      rcases hcf.2.2.2.2.2.2.2.2 bid with hL | hR | hEq
      · change optOp ((op (ofAllocBlk b dom bm) (ofBytesOnly b 0 bs)).blkInfo bid) (F.blkInfo bid) = some bm2
        rw [hL, hF]; rfl
      · rw [hF] at hR; cases hR
      · change optOp ((op (ofAllocBlk b dom bm) (ofBytesOnly b 0 bs)).blkInfo bid) (F.blkInfo bid) = some bm2
        rw [hEq, hF]; rfl
    obtain ⟨hlt, hfn⟩ := hh.2.2.2.2.2.2.2.2 bid bm2 hget
    refine ⟨by simpa [Mem.dropBlock] using hlt, fun blk2 hblk2 => ?_⟩
    by_cases hbe : bid = b
    · subst hbe; rw [hdrop_eq] at hblk2; cases hblk2
    · exact hfn blk2 (by rwa [hdrop_ne bid hbe] at hblk2)

theorem freeStack_singleton_eq_dropBlock {m : Mem} {b : BlockId} {blk : Block}
    (hblk : m.blocks b = some blk) (hdom : blk.domain = .stack) :
    m.freeStack [b] = m.dropBlock b := by
  cases m with
  | mk arr hi hinv sd msd sp =>
    have hblk' : arr.getD b none = some blk := hblk
    have hst : (AllocDomain.stack == AllocDomain.stack) = true := rfl
    have harr : Mem.freeStackArr [b] arr = arr.setIfInBounds b none := by
      simp only [Mem.freeStackArr, List.foldl_cons, List.foldl_nil]
      rw [hblk']; simp [hdom, hst]
    simp only [Mem.freeStack, Mem.dropBlock, harr]

theorem freeStack_cons_eq (m : Mem) (b : BlockId) (bs : List BlockId) :
    m.freeStack (b :: bs) = (m.freeStack [b]).freeStack bs := rfl

end Heaplet

/-! ## Typed Byte Codec Round-Trip Lemmas (for `readTyped` / `writeTyped`) -/

def encodeVal (ty : CTy) (v : Val) : Option (List MemByte) :=
  match ty.unqual, v with
  | .bool, .bool x => some [.byte (if x then 1 else 0)]
  | .int k, .int k' bv => if h : k = k' then some (Mem.encodeInt k (h ▸ bv)) else none
  | .flt .f32, .flt ⟨.f32, bits⟩ => some (Mem.encodeInt .u32 (BitVec.ofNat 32 bits.toNat))
  | .flt .f64, .flt ⟨.f64, bits⟩ => some (Mem.encodeInt .u64 (BitVec.ofNat 64 bits.toNat))
  | .ptr _, .null => some Mem.encodeNull
  | .ptr _, .ptr pb po ps => some (Mem.encodePtr pb po ps)
  | .ptr elem, .fnPtr sym sig => if elem.unqual.isVoid then some (Mem.encodeFnPtr sym sig) else none
  | .fnPtr _ _ _, .null => some Mem.encodeNull
  | .fnPtr r ps va, .fnPtr sym sig =>
    if sig.unqual == .fnPtr r ps va then some (Mem.encodeFnPtr sym sig) else none
  | _, _ => none

def decodeVal (ty : CTy) (bs : List MemByte) : Option Val :=
  match ty.unqual with
  | .bool =>
    match bs with
    | [.byte 0] => some (.bool false)
    | [.byte 1] => some (.bool true)
    | _ => none
  | .int k => (Mem.decodeInt k bs).map (.int k)
  | .flt .f32 => (Mem.decodeInt .u32 bs).map fun bv => .flt ⟨.f32, UInt64.ofNat bv.toNat⟩
  | .flt .f64 => (Mem.decodeInt .u64 bs).map fun bv => .flt ⟨.f64, UInt64.ofNat bv.toNat⟩
  | .ptr elem =>
    match Mem.decodePtr bs with
    | some .null => some .null
    | some (.ptr pb po ps) => some (.ptr pb po ps)
    | some (.fnPtr sym sig) => if elem.unqual.isVoid then some (.fnPtr sym sig) else none
    | _ => none
  | .fnPtr r ps va =>
    match Mem.decodePtr bs with
    | some .null => some .null
    | some (.fnPtr sym sig) => if sig.unqual == .fnPtr r ps va then some (.fnPtr sym sig) else none
    | _ => none
  | _ => none

theorem encodeVal_length (tags : TypeEnv) {ty : CTy} {v : Val} {bs : List MemByte}
    (h : encodeVal ty v = some bs) :
    bs.length = sizeofTy tags ty.unqual := by
  unfold encodeVal at h
  cases hu : ty.unqual <;> rw [hu] at h <;> cases v <;> simp at h
  case bool.bool => subst h; rfl
  case int.int k k' bv =>
    rcases h with ⟨rfl, rfl⟩
    simp [Mem.encodeInt, sizeofTy]
  case flt.flt fk f =>
    cases f with
    | mk fk' bits =>
      cases fk <;> cases fk' <;> simp at h <;> subst h <;>
        simp [Mem.encodeInt, sizeofTy, FloatKind.bytes, IntKind.bytes, IntKind.bits]
  case ptr.ptr => subst h; simp [Mem.encodePtr, sizeofTy]
  case ptr.fnPtr => rcases h with ⟨_, rfl⟩; simp [Mem.encodeFnPtr, sizeofTy]
  case ptr.null => subst h; simp [Mem.encodeNull, sizeofTy]
  case fnPtr.null => subst h; simp [Mem.encodeNull, sizeofTy]
  case fnPtr.fnPtr r ps va sym sig =>
    rcases h with ⟨_, rfl⟩
    simp [Mem.encodeFnPtr, sizeofTy]

private theorem decodeInt_go_le (n : Nat) :
    ∀ (k : Nat) (acc shift : Nat),
      acc < 2 ^ shift →
      Mem.decodeInt.go acc shift
        ((List.range k).map fun i => MemByte.byte (UInt8.ofNat ((n >>> (shift + 8 * i)) % 256))) =
      some (acc + ((n >>> shift) % (2 ^ (8 * k))) * (2 ^ shift)) := by
  intro k
  induction k with
  | zero =>
    intro acc shift _
    simp [Mem.decodeInt.go, Nat.mod_one]
  | succ k ih =>
    intro acc shift hacc
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.mul_zero, Nat.add_zero, Mem.decodeInt.go]
    let b0 : Nat := (n >>> shift) % 256
    have hb0Lt : b0 < 256 := Nat.mod_lt _ (by decide)
    have hb0 : (UInt8.ofNat b0).toNat = b0 := by
      simp [hb0Lt]
    have hor : acc ||| (b0 <<< shift) = acc + b0 * 2 ^ shift := by
      rw [Nat.shiftLeft_eq]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or, Nat.testBit_mul_two_pow]
      by_cases hi : i < shift
      · have hlt : ¬(shift ≤ i) := Nat.not_le.mpr hi
        simp only [hlt, decide_false, Bool.false_and, Bool.or_false]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (acc + b0 * 2 ^ shift) / 2 ^ i = acc / 2 ^ i + b0 * 2 ^ (shift - i) := by
          have hpow : 2 ^ shift = 2 ^ (shift - i) * 2 ^ i := by
            rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hi)]
          rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
        rw [hdiv]
        have heven : b0 * 2 ^ (shift - i) % 2 = 0 := by
          have hsub : shift - i = (shift - i - 1) + 1 := by omega
          have h2 : 2 ^ (shift - i) = 2 * 2 ^ (shift - i - 1) := by
            rw [hsub, Nat.pow_succ']; simp
          rw [h2, ← Nat.mul_assoc, Nat.mul_comm b0 2, Nat.mul_assoc, Nat.mul_mod_right]
        have hmodEq : (acc / 2 ^ i + b0 * 2 ^ (shift - i)) % 2 = (acc / 2 ^ i) % 2 := by
          rw [Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
        rw [hmodEq]
      · have hge : shift ≤ i := Nat.le_of_not_lt hi
        have haccZero : acc.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by omega) hge))
        simp only [haccZero, Bool.false_or, hge, decide_true, Bool.true_and]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (acc + b0 * 2 ^ shift) / 2 ^ i = b0 / 2 ^ (i - shift) := by
          have hpow : 2 ^ i = 2 ^ shift * 2 ^ (i - shift) := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
          rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos shift),
              Nat.div_eq_of_lt hacc, Nat.zero_add]
        rw [hdiv]
    have hmapEq : (List.range k).map ((fun i => MemByte.byte (UInt8.ofNat ((n >>> (shift + 8 * i)) % 256))) ∘ Nat.succ) =
        (List.range k).map (fun i => MemByte.byte (UInt8.ofNat ((n >>> (shift + 8 + 8 * i)) % 256))) := by
      apply List.map_congr_left
      intro i _
      simp only [Function.comp]
      congr 4
      omega
    rw [hmapEq, hb0, hor]
    have hacc' : acc + b0 * 2 ^ shift < 2 ^ (shift + 8) := by
      rw [Nat.pow_add]
      have h256 : 2 ^ 8 = 256 := rfl
      rw [h256]
      have hle : (b0 + 1) * 2 ^ shift ≤ 256 * 2 ^ shift := Nat.mul_le_mul_right _ hb0Lt
      rw [Nat.add_mul, Nat.one_mul] at hle
      omega
    rw [ih (acc + b0 * 2 ^ shift) (shift + 8) hacc']
    congr 1
    have hshr : n >>> (shift + 8) = (n >>> shift) / 256 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    have hmod : (n >>> shift) % (2 ^ (8 * (k + 1))) =
        b0 + ((n >>> shift) / 256 % (2 ^ (8 * k))) * 256 := by
      have hpow : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
        have : 8 * (k + 1) = 8 + 8 * k := by omega
        rw [this, Nat.pow_add]
      rw [hpow, Nat.mod_mul]
      dsimp only [b0]; omega
    rw [hshr, hmod, Nat.pow_add, Nat.add_mul, Nat.mul_assoc]
    have h256 : 2 ^ 8 = 256 := rfl
    rw [h256, Nat.mul_comm 256 (2 ^ shift)]
    omega

theorem decodeInt_encodeInt (k : IntKind) (bv : BitVec k.bits) :
    Mem.decodeInt k (Mem.encodeInt k bv) = some bv := by
  unfold Mem.decodeInt Mem.encodeInt
  have hlen : ((List.range k.bytes).map fun i => MemByte.byte (UInt8.ofNat ((bv.toNat >>> (8 * i)) % 256))).length = k.bytes := by
    simp
  simp only [hlen, beq_self_eq_true, guard, pure, Pure.pure, ↓reduceIte, bind, Option.bind]
  have hgo := decodeInt_go_le bv.toNat k.bytes 0 0 (by decide)
  simp only [Nat.zero_add, Nat.shiftRight_zero, Nat.pow_zero, Nat.mul_one] at hgo
  rw [hgo]
  have hbits : 8 * k.bytes = k.bits := by cases k <;> rfl
  rw [hbits, Nat.mod_eq_of_lt bv.isLt]
  simp [BitVec.ofNat_toNat]

private theorem symRef_beq_self (s : SymRef) : (s == s) = true := by
  cases s with
  | mk t n =>
    change (t == t && n == n) = true
    cases t <;> simp

theorem decodePtr_encodePtr (b : BlockId) (off : Int64) (sub : SubObj) :
    Mem.decodePtr (Mem.encodePtr b off sub) = some (.ptr b off sub) := by
  have henc : Mem.encodePtr b off sub =
      [.ptrFrag b off sub ⟨0, by decide⟩, .ptrFrag b off sub ⟨1, by decide⟩,
       .ptrFrag b off sub ⟨2, by decide⟩, .ptrFrag b off sub ⟨3, by decide⟩,
       .ptrFrag b off sub ⟨4, by decide⟩, .ptrFrag b off sub ⟨5, by decide⟩,
       .ptrFrag b off sub ⟨6, by decide⟩, .ptrFrag b off sub ⟨7, by decide⟩] := rfl
  rw [henc]
  unfold Mem.decodePtr
  have hall : ([MemByte.ptrFrag b off sub ⟨0, by decide⟩, .ptrFrag b off sub ⟨1, by decide⟩,
       .ptrFrag b off sub ⟨2, by decide⟩, .ptrFrag b off sub ⟨3, by decide⟩,
       .ptrFrag b off sub ⟨4, by decide⟩, .ptrFrag b off sub ⟨5, by decide⟩,
       .ptrFrag b off sub ⟨6, by decide⟩, .ptrFrag b off sub ⟨7, by decide⟩].all
       (· == MemByte.byte 0)) = false := by simp
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, beq_self_eq_true, guard, pure,
    Pure.pure, ↓reduceIte, bind, Option.bind, hall, Bool.false_eq_true]
  simp

theorem decodePtr_encodeNull :
    Mem.decodePtr Mem.encodeNull = some .null := by
  decide

theorem decodePtr_encodeFnPtr (sym : SymRef) (sig : CTy) :
    Mem.decodePtr (Mem.encodeFnPtr sym sig) = some (.fnPtr sym sig) := by
  have henc : Mem.encodeFnPtr sym sig =
      [.fnFrag sym sig ⟨0, by decide⟩, .fnFrag sym sig ⟨1, by decide⟩,
       .fnFrag sym sig ⟨2, by decide⟩, .fnFrag sym sig ⟨3, by decide⟩,
       .fnFrag sym sig ⟨4, by decide⟩, .fnFrag sym sig ⟨5, by decide⟩,
       .fnFrag sym sig ⟨6, by decide⟩, .fnFrag sym sig ⟨7, by decide⟩] := rfl
  rw [henc]
  unfold Mem.decodePtr
  have hall : ([MemByte.fnFrag sym sig ⟨0, by decide⟩, .fnFrag sym sig ⟨1, by decide⟩,
       .fnFrag sym sig ⟨2, by decide⟩, .fnFrag sym sig ⟨3, by decide⟩,
       .fnFrag sym sig ⟨4, by decide⟩, .fnFrag sym sig ⟨5, by decide⟩,
       .fnFrag sym sig ⟨6, by decide⟩, .fnFrag sym sig ⟨7, by decide⟩].all
       (· == MemByte.byte 0)) = false := by simp
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, beq_self_eq_true, guard, pure,
    Pure.pure, ↓reduceIte, bind, Option.bind, hall, Bool.false_eq_true]
  simp [symRef_beq_self]

theorem decodeVal_encodeVal {ty : CTy} {v : Val} {bs : List MemByte}
    (h : encodeVal ty v = some bs)
    (hflt : ∀ bits, v ≠ .flt ⟨.f32, bits⟩) :
    decodeVal ty bs = some v := by
  unfold encodeVal at h
  unfold decodeVal
  cases hu : ty.unqual <;> rw [hu] at h <;> cases v <;> simp at h
  case bool.bool x =>
    subst h; cases x <;> rfl
  case int.int k k' bv =>
    rcases h with ⟨rfl, rfl⟩
    simp [decodeInt_encodeInt]
  case flt.flt fk f =>
    cases f with
    | mk fk' bits =>
      cases fk <;> cases fk' <;> simp at h
      · exact False.elim (hflt bits rfl)
      · subst h
        have hdec : Mem.decodeInt .u64 (Mem.encodeInt .u64 bits.toBitVec) = some bits.toBitVec :=
          decodeInt_encodeInt .u64 bits.toBitVec
        change Option.map (fun bv : BitVec 64 => Val.flt ⟨.f64, UInt64.ofNat bv.toNat⟩)
          (Mem.decodeInt .u64 (Mem.encodeInt .u64 bits.toBitVec)) = some (Val.flt ⟨.f64, bits⟩)
        rw [hdec]
        exact congrArg (fun u => some (Val.flt ⟨.f64, u⟩)) UInt64.ofNat_toNat
  case ptr.ptr pb po ps =>
    subst h; simp [decodePtr_encodePtr]
  case ptr.fnPtr elem sym sig =>
    rcases h with ⟨hv, rfl⟩; simp [decodePtr_encodeFnPtr, hv]
  case ptr.null =>
    subst h; simp [decodePtr_encodeNull]
  case fnPtr.null =>
    subst h; simp [decodePtr_encodeNull]
  case fnPtr.fnPtr r ps va sym sig =>
    rcases h with ⟨hsig, rfl⟩
    simp [decodePtr_encodeFnPtr, hsig]

/-- Any valid `.rodata` string literal block in `m` has finite `strlenAt` (for `open`, `strlen`, etc.). -/
theorem strlenAt_of_hasRoCStr {m : Mem} {b : BlockId} {bs : List UInt8}
    (hro : m.hasRoCStr b bs) :
    ∃ blk len, m.blocks b = some blk ∧ blk.size = bs.length + 1 ∧
      m.strlenAt b 0 (Mem.fullSubObj blk) = some len := by
  rcases hro with ⟨_, blk, hblk, _, _, hsz, hbytes, hnul⟩
  refine ⟨blk, ?_⟩
  let sub := Mem.fullSubObj blk
  have hsubHi : sub.hi = bs.length + 1 := hsz
  have hgo : ∀ i, i ≤ bs.length → ∃ len, Mem.strlenAt.go sub blk 0 i = some len := by
    intro i hi
    have hterm : ∀ k, i + k = bs.length → ∃ len, Mem.strlenAt.go sub blk 0 i = some len := by
      intro k
      induction k generalizing i with
      | zero =>
        intro heq
        have hiEq : i = bs.length := by omega
        subst hiEq
        refine ⟨bs.length, ?_⟩
        unfold Mem.strlenAt.go
        have hlt : bs.length < sub.hi := by omega
        simp only [hlt, ↓reduceDIte, hnul, Nat.sub_zero]
      | succ k ih =>
        intro heq
        have hlt : i < bs.length := by omega
        have hlt1 : i < sub.hi := by omega
        unfold Mem.strlenAt.go
        simp only [hlt1, ↓reduceDIte, hbytes i hlt]
        cases hb : bs[i]'hlt with
        | ofBitVec v =>
          split
          · exact ⟨i - 0, rfl⟩
          · exact ih (i + 1) (by omega) (by omega)
          · rename_i hbot; exact False.elim (hbot _ rfl)
    exact hterm (bs.length - i) (by omega)
  obtain ⟨len, hlen⟩ := hgo 0 (Nat.zero_le _)
  refine ⟨len, hblk, hsz, ?_⟩
  simp only [Mem.strlenAt, hblk, bind, Option.bind, guard, pure, Pure.pure]
  have hg : (decide ((0 : Int) ≤ (0 : Int64).toInt) &&
      decide ((Mem.fullSubObj blk).lo ≤ (0 : Int64).toInt.toNat ∧
        (0 : Int64).toInt.toNat ≤ (Mem.fullSubObj blk).hi ∧
        (Mem.fullSubObj blk).hi ≤ blk.size)) = true := by
    have hz : (0 : Int64).toInt = 0 := rfl
    simp [Mem.fullSubObj, hz]
  simp only [hg, ↓reduceIte]
  exact hlen

end Logic.Soundness
