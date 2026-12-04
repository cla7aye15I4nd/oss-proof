import Libpsl.Proof.Psl.Sep.BlockSim
import C99.Spec

/-!
# Frozen-Prefix & Byte-Refining Simulation for Concurrent Reader Pools (`Libpsl.Proof.Concurrency.PoolMem`)

Extends `BlockSim.lean`'s `BlockPerm` and equivariance infrastructure with a frozen/sanitized
pre-existing prefix `b < N` so that every concurrent reader thread `i` can simulate against a
private shadow memory `ms` initialized to `freezeCleanMem N hidden0 m`:
- Blocks `b < N` are frozen (`.ro`, `.global`) and have out-of-range pointer fragments
  (`.ptrFrag k _ _` with `k ≥ N`) sanitized to `.undef` in `ms`.
- `ByteRefines π bs br` (`bs = .undef ∨ br = mapByte π bs`) ensures that whenever `ms` succeeds
  on any typed read (`decodeInt`, `decodePtr`, `strlenAt`, `memchrStep`, `allConcreteBytes`),
  `mr` reads the exact `π`-renamed value, while `.undef` bytes copied via struct assignment or
  `memcpy` still refine the real bytes across future `π.redirect` allocations.
- Frozen blocks `< N` can NEVER be written (`perm = .ro`), heap-freed (`kind = .global`), or
  stack-freed (`∀ b ∈ blks, N ≤ b`), so `mr.blocks b` is strictly immutable for every `b < N`
  outside `hidden`.
-/

namespace Libpsl.Proof.Concurrency

open Machine C99 C99.Sem C99.Spec C99.Proof Libpsl.Proof.Psl

/-! ## 1. Frozen-Sanitized Prefix Memory & Byte Refinement -/

/-- Replace any pointer fragment referencing a block `≥ N` with `.undef`. -/
def cleanByte (N : Nat) : MemByte → MemByte
  | .ptrFrag b o i origin => if b < N then .ptrFrag b o i origin else .undef
  | mb => mb

/-- Freeze a pre-existing block to read-only `.global` and sanitize dangling pointer fragments. -/
def freezeCleanBlock (N : Nat) (blk : Block) : Block :=
  { blk with perm := .ro, kind := .global, bytes := fun i => cleanByte N (blk.bytes i) }

/-- Hide every `hidden0` block and freeze/sanitize every remaining pre-existing block `< N`. -/
noncomputable def freezeCleanMem (N : Nat) (hidden0 : BlockId → Prop) (m : Mem) : Mem :=
  open Classical in
  { m with
    blocks := fun b => if hidden0 b then none else (m.blocks b).map (freezeCleanBlock N)
    fresh := fun b hge => by
      split
      · rfl
      · rw [m.fresh b hge]; rfl }

/-- Shadow byte `bs` refines real byte `br` under `π`: either `bs = .undef` or `br = mapByte π bs`. -/
def ByteRefines (π : BlockPerm) (bs br : MemByte) : Prop :=
  bs = .undef ∨ br = mapByte π bs

theorem byteRefines_map (π : BlockPerm) (bs : MemByte) : ByteRefines π bs (mapByte π bs) :=
  .inr rfl

theorem byteRefines_agree {π1 π2 : BlockPerm} {P : BlockId → Prop}
    (h : ∀ b, P b → π1 b = π2 b) {bs br : MemByte}
    (href : ByteRefines π1 bs br) (hin : ByteIn P bs) :
    ByteRefines π2 bs br := by
  rcases href with rfl | rfl
  · exact .inl rfl
  · exact .inr (mapByte_agree h hin)

/-- Elementwise byte refinement on byte lists. -/
inductive BytesRef (π : BlockPerm) : List MemByte → List MemByte → Prop where
  | nil : BytesRef π [] []
  | cons {x y xs ys} : ByteRefines π x y → BytesRef π xs ys → BytesRef π (x :: xs) (y :: ys)

theorem BytesRef.length_eq {π : BlockPerm} {bs br : List MemByte}
    (h : BytesRef π bs br) : bs.length = br.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem BytesRef.getElem {π : BlockPerm} {bs br : List MemByte}
    (h : BytesRef π bs br) : ∀ (i : Nat) (h1 : i < bs.length) (h2 : i < br.length),
      ByteRefines π bs[i] br[i] := by
  induction h with
  | nil => intro i h1 _; cases h1
  | cons h1 _ ih =>
    intro i hi1 hi2
    cases i with
    | zero => exact h1
    | succ k => exact ih k (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)

theorem byteRefines_list_agree {π1 π2 : BlockPerm} {P : BlockId → Prop}
    (h : ∀ b, P b → π1 b = π2 b) {bs br : List MemByte}
    (href : BytesRef π1 bs br) (hin : ∀ mb ∈ bs, ByteIn P mb) :
    BytesRef π2 bs br := by
  induction href with
  | nil => exact .nil
  | cons h1 _ ih =>
    exact .cons (byteRefines_agree h h1 (hin _ (by simp)))
      (ih (fun mb hm => hin mb (by simp [hm])))

theorem byteRefines_list_map (π : BlockPerm) (bs : List MemByte) :
    BytesRef π bs (bs.map (mapByte π)) := by
  induction bs with
  | nil => exact .nil
  | cons hd tl ih => exact .cons (.inr rfl) ih

theorem byteRefines_list_refl_bytes (π : BlockPerm) (bs : List UInt8) :
    BytesRef π (bs.map MemByte.byte) (bs.map MemByte.byte) := by
  induction bs with
  | nil => exact .nil
  | cons hd tl ih => exact .cons (.inr rfl) ih

theorem byteRefines_eq_of_not_undef {π : BlockPerm} {bs br : MemByte}
    (href : ByteRefines π bs br) (hne : bs ≠ .undef) :
    br = mapByte π bs :=
  href.resolve_left hne

theorem byteRefines_byte {π : BlockPerm} {u : UInt8} {br : MemByte}
    (href : ByteRefines π (.byte u) br) : br = .byte u :=
  byteRefines_eq_of_not_undef href (by simp)

/-- Per-block correspondence between shadow block `bs` and real block `br`:
- Frozen blocks (`frozen = true`, i.e. `b < N`) have `.global` and `.ro` in `ms` regardless of
  their original kind/perm in `mr`.
- Non-frozen blocks (`frozen = false`, i.e. `N ≤ b`) have identical `kind` and `perm`.
- All blocks agree on `size`, `align`, `baseAddr`, and refine byte-by-byte via `ByteRefines π`. -/
structure PoolBlockRel (π : BlockPerm) (frozen : Bool) (bs br : Block) : Prop where
  size_eq : br.size = bs.size
  align_eq : br.align = bs.align
  base_eq : br.baseAddr = bs.baseAddr
  kind_eq : frozen = false → br.kind = bs.kind
  perm_eq : frozen = false → br.perm = bs.perm
  frozen_meta : frozen = true → bs.kind = .global ∧ bs.perm = .ro
  bytes_ref : ∀ i, ByteRefines π (bs.bytes i) (br.bytes i)

theorem PoolBlockRel.inBounds_eq {π : BlockPerm} {frozen : Bool} {bs br : Block}
    (h : PoolBlockRel π frozen bs br) (off : Int64) (n : Nat) :
    Mem.inBounds br off n = Mem.inBounds bs off n := by
  unfold Mem.inBounds; rw [h.size_eq]

theorem PoolBlockRel.isAligned_eq {π : BlockPerm} {frozen : Bool} {bs br : Block}
    (h : PoolBlockRel π frozen bs br) (off : Int64) (al : Nat) :
    Mem.isAligned br off al = Mem.isAligned bs off al := by
  unfold Mem.isAligned; rw [h.base_eq]

theorem PoolBlockRel.agree {π1 π2 : BlockPerm} {P : BlockId → Prop} {frozen : Bool} {bs br : Block}
    (h : ∀ b, P b → π1 b = π2 b) (hrel : PoolBlockRel π1 frozen bs br) (hin : BlockIn P bs) :
    PoolBlockRel π2 frozen bs br where
  size_eq := hrel.size_eq
  align_eq := hrel.align_eq
  base_eq := hrel.base_eq
  kind_eq := hrel.kind_eq
  perm_eq := hrel.perm_eq
  frozen_meta := hrel.frozen_meta
  bytes_ref := fun i => byteRefines_agree h (hrel.bytes_ref i) (hin i)

/-- Shadow-to-real memory simulation with frozen prefix `b < N`, block bijection `π`, and
hidden real blocks `hidden`. -/
structure PoolMemSim (N : Nat) (π : BlockPerm) (hidden : BlockId → Prop) (ms mr : Mem) : Prop where
  N_le_next : N ≤ ms.nextBlock
  fix_lt_N : ∀ b, b < N → π b = b
  nonhidden_none : ∀ b, ¬ hidden (π b) → ms.blocks b = none → mr.blocks (π b) = none
  nonhidden_some : ∀ b blk, ¬ hidden (π b) → ms.blocks b = some blk →
    ∃ rblk, mr.blocks (π b) = some rblk ∧ PoolBlockRel π (decide (b < N)) blk rblk
  hidden_none : ∀ b, hidden (π b) → ms.blocks b = none
  lt_next : ∀ b, b < ms.nextBlock → π b < mr.nextBlock
  hidden_lt : ∀ r, hidden r → r < mr.nextBlock
  blocks_in : ∀ b blk, ms.blocks b = some blk → BlockIn (· < ms.nextBlock) blk

theorem PoolMemSim.ge_N_of_ge_N {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {b : BlockId} (hge : N ≤ b) :
    N ≤ π b := by
  exact Classical.byContradiction fun hlt => by
    have hlt' : π b < N := Nat.lt_of_not_le hlt
    have hfix : π (π b) = π b := hsim.fix_lt_N (π b) hlt'
    have heq : π b = b := π.inj hfix
    rw [heq] at hlt'
    exact Nat.not_lt.mpr hge hlt'

theorem PoolMemSim.blocks_some {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {b : BlockId} {blk : Block}
    (hb : ms.blocks b = some blk) :
    ¬ hidden (π b) ∧ ∃ rblk, mr.blocks (π b) = some rblk ∧ PoolBlockRel π (decide (b < N)) blk rblk := by
  have hnh : ¬ hidden (π b) := fun hh => by rw [hsim.hidden_none b hh] at hb; cases hb
  exact ⟨hnh, hsim.nonhidden_some b blk hnh hb⟩

theorem PoolMemSim.ge_N_of_rw {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {b : BlockId} {blk : Block}
    (hb : ms.blocks b = some blk) (hperm : blk.perm = .rw) : N ≤ b := by
  exact Classical.byContradiction fun hlt => by
    have hlt' : b < N := Nat.lt_of_not_le hlt
    obtain ⟨_, _, _, hrel⟩ := hsim.blocks_some hb
    have hfr := hrel.frozen_meta (by simp [hlt'])
    rw [hperm] at hfr; cases hfr.2

theorem PoolMemSim.ge_N_of_heap {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {b : BlockId} {blk : Block}
    (hb : ms.blocks b = some blk) (hkind : blk.kind = .heap) : N ≤ b := by
  exact Classical.byContradiction fun hlt => by
    have hlt' : b < N := Nat.lt_of_not_le hlt
    obtain ⟨_, _, _, hrel⟩ := hsim.blocks_some hb
    have hfr := hrel.frozen_meta (by simp [hlt'])
    rw [hkind] at hfr; cases hfr.1

/-- Initialization of `PoolMemSim` from `freezeCleanMem m.nextBlock hidden0 m` to `m`. -/
theorem poolMemSim_init {hidden0 : BlockId → Prop} {m : Mem}
    (hhid : ∀ r, hidden0 r → r < m.nextBlock) :
    PoolMemSim m.nextBlock .id hidden0 (freezeCleanMem m.nextBlock hidden0 m) m where
  N_le_next := Nat.le_refl _
  fix_lt_N := fun _ _ => rfl
  nonhidden_none := fun b hnh hms => by
    unfold freezeCleanMem at hms
    simp only [BlockPerm.id_apply] at hnh ⊢
    dsimp only at hms
    simp only [hnh, ↓reduceIte] at hms
    cases hmb : m.blocks b with
    | none => rfl
    | some blk => rw [hmb] at hms; cases hms
  nonhidden_some := fun b blk hnh hms => by
    unfold freezeCleanMem at hms
    simp only [BlockPerm.id_apply] at hnh ⊢
    dsimp only at hms
    simp only [hnh, ↓reduceIte] at hms
    cases hmb : m.blocks b with
    | none => rw [hmb] at hms; cases hms
    | some rblk =>
      rw [hmb] at hms; simp only [Option.map_some, Option.some.injEq] at hms
      subst blk
      have hlt : b < m.nextBlock := lt_nextBlock_of_some hmb
      refine ⟨rblk, rfl, ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩⟩
      · intro hf; simp [hlt] at hf
      · intro hf; simp [hlt] at hf
      · intro _; exact ⟨rfl, rfl⟩
      · intro i
        dsimp only [freezeCleanBlock, cleanByte]
        cases hri : rblk.bytes i with
        | ptrFrag k o j =>
          by_cases hk : k < m.nextBlock
          · simp [hk]; exact .inr rfl
          · simp [hk]; exact .inl rfl
        | byte _ | fnFrag _ _ | undef => exact .inr rfl
  hidden_none := fun b hh => by
    unfold freezeCleanMem
    simp only [BlockPerm.id_apply] at hh
    simp only [hh, ↓reduceIte]
  lt_next := fun _ h => h
  hidden_lt := hhid
  blocks_in := fun b blk hms => by
    unfold freezeCleanMem at hms; dsimp only at hms
    split at hms
    · cases hms
    · cases hmb : m.blocks b with
      | none => rw [hmb] at hms; cases hms
      | some rblk =>
        rw [hmb] at hms; simp only [Option.map_some, Option.some.injEq] at hms
        subst blk
        intro i; dsimp only [freezeCleanBlock, cleanByte]
        cases rblk.bytes i with
        | ptrFrag k o j =>
          by_cases hk : k < m.nextBlock
          · simp [hk, ByteIn]; exact hk
          · simp [hk, ByteIn]
        | byte _ | fnFrag _ _ | undef => trivial

/-- Framing `PoolMemSim` when another thread modifies only hidden blocks or allocates fresh blocks
above `mr.nextBlock` (adding those fresh blocks to `hidden'`). -/
theorem PoolMemSim.frame_peer {N : Nat} {π : BlockPerm} {hidden hidden' : BlockId → Prop}
    {ms mr mr' : Mem}
    (hsim : PoolMemSim N π hidden ms mr)
    (hnxt : mr.nextBlock ≤ mr'.nextBlock)
    (hmono : ∀ r, hidden r → hidden' r)
    (hnewHid : ∀ r, hidden' r → hidden r ∨ mr.nextBlock ≤ r)
    (hhidLt : ∀ r, hidden' r → r < mr'.nextBlock)
    (hkeep : ∀ r, ¬ hidden' r → mr'.blocks r = mr.blocks r) :
    PoolMemSim N π hidden' ms mr' where
  N_le_next := hsim.N_le_next
  fix_lt_N := hsim.fix_lt_N
  nonhidden_none := fun b hnh hms => by
    rw [hkeep (π b) hnh]
    exact hsim.nonhidden_none b (fun hh => hnh (hmono _ hh)) hms
  nonhidden_some := fun b blk hnh hms => by
    rw [hkeep (π b) hnh]
    exact hsim.nonhidden_some b blk (fun hh => hnh (hmono _ hh)) hms
  hidden_none := fun b hh => by
    rcases hnewHid (π b) hh with h0 | hge
    · exact hsim.hidden_none b h0
    · by_cases hlt : b < ms.nextBlock
      · exact absurd (hsim.lt_next b hlt) (Nat.not_lt.mpr hge)
      · exact ms.fresh b (Nat.le_of_not_lt hlt)
  lt_next := fun b hlt => Nat.lt_of_lt_of_le (hsim.lt_next b hlt) hnxt
  hidden_lt := hhidLt
  blocks_in := hsim.blocks_in

/-- Changing `hidden` to a logically equivalent predicate preserves `PoolMemSim`. -/
theorem PoolMemSim.congr_hidden {N : Nat} {π : BlockPerm} {h1 h2 : BlockId → Prop} {ms mr : Mem}
    (hsim : PoolMemSim N π h1 ms mr) (heq : ∀ r, h1 r ↔ h2 r) :
    PoolMemSim N π h2 ms mr where
  N_le_next := hsim.N_le_next
  fix_lt_N := hsim.fix_lt_N
  nonhidden_none := fun b hnh => hsim.nonhidden_none b (fun h => hnh ((heq _).mp h))
  nonhidden_some := fun b blk hnh => hsim.nonhidden_some b blk (fun h => hnh ((heq _).mp h))
  hidden_none := fun b hh => hsim.hidden_none b ((heq _).mpr hh)
  lt_next := hsim.lt_next
  hidden_lt := fun r hr => hsim.hidden_lt r ((heq _).mpr hr)
  blocks_in := hsim.blocks_in

/-! ## 2. Option/Guard Helpers & Byte-Refining Decoders -/

@[simp] private theorem opt_bind_some {α β} (x : α) (f : α → Option β) : (some x >>= f) = f x := rfl
@[simp] private theorem opt_bind_none {α β} (f : α → Option β) : (none >>= f) = none := rfl
private theorem opt_guard_true {p : Prop} [Decidable p] (hp : p) :
    (guard p : Option Unit) = some () := by simp [guard, hp]
private theorem opt_bind_eq_some {α β} {o : Option α} {f : α → Option β} {y : β} :
    (o >>= f) = some y ↔ ∃ x, o = some x ∧ f x = some y := by cases o <;> simp
private theorem opt_guard_bind_eq_some {β} {p : Prop} [Decidable p] {f : Unit → Option β} {y : β} :
    ((guard p : Option Unit) >>= f) = some y ↔ p ∧ f () = some y := by
  by_cases h : p <;> simp [guard, h, failure]

theorem decodeInt_go_of_ref {π : BlockPerm} {bs br : List MemByte}
    (href : BytesRef π bs br) :
    ∀ {acc sh n}, Mem.decodeInt.go acc sh bs = some n →
      Mem.decodeInt.go acc sh br = some n := by
  induction href with
  | nil => intro _ _ _ h; exact h
  | @cons x y xs ys h1 _ ih =>
    intro acc sh n h
    cases x with
    | byte u =>
      have hy : y = .byte u := byteRefines_byte h1
      subst hy
      exact ih h
    | _ => cases h

theorem decodeInt_of_ref {π : BlockPerm} {k : IntKind} {bs br : List MemByte} {v : BitVec k.bits}
    (href : BytesRef π bs br) (hd : Mem.decodeInt k bs = some v) :
    Mem.decodeInt k br = some v := by
  unfold Mem.decodeInt at hd ⊢
  rw [opt_guard_bind_eq_some] at hd; obtain ⟨hlen, hd⟩ := hd
  rw [opt_bind_eq_some] at hd; obtain ⟨n, hgo, hd⟩ := hd
  cases hd
  have hlen' : (br.length == k.bytes) = true := by rw [← href.length_eq]; exact hlen
  rw [opt_guard_true hlen', opt_bind_some, decodeInt_go_of_ref href hgo]; rfl

theorem decodePtr_of_ref {π : BlockPerm} {bs br : List MemByte} {p : Mem.DecodedPtr}
    (href : BytesRef π bs br) (hd : Mem.decodePtr bs = some p) :
    Mem.decodePtr br = some (mapDecodedPtr π p) := by
  have hall_eq : ∀ {xs ys : List MemByte}, BytesRef π xs ys →
      (∀ x ∈ xs, x ≠ .undef) → ys = xs.map (mapByte π) := by
    intro xs ys h hne
    induction h with
    | nil => rfl
    | cons h1 _ ih =>
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨byteRefines_eq_of_not_undef h1 (hne _ (by simp)),
        ih (fun x hx => hne x (by simp [hx]))⟩
  have hnoUndef : ∀ x ∈ bs, x ≠ .undef := by
    intro x hx he
    subst x
    cases p <;> rw [← encode_of_decodePtr hd] at hx <;> revert hx <;> exact of_decide_eq_true rfl
  rw [hall_eq href hnoUndef, decodePtr_mapByte, hd]; rfl

theorem allByte1_of_ref {π : BlockPerm} {bs br : List MemByte}
    (href : BytesRef π bs br) (h : bs.all (· == MemByte.byte 1) = true) :
    br.all (· == MemByte.byte 1) = true := by
  induction href with
  | nil => rfl
  | @cons x y xs ys h1 _ ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h ⊢
    rcases h with ⟨rfl, htl⟩
    exact ⟨byteRefines_byte h1, ih htl⟩

theorem allConcreteBytes_of_ref {π : BlockPerm} {bs br : List MemByte} {us : List UInt8}
    (href : BytesRef π bs br) (h : Libc.allConcreteBytes bs = some us) :
    Libc.allConcreteBytes br = some us := by
  induction href generalizing us with
  | nil => exact h
  | @cons x y xs ys h1 _ ih =>
    cases x with
    | byte u =>
      have hy : y = .byte u := byteRefines_byte h1
      subst hy
      unfold Libc.allConcreteBytes at h ⊢
      rw [opt_bind_eq_some] at h; obtain ⟨rest, hrest, h⟩ := h
      cases h
      rw [ih hrest]; rfl
    | _ => cases h

/-! ## 3. Core Memory Operations under `PoolMemSim` -/

theorem PoolMemSim.readBytes {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {b : BlockId} {off : Int64} {n : Nat} {bs : List MemByte}
    (hr : ms.readBytes b off n = some bs) :
    ∃ br, mr.readBytes (π b) off n = some br ∧
      BytesRef π bs br ∧
      (∀ mb ∈ bs, ByteIn (· < ms.nextBlock) mb) := by
  unfold Mem.readBytes at hr ⊢
  cases hb : ms.blocks b with
  | none => simp [hb] at hr
  | some blk =>
    rw [hb] at hr
    obtain ⟨_, rblk, hrb, hrel⟩ := hsim.blocks_some hb
    rw [hrb]
    simp only [bind, Option.bind, pure, Pure.pure] at hr ⊢
    by_cases hin : Mem.inBounds blk off n = true
    · have hin' : Mem.inBounds rblk off n = true := by rw [hrel.inBounds_eq, hin]
      simp only [hin, hin', guard, ↓reduceIte, pure, Option.some.injEq] at hr ⊢
      subst hr
      have href : ∀ xs : List Nat,
          BytesRef π
            (xs.map fun i => blk.bytes (off.toInt.toNat + i))
            (xs.map fun i => rblk.bytes (off.toInt.toNat + i)) := fun xs => by
        induction xs with
        | nil => exact .nil
        | cons x tl ih => exact .cons (hrel.bytes_ref _) ih
      refine ⟨_, rfl, href _, ?_⟩
      intro mb hm
      simp only [List.mem_map] at hm
      obtain ⟨i, _, rfl⟩ := hm
      exact hsim.blocks_in b blk hb _
    · simp [hin, guard, failure] at hr

theorem PoolMemSim.writeBytes_ref {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop}
    {ms ms' mr : Mem} (hsim : PoolMemSim N π hidden ms mr)
    {b : BlockId} {off : Int64} {bs br : List MemByte}
    (href : BytesRef π bs br)
    (hinBs : ∀ mb ∈ bs, ByteIn (· < ms.nextBlock) mb)
    (hw : ms.writeBytes b off bs = some ms') :
    N ≤ b ∧
    ∃ mr', mr.writeBytes (π b) off br = some mr' ∧
      PoolMemSim N π hidden ms' mr' ∧
      (∀ r, r ≠ π b → mr'.blocks r = mr.blocks r) ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
      (∀ r, r < N → mr'.blocks r = mr.blocks r) ∧
      mr'.nextBlock = mr.nextBlock := by
  have ⟨blk, hb, hperm, hin⟩ : ∃ blk, ms.blocks b = some blk ∧ blk.perm = .rw ∧
      Mem.inBounds blk off bs.length = true := by
    unfold Mem.writeBytes at hw
    split at hw
    · cases hw
    · next blk hblk =>
      split at hw
      · next hc => simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact ⟨blk, hblk, hc.1, hc.2⟩
      · cases hw
  have hgeN : N ≤ b := hsim.ge_N_of_rw hb hperm
  have hdec : decide (b < N) = false := by simp [Nat.not_lt.mpr hgeN]
  obtain ⟨hnh, rblk, hrb, hrel⟩ := hsim.blocks_some hb
  rw [hdec] at hrel
  have hrperm : rblk.perm = .rw := (hrel.perm_eq rfl).trans hperm
  have hrin : Mem.inBounds rblk off br.length = true := by
    rw [← href.length_eq, hrel.inBounds_eq]; exact hin
  have hmr_ex : ∃ mr', mr.writeBytes (π b) off br = some mr' := by
    unfold Mem.writeBytes
    split
    · next hnone => rw [hrb] at hnone; cases hnone
    · next blk' hblk' =>
      rw [hrb] at hblk'; cases hblk'
      have hc : (rblk.perm == .rw && Mem.inBounds rblk off br.length) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨hrperm, hrin⟩
      simp [hc]
  obtain ⟨mr', hwr'⟩ := hmr_ex
  have hms_eq := writeBytes_blocks_eq hb hw
  have hmr_eq := writeBytes_blocks_eq hrb hwr'
  have hms_nxt : ms'.nextBlock = ms.nextBlock := by
    unfold Mem.writeBytes at hw; split at hw
    · cases hw
    · split at hw
      · cases hw; rfl
      · cases hw
  have hmr_nxt : mr'.nextBlock = mr.nextBlock := by
    unfold Mem.writeBytes at hwr'; split at hwr'
    · cases hwr'
    · split at hwr'
      · cases hwr'; rfl
      · cases hwr'
  have hpiGe : N ≤ π b := hsim.ge_N_of_ge_N hgeN
  refine ⟨hgeN, mr', hwr', ⟨hms_nxt ▸ hsim.N_le_next, hsim.fix_lt_N, ?_, ?_, ?_,
      fun x hx => hmr_nxt ▸ hsim.lt_next x (hms_nxt ▸ hx),
      fun r hr => hmr_nxt ▸ hsim.hidden_lt r hr, ?_⟩,
    fun r hr => writeBytes_blocks_ne hwr' hr,
    fun r hr => writeBytes_blocks_ne hwr' (fun heq => hnh (heq ▸ hr)),
    fun r hr => writeBytes_blocks_ne hwr' (fun heq => by subst heq; omega), hmr_nxt⟩
  · intro x hx hnone
    by_cases hxb : x = b
    · subst hxb; rw [hms_eq] at hnone; cases hnone
    · have hne : π x ≠ π b := fun heq => hxb (π.inj heq)
      rw [writeBytes_blocks_ne hwr' hne]
      rw [writeBytes_blocks_ne hw hxb] at hnone
      exact hsim.nonhidden_none x hx hnone
  · intro x blk' hx hsome
    by_cases hxb : x = b
    · subst hxb
      rw [hms_eq, Option.some.injEq] at hsome; subst blk'
      refine ⟨_, hmr_eq, ?_⟩
      rw [hdec]
      refine ⟨hrel.size_eq, hrel.align_eq, hrel.base_eq, hrel.kind_eq, hrel.perm_eq,
        (fun h => by cases h), fun i => ?_⟩
      dsimp only
      rw [← href.length_eq]
      split
      · rename_i hrange
        have hi : i - off.toInt.toNat < bs.length := by omega
        have hi' : i - off.toInt.toNat < br.length := by rw [← href.length_eq]; exact hi
        rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi']
        simp only [Option.getD_some]
        exact href.getElem (i - off.toInt.toNat) hi hi'
      · exact hrel.bytes_ref i
    · have hne : π x ≠ π b := fun heq => hxb (π.inj heq)
      rw [writeBytes_blocks_ne hwr' hne]
      rw [writeBytes_blocks_ne hw hxb] at hsome
      exact hsim.nonhidden_some x blk' hx hsome
  · intro x hx
    have hxb : x ≠ b := fun heq => hnh (heq ▸ hx)
    rw [writeBytes_blocks_ne hw hxb]
    exact hsim.hidden_none x hx
  · intro x blk' hsome
    rw [hms_nxt]
    by_cases hxb : x = b
    · subst hxb
      rw [hms_eq, Option.some.injEq] at hsome; subst blk'
      intro i; dsimp only
      split
      · rename_i hrange
        have hi : i - off.toInt.toNat < bs.length := by omega
        rw [List.getElem?_eq_getElem hi, Option.getD_some]
        exact hinBs _ (List.getElem_mem hi)
      · exact hsim.blocks_in x blk hb i
    · rw [writeBytes_blocks_ne hw hxb] at hsome
      exact hsim.blocks_in x blk' hsome

theorem PoolMemSim.writeBytes {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop}
    {ms ms' mr : Mem} (hsim : PoolMemSim N π hidden ms mr)
    {b : BlockId} {off : Int64} {bs : List MemByte}
    (hinBs : ∀ mb ∈ bs, ByteIn (· < ms.nextBlock) mb)
    (hw : ms.writeBytes b off bs = some ms') :
    N ≤ b ∧
    ∃ mr', mr.writeBytes (π b) off (bs.map (mapByte π)) = some mr' ∧
      PoolMemSim N π hidden ms' mr' ∧
      (∀ r, r ≠ π b → mr'.blocks r = mr.blocks r) ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
      (∀ r, r < N → mr'.blocks r = mr.blocks r) ∧
      mr'.nextBlock = mr.nextBlock :=
  hsim.writeBytes_ref (byteRefines_list_map π bs) hinBs hw

theorem PoolMemSim.free {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms ms' mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {b : BlockId} (hf : ms.free b = some ms') :
    N ≤ b ∧
    ∃ mr', mr.free (π b) = some mr' ∧
      PoolMemSim N π hidden ms' mr' ∧
      (∀ r, r ≠ π b → mr'.blocks r = mr.blocks r) ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
      (∀ r, r < N → mr'.blocks r = mr.blocks r) ∧
      mr'.nextBlock = mr.nextBlock := by
  unfold Mem.free at hf
  cases hb : ms.blocks b with
  | none => rw [hb] at hf; cases hf
  | some blk =>
    rw [hb] at hf
    by_cases hk : (blk.kind == .heap) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq] at hf
      have hkind : blk.kind = .heap := beq_iff_eq.mp hk
      have hgeN : N ≤ b := hsim.ge_N_of_heap hb hkind
      have hdec : decide (b < N) = false := by simp [Nat.not_lt.mpr hgeN]
      obtain ⟨hnh, rblk, hrb, hrel⟩ := hsim.blocks_some hb
      rw [hdec] at hrel
      have hrkind : rblk.kind = .heap := (hrel.kind_eq rfl).trans hkind
      have hpiGe : N ≤ π b := hsim.ge_N_of_ge_N hgeN
      let mr' : Mem :=
        { blocks := fun r => if r == π b then none else mr.blocks r
          nextBlock := mr.nextBlock
          fresh := fun r hr => by
            split
            · rfl
            · exact mr.fresh r hr }
      have hfr : mr.free (π b) = some mr' := by
        unfold Mem.free; rw [hrb]; dsimp only; rw [hrkind]; rfl
      subst ms'
      refine ⟨hgeN, mr', hfr, ⟨hsim.N_le_next, hsim.fix_lt_N, ?_, ?_, ?_, hsim.lt_next, hsim.hidden_lt, ?_⟩,
        fun r hr => by dsimp only [mr']; simp [hr],
        fun r hr => by
          dsimp only [mr']
          have hne : r ≠ π b := fun heq => hnh (heq ▸ hr)
          simp [hne],
        fun r hr => by
          dsimp only [mr']
          have hne : r ≠ π b := by omega
          simp [hne], rfl⟩
      · intro x hx hnone
        dsimp only [mr'] at hnone ⊢
        by_cases hxb : x = b
        · subst hxb; simp
        · have hne : π x ≠ π b := fun heq => hxb (π.inj heq)
          simp only [beq_iff_eq, hne, hxb, ↓reduceIte] at hnone ⊢
          exact hsim.nonhidden_none x hx hnone
      · intro x blk' hx hsome
        dsimp only [mr'] at hsome ⊢
        by_cases hxb : x = b
        · subst hxb; simp at hsome
        · have hne : π x ≠ π b := fun heq => hxb (π.inj heq)
          simp only [beq_iff_eq, hne, hxb, ↓reduceIte] at hsome ⊢
          exact hsim.nonhidden_some x blk' hx hsome
      · intro x hx
        dsimp only
        by_cases hxb : x = b
        · subst hxb; simp
        · simp only [beq_iff_eq, hxb, ↓reduceIte]; exact hsim.hidden_none x hx
      · intro x blk' hsome
        dsimp only at hsome
        by_cases hxb : x = b
        · subst hxb; simp at hsome
        · simp only [beq_iff_eq, hxb, ↓reduceIte] at hsome
          exact hsim.blocks_in x blk' hsome
    · simp [hk] at hf

theorem PoolMemSim.freeStack {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {blks : List BlockId}
    (hge : ∀ b ∈ blks, N ≤ b) (hvis : ∀ b ∈ blks, ¬ hidden (π b)) :
    PoolMemSim N π hidden (ms.freeStack blks) (mr.freeStack (blks.map π)) ∧
    (∀ r, r ∉ blks.map π → (mr.freeStack (blks.map π)).blocks r = mr.blocks r) ∧
    (∀ r, hidden r → (mr.freeStack (blks.map π)).blocks r = mr.blocks r) ∧
    (∀ r, r < N → (mr.freeStack (blks.map π)).blocks r = mr.blocks r) := by
  have hmem_iff : ∀ x, π x ∈ blks.map π ↔ x ∈ blks := by
    intro x; simp only [List.mem_map]
    exact ⟨fun ⟨y, hy, heq⟩ => π.inj heq ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  have hnot_mem_eq : ∀ r, r ∉ blks.map π → (mr.freeStack (blks.map π)).blocks r = mr.blocks r := by
    intro r hr; unfold Mem.freeStack; dsimp only; simp [hr]
  refine ⟨⟨hsim.N_le_next, hsim.fix_lt_N, ?_, ?_, ?_, hsim.lt_next, hsim.hidden_lt, ?_⟩,
    hnot_mem_eq,
    fun r hr => hnot_mem_eq r (fun hm => by
      simp only [List.mem_map] at hm; obtain ⟨b, hb, rfl⟩ := hm; exact hvis b hb hr),
    fun r hr => hnot_mem_eq r (fun hm => by
      simp only [List.mem_map] at hm; obtain ⟨b, hb, rfl⟩ := hm
      have := hsim.ge_N_of_ge_N (hge b hb); omega)⟩
  · intro b hb hnone
    unfold Mem.freeStack at hnone ⊢; dsimp only at hnone ⊢
    by_cases hbm : b ∈ blks
    · have hbm' : π b ∈ blks.map π := (hmem_iff b).mpr hbm
      simp only [List.contains_eq_mem, decide_eq_true_eq, hbm, hbm', ↓reduceIte] at hnone ⊢
      cases hs : ms.blocks b with
      | none => rw [hsim.nonhidden_none b hb hs]
      | some blk =>
        rw [hs] at hnone
        have hdec : decide (b < N) = false := by simp [Nat.not_lt.mpr (hge b hbm)]
        obtain ⟨rblk, hrb, hrel⟩ := hsim.nonhidden_some b blk hb hs
        rw [hdec] at hrel
        rw [hrb]; dsimp only; rw [hrel.kind_eq rfl]
        by_cases hk : (blk.kind == .stack) = true
        · simp [hk]
        · simp [hk] at hnone
    · have hbm' : π b ∉ blks.map π := fun h => hbm ((hmem_iff b).mp h)
      simp only [List.contains_eq_mem, decide_eq_true_eq, hbm, hbm', ↓reduceIte] at hnone ⊢
      exact hsim.nonhidden_none b hb hnone
  · intro b blk hb hsome
    unfold Mem.freeStack at hsome ⊢; dsimp only at hsome ⊢
    by_cases hbm : b ∈ blks
    · have hbm' : π b ∈ blks.map π := (hmem_iff b).mpr hbm
      simp only [List.contains_eq_mem, decide_eq_true_eq, hbm, hbm', ↓reduceIte] at hsome ⊢
      cases hs : ms.blocks b with
      | none => rw [hs] at hsome; cases hsome
      | some sblk =>
        rw [hs] at hsome
        have hdec : decide (b < N) = false := by simp [Nat.not_lt.mpr (hge b hbm)]
        obtain ⟨rblk, hrb, hrel⟩ := hsim.nonhidden_some b sblk hb hs
        rw [hdec] at hrel
        rw [hrb]; dsimp only; rw [hrel.kind_eq rfl]
        by_cases hk : (sblk.kind == .stack) = true
        · simp [hk] at hsome
        · simp only [hk, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome ⊢
          subst blk; exact ⟨rblk, rfl, by rw [hdec]; exact hrel⟩
    · have hbm' : π b ∉ blks.map π := fun h => hbm ((hmem_iff b).mp h)
      simp only [List.contains_eq_mem, decide_eq_true_eq, hbm, hbm', ↓reduceIte] at hsome ⊢
      exact hsim.nonhidden_some b blk hb hsome
  · intro b hb
    unfold Mem.freeStack; dsimp only
    simp [hsim.hidden_none b hb]
  · intro b blk hsome
    unfold Mem.freeStack at hsome; dsimp only at hsome
    split at hsome
    · cases hs : ms.blocks b with
      | none => rw [hs] at hsome; cases hsome
      | some sblk =>
        rw [hs] at hsome; dsimp only at hsome
        by_cases hk : (sblk.kind == .stack) = true
        · simp [hk] at hsome
        · simp only [hk, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome
          subst blk; exact hsim.blocks_in b sblk hs
    · exact hsim.blocks_in b blk hsome

theorem PoolMemSim.addrOf {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {b : BlockId} {off : Int64} {a : UInt64}
    (ha : ms.addrOf b off = some a) :
    mr.addrOf (π b) off = some a := by
  unfold Mem.addrOf at ha ⊢
  cases hb : ms.blocks b with
  | none => simp [hb] at ha
  | some blk =>
    rw [hb] at ha
    obtain ⟨_, rblk, hrb, hrel⟩ := hsim.blocks_some hb
    rw [hrb]; simp only [hrel.base_eq, hrel.size_eq] at ha ⊢; exact ha

theorem PoolMemSim.alloc {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr)
    {sz al : Nat} {perm : Perm} {kind : AllocKind} {base : UInt64}
    {init : Nat → MemByte} (hinit : ∀ i, ByteIn (· < ms.nextBlock) (init i))
    (hs : sz < ptrDiffLimit) (ha : 0 < al) (hb : base.toNat % al = 0)
    {bs br : BlockId} {ms' mr' : Mem}
    (hsAlloc : ms.alloc sz al perm kind base init hs ha hb = (bs, ms'))
    (hrAlloc : mr.alloc sz al perm kind base (fun i => mapByte π (init i)) hs ha hb = (br, mr')) :
    let π' := π.redirect ms.nextBlock mr.nextBlock
    bs = ms.nextBlock ∧ br = mr.nextBlock ∧
    N ≤ bs ∧ π' bs = br ∧ ¬ hidden br ∧
    (∀ b, b < ms.nextBlock → π' b = π b) ∧
    PoolMemSim N π' hidden ms' mr' ∧
    (∀ r, r ≠ mr.nextBlock → mr'.blocks r = mr.blocks r) ∧
    (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
    (∀ r, r < N → mr'.blocks r = mr.blocks r) := by
  have hbs : bs = ms.nextBlock := (congrArg Prod.fst hsAlloc).symm
  have hms' : ms' = (ms.alloc sz al perm kind base init hs ha hb).2 := (congrArg Prod.snd hsAlloc).symm
  have hbr : br = mr.nextBlock := (congrArg Prod.fst hrAlloc).symm
  have hmr' : mr' = (mr.alloc sz al perm kind base (fun i => mapByte π (init i)) hs ha hb).2 :=
    (congrArg Prod.snd hrAlloc).symm
  subst hbs hms' hbr hmr'
  dsimp only
  let π' := π.redirect ms.nextBlock mr.nextBlock
  have hagree : ∀ b, b < ms.nextBlock → π' b = π b := fun b hlt =>
    π.redirect_ne (Nat.ne_of_lt hlt) (Nat.ne_of_lt (hsim.lt_next b hlt))
  have hbr_nh : ¬ hidden mr.nextBlock := fun hh => Nat.lt_irrefl _ (hsim.hidden_lt _ hh)
  have hNlt_mr : ∀ r, r < N → r < mr.nextBlock := fun r hr => by
    have h1 := hsim.lt_next r (Nat.lt_of_lt_of_le hr hsim.N_le_next)
    rwa [hsim.fix_lt_N r hr] at h1
  refine ⟨rfl, rfl, hsim.N_le_next, π.redirect_at ms.nextBlock mr.nextBlock, hbr_nh, hagree,
    ⟨Nat.le_succ_of_le hsim.N_le_next,
     fun b hlt => (hagree b (Nat.lt_of_lt_of_le hlt hsim.N_le_next)).trans (hsim.fix_lt_N b hlt),
     ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun r hr => alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hr,
    fun r hr => alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt (hsim.hidden_lt r hr)),
    fun r hr => alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt (hNlt_mr r hr))⟩
  · -- `nonhidden_none`
    intro b hnh hnone
    have hne_s : b ≠ ms.nextBlock := fun hEq => by
      subst hEq; rw [alloc_blocks_eq] at hnone; cases hnone
    have hne_r : π' b ≠ mr.nextBlock := fun hEq => hne_s (π'.inj (hEq.trans (π.redirect_at _ _).symm))
    rw [alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne_r]
    rw [alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne_s] at hnone
    by_cases hlt : b < ms.nextBlock
    · rw [hagree b hlt] at hnh ⊢
      exact hsim.nonhidden_none b hnh hnone
    · by_cases hlt' : π' b < mr.nextBlock
      · have hb_inv : π.invFun (π' b) ≥ ms.nextBlock :=
          Classical.byContradiction fun hlt_inv => by
            have hlt_inv' : π.invFun (π' b) < ms.nextBlock := Nat.lt_of_not_le hlt_inv
            have h1 := hagree (π.invFun (π' b)) hlt_inv'
            rw [π.right_inv] at h1
            have h2 := π'.inj h1
            exact hlt (h2 ▸ hlt_inv')
        have hnh0 : ¬ hidden (π (π.invFun (π' b))) := by rwa [π.right_inv]
        have h3 := hsim.nonhidden_none (π.invFun (π' b)) hnh0 (ms.fresh _ hb_inv)
        rwa [π.right_inv] at h3
      · exact mr.fresh _ (Nat.le_of_not_lt hlt')
  · -- `nonhidden_some`
    intro b blk hnh hsome
    by_cases hEq : b = ms.nextBlock
    · subst hEq
      rw [alloc_blocks_eq, Option.some.injEq] at hsome; subst blk
      have hπb : π' ms.nextBlock = mr.nextBlock := π.redirect_at ms.nextBlock mr.nextBlock
      rw [hπb, alloc_blocks_eq]
      have hdec : decide (ms.nextBlock < N) = false := by simp [Nat.not_lt.mpr hsim.N_le_next]
      rw [hdec]
      refine ⟨_, rfl, ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, (fun h => by cases h), fun i => ?_⟩⟩
      exact .inr (mapByte_agree hagree (hinit i)).symm
    · have hne_r : π' b ≠ mr.nextBlock := fun hEq' => hEq (π'.inj (hEq'.trans (π.redirect_at _ _).symm))
      rw [alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne_r]
      rw [alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hEq] at hsome
      have hlt : b < ms.nextBlock := lt_nextBlock_of_some hsome
      rw [hagree b hlt] at hnh ⊢
      obtain ⟨rblk, hrb, hrel⟩ := hsim.nonhidden_some b blk hnh hsome
      exact ⟨rblk, hrb, hrel.agree (fun x hx => (hagree x hx).symm) (hsim.blocks_in b blk hsome)⟩
  · -- `hidden_none`
    intro b hh
    have hne : b ≠ ms.nextBlock := fun hEq => by
      subst hEq; rw [π.redirect_at] at hh; exact hbr_nh hh
    rw [alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne]
    by_cases hlt : b < ms.nextBlock
    · rw [hagree b hlt] at hh; exact hsim.hidden_none b hh
    · exact ms.fresh b (Nat.le_of_not_lt hlt)
  · -- `lt_next`
    intro b hlt
    change b < ms.nextBlock + 1 at hlt
    change π' b < mr.nextBlock + 1
    by_cases hEq : b = ms.nextBlock
    · subst hEq; rw [π.redirect_at]; exact Nat.lt_succ_self _
    · have hlt' : b < ms.nextBlock := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hEq
      rw [hagree b hlt']; exact Nat.lt_succ_of_lt (hsim.lt_next b hlt')
  · -- `hidden_lt`
    intro r hr; change r < mr.nextBlock + 1; exact Nat.lt_succ_of_lt (hsim.hidden_lt r hr)
  · -- `blocks_in`
    intro b blk hmb
    change BlockIn (· < ms.nextBlock + 1) blk
    by_cases hEq : b = ms.nextBlock
    · subst hEq
      rw [alloc_blocks_eq, Option.some.injEq] at hmb; subst blk
      intro i; dsimp only; cases hbi : init i with
      | ptrFrag bp _ _ => have := hinit i; rw [hbi] at this; exact Nat.lt_succ_of_lt this
      | _ => trivial
    · rw [alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hEq] at hmb
      intro i; have := hsim.blocks_in b blk hmb i
      cases hbi : blk.bytes i with
      | ptrFrag bp _ _ => rw [hbi] at this; exact Nat.lt_succ_of_lt this
      | _ => trivial

/-! ## 4. C99 Expression/Statement Refinement & Operational Lifting -/

inductive ExprResRef (π : BlockPerm) : ExprRes → ExprRes → Prop where
  | rval (v : Val) (ty : CTy) : ExprResRef π (.rval v ty) (.rval (mapVal π v) ty)
  | lval (b : BlockId) (o : Int64) (ty : CTy) (origin : Option PtrOrigin := none) :
      ExprResRef π (.lval b o ty origin) (.lval (π b) o ty origin)
  | structVal {bs br : List MemByte} (ty : CTy)
      (href : BytesRef π bs br) :
      ExprResRef π (.structVal bs ty) (.structVal br ty)

theorem exprResRef_map (π : BlockPerm) (rv : ExprRes) : ExprResRef π rv (mapExprRes π rv) := by
  cases rv with
  | rval v ty => exact .rval v ty
  | lval b o ty origin => exact .lval b o ty origin
  | structVal bs ty => exact .structVal ty (byteRefines_list_map π bs)

theorem ExprResRef.agree {π1 π2 : BlockPerm} {P : BlockId → Prop}
    (h : ∀ b, P b → π1 b = π2 b) {rs rr : ExprRes}
    (href : ExprResRef π1 rs rr) (hin : ExprResIn P rs) : ExprResRef π2 rs rr := by
  cases href with
  | rval v ty => rw [mapVal_agree h hin]; exact .rval v ty
  | lval b o ty origin => rw [h b hin]; exact .lval b o ty origin
  | structVal ty hl => exact .structVal ty (byteRefines_list_agree h hl hin)

inductive ExprFrameRef (π : BlockPerm) : ExprFrame → ExprFrame → Prop where
  | map (f : ExprFrame) : ExprFrameRef π f (mapExprFrame π f)
  | compInitF (ty : CTy) {bufs bufr : List MemByte} (off : Nat) (fty : CTy)
      (todo : List (Nat × CTy × Sum CExpr (List UInt8)))
      (href : BytesRef π bufs bufr) :
      ExprFrameRef π (.compInitF ty bufs off fty todo) (.compInitF ty bufr off fty todo)

theorem ExprFrameRef.agree {π1 π2 : BlockPerm} {P : BlockId → Prop}
    (h : ∀ b, P b → π1 b = π2 b) {fs fr : ExprFrame}
    (href : ExprFrameRef π1 fs fr) (hin : ExprFrameIn P fs) : ExprFrameRef π2 fs fr := by
  cases href with
  | map => rw [mapExprFrame_agree h hin]; exact .map fs
  | compInitF ty off fty todo hl => exact .compInitF ty off fty todo (byteRefines_list_agree h hl hin)

theorem ExprFrameRef.inv_compInit {π : BlockPerm} {ty : CTy} {bufs : List MemByte} {off : Nat}
    {fty : CTy} {todo : List (Nat × CTy × Sum CExpr (List UInt8))} {fr : ExprFrame}
    (hf : ExprFrameRef π (.compInitF ty bufs off fty todo) fr) :
    ∃ bufr, fr = .compInitF ty bufr off fty todo ∧ BytesRef π bufs bufr := by
  cases hf with
  | map _ => exact ⟨_, rfl, byteRefines_list_map π bufs⟩
  | compInitF _ _ _ _ href => exact ⟨_, rfl, href⟩

inductive FramesRef (π : BlockPerm) : List ExprFrame → List ExprFrame → Prop where
  | nil : FramesRef π [] []
  | cons {x y xs ys} : ExprFrameRef π x y → FramesRef π xs ys → FramesRef π (x :: xs) (y :: ys)

theorem FramesRef.subscriptAddress {π : BlockPerm} {fs fr : List ExprFrame}
    (h : FramesRef π fs fr) (w : Want) : Sem.subscriptAddress w fr = Sem.subscriptAddress w fs := by
  cases w <;> cases h with
  | nil => rfl
  | @cons head _ _ _ hf _ =>
    cases hf with
    | map => cases head <;> rfl
    | compInitF => rfl

theorem framesRef_map (π : BlockPerm) (fs : List ExprFrame) :
    FramesRef π fs (fs.map (mapExprFrame π)) := by
  induction fs with
  | nil => exact .nil
  | cons f rest ih => exact .cons (.map f) ih

theorem framesRef_agree {π1 π2 : BlockPerm} {P : BlockId → Prop}
    (h : ∀ b, P b → π1 b = π2 b) {fss fsr : List ExprFrame}
    (href : FramesRef π1 fss fsr) (hin : ∀ f ∈ fss, ExprFrameIn P f) :
    FramesRef π2 fss fsr := by
  induction href with
  | nil => exact .nil
  | cons h1 _ ih =>
    exact .cons (h1.agree h (hin _ (by simp))) (ih (fun f hm => hin f (by simp [hm])))

inductive ExprStateRef (π : BlockPerm) : ExprState → ExprState → Prop where
  | eval (w : Want) (e : CExpr) {fss fsr : List ExprFrame} (hfs : FramesRef π fss fsr) :
      ExprStateRef π (.eval w e fss) (.eval w e fsr)
  | ret {rs rr : ExprRes} {fss fsr : List ExprFrame}
      (hfs : FramesRef π fss fsr) (href : ExprResRef π rs rr) :
      ExprStateRef π (.ret rs fss) (.ret rr fsr)

theorem ExprStateRef.agree {π1 π2 : BlockPerm} {P : BlockId → Prop}
    (h : ∀ b, P b → π1 b = π2 b) {es er : ExprState}
    (href : ExprStateRef π1 es er) (hin : ExprStateIn P es) : ExprStateRef π2 es er := by
  cases href with
  | eval w e hfs => exact .eval w e (framesRef_agree h hfs hin)
  | ret hfs hrv => exact .ret (framesRef_agree h hfs hin.2) (hrv.agree h hin.1)

inductive ContRef (π : BlockPerm) : Cont → Cont → Prop where
  | stop (rt : CTy) : ContRef π (.stop rt) (.stop rt)
  | stmts (ss : List CStmt) {ks kr : Cont} : ContRef π ks kr → ContRef π (.stmts ss ks) (.stmts ss kr)
  | blockEnd (env : Env) (blks : List BlockId) {ks kr : Cont} :
      ContRef π ks kr → ContRef π (.blockEnd env blks ks) (.blockEnd (mapEnv π env) (blks.map π) kr)
  | loop (c? stp? : Option CExpr) (body : CStmt) (isDo : Bool) {ks kr : Cont} :
      ContRef π ks kr → ContRef π (.loop c? stp? body isDo ks) (.loop c? stp? body isDo kr)
  | switchCont {ks kr : Cont} : ContRef π ks kr → ContRef π (.switchCont ks) (.switchCont kr)
  | callFrame (re : Env) (rb : List BlockId) (rt : CTy) (body : CStmt)
      {fss fsr : List ExprFrame} (ctx : ExprCtx) {ks kr : Cont} :
      FramesRef π fss fsr → ContRef π ks kr →
      ContRef π (.callFrame re rb rt body fss ctx ks)
                (.callFrame (mapEnv π re) (rb.map π) rt body fsr ctx kr)

theorem contRef_map (π : BlockPerm) (k : Cont) : ContRef π k (mapCont π k) := by
  induction k with
  | stop rt => exact .stop rt
  | stmts ss _ ih => exact .stmts ss ih
  | blockEnd e b _ ih => exact .blockEnd e b ih
  | loop c s b d _ ih => exact .loop c s b d ih
  | switchCont _ ih => exact .switchCont ih
  | callFrame re rb rt body fs ctx _ ih =>
      exact .callFrame re rb rt body ctx (framesRef_map π fs) ih

theorem ContRef.agree {π1 π2 : BlockPerm} {P : BlockId → Prop}
    (h : ∀ b, P b → π1 b = π2 b) {ks kr : Cont}
    (href : ContRef π1 ks kr) (hin : ContIn P ks) : ContRef π2 ks kr := by
  induction href with
  | stop rt => exact .stop rt
  | stmts ss _ ih => exact .stmts ss (ih hin)
  | blockEnd env blks _ ih =>
      have hblks : blks.map π1 = blks.map π2 := List.map_congr_left (fun b hm => h b (hin.2.1 b hm))
      rw [mapEnv_agree h hin.1, hblks]
      exact .blockEnd env blks (ih hin.2.2)
  | loop c s b d _ ih => exact .loop c s b d (ih hin)
  | switchCont _ ih => exact .switchCont (ih hin)
  | callFrame re rb rt body ctx hfs _ ih =>
      have hrb : rb.map π1 = rb.map π2 := List.map_congr_left (fun b hm => h b (hin.2.1 b hm))
      rw [mapEnv_agree h hin.1, hrb]
      exact .callFrame re rb rt body ctx (framesRef_agree h hfs hin.2.2.1) (ih hin.2.2.2)

theorem ContRef.topRetTy_eq {π : BlockPerm} {ks kr : Cont} (h : ContRef π ks kr) :
    kr.topRetTy = ks.topRetTy := by
  induction h with
  | stop _ => rfl
  | stmts _ _ ih | blockEnd _ _ _ ih | loop _ _ _ _ _ ih | switchCont _ ih => exact ih
  | callFrame _ _ _ _ _ _ _ _ => rfl

inductive ControlRef (π : BlockPerm) : Control → Control → Prop where
  | stmt (s : CStmt) : ControlRef π (.stmt s) (.stmt s)
  | expr {es er : ExprState} (ctx : ExprCtx) (mods : ModSet) (href : ExprStateRef π es er) :
      ControlRef π (.expr es ctx mods) (.expr er ctx (mapModSet π mods))

theorem ControlRef.agree {π1 π2 : BlockPerm} {P : BlockId → Prop}
    (h : ∀ b, P b → π1 b = π2 b) {cs cr : Control}
    (href : ControlRef π1 cs cr) (hin : ControlIn P cs) : ControlRef π2 cs cr := by
  cases href with
  | stmt s => exact .stmt s
  | expr ctx mods hes =>
    rw [mapModSet_agree h hin.2]
    exact .expr ctx mods (hes.agree h hin.1)

/-- All stack-block lists in continuation `k` are `≥ N`. -/
def ContBlksGe (N : Nat) : Cont → Prop
  | .stop _ => True
  | .stmts _ k | .loop _ _ _ _ k | .switchCont k => ContBlksGe N k
  | .blockEnd _ blks k => (∀ b ∈ blks, N ≤ b) ∧ ContBlksGe N k
  | .callFrame _ rb _ _ _ _ k => (∀ b ∈ rb, N ≤ b) ∧ ContBlksGe N k

theorem PoolMemSim.castVal {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {ty : CTy} {v cv : Val}
    (hc : Sem.castVal ms ty v = some cv) :
    Sem.castVal mr ty (mapVal π v) = some (mapVal π cv) := by
  unfold Sem.castVal at hc ⊢
  by_cases hvd : ty.unqual.isVoid = true
  · simp only [hvd, ↓reduceIte, Option.some.injEq] at hc ⊢; subst hc; rfl
  · simp only [hvd, Bool.false_eq_true, ↓reduceIte] at hc ⊢
    cases hik : ty.unqual.intKind? with
    | some k =>
      simp only [hik] at hc ⊢
      cases v with
      | int k1 bv => simp only [Option.some.injEq] at hc; subst hc; rfl
      | null => simp only [Option.some.injEq] at hc; subst hc; rfl
      | ptr b off =>
        simp only [Option.map_eq_some_iff] at hc
        obtain ⟨a, ha, rfl⟩ := hc
        simp [mapVal, hsim.addrOf ha]
      | _ => cases hc
    | none =>
      simp only [hik] at hc ⊢
      cases hu : ty.unqual with
      | ptr _ =>
        cases v with
        | int _ bv =>
          simp only [hu, mapVal] at hc ⊢
          by_cases hz : (bv.toNat == 0) = true
          · simp only [hz, ↓reduceIte, Option.some.injEq] at hc ⊢; subst hc; rfl
          · simp [hz] at hc
        | null | ptr _ _ => simp only [hu, mapVal, Option.some.injEq] at hc ⊢; subst hc; rfl
        | _ => simp [hu] at hc
      | fnPtr _ _ _ =>
        cases v with
        | int _ bv =>
          simp only [hu, mapVal] at hc ⊢
          by_cases hz : (bv.toNat == 0) = true
          · simp only [hz, ↓reduceIte, Option.some.injEq] at hc ⊢; subst hc; rfl
          · simp [hz] at hc
        | null | fnPtr _ => simp only [hu, mapVal, Option.some.injEq] at hc ⊢; subst hc; rfl
        | _ => simp [hu] at hc
      | vaList =>
        cases v with
        | vaList f =>
          cases f <;> simp only [hu, mapVal, Option.some.injEq] at hc ⊢
          · cases hc
          · subst hc; rfl
        | _ => simp [hu] at hc
      | bool =>
        cases v with
        | int _ _ | null | ptr _ _ | fnPtr _ =>
          simp only [hu, Option.some.injEq] at hc ⊢; subst hc; rfl
        | _ => simp [hu] at hc
      | flt fk =>
        cases fk <;> cases v <;> simp only [hu, mapVal, Option.some.injEq] at hc ⊢ <;>
          try (cases hc; done)
        all_goals (subst hc; rfl)
      | _ => simp [hu] at hc

theorem castVal_valIn {m : Mem} {P : BlockId → Prop} {ty : CTy} {v cv : Val}
    (hv : ValIn P v) (hc : Sem.castVal m ty v = some cv) : ValIn P cv := by
  unfold Sem.castVal at hc
  by_cases hvd : ty.unqual.isVoid = true
  · simp only [hvd, ↓reduceIte, Option.some.injEq] at hc; subst hc; trivial
  · simp only [hvd, Bool.false_eq_true, ↓reduceIte] at hc
    cases hik : ty.unqual.intKind? with
    | some k =>
      simp only [hik] at hc
      cases v with
      | int _ _ | null => cases hc; trivial
      | ptr _ _ => simp only [Option.map_eq_some_iff] at hc; obtain ⟨_, _, rfl⟩ := hc; trivial
      | _ => cases hc
    | none =>
      simp only [hik] at hc
      cases hu : ty.unqual with
      | ptr _ =>
        simp only [hu] at hc
        cases v with
        | int _ bv =>
          by_cases hz : (bv.toNat == 0) = true
          · simp only [hz, ↓reduceIte, Option.some.injEq] at hc; subst hc; trivial
          · simp [hz] at hc
        | null | ptr _ _ => cases hc; exact hv
        | _ => cases hc
      | fnPtr _ _ _ =>
        simp only [hu] at hc
        cases v with
        | int _ bv =>
          by_cases hz : (bv.toNat == 0) = true
          · simp only [hz, ↓reduceIte, Option.some.injEq] at hc; subst hc; trivial
          · simp [hz] at hc
        | null | fnPtr _ => cases hc; trivial
        | _ => cases hc
      | vaList =>
        simp only [hu] at hc
        cases v with
        | vaList f => cases f <;> cases hc; trivial
        | _ => cases hc
      | bool =>
        simp only [hu] at hc
        cases v <;> (try cases hc) <;> trivial
      | flt fk =>
        simp only [hu] at hc
        cases fk <;> cases v <;> (try cases hc) <;> trivial
      | _ => simp [hu] at hc

theorem PoolMemSim.coerceCallArgs {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {ptys : List CTy} {va : Bool}
    {args : List (Val × CTy)} {coerced : List Val}
    (hc : Sem.coerceCallArgs ms ptys va args = some coerced) :
    Sem.coerceCallArgs mr ptys va (args.map fun (v, t) => (mapVal π v, t)) =
      some (coerced.map (mapVal π)) := by
  have hmapM : ∀ (ps : List CTy) (xs : List (Val × CTy)) (ys : List Val),
      (ps.zip xs).mapM (fun (pty, (v, _)) => Sem.castVal ms pty v) = some ys →
      (ps.zip (xs.map fun (v, t) => (mapVal π v, t))).mapM (fun (pty, (v, _)) => Sem.castVal mr pty v) =
        some (ys.map (mapVal π)) := by
    intro ps
    induction ps with
    | nil => intro xs ys h; simp only [List.zip_nil_left, List.mapM_nil, pure, Option.some.injEq] at h; subst h; rfl
    | cons p ps' ih =>
      intro xs ys h
      cases xs with
      | nil => simp only [List.zip_nil_right, List.mapM_nil, pure, Option.some.injEq] at h; subst h; rfl
      | cons hd tl =>
        rcases hd with ⟨v, t⟩
        simp only [List.zip_cons_cons, List.map_cons, List.mapM_cons] at h ⊢
        rw [opt_bind_eq_some] at h; obtain ⟨cv, h1, h⟩ := h
        rw [hsim.castVal h1, opt_bind_some]
        rw [opt_bind_eq_some] at h; obtain ⟨ys', h2, h⟩ := h
        rw [ih tl ys' h2, opt_bind_some]; cases h; rfl
  unfold Sem.coerceCallArgs at hc ⊢
  cases va with
  | true =>
    simp only [↓reduceIte] at hc ⊢
    rw [opt_guard_bind_eq_some] at hc; obtain ⟨hle, hc⟩ := hc
    have hle' : ptys.length ≤ (args.map fun (v, t) => (mapVal π v, t)).length := by rw [List.length_map]; exact hle
    rw [opt_guard_true hle', opt_bind_some]
    rw [opt_bind_eq_some] at hc; obtain ⟨fixed, hm, hc⟩ := hc; cases hc
    have htake : (args.map fun (v, t) => (mapVal π v, t)).take ptys.length =
        (args.take ptys.length).map fun (v, t) => (mapVal π v, t) := by simp [List.map_take]
    have hdrop : (args.map fun (v, t) => (mapVal π v, t)).drop ptys.length =
        (args.drop ptys.length).map fun (v, t) => (mapVal π v, t) := by simp [List.map_drop]
    rw [htake, hmapM _ _ _ hm, opt_bind_some, hdrop]
    simp only [pure, Option.some.injEq, List.map_append, List.map_map, Function.comp_def]
    congr 1; refine List.map_congr_left (fun p _ => ?_); rcases p with ⟨v, t⟩; exact promoteVariadicArg_mapVal π v
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
    rw [opt_guard_bind_eq_some] at hc; obtain ⟨heq, hc⟩ := hc
    have heq' : ((args.map fun (v, t) => (mapVal π v, t)).length == ptys.length) = true := by rw [List.length_map]; exact heq
    rw [opt_guard_true heq', opt_bind_some]; exact hmapM _ _ _ hc

theorem coerceCallArgs_valIn {m : Mem} {P : BlockId → Prop} {ptys : List CTy} {va : Bool}
    {args : List (Val × CTy)} {coerced : List Val}
    (hin : ∀ v t, (v, t) ∈ args → ValIn P v)
    (hc : Sem.coerceCallArgs m ptys va args = some coerced) :
    ∀ v ∈ coerced, ValIn P v := by
  have hmapM : ∀ (ps : List CTy) (xs : List (Val × CTy)) (ys : List Val),
      (∀ v t, (v, t) ∈ xs → ValIn P v) →
      (ps.zip xs).mapM (fun (pty, (v, _)) => Sem.castVal m pty v) = some ys →
      ∀ v ∈ ys, ValIn P v := by
    intro ps
    induction ps with
    | nil => intro xs ys _ h; simp only [List.zip_nil_left, List.mapM_nil, pure, Option.some.injEq] at h; subst h; intro _ hm; cases hm
    | cons p ps' ih =>
      intro xs ys hxs h
      cases xs with
      | nil => simp only [List.zip_nil_right, List.mapM_nil, pure, Option.some.injEq] at h; subst h; intro _ hm; cases hm
      | cons hd tl =>
        rcases hd with ⟨v, t⟩
        simp only [List.zip_cons_cons, List.mapM_cons] at h
        rw [opt_bind_eq_some] at h; obtain ⟨cv, h1, h⟩ := h
        rw [opt_bind_eq_some] at h; obtain ⟨ys', h2, h⟩ := h; cases h
        intro w hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact castVal_valIn (hxs v t (by simp)) h1
        · exact ih tl ys' (fun v' t' h' => hxs v' t' (by simp [h'])) h2 w hm'
  unfold Sem.coerceCallArgs at hc
  cases va with
  | true =>
    simp only [↓reduceIte] at hc
    rw [opt_guard_bind_eq_some] at hc; obtain ⟨_, hc⟩ := hc
    rw [opt_bind_eq_some] at hc; obtain ⟨fixed, hm, hc⟩ := hc; cases hc
    intro w hw
    rcases List.mem_append.mp hw with hf | hd
    · exact hmapM ptys (args.take ptys.length) fixed
        (fun v t h' => hin v t (List.mem_of_mem_take h')) hm w hf
    · simp only [List.mem_map] at hd
      obtain ⟨⟨v, t⟩, hmem, rfl⟩ := hd
      have hv := hin v t (List.mem_of_mem_drop hmem)
      cases v with
      | int k bv => dsimp only [promoteVariadicArg]; split <;> trivial
      | ptr _ _ => exact hv
      | _ => trivial
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    rw [opt_guard_bind_eq_some] at hc; obtain ⟨_, hc⟩ := hc
    exact hmapM ptys args coerced hin hc

theorem PoolMemSim.readVal {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {tags : TypeEnv} {b : BlockId} {off : Int64} {ty : CTy} {v : Val}
    (hbIn : b < ms.nextBlock)
    (hr : Sem.readVal tags ms b off ty = some v) :
    Sem.readVal tags mr (π b) off ty = some (mapVal π v) ∧ ValIn (· < ms.nextBlock) v := by
  unfold Sem.readVal at hr ⊢
  cases hu : ty.unqual with
  | array _ _ =>
    simp only [hu, pure, Pure.pure, Option.some.injEq] at hr ⊢; subst hr; exact ⟨rfl, hbIn⟩
  | int _ | enumTy _ _ =>
    simp only [hu] at hr ⊢
    rw [opt_bind_eq_some] at hr; obtain ⟨k, hk, hr⟩ := hr
    rw [opt_bind_eq_some] at hr; obtain ⟨blk, hb, hr⟩ := hr
    rw [opt_guard_bind_eq_some] at hr; obtain ⟨hal, hr⟩ := hr
    rw [opt_bind_eq_some] at hr; obtain ⟨bs, hrb', hr⟩ := hr
    rw [opt_bind_eq_some] at hr; obtain ⟨bv, hd, hr⟩ := hr; cases hr
    obtain ⟨_, rblk, hrb, hrel⟩ := hsim.blocks_some hb
    obtain ⟨br, hrr, href, _⟩ := hsim.readBytes hrb'
    have hal' : Mem.isAligned rblk off k.align = true := by rw [hrel.isAligned_eq]; exact hal
    refine ⟨?_, trivial⟩
    rw [hk, opt_bind_some, hrb, opt_bind_some, opt_guard_true hal', opt_bind_some,
      hrr, opt_bind_some, decodeInt_of_ref href hd, opt_bind_some]; rfl
  | ptr _ =>
    simp only [hu] at hr ⊢
    rw [opt_bind_eq_some] at hr; obtain ⟨blk, hb, hr⟩ := hr
    rw [opt_guard_bind_eq_some] at hr; obtain ⟨hal, hr⟩ := hr
    rw [opt_bind_eq_some] at hr; obtain ⟨bs, hrb', hr⟩ := hr
    rw [opt_bind_eq_some] at hr; obtain ⟨pv, hd, hr⟩ := hr
    obtain ⟨_, rblk, hrb, hrel⟩ := hsim.blocks_some hb
    obtain ⟨br, hrr, href, hinBs⟩ := hsim.readBytes hrb'
    have hal' : Mem.isAligned rblk off 8 = true := by rw [hrel.isAligned_eq]; exact hal
    have hdec := decodePtr_of_ref href hd
    rw [hrb, opt_bind_some, opt_guard_true hal', opt_bind_some, hrr, opt_bind_some, hdec, opt_bind_some]
    cases pv with
    | null => cases hr; exact ⟨rfl, trivial⟩
    | ptr pb poff origin =>
      cases hr
      have hpbIn : pb < ms.nextBlock := by
        apply hinBs (.ptrFrag pb poff 0 origin)
        rw [← encode_of_decodePtr hd]
        exact List.mem_cons_self
      exact ⟨rfl, hpbIn⟩
    | fnPtr _ => cases hr
  | fnPtr _ _ _ =>
    simp only [hu] at hr ⊢
    rw [opt_bind_eq_some] at hr; obtain ⟨blk, hb, hr⟩ := hr
    rw [opt_guard_bind_eq_some] at hr; obtain ⟨hal, hr⟩ := hr
    rw [opt_bind_eq_some] at hr; obtain ⟨bs, hrb', hr⟩ := hr
    rw [opt_bind_eq_some] at hr; obtain ⟨pv, hd, hr⟩ := hr
    obtain ⟨_, rblk, hrb, hrel⟩ := hsim.blocks_some hb
    obtain ⟨br, hrr, href, _⟩ := hsim.readBytes hrb'
    have hal' : Mem.isAligned rblk off 8 = true := by rw [hrel.isAligned_eq]; exact hal
    rw [hrb, opt_bind_some, opt_guard_true hal', opt_bind_some, hrr, opt_bind_some,
      decodePtr_of_ref href hd, opt_bind_some]
    cases pv <;> simp only [mapDecodedPtr, pure, Pure.pure, Option.some.injEq] at hr ⊢ <;> (try cases hr) <;> exact ⟨rfl, trivial⟩
  | vaList =>
    simp only [hu] at hr ⊢
    rw [opt_bind_eq_some] at hr; obtain ⟨bs, hrb', hr⟩ := hr
    rw [opt_guard_bind_eq_some] at hr; obtain ⟨h1, hr⟩ := hr; cases hr
    obtain ⟨br, hrr, href, _⟩ := hsim.readBytes hrb'
    rw [hrr, opt_bind_some, opt_guard_true (allByte1_of_ref href h1), opt_bind_some]
    exact ⟨rfl, trivial⟩
  | bool =>
    simp only [hu] at hr ⊢
    rw [opt_bind_eq_some] at hr; obtain ⟨bs, hrb', hr⟩ := hr
    rw [opt_bind_eq_some] at hr; obtain ⟨bv, hd, hr⟩ := hr
    rw [opt_guard_bind_eq_some] at hr; obtain ⟨hle, hr⟩ := hr; cases hr
    obtain ⟨br, hrr, href, _⟩ := hsim.readBytes hrb'
    rw [hrr, opt_bind_some, decodeInt_of_ref href hd, opt_bind_some, opt_guard_true hle, opt_bind_some]
    exact ⟨rfl, trivial⟩
  | bitField base w sh =>
    simp only [hu] at hr ⊢
    have hbfv : ∀ raw, bitFieldVal base w raw = some v → mapVal π v = v ∧ ValIn (· < ms.nextBlock) v := by
      intro raw hbv
      unfold bitFieldVal at hbv
      have hbody : ∀ k : IntKind,
          (guard (0 < w ∧ w ≤ k.bits) >>= fun _ =>
            let v' : Int := if k.signed && 2 ^ (w - 1) ≤ raw then (raw : Int) - 2 ^ w else raw
            pure (ofIntCast (if k.bits ≤ 32 ∧ (w < 32 ∨ k.signed) then .i32 else k) v')) = some v →
          mapVal π v = v ∧ ValIn (· < ms.nextBlock) v := by
        intro k hb; rw [opt_guard_bind_eq_some] at hb; obtain ⟨_, hb⟩ := hb; cases hb; exact ⟨rfl, trivial⟩
      cases hbu : base.unqual with
      | bool => simp only [hbu, ↓reduceIte, opt_bind_some] at hbv; exact hbody .u8 hbv
      | _ => simp only [hbu, Bool.false_eq_true, ↓reduceIte] at hbv; rw [opt_bind_eq_some] at hbv; obtain ⟨k, _, hbv⟩ := hbv; exact hbody k hbv
    have hbody : ∀ k : IntKind,
        (guard (sh < 8 ∧ 0 < w ∧ sh + w ≤ k.bits) >>= fun _ =>
          ms.readBytes b off ((sh + w + 7) / 8) >>= fun bs =>
          Mem.decodeInt.go 0 0 bs >>= fun raw =>
          bitFieldVal base w (fieldBits raw w sh)) = some v →
        (guard (sh < 8 ∧ 0 < w ∧ sh + w ≤ k.bits) >>= fun _ =>
          mr.readBytes (π b) off ((sh + w + 7) / 8) >>= fun bs =>
          Mem.decodeInt.go 0 0 bs >>= fun raw =>
          bitFieldVal base w (fieldBits raw w sh)) = some (mapVal π v) ∧
        ValIn (· < ms.nextBlock) v := by
      intro k hb
      rw [opt_guard_bind_eq_some] at hb; obtain ⟨hg, hb⟩ := hb
      rw [opt_bind_eq_some] at hb; obtain ⟨bs, hrb', hb⟩ := hb
      rw [opt_bind_eq_some] at hb; obtain ⟨raw, hd, hb⟩ := hb
      obtain ⟨br, hrr, href, _⟩ := hsim.readBytes hrb'
      have ⟨hmv, hvin⟩ := hbfv _ hb
      refine ⟨?_, hvin⟩
      rw [opt_guard_true hg, opt_bind_some, hrr, opt_bind_some,
        decodeInt_go_of_ref href hd, opt_bind_some, hmv]
      exact hb
    cases hbu : base.unqual with
    | bool => simp only [hbu, ↓reduceIte, opt_bind_some] at hr ⊢; exact hbody .u8 hr
    | _ =>
      simp only [hbu, Bool.false_eq_true, ↓reduceIte] at hr ⊢
      rw [opt_bind_eq_some] at hr; obtain ⟨k, hk, hr⟩ := hr
      rw [hk, opt_bind_some]; exact hbody k hr
  | flt fk =>
    simp only [hu] at hr ⊢
    rw [opt_bind_eq_some] at hr; obtain ⟨ik, hik, hr⟩ := hr
    rw [opt_bind_eq_some] at hr; obtain ⟨blk, hb, hr⟩ := hr
    rw [opt_guard_bind_eq_some] at hr; obtain ⟨hal, hr⟩ := hr
    rw [opt_bind_eq_some] at hr; obtain ⟨bs, hrb', hr⟩ := hr
    rw [opt_bind_eq_some] at hr; obtain ⟨bv, hd, hr⟩ := hr; cases hr
    obtain ⟨_, rblk, hrb, hrel⟩ := hsim.blocks_some hb
    obtain ⟨br, hrr, href, _⟩ := hsim.readBytes hrb'
    have hal' : Mem.isAligned rblk off ik.align = true := by rw [hrel.isAligned_eq]; exact hal
    refine ⟨?_, trivial⟩
    rw [hik, opt_bind_some, hrb, opt_bind_some, opt_guard_true hal', opt_bind_some,
      hrr, opt_bind_some, decodeInt_of_ref href hd, opt_bind_some]; rfl
  | _ => simp [hu] at hr

theorem PoolMemSim.writeVal {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms ms' mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {b : BlockId} {off : Int64} {ty : CTy} {v : Val}
    (hvIn : ValIn (· < ms.nextBlock) v)
    (hw : Sem.writeVal ms b off ty v = some ms') :
    N ≤ b ∧
    ∃ mr', Sem.writeVal mr (π b) off ty (mapVal π v) = some mr' ∧
      PoolMemSim N π hidden ms' mr' ∧
      (∀ r, r ≠ π b → mr'.blocks r = mr.blocks r) ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
      (∀ r, r < N → mr'.blocks r = mr.blocks r) ∧
      mr'.nextBlock = mr.nextBlock := by
  have hbyteIn_int : ∀ (k : IntKind) (bv : BitVec k.bits) mb, mb ∈ Mem.encodeInt k bv →
      ByteIn (· < ms.nextBlock) mb := fun k bv mb hm => by
    simp only [Mem.encodeInt, List.mem_map] at hm; obtain ⟨_, _, rfl⟩ := hm; trivial
  have hbyteIn_null : ∀ mb, mb ∈ Mem.encodeNull → ByteIn (· < ms.nextBlock) mb := fun mb hm => by
    simp [Mem.encodeNull] at hm; subst hm; trivial
  have hbyteIn_fn : ∀ s mb, mb ∈ Mem.encodeFnPtr s → ByteIn (· < ms.nextBlock) mb := fun s mb hm => by
    simp only [Mem.encodeFnPtr, List.mem_map] at hm; obtain ⟨i, _, rfl⟩ := hm
    by_cases hi : i < 8 <;> simp [hi, ByteIn]
  have hbyteIn_ptr : ∀ pb poff origin, pb < ms.nextBlock → ∀ mb, mb ∈ Mem.encodePtr pb poff origin →
      ByteIn (· < ms.nextBlock) mb := fun pb poff origin hpb mb hm => by
    simp only [Mem.encodePtr, List.mem_map] at hm; obtain ⟨i, _, rfl⟩ := hm
    by_cases hi : i < 8 <;> simp [hi, ByteIn, hpb]
  unfold Sem.writeVal at hw ⊢
  rw [opt_guard_bind_eq_some] at hw; obtain ⟨hnc, hw⟩ := hw
  rw [opt_bind_eq_some] at hw; obtain ⟨blk, hb, hw⟩ := hw
  obtain ⟨_, rblk, hrb, hrel⟩ := hsim.blocks_some hb
  rw [opt_guard_true hnc, opt_bind_some, hrb, opt_bind_some]
  cases hu : ty.unqual with
  | int _ | enumTy _ _ =>
    simp only [hu] at hw ⊢
    rw [opt_bind_eq_some] at hw; obtain ⟨k, hk, hw⟩ := hw
    rw [opt_guard_bind_eq_some] at hw; obtain ⟨hal, hw⟩ := hw
    rw [opt_bind_eq_some] at hw; obtain ⟨⟨ik, iv⟩, hv, hw⟩ := hw
    have hal' : Mem.isAligned rblk off k.align = true := by rw [hrel.isAligned_eq]; exact hal
    rw [hk, opt_bind_some, opt_guard_true hal', opt_bind_some, valAsInt?_mapVal, hv, opt_bind_some]
    obtain ⟨hge, mr', hwr', hrest⟩ := hsim.writeBytes (hbyteIn_int k _) hw
    rw [encodeInt_mapByte] at hwr'
    exact ⟨hge, mr', hwr', hrest⟩
  | ptr _ =>
    simp only [hu] at hw ⊢
    rw [opt_guard_bind_eq_some] at hw; obtain ⟨hal, hw⟩ := hw
    have hal' : Mem.isAligned rblk off 8 = true := by rw [hrel.isAligned_eq]; exact hal
    rw [opt_guard_true hal', opt_bind_some]
    cases v with
    | null =>
      obtain ⟨hge, mr', hwr', hrest⟩ := hsim.writeBytes hbyteIn_null hw
      exact ⟨hge, mr', hwr', hrest⟩
    | ptr pb poff origin =>
      obtain ⟨hge, mr', hwr', hrest⟩ := hsim.writeBytes (hbyteIn_ptr pb poff origin hvIn) hw
      rw [encodePtr_mapByte] at hwr'
      exact ⟨hge, mr', hwr', hrest⟩
    | int _ bv =>
      by_cases hz : (bv.toNat == 0) = true
      · simp only [hz, ↓reduceIte, mapVal] at hw ⊢
        obtain ⟨hge, mr', hwr', hrest⟩ := hsim.writeBytes hbyteIn_null hw
        exact ⟨hge, mr', hwr', hrest⟩
      · simp [hz] at hw
    | _ => simp at hw
  | fnPtr _ _ _ =>
    simp only [hu] at hw ⊢
    rw [opt_guard_bind_eq_some] at hw; obtain ⟨hal, hw⟩ := hw
    have hal' : Mem.isAligned rblk off 8 = true := by rw [hrel.isAligned_eq]; exact hal
    rw [opt_guard_true hal', opt_bind_some]
    cases v with
    | null =>
      obtain ⟨hge, mr', hwr', hrest⟩ := hsim.writeBytes hbyteIn_null hw
      exact ⟨hge, mr', hwr', hrest⟩
    | fnPtr s =>
      obtain ⟨hge, mr', hwr', hrest⟩ := hsim.writeBytes (hbyteIn_fn s) hw
      rw [encodeFnPtr_mapByte] at hwr'
      exact ⟨hge, mr', hwr', hrest⟩
    | int _ bv =>
      by_cases hz : (bv.toNat == 0) = true
      · simp only [hz, ↓reduceIte, mapVal] at hw ⊢
        obtain ⟨hge, mr', hwr', hrest⟩ := hsim.writeBytes hbyteIn_null hw
        exact ⟨hge, mr', hwr', hrest⟩
      · simp [hz] at hw
    | _ => simp at hw
  | vaList =>
    simp only [hu] at hw ⊢
    cases v with
    | vaList flag =>
      cases flag with
      | false => simp at hw
      | true =>
        have hinR : ∀ mb ∈ List.replicate 24 (MemByte.byte 1), ByteIn (· < ms.nextBlock) mb := by
          intro mb hm; rw [List.mem_replicate] at hm; rw [hm.2]; trivial
        obtain ⟨hge, mr', hwr', hrest⟩ := hsim.writeBytes hinR hw
        simpa [List.map_replicate, mapByte] using ⟨hge, mr', hwr', hrest⟩
    | _ => simp at hw
  | bool =>
    simp only [hu] at hw ⊢
    rw [opt_bind_eq_some] at hw; obtain ⟨⟨ik, iv⟩, hv, hw⟩ := hw
    rw [valAsInt?_mapVal, hv, opt_bind_some]
    obtain ⟨hge, mr', hwr', hrest⟩ := hsim.writeBytes (hbyteIn_int .u8 _) hw
    rw [encodeInt_mapByte] at hwr'
    exact ⟨hge, mr', hwr', hrest⟩
  | bitField base w sh =>
    simp only [hu] at hw ⊢
    have hebf : ∀ raw, encodedBitField ms b off base w sh v = some raw →
        encodedBitField mr (π b) off base w sh (mapVal π v) = some raw := by
      intro raw he
      unfold encodedBitField at he ⊢
      have hbody : ∀ k : IntKind,
          (guard (!base.isConst && decide (sh < 8 ∧ 0 < w ∧ sh + w ≤ k.bits)) >>= fun _ =>
            valAsInt? v >>= fun (_, iv) =>
            ms.readBytes b off ((sh + w + 7) / 8) >>= fun bs =>
            Mem.decodeInt.go 0 0 bs >>= fun oldRaw =>
            pure (replaceFieldBits oldRaw w sh (bitFieldBits base w iv))) = some raw →
          (guard (!base.isConst && decide (sh < 8 ∧ 0 < w ∧ sh + w ≤ k.bits)) >>= fun _ =>
            valAsInt? (mapVal π v) >>= fun (_, iv) =>
            mr.readBytes (π b) off ((sh + w + 7) / 8) >>= fun bs =>
            Mem.decodeInt.go 0 0 bs >>= fun oldRaw =>
            pure (replaceFieldBits oldRaw w sh (bitFieldBits base w iv))) = some raw := by
        intro k hb'
        rw [opt_guard_bind_eq_some] at hb'; obtain ⟨hg, hb'⟩ := hb'
        rw [opt_bind_eq_some] at hb'; obtain ⟨⟨ik, iv⟩, hv, hb'⟩ := hb'
        rw [opt_bind_eq_some] at hb'; obtain ⟨bs, hrb', hb'⟩ := hb'
        rw [opt_bind_eq_some] at hb'; obtain ⟨oldRaw, hd, hb'⟩ := hb'
        obtain ⟨br, hrr, href, _⟩ := hsim.readBytes hrb'
        simp only [guard, hg, ↓reduceIte, opt_bind_some, valAsInt?_mapVal, hv, hrr,
          decodeInt_go_of_ref href hd]
        exact hb'
      cases hbu : base.unqual with
      | bool => simp only [hbu, ↓reduceIte, opt_bind_some] at he ⊢; exact hbody .u8 he
      | _ =>
        simp only [hbu, Bool.false_eq_true, ↓reduceIte] at he ⊢
        rw [opt_bind_eq_some] at he; obtain ⟨k, hk, he⟩ := he
        rw [hk, opt_bind_some]; exact hbody k he
    rw [opt_bind_eq_some] at hw; obtain ⟨raw, he, hw⟩ := hw
    rw [hebf raw he, opt_bind_some]
    have hinBf : ∀ mb ∈ (List.range ((sh + w + 7) / 8)).map (fun i => MemByte.byte (UInt8.ofNat (raw >>> (8 * i)))),
        ByteIn (· < ms.nextBlock) mb := by
      intro mb hm; simp only [List.mem_map] at hm; obtain ⟨_, _, rfl⟩ := hm; trivial
    obtain ⟨hge, mr', hwr', hrest⟩ := hsim.writeBytes hinBf hw
    have hmb : ((List.range ((sh + w + 7) / 8)).map fun i =>
        MemByte.byte (UInt8.ofNat (raw >>> (8 * i)))).map (mapByte π) =
        (List.range ((sh + w + 7) / 8)).map fun i =>
          MemByte.byte (UInt8.ofNat (raw >>> (8 * i))) := by
      simp [List.map_map, Function.comp_def, mapByte]
    rw [hmb] at hwr'
    exact ⟨hge, mr', hwr', hrest⟩
  | flt fk =>
    simp only [hu] at hw ⊢
    rw [opt_bind_eq_some] at hw; obtain ⟨ik, hik, hw⟩ := hw
    rw [opt_guard_bind_eq_some] at hw; obtain ⟨hal, hw⟩ := hw
    rw [opt_bind_eq_some] at hw; obtain ⟨⟨_, iv⟩, hv, hw⟩ := hw
    have hal' : Mem.isAligned rblk off ik.align = true := by rw [hrel.isAligned_eq]; exact hal
    rw [hik, opt_bind_some, opt_guard_true hal', opt_bind_some, valAsInt?_mapVal, hv, opt_bind_some]
    obtain ⟨hge, mr', hwr', hrest⟩ := hsim.writeBytes (hbyteIn_int ik _) hw
    rw [encodeInt_mapByte] at hwr'
    exact ⟨hge, mr', hwr', hrest⟩
  | _ => simp [hu] at hw

theorem PoolMemSim.evalPtrAdd {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {cfg : PointerConfig} {tags : TypeEnv}
    {p res : Val} {el : CTy} {idx : Int}
    (hpIn : ValIn (· < ms.nextBlock) p)
    (h : Sem.evalPtrAdd cfg tags ms p el idx = some res) :
    Sem.evalPtrAdd cfg tags mr (mapVal π p) el idx = some (mapVal π res) ∧
    ValIn (· < ms.nextBlock) res := by
  unfold Sem.evalPtrAdd at h ⊢
  by_cases hz : (idx == 0 && cfg.allowAddZeroAny) = true
  · simp only [hz, ↓reduceIte] at h ⊢
    cases p <;> simp only [mapVal, Option.some.injEq] at h ⊢ <;> (try cases h) <;> exact ⟨rfl, hpIn⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases p with
    | ptr b off =>
      rw [opt_bind_eq_some] at h; obtain ⟨blk, hb, h⟩ := h
      rw [opt_guard_bind_eq_some] at h; obtain ⟨hg, h⟩ := h; cases h
      obtain ⟨_, rblk, hrb, hrel⟩ := hsim.blocks_some hb
      simp only [mapVal]; rw [hrb, opt_bind_some, opt_guard_bind_eq_some]
      rw [hrel.size_eq]; exact ⟨⟨hg, rfl⟩, hpIn⟩
    | _ => cases h

theorem PoolMemSim.evalSubscript {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {cfg : PointerConfig} {tags : TypeEnv}
    {p res : Val} {el : CTy} {idx : Int} {bound : SubscriptBound} {address : Bool}
    (hpIn : ValIn (· < ms.nextBlock) p)
    (h : Sem.evalSubscript cfg tags ms p el idx bound address = some res) :
    Sem.evalSubscript cfg tags mr (mapVal π p) el idx bound address = some (mapVal π res) ∧
      ValIn (· < ms.nextBlock) res := by
  cases bound with
  | allocation => exact hsim.evalPtrAdd hpIn h
  | unknown => cases h
  | elements n =>
    simp only [Sem.evalSubscript] at h ⊢
    split at h
    next ok => simp only [ok, ↓reduceIte]; exact hsim.evalPtrAdd hpIn h
    next => cases h

theorem PoolMemSim.evalPtrDiff {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {cfg : PointerConfig} {tags : TypeEnv}
    {p q res : Val} {el : CTy}
    (h : Sem.evalPtrDiff cfg tags ms p q el = some res) :
    Sem.evalPtrDiff cfg tags mr (mapVal π p) (mapVal π q) el = some (mapVal π res) ∧
    ValIn (· < ms.nextBlock) res := by
  unfold Sem.evalPtrDiff at h ⊢
  cases p with
  | null =>
    cases q with
    | null =>
      simp only [mapVal] at h ⊢
      by_cases ha : cfg.allowNullDiffNull = true
      · simp only [ha, ↓reduceIte, Option.some.injEq] at h ⊢; subst h; exact ⟨rfl, trivial⟩
      · simp [ha] at h
    | _ => cases h
  | ptr b1 o1 =>
    cases q with
    | ptr b2 o2 =>
      rw [opt_guard_bind_eq_some] at h; obtain ⟨h12, h⟩ := h
      rw [opt_bind_eq_some] at h; obtain ⟨blk, hb, h⟩ := h
      rw [opt_guard_bind_eq_some] at h; obtain ⟨hg1, h⟩ := h
      rw [opt_guard_bind_eq_some] at h; obtain ⟨hg2, h⟩ := h
      have hmv : mapVal π res = res ∧ ValIn (· < ms.nextBlock) res := by
        unfold ofIntExact at h
        split at h
        · split at h
          · cases h; exact ⟨rfl, trivial⟩
          · cases h
        · cases h; exact ⟨rfl, trivial⟩
      obtain ⟨_, rblk, hrb, hrel⟩ := hsim.blocks_some hb
      rw [hmv.1]; simp only [mapVal, BlockPerm.beq_eq]
      rw [opt_guard_true h12, opt_bind_some, hrb, opt_bind_some, opt_guard_bind_eq_some]
      refine ⟨⟨by rw [hrel.size_eq]; exact hg1, ?_⟩, hmv.2⟩
      rw [opt_guard_bind_eq_some]; exact ⟨hg2, h⟩
    | _ => cases h
  | _ => cases h

theorem PoolMemSim.evalPtrCmp {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {op : BinOp} {p q res : Val}
    (h : Sem.evalPtrCmp ms op p q = some res) :
    Sem.evalPtrCmp mr op (mapVal π p) (mapVal π q) = some (mapVal π res) ∧
    ValIn (· < ms.nextBlock) res := by
  unfold Sem.evalPtrCmp at h ⊢
  cases op with
  | eq | ne =>
    have hmv : mapVal π res = res ∧ ValIn (· < ms.nextBlock) res := by
      simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact ⟨rfl, trivial⟩
    rw [hmv.1]
    refine ⟨?_, hmv.2⟩
    cases p <;> cases q <;> simp [mapVal, BlockPerm.beq_eq] at h ⊢ <;> exact h
  | lt | le | gt | ge =>
    cases p with
    | ptr b1 o1 =>
      cases q with
      | ptr b2 o2 =>
        rw [opt_guard_bind_eq_some] at h; obtain ⟨h12, h⟩ := h
        rw [opt_bind_eq_some] at h; obtain ⟨blk, hb, h⟩ := h
        rw [opt_guard_bind_eq_some] at h; obtain ⟨hg, h⟩ := h; cases h
        obtain ⟨_, rblk, hrb, hrel⟩ := hsim.blocks_some hb
        have h12' : (π b1 == π b2) = true := by rw [BlockPerm.beq_eq]; exact h12
        simp only [mapVal]
        rw [opt_guard_true h12', opt_bind_some, hrb, opt_bind_some, opt_guard_bind_eq_some]
        exact ⟨⟨by rw [hrel.size_eq]; exact hg, rfl⟩, trivial⟩
      | _ => cases h
    | _ => cases h
  | _ => cases h

theorem evalUnary_valIn {P : BlockId → Prop} {op : UnOp} {v rv : Val} {rt : CTy}
    (h : evalUnary op v = some (rv, rt)) : ValIn P rv := by
  have hof : ∀ k z x, ofIntExact k z = some x → ValIn P x := fun k z x hx => by
    unfold ofIntExact at hx
    split at hx
    · split at hx
      · cases hx; trivial
      · cases hx
    · cases hx; trivial
  cases op with
  | plus | neg =>
    unfold evalUnary at h; rw [opt_bind_eq_some] at h; obtain ⟨_, _, h⟩ := h
    rw [opt_bind_eq_some] at h; obtain ⟨x, hx, h⟩ := h; cases h; exact hof _ _ _ hx
  | bitNot => cases v <;> simp [evalUnary] at h; rcases h with ⟨rfl, rfl⟩; trivial
  | logNot =>
    unfold evalUnary at h; rw [opt_bind_eq_some] at h; obtain ⟨_, _, h⟩ := h; cases h; trivial

theorem evalIntBinary_valIn {P : BlockId → Prop} {op : BinOp} {v1 v2 rv : Val} {rt : CTy}
    (h : evalIntBinary op v1 v2 = some (rv, rt)) : ValIn P rv := by
  have hof : ∀ k z x, ofIntExact k z = some x → ValIn P x := fun k z x hx => by
    unfold ofIntExact at hx
    split at hx
    · split at hx
      · cases hx; trivial
      · cases hx
    · cases hx; trivial
  unfold evalIntBinary at h
  rw [opt_bind_eq_some] at h; obtain ⟨⟨k1, i1⟩, _, h⟩ := h
  rw [opt_bind_eq_some] at h; obtain ⟨⟨k2, i2⟩, _, h⟩ := h
  cases op with
  | shl | shr =>
    rw [opt_guard_bind_eq_some] at h; obtain ⟨_, h⟩ := h
    by_cases hsgn : k1.promote.signed = true
    · simp only [hsgn, ↓reduceIte] at h
      split at h
      · rw [opt_guard_bind_eq_some] at h; obtain ⟨_, h⟩ := h
        rw [opt_bind_eq_some] at h; obtain ⟨xv, hxv, h⟩ := h; cases h; exact hof _ _ _ hxv
      · cases h; trivial
    · simp only [hsgn, Bool.false_eq_true, ↓reduceIte] at h; cases h; trivial
  | eq | ne | lt | le | gt | ge => cases h; trivial
  | add | sub | mul =>
    dsimp only at h; rw [opt_bind_eq_some] at h; obtain ⟨xv, hxv, h⟩ := h; cases h; exact hof _ _ _ hxv
  | div | mod =>
    dsimp only at h; rw [opt_bind_eq_some] at h; obtain ⟨xv, hxv, h⟩ := h; cases h
    generalize hden : (if (k1.usualArith k2).signed = true
        then (BitVec.ofInt (k1.usualArith k2).bits i2).toInt
        else ((BitVec.ofInt (k1.usualArith k2).bits i2).toNat : Int)) = den at hxv
    by_cases h0 : (den == 0) = true
    · simp [h0] at hxv
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hxv
      exact hof _ _ _ hxv
  | bitAnd | bitOr | bitXor =>
    dsimp only at h; rw [opt_bind_eq_some] at h; obtain ⟨_, hx, h⟩ := h; cases hx; cases h; trivial

theorem PoolMemSim.applyBinary {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {cfg : PointerConfig} {tags : TypeEnv}
    {op : BinOp} {v1 v2 rv : Val} {t1 t2 rt : CTy}
    (hv1 : ValIn (· < ms.nextBlock) v1) (hv2 : ValIn (· < ms.nextBlock) v2)
    (h : Sem.applyBinary cfg tags ms op v1 t1 v2 t2 = some (rv, rt)) :
    Sem.applyBinary cfg tags mr op (mapVal π v1) t1 (mapVal π v2) t2 = some (mapVal π rv, rt) ∧
    ValIn (· < ms.nextBlock) rv := by
  revert h
  unfold Sem.applyBinary; dsimp only
  suffices hmain : ∀ c : Bool,
      (if c = true then
        match op with
        | .add =>
          if t1.isPtr then match t1.unqual, valAsInt? v2 with
            | .ptr el, some (_, idx) => (Sem.evalPtrAdd cfg tags ms v1 el idx).map (·, t1.unqual) | _, _ => none
          else match t2.unqual, valAsInt? v1 with
            | .ptr el, some (_, idx) => (Sem.evalPtrAdd cfg tags ms v2 el idx).map (·, t2.unqual) | _, _ => none
        | .sub =>
          if t1.isPtr && t2.isPtr then match t1.unqual with
            | .ptr el => (Sem.evalPtrDiff cfg tags ms v1 v2 el).map (·, .int .i64) | _ => none
          else if t1.isPtr then match t1.unqual, valAsInt? v2 with
            | .ptr el, some (_, idx) => (Sem.evalPtrAdd cfg tags ms v1 el (-idx)).map (·, t1.unqual) | _, _ => none
          else none
        | .eq | .ne | .lt | .le | .gt | .ge => (Sem.evalPtrCmp ms op v1 v2).map (·, .int .i32)
        | _ => none
      else evalIntBinary op v1 v2) = some (rv, rt) →
      (if c = true then
        match op with
        | .add =>
          if t1.isPtr then match t1.unqual, valAsInt? (mapVal π v2) with
            | .ptr el, some (_, idx) => (Sem.evalPtrAdd cfg tags mr (mapVal π v1) el idx).map (·, t1.unqual) | _, _ => none
          else match t2.unqual, valAsInt? (mapVal π v1) with
            | .ptr el, some (_, idx) => (Sem.evalPtrAdd cfg tags mr (mapVal π v2) el idx).map (·, t2.unqual) | _, _ => none
        | .sub =>
          if t1.isPtr && t2.isPtr then match t1.unqual with
            | .ptr el => (Sem.evalPtrDiff cfg tags mr (mapVal π v1) (mapVal π v2) el).map (·, .int .i64) | _ => none
          else if t1.isPtr then match t1.unqual, valAsInt? (mapVal π v2) with
            | .ptr el, some (_, idx) => (Sem.evalPtrAdd cfg tags mr (mapVal π v1) el (-idx)).map (·, t1.unqual) | _, _ => none
          else none
        | .eq | .ne | .lt | .le | .gt | .ge => (Sem.evalPtrCmp mr op (mapVal π v1) (mapVal π v2)).map (·, .int .i32)
        | _ => none
      else evalIntBinary op (mapVal π v1) (mapVal π v2)) = some (mapVal π rv, rt) ∧
      ValIn (· < ms.nextBlock) rv from hmain _
  intro c hc
  cases c with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
    exact ⟨by rw [evalIntBinary_mapVal, hc]; rfl, evalIntBinary_valIn hc⟩
  | true =>
    simp only [↓reduceIte] at hc ⊢
    cases op with
    | add =>
      by_cases ht1 : t1.isPtr = true
      · simp only [ht1, ↓reduceIte] at hc ⊢
        cases hu : t1.unqual <;> simp only [hu] at hc ⊢
        all_goals try cases hc
        rw [valAsInt?_mapVal]
        cases hvi : valAsInt? v2 with
        | none => rw [hvi] at hc; cases hc
        | some pr =>
          simp only [hvi, Option.map_eq_some_iff] at hc ⊢
          obtain ⟨res, hres, hpair⟩ := hc; rcases hpair with ⟨rfl, rfl⟩
          obtain ⟨h1, h2⟩ := hsim.evalPtrAdd hv1 hres
          exact ⟨⟨mapVal π rv, h1, rfl⟩, h2⟩
      · simp only [ht1, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        cases hu : t2.unqual <;> simp only [hu] at hc ⊢
        all_goals try cases hc
        rw [valAsInt?_mapVal]
        cases hvi : valAsInt? v1 with
        | none => rw [hvi] at hc; cases hc
        | some pr =>
          simp only [hvi, Option.map_eq_some_iff] at hc ⊢
          obtain ⟨res, hres, hpair⟩ := hc; rcases hpair with ⟨rfl, rfl⟩
          obtain ⟨h1, h2⟩ := hsim.evalPtrAdd hv2 hres
          exact ⟨⟨mapVal π rv, h1, rfl⟩, h2⟩
    | sub =>
      by_cases ht12 : (t1.isPtr && t2.isPtr) = true
      · simp only [ht12, ↓reduceIte] at hc ⊢
        cases hu : t1.unqual <;> simp only [hu] at hc ⊢
        all_goals try cases hc
        simp only [Option.map_eq_some_iff] at hc ⊢
        obtain ⟨res, hres, hpair⟩ := hc; rcases hpair with ⟨rfl, rfl⟩
        obtain ⟨h1, h2⟩ := hsim.evalPtrDiff hres
        exact ⟨⟨mapVal π rv, h1, rfl⟩, h2⟩
      · simp only [ht12, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        by_cases ht1 : t1.isPtr = true
        · simp only [ht1, ↓reduceIte] at hc ⊢
          cases hu : t1.unqual <;> simp only [hu] at hc ⊢
          all_goals try cases hc
          rw [valAsInt?_mapVal]
          cases hvi : valAsInt? v2 with
          | none => rw [hvi] at hc; cases hc
          | some pr =>
            simp only [hvi, Option.map_eq_some_iff] at hc ⊢
            obtain ⟨res, hres, hpair⟩ := hc; rcases hpair with ⟨rfl, rfl⟩
            obtain ⟨h1, h2⟩ := hsim.evalPtrAdd hv1 hres
            exact ⟨⟨mapVal π rv, h1, rfl⟩, h2⟩
        · simp only [ht1, Bool.false_eq_true, ↓reduceIte] at hc; cases hc
    | eq | ne | lt | le | gt | ge =>
      simp only [Option.map_eq_some_iff] at hc ⊢
      obtain ⟨res, hres, hpair⟩ := hc; rcases hpair with ⟨rfl, rfl⟩
      obtain ⟨h1, h2⟩ := hsim.evalPtrCmp hres
      exact ⟨⟨mapVal π rv, h1, rfl⟩, h2⟩
    | _ => cases hc

theorem PoolMemSim.readPlace {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {tags : TypeEnv} {mods : ModSet} {w : Want}
    {b : BlockId} {off : Int64} {ty : CTy} {res : ExprRes}
    (hbIn : b < ms.nextBlock)
    (h : Sem.readPlace tags ms mods w b off ty = some res) :
    ∃ res_r, Sem.readPlace tags mr (mapModSet π mods) w (π b) off ty = some res_r ∧
      ExprResRef π res res_r ∧ ExprResIn (· < ms.nextBlock) res := by
  unfold Sem.readPlace at h ⊢
  cases w with
  | lval => simp only [Option.some.injEq] at h; subst h; exact ⟨_, rfl, .lval b off ty, hbIn⟩
  | rval =>
    cases hu : ty.unqual with
    | array _ _ =>
      simp only [hu, Option.some.injEq] at h ⊢; subst h; exact ⟨_, rfl, .rval (.ptr b off) ty.decay, hbIn⟩
    | structTy _ | unionTy _ | anonStruct _ | anonUnion _ =>
      simp only [hu] at h ⊢
      rw [opt_guard_bind_eq_some] at h; obtain ⟨hc, h⟩ := h
      rw [conflicts_mapModSet, opt_guard_true hc, opt_bind_some]
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨bs, hbs, rfl⟩ := h
      obtain ⟨br, hrr, href, hinBs⟩ := hsim.readBytes hbs
      exact ⟨.structVal br ty, by rw [hrr]; rfl, .structVal ty href, hinBs⟩
    | _ =>
      simp only [hu] at h ⊢
      rw [opt_guard_bind_eq_some] at h; obtain ⟨hc, h⟩ := h
      rw [conflicts_mapModSet, opt_guard_true hc, opt_bind_some]
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      obtain ⟨hr, hvin⟩ := hsim.readVal hbIn hv
      exact ⟨.rval (mapVal π v) ty.decay, by rw [hr]; rfl, .rval v ty.decay, hvin⟩

theorem PoolMemSim.readSelection {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {tags : TypeEnv} {mods : ModSet} {w : Want}
    {fs fr : List ExprFrame} (frames : FramesRef π fs fr) {b : BlockId} {off : Int64} {ty : CTy}
    {parent : Option PtrOrigin} {field : Option String} {res : ExprRes} (hbIn : b < ms.nextBlock)
    (h : Sem.readSelection tags ms mods w fs b off ty parent field = some res) :
    ∃ res_r, Sem.readSelection tags mr (mapModSet π mods) w fr (π b) off ty parent field = some res_r ∧
      ExprResRef π res res_r ∧ ExprResIn (· < ms.nextBlock) res := by
  unfold Sem.readSelection at h ⊢
  rw [frames.subscriptAddress]
  rw [opt_bind_eq_some] at h
  obtain ⟨origin, ho, h⟩ := h
  have ho' : Sem.selectionOrigin tags mr w (subscriptAddress w fs) (π b) off ty parent field = some origin :=
    selectionOrigin_of_block_sizes (fun _ hb => by
      obtain ⟨_, rb, hr, rel⟩ := hsim.blocks_some hb
      exact ⟨rb, hr, rel.size_eq⟩) ho
  rw [ho', opt_bind_some]
  split at h <;> rename_i hw
  · rw [ite_eq_left hw]; cases h
    exact ⟨_, rfl, .lval b off ty origin, hbIn⟩
  · rw [ite_eq_right hw]
    split at h <;> rename_i ht
    · rw [ite_eq_left ht]; cases h
      exact ⟨_, rfl, .rval (.ptr b off origin) _, hbIn⟩
    · rw [ite_eq_right ht]
      exact hsim.readPlace hbIn h

theorem PoolMemSim.writePlace {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms ms' mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {tags : TypeEnv} {b : BlockId} {off : Int64} {ty : CTy}
    {rv_s rv_r res_s : ExprRes}
    (href : ExprResRef π rv_s rv_r)
    (hrvIn : ExprResIn (· < ms.nextBlock) rv_s)
    (h : Sem.writePlace tags ms b off ty rv_s = some (res_s, ms')) :
    N ≤ b ∧
    ∃ res_r mr', Sem.writePlace tags mr (π b) off ty rv_r = some (res_r, mr') ∧
      ExprResRef π res_s res_r ∧ ExprResIn (· < ms.nextBlock) res_s ∧
      PoolMemSim N π hidden ms' mr' ∧
      (∀ r, r ≠ π b → mr'.blocks r = mr.blocks r) ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
      (∀ r, r < N → mr'.blocks r = mr.blocks r) ∧
      mr'.nextBlock = mr.nextBlock := by
  unfold Sem.writePlace at h ⊢
  cases href with
  | lval _ _ _ => cases h
  | @structVal bs_s bs_r sty hlist =>
    by_cases hlen : (bs_s.length == sizeofTy tags ty) = true
    · have hlen' : (bs_r.length == sizeofTy tags ty) = true := by rw [← hlist.length_eq]; exact hlen
      simp only [hlen, hlen', ↓reduceIte, Option.map_eq_some_iff] at h ⊢
      obtain ⟨m1, hw, hpair⟩ := h; cases hpair
      obtain ⟨hge, mr', hwr', hrest⟩ := hsim.writeBytes_ref hlist hrvIn hw
      exact ⟨hge, .structVal bs_r ty, mr', ⟨mr', hwr', rfl⟩, .structVal ty hlist, hrvIn, hrest⟩
    · simp [hlen] at h
  | rval v rty =>
    have hfinish : ∀ cv, ValIn (· < ms.nextBlock) cv →
        (Sem.writeVal ms b off ty cv >>= fun m' => pure (ExprRes.rval cv ty, m')) = some (res_s, ms') →
        N ≤ b ∧
        ∃ res_r mr', (Sem.writeVal mr (π b) off ty (mapVal π cv) >>= fun m' =>
          pure (ExprRes.rval (mapVal π cv) ty, m')) = some (res_r, mr') ∧
          ExprResRef π res_s res_r ∧ ExprResIn (· < ms.nextBlock) res_s ∧
          PoolMemSim N π hidden ms' mr' ∧
          (∀ r, r ≠ π b → mr'.blocks r = mr.blocks r) ∧
          (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
          (∀ r, r < N → mr'.blocks r = mr.blocks r) ∧
          mr'.nextBlock = mr.nextBlock := by
      intro cv hcv h0
      rw [opt_bind_eq_some] at h0; obtain ⟨m1, hw, h0⟩ := h0; cases h0
      obtain ⟨hge, mr', hwr', hrest⟩ := hsim.writeVal hcv hw
      exact ⟨hge, .rval (mapVal π cv) ty, mr', by rw [hwr', opt_bind_some]; rfl, .rval cv ty, hcv, hrest⟩
    cases hu : ty.unqual with
    | int _ | enumTy _ _ | ptr _ | fnPtr _ _ _ | bool | flt _ =>
      simp only [hu] at h ⊢
      rw [opt_bind_eq_some] at h; obtain ⟨cv, hc, h⟩ := h
      obtain ⟨hge, res_r, mr', hmr', hrest⟩ := hfinish cv (castVal_valIn hrvIn hc) h
      exact ⟨hge, res_r, mr', by rw [hsim.castVal hc, opt_bind_some]; exact hmr', hrest⟩
    | bitField base w _ =>
      simp only [hu] at h ⊢
      rw [opt_bind_eq_some] at h; obtain ⟨cv, hc, h⟩ := h
      have hmv : mapVal π cv = cv ∧ ValIn (· < ms.nextBlock) cv := by
        cases hv : valAsInt? v with
        | none => rw [hv] at hc; cases hc
        | some p =>
          rw [hv] at hc; dsimp only [Option.bind] at hc
          unfold bitFieldVal at hc
          have hbody : ∀ k : IntKind,
              (guard (0 < w ∧ w ≤ k.bits) >>= fun _ =>
                let v' : Int := if k.signed && 2 ^ (w - 1) ≤ bitFieldBits base w p.2
                  then (bitFieldBits base w p.2 : Int) - 2 ^ w else bitFieldBits base w p.2
                pure (ofIntCast (if k.bits ≤ 32 ∧ (w < 32 ∨ k.signed) then .i32 else k) v')) = some cv →
              mapVal π cv = cv ∧ ValIn (· < ms.nextBlock) cv := by
            intro k hb; rw [opt_guard_bind_eq_some] at hb; obtain ⟨_, hb⟩ := hb; cases hb; exact ⟨rfl, trivial⟩
          cases hbu : base.unqual with
          | bool => simp only [hbu, ↓reduceIte, opt_bind_some] at hc; exact hbody .u8 hc
          | _ =>
            simp only [hbu, Bool.false_eq_true, ↓reduceIte] at hc
            rw [opt_bind_eq_some] at hc; obtain ⟨k, _, hc⟩ := hc; exact hbody k hc
      obtain ⟨hge, res_r, mr', hmr', hrest⟩ := hfinish cv hmv.2 h
      refine ⟨hge, res_r, mr', ?_, hrest⟩
      rw [valAsInt?_mapVal, hc, opt_bind_some, ← hmv.1]; exact hmr'
    | _ =>
      simp only [hu] at h ⊢
      exact hfinish v hrvIn h

/-! ## 5. `stepExprPure` and `stepDet` Forward Simulation under `PoolMemSim` -/

private theorem lookup_mem {env : Env} {x : String} {b : BlockId} {ty : CTy}
    (h : env.lookup x = some (b, ty)) : (x, b, ty) ∈ env := by
  induction env with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨k, b', ty'⟩
    simp only [List.lookup] at h
    by_cases hkx : (x == k) = true
    · simp only [hkx, Option.some.injEq, Prod.mk.injEq] at h
      have hx : x = k := beq_iff_eq.mp hkx
      rcases h with ⟨rfl, rfl⟩; subst hx; simp
    · simp only [hkx] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem writeBytes_nextBlock' {m m' : Mem} {b : BlockId} {off : Int64} {bs : List MemByte}
    (hw : m.writeBytes b off bs = some m') : m'.nextBlock = m.nextBlock := by
  unfold Mem.writeBytes at hw
  split at hw
  · cases hw
  · split at hw
    · cases hw; rfl
    · cases hw

private theorem writePlace_nextBlock' {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {rv res : ExprRes} (hw : Sem.writePlace tags m b off ty rv = some (res, m')) :
    m'.nextBlock = m.nextBlock := by
  obtain ⟨bs, hwb⟩ := C99.Proof.writePlace_writeBytes hw
  exact writeBytes_nextBlock' hwb

private theorem writeBytes_live {m m' : Mem} {b : BlockId} {off : Int64} {bs : List MemByte}
    (hw : m.writeBytes b off bs = some m') : (m.blocks b).isSome = true := by
  unfold Mem.writeBytes at hw
  split at hw
  · cases hw
  · next blk hblk => simp [hblk]

private theorem BytesRef.append {π : BlockPerm} {xs1 ys1 xs2 ys2 : List MemByte}
    (h1 : BytesRef π xs1 ys1) (h2 : BytesRef π xs2 ys2) :
    BytesRef π (xs1 ++ xs2) (ys1 ++ ys2) := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact .cons h ih

private theorem BytesRef.take {π : BlockPerm} : ∀ (n : Nat) {xs ys : List MemByte},
    BytesRef π xs ys → BytesRef π (xs.take n) (ys.take n)
  | 0, _, _, _ => .nil
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons h tl => .cons h (BytesRef.take n tl)

private theorem BytesRef.drop {π : BlockPerm} : ∀ (n : Nat) {xs ys : List MemByte},
    BytesRef π xs ys → BytesRef π (xs.drop n) (ys.drop n)
  | 0, _, _, h => h
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons _ tl => BytesRef.drop n tl

private theorem bytesRef_eq_map (π : BlockPerm) {xs ys : List MemByte}
    (h : xs.map (mapByte π) = ys) : BytesRef π xs ys :=
  h ▸ byteRefines_list_map π xs

private theorem spliceBytes_ref {π : BlockPerm} {P : BlockId → Prop}
    {bufs bufr bs br bufs' : List MemByte} {off : Nat}
    (hbuf : BytesRef π bufs bufr) (hbs : BytesRef π bs br)
    (hbufIn : ∀ mb ∈ bufs, ByteIn P mb) (hbsIn : ∀ mb ∈ bs, ByteIn P mb)
    (hsp : Sem.spliceBytes bufs off bs = some bufs') :
    ∃ bufr', Sem.spliceBytes bufr off br = some bufr' ∧
      BytesRef π bufs' bufr' ∧ (∀ mb ∈ bufs', ByteIn P mb) := by
  unfold Sem.spliceBytes at hsp ⊢
  by_cases hle : off + bs.length ≤ bufs.length
  · simp only [hle, ↓reduceIte, Option.some.injEq] at hsp; subst hsp
    have hle' : off + br.length ≤ bufr.length := by rw [← hbs.length_eq, ← hbuf.length_eq]; exact hle
    refine ⟨bufr.take off ++ br ++ bufr.drop (off + br.length), by simp [hle'], ?_, ?_⟩
    · rw [← hbs.length_eq]
      exact ((hbuf.take off).append hbs).append (hbuf.drop (off + bs.length))
    · intro mb hm
      simp only [List.mem_append] at hm
      rcases hm with (h1 | h2) | h3
      · exact hbufIn mb (List.mem_of_mem_take h1)
      · exact hbsIn mb h2
      · exact hbufIn mb (List.mem_of_mem_drop h3)
  · simp [hle] at hsp

private theorem PoolMemSim.encodeResBytes {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop}
    {ms mr : Mem} (hsim : PoolMemSim N π hidden ms mr) {tags : TypeEnv}
    {bufs bufr bufs' : List MemByte} {off : Nat} {ty : CTy} {rv_s rv_r : ExprRes}
    (hbuf : BytesRef π bufs bufr) (hbufIn : ∀ mb ∈ bufs, ByteIn (· < ms.nextBlock) mb)
    (hrv : ExprResRef π rv_s rv_r) (hrvIn : ExprResIn (· < ms.nextBlock) rv_s)
    (he : Sem.encodeResBytes tags ms bufs off ty rv_s = some bufs') :
    ∃ bufr', Sem.encodeResBytes tags mr bufr off ty rv_r = some bufr' ∧
      BytesRef π bufs' bufr' ∧ (∀ mb ∈ bufs', ByteIn (· < ms.nextBlock) mb) := by
  have hbyteIn_int : ∀ (k : IntKind) (bv : BitVec k.bits) mb, mb ∈ Mem.encodeInt k bv →
      ByteIn (· < ms.nextBlock) mb := fun k bv mb hm => by
    simp only [Mem.encodeInt, List.mem_map] at hm; obtain ⟨_, _, rfl⟩ := hm; trivial
  have hbyteIn_null : ∀ mb, mb ∈ Mem.encodeNull → ByteIn (· < ms.nextBlock) mb := fun mb hm => by
    simp [Mem.encodeNull] at hm; subst hm; trivial
  have hbyteIn_fn : ∀ s mb, mb ∈ Mem.encodeFnPtr s → ByteIn (· < ms.nextBlock) mb := fun s mb hm => by
    simp only [Mem.encodeFnPtr, List.mem_map] at hm; obtain ⟨i, _, rfl⟩ := hm
    by_cases hi : i < 8 <;> simp [hi, ByteIn]
  have hbyteIn_ptr : ∀ pb poff origin, pb < ms.nextBlock → ∀ mb, mb ∈ Mem.encodePtr pb poff origin →
      ByteIn (· < ms.nextBlock) mb := fun pb poff origin hpb mb hm => by
    simp only [Mem.encodePtr, List.mem_map] at hm; obtain ⟨i, _, rfl⟩ := hm
    by_cases hi : i < 8 <;> simp [hi, ByteIn, hpb]
  unfold Sem.encodeResBytes at he ⊢
  cases hrv with
  | lval _ _ _ => cases he
  | @structVal bs_s bs_r _ hlist =>
    by_cases hlen : (bs_s.length == sizeofTy tags ty) = true
    · have hlen' : (bs_r.length == sizeofTy tags ty) = true := by rw [← hlist.length_eq]; exact hlen
      simp only [hlen, hlen', ↓reduceIte] at he ⊢
      exact spliceBytes_ref hbuf hlist hbufIn hrvIn he
    · simp [hlen] at he
  | rval v _ =>
    rw [Option.bind_eq_some_iff] at he; obtain ⟨bs, hbs, hsp⟩ := he
    have hfinish : ∀ br, BytesRef π bs br → (∀ mb ∈ bs, ByteIn (· < ms.nextBlock) mb) →
        ∃ bufr', Sem.spliceBytes bufr off br = some bufr' ∧
          BytesRef π bufs' bufr' ∧ (∀ mb ∈ bufs', ByteIn (· < ms.nextBlock) mb) :=
      fun br hbr hin => spliceBytes_ref hbuf hbr hbufIn hin hsp
    cases hu : ty.unqual with
    | int _ | enumTy _ _ =>
      simp only [hu] at hbs ⊢
      rw [opt_bind_eq_some] at hbs; obtain ⟨k, hk, hbs⟩ := hbs
      rw [opt_bind_eq_some] at hbs; obtain ⟨cv, hc, hbs⟩ := hbs
      rw [opt_bind_eq_some] at hbs; obtain ⟨⟨_, iv⟩, hv, hbs⟩ := hbs; cases hbs
      rw [hk, opt_bind_some, hsim.castVal hc, opt_bind_some, valAsInt?_mapVal, hv, opt_bind_some]
      exact hfinish _ (bytesRef_eq_map π (encodeInt_mapByte ..)) (hbyteIn_int k _)
    | ptr _ =>
      simp only [hu] at hbs ⊢
      rw [opt_bind_eq_some] at hbs; obtain ⟨cv, hc, hbs⟩ := hbs
      have hcvIn := castVal_valIn hrvIn hc
      rw [hsim.castVal hc, opt_bind_some]
      cases cv with
      | null => cases hbs; exact hfinish _ (bytesRef_eq_map π (encodeNull_mapByte ..)) hbyteIn_null
      | ptr pb po origin => cases hbs; exact hfinish _ (bytesRef_eq_map π (encodePtr_mapByte ..)) (hbyteIn_ptr pb po origin hcvIn)
      | _ => cases hbs
    | fnPtr _ _ _ =>
      simp only [hu] at hbs ⊢
      rw [opt_bind_eq_some] at hbs; obtain ⟨cv, hc, hbs⟩ := hbs
      rw [hsim.castVal hc, opt_bind_some]
      cases cv with
      | null => cases hbs; exact hfinish _ (bytesRef_eq_map π (encodeNull_mapByte ..)) hbyteIn_null
      | fnPtr s => cases hbs; exact hfinish _ (bytesRef_eq_map π (encodeFnPtr_mapByte ..)) (hbyteIn_fn s)
      | _ => cases hbs
    | bool =>
      simp only [hu] at hbs ⊢
      rw [opt_bind_eq_some] at hbs; obtain ⟨⟨_, iv⟩, hv, hbs⟩ := hbs; cases hbs
      rw [valAsInt?_mapVal, hv, opt_bind_some]
      exact hfinish _ (bytesRef_eq_map π (encodeInt_mapByte ..)) (hbyteIn_int .u8 _)
    | flt k =>
      simp only [hu] at hbs ⊢
      rw [opt_bind_eq_some] at hbs; obtain ⟨ik, hik, hbs⟩ := hbs
      rw [opt_bind_eq_some] at hbs; obtain ⟨⟨_, iv⟩, hv, hbs⟩ := hbs; cases hbs
      rw [hik, opt_bind_some, valAsInt?_mapVal, hv, opt_bind_some]
      exact hfinish _ (bytesRef_eq_map π (encodeInt_mapByte ..)) (hbyteIn_int ik _)
    | vaList =>
      simp only [hu] at hbs ⊢
      cases v with
      | vaList f =>
        cases f <;> simp only [mapVal] at hbs ⊢
        · cases hbs
        · cases hbs
          refine hfinish _ (bytesRef_eq_map π (by simp [mapByte]))
            (fun mb hm => by rw [List.mem_replicate] at hm; rw [hm.2]; trivial)
      | _ => simp at hbs
    | bitField base w sh =>
      simp only [hu] at hbs ⊢
      rw [opt_bind_eq_some] at hbs; obtain ⟨k, hk, hbs⟩ := hbs
      rw [opt_guard_bind_eq_some] at hbs; obtain ⟨hg1, hbs⟩ := hbs
      rw [opt_bind_eq_some] at hbs; obtain ⟨⟨_, iv⟩, hv, hbs⟩ := hbs
      rw [opt_guard_bind_eq_some] at hbs; obtain ⟨hg2, hbs⟩ := hbs
      rw [opt_bind_eq_some] at hbs; obtain ⟨oldRaw, hd, hbs⟩ := hbs; cases hbs
      have hslice : BytesRef π ((bufs.drop off).take ((sh + w + 7) / 8))
          ((bufr.drop off).take ((sh + w + 7) / 8)) := (hbuf.drop off).take _
      rw [hk, opt_bind_some, opt_guard_true hg1, opt_bind_some, valAsInt?_mapVal, hv,
        opt_bind_some, ← hbuf.length_eq, opt_guard_true hg2, opt_bind_some,
        decodeInt_go_of_ref hslice hd, opt_bind_some]
      exact hfinish _ (bytesRef_eq_map π (by simp [List.map_map, Function.comp_def, mapByte]))
        (fun mb hm => by simp only [List.mem_map] at hm; obtain ⟨_, _, rfl⟩ := hm; trivial)
    | _ => simp [hu] at hbs

private theorem stepCompInit_ref {π : BlockPerm} {P : BlockId → Prop}
    {ty : CTy} {bufs bufr : List MemByte} {fss fsr : List ExprFrame}
    {ms mr : Mem} {mods : ModSet}
    {todo : List (Nat × CTy × Sum CExpr (List UInt8))}
    {es' : ExprState} {ms' : Mem} {mods' : ModSet}
    (hbuf : BytesRef π bufs bufr) (hbufIn : ∀ mb ∈ bufs, ByteIn P mb)
    (hfs : FramesRef π fss fsr) (hfsIn : ∀ f ∈ fss, ExprFrameIn P f)
    (h : Sem.stepCompInit ty bufs fss ms mods todo = some (es', ms', mods')) :
    ms' = ms ∧ mods' = mods ∧
    ∃ er', Sem.stepCompInit ty bufr fsr mr (mapModSet π mods) todo = some (er', mr, mapModSet π mods) ∧
      ExprStateRef π es' er' ∧ ExprStateIn P es' := by
  induction todo generalizing bufs bufr with
  | nil =>
    cases h
    exact ⟨rfl, rfl, _, rfl, .ret hfs (.structVal ty hbuf), ⟨hbufIn, hfsIn⟩⟩
  | cons hd tl ih =>
    rcases hd with ⟨off, fty, item⟩
    cases item with
    | inl e =>
      cases h
      refine ⟨rfl, rfl, _, rfl, .eval .rval e (.cons (.compInitF ty off fty tl hbuf) hfs), ?_⟩
      intro f hm; rcases List.mem_cons.mp hm with rfl | hm'
      · exact hbufIn
      · exact hfsIn f hm'
    | inr bs =>
      unfold Sem.stepCompInit at h ⊢
      rw [opt_bind_eq_some] at h; obtain ⟨bufs1, hsp, h⟩ := h
      have hinBs : ∀ mb ∈ bs.map MemByte.byte, ByteIn P mb := by
        intro mb hm; simp only [List.mem_map] at hm; obtain ⟨_, _, rfl⟩ := hm; trivial
      obtain ⟨bufr1, hspr, hbuf1, hbuf1In⟩ := spliceBytes_ref hbuf (byteRefines_list_refl_bytes π bs) hbufIn hinBs hsp
      rw [hspr, opt_bind_some]
      exact ih hbuf1 hbuf1In h

/-- `stepExprPure` lifts under `PoolMemSim`, preserving `ExprStateIn`/`ModSetIn`, leaving
every `hidden` block, every `r < N`, and every block other than at most one modified block `≥ N`
(owned by the stepping thread) unchanged. -/
theorem PoolMemSim.stepExprPure {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop}
    {ms ms' mr : Mem} {prog : Prog} {cfg : PointerConfig}
    (hnoZero : cfg.allowAddZeroAny = false)
    (hsim : PoolMemSim N π hidden ms mr)
    {env : Env} {mods mods' : ModSet} {es es' er : ExprState}
    (henvIn : EnvIn (· < ms.nextBlock) env)
    (hesIn : ExprStateIn (· < ms.nextBlock) es)
    (hmodsIn : ModSetIn (· < ms.nextBlock) mods)
    (href : ExprStateRef π es er)
    (h : Sem.stepExprPure prog cfg env ms mods es = some (es', ms', mods')) :
    ∃ er' mr',
      Sem.stepExprPure prog cfg (mapEnv π env) mr (mapModSet π mods) er =
        some (er', mr', mapModSet π mods') ∧
      ExprStateRef π es' er' ∧
      ms'.nextBlock = ms.nextBlock ∧
      ExprStateIn (· < ms'.nextBlock) es' ∧
      ModSetIn (· < ms'.nextBlock) mods' ∧
      PoolMemSim N π hidden ms' mr' ∧
      (∀ r, (mr'.blocks r ≠ mr.blocks r) → ∃ b, r = π b ∧ N ≤ b ∧ ¬ hidden (π b)) ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
      (∀ r, r < N → mr'.blocks r = mr.blocks r) ∧
      mr'.nextBlock = mr.nextBlock := by
  have hnoop : ∀ {er' : ExprState} {es1 : ExprState} {m1 : ModSet},
      ExprStateRef π es1 er' → ExprStateIn (· < ms.nextBlock) es1 → ModSetIn (· < ms.nextBlock) m1 →
      ExprStateRef π es1 er' ∧
      ms.nextBlock = ms.nextBlock ∧
      ExprStateIn (· < ms.nextBlock) es1 ∧
      ModSetIn (· < ms.nextBlock) m1 ∧
      PoolMemSim N π hidden ms mr ∧
      (∀ r, (mr.blocks r ≠ mr.blocks r) → ∃ b, r = π b ∧ N ≤ b ∧ ¬ hidden (π b)) ∧
      (∀ r, hidden r → mr.blocks r = mr.blocks r) ∧
      (∀ r, r < N → mr.blocks r = mr.blocks r) ∧
      mr.nextBlock = mr.nextBlock :=
    fun hr hin hmi => ⟨hr, rfl, hin, hmi, hsim,
      fun _ hne => absurd rfl hne, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  cases href with
  | eval w e hfs =>
    cases w with
    | lval =>
      cases e with
      | var x =>
        unfold Sem.stepExprPure at h ⊢
        simp only [lookup_mapEnv] at h ⊢
        cases hl : env.lookup x with
        | none => rw [hl] at h; cases h
        | some p =>
          rcases p with ⟨b, ty⟩; rw [hl] at h
          simp only [Option.map_some, Option.some.injEq] at h; cases h
          have hbIn : b < ms.nextBlock := henvIn x b ty (lookup_mem hl)
          exact ⟨_, mr, rfl, hnoop (.ret hfs (.lval b 0 ty)) ⟨hbIn, hesIn⟩ hmodsIn⟩
      | index base idx =>
        cases h
        refine ⟨_, mr, ?_, hnoop (.eval _ _ (.cons (.map _) hfs)) ?_ hmodsIn⟩
        · simp [Sem.stepExprPure, mapExprFrame, subscriptBound_mapEnv]
        · intro f hf; rcases List.mem_cons.mp hf with rfl | tail
          · trivial
          · exact hesIn f tail
      | deref _ | member _ _ | arrow _ _ =>
        cases h
        exact ⟨_, mr, rfl, hnoop (.eval _ _ (.cons (.map _) hfs)) (fun f hm => by rcases List.mem_cons.mp hm with rfl | hm' <;> first | trivial | exact hesIn f hm') hmodsIn⟩
      | paren _ => cases h; exact ⟨_, mr, rfl, hnoop (.eval _ _ hfs) hesIn hmodsIn⟩
      | _ => cases h
    | rval =>
      cases e with
      | var x =>
        unfold Sem.stepExprPure at h ⊢
        simp only [lookup_mapEnv] at h ⊢
        cases hl : env.lookup x with
        | none =>
          rw [hl] at h
          cases he : enumConst? prog.tags x with
          | some ev => rw [he] at h; simp only [Option.some.injEq] at h; cases h; exact ⟨_, mr, rfl, hnoop (.ret hfs (.rval _ _)) ⟨trivial, hesIn⟩ hmodsIn⟩
          | none =>
            rw [he] at h
            cases hp : prog.fnProtos x with
            | none => rw [hp] at h; cases h
            | some sig => rw [hp] at h; simp only [Option.map_some, Option.some.injEq] at h; cases h; exact ⟨_, mr, rfl, hnoop (.ret hfs (.rval _ _)) ⟨trivial, hesIn⟩ hmodsIn⟩
        | some p =>
          rcases p with ⟨b, ty⟩; rw [hl] at h
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨res, hr, hpair⟩ := h; cases hpair
          have hbIn : b < ms.nextBlock := henvIn x b ty (lookup_mem hl)
          obtain ⟨res_r, hrr, hresRef, hresIn⟩ := hsim.readPlace hbIn hr
          exact ⟨_, mr, by simp [hrr], hnoop (.ret hfs hresRef) ⟨hresIn, hesIn⟩ hmodsIn⟩
      | lit _ _ => cases h; exact ⟨_, mr, rfl, hnoop (.ret hfs (.rval _ _)) ⟨trivial, hesIn⟩ hmodsIn⟩
      | sizeOfTy _ => cases h; exact ⟨_, mr, rfl, hnoop (.ret hfs (.rval _ _)) ⟨trivial, hesIn⟩ hmodsIn⟩
      | sizeOfExpr e1 =>
        unfold Sem.stepExprPure at h ⊢
        simp only [exprType?_mapEnv] at h ⊢
        cases ht : exprType? prog.tags env prog.fnProtos e1 with
        | none => rw [ht] at h; cases h
        | some ty => rw [ht] at h; simp only [Option.map_some, Option.some.injEq] at h; cases h; exact ⟨_, mr, rfl, hnoop (.ret hfs (.rval _ _)) ⟨trivial, hesIn⟩ hmodsIn⟩
      | offsetOf ty path =>
        unfold Sem.stepExprPure at h ⊢; dsimp only at h ⊢
        cases hm : memberPath? prog.tags ty path with
        | none => rw [hm] at h; cases h
        | some p =>
          rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; cases h
          exact ⟨_, mr, rfl, hnoop (.ret hfs (.rval _ _)) ⟨trivial, hesIn⟩ hmodsIn⟩
      | vaStart ap =>
        unfold Sem.stepExprPure at h ⊢
        rw [opt_bind_eq_some] at h; obtain ⟨⟨b, ty⟩, hl, h⟩ := h
        rw [opt_guard_bind_eq_some] at h; obtain ⟨hva, h⟩ := h
        rw [opt_bind_eq_some] at h; obtain ⟨m1, hw, h⟩ := h; cases h
        have hinR : ∀ mb ∈ List.replicate (sizeofTy prog.tags .vaList) (MemByte.byte 1), ByteIn (· < ms.nextBlock) mb := by
          intro mb hm; rw [List.mem_replicate] at hm; rw [hm.2]; trivial
        obtain ⟨hge, mr', hwr', hsim', hne, hhid, hltN, hnxt⟩ := hsim.writeBytes hinR hw
        have hnh : ¬ hidden (π b) := fun hh => by
          have hb_live := writeBytes_live hw
          rw [hsim.hidden_none b hh] at hb_live; simp at hb_live
        have hmsNxt : ms'.nextBlock = ms.nextBlock := writeBytes_nextBlock' hw
        simp only [List.map_replicate, mapByte] at hwr'
        refine ⟨_, mr', ?_, .ret hfs (.rval .void .void), hmsNxt, ⟨trivial, hmsNxt ▸ hesIn⟩, hmsNxt ▸ hmodsIn,
          hsim', fun r hdiff => ⟨b, Classical.byContradiction (fun hne' => hdiff (hne r hne')), hge, hnh⟩,
          hhid, hltN, hnxt⟩
        dsimp only
        rw [lookup_mapEnv, hl, Option.map_some, opt_bind_some, opt_guard_true hva, opt_bind_some, hwr', opt_bind_some]; rfl
      | vaEnd ap =>
        unfold Sem.stepExprPure at h ⊢
        rw [opt_bind_eq_some] at h; obtain ⟨⟨b, ty⟩, hl, h⟩ := h
        rw [opt_guard_bind_eq_some] at h; obtain ⟨hva, h⟩ := h
        rw [opt_bind_eq_some] at h; obtain ⟨m1, hw, h⟩ := h; cases h
        have hinR : ∀ mb ∈ List.replicate (sizeofTy prog.tags .vaList) MemByte.undef, ByteIn (· < ms.nextBlock) mb := by
          intro mb hm; rw [List.mem_replicate] at hm; rw [hm.2]; trivial
        obtain ⟨hge, mr', hwr', hsim', hne, hhid, hltN, hnxt⟩ := hsim.writeBytes hinR hw
        have hnh : ¬ hidden (π b) := fun hh => by
          have hb_live := writeBytes_live hw
          rw [hsim.hidden_none b hh] at hb_live; simp at hb_live
        have hmsNxt : ms'.nextBlock = ms.nextBlock := writeBytes_nextBlock' hw
        simp only [List.map_replicate, mapByte] at hwr'
        refine ⟨_, mr', ?_, .ret hfs (.rval .void .void), hmsNxt, ⟨trivial, hmsNxt ▸ hesIn⟩, hmsNxt ▸ hmodsIn,
          hsim', fun r hdiff => ⟨b, Classical.byContradiction (fun hne' => hdiff (hne r hne')), hge, hnh⟩,
          hhid, hltN, hnxt⟩
        dsimp only
        rw [lookup_mapEnv, hl, Option.map_some, opt_bind_some, opt_guard_true hva, opt_bind_some, hwr', opt_bind_some]; rfl
      | compoundLit ty iv =>
        unfold Sem.stepExprPure at h ⊢
        cases hu : ty.unqual with
        | structTy _ | unionTy _ | anonStruct _ | anonUnion _ | array _ _ =>
          simp only [hu] at h ⊢
          rw [opt_bind_eq_some] at h; obtain ⟨todo, hfl, hsc⟩ := h
          have hbufRef : BytesRef π (List.replicate (sizeofTy prog.tags ty) (.byte 0))
              (List.replicate (sizeofTy prog.tags ty) (.byte 0)) :=
            bytesRef_eq_map π (by simp [mapByte])
          have hbufIn : ∀ mb ∈ List.replicate (sizeofTy prog.tags ty) (MemByte.byte 0), ByteIn (· < ms.nextBlock) mb := by
            intro mb hm; rw [List.mem_replicate] at hm; rw [hm.2]; trivial
          obtain ⟨rfl, rfl, er', hsc', href', hesIn'⟩ := stepCompInit_ref hbufRef hbufIn hfs hesIn hsc
          rw [hfl, opt_bind_some]
          exact ⟨er', mr, hsc', hnoop href' hesIn' hmodsIn⟩
        | _ =>
          simp only [hu] at h ⊢
          cases iv with
          | expr e =>
            cases h
            exact ⟨_, mr, rfl, hnoop (.eval _ _ (.cons (.map (.castF ty)) hfs))
              (fun f hm => by rcases List.mem_cons.mp hm with rfl | hm' <;> first | trivial | exact hesIn f hm') hmodsIn⟩
          | list xs =>
            cases xs with
            | nil =>
              cases h
              exact ⟨_, mr, rfl, hnoop (.eval _ _ (.cons (.map (.castF ty)) hfs))
                (fun f hm => by rcases List.mem_cons.mp hm with rfl | hm' <;> first | trivial | exact hesIn f hm') hmodsIn⟩
            | cons x xs' =>
              cases x <;> cases xs' <;> try (cases h; done)
              cases h
              exact ⟨_, mr, rfl, hnoop (.eval _ _ (.cons (.map (.castF ty)) hfs))
                (fun f hm => by rcases List.mem_cons.mp hm with rfl | hm' <;> first | trivial | exact hesIn f hm') hmodsIn⟩
          | _ => cases h
      | paren _ => cases h; exact ⟨_, mr, rfl, hnoop (.eval _ _ hfs) hesIn hmodsIn⟩
      | index base idx =>
        cases h
        refine ⟨_, mr, ?_, hnoop (.eval _ _ (.cons (.map _) hfs)) ?_ hmodsIn⟩
        · simp [Sem.stepExprPure, mapExprFrame, subscriptBound_mapEnv]
        · intro f hf; rcases List.mem_cons.mp hf with rfl | tail
          · trivial
          · exact hesIn f tail
      | unary _ _ | binary _ _ _ | logAnd _ _ | logOr _ _ | cond _ _ _ | comma _ _
      | cast _ _ | deref _ | addrOf _ | member _ _ | arrow _ _
      | assign _ _ _ | incDec _ _ | call _ _ =>
        cases h; exact ⟨_, mr, rfl, hnoop (.eval _ _ (.cons (.map _) hfs)) (fun f hm => by rcases List.mem_cons.mp hm with rfl | hm' <;> first | trivial | exact hesIn f hm') hmodsIn⟩
      | _ => cases h
  | ret hfs hrv =>
    cases hfs with
    | nil => cases hrv <;> unfold Sem.stepExprPure at h <;> cases h
    | @cons f fr rest restr hf hrest =>
      have hrestIn : ∀ g ∈ rest, ExprFrameIn (· < ms.nextBlock) g := fun g hm => hesIn.2 g (by simp [hm])
      have hfIn : ExprFrameIn (· < ms.nextBlock) f := hesIn.2 f (by simp)
      cases f with
      | unaryF op =>
        cases hf; cases hrv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        simp only [mapExprFrame, Option.map_eq_some_iff] at h ⊢
        obtain ⟨⟨rv', rt'⟩, he, hpair⟩ := h; cases hpair
        exact ⟨_, mr, ⟨(mapVal π rv', rt'), by rw [evalUnary_mapVal, he]; rfl, rfl⟩,
          hnoop (.ret hrest (.rval rv' rt')) ⟨evalUnary_valIn he, hrestIn⟩ hmodsIn⟩
      | binLhsF op r =>
        cases hf; cases hrv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        cases h
        exact ⟨_, mr, rfl, hnoop (.eval .rval r (.cons (.map _) hrest)) (fun g hm => by rcases List.mem_cons.mp hm with rfl | hm' <;> first | exact hesIn.1 | exact hrestIn g hm') hmodsIn⟩
      | binRhsF op v1 t1 =>
        cases hf; cases hrv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        simp only [mapExprFrame, Option.map_eq_some_iff] at h ⊢
        obtain ⟨⟨rv', rt'⟩, hb, hpair⟩ := h; cases hpair
        obtain ⟨hb', hvin⟩ := hsim.applyBinary hfIn hesIn.1 hb
        exact ⟨_, mr, ⟨(mapVal π rv', rt'), hb', rfl⟩, hnoop (.ret hrest (.rval rv' rt')) ⟨hvin, hrestIn⟩ hmodsIn⟩
      | logAndF r =>
        cases hf; cases hrv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        simp only [mapExprFrame, isTruthy_mapVal] at h ⊢
        rw [opt_bind_eq_some] at h; obtain ⟨b, ht, h⟩ := h
        rw [ht, opt_bind_some]; cases b <;> cases h
        · exact ⟨_, mr, rfl, hnoop (.ret hrest (.rval (.int .i32 0) (.int .i32))) ⟨trivial, hrestIn⟩ hmodsIn⟩
        · exact ⟨_, mr, rfl, hnoop (.eval .rval r (.cons (.map _) hrest)) (fun g hm => by rcases List.mem_cons.mp hm with rfl | hm' <;> first | trivial | exact hrestIn g hm') (fun e hm => by cases hm)⟩
      | logAndEndF =>
        cases hf; cases hrv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        simp only [mapExprFrame, isTruthy_mapVal] at h ⊢
        rw [opt_bind_eq_some] at h; obtain ⟨b, ht, h⟩ := h
        rw [ht, opt_bind_some]; cases b <;> cases h
        · exact ⟨_, mr, rfl, hnoop (.ret hrest (.rval (.int .i32 0) (.int .i32))) ⟨trivial, hrestIn⟩ hmodsIn⟩
        · exact ⟨_, mr, rfl, hnoop (.ret hrest (.rval (.int .i32 1) (.int .i32))) ⟨trivial, hrestIn⟩ hmodsIn⟩
      | logOrF r =>
        cases hf; cases hrv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        simp only [mapExprFrame, isTruthy_mapVal] at h ⊢
        rw [opt_bind_eq_some] at h; obtain ⟨b, ht, h⟩ := h
        rw [ht, opt_bind_some]; cases b <;> cases h
        · exact ⟨_, mr, rfl, hnoop (.eval .rval r (.cons (.map _) hrest)) (fun g hm => by rcases List.mem_cons.mp hm with rfl | hm' <;> first | trivial | exact hrestIn g hm') (fun e hm => by cases hm)⟩
        · exact ⟨_, mr, rfl, hnoop (.ret hrest (.rval (.int .i32 1) (.int .i32))) ⟨trivial, hrestIn⟩ hmodsIn⟩
      | logOrEndF =>
        cases hf; cases hrv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        simp only [mapExprFrame, isTruthy_mapVal] at h ⊢
        rw [opt_bind_eq_some] at h; obtain ⟨b, ht, h⟩ := h
        rw [ht, opt_bind_some]; cases b <;> cases h
        · exact ⟨_, mr, rfl, hnoop (.ret hrest (.rval (.int .i32 0) (.int .i32))) ⟨trivial, hrestIn⟩ hmodsIn⟩
        · exact ⟨_, mr, rfl, hnoop (.ret hrest (.rval (.int .i32 1) (.int .i32))) ⟨trivial, hrestIn⟩ hmodsIn⟩
      | condF t f_ =>
        cases hf; cases hrv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        simp only [mapExprFrame, isTruthy_mapVal] at h ⊢
        rw [opt_bind_eq_some] at h; obtain ⟨b, ht, h⟩ := h
        rw [ht, opt_bind_some]; cases h
        exact ⟨_, mr, rfl, hnoop (.eval .rval _ hrest) hrestIn (fun e hm => by cases hm)⟩
      | commaF r =>
        cases hf; cases hrv <;> unfold Sem.stepExprPure at h ⊢ <;> cases h <;>
          exact ⟨_, mr, rfl, hnoop (.eval .rval r hrest) hrestIn (fun e hm => by cases hm)⟩
      | castF ty =>
        cases hf; cases hrv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        simp only [mapExprFrame, Option.map_eq_some_iff] at h ⊢
        obtain ⟨cv, hc, hpair⟩ := h; cases hpair
        exact ⟨_, mr, ⟨mapVal π cv, hsim.castVal hc, rfl⟩,
          hnoop (.ret hrest (.rval cv ty)) ⟨castVal_valIn hesIn.1 hc, hrestIn⟩ hmodsIn⟩
      | derefF w =>
        cases hf; cases hrv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        rename_i p pty
        simp only [mapExprFrame] at h ⊢
        cases hu : pty.unqual with
        | ptr el =>
          simp only [hu] at h ⊢
          cases p with
          | ptr pb poff origin =>
            simp only [mapVal] at h ⊢
            rw [opt_bind_eq_some] at h; obtain ⟨res, hr, h⟩ := h; cases h
            obtain ⟨res_r, hrr, hresRef, hresIn⟩ := hsim.readSelection hrest hesIn.1 hr
            exact ⟨_, mr, by rw [hrr, opt_bind_some]; rfl, hnoop (.ret hrest hresRef) ⟨hresIn, hrestIn⟩ hmodsIn⟩
          | _ => simp at h
        | fnPtr rt ps va =>
          simp only [hu] at h ⊢
          cases w with
          | lval => simp at h
          | rval =>
            cases p with
            | fnPtr s => cases h; exact ⟨_, mr, rfl, hnoop (.ret hrest (.rval _ _)) ⟨trivial, hrestIn⟩ hmodsIn⟩
            | _ => simp at h
        | _ => simp [hu] at h
      | addrOfF =>
        cases hf; cases hrv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        cases h
        exact ⟨_, mr, rfl, hnoop (.ret hrest (.rval (.ptr _ _ _) _)) ⟨hesIn.1, hrestIn⟩ hmodsIn⟩
      | indexBaseF w idx bound =>
        cases hf; cases hrv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        cases h
        exact ⟨_, mr, rfl, hnoop (.eval .rval idx (.cons (.map _) hrest))
          (fun g hm => by rcases List.mem_cons.mp hm with rfl | hm' <;> first | exact hesIn.1 | exact hrestIn g hm') hmodsIn⟩
      | indexIdxF w p pty bound =>
        cases hf; cases hrv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        simp only [mapExprFrame, valAsInt?_mapVal] at h ⊢
        cases hu : pty.unqual with
        | ptr el =>
          simp only [hu] at h ⊢
          rw [opt_bind_eq_some] at h; obtain ⟨⟨ik, iv⟩, hv, h⟩ := h
          rw [opt_bind_eq_some] at h; obtain ⟨pv, ha, h⟩ := h
          cases pv with
          | ptr b o origin =>
            rw [opt_bind_eq_some] at h; obtain ⟨res, hr, h⟩ := h; cases h
            obtain ⟨ha', hbIn⟩ := hsim.evalSubscript hfIn ha
            obtain ⟨res_r, hrr, hresRef, hresIn⟩ := hsim.readSelection hrest hbIn hr
            refine ⟨_, mr, ?_, hnoop (.ret hrest hresRef) ⟨hresIn, hrestIn⟩ hmodsIn⟩
            rw [show mapVal π (Val.ptr b o origin) = Val.ptr (π b) o origin from rfl] at ha'
            rw [hv, opt_bind_some]; dsimp only; rw [hrest.subscriptAddress w, ha', opt_bind_some]; dsimp only; rw [hrr, opt_bind_some]; rfl
          | _ => simp at h
        | _ => simp [hu] at h
      | memberF w fld =>
        cases hf; cases hrv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        simp only [mapExprFrame] at h ⊢
        rw [opt_bind_eq_some] at h; obtain ⟨⟨foff, fty⟩, hfl, h⟩ := h
        rw [opt_bind_eq_some] at h; obtain ⟨res, hr, h⟩ := h; cases h
        obtain ⟨res_r, hrr, hresRef, hresIn⟩ := hsim.readSelection hrest hesIn.1 hr
        exact ⟨_, mr, by rw [hfl, opt_bind_some, hrr, opt_bind_some]; rfl, hnoop (.ret hrest hresRef) ⟨hresIn, hrestIn⟩ hmodsIn⟩
      | arrowF w fld =>
        cases hf; cases hrv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        rename_i p pty
        simp only [mapExprFrame] at h ⊢
        cases hu : pty.unqual with
        | ptr sty =>
          simp only [hu] at h ⊢
          cases p with
          | ptr pb poff origin =>
            simp only [mapVal] at h ⊢
            rw [opt_guard_bind_eq_some] at h; obtain ⟨hcover, h⟩ := h
            rw [opt_guard_true hcover, opt_bind_some]
            rw [opt_bind_eq_some] at h; obtain ⟨⟨foff, fty⟩, hfl, h⟩ := h
            rw [opt_bind_eq_some] at h; obtain ⟨res, hr, h⟩ := h; cases h
            obtain ⟨res_r, hrr, hresRef, hresIn⟩ := hsim.readSelection hrest hesIn.1 hr
            exact ⟨_, mr, by rw [hfl, opt_bind_some, hrr, opt_bind_some]; rfl, hnoop (.ret hrest hresRef) ⟨hresIn, hrestIn⟩ hmodsIn⟩
          | _ => simp at h
        | _ => simp [hu] at h
      | assignLhsF op rhs =>
        cases hf; cases hrv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        cases h
        exact ⟨_, mr, rfl, hnoop (.eval .rval rhs (.cons (.map _) hrest))
          (fun g hm => by rcases List.mem_cons.mp hm with rfl | hm' <;> first | exact hesIn.1 | exact hrestIn g hm') hmodsIn⟩
      | assignRhsF op b off lty =>
        cases hf
        unfold Sem.stepExprPure at h ⊢
        simp only [mapExprFrame] at h ⊢
        rw [opt_guard_bind_eq_some] at h; obtain ⟨hc, h⟩ := h
        rw [conflicts_mapModSet, opt_guard_true hc, opt_bind_some]
        cases hop : assignOpToBin? op with
        | none =>
          simp only [hop] at h ⊢
          rw [opt_bind_eq_some] at h; obtain ⟨⟨res, m1⟩, hw, h⟩ := h; cases h
          obtain ⟨hge, res_r, mr', hwr', hresRef, hresIn, hsim', hne, hhid, hltN, hnxt⟩ :=
            hsim.writePlace hrv hesIn.1 hw
          have hmsNxt : m1.nextBlock = ms.nextBlock := writePlace_nextBlock' hw
          have hnh : ¬ hidden (π b) := fun hh => by
            obtain ⟨bs, hwb⟩ := C99.Proof.writePlace_writeBytes hw
            have hb_live := writeBytes_live hwb
            rw [hsim.hidden_none b hh] at hb_live; simp at hb_live
          refine ⟨_, mr', by rw [hwr', opt_bind_some]; rfl, .ret hrest hresRef, hmsNxt,
            ⟨hmsNxt ▸ hresIn, hmsNxt ▸ hrestIn⟩,
            fun e hm => by rcases List.mem_cons.mp hm with rfl | hm' <;> first | exact hmsNxt ▸ hfIn | exact hmsNxt ▸ hmodsIn e hm',
            hsim', fun r hdiff => ⟨b, Classical.byContradiction (fun hne' => hdiff (hne r hne')), hge, hnh⟩,
            hhid, hltN, hnxt⟩
        | some bop =>
          simp only [hop] at h ⊢
          cases hrd : Sem.readVal prog.tags ms b off lty with
          | none => rw [hrd, hnoZero] at h; simp at h
          | some oldV =>
            rw [hrd] at h; dsimp only at h
            obtain ⟨hrd', holdIn⟩ := hsim.readVal hfIn hrd
            rw [hrd']; dsimp only
            cases hrv with
            | rval rv' rty =>
              rw [opt_bind_eq_some] at h; obtain ⟨⟨nv, nt⟩, hab, h⟩ := h; dsimp only at h
              rw [opt_bind_eq_some] at h; obtain ⟨⟨res, m1⟩, hw, h⟩ := h; cases h
              obtain ⟨hab', hnvIn⟩ := hsim.applyBinary holdIn hesIn.1 hab
              obtain ⟨hge, res_r, mr', hwr', hresRef, hresIn, hsim', hne, hhid, hltN, hnxt⟩ :=
                hsim.writePlace (.rval nv lty) hnvIn hw
              have hmsNxt : m1.nextBlock = ms.nextBlock := writePlace_nextBlock' hw
              have hnh : ¬ hidden (π b) := fun hh => by
                obtain ⟨bs, hwb⟩ := C99.Proof.writePlace_writeBytes hw
                have hb_live := writeBytes_live hwb
                rw [hsim.hidden_none b hh] at hb_live; simp at hb_live
              refine ⟨_, mr', ?_, .ret hrest hresRef, hmsNxt, ⟨hmsNxt ▸ hresIn, hmsNxt ▸ hrestIn⟩,
                fun e hm => by rcases List.mem_cons.mp hm with rfl | hm' <;> first | exact hmsNxt ▸ hfIn | exact hmsNxt ▸ hmodsIn e hm',
                hsim', fun r hdiff => ⟨b, Classical.byContradiction (fun hne' => hdiff (hne r hne')), hge, hnh⟩,
                hhid, hltN, hnxt⟩
              dsimp only; rw [hab', opt_bind_some]; dsimp only; rw [hwr', opt_bind_some]; rfl
            | lval _ _ _ | structVal _ _ => simp at h
      | incDecF op =>
        cases hf; cases hrv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        rename_i b off lty origin
        simp only [mapExprFrame] at h ⊢
        rw [opt_guard_bind_eq_some] at h; obtain ⟨hc, h⟩ := h
        rw [conflicts_mapModSet, opt_guard_true hc, opt_bind_some]
        rw [opt_bind_eq_some] at h; obtain ⟨oldV, hrd, h⟩ := h
        rw [opt_bind_eq_some] at h; obtain ⟨⟨nv, nt⟩, hab, h⟩ := h; dsimp only at h
        rw [opt_bind_eq_some] at h; obtain ⟨m1, hw, h⟩ := h; cases h
        obtain ⟨hrd', holdIn⟩ := hsim.readVal hesIn.1 hrd
        cases op <;> (
          dsimp only at hab
          obtain ⟨hab', hnvIn⟩ := hsim.applyBinary holdIn (v2 := .int .i32 _) trivial hab
          change Sem.applyBinary cfg prog.tags mr .add (mapVal π oldV) lty
            (Val.int .i32 _) (.int .i32) = some (mapVal π nv, nt) at hab'
          obtain ⟨hge, mr', hwr', hsim', hne, hhid, hltN, hnxt⟩ := hsim.writeVal hnvIn hw
          have hmsNxt : ms'.nextBlock = ms.nextBlock := C99.Proof.writeVal_nextBlock hw
          have hnh : ¬ hidden (π b) := fun hh => by
            obtain ⟨bs, hwb⟩ := C99.Proof.writeVal_writeBytes hw
            have hb_live := writeBytes_live hwb
            rw [hsim.hidden_none b hh] at hb_live; simp at hb_live
          refine ⟨_, mr', ?_, .ret hrest (.rval _ lty), hmsNxt,
            ⟨hmsNxt ▸ (by first | exact hnvIn | exact holdIn), hmsNxt ▸ hrestIn⟩,
            fun e hm => by rcases List.mem_cons.mp hm with rfl | hm' <;> first | exact hmsNxt ▸ hesIn.1 | exact hmsNxt ▸ hmodsIn e hm',
            hsim', fun r hdiff => ⟨b, Classical.byContradiction (fun hne' => hdiff (hne r hne')), hge, hnh⟩,
            hhid, hltN, hnxt⟩
          dsimp only; rw [hrd', opt_bind_some, hab', opt_bind_some]; dsimp only; rw [hwr', opt_bind_some]; rfl)
      | callFnF args =>
        cases hf; cases hrv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        rename_i v ty
        cases v <;> cases args <;> try (cases h; done)
        cases h
        exact ⟨_, mr, rfl, hnoop (.eval .rval _ (.cons (.map _) hrest))
          (fun g hm => by rcases List.mem_cons.mp hm with rfl | hm' <;> first | (intro _ _ h'; cases h') | exact hrestIn g hm') hmodsIn⟩
      | callArgF sym fnTy done todo =>
        cases hf; cases hrv <;> unfold Sem.stepExprPure at h ⊢ <;> try (cases h; done)
        cases todo with
        | nil => cases h
        | cons arg tl =>
          cases h
          exact ⟨_, mr, by simp [mapExprFrame], hnoop (.eval .rval arg (.cons (.map _) hrest))
            (fun g hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · intro v' t' hmem
                rcases List.mem_append.mp hmem with h1 | h2
                · exact hfIn v' t' h1
                · simp only [List.mem_singleton, Prod.mk.injEq] at h2; exact h2.1 ▸ hesIn.1
              · exact hrestIn g hm')
            hmodsIn⟩
      | compInitF ty buf off fty todo =>
        obtain ⟨bufr, rfl, hbuf⟩ := hf.inv_compInit
        have hstep : ∀ env1 m1 mods1 rv1 buf1 fs1,
            Sem.stepExprPure prog cfg env1 m1 mods1
              (.ret rv1 (.compInitF ty buf1 off fty todo :: fs1)) =
            (Sem.encodeResBytes prog.tags m1 buf1 off fty rv1 >>= fun buf' =>
              stepCompInit ty buf' fs1 m1 mods1 todo) := fun _ _ _ rv1 _ _ => by cases rv1 <;> rfl
        rw [hstep] at h; rw [hstep]
        rw [opt_bind_eq_some] at h; obtain ⟨bufs1, he, hsc⟩ := h
        obtain ⟨bufr1, her, hbuf1, hbuf1In⟩ := hsim.encodeResBytes hbuf hfIn hrv hesIn.1 he
        obtain ⟨rfl, rfl, er', hsc', href', hesIn'⟩ := stepCompInit_ref hbuf1 hbuf1In hrest hrestIn hsc
        rw [her, opt_bind_some]
        exact ⟨er', mr, hsc', hnoop href' hesIn' hmodsIn⟩

/-! ### Continuation Unwinding under `PoolMemSim` -/

theorem PoolMemSim.unwindBreak {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop}
    {ms ms' mr : Mem} {env env' : Env} {blks blks' : List BlockId} {k kr k' : Cont}
    (hsim : PoolMemSim N π hidden ms mr)
    (hge : ∀ b ∈ blks, N ≤ b) (hvis : ∀ b ∈ blks, ¬ hidden (π b))
    (hkGe : ContBlksGe N k) (hkVis : ContBlksVis hidden π k)
    (henvIn : EnvIn (· < ms.nextBlock) env) (hblksIn : ∀ b ∈ blks, b < ms.nextBlock)
    (hkIn : ContIn (· < ms.nextBlock) k)
    (hkRef : ContRef π k kr)
    (h : Sem.unwindBreak ms env blks k = some (env', blks', ms', k')) :
    ∃ mr' kr', Sem.unwindBreak mr (mapEnv π env) (blks.map π) kr =
        some (mapEnv π env', blks'.map π, mr', kr') ∧
      ContRef π k' kr' ∧
      ms'.nextBlock = ms.nextBlock ∧
      (∀ b ∈ blks', N ≤ b) ∧ (∀ b ∈ blks', ¬ hidden (π b)) ∧
      ContBlksGe N k' ∧ ContBlksVis hidden π k' ∧
      EnvIn (· < ms'.nextBlock) env' ∧ (∀ b ∈ blks', b < ms'.nextBlock) ∧
      ContIn (· < ms'.nextBlock) k' ∧
      PoolMemSim N π hidden ms' mr' ∧
      (∀ r, (mr'.blocks r ≠ mr.blocks r) → ∃ b, r = π b ∧ N ≤ b ∧ ¬ hidden (π b)) ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
      (∀ r, r < N → mr'.blocks r = mr.blocks r) ∧
      mr'.nextBlock = mr.nextBlock := by
  induction hkRef generalizing ms mr env blks with
  | stmts _ _ ih => exact ih hsim hge hvis hkGe hkVis henvIn hblksIn hkIn h
  | blockEnd se sb _ ih =>
    obtain ⟨hsim1, hnot1, hhid1, hlt1⟩ := hsim.freeStack hge hvis
    obtain ⟨mr', kr', hu, hkr', hmsNxt, hrest⟩ := ih hsim1 hkGe.1 hkVis.1 hkGe.2 hkVis.2 hkIn.1 hkIn.2.1 hkIn.2.2 h
    refine ⟨mr', kr', hu, hkr', hmsNxt, hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1,
      hrest.2.2.2.2.1, hrest.2.2.2.2.2.1, hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1, ?_,
      fun r hr => (hrest.2.2.2.2.2.2.2.2.2.1 r hr).trans (hhid1 r hr),
      fun r hr => (hrest.2.2.2.2.2.2.2.2.2.2.1 r hr).trans (hlt1 r hr),
      hrest.2.2.2.2.2.2.2.2.2.2.2⟩
    intro r hdiff
    by_cases h1 : mr'.blocks r = (mr.freeStack (blks.map π)).blocks r
    · rw [h1] at hdiff
      have hmem : r ∈ blks.map π := Classical.byContradiction (fun hn => hdiff (hnot1 r hn))
      simp only [List.mem_map] at hmem; obtain ⟨b, hb, rfl⟩ := hmem
      exact ⟨b, rfl, hge b hb, hvis b hb⟩
    · exact hrest.2.2.2.2.2.2.2.2.1 r h1
  | loop _ _ _ _ hrestRef =>
    cases h; exact ⟨mr, _, rfl, hrestRef, rfl, hge, hvis, hkGe, hkVis, henvIn, hblksIn, hkIn, hsim,
      fun _ h => absurd rfl h, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  | switchCont hrestRef =>
    cases h; exact ⟨mr, _, rfl, hrestRef, rfl, hge, hvis, hkGe, hkVis, henvIn, hblksIn, hkIn, hsim,
      fun _ h => absurd rfl h, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  | stop _ | callFrame _ _ _ _ _ _ _ => cases h

theorem PoolMemSim.unwindContinue {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop}
    {ms ms' mr : Mem} {env env' : Env} {blks blks' : List BlockId} {k kr k' : Cont}
    {c? stp? : Option CExpr} {body : CStmt} {isDo : Bool}
    (hsim : PoolMemSim N π hidden ms mr)
    (hge : ∀ b ∈ blks, N ≤ b) (hvis : ∀ b ∈ blks, ¬ hidden (π b))
    (hkGe : ContBlksGe N k) (hkVis : ContBlksVis hidden π k)
    (henvIn : EnvIn (· < ms.nextBlock) env) (hblksIn : ∀ b ∈ blks, b < ms.nextBlock)
    (hkIn : ContIn (· < ms.nextBlock) k)
    (hkRef : ContRef π k kr)
    (h : Sem.unwindContinue ms env blks k = some (c?, stp?, body, isDo, env', blks', ms', k')) :
    ∃ mr' kr', Sem.unwindContinue mr (mapEnv π env) (blks.map π) kr =
        some (c?, stp?, body, isDo, mapEnv π env', blks'.map π, mr', kr') ∧
      ContRef π k' kr' ∧
      ms'.nextBlock = ms.nextBlock ∧
      (∀ b ∈ blks', N ≤ b) ∧ (∀ b ∈ blks', ¬ hidden (π b)) ∧
      ContBlksGe N k' ∧ ContBlksVis hidden π k' ∧
      EnvIn (· < ms'.nextBlock) env' ∧ (∀ b ∈ blks', b < ms'.nextBlock) ∧
      ContIn (· < ms'.nextBlock) k' ∧
      PoolMemSim N π hidden ms' mr' ∧
      (∀ r, (mr'.blocks r ≠ mr.blocks r) → ∃ b, r = π b ∧ N ≤ b ∧ ¬ hidden (π b)) ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
      (∀ r, r < N → mr'.blocks r = mr.blocks r) ∧
      mr'.nextBlock = mr.nextBlock := by
  induction hkRef generalizing ms mr env blks with
  | stmts _ _ ih | switchCont _ ih => exact ih hsim hge hvis hkGe hkVis henvIn hblksIn hkIn h
  | blockEnd se sb _ ih =>
    obtain ⟨hsim1, hnot1, hhid1, hlt1⟩ := hsim.freeStack hge hvis
    obtain ⟨mr', kr', hu, hkr', hmsNxt, hrest⟩ := ih hsim1 hkGe.1 hkVis.1 hkGe.2 hkVis.2 hkIn.1 hkIn.2.1 hkIn.2.2 h
    refine ⟨mr', kr', hu, hkr', hmsNxt, hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1,
      hrest.2.2.2.2.1, hrest.2.2.2.2.2.1, hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1, ?_,
      fun r hr => (hrest.2.2.2.2.2.2.2.2.2.1 r hr).trans (hhid1 r hr),
      fun r hr => (hrest.2.2.2.2.2.2.2.2.2.2.1 r hr).trans (hlt1 r hr),
      hrest.2.2.2.2.2.2.2.2.2.2.2⟩
    intro r hdiff
    by_cases h1 : mr'.blocks r = (mr.freeStack (blks.map π)).blocks r
    · rw [h1] at hdiff
      have hmem : r ∈ blks.map π := Classical.byContradiction (fun hn => hdiff (hnot1 r hn))
      simp only [List.mem_map] at hmem; obtain ⟨b, hb, rfl⟩ := hmem
      exact ⟨b, rfl, hge b hb, hvis b hb⟩
    · exact hrest.2.2.2.2.2.2.2.2.1 r h1
  | loop _ _ _ _ hrestRef =>
    cases h; exact ⟨mr, _, rfl, hrestRef, rfl, hge, hvis, hkGe, hkVis, henvIn, hblksIn, hkIn, hsim,
      fun _ h => absurd rfl h, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  | stop _ | callFrame _ _ _ _ _ _ _ => cases h

mutual
theorem findInStmts_preserves {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {P : BlockId → Prop}
    (lbl : String) (env : Env) (blks : List BlockId) (k : Cont)
    (hge : ∀ b ∈ blks, N ≤ b) (hvis : ∀ b ∈ blks, ¬ hidden (π b))
    (hkGe : ContBlksGe N k) (hkVis : ContBlksVis hidden π k)
    (henvIn : EnvIn P env) (hblksIn : ∀ b ∈ blks, P b) (hkIn : ContIn P k) :
    ∀ (ss : List CStmt) {s' e' b' k'},
    findInStmts lbl env blks k ss = some (s', e', b', k') →
    (∀ b ∈ b', N ≤ b) ∧ (∀ b ∈ b', ¬ hidden (π b)) ∧ ContBlksGe N k' ∧ ContBlksVis hidden π k' ∧
    EnvIn P e' ∧ (∀ b ∈ b', P b) ∧ ContIn P k'
  | [], _, _, _, _, h => by cases h
  | hd :: tl, s', e', b', k', h => by
    have hkGe' : ContBlksGe N (if tl.isEmpty then k else .stmts tl k) := by cases tl <;> exact hkGe
    have hkVis' : ContBlksVis hidden π (if tl.isEmpty then k else .stmts tl k) := by cases tl <;> exact hkVis
    have hkIn' : ContIn P (if tl.isEmpty then k else .stmts tl k) := by cases tl <;> exact hkIn
    change (match findInStmt lbl env blks hd (if tl.isEmpty then k else .stmts tl k) with
      | some res => some res | none => findInStmts lbl env blks k tl) = some (s', e', b', k') at h
    cases hf : findInStmt lbl env blks hd (if tl.isEmpty then k else .stmts tl k) with
    | some res =>
      rw [hf, Option.some.injEq] at h; subst h
      exact findInStmt_preserves lbl env blks (if tl.isEmpty then k else .stmts tl k)
        hge hvis hkGe' hkVis' henvIn hblksIn hkIn' hd hf
    | none =>
      rw [hf] at h
      exact findInStmts_preserves lbl env blks k hge hvis hkGe hkVis henvIn hblksIn hkIn tl h

theorem findInStmt_preserves {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {P : BlockId → Prop}
    (lbl : String) (env : Env) (blks : List BlockId) (k : Cont)
    (hge : ∀ b ∈ blks, N ≤ b) (hvis : ∀ b ∈ blks, ¬ hidden (π b))
    (hkGe : ContBlksGe N k) (hkVis : ContBlksVis hidden π k)
    (henvIn : EnvIn P env) (hblksIn : ∀ b ∈ blks, P b) (hkIn : ContIn P k) :
    ∀ (s : CStmt) {s' e' b' k'},
    findInStmt lbl env blks s k = some (s', e', b', k') →
    (∀ b ∈ b', N ≤ b) ∧ (∀ b ∈ b', ¬ hidden (π b)) ∧ ContBlksGe N k' ∧ ContBlksVis hidden π k' ∧
    EnvIn P e' ∧ (∀ b ∈ b', P b) ∧ ContIn P k'
  | .labelStmt l body, s', e', b', k', h => by
    change (if l == lbl then some (body, env, blks, k) else findInStmt lbl env blks body k) = some _ at h
    by_cases hl : (l == lbl) = true
    · simp only [hl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, rfl, rfl⟩; exact ⟨hge, hvis, hkGe, hkVis, henvIn, hblksIn, hkIn⟩
    · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
      exact findInStmt_preserves lbl env blks k hge hvis hkGe hkVis henvIn hblksIn hkIn body h
  | .block ss, s', e', b', k', h =>
    findInStmts_preserves lbl env [] (.blockEnd env blks k)
      (fun _ hm => by cases hm) (fun _ hm => by cases hm) ⟨hge, hkGe⟩ ⟨hvis, hkVis⟩
      henvIn (fun _ hm => by cases hm) ⟨henvIn, hblksIn, hkIn⟩ ss h
  | .ifStmt c t f?, s', e', b', k', h => by
    rw [findInStmt_ifStmt] at h
    cases hf : findInStmt lbl env blks t k with
    | some res =>
      rw [hf, Option.some.injEq] at h; subst h
      exact findInStmt_preserves lbl env blks k hge hvis hkGe hkVis henvIn hblksIn hkIn t hf
    | none =>
      rw [hf] at h
      cases f? with
      | none => cases h
      | some f => exact findInStmt_preserves lbl env blks k hge hvis hkGe hkVis henvIn hblksIn hkIn f h
  | .whileStmt c body, s', e', b', k', h =>
    findInStmt_preserves lbl env blks (.loop (some c) none body false k) hge hvis hkGe hkVis henvIn hblksIn hkIn body h
  | .doWhileStmt body c, s', e', b', k', h =>
    findInStmt_preserves lbl env blks (.loop (some c) none body true k) hge hvis hkGe hkVis henvIn hblksIn hkIn body h
  | .forStmt _ c? stp? body, s', e', b', k', h =>
    findInStmt_preserves lbl env blks (.loop c? stp? body false k) hge hvis hkGe hkVis henvIn hblksIn hkIn body h
  | .switchStmt _ body, s', e', b', k', h =>
    findInStmt_preserves lbl env blks (.switchCont k) hge hvis hkGe hkVis henvIn hblksIn hkIn body h
  | .caseStmt _ body, s', e', b', k', h =>
    findInStmt_preserves lbl env blks k hge hvis hkGe hkVis henvIn hblksIn hkIn body h
  | .defaultStmt body, s', e', b', k', h =>
    findInStmt_preserves lbl env blks k hge hvis hkGe hkVis henvIn hblksIn hkIn body h
  | .nop, _, _, _, _, h | .expr _, _, _, _, _, h | .decl _, _, _, _, _, h | .decls _, _, _, _, _, h
  | .breakStmt, _, _, _, _, h | .continueStmt, _, _, _, _, h | .returnStmt _, _, _, _, _, h
  | .gotoStmt _, _, _, _, _, h | .fallthrough, _, _, _, _, h | .asmStmt .., _, _, _, _, h => by cases h
end

private theorem findInStmt_labelStmt (lbl l : String) (env : Env) (blks : List BlockId)
    (body : CStmt) (k : Cont) :
    findInStmt lbl env blks (.labelStmt l body) k =
      if l == lbl then some (body, env, blks, k) else findInStmt lbl env blks body k := rfl

mutual
private theorem findInStmts_ref (π : BlockPerm) (lbl : String) (env : Env) (blks : List BlockId)
    {ks kr : Cont} (hkRef : ContRef π ks kr) : ∀ ss : List CStmt,
    match findInStmts lbl env blks ks ss with
    | none => findInStmts lbl (mapEnv π env) (blks.map π) kr ss = none
    | some (s', e', b', ks') =>
        ∃ kr', findInStmts lbl (mapEnv π env) (blks.map π) kr ss =
          some (s', mapEnv π e', b'.map π, kr') ∧ ContRef π ks' kr'
  | [] => rfl
  | hd :: tl => by
    have hk' : ContRef π (if tl.isEmpty then ks else .stmts tl ks)
        (if tl.isEmpty then kr else .stmts tl kr) := by
      cases tl with
      | nil => exact hkRef
      | cons _ _ => exact .stmts _ hkRef
    have hhd := findInStmt_ref π lbl env blks hk' hd
    change match (match findInStmt lbl env blks hd (if tl.isEmpty then ks else .stmts tl ks) with
      | some res => some res
      | none => findInStmts lbl env blks ks tl) with
      | none => (match findInStmt lbl (mapEnv π env) (blks.map π) hd (if tl.isEmpty then kr else .stmts tl kr) with
        | some res => some res
        | none => findInStmts lbl (mapEnv π env) (blks.map π) kr tl) = none
      | some (s', e', b', ks') =>
        ∃ kr', (match findInStmt lbl (mapEnv π env) (blks.map π) hd (if tl.isEmpty then kr else .stmts tl kr) with
          | some res => some res
          | none => findInStmts lbl (mapEnv π env) (blks.map π) kr tl) =
          some (s', mapEnv π e', b'.map π, kr') ∧ ContRef π ks' kr'
    cases hf : findInStmt lbl env blks hd (if tl.isEmpty then ks else .stmts tl ks) with
    | some res =>
      rcases res with ⟨s', e', b', ks'⟩
      rw [hf] at hhd; obtain ⟨kr', h1, h2⟩ := hhd
      rw [h1]; exact ⟨kr', rfl, h2⟩
    | none =>
      rw [hf] at hhd; rw [hhd]
      exact findInStmts_ref π lbl env blks hkRef tl

private theorem findInStmt_ref (π : BlockPerm) (lbl : String) (env : Env) (blks : List BlockId)
    {ks kr : Cont} (hkRef : ContRef π ks kr) : ∀ s : CStmt,
    match findInStmt lbl env blks s ks with
    | none => findInStmt lbl (mapEnv π env) (blks.map π) s kr = none
    | some (s', e', b', ks') =>
        ∃ kr', findInStmt lbl (mapEnv π env) (blks.map π) s kr =
          some (s', mapEnv π e', b'.map π, kr') ∧ ContRef π ks' kr'
  | .labelStmt l body => by
    simp only [findInStmt_labelStmt]
    by_cases h : (l == lbl) = true
    · simp only [h, ↓reduceIte]
      exact ⟨kr, rfl, hkRef⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact findInStmt_ref π lbl env blks hkRef body
  | .block ss => findInStmts_ref π lbl env [] (.blockEnd env blks hkRef) ss
  | .ifStmt _ t f? => by
    have ht := findInStmt_ref π lbl env blks hkRef t
    simp only [findInStmt_ifStmt]
    cases hf : findInStmt lbl env blks t ks with
    | some res =>
      rcases res with ⟨s', e', b', ks'⟩
      rw [hf] at ht; obtain ⟨kr', h1, h2⟩ := ht
      rw [h1]; exact ⟨kr', rfl, h2⟩
    | none =>
      rw [hf] at ht; rw [ht]
      cases f? with
      | none => rfl
      | some f => exact findInStmt_ref π lbl env blks hkRef f
  | .whileStmt c body => findInStmt_ref π lbl env blks (.loop (some c) none body false hkRef) body
  | .doWhileStmt body c => findInStmt_ref π lbl env blks (.loop (some c) none body true hkRef) body
  | .forStmt _ c? stp? body => findInStmt_ref π lbl env blks (.loop c? stp? body false hkRef) body
  | .switchStmt _ body => findInStmt_ref π lbl env blks (.switchCont hkRef) body
  | .caseStmt _ body => findInStmt_ref π lbl env blks hkRef body
  | .defaultStmt body => findInStmt_ref π lbl env blks hkRef body
  | .nop | .expr _ | .decl _ | .decls _ | .breakStmt | .continueStmt
  | .returnStmt _ | .gotoStmt _ | .fallthrough | .asmStmt .. => rfl
end

theorem PoolMemSim.gotoInCont {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop}
    {ms ms' mr : Mem} {lbl : String} {env env' : Env} {blks blks' : List BlockId}
    {k kr k' : Cont} {s' : CStmt}
    (hsim : PoolMemSim N π hidden ms mr)
    (hge : ∀ b ∈ blks, N ≤ b) (hvis : ∀ b ∈ blks, ¬ hidden (π b))
    (hkGe : ContBlksGe N k) (hkVis : ContBlksVis hidden π k)
    (henvIn : EnvIn (· < ms.nextBlock) env) (hblksIn : ∀ b ∈ blks, b < ms.nextBlock)
    (hkIn : ContIn (· < ms.nextBlock) k)
    (hkRef : ContRef π k kr)
    (h : Sem.gotoInCont lbl ms env blks k = some (s', env', blks', ms', k')) :
    ∃ mr' kr', Sem.gotoInCont lbl mr (mapEnv π env) (blks.map π) kr =
        some (s', mapEnv π env', blks'.map π, mr', kr') ∧
      ContRef π k' kr' ∧
      ms'.nextBlock = ms.nextBlock ∧
      (∀ b ∈ blks', N ≤ b) ∧ (∀ b ∈ blks', ¬ hidden (π b)) ∧
      ContBlksGe N k' ∧ ContBlksVis hidden π k' ∧
      EnvIn (· < ms'.nextBlock) env' ∧ (∀ b ∈ blks', b < ms'.nextBlock) ∧
      ContIn (· < ms'.nextBlock) k' ∧
      PoolMemSim N π hidden ms' mr' ∧
      (∀ r, (mr'.blocks r ≠ mr.blocks r) → ∃ b, r = π b ∧ N ≤ b ∧ ¬ hidden (π b)) ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
      (∀ r, r < N → mr'.blocks r = mr.blocks r) ∧
      mr'.nextBlock = mr.nextBlock := by
  induction hkRef generalizing ms mr env blks with
  | stop _ => cases h
  | @stmts ss rest restr hrestRef ih =>
    dsimp only [Sem.gotoInCont] at h ⊢
    have hfr := findInStmts_ref π lbl env blks hrestRef ss
    cases hf : findInStmts lbl env blks rest ss with
    | some res =>
      rw [hf, Option.some.injEq] at h; rcases res with ⟨s1, e1, b1, k1⟩; cases h
      rw [hf] at hfr; obtain ⟨kr1, h1, h2⟩ := hfr
      obtain ⟨h1', h2', h3, h4, h5, h6, h7⟩ :=
        findInStmts_preserves lbl env blks rest hge hvis hkGe hkVis henvIn hblksIn hkIn ss hf
      exact ⟨mr, kr1, by rw [h1], h2, rfl, h1', h2', h3, h4, h5, h6, h7, hsim,
        fun _ h => absurd rfl h, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    | none =>
      rw [hf] at h hfr; rw [hfr]
      exact ih hsim hge hvis hkGe hkVis henvIn hblksIn hkIn h
  | blockEnd se sb _ ih =>
    obtain ⟨hsim1, hnot1, hhid1, hlt1⟩ := hsim.freeStack hge hvis
    obtain ⟨mr', kr', hg, hkr', hmsNxt, hrest⟩ := ih hsim1 hkGe.1 hkVis.1 hkGe.2 hkVis.2 hkIn.1 hkIn.2.1 hkIn.2.2 h
    refine ⟨mr', kr', hg, hkr', hmsNxt, hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1,
      hrest.2.2.2.2.1, hrest.2.2.2.2.2.1, hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1, ?_,
      fun r hr => (hrest.2.2.2.2.2.2.2.2.2.1 r hr).trans (hhid1 r hr),
      fun r hr => (hrest.2.2.2.2.2.2.2.2.2.2.1 r hr).trans (hlt1 r hr),
      hrest.2.2.2.2.2.2.2.2.2.2.2⟩
    intro r hdiff
    by_cases h1 : mr'.blocks r = (mr.freeStack (blks.map π)).blocks r
    · rw [h1] at hdiff
      have hmem : r ∈ blks.map π := Classical.byContradiction (fun hn => hdiff (hnot1 r hn))
      simp only [List.mem_map] at hmem; obtain ⟨b, hb, rfl⟩ := hmem
      exact ⟨b, rfl, hge b hb, hvis b hb⟩
    · exact hrest.2.2.2.2.2.2.2.2.1 r h1
  | @loop c? stp? body isDo rest restr hrestRef ih =>
    dsimp only [Sem.gotoInCont] at h ⊢
    have hfr := findInStmt_ref π lbl env blks (.loop c? stp? body isDo hrestRef) body
    cases hf : findInStmt lbl env blks body (.loop c? stp? body isDo rest) with
    | some res =>
      rw [hf, Option.some.injEq] at h; rcases res with ⟨s1, e1, b1, k1⟩; cases h
      rw [hf] at hfr; obtain ⟨kr1, h1, h2⟩ := hfr
      obtain ⟨h1', h2', h3, h4, h5, h6, h7⟩ :=
        findInStmt_preserves lbl env blks (.loop c? stp? body isDo rest) hge hvis hkGe hkVis henvIn hblksIn hkIn body hf
      exact ⟨mr, kr1, by rw [h1], h2, rfl, h1', h2', h3, h4, h5, h6, h7, hsim,
        fun _ h => absurd rfl h, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    | none =>
      rw [hf] at h hfr; rw [hfr]
      exact ih hsim hge hvis hkGe hkVis henvIn hblksIn hkIn h
  | switchCont _ ih => exact ih hsim hge hvis hkGe hkVis henvIn hblksIn hkIn h
  | @callFrame re rb rt fnBody fss fsr ctx rest restr hfsRef hrestRef =>
    dsimp only [Sem.gotoInCont] at h ⊢
    have hfr := findInStmt_ref π lbl env blks (.callFrame re rb rt fnBody ctx hfsRef hrestRef) fnBody
    cases hf : findInStmt lbl env blks fnBody (.callFrame re rb rt fnBody fss ctx rest) with
    | some res =>
      rw [hf, Option.some.injEq] at h; rcases res with ⟨s1, e1, b1, k1⟩; cases h
      rw [hf] at hfr; obtain ⟨kr1, h1, h2⟩ := hfr
      obtain ⟨h1', h2', h3, h4, h5, h6, h7⟩ :=
        findInStmt_preserves lbl env blks (.callFrame re rb rt fnBody fss ctx rest) hge hvis hkGe hkVis henvIn hblksIn hkIn fnBody hf
      exact ⟨mr, kr1, by rw [h1], h2, rfl, h1', h2', h3, h4, h5, h6, h7, hsim,
        fun _ h => absurd rfl h, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    | none => rw [hf] at h; cases h

theorem PoolMemSim.unwindReturn_none {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop}
    {ms mr : Mem} {blks : List BlockId} {k kr : Cont}
    (hsim : PoolMemSim N π hidden ms mr)
    (hge : ∀ b ∈ blks, N ≤ b) (hvis : ∀ b ∈ blks, ¬ hidden (π b))
    (hkGe : ContBlksGe N k) (hkVis : ContBlksVis hidden π k)
    (hkRef : ContRef π k kr)
    (h : Sem.unwindReturn ms blks k = none) :
    Sem.unwindReturn mr (blks.map π) kr = none := by
  induction hkRef generalizing ms mr blks with
  | stop _ => rfl
  | stmts _ _ ih | loop _ _ _ _ _ ih | switchCont _ ih => exact ih hsim hge hvis hkGe hkVis h
  | blockEnd _ sb _ ih =>
    obtain ⟨hsim1, _⟩ := hsim.freeStack hge hvis
    exact ih hsim1 hkGe.1 hkVis.1 hkGe.2 hkVis.2 h
  | callFrame _ _ _ _ _ _ _ => cases h

theorem PoolMemSim.unwindReturn_some {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop}
    {ms ms' mr : Mem} {blks rb : List BlockId} {k kr rk : Cont} {re : Env} {rt : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx}
    (hsim : PoolMemSim N π hidden ms mr)
    (hge : ∀ b ∈ blks, N ≤ b) (hvis : ∀ b ∈ blks, ¬ hidden (π b))
    (hkGe : ContBlksGe N k) (hkVis : ContBlksVis hidden π k)
    (hkIn : ContIn (· < ms.nextBlock) k)
    (hkRef : ContRef π k kr)
    (h : Sem.unwindReturn ms blks k = some (re, rb, rt, ms', fs, ctx, rk)) :
    ∃ mr' fsr rkr, Sem.unwindReturn mr (blks.map π) kr =
        some (mapEnv π re, rb.map π, rt, mr', fsr, ctx, rkr) ∧
      FramesRef π fs fsr ∧ ContRef π rk rkr ∧
      ms'.nextBlock = ms.nextBlock ∧
      (∀ b ∈ rb, N ≤ b) ∧ (∀ b ∈ rb, ¬ hidden (π b)) ∧
      ContBlksGe N rk ∧ ContBlksVis hidden π rk ∧
      EnvIn (· < ms'.nextBlock) re ∧ (∀ b ∈ rb, b < ms'.nextBlock) ∧
      (∀ f ∈ fs, ExprFrameIn (· < ms'.nextBlock) f) ∧ ContIn (· < ms'.nextBlock) rk ∧
      PoolMemSim N π hidden ms' mr' ∧
      (∀ r, (mr'.blocks r ≠ mr.blocks r) → ∃ b, r = π b ∧ N ≤ b ∧ ¬ hidden (π b)) ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
      (∀ r, r < N → mr'.blocks r = mr.blocks r) ∧
      mr'.nextBlock = mr.nextBlock := by
  induction hkRef generalizing ms mr blks with
  | stop _ => cases h
  | stmts _ _ ih | loop _ _ _ _ _ ih | switchCont _ ih =>
    exact ih hsim hge hvis hkGe hkVis hkIn h
  | blockEnd _ sb _ ih =>
    obtain ⟨hsim1, hnot1, hhid1, hlt1⟩ := hsim.freeStack hge hvis
    obtain ⟨mr', fsr, rkr, hu, hfsr, hrkr, hmsNxt, hrest⟩ := ih hsim1 hkGe.1 hkVis.1 hkGe.2 hkVis.2 hkIn.2.2 h
    refine ⟨mr', fsr, rkr, hu, hfsr, hrkr, hmsNxt, hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1,
      hrest.2.2.2.2.1, hrest.2.2.2.2.2.1, hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1,
      hrest.2.2.2.2.2.2.2.2.1, ?_,
      fun r hr => (hrest.2.2.2.2.2.2.2.2.2.2.1 r hr).trans (hhid1 r hr),
      fun r hr => (hrest.2.2.2.2.2.2.2.2.2.2.2.1 r hr).trans (hlt1 r hr),
      hrest.2.2.2.2.2.2.2.2.2.2.2.2⟩
    intro r hdiff
    by_cases h1 : mr'.blocks r = (mr.freeStack (blks.map π)).blocks r
    · rw [h1] at hdiff
      have hmem : r ∈ blks.map π := Classical.byContradiction (fun hn => hdiff (hnot1 r hn))
      simp only [List.mem_map] at hmem; obtain ⟨b, hb, rfl⟩ := hmem
      exact ⟨b, rfl, hge b hb, hvis b hb⟩
    · exact hrest.2.2.2.2.2.2.2.2.2.1 r h1
  | callFrame _ _ _ _ _ hfsRef hrestRef =>
    cases h
    obtain ⟨hsim1, hnot1, hhid1, hlt1⟩ := hsim.freeStack hge hvis
    refine ⟨mr.freeStack (blks.map π), _, _, rfl, hfsRef, hrestRef, rfl, hkGe.1, hkVis.1, hkGe.2, hkVis.2,
      hkIn.1, hkIn.2.1, hkIn.2.2.1, hkIn.2.2.2, hsim1, ?_, hhid1, hlt1, rfl⟩
    intro r hdiff
    have hmem : r ∈ blks.map π := Classical.byContradiction (fun hn => hdiff (hnot1 r hn))
    simp only [List.mem_map] at hmem; obtain ⟨b, hb, rfl⟩ := hmem
    exact ⟨b, rfl, hge b hb, hvis b hb⟩

/-! ### `stepDet` Forward Simulation under `PoolMemSim` -/

/-- Postcondition of `pool_stepDet_sim`. -/
def PoolStepDetPost (prog : Prog) (cfg : PointerConfig) (N : Nat)
    (π : BlockPerm) (hidden : BlockId → Prop)
    (ctrl_r : Control) (env : Env) (blks : List BlockId) (ms mr : Mem)
    (os_s os_r : OSState) (k kr : Cont) : DetStep → Prop
  | .next ss' =>
      match ss' with
      | .running ctrl' env' blks' ms' os_s' k' =>
          os_s' = os_s ∧ ms'.nextBlock = ms.nextBlock ∧
          (∀ b ∈ blks', N ≤ b) ∧ (∀ b ∈ blks', ¬ hidden (π b)) ∧
          ContBlksGe N k' ∧ ContBlksVis hidden π k' ∧
          ControlIn (· < ms'.nextBlock) ctrl' ∧ EnvIn (· < ms'.nextBlock) env' ∧
          (∀ b ∈ blks', b < ms'.nextBlock) ∧ ContIn (· < ms'.nextBlock) k' ∧
          ∃ ctrl_r' kr' mr',
            stepDet prog cfg (.running ctrl_r (mapEnv π env) (blks.map π) mr os_r kr) =
              some (.next (.running ctrl_r' (mapEnv π env') (blks'.map π) mr' os_r kr')) ∧
            ControlRef π ctrl' ctrl_r' ∧
            ContRef π k' kr' ∧
            PoolMemSim N π hidden ms' mr' ∧
            (∀ r, (mr'.blocks r ≠ mr.blocks r) → ∃ b, r = π b ∧ N ≤ b ∧ ¬ hidden (π b)) ∧
            (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
            (∀ r, r < N → mr'.blocks r = mr.blocks r) ∧
            mr'.nextBlock = mr.nextBlock
      | .returned v ms' os_s' =>
          os_s' = os_s ∧ ms'.nextBlock = ms.nextBlock ∧
          ValIn (· < ms'.nextBlock) v ∧
          ∃ mr',
            stepDet prog cfg (.running ctrl_r (mapEnv π env) (blks.map π) mr os_r kr) =
              some (.next (.returned (mapVal π v) mr' os_r)) ∧
            PoolMemSim N π hidden ms' mr' ∧
            (∀ r, (mr'.blocks r ≠ mr.blocks r) → ∃ b, r = π b ∧ N ≤ b ∧ ¬ hidden (π b)) ∧
            (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
            (∀ r, r < N → mr'.blocks r = mr.blocks r) ∧
            mr'.nextBlock = mr.nextBlock
      | .ub => False
  | .allocStr str fs ctx mods env' blks' ms' os_s' k' =>
      env' = env ∧ blks' = blks ∧ ms' = ms ∧ os_s' = os_s ∧ k' = k ∧
      (∀ f ∈ fs, ExprFrameIn (· < ms.nextBlock) f) ∧ ModSetIn (· < ms.nextBlock) mods ∧
      ∃ fsr, FramesRef π fs fsr ∧
        stepDet prog cfg (.running ctrl_r (mapEnv π env) (blks.map π) mr os_r kr) =
          some (.allocStr str fsr ctx (mapModSet π mods)
            (mapEnv π env) (blks.map π) mr os_r kr)
  | .allocLocal d init_s? rest env' blks' ms' os_s' k' =>
      env' = env ∧ blks' = blks ∧ ms' = ms ∧ os_s' = os_s ∧ k' = k ∧
      (∀ rv, init_s? = some rv → ExprResIn (· < ms.nextBlock) rv) ∧
      ∃ init_r?,
        (match init_s?, init_r? with
          | none, none => True
          | some rs, some rr => ExprResRef π rs rr
          | _, _ => False) ∧
        stepDet prog cfg (.running ctrl_r (mapEnv π env) (blks.map π) mr os_r kr) =
          some (.allocLocal d init_r? rest (mapEnv π env) (blks.map π) mr os_r kr)
  | .callFn sym fnTy argVals fs ctx env' blks' ms' os_s' k' =>
      env' = env ∧ blks' = blks ∧ ms' = ms ∧ os_s' = os_s ∧ k' = k ∧
      (∀ v t, (v, t) ∈ argVals → ValIn (· < ms.nextBlock) v) ∧
      (∀ f ∈ fs, ExprFrameIn (· < ms.nextBlock) f) ∧
      ∃ fsr, FramesRef π fs fsr ∧
        stepDet prog cfg (.running ctrl_r (mapEnv π env) (blks.map π) mr os_r kr) =
          some (.callFn sym fnTy (argVals.map fun (v, ty) => (mapVal π v, ty))
            fsr ctx (mapEnv π env) (blks.map π) mr os_r kr)
  | .readUndefInt .. => False

theorem pool_stepDet_sim {prog : Prog} {cfg : PointerConfig} {N : Nat}
    (hnoZero : cfg.allowAddZeroAny = false) (hnoUndef : cfg.allowUndefUIntRead = false)
    {π : BlockPerm} {hidden : BlockId → Prop}
    {ctrl_s ctrl_r : Control} {env : Env} {blks : List BlockId} {ms mr : Mem}
    {os_s os_r : OSState} {k kr : Cont}
    (hsim : PoolMemSim N π hidden ms mr)
    (hctrl : ControlRef π ctrl_s ctrl_r)
    (hkRef : ContRef π k kr)
    (hge : ∀ b ∈ blks, N ≤ b) (hvis : ∀ b ∈ blks, ¬ hidden (π b))
    (hkGe : ContBlksGe N k) (hkVis : ContBlksVis hidden π k)
    (hctrlIn : ControlIn (· < ms.nextBlock) ctrl_s)
    (henvIn : EnvIn (· < ms.nextBlock) env)
    (hblksIn : ∀ b ∈ blks, b < ms.nextBlock)
    (hkIn : ContIn (· < ms.nextBlock) k)
    {ds : DetStep}
    (hd : stepDet prog cfg (.running ctrl_s env blks ms os_s k) = some ds) :
    PoolStepDetPost prog cfg N π hidden ctrl_r env blks ms mr os_s os_r k kr ds := by
  have hstay : ∀ {ctrl_s' ctrl_r' : Control} {k' kr' : Cont} {blks' : List BlockId},
      stepDet prog cfg (.running ctrl_r (mapEnv π env) (blks.map π) mr os_r kr) =
        some (.next (.running ctrl_r' (mapEnv π env) (blks'.map π) mr os_r kr')) →
      ControlRef π ctrl_s' ctrl_r' →
      ContRef π k' kr' →
      (∀ b ∈ blks', N ≤ b) → (∀ b ∈ blks', ¬ hidden (π b)) →
      ContBlksGe N k' → ContBlksVis hidden π k' →
      ControlIn (· < ms.nextBlock) ctrl_s' → (∀ b ∈ blks', b < ms.nextBlock) →
      ContIn (· < ms.nextBlock) k' →
      PoolStepDetPost prog cfg N π hidden ctrl_r env blks ms mr os_s os_r k kr
        (.next (.running ctrl_s' env blks' ms os_s k')) :=
    fun hsr hcr hkr hge' hvis' hkGe' hkVis' hcIn' hbIn' hkIn' =>
      ⟨rfl, rfl, hge', hvis', hkGe', hkVis', hcIn', henvIn, hbIn', hkIn',
        _, _, mr, hsr, hcr, hkr, hsim, fun _ h => absurd rfl h, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  cases hctrl with
  | expr ctx mods hes =>
    cases hes with
    | eval w e hfs =>
      cases w with
      | lval =>
        unfold stepDet at hd; simp only [Option.map_eq_some_iff] at hd
        obtain ⟨⟨es', ms', mods'⟩, hp, rfl⟩ := hd
        obtain ⟨er', mr', hpr, href', hmsNxt, hesIn', hmodsIn', hsim', hdiff, hhid, hltN, hnxt⟩ :=
          hsim.stepExprPure hnoZero henvIn hctrlIn.1 hctrlIn.2 (.eval .lval e hfs) hp
        refine ⟨rfl, hmsNxt, hge, hvis, hkGe, hkVis, ⟨hesIn', hmodsIn'⟩, hmsNxt ▸ henvIn,
          hmsNxt ▸ hblksIn, hmsNxt ▸ hkIn, _, kr, mr', ?_, .expr ctx mods' href', hkRef, hsim', hdiff, hhid, hltN, hnxt⟩
        unfold stepDet; simp only [Option.map_eq_some_iff]; exact ⟨_, hpr, rfl⟩
      | rval =>
        cases e with
        | strLit str =>
          cases hd; exact ⟨rfl, rfl, rfl, rfl, rfl, hctrlIn.1, hctrlIn.2, _, hfs, rfl⟩
        | _ =>
          unfold stepDet at hd; simp only [Option.map_eq_some_iff] at hd
          obtain ⟨⟨es', ms', mods'⟩, hp, rfl⟩ := hd
          obtain ⟨er', mr', hpr, href', hmsNxt, hesIn', hmodsIn', hsim', hdiff, hhid, hltN, hnxt⟩ :=
            hsim.stepExprPure hnoZero henvIn hctrlIn.1 hctrlIn.2 (.eval .rval _ hfs) hp
          refine ⟨rfl, hmsNxt, hge, hvis, hkGe, hkVis, ⟨hesIn', hmodsIn'⟩, hmsNxt ▸ henvIn,
            hmsNxt ▸ hblksIn, hmsNxt ▸ hkIn, _, kr, mr', ?_, .expr ctx mods' href', hkRef, hsim', hdiff, hhid, hltN, hnxt⟩
          unfold stepDet; simp only [Option.map_eq_some_iff]; exact ⟨_, hpr, rfl⟩
    | ret hfs hrv =>
      cases hfs with
      | nil =>
        cases ctx with
        | discard =>
          cases hrv with
          | rval v _ => cases v <;> (cases hd; exact hstay rfl (.stmt .nop) hkRef hge hvis hkGe hkVis trivial hblksIn hkIn)
          | lval _ _ _ | structVal _ _ => cases hd; exact hstay rfl (.stmt .nop) hkRef hge hvis hkGe hkVis trivial hblksIn hkIn
        | varInit d rest =>
          cases hrv with
          | rval v _ =>
            cases v <;> (cases hd; exact ⟨rfl, rfl, rfl, rfl, rfl,
              fun _ h => by cases h; exact hctrlIn.1.1, some _, .rval _ _, rfl⟩)
          | lval b o ty origin =>
            cases hd; exact ⟨rfl, rfl, rfl, rfl, rfl,
              fun _ h => by cases h; exact hctrlIn.1.1, some _, .lval b o ty origin, rfl⟩
          | structVal ty hl =>
            cases hd; exact ⟨rfl, rfl, rfl, rfl, rfl,
              fun _ h => by cases h; exact hctrlIn.1.1, some _, .structVal ty hl, rfl⟩
        | returnVal =>
          cases hrv with
          | lval _ _ _ => unfold stepDet at hd; simp at hd
          | @structVal bs_s bs_r _ hlist =>
            unfold stepDet at hd
            cases hsu : k.topRetTy.unqual with
            | structTy _ | unionTy _ | anonStruct _ | anonUnion _ =>
              simp only [hsu] at hd
              by_cases hlen : (bs_s.length == sizeofTy prog.tags k.topRetTy) = true
              · simp only [hlen, ↓reduceIte, Option.some.injEq] at hd; subst hd
                cases hu : Sem.unwindReturn ms blks k with
                | none =>
                  have hun := hsim.unwindReturn_none hge hvis hkGe hkVis hkRef hu
                  obtain ⟨hsim1, hnot1, hhid1, hlt1⟩ := hsim.freeStack hge hvis
                  refine ⟨rfl, rfl, trivial, mr.freeStack (blks.map π), ?_, hsim1, ?_, hhid1, hlt1, rfl⟩
                  · unfold stepDet; simp [mapVal, hkRef.topRetTy_eq, hsu, hlen, ← hlist.length_eq, hun]
                  · intro r hdiff
                    have hmem : r ∈ blks.map π := Classical.byContradiction (fun hn => hdiff (hnot1 r hn))
                    simp only [List.mem_map] at hmem; obtain ⟨b, hb, rfl⟩ := hmem
                    exact ⟨b, rfl, hge b hb, hvis b hb⟩
                | some res =>
                  rcases res with ⟨re, rb, rt, ms', fs', rctx, rk⟩
                  obtain ⟨mr', fsr', rkr, hur, hfsr', hrkr, hmsNxt, hge', hvis', hkGe', hkVis',
                    hreIn, hrbIn, hfsIn, hrkIn, hsim', hdiff, hhid, hltN, hnxt⟩ :=
                    hsim.unwindReturn_some hge hvis hkGe hkVis hkIn hkRef hu
                  refine ⟨rfl, hmsNxt, hge', hvis', hkGe', hkVis',
                    ⟨⟨hmsNxt ▸ hctrlIn.1.1, hfsIn⟩, fun _ hm => by cases hm⟩, hreIn, hrbIn, hrkIn,
                    _, rkr, mr', ?_, .expr rctx [] (.ret hfsr' (.structVal _ hlist)), hrkr,
                    hsim', hdiff, hhid, hltN, hnxt⟩
                  unfold stepDet; simp [mapModSet, hkRef.topRetTy_eq, hsu, hlen, ← hlist.length_eq, hur]
              · simp [hlen] at hd
            | _ => simp [hsu] at hd
          | rval v ty =>
            unfold stepDet at hd
            by_cases hvd : k.topRetTy.isVoid = true
            · simp only [hvd, ↓reduceIte, Option.some.injEq] at hd; subst hd
              cases hu : Sem.unwindReturn ms blks k with
              | none =>
                have hun := hsim.unwindReturn_none hge hvis hkGe hkVis hkRef hu
                obtain ⟨hsim1, hnot1, hhid1, hlt1⟩ := hsim.freeStack hge hvis
                refine ⟨rfl, rfl, trivial, mr.freeStack (blks.map π), ?_, hsim1, ?_, hhid1, hlt1, rfl⟩
                · unfold stepDet; simp [mapVal, hkRef.topRetTy_eq, hvd, hun]
                · intro r hdiff
                  have hmem : r ∈ blks.map π := Classical.byContradiction (fun hn => hdiff (hnot1 r hn))
                  simp only [List.mem_map] at hmem; obtain ⟨b, hb, rfl⟩ := hmem
                  exact ⟨b, rfl, hge b hb, hvis b hb⟩
              | some res =>
                rcases res with ⟨re, rb, rt, ms', fs', rctx, rk⟩
                obtain ⟨mr', fsr', rkr, hur, hfsr', hrkr, hmsNxt, hge', hvis', hkGe', hkVis',
                  hreIn, hrbIn, hfsIn, hrkIn, hsim', hdiff, hhid, hltN, hnxt⟩ :=
                  hsim.unwindReturn_some hge hvis hkGe hkVis hkIn hkRef hu
                refine ⟨rfl, hmsNxt, hge', hvis', hkGe', hkVis',
                  ⟨⟨trivial, hfsIn⟩, fun _ hm => by cases hm⟩, hreIn, hrbIn, hrkIn, _, rkr, mr', ?_,
                  .expr rctx [] (.ret hfsr' (.rval .void .void)), hrkr, hsim', hdiff, hhid, hltN, hnxt⟩
                unfold stepDet; simp [mapVal, mapModSet, hkRef.topRetTy_eq, hvd, hur]
            · simp only [hvd, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hd
              obtain ⟨cv, hc, rfl⟩ := hd
              have hcr := hsim.castVal hc
              have hcvIn := castVal_valIn hctrlIn.1.1 hc
              cases hu : Sem.unwindReturn ms blks k with
              | none =>
                have hun := hsim.unwindReturn_none hge hvis hkGe hkVis hkRef hu
                obtain ⟨hsim1, hnot1, hhid1, hlt1⟩ := hsim.freeStack hge hvis
                refine ⟨rfl, rfl, hcvIn, mr.freeStack (blks.map π), ?_, hsim1, ?_, hhid1, hlt1, rfl⟩
                · unfold stepDet; simp [hkRef.topRetTy_eq, hvd, hcr, hun]
                · intro r hdiff
                  have hmem : r ∈ blks.map π := Classical.byContradiction (fun hn => hdiff (hnot1 r hn))
                  simp only [List.mem_map] at hmem; obtain ⟨b, hb, rfl⟩ := hmem
                  exact ⟨b, rfl, hge b hb, hvis b hb⟩
              | some res =>
                rcases res with ⟨re, rb, _rt, ms', fs', rctx, rk⟩
                obtain ⟨mr', fsr', rkr, hur, hfsr', hrkr, hmsNxt, hge', hvis', hkGe', hkVis',
                  hreIn, hrbIn, hfsIn, hrkIn, hsim', hdiff, hhid, hltN, hnxt⟩ :=
                  hsim.unwindReturn_some hge hvis hkGe hkVis hkIn hkRef hu
                refine ⟨rfl, hmsNxt, hge', hvis', hkGe', hkVis',
                  ⟨⟨hmsNxt ▸ hcvIn, hfsIn⟩, (fun _ hm => by cases hm)⟩, hreIn, hrbIn, hrkIn, _, rkr, mr', ?_,
                  .expr rctx [] (.ret hfsr' (.rval cv k.topRetTy)), hrkr, hsim', hdiff, hhid, hltN, hnxt⟩
                unfold stepDet; simp [mapModSet, hkRef.topRetTy_eq, hvd, hcr, hur]
        | branch t f =>
          cases hrv <;> unfold stepDet at hd <;> try (simp at hd; done)
          simp only [Option.bind_some, Option.map_eq_some_iff] at hd
          obtain ⟨b, hb, rfl⟩ := hd
          exact hstay (by unfold stepDet; simp [isTruthy_mapVal, hb]) (.stmt _) hkRef hge hvis hkGe hkVis trivial hblksIn hkIn
        | whileCond c body | doWhileCond body c | forCond c stp? body =>
          cases hrv <;> unfold stepDet at hd <;> try (simp at hd; done)
          simp only [Option.bind_some, Option.map_eq_some_iff] at hd
          obtain ⟨b, hb, rfl⟩ := hd
          cases b with
          | true =>
            exact hstay (by unfold stepDet; simp [isTruthy_mapVal, hb]) (.stmt _)
              (.loop _ _ _ _ hkRef) hge hvis hkGe hkVis trivial hblksIn hkIn
          | false =>
            exact hstay (by unfold stepDet; simp [isTruthy_mapVal, hb]) (.stmt _)
              hkRef hge hvis hkGe hkVis trivial hblksIn hkIn
        | forStep c? stp? body =>
          cases hrv with
          | rval v _ =>
            cases v <;> (
              cases hd
              cases c? with
              | none => exact hstay rfl (.stmt body) (.loop none stp? body false hkRef) hge hvis hkGe hkVis trivial hblksIn hkIn
              | some c => exact hstay rfl (.expr (.forCond c stp? body) [] (.eval .rval c .nil)) hkRef hge hvis hkGe hkVis ⟨(fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩ hblksIn hkIn)
          | lval _ _ _ | structVal _ _ =>
            cases hd
            cases c? with
            | none => exact hstay rfl (.stmt body) (.loop none stp? body false hkRef) hge hvis hkGe hkVis trivial hblksIn hkIn
            | some c => exact hstay rfl (.expr (.forCond c stp? body) [] (.eval .rval c .nil)) hkRef hge hvis hkGe hkVis ⟨(fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩ hblksIn hkIn
        | switchScrut body =>
          cases hrv <;> unfold stepDet at hd <;> try (simp at hd; done)
          simp only [Option.bind_some, Option.map_eq_some_iff] at hd
          obtain ⟨⟨ik, iv⟩, hv, rfl⟩ := hd
          cases hsw : findSwitchTarget iv body with
          | none =>
            exact hstay (by unfold stepDet; simp [valAsInt?_mapVal, hv, hsw]) (.stmt _)
              hkRef hge hvis hkGe hkVis trivial hblksIn hkIn
          | some tgt =>
            exact hstay (by unfold stepDet; simp [valAsInt?_mapVal, hv, hsw]) (.stmt _)
              (.switchCont hkRef) hge hvis hkGe hkVis trivial hblksIn hkIn
      | @cons f fr rest restr hf hrest =>
        have hrestIn : ∀ g ∈ rest, ExprFrameIn (· < ms.nextBlock) g := fun g hm => hctrlIn.1.2 g (by simp [hm])
        have hfIn : ExprFrameIn (· < ms.nextBlock) f := hctrlIn.1.2 f (by simp)
        cases f with
        | callFnF args =>
          cases hf
          cases args with
          | nil =>
            cases hrv with
            | rval v ty =>
              cases v with
              | fnPtr sym => cases hd; exact ⟨rfl, rfl, rfl, rfl, rfl, (fun _ _ h => by cases h), hrestIn, _, hrest, rfl⟩
              | _ => unfold stepDet at hd; simp [Sem.stepExprPure] at hd
            | lval _ _ _ | structVal _ _ => unfold stepDet at hd; simp [Sem.stepExprPure] at hd
          | cons a tl =>
            rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)] at hd
            simp only [Option.map_eq_some_iff] at hd
            obtain ⟨⟨es', ms', mods'⟩, hp, rfl⟩ := hd
            obtain ⟨er', mr', hpr, href', hmsNxt, hesIn', hmodsIn', hsim', hdiff, hhid, hltN, hnxt⟩ :=
              hsim.stepExprPure hnoZero henvIn hctrlIn.1 hctrlIn.2 (.ret (.cons (.map _) hrest) hrv) hp
            refine ⟨rfl, hmsNxt, hge, hvis, hkGe, hkVis, ⟨hesIn', hmodsIn'⟩, hmsNxt ▸ henvIn,
              hmsNxt ▸ hblksIn, hmsNxt ▸ hkIn, _, kr, mr', ?_, .expr ctx mods' href', hkRef, hsim', hdiff, hhid, hltN, hnxt⟩
            change stepDet prog cfg (.running (.expr (.ret _ (.callFnF (a :: tl) :: restr)) ctx (mapModSet π mods)) _ _ _ _ _) = _
            rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)]
            exact Option.map_eq_some_iff.mpr ⟨_, hpr, rfl⟩
        | callArgF sym fnTy done todo =>
          cases hf
          cases todo with
          | nil =>
            cases hrv with
            | rval v ty =>
              cases v <;> (
                cases hd
                refine ⟨rfl, rfl, rfl, rfl, rfl, (fun v' t' hm => ?_), hrestIn, _, hrest, by simp [mapExprFrame, mapVal, List.map_append]; rfl⟩
                rcases List.mem_append.mp hm with h1 | h2
                · exact hfIn v' t' h1
                · simp only [List.mem_singleton, Prod.mk.injEq] at h2; exact h2.1 ▸ hctrlIn.1.1)
            | lval _ _ _ | structVal _ _ => unfold stepDet at hd; simp [Sem.stepExprPure] at hd
          | cons a tl =>
            rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)] at hd
            simp only [Option.map_eq_some_iff] at hd
            obtain ⟨⟨es', ms', mods'⟩, hp, rfl⟩ := hd
            obtain ⟨er', mr', hpr, href', hmsNxt, hesIn', hmodsIn', hsim', hdiff, hhid, hltN, hnxt⟩ :=
              hsim.stepExprPure hnoZero henvIn hctrlIn.1 hctrlIn.2 (.ret (.cons (.map _) hrest) hrv) hp
            refine ⟨rfl, hmsNxt, hge, hvis, hkGe, hkVis, ⟨hesIn', hmodsIn'⟩, hmsNxt ▸ henvIn,
              hmsNxt ▸ hblksIn, hmsNxt ▸ hkIn, _, kr, mr', ?_, .expr ctx mods' href', hkRef, hsim', hdiff, hhid, hltN, hnxt⟩
            change stepDet prog cfg (.running (.expr (.ret _ (.callArgF sym fnTy _ (a :: tl) :: restr)) ctx (mapModSet π mods)) _ _ _ _ _) = _
            rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)]
            exact Option.map_eq_some_iff.mpr ⟨_, hpr, rfl⟩
        | derefF w =>
          cases hf
          cases w with
          | lval =>
            rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)] at hd
            simp only [Option.map_eq_some_iff] at hd
            obtain ⟨⟨es', ms', mods'⟩, hp, rfl⟩ := hd
            obtain ⟨er', mr', hpr, href', hmsNxt, hesIn', hmodsIn', hsim', hdiff, hhid, hltN, hnxt⟩ :=
              hsim.stepExprPure hnoZero henvIn hctrlIn.1 hctrlIn.2 (.ret (.cons (.map _) hrest) hrv) hp
            refine ⟨rfl, hmsNxt, hge, hvis, hkGe, hkVis, ⟨hesIn', hmodsIn'⟩, hmsNxt ▸ henvIn,
              hmsNxt ▸ hblksIn, hmsNxt ▸ hkIn, _, kr, mr', ?_, .expr ctx mods' href', hkRef, hsim', hdiff, hhid, hltN, hnxt⟩
            change stepDet prog cfg (.running (.expr (.ret _ (.derefF .lval :: restr)) ctx (mapModSet π mods)) _ _ _ _ _) = _
            rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)]
            exact Option.map_eq_some_iff.mpr ⟨_, hpr, rfl⟩
          | rval =>
            cases hrv with
            | rval v pty =>
              cases v with
              | ptr b off origin =>
                unfold stepDet at hd; dsimp only at hd
                cases hp : Sem.stepExprPure prog cfg env ms mods
                    (.ret (.rval (.ptr b off origin) pty) (.derefF .rval :: rest)) with
                | none => rw [hp] at hd; simp [undefUIntDeref?, hnoUndef] at hd
                | some pr =>
                  rcases pr with ⟨es', ms', mods'⟩
                  rw [hp, Option.some.injEq] at hd; subst hd
                  obtain ⟨er', mr', hpr, href', hmsNxt, hesIn', hmodsIn', hsim', hdiff, hhid, hltN, hnxt⟩ :=
                    hsim.stepExprPure hnoZero henvIn hctrlIn.1 hctrlIn.2 (.ret (.cons (.map _) hrest) (.rval (.ptr b off origin) pty)) hp
                  simp only [mapExprFrame, mapVal] at hpr
                  refine ⟨rfl, hmsNxt, hge, hvis, hkGe, hkVis, ⟨hesIn', hmodsIn'⟩, hmsNxt ▸ henvIn,
                    hmsNxt ▸ hblksIn, hmsNxt ▸ hkIn, _, kr, mr', ?_, .expr ctx mods' href', hkRef, hsim', hdiff, hhid, hltN, hnxt⟩
                  unfold stepDet; simp only [mapExprFrame, mapVal, hpr]
              | _ =>
                unfold stepDet at hd; simp only [Option.map_eq_some_iff] at hd
                obtain ⟨⟨es', ms', mods'⟩, hp, rfl⟩ := hd
                obtain ⟨er', mr', hpr, href', hmsNxt, hesIn', hmodsIn', hsim', hdiff, hhid, hltN, hnxt⟩ :=
                  hsim.stepExprPure hnoZero henvIn hctrlIn.1 hctrlIn.2 (.ret (.cons (.map _) hrest) (.rval _ pty)) hp
                refine ⟨rfl, hmsNxt, hge, hvis, hkGe, hkVis, ⟨hesIn', hmodsIn'⟩, hmsNxt ▸ henvIn,
                  hmsNxt ▸ hblksIn, hmsNxt ▸ hkIn, _, kr, mr', ?_, .expr ctx mods' href', hkRef, hsim', hdiff, hhid, hltN, hnxt⟩
                unfold stepDet; simp only [mapExprFrame, mapVal, Option.map_eq_some_iff]; exact ⟨_, hpr, rfl⟩
            | lval b o ty origin =>
              unfold stepDet at hd; simp only [Option.map_eq_some_iff] at hd
              obtain ⟨⟨es', ms', mods'⟩, hp, rfl⟩ := hd
              obtain ⟨er', mr', hpr, href', hmsNxt, hesIn', hmodsIn', hsim', hdiff, hhid, hltN, hnxt⟩ :=
                hsim.stepExprPure hnoZero henvIn hctrlIn.1 hctrlIn.2 (.ret (.cons (.map _) hrest) (.lval b o ty origin)) hp
              refine ⟨rfl, hmsNxt, hge, hvis, hkGe, hkVis, ⟨hesIn', hmodsIn'⟩, hmsNxt ▸ henvIn,
                hmsNxt ▸ hblksIn, hmsNxt ▸ hkIn, _, kr, mr', ?_, .expr ctx mods' href', hkRef, hsim', hdiff, hhid, hltN, hnxt⟩
              unfold stepDet; simp only [mapExprFrame, Option.map_eq_some_iff]; exact ⟨_, hpr, rfl⟩
            | structVal ty hl =>
              unfold stepDet at hd; simp only [Option.map_eq_some_iff] at hd
              obtain ⟨⟨es', ms', mods'⟩, hp, rfl⟩ := hd
              obtain ⟨er', mr', hpr, href', hmsNxt, hesIn', hmodsIn', hsim', hdiff, hhid, hltN, hnxt⟩ :=
                hsim.stepExprPure hnoZero henvIn hctrlIn.1 hctrlIn.2 (.ret (.cons (.map _) hrest) (.structVal ty hl)) hp
              refine ⟨rfl, hmsNxt, hge, hvis, hkGe, hkVis, ⟨hesIn', hmodsIn'⟩, hmsNxt ▸ henvIn,
                hmsNxt ▸ hblksIn, hmsNxt ▸ hkIn, _, kr, mr', ?_, .expr ctx mods' href', hkRef, hsim', hdiff, hhid, hltN, hnxt⟩
              unfold stepDet; simp only [mapExprFrame, Option.map_eq_some_iff]; exact ⟨_, hpr, rfl⟩
        | compInitF ty buf off fty todo =>
          obtain ⟨bufr, rfl, hbuf⟩ := hf.inv_compInit
          rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)] at hd
          simp only [Option.map_eq_some_iff] at hd
          obtain ⟨⟨es', ms', mods'⟩, hp, rfl⟩ := hd
          obtain ⟨er', mr', hpr, href', hmsNxt, hesIn', hmodsIn', hsim', hdiff, hhid, hltN, hnxt⟩ :=
            hsim.stepExprPure hnoZero henvIn hctrlIn.1 hctrlIn.2 (.ret (.cons (.compInitF ty off fty todo hbuf) hrest) hrv) hp
          refine ⟨rfl, hmsNxt, hge, hvis, hkGe, hkVis, ⟨hesIn', hmodsIn'⟩, hmsNxt ▸ henvIn,
            hmsNxt ▸ hblksIn, hmsNxt ▸ hkIn, _, kr, mr', ?_, .expr ctx mods' href', hkRef, hsim', hdiff, hhid, hltN, hnxt⟩
          rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)]
          exact Option.map_eq_some_iff.mpr ⟨_, hpr, rfl⟩
        | _ =>
          cases hf
          rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)] at hd
          simp only [Option.map_eq_some_iff] at hd
          obtain ⟨⟨es', ms', mods'⟩, hp, rfl⟩ := hd
          obtain ⟨er', mr', hpr, href', hmsNxt, hesIn', hmodsIn', hsim', hdiff, hhid, hltN, hnxt⟩ :=
            hsim.stepExprPure hnoZero henvIn hctrlIn.1 hctrlIn.2 (.ret (.cons (.map _) hrest) hrv) hp
          refine ⟨rfl, hmsNxt, hge, hvis, hkGe, hkVis, ⟨hesIn', hmodsIn'⟩, hmsNxt ▸ henvIn,
            hmsNxt ▸ hblksIn, hmsNxt ▸ hkIn, _, kr, mr', ?_, .expr ctx mods' href', hkRef, hsim', hdiff, hhid, hltN, hnxt⟩
          change stepDet prog cfg (.running (.expr (.ret _ (mapExprFrame π _ :: restr)) ctx (mapModSet π mods)) _ _ _ _ _) = _
          rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp [mapExprFrame]) (by simp [mapExprFrame]) (by simp [mapExprFrame])]
          exact Option.map_eq_some_iff.mpr ⟨_, hpr, rfl⟩
  | stmt st =>
    cases st with
    | nop =>
      cases hkRef with
      | stmts ss hrestRef =>
        cases ss <;> (cases hd; exact hstay rfl (.stmt _) (by first | exact hrestRef | exact .stmts _ hrestRef) hge hvis hkGe hkVis trivial hblksIn hkIn)
      | switchCont hrestRef =>
        cases hd; exact hstay rfl (.stmt .nop) hrestRef hge hvis hkGe hkVis trivial hblksIn hkIn
      | blockEnd se sb hrestRef =>
        cases hd
        obtain ⟨hsim1, hnot1, hhid1, hlt1⟩ := hsim.freeStack hge hvis
        refine ⟨rfl, rfl, hkGe.1, hkVis.1, hkGe.2, hkVis.2, trivial, hkIn.1, hkIn.2.1, hkIn.2.2,
          .stmt .nop, _, mr.freeStack (blks.map π), rfl, .stmt .nop, hrestRef, hsim1, ?_, hhid1, hlt1, rfl⟩
        intro r hdiff
        have hmem : r ∈ blks.map π := Classical.byContradiction (fun hn => hdiff (hnot1 r hn))
        simp only [List.mem_map] at hmem; obtain ⟨b, hb, rfl⟩ := hmem
        exact ⟨b, rfl, hge b hb, hvis b hb⟩
      | loop c? stp? body isDo hrestRef =>
        cases hd
        cases isDo <;> cases stp? <;> cases c? <;>
          exact hstay rfl (by first | exact .stmt _ | exact .expr _ [] (.eval .rval _ .nil))
            (by first | exact .loop _ _ _ _ hrestRef | exact hrestRef) hge hvis hkGe hkVis
            (by first | trivial | exact ⟨(fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩) hblksIn hkIn
      | stop rt =>
        cases hd
        obtain ⟨hsim1, hnot1, hhid1, hlt1⟩ := hsim.freeStack hge hvis
        have hmv : mapVal π (if rt.isVoid then .void else .undef) = if rt.isVoid then .void else .undef := by
          split <;> rfl
        have hvin : ValIn (· < ms.nextBlock) (if rt.isVoid then .void else .undef) := by split <;> trivial
        refine ⟨rfl, rfl, hvin, mr.freeStack (blks.map π), by rw [hmv]; rfl, hsim1, ?_, hhid1, hlt1, rfl⟩
        intro r hdiff
        have hmem : r ∈ blks.map π := Classical.byContradiction (fun hn => hdiff (hnot1 r hn))
        simp only [List.mem_map] at hmem; obtain ⟨b, hb, rfl⟩ := hmem
        exact ⟨b, rfl, hge b hb, hvis b hb⟩
      | callFrame re rb rt body ctx hfsRef hrestRef =>
        cases hd
        obtain ⟨hsim1, hnot1, hhid1, hlt1⟩ := hsim.freeStack hge hvis
        have hmv : mapVal π (if rt.isVoid then .void else .undef) = if rt.isVoid then .void else .undef := by
          split <;> rfl
        have hvin : ValIn (· < ms.nextBlock) (if rt.isVoid then .void else .undef) := by split <;> trivial
        refine ⟨rfl, rfl, hkGe.1, hkVis.1, hkGe.2, hkVis.2,
          ⟨⟨hvin, hkIn.2.2.1⟩, (fun _ hm => by cases hm)⟩, hkIn.1, hkIn.2.1, hkIn.2.2.2,
          _, _, mr.freeStack (blks.map π), ?_, .expr ctx [] (.ret hfsRef (.rval _ rt)), hrestRef, hsim1, ?_, hhid1, hlt1, rfl⟩
        · change some (DetStep.next (.running (.expr (.ret (.rval (if rt.isVoid then .void else .undef) rt)
            _) ctx []) (mapEnv π re) (rb.map π) (mr.freeStack (blks.map π)) os_r _)) = _
          simp only [mapModSet, List.map_nil, hmv]
        · intro r hdiff
          have hmem : r ∈ blks.map π := Classical.byContradiction (fun hn => hdiff (hnot1 r hn))
          simp only [List.mem_map] at hmem; obtain ⟨b, hb, rfl⟩ := hmem
          exact ⟨b, rfl, hge b hb, hvis b hb⟩
    | fallthrough | decl _ | caseStmt _ _ | defaultStmt _ | labelStmt _ _ | doWhileStmt _ _ =>
      cases hd; exact hstay rfl (.stmt _) (by first | exact .loop _ _ _ _ hkRef | exact hkRef) hge hvis hkGe hkVis trivial hblksIn hkIn
    | expr _ | ifStmt _ _ _ | whileStmt _ _ | switchStmt _ _ =>
      cases hd
      exact hstay rfl (.expr _ [] (.eval .rval _ .nil)) hkRef hge hvis hkGe hkVis
        ⟨(fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩ hblksIn hkIn
    | asmStmt _ _ _ _ => cases hd
    | decls ds =>
      cases ds with
      | nil => cases hd; exact hstay rfl (.stmt .nop) hkRef hge hvis hkGe hkVis trivial hblksIn hkIn
      | cons d rest =>
        unfold stepDet at hd
        by_cases hst : d.isStatic = true
        · simp only [hst, ↓reduceIte, Option.some.injEq] at hd; subst hd
          exact hstay (by unfold stepDet; simp [hst]) (.stmt _) hkRef hge hvis hkGe hkVis trivial hblksIn hkIn
        · simp only [hst, Bool.false_eq_true, ↓reduceIte] at hd
          cases hi : d.init? with
          | none =>
            simp only [hi, Option.some.injEq] at hd; subst hd
            exact ⟨rfl, rfl, rfl, rfl, rfl, (fun _ h => by cases h), none, trivial,
              (by unfold stepDet; simp [hst, hi])⟩
          | some iv =>
            cases iv with
            | expr e =>
              simp only [hi, Option.some.injEq] at hd; subst hd
              exact hstay (by unfold stepDet; simp [hst, hi, mapModSet]) (.expr _ [] (.eval .rval _ .nil)) hkRef hge hvis hkGe hkVis
                ⟨(fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩ hblksIn hkIn
            | _ =>
              simp only [hi, Option.some.injEq] at hd; subst hd
              exact hstay (by unfold stepDet; simp [hst, hi, mapModSet]) (.expr _ [] (.eval .rval _ .nil)) hkRef hge hvis hkGe hkVis
                ⟨(fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩ hblksIn hkIn
    | block ss =>
      cases ss with
      | nil => cases hd; exact hstay rfl (.stmt .nop) hkRef hge hvis hkGe hkVis trivial hblksIn hkIn
      | cons hdS tl =>
        cases hd; cases tl
        · exact hstay rfl (.stmt hdS) (.blockEnd env blks hkRef) (fun _ hm => by cases hm) (fun _ hm => by cases hm)
            ⟨hge, hkGe⟩ ⟨hvis, hkVis⟩ trivial (fun _ hm => by cases hm) ⟨henvIn, hblksIn, hkIn⟩
        · exact hstay rfl (.stmt hdS) (.stmts _ (.blockEnd env blks hkRef)) (fun _ hm => by cases hm) (fun _ hm => by cases hm)
            ⟨hge, hkGe⟩ ⟨hvis, hkVis⟩ trivial (fun _ hm => by cases hm) ⟨henvIn, hblksIn, hkIn⟩
    | forStmt init? c? stp? body =>
      cases init? <;> cases c? <;> (
        cases hd
        exact hstay rfl (by first | exact .stmt _ | exact .expr _ [] (.eval .rval _ .nil))
          (by first | exact .loop _ _ _ _ hkRef | exact hkRef) hge hvis hkGe hkVis
          (by first | trivial | exact ⟨(fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩) hblksIn hkIn)
    | breakStmt =>
      unfold stepDet at hd; simp only [Option.map_eq_some_iff] at hd
      obtain ⟨⟨e', b', ms', k'⟩, hu, rfl⟩ := hd
      obtain ⟨mr', kr', hur, hkr', hmsNxt, hge', hvis', hkGe', hkVis', heIn', hbIn', hkIn', hsim', hdiff, hhid, hltN, hnxt⟩ :=
        hsim.unwindBreak hge hvis hkGe hkVis henvIn hblksIn hkIn hkRef hu
      refine ⟨rfl, hmsNxt, hge', hvis', hkGe', hkVis', trivial, heIn', hbIn', hkIn',
        .stmt .nop, kr', mr', ?_, .stmt .nop, hkr', hsim', hdiff, hhid, hltN, hnxt⟩
      unfold stepDet; simp [hur]
    | continueStmt =>
      unfold stepDet at hd; simp only [Option.map_eq_some_iff] at hd
      obtain ⟨⟨c?, stp?, body, isDo, e', b', ms', k'⟩, hu, rfl⟩ := hd
      obtain ⟨mr', kr', hur, hkr', hmsNxt, hge', hvis', hkGe', hkVis', heIn', hbIn', hkIn', hsim', hdiff, hhid, hltN, hnxt⟩ :=
        hsim.unwindContinue hge hvis hkGe hkVis henvIn hblksIn hkIn hkRef hu
      cases isDo <;> cases stp? <;> cases c? <;> (
        refine ⟨rfl, hmsNxt, hge', hvis', hkGe', hkVis',
          (by first | trivial | exact ⟨(fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩),
          heIn', hbIn', hkIn', _, _, mr', ?_,
          (by first | exact .stmt _ | exact .expr _ [] (.eval .rval _ .nil)),
          (by first | exact .loop _ _ _ _ hkr' | exact hkr'),
          hsim', hdiff, hhid, hltN, hnxt⟩
        unfold stepDet; simp [hur]; rfl)
    | gotoStmt lbl =>
      unfold stepDet at hd; simp only [Option.map_eq_some_iff] at hd
      obtain ⟨⟨s', e', b', ms', k'⟩, hg, rfl⟩ := hd
      obtain ⟨mr', kr', hgr, hkr', hmsNxt, hge', hvis', hkGe', hkVis', heIn', hbIn', hkIn', hsim', hdiff, hhid, hltN, hnxt⟩ :=
        hsim.gotoInCont hge hvis hkGe hkVis henvIn hblksIn hkIn hkRef hg
      refine ⟨rfl, hmsNxt, hge', hvis', hkGe', hkVis', trivial, heIn', hbIn', hkIn',
        .stmt s', kr', mr', ?_, .stmt s', hkr', hsim', hdiff, hhid, hltN, hnxt⟩
      unfold stepDet; simp [hgr]
    | returnStmt e? =>
      cases e? with
      | some e =>
        cases hd
        exact hstay rfl (.expr .returnVal [] (.eval .rval e .nil)) hkRef hge hvis hkGe hkVis
          ⟨(fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩ hblksIn hkIn
      | none =>
        unfold stepDet at hd
        by_cases hvd : k.topRetTy.isVoid = true
        · simp only [hvd, ↓reduceIte, Option.some.injEq] at hd; subst hd
          cases hu : Sem.unwindReturn ms blks k with
          | none =>
            have hun := hsim.unwindReturn_none hge hvis hkGe hkVis hkRef hu
            obtain ⟨hsim1, hnot1, hhid1, hlt1⟩ := hsim.freeStack hge hvis
            refine ⟨rfl, rfl, trivial, mr.freeStack (blks.map π), ?_, hsim1, ?_, hhid1, hlt1, rfl⟩
            · unfold stepDet; simp [mapVal, hkRef.topRetTy_eq, hvd, hun]
            · intro r hdiff
              have hmem : r ∈ blks.map π := Classical.byContradiction (fun hn => hdiff (hnot1 r hn))
              simp only [List.mem_map] at hmem; obtain ⟨b, hb, rfl⟩ := hmem
              exact ⟨b, rfl, hge b hb, hvis b hb⟩
          | some res =>
            rcases res with ⟨re, rb, _rt, ms', fs', rctx, rk⟩
            obtain ⟨mr', fsr', rkr, hur, hfsr', hrkr, hmsNxt, hge', hvis', hkGe', hkVis',
              hreIn, hrbIn, hfsIn, hrkIn, hsim', hdiff, hhid, hltN, hnxt⟩ :=
              hsim.unwindReturn_some hge hvis hkGe hkVis hkIn hkRef hu
            refine ⟨rfl, hmsNxt, hge', hvis', hkGe', hkVis',
              ⟨⟨trivial, hfsIn⟩, (fun _ hm => by cases hm)⟩, hreIn, hrbIn, hrkIn, _, rkr, mr', ?_,
              .expr rctx [] (.ret hfsr' (.rval .void .void)), hrkr, hsim', hdiff, hhid, hltN, hnxt⟩
            unfold stepDet; simp [mapVal, mapModSet, hkRef.topRetTy_eq, hvd, hur]
        · simp [hvd] at hd

/-! ## 6. Fresh-Allocation Backward & Forward Lifting (`localDecl`, `pushCallParams`) -/

private theorem decodeInt_go_undef_none : ∀ (acc sh : Nat) (n : Nat), 0 < n →
    Mem.decodeInt.go acc sh (List.replicate n MemByte.undef) = none
  | _, _, 0, h => absurd h (Nat.lt_irrefl 0)
  | _, _, _ + 1, _ => rfl

private theorem readBytes_undef_all {m : Mem} {b : BlockId} {blk : Block} {off : Int64} {n : Nat}
    {bs : List MemByte} (hb : m.blocks b = some blk) (hundef : ∀ i, blk.bytes i = .undef)
    (hr : m.readBytes b off n = some bs) : bs = List.replicate n .undef := by
  unfold Mem.readBytes at hr
  rw [hb] at hr
  simp only [bind, Option.bind, pure, Pure.pure] at hr
  by_cases hin : Mem.inBounds blk off n = true
  · simp only [hin, guard, ↓reduceIte, pure, Option.some.injEq] at hr
    subst hr
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp [hundef]
  · simp [hin, guard, failure] at hr

/-- On a freshly allocated (`.undef`-filled, non-frozen) block `b`, `Sem.writeVal` succeeds on `ms`
whenever it succeeds on `mr` with `mapVal π v`. -/
theorem PoolMemSim.writeVal_rev_fresh {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop}
    {ms mr mr' : Mem} (hsim : PoolMemSim N π hidden ms mr)
    {b : BlockId} {sblk : Block} {off : Int64} {ty : CTy} {v : Val}
    (hge : N ≤ b) (hb : ms.blocks b = some sblk)
    (hundef_r : ∀ rblk', mr.blocks (π b) = some rblk' → ∀ i, rblk'.bytes i = .undef)
    (hvIn : ValIn (· < ms.nextBlock) v)
    (hwr : Sem.writeVal mr (π b) off ty (mapVal π v) = some mr') :
    ∃ ms', Sem.writeVal ms b off ty v = some ms' ∧
      PoolMemSim N π hidden ms' mr' ∧
      (∀ r, r ≠ π b → mr'.blocks r = mr.blocks r) ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
      (∀ r, r < N → mr'.blocks r = mr.blocks r) ∧
      mr'.nextBlock = mr.nextBlock := by
  have hdec : decide (b < N) = false := by simp [Nat.not_lt.mpr hge]
  obtain ⟨_, rblk, hrb, hrel⟩ := hsim.blocks_some hb
  rw [hdec] at hrel
  have hms_wb : ∀ xs : List MemByte,
      (mr.writeBytes (π b) off (xs.map (mapByte π))).isSome = true →
      ∃ ms', ms.writeBytes b off xs = some ms' := by
    intro xs hmr
    unfold Mem.writeBytes at hmr ⊢
    split at hmr
    · cases hmr
    · next blk' hblk' =>
      rw [hrb] at hblk'; cases hblk'
      split at hmr
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.length_map] at hc
        split
        · next hnone => rw [hb] at hnone; cases hnone
        · next sblk' hsblk' =>
          rw [hb] at hsblk'; cases hsblk'
          have hc' : (sblk.perm == .rw && Mem.inBounds sblk off xs.length) = true := by
            simp only [Bool.and_eq_true, beq_iff_eq]
            exact ⟨(hrel.perm_eq rfl).symm.trans hc.1, by rw [← hrel.inBounds_eq]; exact hc.2⟩
          simp [hc']
      · cases hmr
  have hms_ex : ∃ ms', Sem.writeVal ms b off ty v = some ms' := by
    unfold Sem.writeVal at hwr ⊢
    rw [opt_guard_bind_eq_some] at hwr; obtain ⟨hnc, hwr⟩ := hwr
    rw [hrb, opt_bind_some] at hwr
    rw [opt_guard_true hnc, opt_bind_some, hb, opt_bind_some]
    cases hu : ty.unqual with
    | int _ | enumTy _ _ =>
      simp only [hu] at hwr ⊢
      rw [opt_bind_eq_some] at hwr; obtain ⟨k, hk, hwr⟩ := hwr
      rw [opt_guard_bind_eq_some] at hwr; obtain ⟨hal, hwr⟩ := hwr
      rw [valAsInt?_mapVal] at hwr
      rw [opt_bind_eq_some] at hwr; obtain ⟨⟨ik, iv⟩, hv, hwr⟩ := hwr
      have hal' : Mem.isAligned sblk off k.align = true := by rw [← hrel.isAligned_eq]; exact hal
      rw [hk, opt_bind_some, opt_guard_true hal', opt_bind_some, hv, opt_bind_some]
      exact hms_wb _ (by rw [encodeInt_mapByte, hwr]; rfl)
    | ptr _ =>
      simp only [hu] at hwr ⊢
      rw [opt_guard_bind_eq_some] at hwr; obtain ⟨hal, hwr⟩ := hwr
      have hal' : Mem.isAligned sblk off 8 = true := by rw [← hrel.isAligned_eq]; exact hal
      rw [opt_guard_true hal', opt_bind_some]
      cases v with
      | null => simp only [mapVal] at hwr; exact hms_wb Mem.encodeNull (by rw [encodeNull_mapByte, hwr]; rfl)
      | ptr pb poff origin => simp only [mapVal] at hwr; exact hms_wb (Mem.encodePtr pb poff origin) (by rw [encodePtr_mapByte, hwr]; rfl)
      | int _ bv =>
        simp only [mapVal] at hwr
        by_cases hz : (bv.toNat == 0) = true
        · simp only [hz, ↓reduceIte] at hwr ⊢
          exact hms_wb Mem.encodeNull (by rw [encodeNull_mapByte, hwr]; rfl)
        · simp [hz] at hwr
      | _ => simp [mapVal] at hwr
    | fnPtr _ _ _ =>
      simp only [hu] at hwr ⊢
      rw [opt_guard_bind_eq_some] at hwr; obtain ⟨hal, hwr⟩ := hwr
      have hal' : Mem.isAligned sblk off 8 = true := by rw [← hrel.isAligned_eq]; exact hal
      rw [opt_guard_true hal', opt_bind_some]
      cases v with
      | null => simp only [mapVal] at hwr; exact hms_wb Mem.encodeNull (by rw [encodeNull_mapByte, hwr]; rfl)
      | fnPtr s => simp only [mapVal] at hwr; exact hms_wb (Mem.encodeFnPtr s) (by rw [encodeFnPtr_mapByte, hwr]; rfl)
      | int _ bv =>
        simp only [mapVal] at hwr
        by_cases hz : (bv.toNat == 0) = true
        · simp only [hz, ↓reduceIte] at hwr ⊢
          exact hms_wb Mem.encodeNull (by rw [encodeNull_mapByte, hwr]; rfl)
        · simp [hz] at hwr
      | _ => simp [mapVal] at hwr
    | vaList =>
      simp only [hu] at hwr ⊢
      cases v with
      | vaList f =>
        cases f with
        | false => simp [mapVal] at hwr
        | true =>
          simp only [mapVal] at hwr
          have hmap : (List.replicate 24 (MemByte.byte 1)).map (mapByte π) = List.replicate 24 (MemByte.byte 1) := by
            simp [mapByte]
          exact hms_wb (List.replicate 24 (MemByte.byte 1)) (by rw [hmap, hwr]; rfl)
      | _ => simp [mapVal] at hwr
    | bool =>
      simp only [hu] at hwr ⊢
      rw [valAsInt?_mapVal] at hwr
      rw [opt_bind_eq_some] at hwr; obtain ⟨⟨ik, iv⟩, hv, hwr⟩ := hwr
      rw [hv, opt_bind_some]
      exact hms_wb _ (by rw [encodeInt_mapByte, hwr]; rfl)
    | bitField base w sh =>
      simp only [hu] at hwr ⊢
      exfalso
      rw [opt_bind_eq_some] at hwr; obtain ⟨raw, he, _⟩ := hwr
      unfold encodedBitField at he
      have hfail : ∀ k : IntKind,
          (guard (!base.isConst && decide (sh < 8 ∧ 0 < w ∧ sh + w ≤ k.bits)) >>= fun _ =>
            valAsInt? (mapVal π v) >>= fun (_, iv) =>
            mr.readBytes (π b) off ((sh + w + 7) / 8) >>= fun bs =>
            Mem.decodeInt.go 0 0 bs >>= fun oldRaw =>
            pure (replaceFieldBits oldRaw w sh (bitFieldBits base w iv))) = some raw → False := by
        intro k hb'
        rw [opt_guard_bind_eq_some] at hb'; obtain ⟨hg, hb'⟩ := hb'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        rw [opt_bind_eq_some] at hb'; obtain ⟨_, _, hb'⟩ := hb'
        rw [opt_bind_eq_some] at hb'; obtain ⟨bs, hrb', hb'⟩ := hb'
        rw [opt_bind_eq_some] at hb'; obtain ⟨_, hdec, _⟩ := hb'
        rw [readBytes_undef_all hrb (hundef_r rblk hrb) hrb'] at hdec
        rw [decodeInt_go_undef_none 0 0 ((sh + w + 7) / 8) (by omega)] at hdec
        cases hdec
      cases hbu : base.unqual with
      | bool => simp only [hbu, ↓reduceIte, opt_bind_some] at he; exact hfail .u8 he
      | _ =>
        simp only [hbu, Bool.false_eq_true, ↓reduceIte] at he
        rw [opt_bind_eq_some] at he; obtain ⟨k, _, he⟩ := he; exact hfail k he
    | flt fk =>
      simp only [hu] at hwr ⊢
      rw [opt_bind_eq_some] at hwr; obtain ⟨ik, hik, hwr⟩ := hwr
      rw [opt_guard_bind_eq_some] at hwr; obtain ⟨hal, hwr⟩ := hwr
      rw [valAsInt?_mapVal] at hwr
      rw [opt_bind_eq_some] at hwr; obtain ⟨⟨_, iv⟩, hv, hwr⟩ := hwr
      have hal' : Mem.isAligned sblk off ik.align = true := by rw [← hrel.isAligned_eq]; exact hal
      rw [hik, opt_bind_some, opt_guard_true hal', opt_bind_some, hv, opt_bind_some]
      exact hms_wb _ (by rw [encodeInt_mapByte, hwr]; rfl)
    | _ => simp [hu] at hwr
  obtain ⟨ms', hws⟩ := hms_ex
  obtain ⟨_, mr1, hwr1, hsim1, hne1, hhid1, hlt1, hnxt1⟩ := hsim.writeVal hvIn hws
  rw [hwr1, Option.some.injEq] at hwr; subst hwr
  exact ⟨ms', hws, hsim1, hne1, hhid1, hlt1, hnxt1⟩

/-- `castVal` depends only on `m.blocks pb` when casting a pointer `.ptr pb poff` to integer. -/
theorem castVal_eq_of_blocks_agree {m1 m2 : Mem} {P : BlockId → Prop} {ty : CTy} {v : Val}
    (hv : ValIn P v) (hagree : ∀ x, P x → m1.blocks x = m2.blocks x) :
    Sem.castVal m1 ty v = Sem.castVal m2 ty v := by
  unfold Sem.castVal
  by_cases hvd : ty.unqual.isVoid = true
  · simp [hvd]
  · simp only [hvd, Bool.false_eq_true, ↓reduceIte]
    cases hik : ty.unqual.intKind? with
    | none => rfl
    | some k =>
      cases v with
      | ptr pb poff origin => simp only [Mem.addrOf, hagree pb hv]
      | _ => rfl

/-- On a freshly allocated (`.undef`-filled, non-frozen) block `b`, `Sem.writePlace` succeeds on `ms`
whenever it succeeds on `mr` with `rv_r` AND succeeds on some other memory `m0` that agrees with
`ms` below `b` (for pointer-to-int `castVal`). -/
theorem PoolMemSim.writePlace_rev_fresh {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop}
    {ms mr mr' m0 : Mem} {tags : TypeEnv}
    (hsim : PoolMemSim N π hidden ms mr)
    {b : BlockId} {sblk : Block} {off : Int64} {ty : CTy} {rv_s rv_r res_r : ExprRes}
    (hge : N ≤ b) (hb : ms.blocks b = some sblk)
    (hundef_r : ∀ rblk', mr.blocks (π b) = some rblk' → ∀ i, rblk'.bytes i = .undef)
    (href : ExprResRef π rv_s rv_r)
    (hinB : ExprResIn (· < b) rv_s)
    (hblt : b < ms.nextBlock)
    (hm0 : ∀ x, x < b → m0.blocks x = ms.blocks x)
    (h0 : ∃ r0 m0', Sem.writePlace tags m0 b off ty rv_s = some (r0, m0'))
    (hwr : Sem.writePlace tags mr (π b) off ty rv_r = some (res_r, mr')) :
    ∃ res_s ms', Sem.writePlace tags ms b off ty rv_s = some (res_s, ms') ∧
      PoolMemSim N π hidden ms' mr' ∧
      (∀ r, r ≠ π b → mr'.blocks r = mr.blocks r) ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
      (∀ r, r < N → mr'.blocks r = mr.blocks r) ∧
      mr'.nextBlock = mr.nextBlock := by
  have hdec : decide (b < N) = false := by simp [Nat.not_lt.mpr hge]
  obtain ⟨_, rblk, hrb, hrel⟩ := hsim.blocks_some hb
  rw [hdec] at hrel
  have hinNext : ExprResIn (· < ms.nextBlock) rv_s := by
    cases rv_s with
    | rval v _ => cases v with | ptr pb _ => exact Nat.lt_trans hinB hblt | _ => trivial
    | lval pb _ _ => exact Nat.lt_trans hinB hblt
    | structVal xs _ =>
      intro mb hm; have := hinB mb hm
      cases mb with | ptrFrag pb _ _ => exact Nat.lt_trans this hblt | _ => trivial
  have hms_ex : ∃ res_s ms', Sem.writePlace tags ms b off ty rv_s = some (res_s, ms') := by
    unfold Sem.writePlace at hwr ⊢
    cases href with
    | lval _ _ _ => cases hwr
    | structVal sty hlist =>
      rename_i bs_s bs_r
      by_cases hlen : (bs_r.length == sizeofTy tags ty) = true
      · have hlen' : (bs_s.length == sizeofTy tags ty) = true := by rw [hlist.length_eq]; exact hlen
        simp only [hlen, hlen', ↓reduceIte, Option.map_eq_some_iff] at hwr ⊢
        obtain ⟨m1, hwb_r, _⟩ := hwr
        have hwb_s : ∃ ms', ms.writeBytes b off bs_s = some ms' := by
          unfold Mem.writeBytes at hwb_r ⊢
          split at hwb_r
          · cases hwb_r
          · next blk' hblk' =>
            rw [hrb] at hblk'; cases hblk'
            split at hwb_r
            · next hc =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              split
              · next hnone => rw [hb] at hnone; cases hnone
              · next sblk' hsblk' =>
                rw [hb] at hsblk'; cases hsblk'
                have hc' : (sblk.perm == .rw && Mem.inBounds sblk off bs_s.length) = true := by
                  simp only [Bool.and_eq_true, beq_iff_eq]
                  exact ⟨(hrel.perm_eq rfl).symm.trans hc.1, by rw [← hrel.inBounds_eq, hlist.length_eq]; exact hc.2⟩
                simp [hc']
            · cases hwb_r
        obtain ⟨ms', hws⟩ := hwb_s
        exact ⟨_, ms', ms', hws, rfl⟩
      · simp [hlen] at hwr
    | rval v rty =>
      have hfinish : ∀ cv, ValIn (· < ms.nextBlock) cv →
          (Sem.writeVal mr (π b) off ty (mapVal π cv) >>= fun m' =>
            pure (ExprRes.rval (mapVal π cv) ty, m')) = some (res_r, mr') →
          ∃ res_s ms', (Sem.writeVal ms b off ty cv >>= fun m' =>
            pure (ExprRes.rval cv ty, m')) = some (res_s, ms') := by
        intro cv hcv h1
        rw [opt_bind_eq_some] at h1; obtain ⟨m1, hw1, h1⟩ := h1; cases h1
        obtain ⟨ms', hws, _⟩ := hsim.writeVal_rev_fresh hge hb hundef_r hcv hw1
        exact ⟨_, ms', by rw [hws]; rfl⟩
      obtain ⟨r0, m0', h0'⟩ := h0
      unfold Sem.writePlace at h0'
      cases hu : ty.unqual with
      | int _ | enumTy _ _ | ptr _ | fnPtr _ _ _ | bool | flt _ =>
        simp only [hu] at hwr h0' ⊢
        rw [opt_bind_eq_some] at h0'; obtain ⟨cv_s, hc0, _⟩ := h0'
        have hcs : Sem.castVal ms ty v = some cv_s := by
          rw [← castVal_eq_of_blocks_agree hinB hm0]; exact hc0
        have hcr := hsim.castVal hcs
        rw [hcr, opt_bind_some] at hwr
        rw [hcs, opt_bind_some]
        exact hfinish cv_s (castVal_valIn hinNext hcs) hwr
      | bitField base w _ =>
        simp only [hu] at hwr ⊢
        rw [valAsInt?_mapVal] at hwr
        rw [opt_bind_eq_some] at hwr; obtain ⟨cv, hbf, hwr⟩ := hwr
        have hmv : mapVal π cv = cv ∧ ValIn (· < ms.nextBlock) cv := by
          cases hv : valAsInt? v with
          | none => rw [hv] at hbf; cases hbf
          | some p =>
            rw [hv] at hbf; dsimp only [Option.bind] at hbf
            unfold bitFieldVal at hbf
            have hbody : ∀ k : IntKind,
                (guard (0 < w ∧ w ≤ k.bits) >>= fun _ =>
                  let v' : Int := if k.signed && 2 ^ (w - 1) ≤ bitFieldBits base w p.2
                    then (bitFieldBits base w p.2 : Int) - 2 ^ w else bitFieldBits base w p.2
                  pure (ofIntCast (if k.bits ≤ 32 ∧ (w < 32 ∨ k.signed) then .i32 else k) v')) = some cv →
                mapVal π cv = cv ∧ ValIn (· < ms.nextBlock) cv := by
              intro k hb'; rw [opt_guard_bind_eq_some] at hb'; obtain ⟨_, hb'⟩ := hb'; cases hb'; exact ⟨rfl, trivial⟩
            cases hbu : base.unqual with
            | bool => simp only [hbu, ↓reduceIte, opt_bind_some] at hbf; exact hbody .u8 hbf
            | _ =>
              simp only [hbu, Bool.false_eq_true, ↓reduceIte] at hbf
              rw [opt_bind_eq_some] at hbf; obtain ⟨k, _, hbf⟩ := hbf; exact hbody k hbf
        rw [hbf, opt_bind_some]
        exact hfinish cv hmv.2 (by rw [hmv.1]; exact hwr)
      | _ =>
        simp only [hu] at hwr ⊢
        exact hfinish v hinNext hwr
  obtain ⟨res_s, ms', hws⟩ := hms_ex
  obtain ⟨_, res_r1, mr1, hwr1, _, _, hsim1, hne1, hhid1, hlt1, hnxt1⟩ := hsim.writePlace href hinNext hws
  rw [hwr1, Option.some.injEq, Prod.mk.injEq] at hwr; rcases hwr with ⟨_, rfl⟩
  exact ⟨res_s, ms', hws, hsim1, hne1, hhid1, hlt1, hnxt1⟩

/-- Forward lifting of `pushCallParams` under `PoolMemSim`. -/
theorem PoolMemSim.pushCallParams_fwd {N : Nat} {hidden : BlockId → Prop} {tags : TypeEnv}
    {base : Nat → UInt64} :
    ∀ (idx : Nat) (ps : List (Param × Val)) (env : Env) (blks : List BlockId)
      {π : BlockPerm} {ms mr ms' : Mem} {callEnv : Env} {callBlks : List BlockId},
    PoolMemSim N π hidden ms mr →
    (∀ p v, (p, v) ∈ ps → ValIn (· < ms.nextBlock) v) →
    EnvIn (· < ms.nextBlock) env →
    (∀ b ∈ blks, N ≤ b) → (∀ b ∈ blks, ¬ hidden (π b)) → (∀ b ∈ blks, b < ms.nextBlock) →
    pushCallParams tags ms base idx ps env blks = some (callEnv, callBlks, ms') →
    ∃ π' mr',
      pushCallParams tags mr base idx (ps.map fun (p, v) => (p, mapVal π v))
        (mapEnv π env) (blks.map π) = some (mapEnv π' callEnv, callBlks.map π', mr') ∧
      (∀ b, b < ms.nextBlock → π' b = π b) ∧
      ms.nextBlock ≤ ms'.nextBlock ∧ mr.nextBlock ≤ mr'.nextBlock ∧
      (∀ b ∈ callBlks, N ≤ b) ∧ (∀ b ∈ callBlks, ¬ hidden (π' b)) ∧
      EnvIn (· < ms'.nextBlock) callEnv ∧ (∀ b ∈ callBlks, b < ms'.nextBlock) ∧
      PoolMemSim N π' hidden ms' mr' ∧
      (∀ r, r < mr.nextBlock → mr'.blocks r = mr.blocks r) ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
      (∀ r, r < N → mr'.blocks r = mr.blocks r)
  | _, [], _, _, π, ms, mr, ms', _, _, hsim, _, henv, hge, hvis, hblks, hp => by
    cases hp
    exact ⟨π, mr, rfl, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _, hge, hvis, henv, hblks,
      hsim, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | idx, (p, v) :: rest, env, blks, π, ms, mr, ms', callEnv, callBlks, hsim, hps, henv, hge, hvis, hblks, hp => by
    unfold pushCallParams at hp; dsimp only at hp
    split at hp
    · next hsz =>
      split at hp
      · next hal =>
        split at hp
        · next hba =>
          simp only [List.map_cons]
          unfold pushCallParams
          simp only [hsz, hal, hba, ↓reduceDIte]
          let sa := ms.alloc (max 1 (sizeofTy tags p.ty)) (max 1 (alignofTy tags p.ty)) .rw .stack
            (base idx) (fun _ => .undef) hsz hal hba
          let ra := mr.alloc (max 1 (sizeofTy tags p.ty)) (max 1 (alignofTy tags p.ty)) .rw .stack
            (base idx) (fun _ => .undef) hsz hal hba
          change (Sem.writeVal sa.2 sa.1 0 p.ty.stripConst v >>= fun m1 =>
            pushCallParams tags m1 base (idx + 1) rest ((p.name, sa.1, p.ty) :: env) (sa.1 :: blks)) =
            some (callEnv, callBlks, ms') at hp
          change ∃ π' mr', (Sem.writeVal ra.2 ra.1 0 p.ty.stripConst (mapVal π v) >>= fun m1 =>
            pushCallParams tags m1 base (idx + 1) (rest.map fun (p, v) => (p, mapVal π v))
              ((p.name, ra.1, p.ty) :: mapEnv π env) (ra.1 :: blks.map π)) =
            some (mapEnv π' callEnv, callBlks.map π', mr') ∧ _
          have hinit_eq : (fun _ : Nat => mapByte π MemByte.undef) = (fun _ : Nat => MemByte.undef) := rfl
          obtain ⟨hbs, hbr, hgeBs, hπBs, hnhBr, hagree1, hsim1, hne1, hhid1, hlt1⟩ :=
            hsim.alloc (init := fun _ => .undef) (fun _ => trivial) hsz hal hba (bs := sa.1) (br := ra.1) (ms' := sa.2) (mr' := ra.2) rfl (hinit_eq ▸ rfl)
          let π1 := π.redirect ms.nextBlock mr.nextBlock
          change ∀ b, b < ms.nextBlock → π1 b = π b at hagree1
          have hsaNxt : sa.2.nextBlock = ms.nextBlock + 1 := rfl
          have hraNxt : ra.2.nextBlock = mr.nextBlock + 1 := rfl
          have hvIn : ValIn (· < ms.nextBlock) v := hps p v (by simp)
          have hvIn1 : ValIn (· < sa.2.nextBlock) v := by
            cases v with | ptr b _ => exact Nat.lt_succ_of_lt hvIn | _ => trivial
          cases hw : Sem.writeVal sa.2 sa.1 0 p.ty.stripConst v with
          | none => rw [hw] at hp; cases hp
          | some ms2 =>
            rw [hw] at hp; simp only [Option.bind_eq_bind, Option.bind_some] at hp
            obtain ⟨_, mr2, hwr2, hsim2, hne2, hhid2, hlt2, hnxt2⟩ := hsim1.writeVal hvIn1 hw
            have hms2Nxt : ms2.nextBlock = sa.2.nextBlock := C99.Proof.writeVal_nextBlock hw
            have hmv1 : mapVal π1 v = mapVal π v := mapVal_agree hagree1 hvIn
            have hπsa : π1 sa.1 = ra.1 := by rw [hbs, hbr]; exact hπBs
            rw [hπsa, hmv1] at hwr2
            rw [hwr2]; simp only [Option.bind_eq_bind, Option.bind_some]
            have hrest_eq : rest.map (fun (p, v) => (p, mapVal π v)) =
                rest.map (fun (p, v) => (p, mapVal π1 v)) :=
              List.map_congr_left (fun q hm => by
                rcases q with ⟨q1, q2⟩
                exact congrArg (q1, ·) (mapVal_agree hagree1 (hps q1 q2 (by simp [hm]))).symm)
            have henv_eq : (p.name, ra.1, p.ty) :: mapEnv π env =
                mapEnv π1 ((p.name, sa.1, p.ty) :: env) := by
              change (p.name, ra.1, p.ty) :: mapEnv π env = (p.name, π1 sa.1, p.ty) :: mapEnv π1 env
              rw [hπsa, mapEnv_agree hagree1 henv]
            have hblks_eq : ra.1 :: blks.map π = (sa.1 :: blks).map π1 := by
              rw [List.map_cons, hπsa, ← mapList_agree hagree1 hblks]
            rw [hrest_eq, henv_eq, hblks_eq]
            have hps2 : ∀ q w, (q, w) ∈ rest → ValIn (· < ms2.nextBlock) w := fun q w hm => by
              rw [hms2Nxt, hsaNxt]; have := hps q w (by simp [hm])
              cases w with | ptr b _ => exact Nat.lt_succ_of_lt this | _ => trivial
            have henv2 : EnvIn (· < ms2.nextBlock) ((p.name, sa.1, p.ty) :: env) := fun x b t hm => by
              rw [hms2Nxt, hsaNxt]
              rcases List.mem_cons.mp hm with h1 | h2
              · cases h1; rw [hbs]; exact Nat.lt_succ_self _
              · exact Nat.lt_succ_of_lt (henv x b t h2)
            have hge2 : ∀ b ∈ sa.1 :: blks, N ≤ b := fun b hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hgeBs
              · exact hge b hm'
            have hvis2 : ∀ b ∈ sa.1 :: blks, ¬ hidden (π1 b) := fun b hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · rw [hπsa, hbr]; exact hnhBr
              · rw [hagree1 b (hblks b hm')]; exact hvis b hm'
            have hblks2 : ∀ b ∈ sa.1 :: blks, b < ms2.nextBlock := fun b hm => by
              rw [hms2Nxt, hsaNxt]
              rcases List.mem_cons.mp hm with rfl | hm'
              · rw [hbs]; exact Nat.lt_succ_self _
              · exact Nat.lt_succ_of_lt (hblks b hm')
            obtain ⟨π', mr', hpr, hagree2, hmsNxt', hmrNxt', hge', hvis', henv', hblks', hsim', hltMr2, hhid3, hlt3⟩ :=
              PoolMemSim.pushCallParams_fwd (idx + 1) rest ((p.name, sa.1, p.ty) :: env) (sa.1 :: blks)
                hsim2 hps2 henv2 hge2 hvis2 hblks2 hp
            refine ⟨π', mr', hpr,
              fun b hlt => (hagree2 b (by rw [hms2Nxt, hsaNxt]; exact Nat.lt_succ_of_lt hlt)).trans (hagree1 b hlt),
              by rw [hms2Nxt, hsaNxt] at hmsNxt'; exact Nat.le_trans (Nat.le_succ _) hmsNxt',
              by rw [hnxt2, hraNxt] at hmrNxt'; exact Nat.le_trans (Nat.le_succ _) hmrNxt',
              hge', hvis', henv', hblks', hsim', ?_,
              fun r hr => (hhid3 r hr).trans ((hhid2 r hr).trans (hhid1 r hr)),
              fun r hr => (hlt3 r hr).trans ((hlt2 r hr).trans (hlt1 r hr))⟩
            intro r hr
            have hr2 : r < mr2.nextBlock := by rw [hnxt2, hraNxt]; exact Nat.lt_succ_of_lt hr
            have hneR : r ≠ ra.1 := by rw [hbr]; exact Nat.ne_of_lt hr
            exact (hltMr2 r hr2).trans ((hne2 r (hπsa.symm ▸ hneR)).trans (hne1 r (Nat.ne_of_lt hr)))
        · cases hp
      · cases hp
    · cases hp

/-- Backward lifting of `pushCallParams` under `PoolMemSim`: when real `mr` succeeds with `base`,
shadow `ms` ALSO succeeds with the exact same `base`, preserving `PoolMemSim` and every block
`< mr.nextBlock`. -/
theorem PoolMemSim.pushCallParams_rev {N : Nat} {hidden : BlockId → Prop} {tags : TypeEnv}
    {base : Nat → UInt64} :
    ∀ (idx : Nat) (ps : List (Param × Val)) (env : Env) (blks : List BlockId)
      {π : BlockPerm} {ms mr mr' : Mem} {callEnv_r : Env} {callBlks_r : List BlockId},
    PoolMemSim N π hidden ms mr →
    (∀ p v, (p, v) ∈ ps → ValIn (· < ms.nextBlock) v) →
    EnvIn (· < ms.nextBlock) env →
    (∀ b ∈ blks, N ≤ b) → (∀ b ∈ blks, ¬ hidden (π b)) → (∀ b ∈ blks, b < ms.nextBlock) →
    pushCallParams tags mr base idx (ps.map fun (p, v) => (p, mapVal π v))
      (mapEnv π env) (blks.map π) = some (callEnv_r, callBlks_r, mr') →
    ∃ π' callEnv_s callBlks_s ms',
      pushCallParams tags ms base idx ps env blks = some (callEnv_s, callBlks_s, ms') ∧
      callEnv_r = mapEnv π' callEnv_s ∧ callBlks_r = callBlks_s.map π' ∧
      (∀ b, b < ms.nextBlock → π' b = π b) ∧
      ms.nextBlock ≤ ms'.nextBlock ∧ mr.nextBlock ≤ mr'.nextBlock ∧
      (∀ b ∈ callBlks_s, N ≤ b) ∧ (∀ b ∈ callBlks_s, ¬ hidden (π' b)) ∧
      EnvIn (· < ms'.nextBlock) callEnv_s ∧ (∀ b ∈ callBlks_s, b < ms'.nextBlock) ∧
      PoolMemSim N π' hidden ms' mr' ∧
      (∀ r, r < mr.nextBlock → mr'.blocks r = mr.blocks r) ∧
      (∀ r, hidden r → mr'.blocks r = mr.blocks r) ∧
      (∀ r, r < N → mr'.blocks r = mr.blocks r)
  | _, [], env, blks, π, ms, mr, mr', _, _, hsim, _, henv, hge, hvis, hblks, hp => by
    cases hp
    exact ⟨π, env, blks, ms, rfl, rfl, rfl, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _,
      hge, hvis, henv, hblks, hsim, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | idx, (p, v) :: rest, env, blks, π, ms, mr, mr', callEnv_r, callBlks_r, hsim, hps, henv, hge, hvis, hblks, hp => by
    simp only [List.map_cons] at hp
    unfold pushCallParams at hp; dsimp only at hp
    split at hp
    · next hsz =>
      split at hp
      · next hal =>
        split at hp
        · next hba =>
          unfold pushCallParams
          simp only [hsz, hal, hba, ↓reduceDIte]
          let sa := ms.alloc (max 1 (sizeofTy tags p.ty)) (max 1 (alignofTy tags p.ty)) .rw .stack
            (base idx) (fun _ => .undef) hsz hal hba
          let ra := mr.alloc (max 1 (sizeofTy tags p.ty)) (max 1 (alignofTy tags p.ty)) .rw .stack
            (base idx) (fun _ => .undef) hsz hal hba
          change (Sem.writeVal ra.2 ra.1 0 p.ty.stripConst (mapVal π v) >>= fun m1 =>
            pushCallParams tags m1 base (idx + 1) (rest.map fun (p, v) => (p, mapVal π v))
              ((p.name, ra.1, p.ty) :: mapEnv π env) (ra.1 :: blks.map π)) =
            some (callEnv_r, callBlks_r, mr') at hp
          change ∃ π' callEnv_s callBlks_s ms',
            (Sem.writeVal sa.2 sa.1 0 p.ty.stripConst v >>= fun m1 =>
              pushCallParams tags m1 base (idx + 1) rest ((p.name, sa.1, p.ty) :: env) (sa.1 :: blks)) =
            some (callEnv_s, callBlks_s, ms') ∧ _
          have hinit_eq : (fun _ : Nat => mapByte π MemByte.undef) = (fun _ : Nat => MemByte.undef) := rfl
          obtain ⟨hbs, hbr, hgeBs, hπBs, hnhBr, hagree1, hsim1, hne1, hhid1, hlt1⟩ :=
            hsim.alloc (init := fun _ => .undef) (fun _ => trivial) hsz hal hba (bs := sa.1) (br := ra.1) (ms' := sa.2) (mr' := ra.2) rfl (hinit_eq ▸ rfl)
          let π1 := π.redirect ms.nextBlock mr.nextBlock
          change ∀ b, b < ms.nextBlock → π1 b = π b at hagree1
          have hsaNxt : sa.2.nextBlock = ms.nextBlock + 1 := rfl
          have hraNxt : ra.2.nextBlock = mr.nextBlock + 1 := rfl
          have hvIn : ValIn (· < ms.nextBlock) v := hps p v (by simp)
          have hvIn1 : ValIn (· < sa.2.nextBlock) v := by
            cases v with | ptr b _ => exact Nat.lt_succ_of_lt hvIn | _ => trivial
          have hπsa : π1 sa.1 = ra.1 := by rw [hbs, hbr]; exact hπBs
          have hmv1 : mapVal π1 v = mapVal π v := mapVal_agree hagree1 hvIn
          cases hwr : Sem.writeVal ra.2 ra.1 0 p.ty.stripConst (mapVal π v) with
          | none => rw [hwr] at hp; cases hp
          | some mr2 =>
            rw [hwr] at hp; simp only [Option.bind_eq_bind, Option.bind_some] at hp
            have hsb : sa.2.blocks sa.1 = some ⟨max 1 (sizeofTy tags p.ty), max 1 (alignofTy tags p.ty),
                .rw, .stack, base idx, fun _ => .undef, hsz, hal, hba⟩ := by
              rw [hbs]; exact alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
            have hundef_r : ∀ rblk', ra.2.blocks (π1 sa.1) = some rblk' → ∀ i, rblk'.bytes i = .undef := by
              intro rblk' hrblk
              rw [hπsa, hbr, alloc_blocks_eq, Option.some.injEq] at hrblk
              subst rblk'; intro _; rfl
            obtain ⟨ms2, hws, hsim2, hne2, hhid2, hlt2, hnxt2⟩ :=
              hsim1.writeVal_rev_fresh hgeBs hsb hundef_r hvIn1 (by rw [hπsa, hmv1]; exact hwr)
            have hms2Nxt : ms2.nextBlock = sa.2.nextBlock := C99.Proof.writeVal_nextBlock hws
            have hrest_eq : rest.map (fun (p, v) => (p, mapVal π v)) =
                rest.map (fun (p, v) => (p, mapVal π1 v)) :=
              List.map_congr_left (fun q hm => by
                rcases q with ⟨q1, q2⟩
                exact congrArg (q1, ·) (mapVal_agree hagree1 (hps q1 q2 (by simp [hm]))).symm)
            have henv_eq : (p.name, ra.1, p.ty) :: mapEnv π env =
                mapEnv π1 ((p.name, sa.1, p.ty) :: env) := by
              change (p.name, ra.1, p.ty) :: mapEnv π env = (p.name, π1 sa.1, p.ty) :: mapEnv π1 env
              rw [hπsa, mapEnv_agree hagree1 henv]
            have hblks_eq : ra.1 :: blks.map π = (sa.1 :: blks).map π1 := by
              rw [List.map_cons, hπsa, ← mapList_agree hagree1 hblks]
            rw [hrest_eq, henv_eq, hblks_eq] at hp
            have hps2 : ∀ q w, (q, w) ∈ rest → ValIn (· < ms2.nextBlock) w := fun q w hm => by
              rw [hms2Nxt, hsaNxt]; have := hps q w (by simp [hm])
              cases w with | ptr b _ => exact Nat.lt_succ_of_lt this | _ => trivial
            have henv2 : EnvIn (· < ms2.nextBlock) ((p.name, sa.1, p.ty) :: env) := fun x b t hm => by
              rw [hms2Nxt, hsaNxt]
              rcases List.mem_cons.mp hm with h1 | h2
              · cases h1; rw [hbs]; exact Nat.lt_succ_self _
              · exact Nat.lt_succ_of_lt (henv x b t h2)
            have hge2 : ∀ b ∈ sa.1 :: blks, N ≤ b := fun b hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hgeBs
              · exact hge b hm'
            have hvis2 : ∀ b ∈ sa.1 :: blks, ¬ hidden (π1 b) := fun b hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · rw [hπsa, hbr]; exact hnhBr
              · rw [hagree1 b (hblks b hm')]; exact hvis b hm'
            have hblks2 : ∀ b ∈ sa.1 :: blks, b < ms2.nextBlock := fun b hm => by
              rw [hms2Nxt, hsaNxt]
              rcases List.mem_cons.mp hm with rfl | hm'
              · rw [hbs]; exact Nat.lt_succ_self _
              · exact Nat.lt_succ_of_lt (hblks b hm')
            obtain ⟨π', callEnv_s, callBlks_s, ms', hps', hceEq, hcbEq, hagree2, hmsNxt', hmrNxt',
              hge', hvis', henv', hblks', hsim', hltMr2, hhid3, hlt3⟩ :=
              PoolMemSim.pushCallParams_rev (idx + 1) rest ((p.name, sa.1, p.ty) :: env) (sa.1 :: blks)
                hsim2 hps2 henv2 hge2 hvis2 hblks2 hp
            refine ⟨π', callEnv_s, callBlks_s, ms', by rw [hws]; exact hps', hceEq, hcbEq,
              fun b hlt => (hagree2 b (by rw [hms2Nxt, hsaNxt]; exact Nat.lt_succ_of_lt hlt)).trans (hagree1 b hlt),
              by rw [hms2Nxt, hsaNxt] at hmsNxt'; exact Nat.le_trans (Nat.le_succ _) hmsNxt',
              by rw [hnxt2, hraNxt] at hmrNxt'; exact Nat.le_trans (Nat.le_succ _) hmrNxt',
              hge', hvis', henv', hblks', hsim', ?_,
              fun r hr => (hhid3 r hr).trans ((hhid2 r hr).trans (hhid1 r hr)),
              fun r hr => (hlt3 r hr).trans ((hlt2 r hr).trans (hlt1 r hr))⟩
            intro r hr
            have hr2 : r < mr2.nextBlock := by rw [hnxt2, hraNxt]; exact Nat.lt_succ_of_lt hr
            have hneR : r ≠ ra.1 := by rw [hbr]; exact Nat.ne_of_lt hr
            exact (hltMr2 r hr2).trans ((hne2 r (hπsa.symm ▸ hneR)).trans (hne1 r (Nat.ne_of_lt hr)))
        · cases hp
      · cases hp
    · cases hp

/-! ## 7. External String / Memchr / Writable / CString Transport under `PoolMemSim` -/

theorem PoolMemSim.strlenAt_eq {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {b : BlockId} {off : Int64} {len : Nat}
    (h : ms.strlenAt b off = some len) :
    mr.strlenAt (π b) off = some len := by
  unfold Mem.strlenAt at h ⊢
  cases hb : ms.blocks b with
  | none => rw [hb] at h; cases h
  | some sblk =>
    rw [hb] at h
    obtain ⟨_, rblk, hrb, hrel⟩ := hsim.blocks_some hb
    rw [hrb, opt_bind_some]
    rw [opt_bind_some] at h
    rw [opt_guard_bind_eq_some] at h; obtain ⟨hg, h⟩ := h
    have hg' : (0 ≤ off.toInt && off.toInt.toNat ≤ rblk.size) = true := by rw [hrel.size_eq]; exact hg
    rw [opt_guard_true hg', opt_bind_some]
    have hgo : ∀ k i, k = sblk.size - i →
        Mem.strlenAt.go sblk off.toInt.toNat i = some len →
        Mem.strlenAt.go rblk off.toInt.toNat i = some len := by
      intro k
      induction k with
      | zero =>
        intro i hk hg0
        unfold Mem.strlenAt.go at hg0
        have hge : ¬ (i < sblk.size) := by omega
        simp [hge] at hg0
      | succ k ih =>
        intro i hk hg0
        unfold Mem.strlenAt.go at hg0 ⊢
        have hlt : i < sblk.size := by omega
        have hlt' : i < rblk.size := by rw [hrel.size_eq]; exact hlt
        simp only [hlt, hlt', ↓reduceDIte] at hg0 ⊢
        cases hbi : sblk.bytes i with
        | byte u =>
          have hri : rblk.bytes i = .byte u := byteRefines_byte (hbi ▸ hrel.bytes_ref i)
          rw [hbi] at hg0; rw [hri]
          by_cases hu : u = 0
          · subst hu; exact hg0
          · split at hg0
            · rename_i heq; exact absurd (MemByte.byte.inj heq) hu
            · exact ih (i + 1) (by omega) hg0
            · cases hg0
        | _ => rw [hbi] at hg0; cases hg0
    exact hgo (sblk.size - off.toInt.toNat) off.toInt.toNat rfl h

theorem PoolMemSim.memchrStep_eq {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {b : BlockId} {off : Int64} {c : UInt8} {n : Nat} {ret : Val}
    (h : Libc.memchrStep ms b off c n = some ret) :
    Libc.memchrStep mr (π b) off c n = some (mapVal π ret) := by
  unfold Libc.memchrStep at h ⊢
  cases hb : ms.blocks b with
  | none => rw [hb] at h; cases h
  | some sblk =>
    rw [hb] at h
    obtain ⟨_, rblk, hrb, hrel⟩ := hsim.blocks_some hb
    rw [hrb, opt_bind_some]
    rw [opt_bind_some] at h
    rw [opt_guard_bind_eq_some] at h; obtain ⟨hg, h⟩ := h
    have hg' : (n < 2 ^ 64 && 0 ≤ off.toInt && off.toInt.toNat ≤ rblk.size) = true := by
      rw [hrel.size_eq]; exact hg
    dsimp only
    rw [opt_guard_true hg', opt_bind_some]
    have hgo : ∀ k i, k = n - i →
        Libc.memchrStep.go b off c n sblk off.toInt.toNat i = some ret →
        Libc.memchrStep.go (π b) off c n rblk off.toInt.toNat i = some (mapVal π ret) := by
      intro k
      induction k with
      | zero =>
        intro i hk hg0
        unfold Libc.memchrStep.go at hg0 ⊢
        have hge : ¬ (i < n) := by omega
        simp only [hge, ↓reduceDIte, Option.some.injEq] at hg0 ⊢
        subst hg0; rfl
      | succ k ih =>
        intro i hk hg0
        unfold Libc.memchrStep.go at hg0 ⊢
        have hlt : i < n := by omega
        simp only [hlt, ↓reduceDIte] at hg0 ⊢
        rw [hrel.size_eq]
        by_cases hread : off.toInt.toNat + i < sblk.size
        · rw [ite_eq_left hread] at hg0 ⊢
          cases hbi : sblk.bytes (off.toInt.toNat + i) with
          | byte u =>
            have hri : rblk.bytes (off.toInt.toNat + i) = .byte u := byteRefines_byte (hbi ▸ hrel.bytes_ref _)
            rw [hbi] at hg0; rw [hri]
            by_cases hu : (u == c) = true
            · simp only [hu, ↓reduceIte, Option.some.injEq] at hg0 ⊢; subst hg0; rfl
            · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hg0 ⊢
              exact ih (i + 1) (by omega) hg0
          | _ => rw [hbi] at hg0; cases hg0
        · rw [ite_eq_right hread] at hg0
          cases hg0
    exact hgo (n - 0) 0 rfl h

theorem PoolMemSim.cString_of_sim {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {v : Val} (h : CString ms v) :
    CString mr (mapVal π v) := by
  obtain ⟨b, off, len, origin, rfl, hlen, hc⟩ := h
  exact ⟨π b, off, len, origin, rfl, hsim.strlenAt_eq hlen, hc⟩

theorem PoolMemSim.writable_of_sim {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop} {ms mr : Mem}
    (hsim : PoolMemSim N π hidden ms mr) {b : BlockId} {off : Int64} {n : Nat}
    {origin : Option PtrOrigin} (hw : Writable ms (.ptr b off origin) n) :
    N ≤ b ∧ Writable mr (.ptr (π b) off origin) n := by
  obtain ⟨b', off', blk, _, hptr, hb, hperm, hin, hc⟩ := hw
  cases hptr
  have hge : N ≤ b := hsim.ge_N_of_rw hb hperm
  have hdec : decide (b < N) = false := by simp [Nat.not_lt.mpr hge]
  obtain ⟨_, rblk, hrb, hrel⟩ := hsim.blocks_some hb
  rw [hdec] at hrel
  exact ⟨hge, π b, off, rblk, origin, rfl, hrb, (hrel.perm_eq rfl).trans hperm, by rw [hrel.inBounds_eq]; exact hin, hc⟩

end Libpsl.Proof.Concurrency
