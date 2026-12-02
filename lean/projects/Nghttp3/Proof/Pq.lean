import Nghttp3.Code.lib.«nghttp3_pq.c»
import Nghttp3.Proof.RingbufAlloc
import SepLogic.PCM.AutoPCM

/-!
# `SepLogic.PCM` Verification of `lib/nghttp3_pq.c` (Part 1: Core + 9/12 Functions)

Defines the byte-granular separation-logic binary-heap invariant `PqInv` (separating the
pointer array `pq->q[0 .. length)` and intrusive `entry->index` slots from all surrounding
entry payloads so callers like `nghttp3_tnode` retain full ownership of sibling fields)
and proves **9 functions** (plus `nghttp3_max_unsigned_long_int`):

1. `nghttp3_max_unsigned_long_int` (`maxUlongSpec`, `max_ulong_body`)
2. `nghttp3_pq_init` (`pqInitSpec`, `pq_init_body`)
3. `nghttp3_pq_free` (`pqFreeSpec`, `pq_free_body`)
4. `nghttp3_pq_empty` (`pqEmptySpec`, `pq_empty_body`)
5. `nghttp3_pq_size` (`pqSizeSpec`, `pq_size_body`)
6. `nghttp3_pq_clear` (`pqClearSpec`, `pq_clear_body`)
7. `nghttp3_pq_top` (`pqTopSpec`, `pq_top_body`)
8. `swap` (`pqSwapSpec`, `pq_swap_body`)
9. `bubble_up` (`pqBubbleUpSpec`, `pq_bubble_up_body`)
10. `bubble_down` (`pqBubbleDownSpec`, `pq_bubble_down_body`)

Remaining 3 mutating APIs (`nghttp3_pq_push`, `nghttp3_pq_pop`, `nghttp3_pq_remove`) are
proved in `Nghttp3.Proof.PqOps`.
-/

namespace Nghttp3.Proof.Pq

open C99 Machine C99.Sem C99.Proof C99.Logic SepLogic.PCM
open Nghttp3.Lib.Pq Nghttp3.Proof Nghttp3.Proof.PCM Nghttp3.Proof.Ringbuf

/-! ## 1. Types, Struct Layouts, and Heap-Array / Entry Predicates -/

abbrev pqEntryTy : CTy := .typedef "nghttp3_pq_entry" (.structTy "nghttp3_pq_entry")
abbrev pqLessFnTy : CTy := .typedef "nghttp3_pq_less"
  (.fnPtr (.int .i32) [.ptr (.const_ pqEntryTy), .ptr (.const_ pqEntryTy)] false)
abbrev pqTy : CTy := .typedef "nghttp3_pq" (.structTy "nghttp3_pq")

/-- Field layouts for `struct nghttp3_pq` (40 bytes) and `struct nghttp3_pq_entry` (8 bytes). -/
structure PqLayout (tags : TypeEnv) : Prop where
  hQ        : fieldLayout? tags (.structTy "nghttp3_pq") "q" = some (0, .ptr (.ptr pqEntryTy))
  hMem      : fieldLayout? tags (.structTy "nghttp3_pq") "mem" = some (8, .ptr (.const_ ngMemTy))
  hLength   : fieldLayout? tags (.structTy "nghttp3_pq") "length" = some (16, sizeTy)
  hCapacity : fieldLayout? tags (.structTy "nghttp3_pq") "capacity" = some (24, sizeTy)
  hLess     : fieldLayout? tags (.structTy "nghttp3_pq") "less" = some (32, pqLessFnTy)
  hIndex    : fieldLayout? tags (.structTy "nghttp3_pq_entry") "index" = some (0, sizeTy)

theorem PqLayout.qTy {tags : TypeEnv} (L : PqLayout tags) :
    fieldLayout? tags pqTy "q" = some (0, .ptr (.ptr pqEntryTy)) := by
  simpa [fieldLayout?, CTy.unqual, pqTy] using L.hQ
theorem PqLayout.qConstTy {tags : TypeEnv} (L : PqLayout tags) :
    fieldLayout? tags (.const_ pqTy) "q" = some (0, .ptr (.ptr pqEntryTy)) := by
  simpa [fieldLayout?, CTy.unqual, pqTy] using L.hQ
theorem PqLayout.memTy {tags : TypeEnv} (L : PqLayout tags) :
    fieldLayout? tags pqTy "mem" = some (8, .ptr (.const_ ngMemTy)) := by
  simpa [fieldLayout?, CTy.unqual, pqTy] using L.hMem
theorem PqLayout.lengthTy {tags : TypeEnv} (L : PqLayout tags) :
    fieldLayout? tags pqTy "length" = some (16, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, pqTy] using L.hLength
theorem PqLayout.lengthConstTy {tags : TypeEnv} (L : PqLayout tags) :
    fieldLayout? tags (.const_ pqTy) "length" = some (16, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, pqTy] using L.hLength
theorem PqLayout.capacityTy {tags : TypeEnv} (L : PqLayout tags) :
    fieldLayout? tags pqTy "capacity" = some (24, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, pqTy] using L.hCapacity
theorem PqLayout.lessTy {tags : TypeEnv} (L : PqLayout tags) :
    fieldLayout? tags pqTy "less" = some (32, pqLessFnTy) := by
  simpa [fieldLayout?, CTy.unqual, pqTy] using L.hLess
theorem PqLayout.indexTy {tags : TypeEnv} (L : PqLayout tags) :
    fieldLayout? tags pqEntryTy "index" = some (0, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, pqEntryTy] using L.hIndex

/-- Pointer value for entry `(eb, eo)`. -/
def entryPtr (e : BlockId × Nat) : Val := .ptr e.1 (Int64.ofInt (e.2 : Int))

/-- Pure list swap of elements at indices `i` and `j`. -/
def listSwap (xs : List (BlockId × Nat)) (i j : Nat) : List (BlockId × Nat) :=
  (xs.set i (xs.getD j (0, 0))).set j (xs.getD i (0, 0))

theorem listSwap_length (xs : List (BlockId × Nat)) (i j : Nat) :
    (listSwap xs i j).length = xs.length := by
  simp [listSwap]

/-- Writable 5-field `nghttp3_pq` header (possibly uninitialized). -/
def PqFieldsAny (tags : TypeEnv) (b : BlockId) (o : Nat) : PProp :=
  PointsToAny tags b (o + 0) (.ptr (.ptr pqEntryTy)) ∗
  PointsToAny tags b (o + 8) (.ptr (.const_ ngMemTy)) ∗
  PointsToAny tags b (o + 16) sizeTy ∗
  PointsToAny tags b (o + 24) sizeTy ∗
  PointsToAny tags b (o + 32) pqLessFnTy

/-- Writable initialized 5-field `nghttp3_pq` header. -/
def PqFields (tags : TypeEnv) (b : BlockId) (o : Nat)
    (qV memV : Val) (len cap : Nat) (lessV : Val) : PProp :=
  PointsToRW tags b (o + 0) (.ptr (.ptr pqEntryTy)) qV ∗
  PointsToRW tags b (o + 8) (.ptr (.const_ ngMemTy)) memV ∗
  PointsToRW tags b (o + 16) sizeTy (.int .u64 (BitVec.ofNat 64 len)) ∗
  PointsToRW tags b (o + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
  PointsToRW tags b (o + 32) pqLessFnTy lessV

/-- Active prefix of `pq->q[baseIdx .. baseIdx + xs.length)` storing pointers to `xs`. -/
def PqPtrArray (tags : TypeEnv) (qB : BlockId) : Nat → List (BlockId × Nat) → PProp
  | _, [] => pemp
  | idx, e :: rest =>
      PointsToRW tags qB (idx * 8) (.ptr pqEntryTy) (entryPtr e) ∗
      PqPtrArray tags qB (idx + 1) rest

/-- Intrusive `entry->index` slots for every entry in `xs` starting at heap index `baseIdx`. -/
def PqEntries (tags : TypeEnv) : Nat → List (BlockId × Nat) → PProp
  | _, [] => pemp
  | idx, e :: rest =>
      ⌜e.2 + 8 < ptrDiffLimit⌝ ∗
      PointsToRW tags e.1 e.2 sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
      PqEntries tags (idx + 1) rest

/-- Pointer value for `pq->q` from `qB?`. -/
def pqQVal : Option (BlockId × BlockMeta) → Val
  | none => .null
  | some (qB, _) => .ptr qB 0

/-- Spatial ownership of `pq->q`'s backing heap block (prefix `PqPtrArray` + unused `Uninit` tail). -/
def PqArrayBuf (tags : TypeEnv) (qB? : Option (BlockId × BlockMeta))
    (cap : Nat) (xs : List (BlockId × Nat)) : PProp :=
  match qB? with
  | none => ⌜cap = 0 ∧ xs = []⌝
  | some (qB, bmQ) =>
      ⌜bmQ.perm = .rw ∧ bmQ.size = cap * 8 ∧ bmQ.kind = .heap ∧
       bmQ.baseAddr.toNat % 8 = 0 ∧ xs.length ≤ cap ∧ cap * 8 < ptrDiffLimit⌝ ∗
      Dealloc qB (cap * 8) .heap ∗
      BlockInfo qB bmQ ∗
      PqPtrArray tags qB 0 xs ∗
      Uninit qB (xs.length * 8) ((cap - xs.length) * 8)

/-- Full separation-logic invariant for a `nghttp3_pq` priority queue. -/
def PqInv (tags : TypeEnv) (memPred : BlockId → Nat → PProp)
    (pqB : BlockId) (pqO : Nat) (memB : BlockId) (memO : Nat)
    (qB? : Option (BlockId × BlockMeta)) (cap : Nat) (lessSym : String)
    (xs : List (BlockId × Nat)) : PProp :=
  ⌜pqO + 40 < ptrDiffLimit⌝ ∗
  memPred memB memO ∗
  PqFields tags pqB pqO (pqQVal qB?) (.ptr memB (Int64.ofInt (memO : Int))) xs.length cap (.fnPtr lessSym) ∗
  PqArrayBuf tags qB? cap xs ∗
  PqEntries tags 0 xs

/-- Compositional `PCMFnSpec` for the indirect comparator `pq->less(a, b)` preserving read-only `lessInv`. -/
def pqLessSpec (lessInv : PProp) : PCMFnSpec where
  paramTys := [.ptr (.const_ pqEntryTy), .ptr (.const_ pqEntryTy)]
  retTy := .int .i32
  ghost := Val × Val
  pre := fun g args => ⌜args = [g.1, g.2] ∧ (g.1 = .null ∨ ∃ b o, g.1 = .ptr b o) ∧
    (g.2 = .null ∨ ∃ b o, g.2 = .ptr b o)⌝ ∗ lessInv
  post := fun _ _ rv => ⌜∃ v : BitVec 32, rv = .int .i32 v⌝ ∗ lessInv

/-- Compositional `PCMFnSpec` for `nghttp3_mem_realloc(mem, ptr, newSz)` preserving `oldBytes` prefix. -/
def ngMemReallocSpec (memPred : BlockId → Nat → PProp) : PCMFnSpec where
  paramTys := [.ptr (.const_ ngMemTy), .ptr .void, sizeTy]
  retTy := .ptr .void
  ghost := BlockId × Nat × Val × Option (BlockId × Nat) × List MemByte × Nat
  pre := fun g args =>
    let (memB, memO, pV, oldB?, oldBytes, newSz) := g
    ⌜args = [.ptr memB (Int64.ofInt (memO : Int)), pV, .int .u64 (BitVec.ofNat 64 newSz)] ∧
     oldBytes.length ≤ newSz ∧ newSz < ptrDiffLimit ∧ 0 < newSz⌝ ∗
    memPred memB memO ∗
    match oldB? with
    | none => ⌜pV = .null ∧ oldBytes = []⌝
    | some (oldB, oldSz) =>
        ⌜pV = .ptr oldB 0 ∧ oldBytes.length ≤ oldSz ∧ oldSz < ptrDiffLimit⌝ ∗
        Dealloc oldB oldSz .heap ∗
        PointsToRaw oldB 0 Frac.full oldBytes ∗
        Uninit oldB oldBytes.length (oldSz - oldBytes.length)
  post := fun g _ rv =>
    let (memB, memO, pV, oldB?, oldBytes, newSz) := g
    memPred memB memO ∗
    por
      (⌜rv = .null⌝ ∗
        match oldB? with
        | none => ⌜pV = .null ∧ oldBytes = []⌝
        | some (oldB, oldSz) =>
            ⌜pV = .ptr oldB 0 ∧ oldBytes.length ≤ oldSz ∧ oldSz < ptrDiffLimit⌝ ∗
            Dealloc oldB oldSz .heap ∗
            PointsToRaw oldB 0 Frac.full oldBytes ∗
            Uninit oldB oldBytes.length (oldSz - oldBytes.length))
      (pexists fun newB => pexists fun bmNew =>
        ⌜rv = .ptr newB 0 ∧ bmNew.perm = .rw ∧ bmNew.size = newSz ∧ bmNew.kind = .heap ∧
         bmNew.baseAddr.toNat % 8 = 0 ∧ newSz < ptrDiffLimit⌝ ∗
        Dealloc newB newSz .heap ∗
        BlockInfo newB bmNew ∗
        PointsToRaw newB 0 Frac.full oldBytes ∗
        Uninit newB oldBytes.length (newSz - oldBytes.length))

/-! ## 2. Pure List Splitting & `PqPtrArray` / `PqEntries` Lemmas -/

private theorem list_split_at (xs : List (BlockId × Nat)) {i : Nat} (hi : i < xs.length) :
    xs = xs.take i ++ [xs.getD i (0, 0)] ++ xs.drop (i + 1) := by
  have hget : xs.getD i (0, 0) = xs[i] := by simp [List.getD, hi]
  rw [hget, List.append_assoc, List.cons_append, List.nil_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]

private theorem listSwap_getD_left (xs : List (BlockId × Nat)) {i j : Nat}
    (hij : i < j) (hj : j < xs.length) :
    (listSwap xs i j).getD i (0, 0) = xs.getD j (0, 0) := by
  have hi : i < xs.length := Nat.lt_trans hij hj
  have hlen : (listSwap xs i j).length = xs.length := listSwap_length xs i j
  rw [List.getD, List.getD, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj,
    Option.getD_some, Option.getD_some]
  simp only [listSwap, List.getElem_set_ne (Nat.ne_of_gt hij), List.getElem_set_self, List.getD,
    List.getElem?_eq_getElem hj, Option.getD_some]

private theorem listSwap_getD_right (xs : List (BlockId × Nat)) {i j : Nat}
    (hij : i < j) (hj : j < xs.length) :
    (listSwap xs i j).getD j (0, 0) = xs.getD i (0, 0) := by
  have hi : i < xs.length := Nat.lt_trans hij hj
  have hlen : (listSwap xs i j).length = xs.length := listSwap_length xs i j
  rw [List.getD, List.getD, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi,
    Option.getD_some, Option.getD_some]
  simp only [listSwap, List.getElem_set_self, List.getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem listSwap_take (xs : List (BlockId × Nat)) {i j : Nat} (hij : i < j) :
    (listSwap xs i j).take i = xs.take i := by
  apply List.ext_getElem
  · simp [listSwap, List.length_take]
  · intro k hk1 hk2
    simp only [List.getElem_take, listSwap]
    have hki : k < i := by simp [List.length_take] at hk2; omega
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]

private theorem listSwap_drop (xs : List (BlockId × Nat)) {i j : Nat} (hij : i < j) :
    (listSwap xs i j).drop (j + 1) = xs.drop (j + 1) := by
  apply List.ext_getElem
  · simp [listSwap, List.length_drop]
  · intro k hk1 hk2
    simp only [List.getElem_drop, listSwap]
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]

private theorem listSwap_mid (xs : List (BlockId × Nat)) {i j : Nat} (hij : i < j) :
    ((listSwap xs i j).drop (i + 1)).take (j - (i + 1)) = (xs.drop (i + 1)).take (j - (i + 1)) := by
  apply List.ext_getElem
  · simp [listSwap, List.length_take, List.length_drop]
  · intro k hk1 hk2
    simp only [List.getElem_take, List.getElem_drop, listSwap]
    have hkj : k < j - (i + 1) := by simp [List.length_take] at hk2; omega
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]

theorem PqPtrArray_append {tags : TypeEnv} {qB : BlockId} {base : Nat}
    (xs ys : List (BlockId × Nat)) :
    PqPtrArray tags qB base (xs ++ ys) ⊣⊢
      PqPtrArray tags qB base xs ∗ PqPtrArray tags qB (base + xs.length) ys := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.add_zero, PqPtrArray]
    exact (psep_emp_left _).symm
  | cons e rest ih =>
    simp only [List.cons_append, List.length_cons, PqPtrArray]
    have h1 := ih (base := base + 1)
    have hadd : base + 1 + rest.length = base + (rest.length + 1) := by omega
    rw [hadd] at h1
    intro h
    constructor
    · intro hx
      have hx' := psep_mono_right (fun _ hy => (h1 _).mp hy) _ hx
      exact (psep_assoc _ _ _).mpr _ hx'
    · intro hx
      have hx' := (psep_assoc _ _ _).mp _ hx
      exact psep_mono_right (fun _ hy => (h1 _).mpr hy) _ hx'

theorem PqEntries_append {tags : TypeEnv} {base : Nat}
    (xs ys : List (BlockId × Nat)) :
    PqEntries tags base (xs ++ ys) ⊣⊢
      PqEntries tags base xs ∗ PqEntries tags (base + xs.length) ys := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.add_zero, PqEntries]
    exact (psep_emp_left _).symm
  | cons e rest ih =>
    simp only [List.cons_append, List.length_cons, PqEntries]
    have h1 := ih (base := base + 1)
    have hadd : base + 1 + rest.length = base + (rest.length + 1) := by omega
    rw [hadd] at h1
    intro h
    constructor
    · intro hx
      have hx' := psep_mono_right (psep_mono_right (fun _ hy => (h1 _).mp hy)) _ hx
      exact (show (⌜e.2 + 8 < ptrDiffLimit⌝ ∗ PointsToRW tags e.1 e.2 sizeTy (.int .u64 (BitVec.ofNat 64 base)) ∗
          (PqEntries tags (base + 1) rest ∗ PqEntries tags (base + (rest.length + 1)) ys)) ⊢
          (⌜e.2 + 8 < ptrDiffLimit⌝ ∗ PointsToRW tags e.1 e.2 sizeTy (.int .u64 (BitVec.ofNat 64 base)) ∗
            PqEntries tags (base + 1) rest) ∗ PqEntries tags (base + (rest.length + 1)) ys by pcm_cancel) _ hx'
    · intro hx
      have hx' := (show (⌜e.2 + 8 < ptrDiffLimit⌝ ∗ PointsToRW tags e.1 e.2 sizeTy (.int .u64 (BitVec.ofNat 64 base)) ∗
            PqEntries tags (base + 1) rest) ∗ PqEntries tags (base + (rest.length + 1)) ys ⊢
          ⌜e.2 + 8 < ptrDiffLimit⌝ ∗ PointsToRW tags e.1 e.2 sizeTy (.int .u64 (BitVec.ofNat 64 base)) ∗
          (PqEntries tags (base + 1) rest ∗ PqEntries tags (base + (rest.length + 1)) ys) by pcm_cancel) _ hx
      exact psep_mono_right (psep_mono_right (fun _ hy => (h1 _).mpr hy)) _ hx'

/-- Hole predicate for `PqPtrArray` with slot `i` removed. -/
def PqPtrArrayHole (tags : TypeEnv) (qB : BlockId) (xs : List (BlockId × Nat)) (i : Nat) : PProp :=
  PqPtrArray tags qB 0 (xs.take i) ∗ PqPtrArray tags qB (i + 1) (xs.drop (i + 1))

theorem PqPtrArray_extract {tags : TypeEnv} {qB : BlockId} {xs : List (BlockId × Nat)} {i : Nat}
    (hi : i < xs.length) :
    PqPtrArray tags qB 0 xs ⊣⊢
      PointsToRW tags qB (i * 8) (.ptr pqEntryTy) (entryPtr (xs.getD i (0, 0))) ∗
      PqPtrArrayHole tags qB xs i := by
  have hsplit := list_split_at xs hi
  have hlen1 : (xs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have h1 := PqPtrArray_append (tags := tags) (qB := qB) (base := 0) (xs.take i) ([xs.getD i (0, 0)] ++ xs.drop (i + 1))
  have h2 := PqPtrArray_append (tags := tags) (qB := qB) (base := i) [xs.getD i (0, 0)] (xs.drop (i + 1))
  rw [Nat.zero_add, hlen1] at h1
  rw [List.length_singleton] at h2
  intro h
  have hEqL : PqPtrArray tags qB 0 xs h ↔ PqPtrArray tags qB 0 (xs.take i ++ ([xs.getD i (0, 0)] ++ xs.drop (i + 1))) h := by
    rw [← List.append_assoc, ← hsplit]
  rw [hEqL, h1 h, show (PqPtrArray tags qB 0 (xs.take i) ∗ PqPtrArray tags qB i ([xs.getD i (0, 0)] ++ xs.drop (i + 1))) h ↔
      (PqPtrArray tags qB 0 (xs.take i) ∗ (PqPtrArray tags qB i [xs.getD i (0, 0)] ∗ PqPtrArray tags qB (i + 1) (xs.drop (i + 1)))) h from
    ⟨psep_mono_right (fun _ hy => (h2 _).mp hy) _, psep_mono_right (fun _ hy => (h2 _).mpr hy) _⟩]
  unfold PqPtrArrayHole
  dsimp only [PqPtrArray]
  exact ⟨(show _ ⊢ _ by pcm_cancel) _, (show _ ⊢ _ by pcm_cancel) _⟩

theorem PqPtrArray_set {tags : TypeEnv} {qB : BlockId} {xs : List (BlockId × Nat)} {i : Nat}
    {e' : BlockId × Nat} (hi : i < xs.length) :
    PointsToRW tags qB (i * 8) (.ptr pqEntryTy) (entryPtr e') ∗ PqPtrArrayHole tags qB xs i ⊢
      PqPtrArray tags qB 0 (xs.set i e') := by
  have hlen : (xs.set i e').length = xs.length := List.length_set
  have hget : (xs.set i e').getD i (0, 0) = e' := by simp [List.getD, hlen, hi]
  have htake : (xs.set i e').take i = xs.take i := by rw [List.take_set_of_le (Nat.le_refl i)]
  have hdrop : (xs.set i e').drop (i + 1) = xs.drop (i + 1) := by rw [List.drop_set_of_lt (by omega)]
  have hhole : PqPtrArrayHole tags qB (xs.set i e') i = PqPtrArrayHole tags qB xs i := by
    unfold PqPtrArrayHole; rw [htake, hdrop]
  intro h hx
  have hE := PqPtrArray_extract (tags := tags) (qB := qB) (xs := xs.set i e') (i := i) (by omega) h
  rw [hget, hhole] at hE
  exact hE.mpr hx

/-- Hole predicate for `PqEntries` with entry `i` removed. -/
def PqEntriesHole (tags : TypeEnv) (xs : List (BlockId × Nat)) (i : Nat) : PProp :=
  PqEntries tags 0 (xs.take i) ∗ PqEntries tags (i + 1) (xs.drop (i + 1))

theorem PqEntries_extract {tags : TypeEnv} {xs : List (BlockId × Nat)} {i : Nat}
    (hi : i < xs.length) :
    PqEntries tags 0 xs ⊣⊢
      ⌜(xs.getD i (0, 0)).2 + 8 < ptrDiffLimit⌝ ∗
      PointsToRW tags (xs.getD i (0, 0)).1 (xs.getD i (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
      PqEntriesHole tags xs i := by
  have hsplit := list_split_at xs hi
  have hlen1 : (xs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have h1 := PqEntries_append (tags := tags) (base := 0) (xs.take i) ([xs.getD i (0, 0)] ++ xs.drop (i + 1))
  have h2 := PqEntries_append (tags := tags) (base := i) [xs.getD i (0, 0)] (xs.drop (i + 1))
  rw [Nat.zero_add, hlen1] at h1
  rw [List.length_singleton] at h2
  intro h
  have hEqL : PqEntries tags 0 xs h ↔ PqEntries tags 0 (xs.take i ++ ([xs.getD i (0, 0)] ++ xs.drop (i + 1))) h := by
    rw [← List.append_assoc, ← hsplit]
  rw [hEqL, h1 h, show (PqEntries tags 0 (xs.take i) ∗ PqEntries tags i ([xs.getD i (0, 0)] ++ xs.drop (i + 1))) h ↔
      (PqEntries tags 0 (xs.take i) ∗ (PqEntries tags i [xs.getD i (0, 0)] ∗ PqEntries tags (i + 1) (xs.drop (i + 1)))) h from
    ⟨psep_mono_right (fun _ hy => (h2 _).mp hy) _, psep_mono_right (fun _ hy => (h2 _).mpr hy) _⟩]
  unfold PqEntriesHole
  dsimp only [PqEntries]
  exact ⟨(show _ ⊢ _ by pcm_cancel) _, (show _ ⊢ _ by pcm_cancel) _⟩

theorem PqEntries_set {tags : TypeEnv} {xs : List (BlockId × Nat)} {i : Nat}
    {e' : BlockId × Nat} (hi : i < xs.length) :
    ⌜e'.2 + 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags e'.1 e'.2 sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
    PqEntriesHole tags xs i ⊢
      PqEntries tags 0 (xs.set i e') := by
  have hlen : (xs.set i e').length = xs.length := List.length_set
  have hget : (xs.set i e').getD i (0, 0) = e' := by simp [List.getD, hlen, hi]
  have htake : (xs.set i e').take i = xs.take i := by rw [List.take_set_of_le (Nat.le_refl i)]
  have hdrop : (xs.set i e').drop (i + 1) = xs.drop (i + 1) := by rw [List.drop_set_of_lt (by omega)]
  have hhole : PqEntriesHole tags (xs.set i e') i = PqEntriesHole tags xs i := by
    unfold PqEntriesHole; rw [htake, hdrop]
  intro h hx
  have hE := PqEntries_extract (tags := tags) (xs := xs.set i e') (i := i) (by omega) h
  rw [hget, hhole] at hE
  exact hE.mpr hx

/-- Two-slot hole predicate for `i < j < xs.length` in `PqPtrArray`. -/
def PqPtrArrayHole2 (tags : TypeEnv) (qB : BlockId) (xs : List (BlockId × Nat)) (i j : Nat) : PProp :=
  PqPtrArray tags qB 0 (xs.take i) ∗
  PqPtrArray tags qB (i + 1) ((xs.drop (i + 1)).take (j - (i + 1))) ∗
  PqPtrArray tags qB (j + 1) (xs.drop (j + 1))

theorem PqPtrArray_extract2_lt {tags : TypeEnv} {qB : BlockId} {xs : List (BlockId × Nat)} {i j : Nat}
    (hij : i < j) (hj : j < xs.length) :
    PqPtrArray tags qB 0 xs ⊣⊢
      PointsToRW tags qB (i * 8) (.ptr pqEntryTy) (entryPtr (xs.getD i (0, 0))) ∗
      PointsToRW tags qB (j * 8) (.ptr pqEntryTy) (entryPtr (xs.getD j (0, 0))) ∗
      PqPtrArrayHole2 tags qB xs i j := by
  have hi : i < xs.length := Nat.lt_trans hij hj
  have hE1 := PqPtrArray_extract (tags := tags) (qB := qB) (xs := xs) (i := i) hi
  let ys := xs.drop (i + 1)
  have hk : j - (i + 1) < ys.length := by simp [ys]; omega
  have hgetJ : ys.getD (j - (i + 1)) (0, 0) = xs.getD j (0, 0) := by
    simp [ys, List.getD, hj, show i + 1 + (j - (i + 1)) = j by omega]
  have hdrop2 : ys.drop (j - (i + 1) + 1) = xs.drop (j + 1) := by
    simp [ys, List.drop_drop]; congr 1; omega
  have hsplitY : ys = ys.take (j - (i + 1)) ++ ([xs.getD j (0, 0)] ++ xs.drop (j + 1)) := by
    rw [← List.append_assoc, ← hgetJ, ← hdrop2]; exact list_split_at ys hk
  have hlenT : (ys.take (j - (i + 1))).length = j - (i + 1) := List.length_take_of_le (Nat.le_of_lt hk)
  have ha1 := PqPtrArray_append (tags := tags) (qB := qB) (base := i + 1)
    (ys.take (j - (i + 1))) ([xs.getD j (0, 0)] ++ xs.drop (j + 1))
  have ha2 := PqPtrArray_append (tags := tags) (qB := qB) (base := j)
    [xs.getD j (0, 0)] (xs.drop (j + 1))
  rw [hlenT, show i + 1 + (j - (i + 1)) = j by omega] at ha1
  rw [List.length_singleton] at ha2
  have hY : PqPtrArray tags qB (i + 1) ys ⊣⊢
      PointsToRW tags qB (j * 8) (.ptr pqEntryTy) (entryPtr (xs.getD j (0, 0))) ∗
      (PqPtrArray tags qB (i + 1) (ys.take (j - (i + 1))) ∗ PqPtrArray tags qB (j + 1) (xs.drop (j + 1))) := by
    intro h
    have hEqY : PqPtrArray tags qB (i + 1) ys h ↔
        PqPtrArray tags qB (i + 1) (ys.take (j - (i + 1)) ++ ([xs.getD j (0, 0)] ++ xs.drop (j + 1))) h := by
      rw [← hsplitY]
    rw [hEqY, ha1 h]
    have hstep : (PqPtrArray tags qB (i + 1) (ys.take (j - (i + 1))) ∗
        PqPtrArray tags qB j ([xs.getD j (0, 0)] ++ xs.drop (j + 1))) h ↔
        (PqPtrArray tags qB (i + 1) (ys.take (j - (i + 1))) ∗
          (PqPtrArray tags qB j [xs.getD j (0, 0)] ∗ PqPtrArray tags qB (j + 1) (xs.drop (j + 1)))) h :=
      ⟨psep_mono_right (fun _ hy => (ha2 _).mp hy) _, psep_mono_right (fun _ hy => (ha2 _).mpr hy) _⟩
    rw [hstep]; dsimp only [PqPtrArray]
    exact ⟨(show _ ⊢ _ by pcm_cancel) _, (show _ ⊢ _ by pcm_cancel) _⟩
  have hYmp : PqPtrArray tags qB (i + 1) (xs.drop (i + 1)) ⊢
      PointsToRW tags qB (j * 8) (.ptr pqEntryTy) (entryPtr (xs.getD j (0, 0))) ∗
      (PqPtrArray tags qB (i + 1) ((xs.drop (i + 1)).take (j - (i + 1))) ∗ PqPtrArray tags qB (j + 1) (xs.drop (j + 1))) :=
    fun _ hy => (hY _).mp hy
  have hYmpr : PointsToRW tags qB (j * 8) (.ptr pqEntryTy) (entryPtr (xs.getD j (0, 0))) ∗
      (PqPtrArray tags qB (i + 1) ((xs.drop (i + 1)).take (j - (i + 1))) ∗ PqPtrArray tags qB (j + 1) (xs.drop (j + 1))) ⊢
      PqPtrArray tags qB (i + 1) (xs.drop (i + 1)) :=
    fun _ hy => (hY _).mpr hy
  intro h
  rw [hE1 h]
  unfold PqPtrArrayHole PqPtrArrayHole2
  constructor
  · intro hx
    have hx1 := psep_mono_right (psep_mono_right hYmp) _ hx
    exact (show _ ⊢ _ by pcm_cancel) _ hx1
  · intro hx
    have hx1 := (show _ ⊢ PointsToRW tags qB (i * 8) (.ptr pqEntryTy) (entryPtr (xs.getD i (0, 0))) ∗
      (PqPtrArray tags qB 0 (xs.take i) ∗
        (PointsToRW tags qB (j * 8) (.ptr pqEntryTy) (entryPtr (xs.getD j (0, 0))) ∗
          (PqPtrArray tags qB (i + 1) ((xs.drop (i + 1)).take (j - (i + 1))) ∗
            PqPtrArray tags qB (j + 1) (xs.drop (j + 1))))) by pcm_cancel) _ hx
    exact psep_mono_right (psep_mono_right hYmpr) _ hx1

theorem PqPtrArray_extract2_lt_mp {tags : TypeEnv} {qB : BlockId} {xs : List (BlockId × Nat)} {i j : Nat}
    (hij : i < j) (hj : j < xs.length) :
    PqPtrArray tags qB 0 xs ⊢
      PointsToRW tags qB (i * 8) (.ptr pqEntryTy) (entryPtr (xs.getD i (0, 0))) ∗
      PointsToRW tags qB (j * 8) (.ptr pqEntryTy) (entryPtr (xs.getD j (0, 0))) ∗
      PqPtrArrayHole2 tags qB xs i j :=
  fun _ hx => (PqPtrArray_extract2_lt hij hj _).mp hx

theorem PqPtrArray_extract2_lt_mpr {tags : TypeEnv} {qB : BlockId} {xs : List (BlockId × Nat)} {i j : Nat}
    (hij : i < j) (hj : j < xs.length) :
    PointsToRW tags qB (i * 8) (.ptr pqEntryTy) (entryPtr (xs.getD i (0, 0))) ∗
      PointsToRW tags qB (j * 8) (.ptr pqEntryTy) (entryPtr (xs.getD j (0, 0))) ∗
      PqPtrArrayHole2 tags qB xs i j ⊢
      PqPtrArray tags qB 0 xs :=
  fun _ hx => (PqPtrArray_extract2_lt hij hj _).mpr hx

theorem PqPtrArray_swap_lt {tags : TypeEnv} {qB : BlockId} {xs : List (BlockId × Nat)} {i j : Nat}
    (hij : i < j) (hj : j < xs.length) :
    PointsToRW tags qB (i * 8) (.ptr pqEntryTy) (entryPtr (xs.getD j (0, 0))) ∗
    PointsToRW tags qB (j * 8) (.ptr pqEntryTy) (entryPtr (xs.getD i (0, 0))) ∗
    PqPtrArrayHole2 tags qB xs i j ⊢
      PqPtrArray tags qB 0 (listSwap xs i j) := by
  have hlen : (listSwap xs i j).length = xs.length := listSwap_length xs i j
  have hgetI := listSwap_getD_left xs hij hj
  have hgetJ := listSwap_getD_right xs hij hj
  have hhole : PqPtrArrayHole2 tags qB (listSwap xs i j) i j = PqPtrArrayHole2 tags qB xs i j := by
    unfold PqPtrArrayHole2
    rw [listSwap_take xs hij, listSwap_mid xs hij, listSwap_drop xs hij]
  intro h hx
  have hE := PqPtrArray_extract2_lt (tags := tags) (qB := qB) (xs := listSwap xs i j) hij (by omega) h
  rw [hgetI, hgetJ, hhole] at hE
  exact hE.mpr hx

/-- Two-slot hole predicate for `i < j < xs.length` in `PqEntries`. -/
def PqEntriesHole2 (tags : TypeEnv) (xs : List (BlockId × Nat)) (i j : Nat) : PProp :=
  PqEntries tags 0 (xs.take i) ∗
  PqEntries tags (i + 1) ((xs.drop (i + 1)).take (j - (i + 1))) ∗
  PqEntries tags (j + 1) (xs.drop (j + 1))

theorem PqEntries_extract2_lt {tags : TypeEnv} {xs : List (BlockId × Nat)} {i j : Nat}
    (hij : i < j) (hj : j < xs.length) :
    PqEntries tags 0 xs ⊣⊢
      ⌜(xs.getD i (0, 0)).2 + 8 < ptrDiffLimit ∧ (xs.getD j (0, 0)).2 + 8 < ptrDiffLimit⌝ ∗
      PointsToRW tags (xs.getD i (0, 0)).1 (xs.getD i (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
      PointsToRW tags (xs.getD j (0, 0)).1 (xs.getD j (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
      PqEntriesHole2 tags xs i j := by
  have hi : i < xs.length := Nat.lt_trans hij hj
  have hE1 := PqEntries_extract (tags := tags) (xs := xs) (i := i) hi
  let ys := xs.drop (i + 1)
  have hk : j - (i + 1) < ys.length := by simp [ys]; omega
  have hgetJ : ys.getD (j - (i + 1)) (0, 0) = xs.getD j (0, 0) := by
    simp [ys, List.getD, hj, show i + 1 + (j - (i + 1)) = j by omega]
  have hdrop2 : ys.drop (j - (i + 1) + 1) = xs.drop (j + 1) := by
    simp [ys, List.drop_drop]; congr 1; omega
  have hsplitY : ys = ys.take (j - (i + 1)) ++ ([xs.getD j (0, 0)] ++ xs.drop (j + 1)) := by
    rw [← List.append_assoc, ← hgetJ, ← hdrop2]; exact list_split_at ys hk
  have hlenT : (ys.take (j - (i + 1))).length = j - (i + 1) := List.length_take_of_le (Nat.le_of_lt hk)
  have ha1 := PqEntries_append (tags := tags) (base := i + 1)
    (ys.take (j - (i + 1))) ([xs.getD j (0, 0)] ++ xs.drop (j + 1))
  have ha2 := PqEntries_append (tags := tags) (base := j)
    [xs.getD j (0, 0)] (xs.drop (j + 1))
  rw [hlenT, show i + 1 + (j - (i + 1)) = j by omega] at ha1
  rw [List.length_singleton] at ha2
  have hY : PqEntries tags (i + 1) ys ⊣⊢
      ⌜(xs.getD j (0, 0)).2 + 8 < ptrDiffLimit⌝ ∗
      PointsToRW tags (xs.getD j (0, 0)).1 (xs.getD j (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
      (PqEntries tags (i + 1) (ys.take (j - (i + 1))) ∗ PqEntries tags (j + 1) (xs.drop (j + 1))) := by
    intro h
    have hEqY : PqEntries tags (i + 1) ys h ↔
        PqEntries tags (i + 1) (ys.take (j - (i + 1)) ++ ([xs.getD j (0, 0)] ++ xs.drop (j + 1))) h := by
      rw [← hsplitY]
    rw [hEqY, ha1 h]
    have hstep : (PqEntries tags (i + 1) (ys.take (j - (i + 1))) ∗
        PqEntries tags j ([xs.getD j (0, 0)] ++ xs.drop (j + 1))) h ↔
        (PqEntries tags (i + 1) (ys.take (j - (i + 1))) ∗
          (PqEntries tags j [xs.getD j (0, 0)] ∗ PqEntries tags (j + 1) (xs.drop (j + 1)))) h :=
      ⟨psep_mono_right (fun _ hy => (ha2 _).mp hy) _, psep_mono_right (fun _ hy => (ha2 _).mpr hy) _⟩
    rw [hstep]; dsimp only [PqEntries]
    exact ⟨(show _ ⊢ _ by pcm_cancel) _, (show _ ⊢ _ by pcm_cancel) _⟩
  have hYmp : PqEntries tags (i + 1) (xs.drop (i + 1)) ⊢
      ⌜(xs.getD j (0, 0)).2 + 8 < ptrDiffLimit⌝ ∗
      PointsToRW tags (xs.getD j (0, 0)).1 (xs.getD j (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
      (PqEntries tags (i + 1) ((xs.drop (i + 1)).take (j - (i + 1))) ∗ PqEntries tags (j + 1) (xs.drop (j + 1))) :=
    fun _ hy => (hY _).mp hy
  have hYmpr : ⌜(xs.getD j (0, 0)).2 + 8 < ptrDiffLimit⌝ ∗
      PointsToRW tags (xs.getD j (0, 0)).1 (xs.getD j (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
      (PqEntries tags (i + 1) ((xs.drop (i + 1)).take (j - (i + 1))) ∗ PqEntries tags (j + 1) (xs.drop (j + 1))) ⊢
      PqEntries tags (i + 1) (xs.drop (i + 1)) :=
    fun _ hy => (hY _).mpr hy
  intro h
  rw [hE1 h]
  unfold PqEntriesHole PqEntriesHole2
  constructor
  · intro hx
    have hx1 := psep_mono_right (psep_mono_right (psep_mono_right hYmp)) _ hx
    exact (show _ ⊢ _ by
      refine (show _ ⊢ ⌜(xs.getD i (0, 0)).2 + 8 < ptrDiffLimit⌝ ∗
        (⌜(xs.getD j (0, 0)).2 + 8 < ptrDiffLimit⌝ ∗
          (PointsToRW tags (xs.getD i (0, 0)).1 (xs.getD i (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
           PointsToRW tags (xs.getD j (0, 0)).1 (xs.getD j (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
           (PqEntries tags 0 (xs.take i) ∗ PqEntries tags (i + 1) ((xs.drop (i + 1)).take (j - (i + 1))) ∗
            PqEntries tags (j + 1) (xs.drop (j + 1))))) by pcm_cancel).trans ?_
      refine ppure_sep_left fun h1 => ppure_sep_left fun h2 => ?_
      exact psep_pure_intro_left ⟨h1, h2⟩ (Entails.refl _)) _ hx1
  · intro hx
    have hx1 := (show _ ⊢
      ⌜(xs.getD i (0, 0)).2 + 8 < ptrDiffLimit⌝ ∗
      PointsToRW tags (xs.getD i (0, 0)).1 (xs.getD i (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
      (PqEntries tags 0 (xs.take i) ∗
        (⌜(xs.getD j (0, 0)).2 + 8 < ptrDiffLimit⌝ ∗
         PointsToRW tags (xs.getD j (0, 0)).1 (xs.getD j (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
         (PqEntries tags (i + 1) ((xs.drop (i + 1)).take (j - (i + 1))) ∗
          PqEntries tags (j + 1) (xs.drop (j + 1))))) by
      refine ppure_sep_left fun ⟨h1, h2⟩ => ?_
      refine psep_pure_intro_left h1 ?_
      refine (show _ ⊢
        PointsToRW tags (xs.getD i (0, 0)).1 (xs.getD i (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
        (PqEntries tags 0 (xs.take i) ∗
          (PointsToRW tags (xs.getD j (0, 0)).1 (xs.getD j (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
           (PqEntries tags (i + 1) ((xs.drop (i + 1)).take (j - (i + 1))) ∗
            PqEntries tags (j + 1) (xs.drop (j + 1))))) by pcm_cancel).trans ?_
      exact psep_mono_right (psep_mono_right (psep_pure_intro_left h2 (Entails.refl _)))) _ hx
    exact psep_mono_right (psep_mono_right (psep_mono_right hYmpr)) _ hx1

theorem PqEntries_swap_lt {tags : TypeEnv} {xs : List (BlockId × Nat)} {i j : Nat}
    (hij : i < j) (hj : j < xs.length) :
    ⌜(xs.getD i (0, 0)).2 + 8 < ptrDiffLimit ∧ (xs.getD j (0, 0)).2 + 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags (xs.getD j (0, 0)).1 (xs.getD j (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
    PointsToRW tags (xs.getD i (0, 0)).1 (xs.getD i (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
    PqEntriesHole2 tags xs i j ⊢
      PqEntries tags 0 (listSwap xs i j) := by
  have hlen : (listSwap xs i j).length = xs.length := listSwap_length xs i j
  have hgetI := listSwap_getD_left xs hij hj
  have hgetJ := listSwap_getD_right xs hij hj
  have hhole : PqEntriesHole2 tags (listSwap xs i j) i j = PqEntriesHole2 tags xs i j := by
    unfold PqEntriesHole2
    rw [listSwap_take xs hij, listSwap_mid xs hij, listSwap_drop xs hij]
  intro h hx
  have hE := PqEntries_extract2_lt (tags := tags) (xs := listSwap xs i j) hij (by omega) h
  rw [hgetI, hgetJ, hhole] at hE
  refine hE.mpr ?_
  exact (ppure_sep_left fun ⟨h1, h2⟩ => psep_pure_intro_left ⟨h2, h1⟩ (Entails.refl _)) h hx

/-- Convert `PqPtrArray` into `BlockInfo qB bmQ ∗ Uninit qB (base * 8) (xs.length * 8)`. -/
theorem PqPtrArray_to_uninit {tags : TypeEnv} {qB : BlockId} {bmQ : BlockMeta}
    (base : Nat) (xs : List (BlockId × Nat)) :
    BlockInfo qB bmQ ∗ PqPtrArray tags qB base xs ⊢
      BlockInfo qB bmQ ∗ Uninit qB (base * 8) (xs.length * 8) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul, PqPtrArray]
    exact psep_mono_right (Uninit_zero qB (base * 8)).mpr
  | cons e rest ih =>
    simp only [List.length_cons, PqPtrArray]
    have hsz : sizeofTy tags (.ptr pqEntryTy) = 8 := by unfold sizeofTy sizeofAux; rfl
    have hpt : BlockInfo qB bmQ ∗ PointsToRW tags qB (base * 8) (.ptr pqEntryTy) (entryPtr e) ⊢
        BlockInfo qB bmQ ∗ Uninit qB (base * 8) 8 := by
      refine (psep_mono_right PointsToRW.to_pointsToAny).trans ?_
      unfold PointsToAny
      refine (psep_exists_right _ _).mp.trans (pexists_elim fun bm' => ?_)
      refine (psep_left_comm _ _ _).mp.trans (ppure_sep_left fun _ => ?_)
      refine (psep_assoc _ _ _).mpr.trans ?_
      refine (psep_mono_left (BlockInfo_agree qB bmQ bm')).trans ?_
      refine (psep_assoc _ _ _).mp.trans (ppure_sep_left fun _ => ?_)
      rw [hsz]; exact Entails.refl _
    have h1 := ih (base + 1)
    calc BlockInfo qB bmQ ∗ (PointsToRW tags qB (base * 8) (.ptr pqEntryTy) (entryPtr e) ∗ PqPtrArray tags qB (base + 1) rest)
        ⊢ (BlockInfo qB bmQ ∗ PointsToRW tags qB (base * 8) (.ptr pqEntryTy) (entryPtr e)) ∗ PqPtrArray tags qB (base + 1) rest :=
          (psep_assoc _ _ _).mpr
      _ ⊢ (BlockInfo qB bmQ ∗ Uninit qB (base * 8) 8) ∗ PqPtrArray tags qB (base + 1) rest := psep_mono_left hpt
      _ ⊢ Uninit qB (base * 8) 8 ∗ (BlockInfo qB bmQ ∗ PqPtrArray tags qB (base + 1) rest) := by pcm_cancel
      _ ⊢ Uninit qB (base * 8) 8 ∗ (BlockInfo qB bmQ ∗ Uninit qB ((base + 1) * 8) (rest.length * 8)) := psep_mono_right h1
      _ ⊢ BlockInfo qB bmQ ∗ (Uninit qB (base * 8) 8 ∗ Uninit qB (base * 8 + 8) (rest.length * 8)) := by
          rw [show (base + 1) * 8 = base * 8 + 8 by omega]; pcm_cancel
      _ ⊢ BlockInfo qB bmQ ∗ Uninit qB (base * 8) (8 + rest.length * 8) :=
          psep_mono_right (Uninit_add qB (base * 8) 8 (rest.length * 8)).mpr
      _ ⊢ BlockInfo qB bmQ ∗ Uninit qB (base * 8) ((rest.length + 1) * 8) := by
          rw [show (rest.length + 1) * 8 = 8 + rest.length * 8 by omega]; exact Entails.refl _

/-- Exact raw byte encoding of a `PqPtrArray` (8 bytes per pointer entry). -/
def pqPtrBytes : List (BlockId × Nat) → List MemByte
  | [] => []
  | e :: rest => Mem.encodePtr e.1 (Int64.ofInt (e.2 : Int)) ++ pqPtrBytes rest

theorem pqPtrBytes_length (xs : List (BlockId × Nat)) :
    (pqPtrBytes xs).length = xs.length * 8 := by
  induction xs with
  | nil => rfl
  | cons e rest ih =>
    simp only [pqPtrBytes, List.length_append, List.length_cons, ih]
    have he : (Mem.encodePtr e.1 (Int64.ofInt (e.2 : Int))).length = 8 := rfl
    omega

theorem PqPtrArray_to_raw {tags : TypeEnv} {qB : BlockId} {bmQ : BlockMeta}
    (base : Nat) (xs : List (BlockId × Nat)) :
    BlockInfo qB bmQ ∗ PqPtrArray tags qB base xs ⊢
      BlockInfo qB bmQ ∗ PointsToRaw qB (base * 8) Frac.full (pqPtrBytes xs) := by
  induction xs generalizing base with
  | nil =>
    simp only [pqPtrBytes, PqPtrArray]
    exact psep_mono_right (PointsToRaw_nil qB (base * 8) Frac.full).mpr
  | cons e rest ih =>
    simp only [pqPtrBytes, PqPtrArray]
    have hpt : BlockInfo qB bmQ ∗ PointsToRW tags qB (base * 8) (.ptr pqEntryTy) (entryPtr e) ⊢
        BlockInfo qB bmQ ∗ PointsToRaw qB (base * 8) Frac.full (Mem.encodePtr e.1 (Int64.ofInt (e.2 : Int))) := by
      unfold PointsToRW PointsTo
      refine (psep_exists_right _ _).mp.trans (pexists_elim fun bm1 => ?_)
      refine (psep_left_comm _ _ _).mp.trans (ppure_sep_left fun _ => ?_)
      refine (psep_assoc _ _ _).mpr.trans ((psep_mono_left (BlockInfo_agree qB bmQ bm1)).trans ?_)
      refine (psep_assoc _ _ _).mp.trans (ppure_sep_left fun _ => ?_)
      refine (psep_exists_right _ _).mp.trans (pexists_elim fun bm2 => ?_)
      refine (psep_exists_right _ _).mp.trans (pexists_elim fun bs => ?_)
      refine (psep_left_comm _ _ _).mp.trans (ppure_sep_left fun ⟨henc, _, _⟩ => ?_)
      have hbs : bs = Mem.encodePtr e.1 (Int64.ofInt (e.2 : Int)) := by
        change encodeTyped? (.ptr pqEntryTy) (.ptr e.1 (Int64.ofInt (e.2 : Int))) = some bs at henc
        unfold encodeTyped? at henc; injection henc with h; exact h.symm
      rw [hbs]
      refine (psep_assoc _ _ _).mpr.trans ((psep_mono_left (BlockInfo_agree qB bmQ bm2)).trans ?_)
      refine (psep_assoc _ _ _).mp.trans (ppure_sep_left fun _ => Entails.refl _)
    have h1 := ih (base + 1)
    have hlenE : (Mem.encodePtr e.1 (Int64.ofInt (e.2 : Int))).length = 8 := rfl
    calc BlockInfo qB bmQ ∗ (PointsToRW tags qB (base * 8) (.ptr pqEntryTy) (entryPtr e) ∗ PqPtrArray tags qB (base + 1) rest)
        ⊢ (BlockInfo qB bmQ ∗ PointsToRW tags qB (base * 8) (.ptr pqEntryTy) (entryPtr e)) ∗ PqPtrArray tags qB (base + 1) rest :=
          (psep_assoc _ _ _).mpr
      _ ⊢ (BlockInfo qB bmQ ∗ PointsToRaw qB (base * 8) Frac.full (Mem.encodePtr e.1 (Int64.ofInt (e.2 : Int)))) ∗
            PqPtrArray tags qB (base + 1) rest := psep_mono_left hpt
      _ ⊢ PointsToRaw qB (base * 8) Frac.full (Mem.encodePtr e.1 (Int64.ofInt (e.2 : Int))) ∗
            (BlockInfo qB bmQ ∗ PqPtrArray tags qB (base + 1) rest) := by pcm_cancel
      _ ⊢ PointsToRaw qB (base * 8) Frac.full (Mem.encodePtr e.1 (Int64.ofInt (e.2 : Int))) ∗
            (BlockInfo qB bmQ ∗ PointsToRaw qB ((base + 1) * 8) Frac.full (pqPtrBytes rest)) := psep_mono_right h1
      _ ⊢ BlockInfo qB bmQ ∗
            (PointsToRaw qB (base * 8) Frac.full (Mem.encodePtr e.1 (Int64.ofInt (e.2 : Int))) ∗
             PointsToRaw qB (base * 8 + (Mem.encodePtr e.1 (Int64.ofInt (e.2 : Int))).length) Frac.full (pqPtrBytes rest)) := by
          rw [hlenE, show (base + 1) * 8 = base * 8 + 8 by omega]; pcm_cancel
      _ ⊢ BlockInfo qB bmQ ∗ PointsToRaw qB (base * 8) Frac.full (Mem.encodePtr e.1 (Int64.ofInt (e.2 : Int)) ++ pqPtrBytes rest) :=
          psep_mono_right (PointsToRaw_append qB (base * 8) Frac.full _ _).mpr

theorem PqPtrArray_of_raw {tags : TypeEnv} {qB : BlockId} {bmQ : BlockMeta}
    (hrw : bmQ.perm = .rw) (hal : bmQ.baseAddr.toNat % 8 = 0)
    (base : Nat) (xs : List (BlockId × Nat)) (hbd : (base + xs.length) * 8 ≤ bmQ.size) :
    BlockInfo qB bmQ ∗ PointsToRaw qB (base * 8) Frac.full (pqPtrBytes xs) ⊢
      BlockInfo qB bmQ ∗ PqPtrArray tags qB base xs := by
  induction xs generalizing base with
  | nil =>
    simp only [pqPtrBytes, PqPtrArray]
    exact psep_mono_right (PointsToRaw_nil qB (base * 8) Frac.full).mp
  | cons e rest ih =>
    simp only [pqPtrBytes, PqPtrArray, List.length_cons] at hbd ⊢
    have hlenE : (Mem.encodePtr e.1 (Int64.ofInt (e.2 : Int))).length = 8 := rfl
    have halE : (bmQ.baseAddr.toNat + base * 8) % alignofTy tags (.ptr pqEntryTy) = 0 := by
      have ha : alignofTy tags (.ptr pqEntryTy) = 8 := by unfold alignofTy alignofAux; rfl
      rw [ha]; omega
    have hpt : BlockInfo qB bmQ ∗ PointsToRaw qB (base * 8) Frac.full (Mem.encodePtr e.1 (Int64.ofInt (e.2 : Int))) ⊢
        BlockInfo qB bmQ ∗ PointsToRW tags qB (base * 8) (.ptr pqEntryTy) (entryPtr e) := by
      refine (psep_mono_left (BlockInfo_dup_equiv qB bmQ).mpr).trans ?_
      refine (psep_assoc _ _ _).mp.trans (psep_mono_right ?_)
      unfold PointsToRW PointsTo
      refine pexists_intro bmQ (psep_pure_intro_left hrw ?_)
      refine (psep_mono_left (BlockInfo_dup_equiv qB bmQ).mpr).trans ?_
      refine (psep_assoc _ _ _).mp.trans (psep_mono_right ?_)
      refine pexists_intro bmQ (pexists_intro (Mem.encodePtr e.1 (Int64.ofInt (e.2 : Int))) ?_)
      refine psep_pure_intro_left ⟨?_, halE, by omega⟩ (Entails.refl _)
      change encodeTyped? (.ptr pqEntryTy) (.ptr e.1 (Int64.ofInt (e.2 : Int))) =
        some (Mem.encodePtr e.1 (Int64.ofInt (e.2 : Int)))
      rfl
    have h1 := ih (base + 1) (by omega)
    calc BlockInfo qB bmQ ∗ PointsToRaw qB (base * 8) Frac.full (Mem.encodePtr e.1 (Int64.ofInt (e.2 : Int)) ++ pqPtrBytes rest)
        ⊢ BlockInfo qB bmQ ∗ (PointsToRaw qB (base * 8) Frac.full (Mem.encodePtr e.1 (Int64.ofInt (e.2 : Int))) ∗
            PointsToRaw qB (base * 8 + (Mem.encodePtr e.1 (Int64.ofInt (e.2 : Int))).length) Frac.full (pqPtrBytes rest)) :=
          psep_mono_right (PointsToRaw_append qB (base * 8) Frac.full _ _).mp
      _ ⊢ (BlockInfo qB bmQ ∗ PointsToRaw qB (base * 8) Frac.full (Mem.encodePtr e.1 (Int64.ofInt (e.2 : Int)))) ∗
            PointsToRaw qB ((base + 1) * 8) Frac.full (pqPtrBytes rest) := by
          rw [hlenE, show base * 8 + 8 = (base + 1) * 8 by omega]; pcm_cancel
      _ ⊢ (BlockInfo qB bmQ ∗ PointsToRW tags qB (base * 8) (.ptr pqEntryTy) (entryPtr e)) ∗
            PointsToRaw qB ((base + 1) * 8) Frac.full (pqPtrBytes rest) := psep_mono_left hpt
      _ ⊢ PointsToRW tags qB (base * 8) (.ptr pqEntryTy) (entryPtr e) ∗
            (BlockInfo qB bmQ ∗ PointsToRaw qB ((base + 1) * 8) Frac.full (pqPtrBytes rest)) := by pcm_cancel
      _ ⊢ PointsToRW tags qB (base * 8) (.ptr pqEntryTy) (entryPtr e) ∗
            (BlockInfo qB bmQ ∗ PqPtrArray tags qB (base + 1) rest) := psep_mono_right h1
      _ ⊢ BlockInfo qB bmQ ∗ (PointsToRW tags qB (base * 8) (.ptr pqEntryTy) (entryPtr e) ∗ PqPtrArray tags qB (base + 1) rest) := by
          pcm_cancel

/-! ## 3. Shared Low-Level Stepping Helpers -/

theorem elim_pure_right {m : Mem} {R : PProp} {P : Prop} {F : Heaplet}
    (hs : PCMSt m (R ∗ ⌜P⌝) F) : P ∧ PCMSt m R F :=
  (hs.conseq (psep_comm _ _).mp).elim_pure_left

theorem elim_or_right {m : Mem} {R P Q : PProp} {F : Heaplet}
    (hs : PCMSt m (R ∗ por P Q) F) : PCMSt m (R ∗ P) F ∨ PCMSt m (R ∗ Q) F := by
  obtain ⟨h, ⟨h1, h2, hc, rfl, hR, hPQ⟩, hcF, hv⟩ := hs
  rcases hPQ with hP | hQ
  · exact Or.inl ⟨_, ⟨h1, h2, hc, rfl, hR, hP⟩, hcF, hv⟩
  · exact Or.inr ⟨_, ⟨h1, h2, hc, rfl, hR, hQ⟩, hcF, hv⟩

theorem elim_exists_right {α : Type} {m : Mem} {R : PProp} {P : α → PProp} {F : Heaplet}
    (hs : PCMSt m (R ∗ pexists P) F) : ∃ x, PCMSt m (R ∗ P x) F := by
  obtain ⟨h, ⟨h1, h2, hc, rfl, hR, x, hPx⟩, hcF, hv⟩ := hs
  exact ⟨x, _, ⟨h1, h2, hc, rfl, hR, hPx⟩, hcF, hv⟩

theorem pointsToRW_ptr_live_size {tags : TypeEnv} {m : Mem} {b : BlockId} {bm : BlockMeta} {o : Nat}
    {el : CTy} {v : Val} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (BlockInfo b bm ∗ PointsToRW tags b o (.ptr el) v ∗ R) F) :
    ∃ blk, m.blocks b = some blk ∧ blk.size = bm.size := by
  obtain ⟨h, ⟨h1, h2, hc1, rfl, rfl, h2p⟩, hcF, hv⟩ := hs
  have hsub := ((Heaplet.ValidIn.op_iff hcF).mp hv).1
  have hv1 := ((Heaplet.ValidIn.op_iff hc1).mp hsub).1
  have hmeta := hv1.2.1 b bm (by simp [Heaplet.metaOnly])
  have hread : readVal tags m b (Int64.ofInt (o : Int)) (.ptr el) = some v :=
    PCMSt.readPointsToRW rfl
      (PCMSt.conseq (⟨_, ⟨_, _, hc1, rfl, rfl, h2p⟩, hcF, hv⟩ : PCMSt m (BlockInfo b bm ∗ PointsToRW tags b o (.ptr el) v ∗ R) F)
        (show _ ⊢ PointsToRW tags b o (.ptr el) v ∗ (BlockInfo b bm ∗ R) by pcm_cancel))
  have hbSome : ∃ blk, m.blocks b = some blk := by
    unfold readVal at hread
    cases hmb : m.blocks b with
    | none => simp [CTy.unqual, Mem.readBytes, hmb, bind, Option.bind] at hread
    | some blk => exact ⟨blk, rfl⟩
  obtain ⟨blk, hb⟩ := hbSome
  have hbm := hmeta.2 blk hb
  exact ⟨blk, hb, by cases hbm; rfl⟩

theorem coerce_ptr_ptr {m : Mem} {el1 el1' el2 el2' : CTy} {p1 p2 : Val}
    (h1 : p1 = .null ∨ ∃ b o, p1 = .ptr b o)
    (h2 : p2 = .null ∨ ∃ b o, p2 = .ptr b o) :
    coerceCallArgs m [.ptr el1, .ptr el2] false [(p1, .ptr el1'), (p2, .ptr el2')] = some [p1, p2] := by
  rcases h1 with rfl | ⟨b1, o1, rfl⟩ <;> rcases h2 with rfl | ⟨b2, o2, rfl⟩ <;> rfl

theorem coerce_ptr_u64_u64 {m : Mem} {el1 el1' : CTy} {p1 : Val} {a b : BitVec 64} {ta tb : CTy}
    (h1 : p1 = .null ∨ ∃ x o, p1 = .ptr x o) :
    coerceCallArgs m [.ptr el1, sizeTy, sizeTy] false [(p1, .ptr el1'), (.int .u64 a, ta), (.int .u64 b, tb)] =
      some [p1, .int .u64 a, .int .u64 b] := by
  have hc1 : castVal m (.ptr el1) p1 = some p1 := by rcases h1 with rfl | ⟨x, o, rfl⟩ <;> rfl
  have hcA : castVal m sizeTy (.int .u64 a) = some (.int .u64 a) := by
    change some (Val.int .u64 (BitVec.ofInt 64 (a.toNat : Int))) = some (.int .u64 a)
    apply Option.some_inj.mpr; apply val_u64_congr
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; have := a.isLt; omega
  have hcB : castVal m sizeTy (.int .u64 b) = some (.int .u64 b) := by
    change some (Val.int .u64 (BitVec.ofInt 64 (b.toNat : Int))) = some (.int .u64 b)
    apply Option.some_inj.mpr; apply val_u64_congr
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; have := b.isLt; omega
  change (do let v1 ← castVal m (.ptr el1) p1
             let v2 ← castVal m sizeTy (.int .u64 a)
             let v3 ← castVal m sizeTy (.int .u64 b)
             pure [v1, v2, v3]) = some [p1, .int .u64 a, .int .u64 b]
  rw [hc1, hcA, hcB]; rfl

theorem evalPtrAdd_pq_q {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {qB : BlockId} {blk : Block} {idx : Nat}
    (hb : m.blocks qB = some blk) (hle : idx * 8 ≤ blk.size) :
    evalPtrAdd cfg tags m (.ptr qB 0) (.ptr pqEntryTy) (idx : Int) =
      some (.ptr qB (Int64.ofInt ((idx * 8 : Nat) : Int))) := by
  unfold evalPtrAdd
  by_cases h0 : idx = 0
  · subst h0
    have hz : Int64.ofInt (((0 * 8 : Nat) : Int)) = 0 := rfl
    rw [hz]; cases cfg.allowAddZeroAny <;> simp [hb]
  · have hne : ((idx : Int) == 0) = false := beq_false_of_ne (by omega)
    have hsz : sizeofTy tags (.ptr pqEntryTy) = 8 := by unfold sizeofTy sizeofAux; rfl
    have h0to : (0 : Int64).toInt = 0 := rfl
    simp only [hne, hb, hsz, h0to]
    have h1 : (0 : Int) + (idx : Int) * max 1 ((8 : Nat) : Int) = ((idx * 8 : Nat) : Int) := by
      have hm : max (1 : Int) ((8 : Nat) : Int) = 8 := rfl
      rw [hm]; omega
    rw [h1]
    have hlo : (0 : Int) ≤ ((idx * 8 : Nat) : Int) := Int.natCast_nonneg _
    have hhi : ((idx * 8 : Nat) : Int) ≤ (blk.size : Int) := Int.ofNat_le.mpr hle
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hlo, hhi, decide_true, Bool.and_self,
      guard_true, bind, Option.bind, pure, Pure.pure]

private theorem mem_freeStack_append (m : Mem) (xs ys : List BlockId) :
    (m.freeStack xs).freeStack ys = m.freeStack (xs ++ ys) := by
  cases m with
  | mk blocks nextBlock fresh =>
    simp only [Mem.freeStack, Mem.mk.injEq, and_true]
    funext b
    by_cases hx : b ∈ xs <;> by_cases hy : b ∈ ys <;> simp [hx, hy]
    cases hmb : blocks b with
    | none => simp
    | some blk => by_cases hst : blk.kind = .stack <;> simp [hst]

private theorem freeStack_3_slots {tags : TypeEnv} {m : Mem} {b1 b2 b3 : BlockId}
    {t1 t2 t3 : CTy} {v1 v2 v3 : Val} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (StackSlot tags b1 t1 v1 ∗ StackSlot tags b2 t2 v2 ∗ StackSlot tags b3 t3 v3 ∗ R) F) :
    PCMSt (m.freeStack [b1, b2, b3]) R F := by
  apply PCMSt.freeStack_step_slot hs
  intro h1
  apply PCMSt.freeStack_step_slot h1
  intro h2
  apply PCMSt.freeStack_step_slot h2
  intro h3
  exact PCMSt.freeStack_empty h3

/-- Step `pq->q[idx]` as rvalue when `PointsToRW` for slot `idx` and `BlockInfo qB bmQ` are held. -/
theorem wp_index_pq_q_rval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {qB : BlockId} {bmQ : BlockMeta} {idx : Nat} {eV : Val} {tIdx : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hidx64 : idx < 2 ^ 64)
    (hle : idx * 8 ≤ bmQ.size)
    (hnomod : mods.conflicts qB (Int64.ofInt ((idx * 8 : Nat) : Int)) 8 = false)
    (hs : PCMSt m (BlockInfo qB bmQ ∗ PointsToRW prog.tags qB (idx * 8) (.ptr pqEntryTy) eV ∗ R) F)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval eV (.ptr pqEntryTy)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 (BitVec.ofNat 64 idx)) tIdx)
        (.indexIdxF .rval (.ptr qB 0) (.ptr (.ptr pqEntryTy)) :: fs)) ctx mods) env blks m os k) Φ := by
  have hszP : sizeofTy prog.tags (.ptr pqEntryTy) = 8 := by unfold sizeofTy sizeofAux; rfl
  obtain ⟨blk, hb, hszEq⟩ := pointsToRW_ptr_live_size hs
  have hpa := evalPtrAdd_pq_q (cfg := cfg) (tags := prog.tags) (idx := idx) hb (by omega)
  have hread : readVal prog.tags m qB (Int64.ofInt ((idx * 8 : Nat) : Int)) (.ptr pqEntryTy) = some eV :=
    PCMSt.readPointsToRW rfl (hs.conseq (show _ ⊢ PointsToRW prog.tags qB (idx * 8) (.ptr pqEntryTy) eV ∗ (BlockInfo qB bmQ ∗ R) by pcm_cancel))
  have hrp : readPlace prog.tags m mods .rval qB (Int64.ofInt ((idx * 8 : Nat) : Int)) (.ptr pqEntryTy) =
      some (.rval eV (.ptr pqEntryTy)) := by
    unfold readPlace
    simp only [CTy.unqual, CTy.decay, hszP, hnomod, Bool.not_false, guard_true, hread, Option.map_some, bind, Option.bind]
  have hbv : (BitVec.ofNat 64 idx).toNat = idx := bv64_ofNat_toNat hidx64
  refine WP.of_exprPure ?_ hk
  simp only [stepExprPure, CTy.unqual, valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte,
    bind, Option.bind, pure, Pure.pure]
  dsimp only [IntKind.bits]
  rw [hbv, hpa]; dsimp only; rw [hrp]

/-- Step `pq->q[idx]` as lvalue when `BlockInfo qB bmQ` and a live slot `PointsToRW` are held. -/
theorem wp_index_pq_q_lval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {qB : BlockId} {bmQ : BlockMeta} {idx o0 : Nat} {e0 : Val} {tIdx : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hidx64 : idx < 2 ^ 64)
    (hle : idx * 8 ≤ bmQ.size)
    (hs : PCMSt m (BlockInfo qB bmQ ∗ PointsToRW prog.tags qB o0 (.ptr pqEntryTy) e0 ∗ R) F)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.lval qB (Int64.ofInt ((idx * 8 : Nat) : Int)) (.ptr pqEntryTy)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 (BitVec.ofNat 64 idx)) tIdx)
        (.indexIdxF .lval (.ptr qB 0) (.ptr (.ptr pqEntryTy)) :: fs)) ctx mods) env blks m os k) Φ := by
  obtain ⟨blk, hb, hszEq⟩ := pointsToRW_ptr_live_size hs
  have hpa := evalPtrAdd_pq_q (cfg := cfg) (tags := prog.tags) (idx := idx) hb (by omega)
  have hbv : (BitVec.ofNat 64 idx).toNat = idx := bv64_ofNat_toNat hidx64
  refine WP.of_exprPure ?_ hk
  simp only [stepExprPure, CTy.unqual, valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte,
    readPlace, bind, Option.bind, pure, Pure.pure]
  dsimp only [IntKind.bits]
  rw [hbv, hpa]

/-- Step `index / 2` on `u64` / `i32` (`2`). -/
theorem wp_u64_div_2 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {t1 t2 : CTy} {a : BitVec 64}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht1 : t1.unqual = .int .u64) (ht2 : t2.unqual = .int .i32)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 (BitVec.ofNat 64 (a.toNat / 2))) (.int .u64)) fs) ctx mods)
        env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 (BitVec.ofInt 32 2)) t2)
        (.binRhsF .div (.int .u64 a) t1 :: fs)) ctx mods) env blks m os k) Φ := by
  have hp1 : t1.isPtr = false := by unfold CTy.isPtr; rw [ht1]
  have hp2 : t2.isPtr = false := by unfold CTy.isPtr; rw [ht2]
  have hbin : applyBinary cfg prog.tags m .div (.int .u64 a) t1 (.int .i32 (BitVec.ofInt 32 2)) t2 =
      some (.int .u64 (BitVec.ofNat 64 (a.toNat / 2)), .int .u64) := by
    unfold applyBinary
    simp only [hp1, hp2, ht1, ht2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have ha : (BitVec.ofInt 64 (a.toNat : Int)).toNat = a.toNat := by
      simp only [BitVec.toNat_ofInt]; have := a.isLt; omega
    have h2 : (BitVec.ofInt 64 (BitVec.ofInt 32 2).toInt).toNat = 2 := rfl
    change (if (((BitVec.ofInt 64 (BitVec.ofInt 32 2).toInt).toNat : Int) == 0) then none
            else some (Val.int .u64 (BitVec.ofInt 64 (Int.tdiv ((BitVec.ofInt 64 (a.toNat : Int)).toNat : Int)
              ((BitVec.ofInt 64 (BitVec.ofInt 32 2).toInt).toNat : Int))), CTy.int .u64)) = _
    rw [ha, h2]
    change some (Val.int .u64 (BitVec.ofInt 64 (Int.tdiv (a.toNat : Int) (2 : Int))), CTy.int .u64) = _
    refine Option.some_inj.mpr ((Prod.mk.injEq ..).mpr ⟨val_u64_congr ?_, rfl⟩)
    apply BitVec.eq_of_toNat_eq
    have htdiv : Int.tdiv (a.toNat : Int) (2 : Int) = ((a.toNat / 2 : Nat) : Int) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; rfl
    rw [htdiv]; simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have := a.isLt; omega
  refine WP.of_exprPure ?_ hk
  dsimp only [stepExprPure]; rw [hbin]; rfl

/-- Step `a * 2` on `u64` / `i32` (`2`). -/
theorem wp_u64_mul_2 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {t1 t2 : CTy} {a : BitVec 64}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht1 : t1.unqual = .int .u64) (ht2 : t2.unqual = .int .i32)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 (a * 2#64)) (.int .u64)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 (BitVec.ofInt 32 2)) t2)
        (.binRhsF .mul (.int .u64 a) t1 :: fs)) ctx mods) env blks m os k) Φ := by
  have hp1 : t1.isPtr = false := by unfold CTy.isPtr; rw [ht1]
  have hp2 : t2.isPtr = false := by unfold CTy.isPtr; rw [ht2]
  have hbin : applyBinary cfg prog.tags m .mul (.int .u64 a) t1 (.int .i32 (BitVec.ofInt 32 2)) t2 =
      some (.int .u64 (a * 2#64), .int .u64) := by
    unfold applyBinary
    simp only [hp1, hp2, ht1, ht2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have ha : (BitVec.ofInt 64 (a.toNat : Int)).toNat = a.toNat := by
      simp only [BitVec.toNat_ofInt]; have := a.isLt; omega
    have h2 : (BitVec.ofInt 64 (BitVec.ofInt 32 2).toInt).toNat = 2 := rfl
    change some (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (a.toNat : Int)).toNat : Int) *
      ((BitVec.ofInt 64 (BitVec.ofInt 32 2).toInt).toNat : Int))), CTy.int .u64) = _
    rw [ha, h2]
    refine Option.some_inj.mpr ((Prod.mk.injEq ..).mpr ⟨val_u64_congr ?_, rfl⟩)
    apply BitVec.eq_of_toNat_eq
    have h2b : (2#64 : BitVec 64).toNat = 2 := rfl
    simp only [BitVec.toNat_ofInt, BitVec.toNat_mul, h2b]; omega
  refine WP.of_exprPure ?_ hk
  dsimp only [stepExprPure]; rw [hbin]; rfl

/-! ## 4. `nghttp3_max_unsigned_long_int` -/

def maxUlongSpec : PCMFnSpec where
  paramTys := [.int .u64, .int .u64]
  retTy := .int .u64
  ghost := BitVec 64 × BitVec 64
  pre := fun g args => ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun g _ rv => ⌜rv = .int .u64 (if g.1.toNat < g.2.toNat then g.2 else g.1)⌝

theorem max_ulong_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_max_unsigned_long_int"
      pqTU_fn_nghttp3_max_unsigned_long_int maxUlongSpec := by
  pcm_enter
  rcases _g with ⟨a, b⟩
  dsimp only [maxUlongSpec] at _hSt hk
  obtain ⟨hargs, hSt0⟩ := elim_pure_right _hSt
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1 ha2; injection ha1 with _ ha1'
  injection ha2 with ha2; injection ha2 with _ ha2'
  rw [ha1', ha2'] at _hSt
  clear ha1' ha2'
  have hua : IntKind.u64.usualArith IntKind.u64 = IntKind.u64 := rfl
  have ha : ((a.toNat : Int) % ((2 ^ 64 : Nat) : Int)).toNat = a.toNat := by have := a.isLt; omega
  have hb : ((b.toNat : Int) % ((2 ^ 64 : Nat) : Int)).toNat = b.toNat := by have := b.isLt; omega
  by_cases hlt : a.toNat < b.toNat
  · simp only [hlt, ↓reduceIte] at hk
    iterate 8 pcm_step
    refine WP.cond_int (fun _ => ?_) (fun h0 => ?_)
    · pcm_steps
    · exfalso
      simp only [hua, IntKind.signed, IntKind.bits, cmpOrd, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt, ha, hb] at h0
      simp [hlt] at h0
      exact (by decide : (1#32 : BitVec 32) ≠ 0#32) h0
  · simp only [hlt, ↓reduceIte] at hk
    iterate 8 pcm_step
    refine WP.cond_int (fun hne => ?_) (fun _ => ?_)
    · exfalso
      simp only [hua, IntKind.signed, IntKind.bits, cmpOrd, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt, ha, hb] at hne
      simp [hlt] at hne
      exact hne rfl
    · pcm_steps

/-! ## 5. Straight-Line Functions: `init`, `free`, `empty`, `size`, `clear`, `top` -/

def pqInitSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr pqTy, pqLessFnTy, .ptr (.const_ ngMemTy)]
  retTy := .void
  ghost := BlockId × Nat × Val × Val
  pre := fun g args =>
    let (pqB, pqO, lessV, memV) := g
    ⌜args = [.ptr pqB (Int64.ofInt (pqO : Int)), lessV, memV] ∧ pqO + 40 < ptrDiffLimit⌝ ∗
    PqFieldsAny tags pqB pqO
  post := fun g _ rv =>
    let (pqB, pqO, lessV, memV) := g
    ⌜rv = .void⌝ ∗
    PqFields tags pqB pqO .null memV 0 0 lessV

theorem pq_init_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : PqLayout prog.tags) :
    PCMBodyValid prog cfg ext n "nghttp3_pq_init"
      pqTU_fn_nghttp3_pq_init (pqInitSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨pqB, pqO, lessV, memV⟩
  dsimp only [pqInitSpec, PqFieldsAny, PqFields] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1 ha23; injection ha23 with ha2 ha3
  injection ha3 with ha3'; subst ha1 ha2 ha3'
  have hflQ := L.qTy; have hflM := L.memTy; have hflL := L.lengthTy
  have hflC := L.capacityTy; have hflLess := L.lessTy
  pcm_steps

def pqFreeSpec (tags : TypeEnv) (memPred : BlockId → Nat → PProp) : PCMFnSpec where
  paramTys := [.ptr pqTy]
  retTy := .void
  ghost := Val × BlockId × Nat × BlockId × Nat × Option (BlockId × BlockMeta) × Nat × String × List (BlockId × Nat)
  pre := fun g args =>
    let (pqV, pqB, pqO, memB, memO, qB?, cap, lessSym, xs) := g
    ⌜args = [pqV]⌝ ∗
    por ⌜pqV = .null⌝
      (⌜pqV = .ptr pqB (Int64.ofInt (pqO : Int))⌝ ∗
       PqInv tags memPred pqB pqO memB memO qB? cap lessSym xs)
  post := fun g _ rv =>
    let (pqV, pqB, pqO, memB, memO, qB?, cap, lessSym, xs) := g
    ⌜rv = .void⌝ ∗
    por ⌜pqV = .null⌝
      (⌜pqV = .ptr pqB (Int64.ofInt (pqO : Int))⌝ ∗
       memPred memB memO ∗
       PqFields tags pqB pqO (pqQVal qB?) (.ptr memB (Int64.ofInt (memO : Int))) xs.length cap (.fnPtr lessSym) ∗
       PqEntries tags 0 xs)

private theorem pull_pure_mid4 {A B C D : PProp} {P : Prop} :
    A ∗ B ∗ C ∗ ⌜P⌝ ∗ D ⊢ ⌜P⌝ ∗ (A ∗ B ∗ C ∗ D) := by pcm_cancel

theorem pq_free_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : PqLayout prog.tags) (memPred : BlockId → Nat → PProp)
    (hFreeValid : PCMFnValid prog cfg ext n "nghttp3_mem_free" (ngMemFreeSpec memPred))
    (hprotoFree : prog.fnProtos "nghttp3_mem_free" = some (.void, [.ptr (.const_ ngMemTy), .ptr .void], false))
    (hlookFree : (prog.fnStatics "nghttp3_pq_free" ++ prog.globalEnv).lookup "nghttp3_mem_free" = none)
    (henumFree : enumConst? prog.tags "nghttp3_mem_free" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_pq_free"
      pqTU_fn_nghttp3_pq_free (pqFreeSpec prog.tags memPred) := by
  pcm_enter
  rcases _g with ⟨pqV, pqB, pqO, memB, memO, qB?, cap, lessSym, xs⟩
  dsimp only [pqFreeSpec] at _hSt hk
  obtain ⟨hargs, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; subst ha1
  rcases elim_or_right _hSt with hNull | hNonNull
  · obtain ⟨hEqN, hSt1⟩ := elim_pure_right hNull
    clear _hSt hNull; subst hEqN
    have _hSt := hSt1
    pcm_steps
    contradiction
  · obtain ⟨hEqP, hSt1⟩ := hNonNull.elim_pure_sep_right
    clear _hSt hNonNull; subst hEqP
    have _hSt := hSt1
    unfold PqInv PqFields PqArrayBuf pqQVal at _hSt
    obtain ⟨hlim, _hSt⟩ := _hSt.elim_pure_sep_right
    have hflQ := L.qTy; have hflM := L.memTy
    cases qB? with
    | none =>
      dsimp only at _hSt hk
      obtain ⟨⟨hcap0, hxs0⟩, hStN⟩ := (_hSt.conseq (show _ ⊢ ⌜cap = 0 ∧ xs = []⌝ ∗
        ((StackSlot prog.tags _b (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗ pemp) ∗
         memPred memB memO ∗
         PqFields prog.tags pqB pqO .null (.ptr memB (Int64.ofInt (memO : Int))) xs.length cap (.fnPtr lessSym) ∗
         PqEntries prog.tags 0 xs) by unfold PqFields; pcm_cancel)).elim_pure_left
      clear _hSt; have _hSt := hStN
      subst hcap0 hxs0
      unfold PqFields at _hSt
      pcm_steps
      · contradiction
      refine WP.call_args_pcm (S := ngMemFreeSpec memPred) (memB, memO, .null, 0, 0)
        hFreeValid rfl ?_
        (_hSt.conseq (by
          dsimp only [ngMemFreeSpec]
          refine (show _ ⊢ memPred memB memO ∗
              (StackSlot prog.tags _b (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
               PqFields prog.tags pqB pqO .null (.ptr memB (Int64.ofInt (memO : Int))) 0 0 (.fnPtr lessSym) ∗
               PqEntries prog.tags 0 []) by unfold PqFields; pcm_cancel).trans ?_
          refine psep_mono_left (psep_pure_intro_left rfl ?_)
          exact (psep_emp_right _).mpr.trans (psep_mono_right ((ppure_intro rfl).trans por_inl))))
        trivial ?_
      · exact coerce_ptr_ptr (Or.inr ⟨_, _, rfl⟩) (Or.inl rfl)
      intro rvF m1 os1 hStF _
      dsimp only [ngMemFreeSpec] at hStF
      obtain ⟨hrvF, _hSt⟩ := (hStF.conseq (psep_assoc _ _ _).mp).elim_pure_left
      clear hStF; subst hrvF
      pcm_steps
      refine Entails.trans ?_ por_inr
      refine psep_pure_intro_left trivial ?_
      pcm_cancel
    | some pQ =>
      rcases pQ with ⟨qB, bmQ⟩
      dsimp only at _hSt hk
      obtain ⟨⟨hrw, hszQ, hkQ, halQ, hlenLe, hcapLim⟩, hStS⟩ := (_hSt.conseq (show _ ⊢
        ⌜bmQ.perm = .rw ∧ bmQ.size = cap * 8 ∧ bmQ.kind = .heap ∧
         bmQ.baseAddr.toNat % 8 = 0 ∧ xs.length ≤ cap ∧ cap * 8 < ptrDiffLimit⌝ ∗
        ((StackSlot prog.tags _b (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗ pemp) ∗
         memPred memB memO ∗
         PqFields prog.tags pqB pqO (.ptr qB 0) (.ptr memB (Int64.ofInt (memO : Int))) xs.length cap (.fnPtr lessSym) ∗
         Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗
         Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗ PqEntries prog.tags 0 xs) by
        unfold PqFields; pcm_cancel)).elim_pure_left
      clear _hSt; have _hSt := hStS
      unfold PqFields at _hSt
      pcm_steps
      · contradiction
      have hUall : BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗ Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ⊢
          BlockInfo qB bmQ ∗ Uninit qB 0 (cap * 8) := by
        calc BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗ Uninit qB (xs.length * 8) ((cap - xs.length) * 8)
            ⊢ (BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs) ∗ Uninit qB (xs.length * 8) ((cap - xs.length) * 8) :=
              (psep_assoc _ _ _).mpr
          _ ⊢ (BlockInfo qB bmQ ∗ Uninit qB 0 (xs.length * 8)) ∗ Uninit qB (xs.length * 8) ((cap - xs.length) * 8) :=
              psep_mono_left (by simpa [Nat.zero_mul] using PqPtrArray_to_uninit (tags := prog.tags) (qB := qB) (bmQ := bmQ) 0 xs)
          _ ⊢ BlockInfo qB bmQ ∗ (Uninit qB 0 (xs.length * 8) ∗ Uninit qB (0 + xs.length * 8) ((cap - xs.length) * 8)) := by
              rw [Nat.zero_add]; pcm_cancel
          _ ⊢ BlockInfo qB bmQ ∗ Uninit qB 0 (xs.length * 8 + (cap - xs.length) * 8) :=
              psep_mono_right (Uninit_add qB 0 (xs.length * 8) ((cap - xs.length) * 8)).mpr
          _ ⊢ BlockInfo qB bmQ ∗ Uninit qB 0 (cap * 8) := by
              rw [show xs.length * 8 + (cap - xs.length) * 8 = cap * 8 by omega]; exact Entails.refl _
      refine WP.call_args_pcm (S := ngMemFreeSpec memPred) (memB, memO, .ptr qB 0, qB, cap * 8)
        hFreeValid rfl ?_
        (_hSt.conseq (by
          dsimp only [ngMemFreeSpec]
          refine (show _ ⊢
              (memPred memB memO ∗ Dealloc qB (cap * 8) .heap ∗
                (BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗ Uninit qB (xs.length * 8) ((cap - xs.length) * 8))) ∗
              (StackSlot prog.tags _b (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
               PqFields prog.tags pqB pqO (.ptr qB 0) (.ptr memB (Int64.ofInt (memO : Int))) xs.length cap (.fnPtr lessSym) ∗
               PqEntries prog.tags 0 xs) by unfold PqFields; pcm_cancel).trans ?_
          refine (psep_mono_left (psep_mono_right (psep_mono_right hUall))).trans ?_
          refine (show _ ⊢ (memPred memB memO ∗ (Dealloc qB (cap * 8) .heap ∗ Uninit qB 0 (cap * 8))) ∗
              (BlockInfo qB bmQ ∗ StackSlot prog.tags _b (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
               PqFields prog.tags pqB pqO (.ptr qB 0) (.ptr memB (Int64.ofInt (memO : Int))) xs.length cap (.fnPtr lessSym) ∗
               PqEntries prog.tags 0 xs) by pcm_cancel).trans ?_
          refine psep_mono_left (psep_pure_intro_left rfl (psep_mono_right ?_))
          exact (psep_pure_intro_left rfl (Entails.refl _)).trans por_inr))
        trivial ?_
      · exact coerce_ptr_ptr (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩)
      intro rvF m1 os1 hStF _
      dsimp only [ngMemFreeSpec] at hStF
      obtain ⟨hrvF, hSt2⟩ := (hStF.conseq (psep_assoc _ _ _).mp).elim_pure_left
      clear hStF; subst hrvF
      have _hSt := (hSt2.conseq (by
        show _ ⊢
          (memPred memB memO ∗
           StackSlot prog.tags _b (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
           PqFields prog.tags pqB pqO (.ptr qB 0) (.ptr memB (Int64.ofInt (memO : Int))) xs.length cap (.fnPtr lessSym) ∗
           PqEntries prog.tags 0 xs) ∗ BlockInfo qB bmQ
        pcm_cancel)).drop_right
      pcm_steps
      refine Entails.trans ?_ por_inr
      refine psep_pure_intro_left trivial ?_
      pcm_cancel

def pqEmptySpec (tags : TypeEnv) (q : Frac) : PCMFnSpec where
  paramTys := [.ptr (.const_ pqTy)]
  retTy := .int .i32
  ghost := BlockId × Nat × Nat
  pre := fun g args =>
    let (pqB, pqO, len) := g
    ⌜args = [.ptr pqB (Int64.ofInt (pqO : Int))] ∧ pqO + 40 < ptrDiffLimit ∧ len < 2 ^ 64⌝ ∗
    PointsTo tags pqB (pqO + 16) q sizeTy (.int .u64 (BitVec.ofNat 64 len))
  post := fun g _ rv =>
    let (pqB, pqO, len) := g
    ⌜rv = .int .i32 (if len = 0 then 1#32 else 0#32)⌝ ∗
    PointsTo tags pqB (pqO + 16) q sizeTy (.int .u64 (BitVec.ofNat 64 len))

theorem pq_empty_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : PqLayout prog.tags) (q : Frac) :
    PCMBodyValid prog cfg ext n "nghttp3_pq_empty"
      pqTU_fn_nghttp3_pq_empty (pqEmptySpec prog.tags q) := by
  pcm_enter
  rcases _g with ⟨pqB, pqO, len⟩
  dsimp only [pqEmptySpec] at _hSt hk
  obtain ⟨⟨hargs, hlim, hlen64⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; subst ha1
  have hflL := L.lengthConstTy
  by_cases h0 : len = 0
  · subst h0
    simp only [↓reduceIte] at hk
    pcm_steps
  · simp only [h0, ↓reduceIte] at hk
    iterate 9 pcm_step
    refine WP.return_val_pcm rfl rfl (by pcm_cast) rfl (by pcm_free_stack) (fun _hPost => ?_)
    refine hk _ _ _ ?_ trivial
    refine _hPost.conseq (psep_pure_intro_left ?_ (Entails.refl _))
    apply congrArg (Val.int .i32)
    have hua : IntKind.u64.usualArith IntKind.i32 = IntKind.u64 := rfl
    rw [hua]
    simp only [IntKind.signed, IntKind.bits, cmpOrd, bv64_ofNat_toNat hlen64, Bool.false_eq_true, ↓reduceIte]
    have hne0 : ¬((len : Int) % 18446744073709551616 = 0) := by omega
    simp [hne0]; rfl

def pqSizeSpec (tags : TypeEnv) (q : Frac) : PCMFnSpec where
  paramTys := [.ptr (.const_ pqTy)]
  retTy := sizeTy
  ghost := BlockId × Nat × Nat
  pre := fun g args =>
    let (pqB, pqO, len) := g
    ⌜args = [.ptr pqB (Int64.ofInt (pqO : Int))] ∧ pqO + 40 < ptrDiffLimit ∧ len < 2 ^ 64⌝ ∗
    PointsTo tags pqB (pqO + 16) q sizeTy (.int .u64 (BitVec.ofNat 64 len))
  post := fun g _ rv =>
    let (pqB, pqO, len) := g
    ⌜rv = .int .u64 (BitVec.ofNat 64 len)⌝ ∗
    PointsTo tags pqB (pqO + 16) q sizeTy (.int .u64 (BitVec.ofNat 64 len))

theorem pq_size_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : PqLayout prog.tags) (q : Frac) :
    PCMBodyValid prog cfg ext n "nghttp3_pq_size"
      pqTU_fn_nghttp3_pq_size (pqSizeSpec prog.tags q) := by
  pcm_enter
  rcases _g with ⟨pqB, pqO, len⟩
  dsimp only [pqSizeSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim, hlen64⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; subst ha1
  have hflL := L.lengthConstTy
  pcm_steps

def pqClearSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr pqTy]
  retTy := .void
  ghost := BlockId × Nat × Nat
  pre := fun g args =>
    let (pqB, pqO, len) := g
    ⌜args = [.ptr pqB (Int64.ofInt (pqO : Int))] ∧ pqO + 40 < ptrDiffLimit⌝ ∗
    PointsToRW tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 len))
  post := fun g _ rv =>
    let (pqB, pqO, _) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags pqB (pqO + 16) sizeTy (.int .u64 0#64)

theorem pq_clear_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : PqLayout prog.tags) :
    PCMBodyValid prog cfg ext n "nghttp3_pq_clear"
      pqTU_fn_nghttp3_pq_clear (pqClearSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨pqB, pqO, len⟩
  dsimp only [pqClearSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; subst ha1
  have hflL := L.lengthTy
  pcm_steps

def pqTopSpec (tags : TypeEnv) (q : Frac) : PCMFnSpec where
  paramTys := [.ptr (.const_ pqTy)]
  retTy := .ptr pqEntryTy
  ghost := BlockId × Nat × BlockId × BlockMeta × Nat × (BlockId × Nat)
  pre := fun g args =>
    let (pqB, pqO, qB, bmQ, len, topE) := g
    ⌜args = [.ptr pqB (Int64.ofInt (pqO : Int))] ∧ pqO + 40 < ptrDiffLimit ∧
     0 < len ∧ len < 2 ^ 64 ∧ 8 ≤ bmQ.size⌝ ∗
    PointsTo tags pqB (pqO + 0) q (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
    PointsTo tags pqB (pqO + 16) q sizeTy (.int .u64 (BitVec.ofNat 64 len)) ∗
    BlockInfo qB bmQ ∗
    PointsToRW tags qB 0 (.ptr pqEntryTy) (entryPtr topE)
  post := fun g _ rv =>
    let (pqB, pqO, qB, bmQ, len, topE) := g
    ⌜rv = entryPtr topE⌝ ∗
    PointsTo tags pqB (pqO + 0) q (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
    PointsTo tags pqB (pqO + 16) q sizeTy (.int .u64 (BitVec.ofNat 64 len)) ∗
    BlockInfo qB bmQ ∗
    PointsToRW tags qB 0 (.ptr pqEntryTy) (entryPtr topE)

theorem pq_top_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : PqLayout prog.tags) (q : Frac) :
    PCMBodyValid prog cfg ext n "nghttp3_pq_top"
      pqTU_fn_nghttp3_pq_top (pqTopSpec prog.tags q) := by
  pcm_enter
  rcases _g with ⟨pqB, pqO, qB, bmQ, len, topE⟩
  dsimp only [pqTopSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim, hpos, hlen64, hsz8⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; subst ha1
  have hflQ := L.qConstTy; have hflL := L.lengthConstTy
  pcm_steps
  exfalso
  have hne : BitVec.ofNat 64 len ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; rw [bv64_ofNat_toNat hlen64] at this; simp at this; omega
  exact hne (by assumption)

/-! ## 6. `swap` -/

def pqSwapSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr pqTy, sizeTy, sizeTy]
  retTy := .void
  ghost := BlockId × Nat × BlockId × BlockMeta × List (BlockId × Nat) × Nat × Nat
  pre := fun g args =>
    let (pqB, pqO, qB, bmQ, xs, i, j) := g
    ⌜args = [.ptr pqB (Int64.ofInt (pqO : Int)), .int .u64 (BitVec.ofNat 64 i), .int .u64 (BitVec.ofNat 64 j)] ∧
     pqO + 40 < ptrDiffLimit ∧ i < xs.length ∧ j < xs.length ∧ i ≠ j ∧ xs.length * 8 ≤ bmQ.size ∧
     xs.length * 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
    BlockInfo qB bmQ ∗
    PqPtrArray tags qB 0 xs ∗
    PqEntries tags 0 xs
  post := fun g _ rv =>
    let (pqB, pqO, qB, bmQ, xs, i, j) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
    BlockInfo qB bmQ ∗
    PqPtrArray tags qB 0 (listSwap xs i j) ∗
    PqEntries tags 0 (listSwap xs i j)

private theorem pq_swap_ordered {tags : TypeEnv}
    {qB : BlockId} {xs : List (BlockId × Nat)} {i j : Nat}
    (hij : i < j) (hj : j < xs.length) :
    PqPtrArray tags qB 0 xs ∗ PqEntries tags 0 xs ⊢
      ⌜(xs.getD i (0, 0)).2 + 8 < ptrDiffLimit ∧ (xs.getD j (0, 0)).2 + 8 < ptrDiffLimit⌝ ∗
      PointsToRW tags qB (i * 8) (.ptr pqEntryTy) (entryPtr (xs.getD i (0, 0))) ∗
      PointsToRW tags qB (j * 8) (.ptr pqEntryTy) (entryPtr (xs.getD j (0, 0))) ∗
      PointsToRW tags (xs.getD i (0, 0)).1 (xs.getD i (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
      PointsToRW tags (xs.getD j (0, 0)).1 (xs.getD j (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
      (PqPtrArrayHole2 tags qB xs i j ∗ PqEntriesHole2 tags xs i j) := by
  have hA := fun h => (PqPtrArray_extract2_lt (tags := tags) (qB := qB) hij hj h).mp
  have hE := fun h => (PqEntries_extract2_lt (tags := tags) hij hj h).mp
  exact (psep_mono hA hE).trans (by pcm_cancel)

private theorem pull_behind1_pair {X Y A B R : PProp} (h : Y ⊢ A ∗ B ∗ R) : X ∗ Y ⊢ A ∗ B ∗ (R ∗ X) :=
  ((psep_comm _ _).mp.trans (psep_mono_left h)).trans (by pcm_cancel)

private theorem pull_behind2_pair {X1 X2 Y A B R : PProp} (h : Y ⊢ A ∗ B ∗ R) : X1 ∗ X2 ∗ Y ⊢ A ∗ B ∗ (R ∗ X1 ∗ X2) :=
  ((show _ ⊢ Y ∗ (X1 ∗ X2) by pcm_cancel).trans (psep_mono_left h)).trans (by pcm_cancel)

private theorem pq_swap_exec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : PqLayout prog.tags)
    {bPq bI bJ pqB qB : BlockId} {pqO i j : Nat} {bmQ : BlockMeta}
    {aE bE : BlockId × Nat} {hRest : PProp}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState}
    {fs : List ExprFrame} {ctx : ExprCtx} {k : Cont} {F : Heaplet}
    {Φ : Val → Mem → OSState → Prop}
    (hlim : pqO + 40 < ptrDiffLimit)
    (hi64 : i < 2 ^ 64) (hj64 : j < 2 ^ 64)
    (hiLe : i * 8 ≤ bmQ.size) (hjLe : j * 8 ≤ bmQ.size)
    (haLim : aE.2 + 8 < ptrDiffLimit) (hbLim : bE.2 + 8 < ptrDiffLimit)
    (_hSt : PCMSt m
      (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
       StackSlot prog.tags bI sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
       StackSlot prog.tags bJ sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
       PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
       BlockInfo qB bmQ ∗
       PointsToRW prog.tags qB (i * 8) (.ptr pqEntryTy) (entryPtr aE) ∗
       PointsToRW prog.tags qB (j * 8) (.ptr pqEntryTy) (entryPtr bE) ∗
       PointsToRW prog.tags aE.1 aE.2 sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
       PointsToRW prog.tags bE.1 bE.2 sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗ hRest) F)
    (hk : ∀ m',
      PCMSt m'
        (PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
         BlockInfo qB bmQ ∗
         PointsToRW prog.tags qB (i * 8) (.ptr pqEntryTy) (entryPtr bE) ∗
         PointsToRW prog.tags qB (j * 8) (.ptr pqEntryTy) (entryPtr aE) ∗
         PointsToRW prog.tags bE.1 bE.2 sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
         PointsToRW prog.tags aE.1 aE.2 sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗ hRest) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval .void .void) fs) ctx []) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.stmt pqTU_fn_swap.body)
        (("j", bJ, sizeTy) :: ("i", bI, sizeTy) :: ("pq", bPq, .ptr pqTy) ::
          (prog.fnStatics "swap" ++ prog.globalEnv))
        [bJ, bI, bPq] m os
        (.callFrame env blks .void pqTU_fn_swap.body fs ctx k)) Φ := by
  have hflQ := L.qTy; have hflIdx := L.indexTy
  have hszP : sizeofTy prog.tags (.ptr pqEntryTy) = 8 := by unfold sizeofTy sizeofAux; rfl
  have hiOff : i * 8 < ptrDiffLimit := by
    obtain ⟨blk, _, hsz⟩ := pointsToRW_ptr_live_size
      (_hSt.conseq (show _ ⊢ BlockInfo qB bmQ ∗ PointsToRW prog.tags qB (i * 8) (.ptr pqEntryTy) (entryPtr aE) ∗
        (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
         StackSlot prog.tags bI sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
         StackSlot prog.tags bJ sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
         PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
         PointsToRW prog.tags qB (j * 8) (.ptr pqEntryTy) (entryPtr bE) ∗
         PointsToRW prog.tags aE.1 aE.2 sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
         PointsToRW prog.tags bE.1 bE.2 sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗ hRest) by pcm_cancel))
    have := blk.sizeLt; omega
  have hjOff : j * 8 < ptrDiffLimit := by
    obtain ⟨blk, _, hsz⟩ := pointsToRW_ptr_live_size
      (_hSt.conseq (show _ ⊢ BlockInfo qB bmQ ∗ PointsToRW prog.tags qB (j * 8) (.ptr pqEntryTy) (entryPtr bE) ∗
        (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
         StackSlot prog.tags bI sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
         StackSlot prog.tags bJ sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
         PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
         PointsToRW prog.tags qB (i * 8) (.ptr pqEntryTy) (entryPtr aE) ∗
         PointsToRW prog.tags aE.1 aE.2 sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
         PointsToRW prog.tags bE.1 bE.2 sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗ hRest) by pcm_cancel))
    have := blk.sizeLt; omega
  pcm_steps
  refine wp_index_pq_q_rval (eV := entryPtr aE) hi64 hiLe rfl
    (_hSt.conseq (show _ ⊢ BlockInfo qB bmQ ∗ PointsToRW prog.tags qB (i * 8) (.ptr pqEntryTy) (entryPtr aE) ∗
      (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
       StackSlot prog.tags bI sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
       StackSlot prog.tags bJ sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
       PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
       PointsToRW prog.tags qB (j * 8) (.ptr pqEntryTy) (entryPtr bE) ∗
       PointsToRW prog.tags aE.1 aE.2 sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
       PointsToRW prog.tags bE.1 bE.2 sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗ hRest) by pcm_cancel)) ?_
  pcm_steps
  refine wp_index_pq_q_rval (eV := entryPtr bE) hj64 hjLe rfl
    (_hSt.conseq (pull_behind1_pair (show _ ⊢ BlockInfo qB bmQ ∗ PointsToRW prog.tags qB (j * 8) (.ptr pqEntryTy) (entryPtr bE) ∗
      (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
       StackSlot prog.tags bI sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
       StackSlot prog.tags bJ sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
       PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
       PointsToRW prog.tags qB (i * 8) (.ptr pqEntryTy) (entryPtr aE) ∗
       PointsToRW prog.tags aE.1 aE.2 sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
       PointsToRW prog.tags bE.1 bE.2 sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗ hRest) by pcm_cancel))) ?_
  pcm_steps
  refine wp_index_pq_q_lval (o0 := i * 8) (e0 := entryPtr aE) hi64 hiLe
    (_hSt.conseq (pull_behind2_pair (show _ ⊢ BlockInfo qB bmQ ∗ PointsToRW prog.tags qB (i * 8) (.ptr pqEntryTy) (entryPtr aE) ∗
      (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
       StackSlot prog.tags bI sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
       StackSlot prog.tags bJ sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
       PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
       PointsToRW prog.tags qB (j * 8) (.ptr pqEntryTy) (entryPtr bE) ∗
       PointsToRW prog.tags aE.1 aE.2 sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
       PointsToRW prog.tags bE.1 bE.2 sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗ hRest) by pcm_cancel))) ?_
  pcm_steps
  refine wp_index_pq_q_lval (o0 := i * 8) (e0 := entryPtr bE) hj64 hjLe
    (_hSt.conseq (by
      have hP : ∀ A B C D E F G H I J K L : PProp,
        A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ H ∗ I ∗ J ∗ K ∗ L ⊢ I ∗ B ∗ (A ∗ C ∗ D ∗ E ∗ F ∗ G ∗ H ∗ J ∗ K ∗ L) :=
        fun _ _ _ _ _ _ _ _ _ _ _ _ => by pcm_cancel
      exact hP _ _ _ _ _ _ _ _ _ _ _ _)) ?_
  pcm_steps
  refine WP.of_det rfl ?_
  rw [Nat.add_zero aE.snd, Nat.add_zero bE.snd] at _hSt
  exact hk _ (freeStack_3_slots (tags := prog.tags) (t1 := sizeTy) (t2 := sizeTy) (t3 := .ptr pqTy)
    (v1 := .int .u64 (BitVec.ofNat 64 j)) (v2 := .int .u64 (BitVec.ofNat 64 i)) (v3 := .ptr pqB (Int64.ofInt (pqO : Int)))
    (_hSt.conseq (by pcm_cancel)))

theorem pq_swap_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : PqLayout prog.tags) :
    PCMBodyValid prog cfg ext n "swap"
      pqTU_fn_swap (pqSwapSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨pqB, pqO, qB, bmQ, xs, i, j⟩
  dsimp only [pqSwapSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim, hi, hj, hne, hszQ, hxsLim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1 ha23; injection ha23 with ha2 ha3
  injection ha2 with _ ha2'; injection ha3 with ha3; injection ha3 with _ ha3'
  subst ha1 ha2' ha3'
  have h64 : ptrDiffLimit < 2 ^ 64 := by rw [ptrDiffLimit_val]; decide
  have hi64 : i < 2 ^ 64 := by omega
  have hj64 : j < 2 ^ 64 := by omega
  have hiLe : i * 8 ≤ bmQ.size := by omega
  have hjLe : j * 8 ≤ bmQ.size := by omega
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · obtain ⟨⟨haLim, hbLim⟩, hSt1⟩ := (_hSt.conseq (by
      refine (psep_mono_right (psep_mono_right (psep_mono_right (pq_swap_ordered (tags := prog.tags) (qB := qB) hij hj)))).trans ?_
      exact pull_pure_mid4)).elim_pure_left
    refine pq_swap_exec (pqB := pqB) (qB := qB) (bmQ := bmQ)
      (aE := xs.getD i (0, 0)) (bE := xs.getD j (0, 0))
      (hRest := PqPtrArrayHole2 prog.tags qB xs i j ∗ PqEntriesHole2 prog.tags xs i j)
      L hlim hi64 hj64 hiLe hjLe haLim hbLim (hSt1.conseq (by pcm_cancel)) ?_
    intro m' hSt'
    exact hk .void m' _os (hSt'.conseq (by
      refine psep_pure_intro_left rfl ?_
      refine (show _ ⊢ PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗ BlockInfo qB bmQ ∗
        ((PointsToRW prog.tags qB (i * 8) (.ptr pqEntryTy) (entryPtr (xs.getD j (0, 0))) ∗
          PointsToRW prog.tags qB (j * 8) (.ptr pqEntryTy) (entryPtr (xs.getD i (0, 0))) ∗
          PqPtrArrayHole2 prog.tags qB xs i j) ∗
         (PointsToRW prog.tags (xs.getD j (0, 0)).1 (xs.getD j (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
          PointsToRW prog.tags (xs.getD i (0, 0)).1 (xs.getD i (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
          PqEntriesHole2 prog.tags xs i j)) by pcm_cancel).trans ?_
      refine psep_mono_right (psep_mono_right ?_)
      exact psep_mono (PqPtrArray_swap_lt hij hj)
        ((psep_pure_intro_left ⟨haLim, hbLim⟩ (Entails.refl _)).trans (PqEntries_swap_lt hij hj)))) trivial
  · have hsym : listSwap xs i j = listSwap xs j i := by
      unfold listSwap
      exact List.set_comm (xs.getD j (0, 0)) (xs.getD i (0, 0)) (Nat.ne_of_gt hji)
    obtain ⟨⟨hbLim, haLim⟩, hSt1⟩ := (_hSt.conseq (by
      refine (psep_mono_right (psep_mono_right (psep_mono_right (pq_swap_ordered (tags := prog.tags) (qB := qB) hji hi)))).trans ?_
      exact pull_pure_mid4)).elim_pure_left
    refine pq_swap_exec (pqB := pqB) (qB := qB) (bmQ := bmQ)
      (aE := xs.getD i (0, 0)) (bE := xs.getD j (0, 0))
      (hRest := PqPtrArrayHole2 prog.tags qB xs j i ∗ PqEntriesHole2 prog.tags xs j i)
      L hlim hi64 hj64 hiLe hjLe haLim hbLim (hSt1.conseq (by pcm_cancel)) ?_
    intro m' hSt'
    exact hk .void m' _os (hSt'.conseq (by
      rw [hsym]
      refine psep_pure_intro_left rfl ?_
      refine (show _ ⊢ PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗ BlockInfo qB bmQ ∗
        ((PointsToRW prog.tags qB (j * 8) (.ptr pqEntryTy) (entryPtr (xs.getD i (0, 0))) ∗
          PointsToRW prog.tags qB (i * 8) (.ptr pqEntryTy) (entryPtr (xs.getD j (0, 0))) ∗
          PqPtrArrayHole2 prog.tags qB xs j i) ∗
         (PointsToRW prog.tags (xs.getD i (0, 0)).1 (xs.getD i (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
          PointsToRW prog.tags (xs.getD j (0, 0)).1 (xs.getD j (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
          PqEntriesHole2 prog.tags xs j i)) by pcm_cancel).trans ?_
      refine psep_mono_right (psep_mono_right ?_)
      exact psep_mono (PqPtrArray_swap_lt hji hi)
        ((psep_pure_intro_left ⟨hbLim, haLim⟩ (Entails.refl _)).trans (PqEntries_swap_lt hji hi)))) trivial

/-! ## 7. `bubble_up` -/

private def bubbleUpBody : CStmt :=
  .block [
    .expr (.assign .eq (.var "parent") (.binary .div (.paren (.binary .sub (.var "index") (.lit 1))) (.lit 2))),
    .ifStmt (.unary .logNot (.call (.arrow (.var "pq") "less")
        [.index (.arrow (.var "pq") "q") (.var "index"), .index (.arrow (.var "pq") "q") (.var "parent")]))
      (.block [.returnStmt none]) none,
    .expr (.call (.var "swap") [.var "pq", .var "parent", .var "index"]),
    .expr (.assign .eq (.var "index") (.var "parent"))
  ]

private theorem wp_loopCond_u64 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {bX : BlockId} {v : BitVec 64} {body : CStmt} {isWhile : Bool}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hlook : env.lookup x = some (bX, sizeTy))
    (hs : PCMSt m (StackSlot prog.tags bX sizeTy (.int .u64 v) ∗ R) F)
    (hZero : v = 0#64 → WP prog cfg ext n (.running (.stmt .nop) env blks m os k) Φ)
    (hNonZero : v ≠ 0#64 →
      WP prog cfg ext n (.running (.stmt body) env blks m os (.loop (some (.var x)) none body false k)) Φ) :
    WP prog cfg ext n
      (.running (.expr (.eval .rval (.var x) [])
        (if isWhile then .whileCond (.var x) body else .forCond (.var x) none body) []) env blks m os k) Φ := by
  have hread : readPlace prog.tags m [] .rval bX 0 sizeTy = some (.rval (.int .u64 v) (.int .u64)) := by
    have hr := PCMSt.read_stackSlot rfl hs
    unfold readPlace
    simp only [CTy.unqual, CTy.decay, sizeTy, hr, Option.map_some, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind]
  refine WP.of_exprPure (by dsimp only [stepExprPure]; rw [hlook]; dsimp only; rw [hread]; rfl) ?_
  by_cases hv : v = 0#64
  · subst hv
    cases isWhile <;> refine WP.of_det (by dsimp only [stepDet, isTruthy]; rfl) (hZero rfl)
  · have hne : v.toNat ≠ 0 := fun hz => hv (BitVec.eq_of_toNat_eq hz)
    have htr : isTruthy (.int .u64 v) = some true := by
      unfold isTruthy; simp; exact hne
    cases isWhile <;>
      refine WP.of_det (by dsimp only [stepDet, bind, Option.bind]; rw [htr]; rfl) (hNonZero hv)

def pqBubbleUpSpec (tags : TypeEnv) (lessSym : String) (lessInv : PProp) : PCMFnSpec where
  paramTys := [.ptr pqTy, sizeTy]
  retTy := .void
  ghost := BlockId × Nat × BlockId × BlockMeta × List (BlockId × Nat) × Nat
  pre := fun g args =>
    let (pqB, pqO, qB, bmQ, xs, idx) := g
    ⌜args = [.ptr pqB (Int64.ofInt (pqO : Int)), .int .u64 (BitVec.ofNat 64 idx)] ∧
     pqO + 40 < ptrDiffLimit ∧ idx < xs.length ∧ xs.length * 8 ≤ bmQ.size ∧ xs.length * 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
    PointsToRW tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
    BlockInfo qB bmQ ∗
    PqPtrArray tags qB 0 xs ∗
    PqEntries tags 0 xs ∗
    lessInv
  post := fun g _ rv =>
    let (pqB, pqO, qB, bmQ, xs, _) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
    PointsToRW tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
    BlockInfo qB bmQ ∗
    (pexists fun xs' => ⌜xs'.length = xs.length⌝ ∗ PqPtrArray tags qB 0 xs' ∗ PqEntries tags 0 xs') ∗
    lessInv

private theorem bubble_up_loop {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : PqLayout prog.tags) (lessSym : String) (lessInv : PProp)
    (hLessValid : PCMFnValid prog cfg ext n lessSym (pqLessSpec lessInv))
    (hSwapValid : PCMFnValid prog cfg ext n "swap" (pqSwapSpec prog.tags))
    (hprotoSwap : prog.fnProtos "swap" = some (.void, [.ptr pqTy, sizeTy, sizeTy], false))
    (hlookSwap : (prog.fnStatics "bubble_up" ++ prog.globalEnv).lookup "swap" = none)
    (henumSwap : enumConst? prog.tags "swap" = none)
    {bPq bIdx bPar pqB qB : BlockId} {pqO : Nat} {bmQ : BlockMeta} {len0 : Nat}
    {env : Env} {blks : List BlockId} {fs : List ExprFrame} {ctx : ExprCtx} {k : Cont} {F : Heaplet}
    {Φ : Val → Mem → OSState → Prop}
    (hlim : pqO + 40 < ptrDiffLimit)
    (hszQ : len0 * 8 ≤ bmQ.size) (hlenLim : len0 * 8 < ptrDiffLimit)
    (hDone : ∀ m' os' (xs' : List (BlockId × Nat)), xs'.length = len0 →
      PCMSt m'
        (PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
         PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
         BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs' ∗ PqEntries prog.tags 0 xs' ∗ lessInv) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval .void .void) fs) ctx []) env blks m' os' k) Φ) :
    ∀ (bound : Nat) (isWhile : Bool) (xs : List (BlockId × Nat)) (idx : Nat)
      (parSlot : PProp) (m : Mem) (os : OSState),
      idx ≤ bound → idx < xs.length → xs.length = len0 →
      (parSlot = StackSlotUninit prog.tags bPar sizeTy ∨ ∃ pv, parSlot = StackSlot prog.tags bPar sizeTy (.int .u64 pv)) →
      PCMSt m
        (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
         StackSlot prog.tags bIdx sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
         parSlot ∗
         PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
         PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
         BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗ PqEntries prog.tags 0 xs ∗ lessInv) F →
      WP prog cfg ext n
        (.running (.expr (.eval .rval (.var "index") [])
          (if isWhile then .whileCond (.var "index") bubbleUpBody else .forCond (.var "index") none bubbleUpBody) [])
          (("parent", bPar, sizeTy) :: ("index", bIdx, sizeTy) :: ("pq", bPq, .ptr pqTy) ::
            (prog.fnStatics "bubble_up" ++ prog.globalEnv))
          [bPar] m os
          (.stmts []
            (.blockEnd
              (("index", bIdx, sizeTy) :: ("pq", bPq, .ptr pqTy) ::
                (prog.fnStatics "bubble_up" ++ prog.globalEnv))
              [bIdx, bPq]
              (.callFrame env blks .void pqTU_fn_bubble_up.body fs ctx k)))) Φ := by
  intro bound
  induction bound with
  | zero =>
    intro isWhile xs idx parSlot m os hle hidx hlen hps _hSt
    have h0 : idx = 0 := by omega
    subst h0
    refine wp_loopCond_u64 (x := "index") (bX := bIdx) (v := 0#64) (isWhile := isWhile) rfl
      (_hSt.conseq (show _ ⊢ StackSlot prog.tags bIdx sizeTy (.int .u64 0#64) ∗
        (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗ parSlot ∗
         PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
         PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
         BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗ PqEntries prog.tags 0 xs ∗ lessInv) by pcm_cancel))
      (fun _ => ?_) (fun h => absurd rfl h)
    rcases hps with rfl | ⟨pv, rfl⟩ <;>
      (pcm_steps; refine WP.of_det rfl ?_; exact hDone _ os xs hlen (by pcm_free_stack))
  | succ f ih =>
    intro isWhile xs idx parSlot m os hle hidx hlen hps _hSt
    have h64 : ptrDiffLimit < 2 ^ 64 := by rw [ptrDiffLimit_val]; decide
    have hidx64 : idx < 2 ^ 64 := by omega
    by_cases h0 : idx = 0
    · subst h0
      refine wp_loopCond_u64 (x := "index") (bX := bIdx) (v := 0#64) (isWhile := isWhile) rfl
        (_hSt.conseq (show _ ⊢ StackSlot prog.tags bIdx sizeTy (.int .u64 0#64) ∗
          (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗ parSlot ∗
           PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
           PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
           BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗ PqEntries prog.tags 0 xs ∗ lessInv) by pcm_cancel))
        (fun _ => ?_) (fun h => absurd rfl h)
      rcases hps with rfl | ⟨pv, rfl⟩ <;>
        (pcm_steps; refine WP.of_det rfl ?_; exact hDone _ os xs hlen (by pcm_free_stack))
    · have hne0 : BitVec.ofNat 64 idx ≠ 0#64 := fun h => by
        have := congrArg BitVec.toNat h; rw [bv64_ofNat_toNat hidx64] at this; simp at this; omega
      refine wp_loopCond_u64 (x := "index") (bX := bIdx) (v := BitVec.ofNat 64 idx) (isWhile := isWhile) rfl
        (_hSt.conseq (show _ ⊢ StackSlot prog.tags bIdx sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
          (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗ parSlot ∗
           PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
           PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
           BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗ PqEntries prog.tags 0 xs ∗ lessInv) by pcm_cancel))
        (fun h => absurd h hne0) (fun _ => ?_)
      let par : Nat := (idx - 1) / 2
      have hparLt : par < idx := by omega
      have hpar64 : par < 2 ^ 64 := by omega
      have hparLe : par * 8 ≤ bmQ.size := by omega
      have hidxLe : idx * 8 ≤ bmQ.size := by omega
      have hdivEq : (BitVec.ofNat 64 (idx - 1)).toNat / 2 = par := by
        rw [bv64_ofNat_toNat (by omega)]
      have hflQ := L.qTy; have hflLess := L.lessTy
      -- Shared continuation once `parent := par` has been stored into `bPar`
      have afterPar : ∀ (mP : Mem),
          PCMSt mP
            (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
             StackSlot prog.tags bIdx sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
             StackSlot prog.tags bPar sizeTy (.int .u64 (BitVec.ofNat 64 par)) ∗
             PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
             PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
             BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗ PqEntries prog.tags 0 xs ∗ lessInv) F →
          WP prog cfg ext n
            (.running (.stmt (.ifStmt (.unary .logNot (.call (.arrow (.var "pq") "less")
                [.index (.arrow (.var "pq") "q") (.var "index"), .index (.arrow (.var "pq") "q") (.var "parent")]))
              (.block [.returnStmt none]) none))
              (("parent", bPar, sizeTy) :: ("index", bIdx, sizeTy) :: ("pq", bPq, .ptr pqTy) ::
                (prog.fnStatics "bubble_up" ++ prog.globalEnv))
              [] mP os
              (.stmts
                [.expr (.call (.var "swap") [.var "pq", .var "parent", .var "index"]),
                 .expr (.assign .eq (.var "index") (.var "parent"))]
                (.blockEnd
                  (("parent", bPar, sizeTy) :: ("index", bIdx, sizeTy) :: ("pq", bPq, .ptr pqTy) ::
                    (prog.fnStatics "bubble_up" ++ prog.globalEnv))
                  [bPar]
                  (.loop (some (.var "index")) none bubbleUpBody false
                    (.stmts []
                      (.blockEnd
                        (("index", bIdx, sizeTy) :: ("pq", bPq, .ptr pqTy) ::
                          (prog.fnStatics "bubble_up" ++ prog.globalEnv))
                        [bIdx, bPq]
                        (.callFrame env blks .void pqTU_fn_bubble_up.body fs ctx k))))))) Φ := by
        intro mP hStP
        have hStE := hStP.conseq (psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right
          (psep_mono_right (psep_mono_left (PqPtrArray_extract2_lt_mp (tags := prog.tags) (qB := qB) hparLt hidx))))))))
        have _hSt := hStE
        pcm_steps
        refine wp_index_pq_q_rval (eV := entryPtr (xs.getD idx (0, 0))) hidx64 hidxLe rfl
          (_hSt.conseq (show _ ⊢ BlockInfo qB bmQ ∗
            PointsToRW prog.tags qB (idx * 8) (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
            (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
             StackSlot prog.tags bIdx sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
             StackSlot prog.tags bPar sizeTy (.int .u64 (BitVec.ofNat 64 par)) ∗
             PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
             PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
             PointsToRW prog.tags qB (par * 8) (.ptr pqEntryTy) (entryPtr (xs.getD par (0, 0))) ∗
             PqPtrArrayHole2 prog.tags qB xs par idx ∗ PqEntries prog.tags 0 xs ∗ lessInv) by pcm_cancel)) ?_
        pcm_steps
        refine wp_index_pq_q_rval (eV := entryPtr (xs.getD par (0, 0))) hpar64 hparLe rfl
          (_hSt.conseq (show _ ⊢ BlockInfo qB bmQ ∗
            PointsToRW prog.tags qB (par * 8) (.ptr pqEntryTy) (entryPtr (xs.getD par (0, 0))) ∗
            (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
             StackSlot prog.tags bIdx sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
             StackSlot prog.tags bPar sizeTy (.int .u64 (BitVec.ofNat 64 par)) ∗
             PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
             PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
             PointsToRW prog.tags qB (idx * 8) (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
             PqPtrArrayHole2 prog.tags qB xs par idx ∗ PqEntries prog.tags 0 xs ∗ lessInv) by pcm_cancel)) ?_
        -- Reassemble `PqPtrArray` before calling `pq->less`
        have _hSt : PCMSt mP
            (lessInv ∗
             (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
              StackSlot prog.tags bIdx sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
              StackSlot prog.tags bPar sizeTy (.int .u64 (BitVec.ofNat 64 par)) ∗
              PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
              PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
              BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗ PqEntries prog.tags 0 xs)) F :=
          _hSt.conseq (by
            refine (show _ ⊢ lessInv ∗
              (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
               StackSlot prog.tags bIdx sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
               StackSlot prog.tags bPar sizeTy (.int .u64 (BitVec.ofNat 64 par)) ∗
               PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
               PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
               BlockInfo qB bmQ ∗
               (PointsToRW prog.tags qB (par * 8) (.ptr pqEntryTy) (entryPtr (xs.getD par (0, 0))) ∗
                PointsToRW prog.tags qB (idx * 8) (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
                PqPtrArrayHole2 prog.tags qB xs par idx) ∗
               PqEntries prog.tags 0 xs) by pcm_cancel).trans ?_
            exact psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right
              (psep_mono_right (psep_mono_right (psep_mono_left
                (PqPtrArray_extract2_lt_mpr (tags := prog.tags) (qB := qB) hparLt hidx)))))))))
        refine WP.call_args_pcm (S := pqLessSpec lessInv) (entryPtr (xs.getD idx (0, 0)), entryPtr (xs.getD par (0, 0)))
          hLessValid rfl (coerce_ptr_ptr (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩))
          (_hSt.conseq (psep_mono_left (psep_pure_intro_left ⟨rfl, Or.inr ⟨_, _, rfl⟩, Or.inr ⟨_, _, rfl⟩⟩ (Entails.refl _))))
          trivial ?_
        intro rvL m1 os1 hStL _
        dsimp only [pqLessSpec] at hStL
        obtain ⟨⟨vL, rfl⟩, _hSt⟩ := (hStL.conseq (psep_assoc _ _ _).mp).elim_pure_left
        clear hStL
        by_cases hvL : vL = 0#32
        · subst hvL
          pcm_steps
          refine WP.of_det (by dsimp only [stepDet, unwindReturn]; rfl) ?_
          exact hDone _ os1 xs hlen (by
            simp only [freeStack_nil, mem_freeStack_append, List.cons_append, List.nil_append]
            exact freeStack_3_slots (tags := prog.tags) (t1 := sizeTy) (t2 := sizeTy) (t3 := .ptr pqTy)
              (v1 := .int .u64 (BitVec.ofNat 64 par)) (v2 := .int .u64 (BitVec.ofNat 64 idx))
              (v3 := .ptr pqB (Int64.ofInt (pqO : Int)))
              (_hSt.conseq (by pcm_cancel)))
        · have hne : vL.toNat ≠ 0 := fun hz => hvL (BitVec.eq_of_toNat_eq hz)
          pcm_steps
          · exact False.elim (_hbr (by simp; intro hz; exact absurd hz hne))
          -- Call `swap(pq, parent, index)`
          refine WP.call_args_pcm (S := pqSwapSpec prog.tags) (pqB, pqO, qB, bmQ, xs, par, idx)
            hSwapValid rfl (coerce_ptr_u64_u64 (Or.inr ⟨_, _, rfl⟩))
            (_hSt.conseq (by
              dsimp only [pqSwapSpec]
              refine (show _ ⊢
                (PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
                 BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗ PqEntries prog.tags 0 xs) ∗
                (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
                 StackSlot prog.tags bIdx sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
                 StackSlot prog.tags bPar sizeTy (.int .u64 (BitVec.ofNat 64 par)) ∗
                 PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗ lessInv) by pcm_cancel).trans ?_
              exact psep_mono_left (psep_pure_intro_left
                ⟨rfl, hlim, Nat.lt_trans hparLt hidx, hidx, Nat.ne_of_lt hparLt, by omega, by omega⟩ (Entails.refl _))))
            trivial ?_
          intro rvS m2 os2 hStS _
          dsimp only [pqSwapSpec] at hStS
          obtain ⟨hrvS, _hSt⟩ := (hStS.conseq (psep_assoc _ _ _).mp).elim_pure_left
          clear hStS; subst hrvS
          pcm_steps
          dsimp only [loopNext]
          exact ih false (listSwap xs par idx) par (StackSlot prog.tags bPar sizeTy (.int .u64 (BitVec.ofNat 64 par)))
            _ os2 (by omega) (by rw [listSwap_length]; omega) (by rw [listSwap_length]; exact hlen)
            (Or.inr ⟨BitVec.ofNat 64 par, rfl⟩) (_hSt.conseq (by pcm_cancel))
      -- Step `parent = (index - 1) / 2` in both `parSlot` cases
      have hsubEq : BitVec.ofNat 64 idx - 1#64 = BitVec.ofNat 64 (idx - 1) := bv64_sub_ofNat (by omega) hidx64
      rcases hps with rfl | ⟨pv0, rfl⟩ <;>
        (iterate 11 pcm_step
         refine wp_u64_i32_1 rfl rfl (Or.inr ⟨rfl, rfl⟩) ?_
         rw [hsubEq]
         iterate 2 pcm_step
         refine wp_u64_div_2 rfl rfl ?_
         rw [hdivEq]
         iterate 3 pcm_step
         exact afterPar _ (_hSt.conseq (by pcm_cancel)))

theorem pq_bubble_up_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : PqLayout prog.tags) (lessSym : String) (lessInv : PProp)
    (hLessValid : PCMFnValid prog cfg ext n lessSym (pqLessSpec lessInv))
    (hSwapValid : PCMFnValid prog cfg ext n "swap" (pqSwapSpec prog.tags))
    (hprotoSwap : prog.fnProtos "swap" = some (.void, [.ptr pqTy, sizeTy, sizeTy], false))
    (hlookSwap : (prog.fnStatics "bubble_up" ++ prog.globalEnv).lookup "swap" = none)
    (henumSwap : enumConst? prog.tags "swap" = none) :
    PCMBodyValid prog cfg ext n "bubble_up"
      pqTU_fn_bubble_up (pqBubbleUpSpec prog.tags lessSym lessInv) := by
  pcm_enter
  rcases _g with ⟨pqB, pqO, qB, bmQ, xs, idx⟩
  dsimp only [pqBubbleUpSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim, hidx, hszQ, hxsLim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1 ha2; injection ha2 with ha2; injection ha2 with _ ha2'
  subst ha1 ha2'
  pcm_steps
  refine WP.of_det rfl ?_
  refine bubble_up_loop (pqB := pqB) (qB := qB) (pqO := pqO) (bmQ := bmQ) (len0 := xs.length)
    L lessSym lessInv hLessValid hSwapValid hprotoSwap hlookSwap henumSwap
    hlim hszQ hxsLim
    (fun m' os' xs' hlen' hSt' =>
      hk .void m' os' (hSt'.conseq (by
        refine psep_pure_intro_left rfl ?_
        refine (show _ ⊢
          PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
          PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
          BlockInfo qB bmQ ∗
          (PqPtrArray prog.tags qB 0 xs' ∗ PqEntries prog.tags 0 xs') ∗ lessInv by pcm_cancel).trans ?_
        exact psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_left
          (pexists_intro xs' (psep_pure_intro_left hlen' (Entails.refl _)))))))) trivial)
    idx true xs idx (StackSlotUninit prog.tags _ sizeTy) _ _os
    (Nat.le_refl _) hidx rfl (Or.inl rfl) ?_
  exact _hSt.conseq (by dsimp only; pcm_cancel)

/-! ## 8. `bubble_down` -/

private def bubbleDownInnerBody : CStmt :=
  .block [
    .ifStmt (.binary .ge (.var "j") (.arrow (.var "pq") "length")) (.block [.breakStmt]) none,
    .ifStmt (.call (.arrow (.var "pq") "less")
        [.index (.arrow (.var "pq") "q") (.var "j"), .index (.arrow (.var "pq") "q") (.var "minindex")])
      (.block [.expr (.assign .eq (.var "minindex") (.var "j"))]) none
  ]

private def bubbleDownInnerStep : CExpr :=
  .comma (.incDec .preInc (.var "i")) (.incDec .preInc (.var "j"))

private def bubbleDownOuterBody : CStmt :=
  .block [
    .expr (.assign .eq (.var "j") (.binary .add (.binary .mul (.var "index") (.lit 2)) (.lit 1))),
    .expr (.assign .eq (.var "minindex") (.var "index")),
    .forStmt (some (.assign .eq (.var "i") (.lit 0)))
      (some (.binary .lt (.var "i") (.lit 2)))
      (some bubbleDownInnerStep)
      bubbleDownInnerBody,
    .ifStmt (.binary .eq (.var "minindex") (.var "index")) (.block [.returnStmt none]) none,
    .expr (.call (.var "swap") [.var "pq", .var "index", .var "minindex"]),
    .expr (.assign .eq (.var "index") (.var "minindex"))
  ]

private theorem wp_forCond_lt2 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {bI : BlockId} {i : Nat}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hlook : env.lookup "i" = some (bI, sizeTy))
    (hs : PCMSt m (StackSlot prog.tags bI sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗ R) F)
    (hi : i ≤ 2)
    (hLt : i < 2 → WP prog cfg ext n
      (.running (.stmt bubbleDownInnerBody) env blks m os
        (.loop (some (.binary .lt (.var "i") (.lit 2))) (some bubbleDownInnerStep) bubbleDownInnerBody false k)) Φ)
    (hGe : i = 2 → WP prog cfg ext n (.running (.stmt .nop) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.eval .rval (.binary .lt (.var "i") (.lit 2)) [])
        (.forCond (.binary .lt (.var "i") (.lit 2)) (some bubbleDownInnerStep) bubbleDownInnerBody) [])
        env blks m os k) Φ := by
  have hread : readPlace prog.tags m [] .rval bI 0 sizeTy = some (.rval (.int .u64 (BitVec.ofNat 64 i)) (.int .u64)) := by
    have hr := PCMSt.read_stackSlot rfl hs
    unfold readPlace
    simp only [CTy.unqual, CTy.decay, sizeTy, hr, Option.map_some, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind]
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure]; rw [hlook]; dsimp only; rw [hread]; rfl) ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  have h2 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h2 with rfl | rfl | rfl
  · refine WP.of_exprPure rfl ?_
    refine WP.of_det (by dsimp only [stepDet, isTruthy]; rfl) (hLt (by decide))
  · refine WP.of_exprPure rfl ?_
    refine WP.of_det (by dsimp only [stepDet, isTruthy]; rfl) (hLt (by decide))
  · refine WP.of_exprPure rfl ?_
    refine WP.of_det (by dsimp only [stepDet, isTruthy]; rfl) (hGe rfl)

private theorem bubble_down_inner {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : PqLayout prog.tags) (lessSym : String) (lessInv : PProp)
    (hLessValid : PCMFnValid prog cfg ext n lessSym (pqLessSpec lessInv))
    {bPq bIdx bI bJ bMin pqB qB : BlockId} {pqO idx : Nat} {bmQ : BlockMeta}
    {xs : List (BlockId × Nat)} {blks : List BlockId} {k : Cont} {F : Heaplet}
    {Φ : Val → Mem → OSState → Prop}
    (hlim : pqO + 40 < ptrDiffLimit)
    (hszQ : xs.length * 8 ≤ bmQ.size) (hxsLim : xs.length * 8 < ptrDiffLimit)
    (hidx : idx < xs.length) :
    let envL := ("minindex", bMin, sizeTy) :: ("j", bJ, sizeTy) :: ("i", bI, sizeTy) ::
      ("index", bIdx, sizeTy) :: ("pq", bPq, .ptr pqTy) :: (prog.fnStatics "bubble_down" ++ prog.globalEnv)
    ∀ (stepsLeft i j minIdx : Nat) (m : Mem) (os : OSState),
      stepsLeft = 2 - i → i ≤ 2 → j = idx * 2 + 1 + i →
      (minIdx = idx ∨ (idx < minIdx ∧ minIdx < j ∧ minIdx < xs.length)) →
      PCMSt m
        (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
         StackSlot prog.tags bIdx sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
         StackSlot prog.tags bI sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
         StackSlot prog.tags bJ sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
         StackSlot prog.tags bMin sizeTy (.int .u64 (BitVec.ofNat 64 minIdx)) ∗
         PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
         PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
         PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
         BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗ PqEntries prog.tags 0 xs ∗ lessInv) F →
      (∀ (i' j' min' : Nat) (m' : Mem) (os' : OSState),
        (min' = idx ∨ (idx < min' ∧ min' < xs.length)) →
        PCMSt m'
          (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
           StackSlot prog.tags bIdx sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
           StackSlot prog.tags bI sizeTy (.int .u64 (BitVec.ofNat 64 i')) ∗
           StackSlot prog.tags bJ sizeTy (.int .u64 (BitVec.ofNat 64 j')) ∗
           StackSlot prog.tags bMin sizeTy (.int .u64 (BitVec.ofNat 64 min')) ∗
           PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
           PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
           PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
           BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗ PqEntries prog.tags 0 xs ∗ lessInv) F →
        WP prog cfg ext n (.running (.stmt .nop) envL blks m' os' k) Φ) →
      WP prog cfg ext n
        (.running (.expr (.eval .rval (.binary .lt (.var "i") (.lit 2)) [])
          (.forCond (.binary .lt (.var "i") (.lit 2)) (some bubbleDownInnerStep) bubbleDownInnerBody) [])
          envL blks m os k) Φ := by
  intro envL stepsLeft
  induction stepsLeft with
  | zero =>
    intro i j minIdx m os hst hi hj hmin _hSt hDone
    have hi2 : i = 2 := by omega
    refine wp_forCond_lt2 (bI := bI) (i := i) rfl
      (_hSt.conseq (show _ ⊢ StackSlot prog.tags bI sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
        (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
         StackSlot prog.tags bIdx sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
         StackSlot prog.tags bJ sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
         StackSlot prog.tags bMin sizeTy (.int .u64 (BitVec.ofNat 64 minIdx)) ∗
         PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
         PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
         PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
         BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗ PqEntries prog.tags 0 xs ∗ lessInv) by pcm_cancel))
      hi (fun h => by omega) (fun _ => hDone i j minIdx m os
        (hmin.elim Or.inl (fun ⟨h1, _, h3⟩ => Or.inr ⟨h1, h3⟩)) _hSt)
  | succ sl ih =>
    intro i j minIdx m os hst hi hj hmin _hSt hDone
    have h64 : ptrDiffLimit < 2 ^ 64 := by rw [ptrDiffLimit_val]; decide
    have hlt2 : i < 2 := by omega
    have hminLtJ : minIdx < j := by rcases hmin with h | ⟨_, h2, _⟩ <;> omega
    have hlen64 : xs.length < 2 ^ 64 := by omega
    have hj64 : j < 2 ^ 64 := by omega
    have hmin64 : minIdx < 2 ^ 64 := by omega
    refine wp_forCond_lt2 (bI := bI) (i := i) rfl
      (_hSt.conseq (show _ ⊢ StackSlot prog.tags bI sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
        (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
         StackSlot prog.tags bIdx sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
         StackSlot prog.tags bJ sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
         StackSlot prog.tags bMin sizeTy (.int .u64 (BitVec.ofNat 64 minIdx)) ∗
         PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
         PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
         PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
         BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗ PqEntries prog.tags 0 xs ∗ lessInv) by pcm_cancel))
      hi (fun _ => ?_) (fun h => by omega)
    have hflL := L.lengthTy; have hflQ := L.qTy; have hflLess := L.lessTy
    have hGeCmp : cmpOrd .ge
        (if (IntKind.u64.usualArith IntKind.u64).signed = true then
          (BitVec.ofInt (IntKind.u64.usualArith IntKind.u64).bits
            (if IntKind.u64.signed = true then (BitVec.ofNat 64 j).toInt else ↑(BitVec.ofNat 64 j).toNat)).toInt
         else ↑(BitVec.ofInt (IntKind.u64.usualArith IntKind.u64).bits
            (if IntKind.u64.signed = true then (BitVec.ofNat 64 j).toInt else ↑(BitVec.ofNat 64 j).toNat)).toNat)
        (if (IntKind.u64.usualArith IntKind.u64).signed = true then
          (BitVec.ofInt (IntKind.u64.usualArith IntKind.u64).bits
            (if IntKind.u64.signed = true then (BitVec.ofNat 64 xs.length).toInt else ↑(BitVec.ofNat 64 xs.length).toNat)).toInt
         else ↑(BitVec.ofInt (IntKind.u64.usualArith IntKind.u64).bits
            (if IntKind.u64.signed = true then (BitVec.ofNat 64 xs.length).toInt else ↑(BitVec.ofNat 64 xs.length).toNat)).toNat) =
        decide (xs.length ≤ j) := by
      have hua : IntKind.u64.usualArith IntKind.u64 = IntKind.u64 := rfl
      rw [hua]
      simp only [IntKind.signed, IntKind.bits, cmpOrd, bv64_ofNat_toNat hj64, bv64_ofNat_toNat hlen64,
        Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt]
      have hj1 : ((j : Int) % ((2 ^ 64 : Nat) : Int)).toNat = j := by omega
      have hl1 : ((xs.length : Int) % ((2 ^ 64 : Nat) : Int)).toNat = xs.length := by omega
      rw [hj1, hl1]
      by_cases h : xs.length ≤ j <;> simp [h] <;> omega
    -- Step into `bubbleDownInnerBody` up to `if (j >= pq->length)`
    pcm_steps
    · -- `j >= pq->length`: `break;` already stepped to `.stmt .nop`
      simp only [freeStack_nil]
      exact hDone i j minIdx m os
        (hmin.elim Or.inl (fun ⟨h1, _, h3⟩ => Or.inr ⟨h1, h3⟩)) (_hSt.conseq (by pcm_cancel))
    · -- `j < pq->length`: compare `pq->q[j]` and `pq->q[minindex]`
      have hjLt : j < xs.length := by
        have hbr : (if decide (xs.length ≤ j) = true then (1 : BitVec 32) else 0) = 0 := by
          rw [← hGeCmp]; exact _hbr
        by_cases h : j < xs.length
        · exact h
        · exfalso; have ht : decide (xs.length ≤ j) = true := by simp; omega
          simp [ht] at hbr
      have hjLe : j * 8 ≤ bmQ.size := by omega
      have hminLe : minIdx * 8 ≤ bmQ.size := by omega
      have hStE := _hSt.conseq (psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right
        (psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right
          (psep_mono_left (PqPtrArray_extract2_lt_mp (tags := prog.tags) (qB := qB) hminLtJ hjLt)))))))))))
      clear _hSt; have _hSt := hStE
      pcm_steps
      refine wp_index_pq_q_rval (eV := entryPtr (xs.getD j (0, 0))) hj64 hjLe rfl
        (_hSt.conseq (show _ ⊢ BlockInfo qB bmQ ∗
          PointsToRW prog.tags qB (j * 8) (.ptr pqEntryTy) (entryPtr (xs.getD j (0, 0))) ∗
          (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
           StackSlot prog.tags bIdx sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
           StackSlot prog.tags bI sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
           StackSlot prog.tags bJ sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
           StackSlot prog.tags bMin sizeTy (.int .u64 (BitVec.ofNat 64 minIdx)) ∗
           PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
           PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
           PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
           PointsToRW prog.tags qB (minIdx * 8) (.ptr pqEntryTy) (entryPtr (xs.getD minIdx (0, 0))) ∗
           PqPtrArrayHole2 prog.tags qB xs minIdx j ∗ PqEntries prog.tags 0 xs ∗ lessInv) by pcm_cancel)) ?_
      pcm_steps
      refine wp_index_pq_q_rval (eV := entryPtr (xs.getD minIdx (0, 0))) hmin64 hminLe rfl
        (_hSt.conseq (show _ ⊢ BlockInfo qB bmQ ∗
          PointsToRW prog.tags qB (minIdx * 8) (.ptr pqEntryTy) (entryPtr (xs.getD minIdx (0, 0))) ∗
          (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
           StackSlot prog.tags bIdx sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
           StackSlot prog.tags bI sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
           StackSlot prog.tags bJ sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
           StackSlot prog.tags bMin sizeTy (.int .u64 (BitVec.ofNat 64 minIdx)) ∗
           PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
           PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
           PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
           PointsToRW prog.tags qB (j * 8) (.ptr pqEntryTy) (entryPtr (xs.getD j (0, 0))) ∗
           PqPtrArrayHole2 prog.tags qB xs minIdx j ∗ PqEntries prog.tags 0 xs ∗ lessInv) by pcm_cancel)) ?_
      -- Reassemble `PqPtrArray` and call `pq->less`
      have hStL0 : PCMSt m
          (lessInv ∗
           (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
            StackSlot prog.tags bIdx sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
            StackSlot prog.tags bI sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
            StackSlot prog.tags bJ sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
            StackSlot prog.tags bMin sizeTy (.int .u64 (BitVec.ofNat 64 minIdx)) ∗
            PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
            PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
            PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
            BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗ PqEntries prog.tags 0 xs)) F :=
        _hSt.conseq (by
          refine (show _ ⊢ lessInv ∗
            (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
             StackSlot prog.tags bIdx sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
             StackSlot prog.tags bI sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
             StackSlot prog.tags bJ sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
             StackSlot prog.tags bMin sizeTy (.int .u64 (BitVec.ofNat 64 minIdx)) ∗
             PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
             PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
             PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
             BlockInfo qB bmQ ∗
             (PointsToRW prog.tags qB (minIdx * 8) (.ptr pqEntryTy) (entryPtr (xs.getD minIdx (0, 0))) ∗
              PointsToRW prog.tags qB (j * 8) (.ptr pqEntryTy) (entryPtr (xs.getD j (0, 0))) ∗
              PqPtrArrayHole2 prog.tags qB xs minIdx j) ∗
             PqEntries prog.tags 0 xs) by pcm_cancel).trans ?_
          exact psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right
            (psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right
              (psep_mono_left (PqPtrArray_extract2_lt_mpr (tags := prog.tags) (qB := qB) hminLtJ hjLt))))))))))))
      refine WP.call_args_pcm (S := pqLessSpec lessInv) (entryPtr (xs.getD j (0, 0)), entryPtr (xs.getD minIdx (0, 0)))
        hLessValid rfl (coerce_ptr_ptr (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩))
        (hStL0.conseq (psep_mono_left (psep_pure_intro_left ⟨rfl, Or.inr ⟨_, _, rfl⟩, Or.inr ⟨_, _, rfl⟩⟩ (Entails.refl _))))
        trivial ?_
      intro rvL m1 os1 hStL _
      dsimp only [pqLessSpec] at hStL
      obtain ⟨⟨vL, rfl⟩, _hSt⟩ := (hStL.conseq (psep_assoc _ _ _).mp).elim_pure_left
      clear hStL
      have hPreInc : ∀ (x : Nat), x + 1 < 2 ^ 64 →
          Val.int (IntKind.u64.usualArith IntKind.i32)
            (BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
              ((if (IntKind.u64.usualArith IntKind.i32).signed = true then
                  (BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
                    (if IntKind.u64.signed = true then (BitVec.ofNat 64 x).toInt else ↑(BitVec.ofNat 64 x).toNat)).toInt
                else ↑(BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
                  (if IntKind.u64.signed = true then (BitVec.ofNat 64 x).toInt else ↑(BitVec.ofNat 64 x).toNat)).toNat) +
               (if (IntKind.u64.usualArith IntKind.i32).signed = true then
                  (BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
                    (if IntKind.i32.signed = true then (BitVec.ofInt 32 (match IncDecOp.preInc with
                      | .preInc => 1 | .postInc => 1 | .preDec => -1 | .postDec => -1)).toInt
                     else ↑(BitVec.ofInt 32 (match IncDecOp.preInc with
                      | .preInc => 1 | .postInc => 1 | .preDec => -1 | .postDec => -1)).toNat)).toInt
                else ↑(BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
                  (if IntKind.i32.signed = true then (BitVec.ofInt 32 (match IncDecOp.preInc with
                    | .preInc => 1 | .postInc => 1 | .preDec => -1 | .postDec => -1)).toInt
                   else ↑(BitVec.ofInt 32 (match IncDecOp.preInc with
                    | .preInc => 1 | .postInc => 1 | .preDec => -1 | .postDec => -1)).toNat)).toNat))) =
          Val.int .u64 (BitVec.ofNat 64 (x + 1)) := by
        intro x hx
        have hua : IntKind.u64.usualArith IntKind.i32 = IntKind.u64 := rfl
        rw [hua]; apply congrArg (Val.int .u64); apply BitVec.eq_of_toNat_eq
        have h1 : (BitVec.ofInt 32 1).toInt = 1 := rfl
        have h1n : (BitVec.ofInt 64 1).toNat = 1 := rfl
        simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, h1, h1n,
          bv64_ofNat_toNat (show x < 2 ^ 64 by omega), bv64_ofNat_toNat hx, BitVec.toNat_ofInt]
        have hx1 : ((x : Int) % ((2 ^ 64 : Nat) : Int)).toNat = x := by omega
        rw [hx1]; omega
      -- Shared loop-step tail (`++i, ++j`) for both `minindex := j` and unchanged `minindex`
      have stepNext : ∀ (minNew : Nat) (m2 : Mem),
          (minNew = idx ∨ (idx < minNew ∧ minNew < j + 1 ∧ minNew < xs.length)) →
          PCMSt m2
            (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
             StackSlot prog.tags bIdx sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
             StackSlot prog.tags bI sizeTy (.int .u64 (BitVec.ofNat 64 i)) ∗
             StackSlot prog.tags bJ sizeTy (.int .u64 (BitVec.ofNat 64 j)) ∗
             StackSlot prog.tags bMin sizeTy (.int .u64 (BitVec.ofNat 64 minNew)) ∗
             PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
             PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
             PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
             BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗ PqEntries prog.tags 0 xs ∗ lessInv) F →
          WP prog cfg ext n
            (loopNext (some (.binary .lt (.var "i") (.lit 2))) (some bubbleDownInnerStep) bubbleDownInnerBody false
              envL blks m2 os1 k) Φ := by
        intro minNew m2 hminN hStN
        dsimp only [loopNext, bubbleDownInnerStep]
        have _hSt := hStN
        pcm_steps
        dsimp only [IntKind.bits] at hPreInc _hSt
        rw [hPreInc i (by omega), hPreInc j (by omega)] at _hSt
        exact ih (i + 1) (j + 1) minNew _ os1 (by omega) (by omega) (by omega) hminN (_hSt.conseq (by pcm_cancel)) hDone
      by_cases hvL : vL = 0#32
      · subst hvL
        pcm_steps
        exact stepNext minIdx _ (hmin.elim Or.inl (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1, by omega, h3⟩)) (_hSt.conseq (by pcm_cancel))
      · pcm_steps
        · exact stepNext j _ (Or.inr ⟨by omega, by omega, hjLt⟩) (_hSt.conseq (by pcm_cancel))
        · contradiction

def pqBubbleDownSpec (tags : TypeEnv) (lessSym : String) (lessInv : PProp) : PCMFnSpec where
  paramTys := [.ptr pqTy, sizeTy]
  retTy := .void
  ghost := BlockId × Nat × BlockId × BlockMeta × List (BlockId × Nat) × Nat
  pre := fun g args =>
    let (pqB, pqO, qB, bmQ, xs, idx) := g
    ⌜args = [.ptr pqB (Int64.ofInt (pqO : Int)), .int .u64 (BitVec.ofNat 64 idx)] ∧
     pqO + 40 < ptrDiffLimit ∧ (idx < xs.length ∨ (xs = [] ∧ idx = 0)) ∧
     xs.length * 8 ≤ bmQ.size ∧ xs.length * 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
    PointsToRW tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
    PointsToRW tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
    BlockInfo qB bmQ ∗
    PqPtrArray tags qB 0 xs ∗
    PqEntries tags 0 xs ∗
    lessInv
  post := fun g _ rv =>
    let (pqB, pqO, qB, bmQ, xs, _) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
    PointsToRW tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
    PointsToRW tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
    BlockInfo qB bmQ ∗
    (pexists fun xs' => ⌜xs'.length = xs.length⌝ ∗ PqPtrArray tags qB 0 xs' ∗ PqEntries tags 0 xs') ∗
    lessInv

private theorem bubble_down_outer {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : PqLayout prog.tags) (lessSym : String) (lessInv : PProp)
    (hLessValid : PCMFnValid prog cfg ext n lessSym (pqLessSpec lessInv))
    (hSwapValid : PCMFnValid prog cfg ext n "swap" (pqSwapSpec prog.tags))
    (hprotoSwap : prog.fnProtos "swap" = some (.void, [.ptr pqTy, sizeTy, sizeTy], false))
    (hlookSwap : (prog.fnStatics "bubble_down" ++ prog.globalEnv).lookup "swap" = none)
    (henumSwap : enumConst? prog.tags "swap" = none)
    {bPq bIdx bI bJ bMin pqB qB : BlockId} {pqO len0 : Nat} {bmQ : BlockMeta}
    {env : Env} {blks : List BlockId} {fs : List ExprFrame} {ctx : ExprCtx} {k : Cont} {F : Heaplet}
    {Φ : Val → Mem → OSState → Prop}
    (hlim : pqO + 40 < ptrDiffLimit)
    (hszQ : len0 * 8 ≤ bmQ.size) (hlenLim : len0 * 8 < ptrDiffLimit)
    (hDone : ∀ m' os' (xs' : List (BlockId × Nat)), xs'.length = len0 →
      PCMSt m'
        (PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
         PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 len0)) ∗
         PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
         BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs' ∗ PqEntries prog.tags 0 xs' ∗ lessInv) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval .void .void) fs) ctx []) env blks m' os' k) Φ) :
    let envL := ("minindex", bMin, sizeTy) :: ("j", bJ, sizeTy) :: ("i", bI, sizeTy) ::
      ("index", bIdx, sizeTy) :: ("pq", bPq, .ptr pqTy) :: (prog.fnStatics "bubble_down" ++ prog.globalEnv)
    let kOuter := Cont.stmts [] (Cont.blockEnd
      (("index", bIdx, sizeTy) :: ("pq", bPq, .ptr pqTy) :: (prog.fnStatics "bubble_down" ++ prog.globalEnv))
      [bIdx, bPq] (.callFrame env blks .void pqTU_fn_bubble_down.body fs ctx k))
    ∀ (bound : Nat) (xs : List (BlockId × Nat)) (idx : Nat)
      (iSlot jSlot minSlot : PProp) (m : Mem) (os : OSState),
      xs.length - idx ≤ bound → xs.length = len0 → (idx < xs.length ∨ (xs = [] ∧ idx = 0)) →
      (iSlot = StackSlotUninit prog.tags bI sizeTy ∨ ∃ iv, iSlot = StackSlot prog.tags bI sizeTy (.int .u64 iv)) →
      (jSlot = StackSlotUninit prog.tags bJ sizeTy ∨ ∃ jv, jSlot = StackSlot prog.tags bJ sizeTy (.int .u64 jv)) →
      (minSlot = StackSlotUninit prog.tags bMin sizeTy ∨ ∃ mv, minSlot = StackSlot prog.tags bMin sizeTy (.int .u64 mv)) →
      PCMSt m
        (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
         StackSlot prog.tags bIdx sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
         iSlot ∗ jSlot ∗ minSlot ∗
         PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
         PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
         PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
         BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗ PqEntries prog.tags 0 xs ∗ lessInv) F →
      WP prog cfg ext n
        (.running (.stmt bubbleDownOuterBody) envL [bMin, bJ, bI] m os
          (.loop none none bubbleDownOuterBody false kOuter)) Φ := by
  intro envL kOuter bound
  have h64 : ptrDiffLimit < 2 ^ 64 := by rw [ptrDiffLimit_val]; decide
  -- Shared 3-step initializer (`j = index*2+1; minindex = index; i = 0;`) using sequential 2-way splits
  have stepOuterInit : ∀ (xs : List (BlockId × Nat)) (idx : Nat)
      (iSlot jSlot minSlot : PProp) (m : Mem) (os : OSState),
      idx * 2 + 1 < 2 ^ 64 →
      (iSlot = StackSlotUninit prog.tags bI sizeTy ∨ ∃ iv, iSlot = StackSlot prog.tags bI sizeTy (.int .u64 iv)) →
      (jSlot = StackSlotUninit prog.tags bJ sizeTy ∨ ∃ jv, jSlot = StackSlot prog.tags bJ sizeTy (.int .u64 jv)) →
      (minSlot = StackSlotUninit prog.tags bMin sizeTy ∨ ∃ mv, minSlot = StackSlot prog.tags bMin sizeTy (.int .u64 mv)) →
      PCMSt m
        (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
         StackSlot prog.tags bIdx sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
         iSlot ∗ jSlot ∗ minSlot ∗
         PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
         PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
         PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
         BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗ PqEntries prog.tags 0 xs ∗ lessInv) F →
      (∀ (m1 : Mem),
        PCMSt m1
          (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
           StackSlot prog.tags bIdx sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
           StackSlot prog.tags bI sizeTy (.int .u64 (BitVec.ofNat 64 0)) ∗
           StackSlot prog.tags bJ sizeTy (.int .u64 (BitVec.ofNat 64 (idx * 2 + 1))) ∗
           StackSlot prog.tags bMin sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
           PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
           PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
           PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
           BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗ PqEntries prog.tags 0 xs ∗ lessInv) F →
        WP prog cfg ext n
          (.running (.expr (.eval .rval (.binary .lt (.var "i") (.lit 2)) [])
            (.forCond (.binary .lt (.var "i") (.lit 2)) (some bubbleDownInnerStep) bubbleDownInnerBody) [])
            envL [] m1 os
            (.stmts
              [.ifStmt (.binary .eq (.var "minindex") (.var "index")) (.block [.returnStmt none]) none,
               .expr (.call (.var "swap") [.var "pq", .var "index", .var "minindex"]),
               .expr (.assign .eq (.var "index") (.var "minindex"))]
              (.blockEnd envL [bMin, bJ, bI] (.loop none none bubbleDownOuterBody false kOuter)))) Φ) →
      WP prog cfg ext n
        (.running (.stmt bubbleDownOuterBody) envL [bMin, bJ, bI] m os
          (.loop none none bubbleDownOuterBody false kOuter)) Φ := by
    intro xs idx iSlot jSlot minSlot m os hidx2 hiS hjS hminS hSt0 hCont
    have hmulEq : BitVec.ofNat 64 idx * 2#64 = BitVec.ofNat 64 (idx * 2) :=
      bv64_mul_ofNat (by omega) (by omega) (by decide)
    have haddEq : BitVec.ofNat 64 (idx * 2) + 1#64 = BitVec.ofNat 64 (idx * 2 + 1) :=
      bv64_add_ofNat hidx2
    have afterMin : ∀ (mM : Mem),
        PCMSt mM
          (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
           StackSlot prog.tags bIdx sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
           iSlot ∗
           StackSlot prog.tags bJ sizeTy (.int .u64 (BitVec.ofNat 64 (idx * 2 + 1))) ∗
           StackSlot prog.tags bMin sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
           PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
           PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
           PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
           BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗ PqEntries prog.tags 0 xs ∗ lessInv) F →
        WP prog cfg ext n
          (.running (.stmt (.forStmt (some (.assign .eq (.var "i") (.lit 0)))
              (some (.binary .lt (.var "i") (.lit 2)))
              (some bubbleDownInnerStep) bubbleDownInnerBody))
            envL [] mM os
            (.stmts
              [.ifStmt (.binary .eq (.var "minindex") (.var "index")) (.block [.returnStmt none]) none,
               .expr (.call (.var "swap") [.var "pq", .var "index", .var "minindex"]),
               .expr (.assign .eq (.var "index") (.var "minindex"))]
              (.blockEnd envL [bMin, bJ, bI] (.loop none none bubbleDownOuterBody false kOuter)))) Φ := by
      intro mM _hSt
      clear hSt0
      dsimp only [envL]
      rcases hiS with rfl | ⟨_, rfl⟩ <;>
        (refine WP.of_det rfl ?_; pcm_step; pcm_step; pcm_step; pcm_step; pcm_step; pcm_step;
         exact hCont _ (_hSt.conseq (by pcm_cancel)))
    have afterJ : ∀ (mJ : Mem),
        PCMSt mJ
          (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
           StackSlot prog.tags bIdx sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
           iSlot ∗
           StackSlot prog.tags bJ sizeTy (.int .u64 (BitVec.ofNat 64 (idx * 2 + 1))) ∗
           minSlot ∗
           PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
           PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
           PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
           BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗ PqEntries prog.tags 0 xs ∗ lessInv) F →
        WP prog cfg ext n
          (.running (.stmt (.expr (.assign .eq (.var "minindex") (.var "index"))))
            envL [] mJ os
            (.stmts
              [.forStmt (some (.assign .eq (.var "i") (.lit 0)))
                (some (.binary .lt (.var "i") (.lit 2)))
                (some bubbleDownInnerStep) bubbleDownInnerBody,
               .ifStmt (.binary .eq (.var "minindex") (.var "index")) (.block [.returnStmt none]) none,
               .expr (.call (.var "swap") [.var "pq", .var "index", .var "minindex"]),
               .expr (.assign .eq (.var "index") (.var "minindex"))]
              (.blockEnd envL [bMin, bJ, bI] (.loop none none bubbleDownOuterBody false kOuter)))) Φ := by
      intro mJ _hSt
      clear hSt0
      dsimp only [envL]
      rcases hminS with rfl | ⟨_, rfl⟩ <;>
        (pcm_step; pcm_step; pcm_step; pcm_step; pcm_step; pcm_step; pcm_step; pcm_step;
         exact afterMin _ (_hSt.conseq (by pcm_cancel)))
    have _hSt := hSt0
    rcases hjS with rfl | ⟨_, rfl⟩ <;>
      (iterate 10 pcm_step
       refine wp_u64_mul_2 rfl rfl ?_
       rw [hmulEq]
       iterate 2 pcm_step
       refine wp_u64_i32_1 rfl rfl (Or.inl ⟨rfl, rfl⟩) ?_
       rw [haddEq]
       iterate 3 pcm_step
       exact afterJ _ (_hSt.conseq (by pcm_cancel)))
  induction bound with
  | zero =>
    intro xs idx iSlot jSlot minSlot m os hfuel hlen hidx hiS hjS hminS _hSt
    -- Only possible when `xs = [] ∧ idx = 0`
    have ⟨hxsNil, hidx0⟩ : xs = [] ∧ idx = 0 := hidx.elim (fun h => by omega) id
    subst hxsNil hidx0
    have hflL := L.lengthTy
    refine stepOuterInit [] 0 iSlot jSlot minSlot m os (by decide) hiS hjS hminS _hSt ?_
    intro m1 hSt1
    refine wp_forCond_lt2 (bI := bI) (i := 0) rfl
      (hSt1.conseq (show _ ⊢ StackSlot prog.tags bI sizeTy (.int .u64 0#64) ∗
        (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
         StackSlot prog.tags bIdx sizeTy (.int .u64 0#64) ∗
         StackSlot prog.tags bJ sizeTy (.int .u64 1#64) ∗
         StackSlot prog.tags bMin sizeTy (.int .u64 0#64) ∗
         PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
         PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 0#64) ∗
         PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
         BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 [] ∗ PqEntries prog.tags 0 [] ∗ lessInv) by pcm_cancel))
      (by decide) (fun _ => ?_) (fun h => by cases h)
    have _hSt := hSt1
    pcm_steps
    simp only [freeStack_nil]
    pcm_steps
    refine WP.of_det (by dsimp only [stepDet, unwindReturn, kOuter]; rfl) ?_
    exact hDone _ os [] hlen (by subst hlen; simp only [freeStack_nil, mem_freeStack_append, List.cons_append, List.nil_append]; pcm_free_stack)
  | succ f ih =>
    intro xs idx iSlot jSlot minSlot m os hfuel hlen hidx hiS hjS hminS _hSt
    rcases hidx with hidxLt | ⟨hxsNil, hidx0⟩
    · have hidx64 : idx < 2 ^ 64 := by omega
      refine stepOuterInit xs idx iSlot jSlot minSlot m os (by omega) hiS hjS hminS _hSt ?_
      intro m1 hSt1
      refine bubble_down_inner L lessSym lessInv hLessValid hlim (by omega) (by omega) hidxLt
        2 0 (idx * 2 + 1) idx m1 os rfl (by decide) (by omega) (Or.inl rfl) hSt1 ?_
      intro i' j' min' m2 os2 hminRes _hSt
      rcases hminRes with hEq | ⟨hidxLtMin, hminLtLen⟩
      · -- `minindex == index`: `return;`
        subst hEq
        pcm_steps
        · refine WP.of_det (by dsimp only [stepDet, unwindReturn, kOuter]; rfl) ?_
          exact hDone _ os2 xs hlen (by subst hlen; simp only [freeStack_nil, mem_freeStack_append, List.cons_append, List.nil_append]; pcm_free_stack)
        · exfalso
          have hua : IntKind.u64.usualArith IntKind.u64 = IntKind.u64 := rfl
          simp only [hua, IntKind.signed, IntKind.bits, cmpOrd, Bool.false_eq_true, ↓reduceIte] at _hbr
          simp at _hbr
          exact (by decide : (1#32 : BitVec 32) ≠ 0#32) _hbr
      · -- `idx < min' < xs.length`: `swap(pq, index, minindex); index = minindex;` and continue!
        have hmin64 : min' < 2 ^ 64 := by omega
        have hua : IntKind.u64.usualArith IntKind.u64 = IntKind.u64 := rfl
        have hm1 : ((min' : Int) % ((2 ^ 64 : Nat) : Int)).toNat = min' := by omega
        have hi1 : ((idx : Int) % ((2 ^ 64 : Nat) : Int)).toNat = idx := by omega
        have hne : ((min' : Int) == (idx : Int)) = false := beq_false_of_ne (by omega)
        pcm_steps
        · exfalso
          simp only [hua, IntKind.signed, IntKind.bits, cmpOrd, bv64_ofNat_toNat hmin64, bv64_ofNat_toNat hidx64,
            Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt, hm1, hi1, hne] at _hbr
          exact _hbr rfl
        refine WP.call_args_pcm (S := pqSwapSpec prog.tags) (pqB, pqO, qB, bmQ, xs, idx, min')
          hSwapValid rfl (coerce_ptr_u64_u64 (Or.inr ⟨_, _, rfl⟩))
          (_hSt.conseq (by
            dsimp only [pqSwapSpec]
            refine (show _ ⊢
              (PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
               BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗ PqEntries prog.tags 0 xs) ∗
              (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
               StackSlot prog.tags bIdx sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
               StackSlot prog.tags bI sizeTy (.int .u64 (BitVec.ofNat 64 i')) ∗
               StackSlot prog.tags bJ sizeTy (.int .u64 (BitVec.ofNat 64 j')) ∗
               StackSlot prog.tags bMin sizeTy (.int .u64 (BitVec.ofNat 64 min')) ∗
               PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
               PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗ lessInv) by pcm_cancel).trans ?_
            exact psep_mono_left (psep_pure_intro_left
              ⟨rfl, hlim, hidxLt, hminLtLen, Nat.ne_of_lt hidxLtMin, by omega, by omega⟩ (Entails.refl _))))
          trivial ?_
        intro rvS m3 os3 hStS _
        dsimp only [pqSwapSpec] at hStS
        obtain ⟨hrvS, _hSt⟩ := (hStS.conseq (psep_assoc _ _ _).mp).elim_pure_left
        clear hStS; subst hrvS
        pcm_steps
        dsimp only [loopNext]
        exact ih (listSwap xs idx min') min'
          (StackSlot prog.tags bI sizeTy (.int .u64 (BitVec.ofNat 64 i')))
          (StackSlot prog.tags bJ sizeTy (.int .u64 (BitVec.ofNat 64 j')))
          (StackSlot prog.tags bMin sizeTy (.int .u64 (BitVec.ofNat 64 min')))
          _ os3 (by rw [listSwap_length]; omega) (by rw [listSwap_length]; exact hlen)
          (Or.inl (by rw [listSwap_length]; exact hminLtLen))
          (Or.inr ⟨_, rfl⟩) (Or.inr ⟨_, rfl⟩) (Or.inr ⟨_, rfl⟩)
          (by rw [listSwap_length]; exact _hSt.conseq (by pcm_cancel))
    · subst hxsNil hidx0
      exact ih [] 0 iSlot jSlot minSlot m os (Nat.zero_le _) hlen (Or.inr ⟨rfl, rfl⟩) hiS hjS hminS _hSt

theorem pq_bubble_down_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : PqLayout prog.tags) (lessSym : String) (lessInv : PProp)
    (hLessValid : PCMFnValid prog cfg ext n lessSym (pqLessSpec lessInv))
    (hSwapValid : PCMFnValid prog cfg ext n "swap" (pqSwapSpec prog.tags))
    (hprotoSwap : prog.fnProtos "swap" = some (.void, [.ptr pqTy, sizeTy, sizeTy], false))
    (hlookSwap : (prog.fnStatics "bubble_down" ++ prog.globalEnv).lookup "swap" = none)
    (henumSwap : enumConst? prog.tags "swap" = none) :
    PCMBodyValid prog cfg ext n "bubble_down"
      pqTU_fn_bubble_down (pqBubbleDownSpec prog.tags lessSym lessInv) := by
  pcm_enter
  rcases _g with ⟨pqB, pqO, qB, bmQ, xs, idx⟩
  dsimp only [pqBubbleDownSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim, hidx, hszQ, hxsLim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1 ha2; injection ha2 with ha2; injection ha2 with _ ha2'
  subst ha1 ha2'
  iterate 13 pcm_step
  refine WP.of_det rfl ?_
  refine bubble_down_outer (pqB := pqB) (qB := qB) (pqO := pqO) (len0 := xs.length) (bmQ := bmQ)
    L lessSym lessInv hLessValid hSwapValid hprotoSwap hlookSwap henumSwap
    hlim hszQ hxsLim
    (fun m' os' xs' hlen' hSt' =>
      hk .void m' os' (hSt'.conseq (by
        refine psep_pure_intro_left rfl ?_
        refine (show _ ⊢
          PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
          PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
          PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
          BlockInfo qB bmQ ∗
          (PqPtrArray prog.tags qB 0 xs' ∗ PqEntries prog.tags 0 xs') ∗ lessInv by pcm_cancel).trans ?_
        exact psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_left
          (pexists_intro xs' (psep_pure_intro_left hlen' (Entails.refl _))))))))) trivial)
    (xs.length - idx) xs idx
    (StackSlotUninit prog.tags _ sizeTy)
    (StackSlotUninit prog.tags _ sizeTy)
    (StackSlotUninit prog.tags _ sizeTy)
    _ _os (Nat.le_refl _) rfl hidx (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) ?_
  exact _hSt.conseq (by dsimp only; pcm_cancel)

end Nghttp3.Proof.Pq
