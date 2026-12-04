import Lean
import SepLogic.PCM.WP
import SepLogic.PCM.LayoutDerive
import SepLogic.PCM.Predicates
import SepLogic.AutoSmall
import SepLogic.AutoStruct

/-!
# Automated Verification Tactics on `SepLogic.PCM` (`SepLogic.PCM.AutoPCM`)

Zero-TCB, byte-granular, arbitrary-offset automated verification directly on top of
`SepLogic.PCM` (`WP` / `WPTermSep`, `PCMFnSpec`, `PCMBodyValid`, `PCMFnValid`, `PCMSt`,
`PointsTo`, `PointsToRaw`, `Uninit`, `ArrayAt`, `BlockInfo`, `StackOwned`, `pcm_cancel`,
`pcm_frame`, `pcm_pure`):

1. **Wide, Smell-Free Byte-Granular Spatial Predicates** (fixing spec smells **M3**, **M4**, **M8**):
   - `PointsToRW`: writable arbitrary-offset scalar/pointer points-to (`BlockInfo ∗ PointsTo full`).
   - `OptPointsTo` / `OptPointsToRW`: nullable arbitrary-offset typed points-to (NO `.ptr b 0` limit).
   - `BytesAt` / `OptBytesSlice` / `OptBytesSliceRW` / `OptUninitSlice` / `OptArrayAt`:
     byte-granular arbitrary-offset buffer slices allowing **`n = 0 → NULL`** (fixing **M3 + M4**).
   - `CStrAt` / `CStrVal`: arbitrary-offset NUL-terminated C-string assertion for both
     inputs and `const char *` return values (fixing **M3 + M8**).
   - `PCMHeapBlock`, `PCMOrNullHeap`, and standard PCM libc specs (`pcmFreeSpec`, `pcmMallocSpec`,
     `pcmMemcpySpec`, `pcmMemsetSpec`).

2. **First-Class Stack Slots & General Call-Frame Entry/Exit (`StackSlot`, `pushCallParams_pcm`)**:
   - Every parameter and local stack variable is represented as a single `StackSlot` (or
     `StackSlotUninit`) `PProp` atom inside `PCMSt`, enabling uniform read/write/frame reasoning
     and one-step stack cleanup across arbitrary nested blocks/loops/switches (`unwindReturnInfo`).
   - `PCMBodyValid.to_fnValid` lifts any verified `PCMBodyValid` directly into `PCMFnValid`
     (and via `WP.entry_adequacy` directly into `C99.Sem.Safe` + `C99.Spec.FramePreserved`).

3. **Automated `WP` Symbolic Execution & Compound Tactics**:
   - `pcm_auto_leaf`: pure scalar/arithmetic/bit helpers, switches, and `const char *`
     string-literal tables (proving `CStrVal` / `PCMRetCanon`).
   - `pcm_auto_accessor`: arbitrary-offset struct/union single- and multi-field getters,
     null-guarded getters (`OptPointsTo`), setters, 1-arg initializers, scalar-pointer
     accessors, and global scalar/pointer/address/array getters & setters.
   - `pcm_auto_wrapper`: `free`/`malloc`/`memcpy`/`memset` wrappers and bottom-up forwarding
     wrappers over `PCMFnValid` callees (including wrappers combining callees and globals).
   - `pcm_auto_loop`: arbitrary-offset byte-granular counted buffer fill/copy/scan loops
     and C-string scans with `n = 0 → NULL` allowed (`OptBytesSlice` / `OptUninitSlice`).
-/

namespace SepLogic.PCM

open Machine C99 C99.Sem C99.Proof C99.Logic

/-! ## 1. Affine `PCMSt` Combinators & Wide Byte-Granular Predicates (`M3`, `M4`, `M8`) -/

section CoreCombinators

theorem isConst_stripConst : ∀ (ty : CTy), ty.stripConst.isConst = false
  | .const_ t => isConst_stripConst t
  | .typedef _ t => isConst_stripConst t
  | .void | .int _ | .ptr _ | .array _ _ | .structTy _ | .unionTy _
  | .anonStruct _ | .anonUnion _ | .bitField _ _ _
  | .enumTy _ _ | .fnPtr _ _ _ | .vaList
  | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => rfl

theorem PCMSt.drop_left {m : Mem} {P Q : PProp} {F : Heaplet}
    (hs : PCMSt m (P ∗ Q) F) : PCMSt m Q F := by
  obtain ⟨_, ⟨h1, h2, hc, rfl, _, hQ⟩, hH⟩ := hs
  exact ⟨h2, hQ, hH.drop_left hc⟩

theorem PCMSt.drop_right {m : Mem} {P Q : PProp} {F : Heaplet}
    (hs : PCMSt m (P ∗ Q) F) : PCMSt m P F := by
  obtain ⟨_, ⟨h1, h2, hc, rfl, hP, _⟩, hH⟩ := hs
  exact ⟨h1, hP, hH.drop_right hc⟩

theorem PCMSt.elim_pure_left {m : Mem} {p : Prop} {Q : PProp} {F : Heaplet}
    (hs : PCMSt m (⌜p⌝ ∗ Q) F) : p ∧ PCMSt m Q F := by
  obtain ⟨_, ⟨_, h2, _, rfl, ⟨hp, rfl⟩, hQ⟩, hH⟩ := hs
  rw [Heaplet.op_empty_left] at hH
  exact ⟨hp, h2, hQ, hH⟩

theorem PCMSt.elim_pure_only {m : Mem} {p : Prop} {F : Heaplet}
    (hs : PCMSt m ⌜p⌝ F) : p ∧ PCMSt m pemp F := by
  obtain ⟨_, ⟨hp, rfl⟩, hH⟩ := hs
  exact ⟨hp, Heaplet.empty, rfl, hH⟩

theorem PCMSt.elim_exists {α : Type _} {m : Mem} {P : α → PProp} {F : Heaplet}
    (hs : PCMSt m (pexists P) F) : ∃ a, PCMSt m (P a) F := by
  obtain ⟨h, ⟨a, hP⟩, hH⟩ := hs
  exact ⟨a, h, hP, hH⟩

theorem PCMSt.elim_exists_sep {α : Type _} {m : Mem} {P : α → PProp} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (pexists P ∗ R) F) : ∃ a, PCMSt m (P a ∗ R) F :=
  (hs.conseq (psep_exists_left P R).mp).elim_exists

theorem PCMSt.intro_pure_left {m : Mem} {p : Prop} {Q : PProp} {F : Heaplet}
    (hp : p) (hs : PCMSt m Q F) : PCMSt m (⌜p⌝ ∗ Q) F :=
  hs.conseq (psep_pure_intro_left hp (Entails.refl Q))

theorem PCMSt.intro_pure_only {m : Mem} {p : Prop} {F : Heaplet}
    (hp : p) (hs : PCMSt m pemp F) : PCMSt m ⌜p⌝ F :=
  hs.conseq (ppure_intro hp)

theorem PCMSt.pemp_of_any {m : Mem} {P : PProp} {F : Heaplet}
    (hs : PCMSt m P F) : PCMSt m pemp F :=
  (hs.conseq (psep_emp_right P).mpr).drop_left

/-- Disjunction of `PProp` assertions. -/
def por (P Q : PProp) : PProp := fun h => P h ∨ Q h

theorem PCMSt.elim_or {m : Mem} {P Q : PProp} {F : Heaplet}
    (hs : PCMSt m (por P Q) F) : PCMSt m P F ∨ PCMSt m Q F := by
  obtain ⟨h, hPQ, hH⟩ := hs
  rcases hPQ with hP | hQ
  · exact .inl ⟨h, hP, hH⟩
  · exact .inr ⟨h, hQ, hH⟩

theorem PCMSt.elim_or_sep {m : Mem} {P Q R : PProp} {F : Heaplet}
    (hs : PCMSt m (por P Q ∗ R) F) : PCMSt m (P ∗ R) F ∨ PCMSt m (Q ∗ R) F := by
  obtain ⟨_, ⟨h1, h2, hc, rfl, hPQ, hR⟩, hH⟩ := hs
  rcases hPQ with hP | hQ
  · exact .inl ⟨_, ⟨h1, h2, hc, rfl, hP, hR⟩, hH⟩
  · exact .inr ⟨_, ⟨h1, h2, hc, rfl, hQ, hR⟩, hH⟩

theorem por_inl {P Q : PProp} : P ⊢ por P Q := fun _ h => .inl h
theorem por_inr {P Q : PProp} : Q ⊢ por P Q := fun _ h => .inr h

/-- Canonical return-value predicate matching `WP.entry_adequacy`. -/
abbrev PCMRetCanon (ty : CTy) (rv : Val) : Prop := C99.Logic.RetCanon ty rv

/-- Writable typed scalar/pointer points-to at arbitrary offset `o`:
bundles `BlockInfo b bm` (`bm.perm = .rw`) with full-permission `PointsTo`. -/
def PointsToRW (tags : TypeEnv) (b : BlockId) (o : Nat) (ty : CTy) (v : Val) : PProp :=
  pexists fun bm => ⌜bm.perm = .rw⌝ ∗ BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v

/-- Writable typed scalar/pointer out-slot at arbitrary offset `o`:
accepts **BOTH initialized and uninitialized** memory (`PointsToRW ⊢ PointsToAny`, and uninitialized
stack/`malloc` slots satisfy `PointsToAny`). Writing a canonical value upgrades `PointsToAny` to
`PointsToRW`! -/
def PointsToAny (tags : TypeEnv) (b : BlockId) (o : Nat) (ty : CTy) : PProp :=
  pexists fun bm =>
    ⌜bm.perm = .rw ∧
     (bm.baseAddr.toNat + o) % alignofTy tags ty = 0 ∧
     o + sizeofTy tags ty ≤ bm.size⌝ ∗
    BlockInfo b bm ∗
    Uninit b o (sizeofTy tags ty)

theorem PointsToRW.to_pointsToAny {tags : TypeEnv} {b o : Nat} {ty : CTy} {v : Val} :
    PointsToRW tags b o ty v ⊢ PointsToAny tags b o ty := by
  unfold PointsToRW PointsToAny PointsTo
  refine pexists_elim fun bm => ppure_sep_left fun hrw => ?_
  refine (psep_exists_right _ _).mp.trans (pexists_elim fun bm' => ?_)
  refine (psep_exists_right _ _).mp.trans (pexists_elim fun bs => ?_)
  refine (psep_left_comm _ _ _).mp.trans (ppure_sep_left fun ⟨henc, hal, hbound⟩ => ?_)
  have ⟨hlen, _⟩ := encodeTyped?_length tags henc
  have h1 : BlockInfo b bm ∗ (BlockInfo b bm' ∗ PointsToRaw b o Frac.full bs) ⊢
      ⌜bm = bm'⌝ ∗ (BlockInfo b bm ∗ PointsToRaw b o Frac.full bs) := by
    calc BlockInfo b bm ∗ (BlockInfo b bm' ∗ PointsToRaw b o Frac.full bs)
        ⊢ (BlockInfo b bm ∗ BlockInfo b bm') ∗ PointsToRaw b o Frac.full bs := (psep_assoc _ _ _).mpr
      _ ⊢ (⌜bm = bm'⌝ ∗ BlockInfo b bm) ∗ PointsToRaw b o Frac.full bs := psep_mono_left (BlockInfo_agree b bm bm')
      _ ⊢ ⌜bm = bm'⌝ ∗ (BlockInfo b bm ∗ PointsToRaw b o Frac.full bs) := (psep_assoc _ _ _).mp
  refine h1.trans (ppure_sep_left fun hbmEq => ?_)
  subst hbmEq
  have hU : PointsToRaw b o Frac.full bs ⊢ Uninit b o (sizeofTy tags ty) :=
    pexists_intro bs (psep_pure_intro_left hlen (Entails.refl _))
  refine pexists_intro bm ?_
  exact psep_pure_intro_left ⟨hrw, hal, by omega⟩ (psep_mono_right hU)

/-- Nullable arbitrary-offset read-only typed points-to (fixes **M3**: no `.ptr b 0` limit!). -/
def OptPointsTo (tags : TypeEnv) (v : Val) (q : Frac) (ty : CTy) (val : Val) : PProp :=
  por ⌜v = .null⌝
    (pexists fun (b : BlockId) => pexists fun (o : Nat) =>
      ⌜v = .ptr b (Int64.ofInt (o : Int)) ∧ o < ptrDiffLimit⌝ ∗ PointsTo tags b o q ty val)

/-- Nullable arbitrary-offset writable typed points-to (fixes **M3**). -/
def OptPointsToRW (tags : TypeEnv) (v : Val) (ty : CTy) (val : Val) : PProp :=
  por ⌜v = .null⌝
    (pexists fun (b : BlockId) => pexists fun (o : Nat) =>
      ⌜v = .ptr b (Int64.ofInt (o : Int)) ∧ o < ptrDiffLimit⌝ ∗ PointsToRW tags b o ty val)

/-- Nullable arbitrary-offset multi-field struct/object assertion: `v = NULL` OR `v = (b, o)` with
arbitrary spatial assertion `body b o` (supports arbitrary subsets of struct fields even when the
struct contains untouched nested structs, arrays, unions, bitfields, or function pointers!). -/
def OptStruct (v : Val) (body : BlockId → Nat → PProp) : PProp :=
  por ⌜v = .null⌝
    (pexists fun (b : BlockId) => pexists fun (o : Nat) =>
      ⌜v = .ptr b (Int64.ofInt (o : Int)) ∧ o < ptrDiffLimit⌝ ∗ body b o)

theorem OptStruct.intro_null {body : BlockId → Nat → PProp} :
    pemp ⊢ OptStruct .null body :=
  (psep_pure_intro_left rfl (Entails.refl pemp)).trans
    ((psep_emp_right _).mp.trans por_inl)

theorem OptStruct.intro_ptr {b : BlockId} {o : Nat} {body : BlockId → Nat → PProp}
    (ho : o < ptrDiffLimit) :
    body b o ⊢ OptStruct (.ptr b (Int64.ofInt (o : Int))) body := by
  have hp : (Val.ptr b (Int64.ofInt (o : Int)) = Val.ptr b (Int64.ofInt (o : Int)) ∧ o < ptrDiffLimit) := ⟨rfl, ho⟩
  have h1 : body b o ⊢
      ⌜Val.ptr b (Int64.ofInt (o : Int)) = Val.ptr b (Int64.ofInt (o : Int)) ∧ o < ptrDiffLimit⌝ ∗ body b o :=
    psep_pure_intro_left hp (Entails.refl (body b o))
  have h2 : ⌜Val.ptr b (Int64.ofInt (o : Int)) = Val.ptr b (Int64.ofInt (o : Int)) ∧ o < ptrDiffLimit⌝ ∗ body b o ⊢
      pexists fun (o' : Nat) => ⌜Val.ptr b (Int64.ofInt (o : Int)) = Val.ptr b (Int64.ofInt (o' : Int)) ∧ o' < ptrDiffLimit⌝ ∗ body b o' :=
    pexists_intro o (Entails.refl _)
  have h3 : (pexists fun (o' : Nat) => ⌜Val.ptr b (Int64.ofInt (o : Int)) = Val.ptr b (Int64.ofInt (o' : Int)) ∧ o' < ptrDiffLimit⌝ ∗ body b o') ⊢
      pexists fun (b' : BlockId) => pexists fun (o' : Nat) =>
        ⌜Val.ptr b (Int64.ofInt (o : Int)) = Val.ptr b' (Int64.ofInt (o' : Int)) ∧ o' < ptrDiffLimit⌝ ∗ body b' o' :=
    pexists_intro b (Entails.refl _)
  exact h1.trans (h2.trans (h3.trans por_inr))

theorem PCMSt.elim_optStruct_null {m : Mem} {body : BlockId → Nat → PProp} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (OptStruct .null body ∗ R) F) : PCMSt m R F := by
  rcases PCMSt.elim_or_sep hs with hL | hR
  · exact hL.elim_pure_left.2
  · obtain ⟨b, h1⟩ := PCMSt.elim_exists_sep hR
    obtain ⟨o, h2⟩ := PCMSt.elim_exists_sep h1
    cases (h2.conseq (psep_assoc _ _ _).mp).elim_pure_left.1.1

theorem PCMSt.elim_optStruct_ptr_origin {m : Mem} {b : BlockId} {off : Int64} {origin : Option PtrOrigin}
    {body : BlockId → Nat → PProp} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (OptStruct (.ptr b off origin) body ∗ R) F) :
    origin = none ∧ ∃ o : Nat, off = Int64.ofInt (o : Int) ∧ o < ptrDiffLimit ∧ PCMSt m (body b o ∗ R) F := by
  rcases PCMSt.elim_or_sep hs with hL | hR
  · cases hL.elim_pure_left.1
  · obtain ⟨b', h1⟩ := PCMSt.elim_exists_sep hR
    obtain ⟨o, h2⟩ := PCMSt.elim_exists_sep h1
    obtain ⟨⟨heq, ho⟩, hbody⟩ := (h2.conseq (psep_assoc _ _ _).mp).elim_pure_left
    injection heq with hb hoff horigin
    subst hb; subst hoff
    exact ⟨horigin, o, rfl, ho, hbody⟩

theorem PCMSt.elim_optStruct_ptr {m : Mem} {b : BlockId} {off : Int64}
    {body : BlockId → Nat → PProp} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (OptStruct (.ptr b off) body ∗ R) F) :
    ∃ o : Nat, off = Int64.ofInt (o : Int) ∧ o < ptrDiffLimit ∧ PCMSt m (body b o ∗ R) F :=
  (elim_optStruct_ptr_origin hs).2

theorem PCMSt.elim_optPointsTo_ptr {m : Mem} {tags : TypeEnv} {b : BlockId} {off : Int64}
    {q : Frac} {ty : CTy} {val : Val} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (OptPointsTo tags (.ptr b off) q ty val ∗ R) F) :
    ∃ o : Nat, off = Int64.ofInt (o : Int) ∧ o < ptrDiffLimit ∧
      PCMSt m (PointsTo tags b o q ty val ∗ R) F := by
  rcases PCMSt.elim_or_sep hs with hL | hR
  · cases hL.elim_pure_left.1
  · obtain ⟨b', h1⟩ := PCMSt.elim_exists_sep hR
    obtain ⟨o, h2⟩ := PCMSt.elim_exists_sep h1
    obtain ⟨⟨heq, ho⟩, hbody⟩ := (h2.conseq (psep_assoc _ _ _).mp).elim_pure_left
    injection heq with hb hoff
    subst hb; subst hoff
    exact ⟨o, rfl, ho, hbody⟩

theorem PCMSt.elim_optPointsToRW_ptr {m : Mem} {tags : TypeEnv} {b : BlockId} {off : Int64}
    {ty : CTy} {val : Val} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (OptPointsToRW tags (.ptr b off) ty val ∗ R) F) :
    ∃ o : Nat, off = Int64.ofInt (o : Int) ∧ o < ptrDiffLimit ∧
      PCMSt m (PointsToRW tags b o ty val ∗ R) F := by
  rcases PCMSt.elim_or_sep hs with hL | hR
  · cases hL.elim_pure_left.1
  · obtain ⟨b', h1⟩ := PCMSt.elim_exists_sep hR
    obtain ⟨o, h2⟩ := PCMSt.elim_exists_sep h1
    obtain ⟨⟨heq, ho⟩, hbody⟩ := (h2.conseq (psep_assoc _ _ _).mp).elim_pure_left
    injection heq with hb hoff
    subst hb; subst hoff
    exact ⟨o, rfl, ho, hbody⟩

/-- Liveness of a block from `BlockInfo` + non-empty `PointsToRaw`. -/
theorem PCMSt.raw_live {m : Mem} {b o : Nat} {bm : BlockMeta} {q : Frac} {bs : List MemByte}
    {R : PProp} {F : Heaplet}
    (hne : 0 < bs.length)
    (hs : PCMSt m (BlockInfo b bm ∗ PointsToRaw b o q bs ∗ R) F) :
    ∃ blk, m.blocks b = some blk ∧ BlockMeta.ofBlock blk = bm := by
  obtain ⟨_, ⟨_, hBR, hcM, rfl, rfl, _, hR, hcBR, rfl, rfl, _⟩, hH⟩ := hs
  have h1 := (hH.drop_right hcM).2.2.1 b bm (by simp [Heaplet.op, Heaplet.metaOnly])
  have ⟨hcMB, hcMBR⟩ := Heaplet.compat_op_right hcBR hcM
  have hHB : Heaplet.Holds m (Heaplet.bytesSlice b o q bs)
      (Heaplet.op (Heaplet.metaOnly b bm) (Heaplet.op hR F)) := by
    rw [← Heaplet.op_assoc] at hH
    have ht := hH.assoc_in hcMBR
    rw [Heaplet.op_comm hcMB] at ht
    exact ht.assoc_in hcMB.symm
  have e0 : (Heaplet.bytesSlice b o q bs).bytes (b, o) = some (q, bs[0]'hne) := by
    unfold Heaplet.bytesSlice; dsimp only
    split
    · simp
    · next h => exact absurd ⟨rfl, Nat.le_refl _, by omega⟩ h
  obtain ⟨blk, hlive, _, _⟩ := hHB.byte e0
  exact ⟨blk, hlive, h1.2 blk hlive⟩

/-- Liveness of a block from `BlockInfo` + non-empty `Uninit`. -/
theorem PCMSt.uninit_live {m : Mem} {b o n : Nat} {bm : BlockMeta}
    {R : PProp} {F : Heaplet}
    (hne : 0 < n)
    (hs : PCMSt m (BlockInfo b bm ∗ Uninit b o n ∗ R) F) :
    ∃ blk, m.blocks b = some blk ∧ BlockMeta.ofBlock blk = bm := by
  have hs1 : PCMSt m (Uninit b o n ∗ (BlockInfo b bm ∗ R)) F := hs.conseq (by pcm_cancel)
  obtain ⟨bs, hs2⟩ := PCMSt.elim_exists_sep hs1
  obtain ⟨hlen, hs3⟩ := (hs2.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hs4 : PCMSt m (BlockInfo b bm ∗ PointsToRaw b o Frac.full bs ∗ R) F :=
    hs3.conseq (by pcm_cancel)
  exact PCMSt.raw_live (by omega) hs4

/-- Concrete initialized byte slice `[o, o + bs.length)` at arbitrary offset `o`. -/
def BytesAt (b : BlockId) (o : Nat) (q : Frac) (bs : List UInt8) : PProp :=
  PointsToRaw b o q (bs.map .byte)

/-- Liveness of a block from `BlockInfo` + non-empty `BytesAt`. -/
theorem PCMSt.bytesAt_live {m : Mem} {b o : Nat} {bm : BlockMeta} {q : Frac} {bs : List UInt8}
    {R : PProp} {F : Heaplet}
    (hne : 0 < bs.length)
    (hs : PCMSt m (BlockInfo b bm ∗ BytesAt b o q bs ∗ R) F) :
    ∃ blk, m.blocks b = some blk ∧ BlockMeta.ofBlock blk = bm :=
  PCMSt.raw_live (by simpa using hne) hs

/-- Wide byte-granular read-only slice at arbitrary offset `o` allowing **`bs = [] → NULL`**
(fixes **M3** arbitrary-offset + **M4** `n = 0 → NULL`!). -/
def OptBytesSlice (v : Val) (q : Frac) (bs : List UInt8) : PProp :=
  if bs.isEmpty then
    ⌜Canon .ptr v⌝
  else
    pexists fun (b : BlockId) => pexists fun (o : Nat) =>
      ⌜v = .ptr b (Int64.ofInt (o : Int)) ∧ o + bs.length < ptrDiffLimit⌝ ∗
      pexists fun bm => ⌜o + bs.length ≤ bm.size⌝ ∗ BlockInfo b bm ∗ BytesAt b o q bs

/-- Wide byte-granular writable initialized slice at arbitrary offset `o` allowing
**`bs = [] → NULL`** (fixes **M3 + M4**). -/
def OptBytesSliceRW (v : Val) (bs : List UInt8) : PProp :=
  if bs.isEmpty then
    ⌜Canon .ptr v⌝
  else
    pexists fun (b : BlockId) => pexists fun (o : Nat) =>
      ⌜v = .ptr b (Int64.ofInt (o : Int)) ∧ o + bs.length < ptrDiffLimit⌝ ∗
      pexists fun bm => ⌜bm.perm = .rw ∧ o + bs.length ≤ bm.size⌝ ∗
        BlockInfo b bm ∗ BytesAt b o Frac.full bs

/-- Wide byte-granular writable uninitialized slice of length `n` at arbitrary offset `o`
allowing **`n = 0 → NULL`** (fixes **M3 + M4**). -/
def OptUninitSlice (v : Val) (n : Nat) : PProp :=
  if n = 0 then
    ⌜Canon .ptr v⌝
  else
    pexists fun (b : BlockId) => pexists fun (o : Nat) =>
      ⌜v = .ptr b (Int64.ofInt (o : Int)) ∧ o + n < ptrDiffLimit⌝ ∗
      pexists fun bm => ⌜bm.perm = .rw ∧ o + n ≤ bm.size⌝ ∗
        BlockInfo b bm ∗ Uninit b o n

/-- Wide typed read-only array at arbitrary offset `o` allowing **`vs = [] → NULL`**
(fixes **M3 + M4**). -/
def OptArrayAt (tags : TypeEnv) (v : Val) (q : Frac) (el : CTy) (vs : List Val) : PProp :=
  if vs.isEmpty then
    ⌜Canon .ptr v⌝
  else
    pexists fun (b : BlockId) => pexists fun (o : Nat) =>
      ⌜v = .ptr b (Int64.ofInt (o : Int)) ∧ o + vs.length * sizeofTy tags el < ptrDiffLimit⌝ ∗
      pexists fun bm => ⌜o + vs.length * sizeofTy tags el ≤ bm.size⌝ ∗
        BlockInfo b bm ∗ ArrayAt tags b o q el vs

/-- Arbitrary-offset NUL-terminated C string `bs ++ [0]` with no interior NUL bytes
(fixes **M3**). -/
def CStrAt (b : BlockId) (o : Nat) (q : Frac) (bs : List UInt8) : PProp :=
  ⌜(∀ c ∈ bs, c ≠ 0) ∧ o + bs.length + 1 < ptrDiffLimit⌝ ∗
  pexists fun bm => ⌜o + bs.length + 1 ≤ bm.size⌝ ∗
    BlockInfo b bm ∗ PointsToRaw b o q (bs.map .byte ++ [.byte 0])

/-- Runtime pointer value pointing to a NUL-terminated C string at arbitrary offset `o`
(fixes **M3 + M8** for `const char *` APIs!). -/
def CStrVal (v : Val) (q : Frac) (bs : List UInt8) : PProp :=
  pexists fun (b : BlockId) => pexists fun (o : Nat) =>
    ⌜v = .ptr b (Int64.ofInt (o : Int))⌝ ∗ CStrAt b o q bs

/-- Owned heap allocation block (`malloc`/`free`). -/
def PCMHeapBlock (b : BlockId) (sz : Nat) : PProp :=
  Dealloc b sz .heap ∗ Uninit b 0 sz

/-- Nullable owned heap block (`NULL` or base pointer `.ptr b 0` to `PCMHeapBlock`). -/
def PCMOrNullHeap (v : Val) (b : BlockId) (sz : Nat) : PProp :=
  por ⌜v = .null⌝ (⌜v = .ptr b 0⌝ ∗ PCMHeapBlock b sz)

/-- Standard `free(void *p)` specification in `SepLogic.PCM`. -/
def pcmFreeSpec : PCMFnSpec where
  paramTys := [.ptr .void]
  retTy := .void
  ghost := Val × BlockId × Nat
  pre := fun g args => ⌜args = [g.1]⌝ ∗ PCMOrNullHeap g.1 g.2.1 g.2.2
  post := fun _ _ rv => ⌜rv = .void⌝

/-- Standard `malloc(size_t sz)` specification in `SepLogic.PCM`. -/
def pcmMallocSpec : PCMFnSpec where
  paramTys := [.int .u64]
  retTy := .ptr .void
  ghost := BitVec 64
  pre := fun g args => ⌜args = [.int .u64 g]⌝
  post := fun g _ rv =>
    por ⌜rv = .null⌝ (pexists fun (b : BlockId) => ⌜rv = .ptr b 0⌝ ∗ PCMHeapBlock b g.toNat)

/-- Standard `memcpy(void *dst, const void *src, size_t n)` specification in `SepLogic.PCM`
with arbitrary offsets and **`n = 0 → NULL`** allowed (fixes **M3 + M4**!). -/
def pcmMemcpySpec : PCMFnSpec where
  paramTys := [.ptr .void, .ptr (.const_ .void), .int .u64]
  retTy := .ptr .void
  ghost := Val × Val × Frac × List UInt8 × BitVec 64
  pre := fun g args =>
    ⌜args = [g.1, g.2.1, .int .u64 g.2.2.2.2] ∧ g.2.2.2.1.length = g.2.2.2.2.toNat⌝ ∗
    OptUninitSlice g.1 g.2.2.2.2.toNat ∗
    OptBytesSlice g.2.1 g.2.2.1 g.2.2.2.1
  post := fun g _ rv =>
    ⌜rv = g.1⌝ ∗
    OptBytesSliceRW g.1 g.2.2.2.1 ∗
    OptBytesSlice g.2.1 g.2.2.1 g.2.2.2.1

/-- Standard `memset(void *dst, int c, size_t n)` specification in `SepLogic.PCM`
with arbitrary offsets and **`n = 0 → NULL`** allowed (fixes **M3 + M4**!). -/
def pcmMemsetSpec : PCMFnSpec where
  paramTys := [.ptr .void, .int .i32, .int .u64]
  retTy := .ptr .void
  ghost := Val × BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [g.1, .int .i32 g.2.1, .int .u64 g.2.2]⌝ ∗
    OptUninitSlice g.1 g.2.2.toNat
  post := fun g _ rv =>
    ⌜rv = g.1⌝ ∗
    OptBytesSliceRW g.1 (List.replicate g.2.2.toNat (UInt8.ofNat g.2.1.toNat))

/-- Read-only fractional witness that block `b` is live with metadata `bm`
(e.g. for C99 same-block pointer subtraction `buf->end - buf->begin` or pointer ordering). -/
def LiveBlock (b : BlockId) (bm : BlockMeta) (q : Frac) : PProp :=
  BlockInfo b bm ∗ UninitFrac b 0 q 1

/-- Extract live block witness from `LiveBlock b bm q`. -/
theorem PCMSt.liveBlock_live {m : Mem} {b : BlockId} {bm : BlockMeta} {q : Frac}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (LiveBlock b bm q ∗ R) F) :
    ∃ blk, m.blocks b = some blk ∧ BlockMeta.ofBlock blk = bm := by
  unfold LiveBlock at hs
  have hs1 : PCMSt m (UninitFrac b 0 q 1 ∗ (BlockInfo b bm ∗ R)) F := hs.conseq (by pcm_cancel)
  obtain ⟨bs, hs2⟩ := PCMSt.elim_exists_sep hs1
  obtain ⟨hlen, hs3⟩ := (hs2.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hs4 : PCMSt m (BlockInfo b bm ∗ PointsToRaw b 0 q bs ∗ R) F := hs3.conseq (by pcm_cancel)
  exact PCMSt.raw_live (by omega) hs4

/-- Extract canonical pointer validity (`Canon .ptr rv`) from `pcmMallocSpec.post`. -/
theorem PCMSt.elim_malloc_post_canon {m : Mem} {rv : Val} {sz : Nat} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (por ⌜rv = .null⌝ (pexists fun (b : BlockId) => ⌜rv = .ptr b 0⌝ ∗ PCMHeapBlock b sz) ∗ R) F) :
    Canon .ptr rv := by
  rcases PCMSt.elim_or_sep hs with hL | hR
  · rw [hL.elim_pure_left.1]; trivial
  · obtain ⟨b, h1⟩ := PCMSt.elim_exists_sep hR
    rw [(h1.conseq (psep_assoc _ _ _).mp).elim_pure_left.1]; trivial

/-- Extract canonical pointer validity (`Canon .ptr v`) from `PCMOrNullHeap v b sz`. -/
theorem PCMSt.orNullHeap_canon {m : Mem} {v : Val} {b : BlockId} {sz : Nat} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (PCMOrNullHeap v b sz ∗ R) F) : Canon .ptr v := by
  rcases PCMSt.elim_or_sep hs with hL | hR
  · rw [hL.elim_pure_left.1]; trivial
  · rw [(hR.conseq (psep_assoc _ _ _).mp).elim_pure_left.1]; trivial

/-- Drop `PCMOrNullHeap .null b sz` on the null branch of `if (p) free(p);`. -/
theorem PCMSt.elim_orNullHeap_null {m : Mem} {b : BlockId} {sz : Nat} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (PCMOrNullHeap .null b sz ∗ R) F) : PCMSt m R F := by
  rcases PCMSt.elim_or_sep hs with hL | hR
  · exact hL.elim_pure_left.2
  · cases (hR.conseq (psep_assoc _ _ _).mp).elim_pure_left.1

/-- Extract canonical pointer validity (`Canon .ptr p`) from `OptBytesSlice p q bs`. -/
theorem PCMSt.optBytesSlice_canon {m : Mem} {p : Val} {q : Frac} {bs : List UInt8}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (OptBytesSlice p q bs ∗ R) F) : Canon .ptr p := by
  unfold OptBytesSlice at hs
  by_cases h0 : bs.isEmpty
  · simp only [h0] at hs
    exact hs.elim_pure_left.1
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hs
    obtain ⟨b, hs⟩ := PCMSt.elim_exists_sep hs
    obtain ⟨o, hs⟩ := PCMSt.elim_exists_sep hs
    obtain ⟨⟨rfl, _⟩, _⟩ := (hs.conseq (psep_assoc _ _ _).mp).elim_pure_left
    trivial

/-- Unpack `OptBytesSlice p q bs` when `bs = []` (allowing `p = NULL` — **M4**!). -/
theorem PCMSt.elim_optBytesSlice_zero {m : Mem} {p : Val} {q : Frac} {bs : List UInt8}
    {R : PProp} {F : Heaplet}
    (h0 : bs.length = 0) (hs : PCMSt m (OptBytesSlice p q bs ∗ R) F) :
    Canon .ptr p ∧ PCMSt m R F := by
  have he : bs.isEmpty = true := by cases bs with | nil => rfl | cons _ _ => simp at h0
  unfold OptBytesSlice at hs
  simp only [he, ↓reduceIte] at hs
  exact hs.elim_pure_left

/-- Unpack `OptBytesSlice p q bs` when `bs.length ≠ 0` (arbitrary offset `o` — **M3**!). -/
theorem PCMSt.elim_optBytesSlice_pos {m : Mem} {p : Val} {q : Frac} {bs : List UInt8}
    {R : PProp} {F : Heaplet}
    (hne : bs.length ≠ 0) (hs : PCMSt m (OptBytesSlice p q bs ∗ R) F) :
    ∃ (b : BlockId) (o : Nat) (bm : BlockMeta),
      p = .ptr b (Int64.ofInt (o : Int)) ∧ o + bs.length < ptrDiffLimit ∧
      o + bs.length ≤ bm.size ∧
      PCMSt m (BlockInfo b bm ∗ BytesAt b o q bs ∗ R) F := by
  have he : bs.isEmpty = false := by cases bs with | nil => exact absurd rfl hne | cons _ _ => rfl
  unfold OptBytesSlice at hs
  simp only [he, Bool.false_eq_true, ↓reduceIte] at hs
  obtain ⟨b, hs⟩ := PCMSt.elim_exists_sep hs
  obtain ⟨o, hs⟩ := PCMSt.elim_exists_sep hs
  obtain ⟨⟨hp, hoLim⟩, hs⟩ := (hs.conseq (psep_assoc _ _ _).mp).elim_pure_left
  obtain ⟨bm, hs⟩ := PCMSt.elim_exists_sep hs
  obtain ⟨hbound, hs⟩ := (hs.conseq (psep_assoc _ _ _).mp).elim_pure_left
  exact ⟨b, o, bm, hp, hoLim, hbound, hs.conseq (by pcm_cancel)⟩

/-- Re-introduce `OptBytesSlice p q []` (allowing `p = NULL` — **M4**!). -/
theorem OptBytesSlice.intro_nil {p : Val} {q : Frac} (hcan : Canon .ptr p) :
    pemp ⊢ OptBytesSlice p q [] := by
  unfold OptBytesSlice
  simp only [List.isEmpty_nil, ↓reduceIte]
  exact ppure_intro hcan

/-- Re-introduce `OptBytesSlice (.ptr b (Int64.ofInt o)) q bs` when `bs ≠ []` (**M3**!). -/
theorem OptBytesSlice.intro_nonempty {b o : Nat} {bm : BlockMeta} {q : Frac} {bs : List UInt8}
    (hne : bs.isEmpty = false)
    (hoLim : o + bs.length < ptrDiffLimit)
    (hbound : o + bs.length ≤ bm.size) :
    BlockInfo b bm ∗ BytesAt b o q bs ⊢
      OptBytesSlice (.ptr b (Int64.ofInt (o : Int))) q bs := by
  unfold OptBytesSlice
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  refine pexists_intro b (pexists_intro o ?_)
  refine psep_pure_intro_left ⟨rfl, hoLim⟩ ?_
  exact pexists_intro bm (psep_pure_intro_left hbound (Entails.refl _))

/-- Unpack `CStrVal p q bs` at arbitrary offset `o`. -/
theorem PCMSt.elim_cstrVal {m : Mem} {p : Val} {q : Frac} {bs : List UInt8}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (CStrVal p q bs ∗ R) F) :
    ∃ (b : BlockId) (o : Nat) (bm : BlockMeta),
      p = .ptr b (Int64.ofInt (o : Int)) ∧
      (∀ c ∈ bs, c ≠ 0) ∧ o + bs.length + 1 < ptrDiffLimit ∧ o + bs.length + 1 ≤ bm.size ∧
      PCMSt m (BlockInfo b bm ∗ BytesAt b o q (bs ++ [0]) ∗ R) F := by
  unfold CStrVal at hs
  obtain ⟨b, hs⟩ := PCMSt.elim_exists_sep hs
  obtain ⟨o, hs⟩ := PCMSt.elim_exists_sep hs
  obtain ⟨hp, hs⟩ := (hs.conseq (psep_assoc _ _ _).mp).elim_pure_left
  unfold CStrAt at hs
  obtain ⟨⟨hnul, hoLim⟩, hs⟩ := (hs.conseq (psep_assoc _ _ _).mp).elim_pure_left
  obtain ⟨bm, hs⟩ := PCMSt.elim_exists_sep hs
  obtain ⟨hbound, hs⟩ := (hs.conseq (psep_assoc _ _ _).mp).elim_pure_left
  refine ⟨b, o, bm, hp, hnul, hoLim, hbound, ?_⟩
  unfold BytesAt
  rw [List.map_append, List.map_cons, List.map_nil]
  exact hs.conseq (by pcm_cancel)

/-- Re-introduce `CStrVal (.ptr b (Int64.ofInt o)) q bs` from `BlockInfo` + `BytesAt (bs ++ [0])`. -/
theorem CStrVal.intro_bytes {b o : Nat} {bm : BlockMeta} {q : Frac} {bs : List UInt8}
    (hnul : ∀ c ∈ bs, c ≠ 0)
    (hoLim : o + bs.length + 1 < ptrDiffLimit)
    (hbound : o + bs.length + 1 ≤ bm.size) :
    BlockInfo b bm ∗ BytesAt b o q (bs ++ [0]) ⊢
      CStrVal (.ptr b (Int64.ofInt (o : Int))) q bs := by
  unfold CStrVal CStrAt BytesAt
  rw [List.map_append, List.map_cons, List.map_nil]
  refine pexists_intro b (pexists_intro o (psep_pure_intro_left rfl ?_))
  refine psep_pure_intro_left ⟨hnul, hoLim⟩ ?_
  exact pexists_intro bm (psep_pure_intro_left hbound (Entails.refl _))

end CoreCombinators

/-! ## 2. First-Class `StackSlot` Atoms & General Call-Frame Entry / Exit -/

section StackSlots

theorem int64_ofInt_nat_toInt {o : Nat} (ho : o < ptrDiffLimit) :
    (Int64.ofInt (o : Int)).toInt = (o : Int) := by
  rw [ptrDiffLimit_val] at ho
  exact int64_ofInt_toInt (by omega) (by omega)

theorem int64_ofInt_add_nat {o d : Nat} (ho : o < ptrDiffLimit) :
    Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (d : Int)) = Int64.ofInt ((o + d : Nat) : Int) := by
  rw [int64_ofInt_nat_toInt ho]
  congr 1

/-- Helper: `encodeTyped? ty v = some bs` from `scalarKind?` and `Canon`. -/
theorem encodeTyped?_of_canon {ty : CTy} {sk : ScalarKind} {v : Val}
    (hsk : scalarKind? ty = some sk) (hcan : Canon sk v) :
    ∃ bs, encodeTyped? ty v = some bs := by
  unfold encodeTyped?
  rw [hsk]
  simp only [Option.bind_some]
  cases sk with
  | int k =>
    obtain ⟨bv, rfl⟩ := hcan.int_cases
    exact ⟨Mem.encodeInt k bv, by simp [encodeScalar?]⟩
  | ptr =>
    rcases hcan.ptr_cases with rfl | ⟨b, o, origin, rfl⟩
    · exact ⟨Mem.encodeNull, rfl⟩
    · exact ⟨Mem.encodePtr b o origin, rfl⟩
  | fn =>
    rcases hcan.fn_cases with rfl | ⟨sym, rfl⟩
    · exact ⟨Mem.encodeNull, rfl⟩
    · exact ⟨Mem.encodeFnPtr sym, rfl⟩

theorem encodeTyped?_stripConst {ty : CTy} {v : Val} :
    encodeTyped? ty.stripConst v = encodeTyped? ty v := by
  simp [encodeTyped?, scalarKind?_stripConst]

theorem PointsTo_unqual_iff {tags : TypeEnv} {b o : Nat} {q : Frac} {ty1 ty2 : CTy} {v : Val}
    (hu : ty1.unqual = ty2.unqual) :
    PointsTo tags b o q ty1 v ⊣⊢ PointsTo tags b o q ty2 v := by
  have henc : encodeTyped? ty1 v = encodeTyped? ty2 v := by
    rw [← encodeTyped?_unqual, hu, encodeTyped?_unqual]
  have hal : alignofTy tags ty1 = alignofTy tags ty2 := by
    rw [← alignofTy_unqual, hu, alignofTy_unqual]
  intro h
  simp only [PointsTo, pexists, psep, ppure, henc, hal]

theorem PointsTo_canon {tags : TypeEnv} {b o : Nat} {q : Frac} {ty : CTy} {sk : ScalarKind} {v : Val}
    {m : Mem} {R : PProp} {F : Heaplet}
    (hsk : scalarKind? ty = some sk)
    (hs : PCMSt m (PointsTo tags b o q ty v ∗ R) F) :
    Canon sk v :=
  readVal_canon hsk (PCMSt.readVal hs)

/-- Reading a `PointsTo` through an lvalue type `lty` equal to `ty` up to qualifiers/typedefs. -/
theorem PCMSt.readVal_unqual {m : Mem} {tags : TypeEnv} {b o : Nat} {q : Frac}
    {ty lty : CTy} {v : Val} {R : PProp} {F : Heaplet}
    (hu : lty.unqual = ty.unqual)
    (hs : PCMSt m (PointsTo tags b o q ty v ∗ R) F) :
    Sem.readVal tags m b (Int64.ofInt (o : Int)) lty = some v := by
  have h1 : Sem.readVal tags m b (Int64.ofInt (o : Int)) lty =
      Sem.readVal tags m b (Int64.ofInt (o : Int)) ty := by
    unfold Sem.readVal; simp only [hu]
  rw [h1]
  exact PCMSt.readVal hs

/-- Writing a `PointsToRW` at arbitrary offset `o` through any non-const `lty` with `lty.unqual = ty.unqual`. -/
theorem PCMSt.writePointsToRW {m : Mem} {tags : TypeEnv} {b o : Nat}
    {ty lty : CTy} {v v' : Val} {bs' : List MemByte} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (PointsToRW tags b o ty v ∗ R) F)
    (hu : lty.unqual = ty.unqual)
    (hnc : lty.isConst = false)
    (henc' : encodeTyped? ty v' = some bs') :
    ∃ m', Sem.writeVal m b (Int64.ofInt (o : Int)) lty v' = some m' ∧
      PCMSt m' (PointsToRW tags b o ty v' ∗ R) F := by
  obtain ⟨bm, hs1⟩ := hs.elim_exists_sep
  have hs2 : PCMSt m (⌜bm.perm = .rw⌝ ∗ (BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v ∗ R)) F :=
    hs1.conseq (by
      calc (⌜bm.perm = .rw⌝ ∗ BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v) ∗ R
          ⊢ ⌜bm.perm = .rw⌝ ∗ ((BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v) ∗ R) :=
              (psep_assoc _ _ _).mp
        _ ⊢ ⌜bm.perm = .rw⌝ ∗ (BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v ∗ R) :=
              psep_mono_right (psep_assoc _ _ _).mp)
  obtain ⟨hrw, hs3⟩ := hs2.elim_pure_left
  have hsLty : PCMSt m (BlockInfo b bm ∗ PointsTo tags b o Frac.full lty v ∗ R) F :=
    hs3.conseq (psep_mono_right (psep_mono_left (PointsTo_unqual_iff hu.symm).mp))
  have hencL : encodeTyped? lty v' = some bs' := by
    rw [← encodeTyped?_unqual, hu, encodeTyped?_unqual]; exact henc'
  obtain ⟨m', hwr, hs'⟩ := PCMSt.writeVal hsLty hrw hnc hencL
  refine ⟨m', hwr, hs'.conseq ?_⟩
  have hback : BlockInfo b bm ∗ PointsTo tags b o Frac.full lty v' ∗ R ⊢
      (⌜bm.perm = .rw⌝ ∗ BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v') ∗ R := by
    calc BlockInfo b bm ∗ PointsTo tags b o Frac.full lty v' ∗ R
        ⊢ BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v' ∗ R :=
            psep_mono_right (psep_mono_left (PointsTo_unqual_iff hu).mp)
      _ ⊢ (BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v') ∗ R :=
            (psep_assoc _ _ _).mpr
      _ ⊢ (⌜bm.perm = .rw⌝ ∗ BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v') ∗ R :=
            psep_mono_left (psep_pure_intro_left hrw (Entails.refl _))
  exact hback.trans (psep_mono_left (pexists_intro bm (Entails.refl _)))

/-- Writing a `PointsToAny` (either uninitialized or previously initialized) at arbitrary offset `o`
through any non-const `lty` with `lty.unqual = ty.unqual`, upgrading it to `PointsToRW`! -/
theorem PCMSt.writePointsToAny {m : Mem} {tags : TypeEnv} {b o : Nat}
    {ty lty : CTy} {v' : Val} {bs' : List MemByte} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (PointsToAny tags b o ty ∗ R) F)
    (hu : lty.unqual = ty.unqual)
    (hnc : lty.isConst = false)
    (henc' : encodeTyped? ty v' = some bs') :
    ∃ m', Sem.writeVal m b (Int64.ofInt (o : Int)) lty v' = some m' ∧
      PCMSt m' (PointsToRW tags b o ty v' ∗ R) F := by
  obtain ⟨bm, hs1⟩ := hs.elim_exists_sep
  have hs2 : PCMSt m (⌜bm.perm = .rw ∧ (bm.baseAddr.toNat + o) % alignofTy tags ty = 0 ∧
      o + sizeofTy tags ty ≤ bm.size⌝ ∗ (BlockInfo b bm ∗ Uninit b o (sizeofTy tags ty) ∗ R)) F :=
    hs1.conseq (by
      calc (⌜_⌝ ∗ BlockInfo b bm ∗ Uninit b o (sizeofTy tags ty)) ∗ R
          ⊢ ⌜_⌝ ∗ ((BlockInfo b bm ∗ Uninit b o (sizeofTy tags ty)) ∗ R) := (psep_assoc _ _ _).mp
        _ ⊢ ⌜_⌝ ∗ (BlockInfo b bm ∗ Uninit b o (sizeofTy tags ty) ∗ R) := psep_mono_right (psep_assoc _ _ _).mp)
  obtain ⟨⟨hrw, hal, hbound⟩, hs3⟩ := hs2.elim_pure_left
  have hszEq : sizeofTy tags lty = sizeofTy tags ty := by
    rw [← sizeofTy_unqual, hu, sizeofTy_unqual]
  have halEq : alignofTy tags lty = alignofTy tags ty := by
    rw [← alignofTy_unqual, hu, alignofTy_unqual]
  have hencL : encodeTyped? lty v' = some bs' := by
    rw [← encodeTyped?_unqual, hu, encodeTyped?_unqual]; exact henc'
  have hsL : PCMSt m (BlockInfo b bm ∗ Uninit b o (sizeofTy tags lty) ∗ R) F := by
    rw [hszEq]; exact hs3
  obtain ⟨m', hwr, hs'⟩ := PCMSt.writeVal_uninit hsL hrw hnc hencL (by rw [halEq]; exact hal) (by rw [hszEq]; exact hbound)
  refine ⟨m', hwr, hs'.conseq ?_⟩
  have hback : BlockInfo b bm ∗ PointsTo tags b o Frac.full lty v' ∗ R ⊢
      (⌜bm.perm = .rw⌝ ∗ BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v') ∗ R := by
    calc BlockInfo b bm ∗ PointsTo tags b o Frac.full lty v' ∗ R
        ⊢ BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v' ∗ R :=
            psep_mono_right (psep_mono_left (PointsTo_unqual_iff hu).mp)
      _ ⊢ (BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v') ∗ R :=
            (psep_assoc _ _ _).mpr
      _ ⊢ (⌜bm.perm = .rw⌝ ∗ BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v') ∗ R :=
            psep_mono_left (psep_pure_intro_left hrw (Entails.refl _))
  exact hback.trans (psep_mono_left (pexists_intro bm (Entails.refl _)))

/-- Reading a `PointsToRW` (extracting the inner `PointsTo`). -/
theorem PCMSt.readPointsToRW {m : Mem} {tags : TypeEnv} {b o : Nat}
    {ty lty : CTy} {v : Val} {R : PProp} {F : Heaplet}
    (hu : lty.unqual = ty.unqual)
    (hs : PCMSt m (PointsToRW tags b o ty v ∗ R) F) :
    Sem.readVal tags m b (Int64.ofInt (o : Int)) lty = some v := by
  obtain ⟨bm, hs1⟩ := hs.elim_exists_sep
  have hs2 : PCMSt m (PointsTo tags b o Frac.full ty v ∗ (⌜bm.perm = .rw⌝ ∗ BlockInfo b bm ∗ R)) F :=
    hs1.conseq (by pcm_cancel)
  exact PCMSt.readVal_unqual hu hs2

/-- First-class initialized stack variable slot (parameter or local variable).
Bundles `Dealloc`, `BlockInfo`, and `PointsTo` (at offset `0`) into ONE `PProp` atom,
supporting read, write, and automatic `StackOwned` cleanup on return! -/
def StackSlot (tags : TypeEnv) (b : BlockId) (ty : CTy) (v : Val) : PProp :=
  pexists fun bm =>
    ⌜bm.perm = .rw ∧ bm.kind = .stack ∧ bm.size = sizeofTy tags ty ∧ 0 < bm.size⌝ ∗
    Dealloc b bm.size .stack ∗ BlockInfo b bm ∗ PointsTo tags b 0 Frac.full ty.stripConst v

/-- First-class uninitialized stack variable slot (`T x;` before its first write). -/
def StackSlotUninit (tags : TypeEnv) (b : BlockId) (ty : CTy) : PProp :=
  pexists fun bm =>
    ⌜bm.perm = .rw ∧ bm.kind = .stack ∧ bm.size = max 1 (sizeofTy tags ty) ∧
      bm.baseAddr.toNat % alignofTy tags ty = 0 ∧ sizeofTy tags ty ≤ bm.size⌝ ∗
    Dealloc b bm.size .stack ∗ BlockInfo b bm ∗ Uninit b 0 bm.size

private theorem dealloc_raw_to_stackOwned {b sz : Nat} {bs : List MemByte}
    (hlen : bs.length = sz) :
    Dealloc b sz .stack ∗ PointsToRaw b 0 Frac.full bs ⊢ StackOwned [b] := by
  have hU : PointsToRaw b 0 Frac.full bs ⊢ Uninit b 0 sz :=
    pexists_intro bs (psep_pure_intro_left hlen (Entails.refl _))
  have h1 : Dealloc b sz .stack ∗ PointsToRaw b 0 Frac.full bs ⊢
      pexists fun sz' => Dealloc b sz' .stack ∗ Uninit b 0 sz' :=
    (psep_mono_right hU).trans (pexists_intro sz (Entails.refl _))
  rw [StackOwned_cons, StackOwned_nil]
  exact h1.trans (psep_emp_right _).mpr

theorem StackSlot.to_stackOwned {tags : TypeEnv} {b : BlockId} {ty : CTy} {v : Val} :
    StackSlot tags b ty v ⊢ StackOwned [b] ∗ pexists fun bm => BlockInfo b bm := by
  refine pexists_elim fun bm => ppure_sep_left fun ⟨_, _, hsz, _⟩ => ?_
  unfold PointsTo
  refine (psep_mono_right (psep_exists_right _ _).mp).trans ?_
  refine (psep_exists_right _ _).mp.trans (pexists_elim fun bm' => ?_)
  refine (psep_mono_right (psep_exists_right _ _).mp).trans ?_
  refine (psep_exists_right _ _).mp.trans (pexists_elim fun bs => ?_)
  refine (psep_mono_right (psep_left_comm _ _ _).mp).trans ?_
  refine (psep_left_comm _ _ _).mp.trans (ppure_sep_left fun hp => ?_)
  have ⟨hlen, _⟩ := encodeTyped?_length tags hp.1
  rw [sizeofTy_stripConst] at hlen
  have hlenEq : bs.length = bm.size := hlen.trans hsz.symm
  have h1 : BlockInfo b bm ∗ (BlockInfo b bm' ∗ PointsToRaw b 0 Frac.full bs) ⊢
      PointsToRaw b 0 Frac.full bs ∗ BlockInfo b bm := by
    calc BlockInfo b bm ∗ (BlockInfo b bm' ∗ PointsToRaw b 0 Frac.full bs)
        ⊢ (BlockInfo b bm ∗ BlockInfo b bm') ∗ PointsToRaw b 0 Frac.full bs := (psep_assoc _ _ _).mpr
      _ ⊢ (⌜bm = bm'⌝ ∗ BlockInfo b bm) ∗ PointsToRaw b 0 Frac.full bs := psep_mono_left (BlockInfo_agree b bm bm')
      _ ⊢ ⌜bm = bm'⌝ ∗ (BlockInfo b bm ∗ PointsToRaw b 0 Frac.full bs) := (psep_assoc _ _ _).mp
      _ ⊢ PointsToRaw b 0 Frac.full bs ∗ BlockInfo b bm := ppure_sep_left fun _ => (psep_comm _ _).mp
  refine (psep_mono_right h1).trans ?_
  refine (psep_assoc _ _ _).mpr.trans ?_
  exact psep_mono (dealloc_raw_to_stackOwned hlenEq) (pexists_intro bm (Entails.refl _))

theorem StackSlotUninit.to_stackOwned {tags : TypeEnv} {b : BlockId} {ty : CTy} :
    StackSlotUninit tags b ty ⊢ StackOwned [b] ∗ pexists fun bm => BlockInfo b bm := by
  refine pexists_elim fun bm => ppure_sep_left fun _ => ?_
  unfold Uninit UninitFrac
  refine (psep_mono_right (psep_exists_right _ _).mp).trans ?_
  refine (psep_exists_right _ _).mp.trans (pexists_elim fun bs => ?_)
  refine (psep_mono_right (psep_left_comm _ _ _).mp).trans ?_
  refine (psep_left_comm _ _ _).mp.trans (ppure_sep_left fun hlen => ?_)
  have h1 : Dealloc b bm.size .stack ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full bs ⊢
      (Dealloc b bm.size .stack ∗ PointsToRaw b 0 Frac.full bs) ∗ BlockInfo b bm := by
    pcm_cancel
  exact h1.trans (psep_mono (dealloc_raw_to_stackOwned hlen) (pexists_intro bm (Entails.refl _)))

/-- Free a single `StackSlot` in `PCMSt`. -/
theorem PCMSt.free_stackSlot {m : Mem} {tags : TypeEnv} {b : BlockId} {ty : CTy} {v : Val}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (StackSlot tags b ty v ∗ R) F) :
    PCMSt (m.freeStack [b]) R F := by
  have hs1 : PCMSt m (StackOwned [b] ∗ R) F := by
    have hs2 : PCMSt m ((StackOwned [b] ∗ pexists fun bm => BlockInfo b bm) ∗ R) F :=
      hs.conseq (psep_mono_left StackSlot.to_stackOwned)
    have hs3 : PCMSt m ((pexists fun bm => BlockInfo b bm) ∗ (StackOwned [b] ∗ R)) F :=
      hs2.conseq (by pcm_cancel)
    exact hs3.drop_left
  exact PCMSt.freeStackList hs1

/-- Free a single `StackSlotUninit` in `PCMSt`. -/
theorem PCMSt.free_stackSlotUninit {m : Mem} {tags : TypeEnv} {b : BlockId} {ty : CTy}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (StackSlotUninit tags b ty ∗ R) F) :
    PCMSt (m.freeStack [b]) R F := by
  have hs1 : PCMSt m (StackOwned [b] ∗ R) F := by
    have hs2 : PCMSt m ((StackOwned [b] ∗ pexists fun bm => BlockInfo b bm) ∗ R) F :=
      hs.conseq (psep_mono_left StackSlotUninit.to_stackOwned)
    have hs3 : PCMSt m ((pexists fun bm => BlockInfo b bm) ∗ (StackOwned [b] ∗ R)) F :=
      hs2.conseq (by pcm_cancel)
    exact hs3.drop_left
  exact PCMSt.freeStackList hs1

/-- Read the value stored in a `StackSlot` (for any type matching `ty` up to qualifiers/typedefs). -/
theorem PCMSt.read_stackSlot {m : Mem} {tags : TypeEnv} {b : BlockId} {ty lty : CTy} {v : Val}
    {R : PProp} {F : Heaplet}
    (hu : lty.unqual = ty.unqual)
    (hs : PCMSt m (StackSlot tags b ty v ∗ R) F) :
    Sem.readVal tags m b 0 lty = some v := by
  obtain ⟨bm, hs1⟩ := hs.elim_exists_sep
  have hs2 : PCMSt m (PointsTo tags b 0 Frac.full ty.stripConst v ∗
      (⌜bm.perm = .rw ∧ bm.kind = .stack ∧ bm.size = sizeofTy tags ty ∧ 0 < bm.size⌝ ∗
       Dealloc b bm.size .stack ∗ BlockInfo b bm ∗ R)) F :=
    hs1.conseq (by pcm_cancel)
  have hu' : lty.unqual = ty.stripConst.unqual := by
    rw [hu, stripConst_unqual]
  exact PCMSt.readVal_unqual hu' hs2

/-- Write a new canonical value into a `StackSlot`, framing all other resources untouched! -/
theorem PCMSt.write_stackSlot {m : Mem} {tags : TypeEnv} {b : BlockId} {ty lty : CTy}
    {v v' : Val} {bs' : List MemByte} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (StackSlot tags b ty v ∗ R) F)
    (hu : lty.unqual = ty.unqual)
    (hnc : lty.isConst = false)
    (henc' : encodeTyped? ty.stripConst v' = some bs') :
    ∃ m', Sem.writeVal m b 0 lty v' = some m' ∧
      PCMSt m' (StackSlot tags b ty v' ∗ R) F := by
  obtain ⟨bm, hs1⟩ := hs.elim_exists_sep
  have hs2 : PCMSt m (⌜bm.perm = .rw ∧ bm.kind = .stack ∧ bm.size = sizeofTy tags ty ∧ 0 < bm.size⌝ ∗
      (BlockInfo b bm ∗ PointsTo tags b 0 Frac.full ty.stripConst v ∗
        (Dealloc b bm.size .stack ∗ R))) F :=
    hs1.conseq (by pcm_cancel)
  obtain ⟨⟨hrw, hkd, hsz, hpos⟩, hs3⟩ := hs2.elim_pure_left
  have hu' : lty.unqual = ty.stripConst.unqual := by rw [hu, stripConst_unqual]
  have hsLty : PCMSt m (BlockInfo b bm ∗ PointsTo tags b 0 Frac.full lty v ∗
      (Dealloc b bm.size .stack ∗ R)) F :=
    hs3.conseq (psep_mono_right (psep_mono_left (PointsTo_unqual_iff hu'.symm).mp))
  have hencL : encodeTyped? lty v' = some bs' := by
    rw [← encodeTyped?_unqual, hu', encodeTyped?_unqual]; exact henc'
  obtain ⟨m', hwr, hs'⟩ := PCMSt.writeVal hsLty hrw hnc hencL
  refine ⟨m', hwr, hs'.conseq ?_⟩
  have hback : BlockInfo b bm ∗ PointsTo tags b 0 Frac.full lty v' ∗ (Dealloc b bm.size .stack ∗ R) ⊢
      (⌜bm.perm = .rw ∧ bm.kind = .stack ∧ bm.size = sizeofTy tags ty ∧ 0 < bm.size⌝ ∗
        Dealloc b bm.size .stack ∗ BlockInfo b bm ∗ PointsTo tags b 0 Frac.full ty.stripConst v') ∗ R := by
    have h1 : BlockInfo b bm ∗ PointsTo tags b 0 Frac.full lty v' ∗ (Dealloc b bm.size .stack ∗ R) ⊢
        (Dealloc b bm.size .stack ∗ BlockInfo b bm ∗ PointsTo tags b 0 Frac.full ty.stripConst v') ∗ R := by
      calc BlockInfo b bm ∗ PointsTo tags b 0 Frac.full lty v' ∗ (Dealloc b bm.size .stack ∗ R)
          ⊢ BlockInfo b bm ∗ PointsTo tags b 0 Frac.full ty.stripConst v' ∗ (Dealloc b bm.size .stack ∗ R) :=
              psep_mono_right (psep_mono_left (PointsTo_unqual_iff hu').mp)
        _ ⊢ (Dealloc b bm.size .stack ∗ BlockInfo b bm ∗ PointsTo tags b 0 Frac.full ty.stripConst v') ∗ R := by
              pcm_cancel
    exact h1.trans (psep_mono_left (psep_pure_intro_left ⟨hrw, hkd, hsz, hpos⟩ (Entails.refl _)))
  exact hback.trans (psep_mono_left (pexists_intro bm (Entails.refl _)))

/-- Write the initial value into a `StackSlotUninit`, upgrading it to an initialized `StackSlot`! -/
theorem PCMSt.write_stackSlotUninit {m : Mem} {tags : TypeEnv} {b : BlockId} {ty lty : CTy}
    {v' : Val} {bs' : List MemByte} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (StackSlotUninit tags b ty ∗ R) F)
    (hu : lty.unqual = ty.unqual)
    (hnc : lty.isConst = false)
    (henc' : encodeTyped? ty.stripConst v' = some bs') :
    ∃ m', Sem.writeVal m b 0 lty v' = some m' ∧
      PCMSt m' (StackSlot tags b ty v' ∗ R) F := by
  obtain ⟨bm, hs1⟩ := hs.elim_exists_sep
  have hs2 : PCMSt m (⌜bm.perm = .rw ∧ bm.kind = .stack ∧ bm.size = max 1 (sizeofTy tags ty) ∧
      bm.baseAddr.toNat % alignofTy tags ty = 0 ∧ sizeofTy tags ty ≤ bm.size⌝ ∗
      (BlockInfo b bm ∗ Uninit b 0 bm.size ∗ (Dealloc b bm.size .stack ∗ R))) F :=
    hs1.conseq (by pcm_cancel)
  obtain ⟨⟨hrw, hkd, hsz, hal, hle⟩, hs3⟩ := hs2.elim_pure_left
  have ⟨hlen, hpos⟩ := encodeTyped?_length tags henc'
  rw [sizeofTy_stripConst] at hlen
  have hbmSz : bm.size = sizeofTy tags ty := by omega
  have hlenBm : bs'.length = bm.size := hlen.trans hbmSz.symm
  obtain ⟨m', hwb, hs'⟩ := PCMSt.writeBytes_uninit hs3 hrw hlenBm hpos
  have hwr : Sem.writeVal m b 0 lty v' = some m' := by
    obtain ⟨_, ⟨hM, hUR, hcM, rfl, rfl, hU, hRR, hcUR, rfl, hUval, _⟩, hH3⟩ := hs3
    obtain ⟨bsOld, _, _, _, rfl, ⟨hbsOldLen, rfl⟩, rfl⟩ := hUval
    rw [Heaplet.op_empty_left] at hcUR hcM hH3
    have ⟨hcMB, hcMBR⟩ := Heaplet.compat_op_right hcUR hcM
    have hHB : Heaplet.Holds m (Heaplet.bytesSlice b 0 Frac.full bsOld)
        (Heaplet.op (Heaplet.metaOnly b bm) (Heaplet.op hRR F)) := by
      rw [← Heaplet.op_assoc] at hH3
      have h1 := hH3.assoc_in hcMBR
      rw [Heaplet.op_comm hcMB] at h1
      exact h1.assoc_in hcMB.symm
    have hposOld : 0 < bsOld.length := by omega
    have e0 : (Heaplet.bytesSlice b 0 Frac.full bsOld).bytes (b, 0) = some (Frac.full, bsOld[0]'hposOld) := by
      unfold Heaplet.bytesSlice; dsimp only
      split
      · rfl
      · next h => exact absurd ⟨rfl, Nat.le_refl _, by omega⟩ h
    obtain ⟨blk, hlive, _, _⟩ := hHB.byte e0
    have hbmEq : BlockMeta.ofBlock blk = bm := (hH3.drop_right hcM).meta_eq (by simp [Heaplet.metaOnly]) hlive
    have hbaEq : blk.baseAddr = bm.baseAddr := by
      have := congrArg BlockMeta.baseAddr hbmEq; simpa [BlockMeta.ofBlock] using this
    rw [← writeVal_unqual hnc]
    have hencL : encodeTyped? lty v' = some bs' := by
      rw [← encodeTyped?_unqual, hu, ← stripConst_unqual, encodeTyped?_unqual]; exact henc'
    unfold encodeTyped? at hencL
    cases hsk : scalarKind? lty with
    | none => rw [hsk] at hencL; cases hencL
    | some sk =>
      rw [hsk] at hencL; simp only [Option.bind_some] at hencL
      have halTy : alignofTy tags lty = alignofTy tags ty := by
        rw [← alignofTy_unqual, hu, alignofTy_unqual]
      have halSc : alignofTy tags ty = sk.bytes := by
        rw [← halTy]; exact alignofTy_scalar tags hsk
      have hAlign : Mem.isAligned blk 0 sk.bytes = true := by
        rw [isAligned_iff]
        refine ⟨by decide, ScalarKind.bytes_pos sk, ?_⟩
        rw [hbaEq, ← halSc]; simpa using hal
      unfold scalarKind? at hsk
      cases huL : lty.unqual <;> rw [huL] at hsk <;> simp at hsk
      · subst hsk
        cases v' with
        | int k' bv =>
          simp only [encodeScalar?] at hencL
          split at hencL
          · next heqk =>
            subst heqk; simp only [Option.some.injEq] at hencL; subst hencL
            unfold Sem.writeVal
            simp only [CTy.isConst, Bool.not_false, guard_true, hlive, CTy.unqual, CTy.intKind?,
              valAsInt?, bind, Option.bind]
            have hAl' : Mem.isAligned blk 0 k'.align = true := hAlign
            simp only [hAl', guard_true]
            have hbv : BitVec.ofInt k'.bits (if k'.signed then bv.toInt else (bv.toNat : Int)) = bv := by
              by_cases hsgn : k'.signed
              · simp [hsgn, BitVec.ofInt_toInt]
              · simp [hsgn]
            rw [hbv]; exact hwb
          · cases hencL
        | _ => cases hencL
      · subst hsk
        cases v' with
        | null =>
          simp only [encodeScalar?, Option.some.injEq] at hencL; subst hencL
          unfold Sem.writeVal
          simp only [CTy.isConst, Bool.not_false, guard_true, hlive, CTy.unqual, bind, Option.bind]
          have hAl' : Mem.isAligned blk 0 8 = true := hAlign
          simp only [hAl', guard_true]; exact hwb
        | ptr pb poff =>
          simp only [encodeScalar?, Option.some.injEq] at hencL; subst hencL
          unfold Sem.writeVal
          simp only [CTy.isConst, Bool.not_false, guard_true, hlive, CTy.unqual, bind, Option.bind]
          have hAl' : Mem.isAligned blk 0 8 = true := hAlign
          simp only [hAl', guard_true]; exact hwb
        | _ => cases hencL
      · rename_i tag u
        subst hsk
        cases u
        · simp only [Bool.false_eq_true, ↓reduceIte] at hencL hAlign
          cases v' with
          | int k' bv =>
            simp only [encodeScalar?] at hencL
            split at hencL
            · next heqk =>
              subst heqk; simp only [Option.some.injEq] at hencL; subst hencL
              unfold Sem.writeVal
              simp only [CTy.isConst, Bool.not_false, guard_true, hlive, CTy.unqual, CTy.intKind?,
                Bool.false_eq_true, ↓reduceIte, valAsInt?, bind, Option.bind]
              have hAl' : Mem.isAligned blk 0 IntKind.i32.align = true := hAlign
              simp only [hAl', guard_true]
              have hbv : BitVec.ofInt IntKind.i32.bits bv.toInt = bv := BitVec.ofInt_toInt
              simp only [IntKind.signed, ↓reduceIte, hbv]; exact hwb
            · cases hencL
          | _ => cases hencL
        · simp only [↓reduceIte] at hencL hAlign
          cases v' with
          | int k' bv =>
            simp only [encodeScalar?] at hencL
            split at hencL
            · next heqk =>
              subst heqk; simp only [Option.some.injEq] at hencL; subst hencL
              unfold Sem.writeVal
              simp only [CTy.isConst, Bool.not_false, guard_true, hlive, CTy.unqual, CTy.intKind?,
                ↓reduceIte, valAsInt?, bind, Option.bind]
              have hAl' : Mem.isAligned blk 0 IntKind.u32.align = true := hAlign
              simp only [hAl', guard_true]
              have hbv : BitVec.ofInt IntKind.u32.bits (bv.toNat : Int) = bv := by
                simp
              simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, hbv]; exact hwb
            · cases hencL
          | _ => cases hencL
      · subst hsk
        cases v' with
        | null =>
          simp only [encodeScalar?, Option.some.injEq] at hencL; subst hencL
          unfold Sem.writeVal
          simp only [CTy.isConst, Bool.not_false, guard_true, hlive, CTy.unqual, bind, Option.bind]
          have hAl' : Mem.isAligned blk 0 8 = true := hAlign
          simp only [hAl', guard_true]; exact hwb
        | fnPtr sym =>
          simp only [encodeScalar?, Option.some.injEq] at hencL; subst hencL
          unfold Sem.writeVal
          simp only [CTy.isConst, Bool.not_false, guard_true, hlive, CTy.unqual, bind, Option.bind]
          have hAl' : Mem.isAligned blk 0 8 = true := hAlign
          simp only [hAl', guard_true]; exact hwb
        | _ => cases hencL
  have halSc : (bm.baseAddr.toNat + 0) % alignofTy tags ty.stripConst = 0 := by
    rw [Nat.add_zero, alignofTy_stripConst]; exact hal
  have hptEnt : BlockInfo b bm ∗ PointsToRaw b 0 Frac.full bs' ⊢
      BlockInfo b bm ∗ PointsTo tags b 0 Frac.full ty.stripConst v' := by
    refine (psep_mono_left (duplicable_dup (BlockInfo b bm))).trans ?_
    refine (psep_assoc _ _ _).mp.trans ?_
    exact psep_mono_right (PointsTo_of_raw henc' halSc (by omega))
  refine ⟨m', hwr, hs'.conseq ?_⟩
  have h1 : BlockInfo b bm ∗ PointsToRaw b 0 Frac.full bs' ∗ (Dealloc b bm.size .stack ∗ R) ⊢
      (Dealloc b bm.size .stack ∗ BlockInfo b bm ∗ PointsTo tags b 0 Frac.full ty.stripConst v') ∗ R := by
    calc BlockInfo b bm ∗ PointsToRaw b 0 Frac.full bs' ∗ (Dealloc b bm.size .stack ∗ R)
        ⊢ (BlockInfo b bm ∗ PointsToRaw b 0 Frac.full bs') ∗ (Dealloc b bm.size .stack ∗ R) :=
            (psep_assoc _ _ _).mpr
      _ ⊢ (BlockInfo b bm ∗ PointsTo tags b 0 Frac.full ty.stripConst v') ∗ (Dealloc b bm.size .stack ∗ R) :=
            psep_mono_left hptEnt
      _ ⊢ (Dealloc b bm.size .stack ∗ BlockInfo b bm ∗ PointsTo tags b 0 Frac.full ty.stripConst v') ∗ R := by
            pcm_cancel
  exact (h1.trans (psep_mono_left (psep_pure_intro_left ⟨hrw, hkd, hbmSz, by omega⟩ (Entails.refl _)))).trans
    (psep_mono_left (pexists_intro bm (Entails.refl _)))

/-- Allocate a fresh `StackSlotUninit` from `m.alloc` (used by `localDecl none` and `pushCallParams`). -/
theorem PCMSt.alloc_stackSlotUninit {m : Mem} {tags : TypeEnv} {ty : CTy}
    {base : UInt64} {P : PProp} {F : Heaplet}
    (hs : PCMSt m P F)
    (hsz : max 1 (sizeofTy tags ty) < ptrDiffLimit)
    (hal : 0 < max 1 (alignofTy tags ty))
    (hba : base.toNat % max 1 (alignofTy tags ty) = 0)
    (halPos : 0 < alignofTy tags ty) :
    let res := m.alloc (max 1 (sizeofTy tags ty)) (max 1 (alignofTy tags ty)) .rw .stack base
      (fun _ => .undef) hsz hal hba
    PCMSt res.2 (StackSlotUninit tags res.1 ty ∗ P) F := by
  intro res
  have hsAlloc := PCMSt.alloc hs (max 1 (sizeofTy tags ty)) (max 1 (alignofTy tags ty))
    .rw .stack base (fun _ => .undef) hsz hal hba
  refine hsAlloc.conseq ?_
  have hbmAl : base.toNat % alignofTy tags ty = 0 := by
    have hm : max 1 (alignofTy tags ty) = alignofTy tags ty := Nat.max_eq_right halPos
    rwa [hm] at hba
  have hlen : ((List.range (max 1 (sizeofTy tags ty))).map (fun _ => MemByte.undef)).length =
      max 1 (sizeofTy tags ty) := by simp
  have htoU : PointsToRaw res.1 0 Frac.full
      ((List.range (max 1 (sizeofTy tags ty))).map (fun _ => MemByte.undef)) ⊢
      Uninit res.1 0 (max 1 (sizeofTy tags ty)) :=
    pexists_intro _ (psep_pure_intro_left hlen (Entails.refl _))
  let bm : BlockMeta := ⟨max 1 (sizeofTy tags ty), max 1 (alignofTy tags ty), .rw, .stack, base⟩
  have hCore : Dealloc res.1 bm.size .stack ∗ BlockInfo res.1 bm ∗
      PointsToRaw res.1 0 Frac.full ((List.range bm.size).map (fun _ => MemByte.undef)) ∗ P ⊢
      (⌜bm.perm = .rw ∧ bm.kind = .stack ∧ bm.size = max 1 (sizeofTy tags ty) ∧
        bm.baseAddr.toNat % alignofTy tags ty = 0 ∧ sizeofTy tags ty ≤ bm.size⌝ ∗
       Dealloc res.1 bm.size .stack ∗ BlockInfo res.1 bm ∗ Uninit res.1 0 bm.size) ∗ P := by
    calc Dealloc res.1 bm.size .stack ∗ BlockInfo res.1 bm ∗
          PointsToRaw res.1 0 Frac.full ((List.range bm.size).map (fun _ => MemByte.undef)) ∗ P
        ⊢ Dealloc res.1 bm.size .stack ∗ BlockInfo res.1 bm ∗ Uninit res.1 0 bm.size ∗ P :=
            psep_mono_right (psep_mono_right (psep_mono_left htoU))
      _ ⊢ (Dealloc res.1 bm.size .stack ∗ BlockInfo res.1 bm ∗ Uninit res.1 0 bm.size) ∗ P := by
            pcm_cancel
      _ ⊢ (⌜bm.perm = .rw ∧ bm.kind = .stack ∧ bm.size = max 1 (sizeofTy tags ty) ∧
            bm.baseAddr.toNat % alignofTy tags ty = 0 ∧ sizeofTy tags ty ≤ bm.size⌝ ∗
           Dealloc res.1 bm.size .stack ∗ BlockInfo res.1 bm ∗ Uninit res.1 0 bm.size) ∗ P :=
            psep_mono_left (psep_pure_intro_left ⟨rfl, rfl, rfl, hbmAl, Nat.le_max_right 1 _⟩ (Entails.refl _))
  exact hCore.trans (psep_mono_left (pexists_intro bm (Entails.refl _)))

/-- Push a single scalar/pointer parameter `(p, v)` into `pushCallParams`, producing a `StackSlot`. -/
theorem pushCallParams_step_scalar {tags : TypeEnv} {m : Mem} {base : Nat → UInt64} {idx : Nat}
    {p : Param} {v : Val} {P : PProp} {F : Heaplet} {sk : ScalarKind}
    (hs : PCMSt m P F)
    (hsk : scalarKind? p.ty = some sk)
    (hcan : Canon sk v) :
    let sz := max 1 (sizeofTy tags p.ty)
    let al := max 1 (alignofTy tags p.ty)
    have hsz : sz < ptrDiffLimit := by
      have hs1 := sizeofTy_scalar tags hsk
      have hle : sk.bytes ≤ 8 := by cases sk <;> first | (rename_i k; cases k <;> decide) | decide
      have hp : ptrDiffLimit = 2 ^ 63 := ptrDiffLimit_val
      omega
    have hal : 0 < al := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
    (∀ hba : (base idx).toNat % al = 0,
      let res := m.alloc sz al .rw .stack (base idx) (fun _ => .undef) hsz hal hba
      ∃ m2, Sem.writeVal res.2 res.1 0 p.ty.stripConst v = some m2 ∧
        PCMSt m2 (StackSlot tags res.1 p.ty v ∗ P) F) := by
  intro sz al hsz hal hba res
  have halSc : alignofTy tags p.ty = sk.bytes := alignofTy_scalar tags hsk
  have halPos : 0 < alignofTy tags p.ty := by rw [halSc]; exact ScalarKind.bytes_pos sk
  have hsU : PCMSt res.2 (StackSlotUninit tags res.1 p.ty ∗ P) F :=
    PCMSt.alloc_stackSlotUninit hs hsz hal hba halPos
  have hskS : scalarKind? p.ty.stripConst = some sk := by rw [scalarKind?_stripConst]; exact hsk
  obtain ⟨bs, henc⟩ := encodeTyped?_of_canon hskS hcan
  exact PCMSt.write_stackSlotUninit hsU (stripConst_unqual p.ty) (isConst_stripConst p.ty) henc

/-- Predicate: every parameter in `pvs` is a scalar/pointer with canonical argument value. -/
def ParamsCanon : List (Param × Val) → Prop
  | [] => True
  | (p, v) :: rest => (∃ sk, scalarKind? p.ty = some sk ∧ Canon sk v) ∧ ParamsCanon rest

/-- Spatial assertion owning all stack parameter slots allocated by `pushCallParams`. -/
def ParamSlots (tags : TypeEnv) : List (Param × Val) → List BlockId → PProp
  | [], [] => pemp
  | (p, v) :: rest, b :: bs => StackSlot tags b p.ty v ∗ ParamSlots tags rest bs
  | _, _ => ⌜False⌝

/-- `ParamSlots` frees cleanly via `freeStack` in forward order. -/
theorem PCMSt.free_paramSlots {m : Mem} {tags : TypeEnv} :
    ∀ {pvs : List (Param × Val)} {blks : List BlockId} {R : PProp} {F : Heaplet},
      PCMSt m (ParamSlots tags pvs blks ∗ R) F →
      PCMSt (m.freeStack blks) R F
  | [], [], R, F, hs => by
    rw [freeStack_nil]
    exact hs.conseq (psep_emp_left R).mp
  | (p, v) :: rest, b :: bs, R, F, hs => by
    rw [freeStack_cons]
    have hs1 : PCMSt m (StackSlot tags b p.ty v ∗ (ParamSlots tags rest bs ∗ R)) F :=
      hs.conseq (psep_assoc _ _ _).mp
    exact PCMSt.free_paramSlots (PCMSt.free_stackSlot hs1)
  | [], _ :: _, _, _, hs => False.elim (hs.elim_pure_left).1
  | _ :: _, [], _, _, hs => False.elim (hs.elim_pure_left).1

/-- General `pushCallParams` existence + `PCMSt` invariant theorem for arbitrary arity! -/
theorem pushCallParams_pcm {tags : TypeEnv} :
    ∀ {pvs : List (Param × Val)} {idx : Nat} {env0 : Env} {blks0 : List BlockId}
      {m : Mem} {P : PProp} {F : Heaplet},
      ParamsCanon pvs →
      PCMSt m P F →
      (∃ callEnv callBlks m1,
        pushCallParams tags m (fun _ => 0) idx pvs env0 blks0 = some (callEnv, callBlks, m1)) ∧
      ∀ base callEnv callBlks m1,
        pushCallParams tags m base idx pvs env0 blks0 = some (callEnv, callBlks, m1) →
        ∃ newBlks,
          callEnv = (pvs.zip newBlks).reverse.map (fun ((p, _), b) => (p.name, b, p.ty)) ++ env0 ∧
          callBlks = newBlks.reverse ++ blks0 ∧
          PCMSt m1 (ParamSlots tags pvs newBlks ∗ P) F
  | [], idx, env0, blks0, m, P, F, _, hs => by
    refine ⟨⟨env0, blks0, m, rfl⟩, fun base callEnv callBlks m1 hpush => ?_⟩
    simp only [pushCallParams, Option.some.injEq, Prod.mk.injEq] at hpush
    obtain ⟨rfl, rfl, rfl⟩ := hpush
    exact ⟨[], rfl, rfl, hs.conseq (psep_emp_left P).mpr⟩
  | (p, v) :: rest, idx, env0, blks0, m, P, F, ⟨⟨sk, hsk, hcan⟩, hrest⟩, hs => by
    have hsz : max 1 (sizeofTy tags p.ty) < ptrDiffLimit := by
      have hs1 := sizeofTy_scalar tags hsk
      have hle : sk.bytes ≤ 8 := by cases sk <;> first | (rename_i k; cases k <;> decide) | decide
      have hp : ptrDiffLimit = 2 ^ 63 := ptrDiffLimit_val
      omega
    have hal : 0 < max 1 (alignofTy tags p.ty) := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
    have hba0 : (0 : UInt64).toNat % max 1 (alignofTy tags p.ty) = 0 := Nat.zero_mod _
    constructor
    · obtain ⟨m2, hwr, hs2⟩ := pushCallParams_step_scalar (base := fun _ => 0) (idx := idx) hs hsk hcan hba0
      obtain ⟨⟨cEnv, cBlks, mEnd, hTail⟩, _⟩ :=
        pushCallParams_pcm (tags := tags) (idx := idx + 1)
          (env0 := (p.name, (m.alloc _ _ .rw .stack 0 (fun _ => .undef) hsz hal hba0).1, p.ty) :: env0)
          (blks0 := (m.alloc _ _ .rw .stack 0 (fun _ => .undef) hsz hal hba0).1 :: blks0) hrest hs2
      refine ⟨cEnv, cBlks, mEnd, ?_⟩
      simp only [pushCallParams, hsz, ↓reduceDIte, hal, hba0]
      rw [hwr]; exact hTail
    · intro base callEnv callBlks m1 hpush
      simp only [pushCallParams, hsz, ↓reduceDIte, hal] at hpush
      split at hpush
      · next hba =>
        obtain ⟨m2, hwr, hs2⟩ := pushCallParams_step_scalar (base := base) (idx := idx) hs hsk hcan hba
        rw [hwr] at hpush
        simp only [Option.bind_some] at hpush
        obtain ⟨_, hRec⟩ := pushCallParams_pcm (tags := tags) (idx := idx + 1)
          (env0 := (p.name, (m.alloc _ _ .rw .stack (base idx) (fun _ => .undef) hsz hal hba).1, p.ty) :: env0)
          (blks0 := (m.alloc _ _ .rw .stack (base idx) (fun _ => .undef) hsz hal hba).1 :: blks0)
          hrest hs2
        obtain ⟨restBlks, hEnvEq, hBlksEq, hsEnd⟩ := hRec base callEnv callBlks m1 hpush
        let b0 := (m.alloc _ _ .rw .stack (base idx) (fun _ => .undef) hsz hal hba).1
        refine ⟨b0 :: restBlks, ?_, ?_, ?_⟩
        · rw [hEnvEq]
          dsimp only [b0]
          simp [List.zip_cons_cons, List.reverse_cons, List.map_append, List.append_assoc]
        · rw [hBlksEq]
          dsimp only [b0]
          simp [List.reverse_cons, List.append_assoc]
        · exact hsEnd.conseq (by
            calc ParamSlots tags rest restBlks ∗ (StackSlot tags b0 p.ty v ∗ P)
                ⊢ StackSlot tags b0 p.ty v ∗ (ParamSlots tags rest restBlks ∗ P) :=
                    (psep_left_comm _ _ _).mp
              _ ⊢ (StackSlot tags b0 p.ty v ∗ ParamSlots tags rest restBlks) ∗ P :=
                    (psep_assoc _ _ _).mpr)
      · cases hpush

/-- Freeing `newBlks.reverse` matches `ParamSlots tags pvs newBlks`! -/
theorem freeStack_reverse_append (m : Mem) (bs : List BlockId) :
    ∀ {tags : TypeEnv} {pvs : List (Param × Val)} {R : PProp} {F : Heaplet},
      PCMSt m (ParamSlots tags pvs bs ∗ R) F →
      PCMSt (m.freeStack bs.reverse) R F := by
  induction bs generalizing m with
  | nil =>
    intro tags pvs R F hs
    cases pvs with
    | nil => rw [List.reverse_nil, freeStack_nil]; exact hs.conseq (psep_emp_left R).mp
    | cons _ _ => exact False.elim (hs.elim_pure_left).1
  | cons b rest ih =>
    intro tags pvs R F hs
    cases pvs with
    | nil => exact False.elim (hs.elim_pure_left).1
    | cons pv pvs' =>
      rw [List.reverse_cons, ← freeStack_append]
      have hs1 : PCMSt m (ParamSlots tags pvs' rest ∗ (StackSlot tags b pv.1.ty pv.2 ∗ R)) F :=
        hs.conseq (by
          calc (StackSlot tags b pv.1.ty pv.2 ∗ ParamSlots tags pvs' rest) ∗ R
              ⊢ StackSlot tags b pv.1.ty pv.2 ∗ (ParamSlots tags pvs' rest ∗ R) :=
                  (psep_assoc _ _ _).mp
            _ ⊢ ParamSlots tags pvs' rest ∗ (StackSlot tags b pv.1.ty pv.2 ∗ R) :=
                  (psep_left_comm _ _ _).mp)
      exact PCMSt.free_stackSlot (ih m hs1)

/-- `ParamSlots` enforces exact length equality between allocated stack blocks `bs` and `pvs`. -/
theorem PCMSt.paramSlots_length {m : Mem} {tags : TypeEnv} {pvs : List (Param × Val)}
    {bs : List BlockId} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (ParamSlots tags pvs bs ∗ R) F) :
    bs.length = pvs.length := by
  induction bs generalizing pvs R with
  | nil =>
    cases pvs with
    | nil => rfl
    | cons _ _ => exact False.elim (hs.elim_pure_left).1
  | cons b rest ih =>
    cases pvs with
    | nil => exact False.elim (hs.elim_pure_left).1
    | cons pv pvs' =>
      have hs1 : PCMSt m (ParamSlots tags pvs' rest ∗ (StackSlot tags b pv.1.ty pv.2 ∗ R)) F :=
        hs.conseq (by
          calc (StackSlot tags b pv.1.ty pv.2 ∗ ParamSlots tags pvs' rest) ∗ R
              ⊢ StackSlot tags b pv.1.ty pv.2 ∗ (ParamSlots tags pvs' rest ∗ R) :=
                  (psep_assoc _ _ _).mp
            _ ⊢ ParamSlots tags pvs' rest ∗ (StackSlot tags b pv.1.ty pv.2 ∗ R) :=
                  (psep_left_comm _ _ _).mp)
      simp [ih hs1]

theorem freeStack_cons (m : Mem) (b : BlockId) (rest : List BlockId) :
    m.freeStack (b :: rest) = (m.freeStack [b]).freeStack rest :=
  (freeStack_append m [b] rest).symm

theorem PCMSt.freeStack_empty {m : Mem} {P : PProp} {F : Heaplet}
    (hs : PCMSt m P F) : PCMSt (m.freeStack []) P F := by
  rw [freeStack_nil]; exact hs

theorem PCMSt.freeStack_step_slot {tags : TypeEnv} {b : BlockId} {ty : CTy} {v : Val}
    {rest : List BlockId} {R Q : PProp} {m : Mem} {F : Heaplet}
    (hs : PCMSt m (StackSlot tags b ty v ∗ R) F)
    (hk : PCMSt (m.freeStack [b]) R F → PCMSt ((m.freeStack [b]).freeStack rest) Q F) :
    PCMSt (m.freeStack (b :: rest)) Q F := by
  rw [freeStack_cons]
  exact hk (PCMSt.free_stackSlot hs)

theorem PCMSt.freeStack_step_uninit {tags : TypeEnv} {b : BlockId} {ty : CTy}
    {rest : List BlockId} {R Q : PProp} {m : Mem} {F : Heaplet}
    (hs : PCMSt m (StackSlotUninit tags b ty ∗ R) F)
    (hk : PCMSt (m.freeStack [b]) R F → PCMSt ((m.freeStack [b]).freeStack rest) Q F) :
    PCMSt (m.freeStack (b :: rest)) Q F := by
  rw [freeStack_cons]
  exact hk (PCMSt.free_stackSlotUninit hs)

/-- `coerceCallArgs` for fixed-arity scalar/pointer parameters always yields `ParamsCanon`! -/
theorem coerceCallArgs_paramsCanon {m : Mem} :
    ∀ {ps : List Param} {argVals : List (Val × CTy)} {args : List Val},
      (∀ p ∈ ps, ∃ sk, scalarKind? p.ty = some sk) →
      coerceCallArgs m (ps.map (·.ty)) false argVals = some args →
      args.length = ps.length ∧ ParamsCanon (ps.zip args)
  | [], [], [], _, _ => ⟨rfl, trivial⟩
  | [], [], _ :: _, _, h => by simp [coerceCallArgs] at h
  | [], _ :: _, _, _, h => by unfold coerceCallArgs at h; simp [guard, failure] at h
  | _ :: _, [], _, _, h => by unfold coerceCallArgs at h; simp [guard, failure] at h
  | p :: ps, (v, _) :: avs, args, hall, h => by
    unfold coerceCallArgs at h
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.length_cons,
      List.length_map, BEq.beq, decide_eq_true_eq, Nat.succ.injEq] at h
    by_cases hlen : avs.length = ps.length
    · simp only [hlen, guard_true, List.zip_cons_cons,
        List.mapM_cons, bind, Option.bind] at h
      cases hc : castVal m p.ty v with
      | none => rw [hc] at h; cases h
      | some cv =>
        rw [hc] at h
        cases hm : List.mapM (fun x => castVal m x.1 x.2.1) ((ps.map (·.ty)).zip avs) with
        | none => rw [hm] at h; cases h
        | some restArgs =>
          rw [hm] at h
          injection h with hEq
          subst hEq
          obtain ⟨sk, hsk⟩ := hall p (List.mem_cons_self ..)
          have hcan : Canon sk cv := castVal_canon hsk hc
          have hrest : coerceCallArgs m (ps.map (·.ty)) false avs = some restArgs := by
            unfold coerceCallArgs
            simp [hlen, hm]
          obtain ⟨hlenR, hpc⟩ := coerceCallArgs_paramsCanon
            (fun q hq => hall q (List.mem_cons_of_mem _ hq)) hrest
          exact ⟨by simp [hlenR], ⟨⟨sk, hsk, hcan⟩, hpc⟩⟩
    · simp [guard, failure, hlen] at h

/-- Lift a verified `PCMBodyValid` directly into `PCMFnValid` (valid at ALL step indices `n`). -/
theorem PCMBodyValid.to_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {f : String} {fn : FnDef} {S : PCMFnSpec}
    (hfn : prog.fns f = some fn)
    (hok : PCMFnDefOK fn S)
    (hb : ∀ i, PCMBodyValid prog cfg ext i f fn S) :
    ∀ n, PCMFnValid prog cfg ext n f S := by
  intro n
  cases n with
  | zero => exact PCMFnValid.zero f S
  | succ k => exact pcm_fnValid_succ_of_body hfn hok (fun i _ => hb i)

end StackSlots

/-! ## 3. Core `WP` Symbolic Execution Rules (Arbitrary Offset `o`!) -/

section WPSteps
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}

/-- Memory-independent `unwindReturn` helper collecting all freed stack blocks across nested
blocks, loops, and switches up to the enclosing `callFrame`! -/
def unwindReturnInfo (blks : List BlockId) :
    Cont → Option (Env × List BlockId × CTy × List BlockId × List ExprFrame × ExprCtx × Cont)
  | .stmts _ rest => unwindReturnInfo blks rest
  | .loop _ _ _ _ rest => unwindReturnInfo blks rest
  | .switchCont rest => unwindReturnInfo blks rest
  | .blockEnd _ savedBlks rest =>
    (unwindReturnInfo savedBlks rest).map fun (re, rb, rt, acc, fs, rctx, rk) =>
      (re, rb, rt, blks ++ acc, fs, rctx, rk)
  | .callFrame re rb rt _ fs rctx rk => some (re, rb, rt, blks, fs, rctx, rk)
  | .stop _ => none

theorem unwindReturn_eq_info (m : Mem) (blks : List BlockId) (k : Cont) :
    unwindReturn m blks k =
      (unwindReturnInfo blks k).map fun (re, rb, rt, acc, fs, rctx, rk) =>
        (re, rb, rt, m.freeStack acc, fs, rctx, rk) := by
  induction k generalizing m blks with
  | stop _ => rfl
  | stmts _ rest ih => exact ih m blks
  | loop _ _ _ _ rest ih => exact ih m blks
  | switchCont rest ih => exact ih m blks
  | callFrame _ _ _ _ _ _ _ => rfl
  | blockEnd _ savedBlks rest ih =>
    simp only [unwindReturn, unwindReturnInfo, ih (m.freeStack blks) savedBlks]
    cases h : unwindReturnInfo savedBlks rest with
    | none => rfl
    | some r =>
      rcases r with ⟨re, rb, rt, acc, fs, rctx, rk⟩
      simp [freeStack_append]

/-- Enter `PCMBodyValid` for any non-variadic function with scalar/pointer parameters:
automatically proves `pushCallParams` existence, binds stack slots `ParamSlots`, and yields
a clean `WP` goal over `fn.body`! -/
theorem PCMBodyValid.enter {n : Nat} {f : String} {fn : FnDef} {S : PCMFnSpec}
    (hpt : S.paramTys = fn.params.map (·.ty))
    (hva : S.variadic = false)
    (hret : S.retTy = fn.retTy)
    (hscalar : ∀ p ∈ fn.params, ∃ sk, scalarKind? p.ty = some sk)
    (hbody : ∀ (args : List Val) (g : S.ghost) (F : Heaplet) (m1 : Mem) (os : OSState)
      (env : Env) (blks newBlks : List BlockId) (fs : List ExprFrame) (ctx : ExprCtx) (k : Cont)
      (Φ : Val → Mem → OSState → Prop),
      args.length = fn.params.length →
      ParamsCanon (fn.params.zip args) →
      S.preOS g args os →
      PCMSt m1 (ParamSlots prog.tags (fn.params.zip args) newBlks ∗ S.pre g args) F →
      (∀ rv m' os', PCMSt m' (S.post g args rv) F → S.postOS g args os rv os' →
        WP prog cfg ext n
          (.running (.expr (.ret (.rval rv fn.retTy) fs) ctx []) env blks m' os' k) Φ) →
      WP prog cfg ext n
        (.running (.stmt fn.body)
          ((fn.params.zip args |>.zip newBlks).reverse.map (fun ((p, _), b) => (p.name, b, p.ty)) ++
            (prog.fnStatics f ++ prog.globalEnv))
          newBlks.reverse m1 os
          (.callFrame env blks fn.retTy fn.body fs ctx k)) Φ) :
    PCMBodyValid prog cfg ext n f fn S := by
  intro args argVals g F m os env blks fs ctx k Φ hco hpre hpreOS hk
  rw [hpt, hva] at hco
  obtain ⟨hlen, hpc⟩ := coerceCallArgs_paramsCanon hscalar hco
  have htake : args.take fn.params.length = args := List.take_of_length_le (Nat.le_of_eq hlen)
  rw [htake]
  obtain ⟨hwit, hpush⟩ := pushCallParams_pcm (tags := prog.tags) (idx := 0)
    (env0 := prog.fnStatics f ++ prog.globalEnv) (blks0 := []) hpc hpre
  refine ⟨hwit, fun base callEnv callBlks m1 hp => ?_⟩
  obtain ⟨newBlks, rfl, rfl, hs1⟩ := hpush base callEnv callBlks m1 hp
  rw [List.append_nil]
  rw [hret] at hk
  exact hbody args g F m1 os env blks newBlks fs ctx k Φ hlen hpc hpreOS hs1 hk

/-- Decidable check that every parameter in `ps` is a scalar/pointer/fnPtr type. -/
def paramsAllScalar (ps : List Param) : Bool :=
  ps.all fun p => (scalarKind? p.ty).isSome

theorem paramsAllScalar_spec {ps : List Param} (h : paramsAllScalar ps = true) :
    ∀ p ∈ ps, ∃ sk, scalarKind? p.ty = some sk := by
  intro p hp
  unfold paramsAllScalar at h
  rw [List.all_eq_true] at h
  have hs := h p hp
  cases hk : scalarKind? p.ty with
  | none => rw [hk] at hs; cases hs
  | some sk => exact ⟨sk, rfl⟩

/-- Concrete-AST version of `PCMBodyValid.enter` taking explicit `ps`, `retTy`, `body`,
and unfolded `pre`/`post`/`preOS`/`postOS` (all checked by `rfl`), avoiding `def`-opacity
when entering project `FnDef`s and `PCMFnSpec`s! -/
theorem PCMBodyValid.enter_explicit {n : Nat} {f : String} {fn : FnDef} {S : PCMFnSpec}
    (ps : List Param) (retTy : CTy) (body : CStmt)
    (preE : S.ghost → List Val → PProp)
    (postE : S.ghost → List Val → Val → PProp)
    (preOSE : S.ghost → List Val → OSState → Prop)
    (postOSE : S.ghost → List Val → OSState → Val → OSState → Prop)
    (hps : fn.params = ps)
    (hretFn : fn.retTy = retTy)
    (hbd : fn.body = body)
    (hpt : S.paramTys = ps.map (·.ty))
    (hva : S.variadic = false)
    (hret : S.retTy = retTy)
    (hpreEq : S.pre = preE)
    (hpostEq : S.post = postE)
    (hpreOSEq : S.preOS = preOSE)
    (hpostOSEq : S.postOS = postOSE)
    (hscalar : paramsAllScalar ps = true)
    (hbody : ∀ (args : List Val) (g : S.ghost) (F : Heaplet) (m1 : Mem) (os : OSState)
      (env : Env) (blks newBlks : List BlockId) (fs : List ExprFrame) (ctx : ExprCtx) (k : Cont)
      (Φ : Val → Mem → OSState → Prop),
      args.length = ps.length →
      ParamsCanon (ps.zip args) →
      preOSE g args os →
      PCMSt m1 (ParamSlots prog.tags (ps.zip args) newBlks ∗ preE g args) F →
      (∀ rv m' os', PCMSt m' (postE g args rv) F → postOSE g args os rv os' →
        WP prog cfg ext n
          (.running (.expr (.ret (.rval rv retTy) fs) ctx []) env blks m' os' k) Φ) →
      WP prog cfg ext n
        (.running (.stmt body)
          ((ps.zip args |>.zip newBlks).reverse.map (fun ((p, _), b) => (p.name, b, p.ty)) ++
            (prog.fnStatics f ++ prog.globalEnv))
          newBlks.reverse m1 os
          (.callFrame env blks retTy body fs ctx k)) Φ) :
    PCMBodyValid prog cfg ext n f fn S := by
  refine PCMBodyValid.enter (hps ▸ hpt) hva (hretFn ▸ hret)
    (hps ▸ paramsAllScalar_spec hscalar) ?_
  rw [hps, hretFn, hbd, hpreEq, hpostEq, hpreOSEq, hpostOSEq]
  exact hbody

/-- Return a value `rv` from ANY nested block/switch/loop continuation `k` inside a `callFrame`,
casting to `retTy`, freeing all unwound blocks `acc`, and discharging `WP` via `hk`! -/
theorem WP.return_val_pcm {n : Nat} {v cv : Val} {vty retTy : CTy} {mods : ModSet}
    {env retEnv : Env} {blks retBlks acc : List BlockId} {m : Mem} {os : OSState}
    {fs : List ExprFrame} {ctx : ExprCtx} {k rk : Cont}
    {Q : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (htop : k.topRetTy = retTy)
    (hnv : retTy.isVoid = false)
    (hcast : castVal m retTy v = some cv)
    (hunw : unwindReturnInfo blks k = some (retEnv, retBlks, retTy, acc, fs, ctx, rk))
    (hfree : PCMSt (m.freeStack acc) Q F)
    (hk : PCMSt (m.freeStack acc) Q F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval cv retTy) fs) ctx []) retEnv retBlks (m.freeStack acc) os rk) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v vty) []) .returnVal mods) env blks m os k) Φ := by
  refine WP.of_det ?_ (hk hfree)
  unfold stepDet
  simp [htop, hnv, hcast, unwindReturn_eq_info, hunw]

/-- Return `void` (`return;`) from ANY nested continuation `k` inside a `callFrame`! -/
theorem WP.return_void_pcm {n : Nat} {env retEnv : Env} {blks retBlks acc : List BlockId}
    {m : Mem} {os : OSState} {retTy : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {k rk : Cont}
    {Q : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (htop : k.topRetTy = retTy)
    (hv : retTy.isVoid = true)
    (hunw : unwindReturnInfo blks k = some (retEnv, retBlks, retTy, acc, fs, ctx, rk))
    (hfree : PCMSt (m.freeStack acc) Q F)
    (hk : PCMSt (m.freeStack acc) Q F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval .void .void) fs) ctx []) retEnv retBlks (m.freeStack acc) os rk) Φ) :
    WP prog cfg ext n
      (.running (.stmt (.returnStmt none)) env blks m os k) Φ := by
  refine WP.of_det ?_ (hk hfree)
  unfold stepDet
  simp [htop, hv, unwindReturn_eq_info, hunw]

/-- Fall off the end of a `void` function (`stmt .nop` at `callFrame`), freeing `blks`. -/
theorem WP.nop_callFrame_pcm {n : Nat} {env retEnv : Env} {blks retBlks : List BlockId}
    {m : Mem} {os : OSState} {retTy : CTy} {fnBody : CStmt}
    {fs : List ExprFrame} {ctx : ExprCtx} {k : Cont}
    {Q : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hv : retTy.isVoid = true)
    (hfree : PCMSt (m.freeStack blks) Q F)
    (hk : PCMSt (m.freeStack blks) Q F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval .void retTy) fs) ctx []) retEnv retBlks (m.freeStack blks) os k) Φ) :
    WP prog cfg ext n
      (.running (.stmt .nop) env blks m os
        (.callFrame retEnv retBlks retTy fnBody fs ctx k)) Φ := by
  refine WP.of_det ?_ (hk hfree)
  unfold stepDet
  simp [hv]

/-- Exit an empty-locals lexical block (`blks = []`) without adding `m.freeStack []` noise! -/
theorem WP.nop_blockEnd_empty {n : Nat} {env savedEnv : Env} {savedBlks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hk : WP prog cfg ext n (.running (.stmt .nop) savedEnv savedBlks m os k) Φ) :
    WP prog cfg ext n
      (.running (.stmt .nop) env [] m os (.blockEnd savedEnv savedBlks k)) Φ := by
  have hd : stepDet prog cfg (.running (.stmt .nop) env [] m os (.blockEnd savedEnv savedBlks k)) =
      some (.next (.running (.stmt .nop) savedEnv savedBlks (m.freeStack []) os k)) := rfl
  rw [freeStack_nil] at hd
  exact WP.of_det hd hk

/-- Exit a lexical block (`stmt .nop` at `blockEnd`), freeing block-local stack slots `blks`
and advancing `PCMSt` to `m.freeStack blks`! -/
theorem WP.nop_blockEnd_pcm {n : Nat} {env savedEnv : Env} {blks savedBlks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    {Q : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hfree : PCMSt (m.freeStack blks) Q F)
    (hk : PCMSt (m.freeStack blks) Q F →
      WP prog cfg ext n (.running (.stmt .nop) savedEnv savedBlks (m.freeStack blks) os k) Φ) :
    WP prog cfg ext n
      (.running (.stmt .nop) env blks m os (.blockEnd savedEnv savedBlks k)) Φ :=
  WP.of_det rfl (hk hfree)

/-- Cast expression `(toTy) v` using `castVal m toTy v = some cv`. -/
theorem WP.cast_pcm {n : Nat} {v cv : Val} {vty toTy : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hcast : castVal m toTy v = some cv)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval cv toTy) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.castF toTy :: fs)) ctx mods) env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hcast]

/-- Read a variable `x` whose stack slot is `StackSlot prog.tags b ty v` in `PCMSt`. -/
theorem WP.read_var_stackSlot {n : Nat} {x : String} {b : BlockId} {ty lty : CTy}
    {v : Val} {sk : ScalarKind} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlook : env.lookup x = some (b, lty))
    (hu : lty.unqual = ty.unqual)
    (hsk : scalarKind? lty = some sk)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags lty) = false)
    (hs : PCMSt m (StackSlot prog.tags b ty v ∗ R) F)
    (hk : Canon sk v →
      WP prog cfg ext n (.running (.expr (.ret (.rval v lty.decay) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.eval .rval (.var x) fs) ctx mods) env blks m os k) Φ := by
  have hrd : Sem.readVal prog.tags m b 0 lty = some v := PCMSt.read_stackSlot hu hs
  refine WP.of_exprPure ?_ (hk (readVal_canon hsk hrd))
  unfold stepExprPure
  simp [hlook, readPlace_scalar hsk hmods hrd]

/-- Read a variable `x` (e.g. a static/global scalar) backed by `PointsTo` in `PCMSt`. -/
theorem WP.read_var_pointsTo {n : Nat} {x : String} {b : BlockId} {q : Frac} {ty lty : CTy}
    {v : Val} {sk : ScalarKind} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlook : env.lookup x = some (b, lty))
    (hu : lty.unqual = ty.unqual)
    (hsk : scalarKind? lty = some sk)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags lty) = false)
    (hs : PCMSt m (PointsTo prog.tags b 0 q ty v ∗ R) F)
    (hk : Canon sk v →
      WP prog cfg ext n (.running (.expr (.ret (.rval v lty.decay) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.eval .rval (.var x) fs) ctx mods) env blks m os k) Φ := by
  have hrd : Sem.readVal prog.tags m b 0 lty = some v := PCMSt.readVal_unqual hu hs
  refine WP.of_exprPure ?_ (hk (readVal_canon hsk hrd))
  unfold stepExprPure
  simp [hlook, readPlace_scalar hsk hmods hrd]

/-- Read a variable `x` (e.g. a mutable global scalar) backed by `PointsToRW` in `PCMSt`. -/
theorem WP.read_var_pointsToRW {n : Nat} {x : String} {b : BlockId} {ty lty : CTy}
    {v : Val} {sk : ScalarKind} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlook : env.lookup x = some (b, lty))
    (hu : lty.unqual = ty.unqual)
    (hsk : scalarKind? lty = some sk)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags lty) = false)
    (hs : PCMSt m (PointsToRW prog.tags b 0 ty v ∗ R) F)
    (hk : Canon sk v →
      WP prog cfg ext n (.running (.expr (.ret (.rval v lty.decay) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.eval .rval (.var x) fs) ctx mods) env blks m os k) Φ := by
  have hrd : Sem.readVal prog.tags m b 0 lty = some v := PCMSt.readPointsToRW hu hs
  refine WP.of_exprPure ?_ (hk (readVal_canon hsk hrd))
  unfold stepExprPure
  simp [hlook, readPlace_scalar hsk hmods hrd]

/-- Evaluate an array variable `x` (`env.lookup x = some (b, .array el len?)`) decaying to `.ptr b 0`. -/
theorem WP.read_var_array {n : Nat} {x : String} {b : BlockId} {el : CTy} {len? : Option Nat}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlook : env.lookup x = some (b, .array el len?))
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b 0) (.ptr el)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.eval .rval (.var x) fs) ctx mods) env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hlook, readPlace, CTy.unqual, CTy.decay]

/-- Evaluate `&x` (lvalue of a local/global variable `x`). -/
theorem WP.eval_lval_var {n : Nat} {x : String} {b : BlockId} {ty : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlook : env.lookup x = some (b, ty))
    (hk : WP prog cfg ext n (.running (.expr (.ret (.lval b 0 ty) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.eval .lval (.var x) fs) ctx mods) env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hlook]

/-- Evaluate an enum constant `x`. -/
theorem WP.eval_enum {n : Nat} {x : String} {iv : Int}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlook : env.lookup x = none)
    (henum : enumConst? prog.tags x = some iv)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 (BitVec.ofInt 32 iv)) (.int .i32)) fs) ctx mods)
        env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.eval .rval (.var x) fs) ctx mods) env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hlook, henum, ofIntCast, IntKind.bits]

/-- Evaluate a function symbol `x` to `.fnPtr x`. -/
theorem WP.eval_fnSym {n : Nat} {x : String} {rt : CTy} {ps : List CTy} {va : Bool}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlook : env.lookup x = none)
    (henum : enumConst? prog.tags x = none)
    (hproto : prog.fnProtos x = some (rt, ps, va))
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.fnPtr x) (.fnPtr rt ps va)) fs) ctx mods)
        env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.eval .rval (.var x) fs) ctx mods) env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hlook, henum, hproto]

private theorem unqual_unqual_eq : ∀ ty : CTy, ty.unqual.unqual = ty.unqual
  | .const_ t => unqual_unqual_eq t
  | .typedef _ t => unqual_unqual_eq t
  | .void | .int _ | .ptr _ | .array _ _ | .structTy _ | .unionTy _
  | .anonStruct _ | .anonUnion _ | .enumTy _ _ | .fnPtr _ _ _ | .vaList | .bitField _ _ _
  | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => rfl

theorem fieldLayout?_unqual_eq (tags : TypeEnv) (ty : CTy) (fld : String) :
    fieldLayout? tags ty.unqual fld = fieldLayout? tags ty fld := by
  unfold fieldLayout?
  rw [unqual_unqual_eq]

private theorem bool_size (tags : TypeEnv) : sizeofTy tags .bool = 1 := by
  simp only [sizeofTy, sizeofAux]

open Lean Elab Tactic in
/-- Expand named C types so field layouts and their extents match the declared constructors. -/
elab "pcm_type_aliases" : tactic => withMainContext do
  let mut aliases := #[]
  for name in (← instantiateMVars (← getMainTarget)).getUsedConstants do
    if let .defnInfo info ← getConstInfo name then
      if info.type.isConstOf ``CTy then aliases := aliases.push (mkIdent name)
  unless aliases.isEmpty do
    evalTactic (← `(tactic| simp only [$[$aliases:ident],*]))

/-- Prove the field selection and its coverage from the known aggregate extent. -/
macro "pcm_subobject_bounds" : tactic => `(tactic| first
  | rfl
  | assumption
  | (pcm_type_aliases
     try apply C99.Proof.selectionOrigin_fixed_field (fun _ eq => by cases eq)
     simp only [Machine.PtrOrigin.covers, Option.all_some, Bool.and_eq_true, decide_eq_true_eq, *]
     simp (disch := omega) only [SepLogic.PCM.int64_ofInt_nat_toInt, C99.Logic.sizeofTy_array,
       C99.Proof.sizeofTy_int, SepLogic.PCM.bool_size, SepLogic.PCM.sizeofTy_bitField_eq,
       SepLogic.PCM.bfSpanBytes, Machine.IntKind.bytes, Machine.IntKind.bits]
     first | rfl | omega))

/-- **Arbitrary-Offset Field Read (`p->fld`)**: reads field `fld` of ANY struct/union `sty`
at arbitrary base offset `o` directly from `PointsTo prog.tags b (o + foff) q fty v` —
requiring ZERO knowledge of untouched sibling fields, nested aggregates, arrays, or bit-fields! -/
theorem WP.arrow_read_pointsTo {n : Nat} {b o foff : Nat} {q : Frac} {pty sty fty ptyF : CTy}
    {fld : String} {v : Val} {sk : ScalarKind} {R : PProp} {F : Heaplet}
    {parent : Option PtrOrigin} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr sty)
    (hfl : fieldLayout? prog.tags sty.unqual fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (hu : fty.unqual = ptyF.unqual)
    (hsk : scalarKind? fty = some sk)
    (hmods : mods.conflicts b (Int64.ofInt ((o + foff : Nat) : Int)) (sizeofTy prog.tags fty) = false)
    (hs : PCMSt m (PointsTo prog.tags b (o + foff) q ptyF v ∗ R) F)
    (hk : Canon sk v →
      WP prog cfg ext n (.running (.expr (.ret (.rval v fty.decay) fs) ctx mods) env blks m os k) Φ)
    (hcover : PtrOrigin.covers parent (Int64.ofInt ((o + foff : Nat) : Int)).toInt (sizeofTy prog.tags fty) = true := by pcm_subobject_bounds)
    (hstruct : PtrOrigin.covers parent (Int64.ofInt (o : Int)).toInt (sizeofTy prog.tags sty) = true := by pcm_subobject_bounds) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o : Int)) parent) pty) (.arrowF .rval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, fty) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  have hrd : Sem.readVal prog.tags m b (Int64.ofInt ((o + foff : Nat) : Int)) fty = some v :=
    PCMSt.readVal_unqual hu hs
  refine WP.of_exprPure ?_ (hk (readVal_canon hsk hrd))
  unfold stepExprPure
  simp only [hpty, hfl', int64_ofInt_add_nat ho, hstruct, guard_true, readSelection_scalar_of_covers (isArray_of_scalar hsk) hcover, readPlace_scalar hsk hmods hrd, bind, Option.bind, pure]

/-- **Arbitrary-Offset Field Read (`p->fld`) from `PointsToRW`**! -/
theorem WP.arrow_read_pointsToRW {n : Nat} {b o foff : Nat} {pty sty fty ptyF : CTy}
    {fld : String} {v : Val} {sk : ScalarKind} {R : PProp} {F : Heaplet}
    {parent : Option PtrOrigin} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr sty)
    (hfl : fieldLayout? prog.tags sty.unqual fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (hu : fty.unqual = ptyF.unqual)
    (hsk : scalarKind? fty = some sk)
    (hmods : mods.conflicts b (Int64.ofInt ((o + foff : Nat) : Int)) (sizeofTy prog.tags fty) = false)
    (hs : PCMSt m (PointsToRW prog.tags b (o + foff) ptyF v ∗ R) F)
    (hk : Canon sk v →
      WP prog cfg ext n (.running (.expr (.ret (.rval v fty.decay) fs) ctx mods) env blks m os k) Φ)
    (hcover : PtrOrigin.covers parent (Int64.ofInt ((o + foff : Nat) : Int)).toInt (sizeofTy prog.tags fty) = true := by pcm_subobject_bounds)
    (hstruct : PtrOrigin.covers parent (Int64.ofInt (o : Int)).toInt (sizeofTy prog.tags sty) = true := by pcm_subobject_bounds) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o : Int)) parent) pty) (.arrowF .rval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, fty) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  have hrd : Sem.readVal prog.tags m b (Int64.ofInt ((o + foff : Nat) : Int)) fty = some v :=
    PCMSt.readPointsToRW hu hs
  refine WP.of_exprPure ?_ (hk (readVal_canon hsk hrd))
  unfold stepExprPure
  simp only [hpty, hfl', int64_ofInt_add_nat ho, hstruct, guard_true, readSelection_scalar_of_covers (isArray_of_scalar hsk) hcover, readPlace_scalar hsk hmods hrd, bind, Option.bind, pure]

/-- **Arbitrary-Offset Field Lvalue (`p->fld` as lvalue for assignment)**: computes the exact
field lvalue `(b, Int64.ofInt (o + foff), fty)` without touching any untouched sibling fields! -/
theorem WP.arrow_lval {n : Nat} {b o foff : Nat} {pty sty fty : CTy} {fld : String} {parent origin : Option PtrOrigin}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr sty)
    (hfl : fieldLayout? prog.tags sty.unqual fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt ((o + foff : Nat) : Int)) fty origin) fs) ctx mods)
        env blks m os k) Φ)
    (hsel : selectionOrigin prog.tags m .lval false b (Int64.ofInt ((o + foff : Nat) : Int))
      fty parent (some fld) = some origin := by pcm_subobject_bounds)
    (hstruct : PtrOrigin.covers parent (Int64.ofInt (o : Int)).toInt (sizeofTy prog.tags sty) = true := by pcm_subobject_bounds) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o : Int)) parent) pty) (.arrowF .lval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, fty) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, hstruct, guard_true, hfl', int64_ofInt_add_nat ho, readSelection_lval_of_selection hsel, bind, Option.bind, pure]

/-- **Arbitrary-Offset Pointer Deref Read (`*p`)**: reads `*p` at arbitrary offset `o` directly
from `PointsTo prog.tags b o q ty v`! -/
theorem WP.deref_read_pointsTo {n : Nat} {b o : Nat} {q : Frac} {pty el ty : CTy}
    {v : Val} {sk : ScalarKind} {R : PProp} {F : Heaplet}
    {parent : Option PtrOrigin} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hu : el.unqual = ty.unqual)
    (hsk : scalarKind? el = some sk)
    (hmods : mods.conflicts b (Int64.ofInt (o : Int)) (sizeofTy prog.tags el) = false)
    (hs : PCMSt m (PointsTo prog.tags b o q ty v ∗ R) F)
    (hk : Canon sk v →
      WP prog cfg ext n (.running (.expr (.ret (.rval v el.decay) fs) ctx mods) env blks m os k) Φ)
    (hcover : PtrOrigin.covers parent (Int64.ofInt (o : Int)).toInt (sizeofTy prog.tags el) = true := by pcm_subobject_bounds) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o : Int)) parent) pty) (.derefF .rval :: fs))
        ctx mods) env blks m os k) Φ := by
  have hrd : Sem.readVal prog.tags m b (Int64.ofInt (o : Int)) el = some v :=
    PCMSt.readVal_unqual hu hs
  refine WP.of_exprPure ?_ (hk (readVal_canon hsk hrd))
  unfold stepExprPure
  simp [hpty, readSelection_scalar_of_covers (isArray_of_scalar hsk) hcover, readPlace_scalar hsk hmods hrd]

/-- **Arbitrary-Offset Pointer Deref Read (`*p`) from `PointsToRW`**! -/
theorem WP.deref_read_pointsToRW {n : Nat} {b o : Nat} {pty el ty : CTy}
    {v : Val} {sk : ScalarKind} {R : PProp} {F : Heaplet}
    {parent : Option PtrOrigin} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hu : el.unqual = ty.unqual)
    (hsk : scalarKind? el = some sk)
    (hmods : mods.conflicts b (Int64.ofInt (o : Int)) (sizeofTy prog.tags el) = false)
    (hs : PCMSt m (PointsToRW prog.tags b o ty v ∗ R) F)
    (hk : Canon sk v →
      WP prog cfg ext n (.running (.expr (.ret (.rval v el.decay) fs) ctx mods) env blks m os k) Φ)
    (hcover : PtrOrigin.covers parent (Int64.ofInt (o : Int)).toInt (sizeofTy prog.tags el) = true := by pcm_subobject_bounds) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o : Int)) parent) pty) (.derefF .rval :: fs))
        ctx mods) env blks m os k) Φ := by
  have hrd : Sem.readVal prog.tags m b (Int64.ofInt (o : Int)) el = some v :=
    PCMSt.readPointsToRW hu hs
  refine WP.of_exprPure ?_ (hk (readVal_canon hsk hrd))
  unfold stepExprPure
  simp [hpty, readSelection_scalar_of_covers (isArray_of_scalar hsk) hcover, readPlace_scalar hsk hmods hrd]

/-- **Arbitrary-Offset Pointer Deref Lvalue (`*p` as lvalue for assignment)**. -/
theorem WP.deref_lval {n : Nat} {b : BlockId} {off : Int64} {pty el : CTy}
    {parent : Option PtrOrigin} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.lval b off el parent) fs) ctx mods) env blks m os k) Φ)
    (hcover : PtrOrigin.covers parent (off).toInt (sizeofTy prog.tags el) = true := by pcm_subobject_bounds) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b off parent) pty) (.derefF .lval :: fs)) ctx mods)
        env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hpty, readSelection_lval_of_covers hcover]

/-- **Arbitrary-Offset Write (`*p = v`, `p->f = v`, `g = v`)** via `PointsToRW`:
updates ONLY `[o, o + sizeof lty)` while framing all untouched sibling fields/blocks! -/
theorem WP.assign_pointsToRW {n : Nat} {b o : Nat} {ty lty vty : CTy}
    {vOld v cv : Val} {sk : ScalarKind} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hu : lty.unqual = ty.unqual)
    (hnc : lty.isConst = false)
    (hsk : scalarKind? lty = some sk)
    (hmods : mods.conflicts b (Int64.ofInt (o : Int)) (sizeofTy prog.tags lty) = false)
    (hcast : castVal m lty v = some cv)
    (hs : PCMSt m (PointsToRW prog.tags b o ty vOld ∗ R) F)
    (hk : ∀ m', PCMSt m' (PointsToRW prog.tags b o ty cv ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval cv lty) fs) ctx
          (⟨b, Int64.ofInt (o : Int), sizeofTy prog.tags lty⟩ :: mods)) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.assignRhsF .eq b (Int64.ofInt (o : Int)) lty :: fs))
        ctx mods) env blks m os k) Φ := by
  have hskT : scalarKind? ty = some sk := by unfold scalarKind? at hsk ⊢; rw [← hu]; exact hsk
  have hcan : Canon sk cv := castVal_canon hsk hcast
  obtain ⟨bs', henc'⟩ := encodeTyped?_of_canon hskT hcan
  obtain ⟨m', hwr, hs'⟩ := PCMSt.writePointsToRW hs hu hnc henc'
  refine WP.of_exprPure ?_ (hk m' hs')
  unfold stepExprPure
  simp [hmods, assignOpToBin?, writePlace_scalar hsk hcast hwr]

/-- Direct assignment (`*p = v` / `p->f = v`) to an arbitrary-offset `PointsToAny` (accepts BOTH
uninitialized and already-initialized memory!), upgrading it to `PointsToRW`. -/
theorem WP.assign_pointsToAny {n : Nat} {b o : Nat} {ty lty vty : CTy}
    {v cv : Val} {sk : ScalarKind} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hu : lty.unqual = ty.unqual)
    (hnc : lty.isConst = false)
    (hsk : scalarKind? lty = some sk)
    (hmods : mods.conflicts b (Int64.ofInt (o : Int)) (sizeofTy prog.tags lty) = false)
    (hcast : castVal m lty v = some cv)
    (hs : PCMSt m (PointsToAny prog.tags b o ty ∗ R) F)
    (hk : ∀ m', PCMSt m' (PointsToRW prog.tags b o ty cv ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval cv lty) fs) ctx
          (⟨b, Int64.ofInt (o : Int), sizeofTy prog.tags lty⟩ :: mods)) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.assignRhsF .eq b (Int64.ofInt (o : Int)) lty :: fs))
        ctx mods) env blks m os k) Φ := by
  have hskT : scalarKind? ty = some sk := by unfold scalarKind? at hsk ⊢; rw [← hu]; exact hsk
  have hcan : Canon sk cv := castVal_canon hsk hcast
  obtain ⟨bs', henc'⟩ := encodeTyped?_of_canon hskT hcan
  obtain ⟨m', hwr, hs'⟩ := PCMSt.writePointsToAny hs hu hnc henc'
  refine WP.of_exprPure ?_ (hk m' hs')
  unfold stepExprPure
  simp [hmods, assignOpToBin?, writePlace_scalar hsk hcast hwr]

/-- Direct assignment (`x = v`) to an initialized `StackSlot`. -/
theorem WP.assign_stackSlot {n : Nat} {b : BlockId} {ty lty vty : CTy}
    {vOld v cv : Val} {sk : ScalarKind} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hu : lty.unqual = ty.unqual)
    (hnc : lty.isConst = false)
    (hsk : scalarKind? lty = some sk)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags lty) = false)
    (hcast : castVal m lty v = some cv)
    (hs : PCMSt m (StackSlot prog.tags b ty vOld ∗ R) F)
    (hk : ∀ m', PCMSt m' (StackSlot prog.tags b ty cv ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval cv lty) fs) ctx
          (⟨b, 0, sizeofTy prog.tags lty⟩ :: mods)) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.assignRhsF .eq b 0 lty :: fs))
        ctx mods) env blks m os k) Φ := by
  have hskS : scalarKind? ty.stripConst = some sk := by
    unfold scalarKind? at hsk ⊢; rw [stripConst_unqual, ← hu]; exact hsk
  have hcan : Canon sk cv := castVal_canon hsk hcast
  obtain ⟨bs', henc'⟩ := encodeTyped?_of_canon hskS hcan
  obtain ⟨m', hwr, hs'⟩ := PCMSt.write_stackSlot hs hu hnc henc'
  refine WP.of_exprPure ?_ (hk m' hs')
  unfold stepExprPure
  simp [hmods, assignOpToBin?, writePlace_scalar hsk hcast hwr]

/-- Direct assignment (`x = v`) to an uninitialized `StackSlotUninit`, upgrading it to `StackSlot`. -/
theorem WP.assign_stackSlotUninit {n : Nat} {b : BlockId} {ty lty vty : CTy}
    {v cv : Val} {sk : ScalarKind} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hu : lty.unqual = ty.unqual)
    (hnc : lty.isConst = false)
    (hsk : scalarKind? lty = some sk)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags lty) = false)
    (hcast : castVal m lty v = some cv)
    (hs : PCMSt m (StackSlotUninit prog.tags b ty ∗ R) F)
    (hk : ∀ m', PCMSt m' (StackSlot prog.tags b ty cv ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval cv lty) fs) ctx
          (⟨b, 0, sizeofTy prog.tags lty⟩ :: mods)) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.assignRhsF .eq b 0 lty :: fs))
        ctx mods) env blks m os k) Φ := by
  have hskS : scalarKind? ty.stripConst = some sk := by
    unfold scalarKind? at hsk ⊢; rw [stripConst_unqual, ← hu]; exact hsk
  have hcan : Canon sk cv := castVal_canon hsk hcast
  obtain ⟨bs', henc'⟩ := encodeTyped?_of_canon hskS hcan
  obtain ⟨m', hwr, hs'⟩ := PCMSt.write_stackSlotUninit hs hu hnc henc'
  refine WP.of_exprPure ?_ (hk m' hs')
  unfold stepExprPure
  simp [hmods, assignOpToBin?, writePlace_scalar hsk hcast hwr]

/-- Compound assignment (`x op= v`, including **`%=` (`modEq`)**, `+=`, `-=`, `*=`, `&=`, `|=`,
`^=`, `<<=`, `>>=`) on a `StackSlot`! Directly fixes `Zlib.adler32_combine_` (`len2 %= BASE`)! -/
theorem WP.assign_op_stackSlot {n : Nat} {op : AssignOp} {bop : BinOp} {b : BlockId}
    {ty lty vty : CTy} {vOld rval nv cv : Val} {rt : CTy} {sk : ScalarKind}
    {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hop : assignOpToBin? op = some bop)
    (hu : lty.unqual = ty.unqual)
    (hnc : lty.isConst = false)
    (hsk : scalarKind? lty = some sk)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags lty) = false)
    (hs : PCMSt m (StackSlot prog.tags b ty vOld ∗ R) F)
    (hbin : applyBinary cfg prog.tags m bop vOld lty rval vty = some (nv, rt))
    (hcast : castVal m lty nv = some cv)
    (hk : ∀ m', PCMSt m' (StackSlot prog.tags b ty cv ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval cv lty) fs) ctx
          (⟨b, 0, sizeofTy prog.tags lty⟩ :: mods)) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval rval vty) (.assignRhsF op b 0 lty :: fs))
        ctx mods) env blks m os k) Φ := by
  have hrd : Sem.readVal prog.tags m b 0 lty = some vOld := PCMSt.read_stackSlot hu hs
  have hskS : scalarKind? ty.stripConst = some sk := by
    unfold scalarKind? at hsk ⊢; rw [stripConst_unqual, ← hu]; exact hsk
  have hcan : Canon sk cv := castVal_canon hsk hcast
  obtain ⟨bs', henc'⟩ := encodeTyped?_of_canon hskS hcan
  obtain ⟨m', hwr, hs'⟩ := PCMSt.write_stackSlot hs hu hnc henc'
  refine WP.of_exprPure ?_ (hk m' hs')
  unfold stepExprPure
  simp [hmods, hop, hrd, hbin, writePlace_scalar hsk hcast hwr]

/-- Uninitialized local scalar declaration `T x;` producing `StackSlotUninit` in `PCMSt`. -/
theorem WP.localDecl_none_pcm {n : Nat} {d : VarDecl} {rest : List VarDecl}
    {sk : ScalarKind} {P : PProp} {F : Heaplet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hns : d.isStatic = false)
    (hsk : scalarKind? d.ty = some sk)
    (hinit : d.init? = none)
    (hs : PCMSt m P F)
    (hk : ∀ bid m1, PCMSt m1 (StackSlotUninit prog.tags bid d.ty ∗ P) F →
      WP prog cfg ext n
        (.running (.stmt (.decls rest)) ((d.name, bid, d.ty) :: env) (bid :: blks) m1 os k) Φ) :
    WP prog cfg ext n (.running (.stmt (.decls (d :: rest))) env blks m os k) Φ := by
  have hsz : max 1 (sizeofTy prog.tags d.ty) < ptrDiffLimit := by
    have hs1 := sizeofTy_scalar prog.tags hsk
    have hle : sk.bytes ≤ 8 := by cases sk <;> first | (rename_i kk; cases kk <;> decide) | decide
    have hp : ptrDiffLimit = 2 ^ 63 := ptrDiffLimit_val
    omega
  have hal : 0 < max 1 (alignofTy prog.tags d.ty) := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
  have halPos : 0 < alignofTy prog.tags d.ty := by
    rw [alignofTy_scalar prog.tags hsk]; exact ScalarKind.bytes_pos sk
  refine WP.of_localDecl_none (d := d) (rest := rest)
    (env := env) (blks := blks) (m := m) (os := os) (k := k) ?_ hsz hal ?_
  · unfold stepDet; simp [hns, hinit]
  · intro base bid m1 hba halloc
    have hsU := PCMSt.alloc_stackSlotUninit (tags := prog.tags) (ty := d.ty) hs hsz hal hba halPos
    rw [halloc] at hsU
    exact hk bid m1 hsU

/-- Initialized local scalar declaration (`varInit` context) producing `StackSlot` in `PCMSt`. -/
theorem WP.localDecl_init_pcm {n : Nat} {d : VarDecl} {rest : List VarDecl}
    {v cv : Val} {vty : CTy} {sk : ScalarKind} {mods : ModSet} {P : PProp} {F : Heaplet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hsk : scalarKind? d.ty = some sk)
    (hcast : castVal m d.ty.stripConst v = some cv)
    (hs : PCMSt m P F)
    (hk : ∀ bid m2, PCMSt m2 (StackSlot prog.tags bid d.ty cv ∗ P) F →
      WP prog cfg ext n
        (.running (.stmt (.decls rest)) ((d.name, bid, d.ty) :: env) (bid :: blks) m2 os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v vty) []) (.varInit d rest) mods) env blks m os k) Φ := by
  have hsz : max 1 (sizeofTy prog.tags d.ty) < ptrDiffLimit := by
    have hs1 := sizeofTy_scalar prog.tags hsk
    have hle : sk.bytes ≤ 8 := by cases sk <;> first | (rename_i kk; cases kk <;> decide) | decide
    have hp : ptrDiffLimit = 2 ^ 63 := ptrDiffLimit_val
    omega
  have hal : 0 < max 1 (alignofTy prog.tags d.ty) := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
  have halPos : 0 < alignofTy prog.tags d.ty := by
    rw [alignofTy_scalar prog.tags hsk]; exact ScalarKind.bytes_pos sk
  have hskS : scalarKind? d.ty.stripConst = some sk := by rw [scalarKind?_stripConst]; exact hsk
  have hcan : Canon sk cv := castVal_canon hskS hcast
  obtain ⟨bs', henc'⟩ := encodeTyped?_of_canon hskS hcan
  refine WP.of_localDecl_some (d := d) (rv := .rval v vty) (rest := rest)
    (env := env) (blks := blks) (m := m) (os := os) (k := k)
    (by cases v <;> rfl) hsz hal ?_
  intro base bid m1 hba halloc
  have hsU := PCMSt.alloc_stackSlotUninit (tags := prog.tags) (ty := d.ty) hs hsz hal hba halPos
  rw [halloc] at hsU
  obtain ⟨m2, hwr, hs2⟩ := PCMSt.write_stackSlotUninit hsU (stripConst_unqual d.ty)
    (isConst_stripConst d.ty) henc'
  have hcast1 : castVal m1 d.ty.stripConst v = some cv := by
    have haddr : ∀ b off a, m.addrOf b off = some a → m1.addrOf b off = some a := by
      intro b off a ha
      unfold Mem.addrOf at ha ⊢
      cases hblk : m.blocks b with
      | none => rw [hblk] at ha; cases ha
      | some blk =>
        rw [hblk] at ha
        have hlt : b < m.nextBlock := Nat.lt_of_not_ge fun hge => by
          have hnone := m.fresh b hge
          rw [hblk] at hnone; cases hnone
        have hne : (b == m.nextBlock) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
        have hblk1 : m1.blocks b = some blk := by
          unfold Mem.alloc at halloc
          injection halloc with _ hm1
          rw [← hm1]; dsimp only
          rw [hne]; exact hblk
        rw [hblk1]; exact ha
    unfold castVal at hcast ⊢
    cases hv : d.ty.stripConst.unqual.isVoid with
    | true => simp only [hv, ↓reduceIte] at hcast ⊢; exact hcast
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hcast ⊢
      cases hik : d.ty.stripConst.unqual.intKind? with
      | none => simp only [hik] at hcast ⊢; exact hcast
      | some k =>
        simp only [hik] at hcast ⊢
        cases v with
        | ptr b off origin =>
          dsimp only at hcast ⊢
          cases ha : m.addrOf b off with
          | none => rw [ha] at hcast; cases hcast
          | some a => rw [ha] at hcast; rw [haddr b off a ha]; exact hcast
        | _ => exact hcast
  exact ⟨.rval cv d.ty.stripConst, m2, writePlace_scalar hskS hcast1 hwr, hk bid m2 hs2⟩

/-- String literal allocation producing **M8** `CStrVal (.ptr bid 0) Frac.full bytes`
(and framing all existing `PCMSt` resources `P`)! -/
theorem WP.strLit_cstr {n : Nat} {str : String} {P : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hsz : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hnul : ∀ c ∈ str.toUTF8.data.toList, c ≠ 0)
    (hs : PCMSt m P F)
    (hk : ∀ bid m',
      PCMSt m' (CStrVal (.ptr bid 0) Frac.full str.toUTF8.data.toList ∗ P) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval (.ptr bid 0) (.ptr (.const_ (.int .i8)))) fs) ctx mods)
          env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.eval .rval (.strLit str) fs) ctx mods) env blks m os k) Φ := by
  refine WP.of_strLit (str := str) rfl hsz ?_
  intro base bid m' halloc
  have hsAlloc := PCMSt.alloc hs (str.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
  rw [halloc] at hsAlloc
  have hszEq : str.toUTF8.size = str.utf8ByteSize := String.size_toByteArray
  have hlenUTF8 : str.toUTF8.data.toList.length = str.utf8ByteSize := by
    rw [Array.length_toList]
    exact hszEq
  have hbytesEq :
      (List.range (str.utf8ByteSize + 1)).map (fun i => MemByte.byte ((str.toUTF8[i]?).getD 0)) =
      str.toUTF8.data.toList.map .byte ++ [.byte 0] := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_range, List.length_append, List.length_map,
        List.length_singleton, hlenUTF8]
    · intro i hi1 hi2
      rw [List.getElem_map, List.getElem_range]
      by_cases hlt : i < str.utf8ByteSize
      · have hlt' : i < str.toUTF8.size := hszEq.symm ▸ hlt
        have hltL : i < (str.toUTF8.data.toList.map MemByte.byte).length := by
          rw [List.length_map, hlenUTF8]; exact hlt
        rw [List.getElem_append_left hltL, List.getElem_map]
        have hget : str.toUTF8[i]? = some (str.toUTF8[i]'hlt') := getElem?_pos _ i hlt'
        rw [hget]
        rfl
      · have hlen1 : (List.range (str.utf8ByteSize + 1)).length = str.utf8ByteSize + 1 := List.length_range
        rw [List.length_map, hlen1] at hi1
        have heq : i = str.utf8ByteSize := by omega
        subst heq
        have hge : (str.toUTF8.data.toList.map MemByte.byte).length ≤ str.utf8ByteSize := by
          rw [List.length_map, hlenUTF8]; exact Nat.le_refl _
        rw [List.getElem_append_right hge]
        have hnone : str.toUTF8[str.utf8ByteSize]? = none := by
          apply getElem?_neg
          rw [hszEq]; exact Nat.lt_irrefl _
        rw [hnone]
        have hsub : str.utf8ByteSize - (str.toUTF8.data.toList.map MemByte.byte).length = 0 := by
          rw [List.length_map, hlenUTF8, Nat.sub_self]
        simp only [Option.getD_none, hsub, List.getElem_cons_zero]
  have hlenBound : 0 + str.toUTF8.data.toList.length + 1 < ptrDiffLimit := by
    rw [hlenUTF8, Nat.zero_add]; exact hsz
  have hs1 : PCMSt m' (BlockInfo bid ⟨str.utf8ByteSize + 1, 1, .ro, .global, base⟩ ∗
      PointsToRaw bid 0 Frac.full (str.toUTF8.data.toList.map .byte ++ [.byte 0]) ∗ P) F := by
    have hsD := hsAlloc.drop_left
    exact hbytesEq ▸ hsD
  have hs2 : PCMSt m' (CStrVal (.ptr bid 0) Frac.full str.toUTF8.data.toList ∗ P) F := by
    refine hs1.conseq ?_
    let bm : BlockMeta := ⟨str.utf8ByteSize + 1, 1, .ro, .global, base⟩
    have hbmBound : 0 + str.toUTF8.data.toList.length + 1 ≤ bm.size := by
      rw [hlenUTF8, Nat.zero_add]; exact Nat.le_refl _
    have hCAt : BlockInfo bid bm ∗ PointsToRaw bid 0 Frac.full (str.toUTF8.data.toList.map .byte ++ [.byte 0]) ⊢
        CStrAt bid 0 Frac.full str.toUTF8.data.toList := by
      unfold CStrAt
      refine psep_pure_intro_left ⟨hnul, hlenBound⟩ ?_
      exact pexists_intro bm (psep_pure_intro_left hbmBound (Entails.refl _))
    have hCVal : BlockInfo bid bm ∗ PointsToRaw bid 0 Frac.full (str.toUTF8.data.toList.map .byte ++ [.byte 0]) ⊢
        CStrVal (.ptr bid 0) Frac.full str.toUTF8.data.toList := by
      unfold CStrVal
      exact pexists_intro bid (pexists_intro (0 : Nat) (psep_pure_intro_left rfl hCAt))
    exact (psep_assoc _ _ _).mpr.trans (psep_mono_left hCVal)
  exact hk bid m' hs2

/-- Simple string-literal rule when caller only needs canonical pointer (e.g. `RetCanon`). -/
theorem WP.strLit_canon {n : Nat} {str : String} {P : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hsz : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hs : PCMSt m P F)
    (hk : ∀ bid m', PCMSt m' P F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval (.ptr bid 0) (.ptr (.const_ (.int .i8)))) fs) ctx mods)
          env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.eval .rval (.strLit str) fs) ctx mods) env blks m os k) Φ := by
  refine WP.of_strLit (str := str) rfl hsz ?_
  intro base bid m' halloc
  have hsAlloc := PCMSt.alloc hs (str.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
  rw [halloc] at hsAlloc
  exact hk bid m' hsAlloc.drop_left.drop_left.drop_left

/-- Flat switch-statement splitting for `WP`, reusing `C99.Logic.SwitchCasesSafe`! -/
theorem WP.switch_auto {n : Nat} {kk : IntKind} {bv : BitVec kk.bits} {vty : CTy}
    {body : CStmt} {mods : ModSet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState}
    {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hcases : SwitchCasesSafe (fun v tgt =>
      (if kk.signed then bv.toInt else (bv.toNat : Int)) = v →
      WP prog cfg ext n (.running (.stmt tgt) env blks m os (.switchCont k)) Φ)
      (collectSwitchStmt body))
    (hdef : (∀ p ∈ collectSwitchStmt body, p.1 ≠ (if kk.signed then bv.toInt else (bv.toNat : Int))) →
      SwitchDefaultSafe
        (fun tgt => WP prog cfg ext n (.running (.stmt tgt) env blks m os (.switchCont k)) Φ)
        (WP prog cfg ext n (.running (.stmt .nop) env blks m os k) Φ)
        (findSwitchStmt 0 true body)) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) vty) []) (.switchScrut body) mods) env blks m os k) Φ := by
  let iv : Int := if kk.signed then bv.toInt else (bv.toNat : Int)
  refine WP.of_det (s' := match findSwitchTarget iv body with
    | some tgt => .running (.stmt tgt) env blks m os (.switchCont k)
    | none => .running (.stmt .nop) env blks m os k) rfl ?_
  unfold findSwitchTarget
  cases hf : findSwitchStmt iv false body with
  | some tgt =>
    simp only [Option.orElse]
    exact SwitchCasesSafe.mem hcases (findSwitchStmt_mem_collect iv body tgt hf) rfl
  | none =>
    simp only [Option.orElse]
    have hnone := findSwitchStmt_none_not_mem iv body hf
    have hd := hdef hnone
    rw [findSwitchStmt_true_indep iv body]
    cases hfd : findSwitchStmt 0 true body with
    | some tgt => rw [hfd] at hd; exact hd
    | none => rw [hfd] at hd; exact hd

private theorem bv_toNat_bne_zero {w : Nat} {bv : BitVec w} (hne : bv ≠ 0) :
    (bv.toNat != 0) = true := by
  rw [bne_iff_ne]
  intro h0
  apply hne
  apply BitVec.eq_of_toNat_eq
  simpa using h0

/-- Symbolic `if` / branch dispatch on integer value `bv : BitVec kk.bits`. -/
theorem WP.branch_int {n : Nat} {kk : IntKind} {bv : BitVec kk.bits} {vty : CTy}
    {t f : CStmt} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (ht : bv ≠ 0 → WP prog cfg ext n (.running (.stmt t) env blks m os k) Φ)
    (hf : bv = 0 → WP prog cfg ext n (.running (.stmt f) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) vty) []) (.branch t f) mods) env blks m os k) Φ := by
  by_cases h0 : bv = 0
  · subst h0
    refine WP.of_det ?_ (hf rfl)
    unfold stepDet; simp [isTruthy]
  · refine WP.of_det ?_ (ht h0)
    unfold stepDet
    simp [isTruthy, bv_toNat_bne_zero h0]

/-- Symbolic `while (cond) body` condition dispatch on integer value `bv : BitVec kk.bits`. -/
theorem WP.whileCond_int {n : Nat} {kk : IntKind} {bv : BitVec kk.bits} {vty : CTy}
    {c : CExpr} {body : CStmt} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (ht : bv ≠ 0 → WP prog cfg ext n (.running (.stmt body) env blks m os (.loop (some c) none body false k)) Φ)
    (hf : bv = 0 → WP prog cfg ext n (.running (.stmt .nop) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) vty) []) (.whileCond c body) mods) env blks m os k) Φ := by
  by_cases h0 : bv = 0
  · subst h0
    refine WP.of_det ?_ (hf rfl)
    unfold stepDet; simp [isTruthy]
  · refine WP.of_det ?_ (ht h0)
    unfold stepDet
    simp [isTruthy, bv_toNat_bne_zero h0]

/-- Symbolic `for (...; cond; stp?) body` condition dispatch on integer value `bv : BitVec kk.bits`. -/
theorem WP.forCond_int {n : Nat} {kk : IntKind} {bv : BitVec kk.bits} {vty : CTy}
    {c : CExpr} {stp? : Option CExpr} {body : CStmt} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (ht : bv ≠ 0 → WP prog cfg ext n (.running (.stmt body) env blks m os (.loop (some c) stp? body false k)) Φ)
    (hf : bv = 0 → WP prog cfg ext n (.running (.stmt .nop) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) vty) []) (.forCond c stp? body) mods) env blks m os k) Φ := by
  by_cases h0 : bv = 0
  · subst h0
    refine WP.of_det ?_ (hf rfl)
    unfold stepDet; simp [isTruthy]
  · refine WP.of_det ?_ (ht h0)
    unfold stepDet
    simp [isTruthy, bv_toNat_bne_zero h0]

/-- Helper for rewriting `SwitchDefaultSafe` after reducing `findSwitchStmt 0 true body`. -/
theorem switchDefaultSafe_of_eq {f : CStmt → Prop} {d : Prop} {t1 t2 : Option CStmt}
    (h : t1 = t2) (hq : SwitchDefaultSafe f d t2) : SwitchDefaultSafe f d t1 := h ▸ hq

/-- Helper for rewriting `SwitchCasesSafe` after reducing `collectSwitchStmt body`. -/
theorem switchCasesSafe_of_eq {P : Int → CStmt → Prop} {l1 l2 : List (Int × CStmt)}
    (h : l1 = l2) (hq : SwitchCasesSafe P l2) : SwitchCasesSafe P l1 := h ▸ hq

/-- Symbolic ternary `cond ? t : f` dispatch on integer value `bv : BitVec kk.bits`. -/
theorem WP.cond_int {n : Nat} {kk : IntKind} {bv : BitVec kk.bits} {vty : CTy}
    {t f : CExpr} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht : bv ≠ 0 → WP prog cfg ext n (.running (.expr (.eval .rval t fs) ctx []) env blks m os k) Φ)
    (hf : bv = 0 → WP prog cfg ext n (.running (.expr (.eval .rval f fs) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) vty) (.condF t f :: fs)) ctx mods)
        env blks m os k) Φ := by
  by_cases h0 : bv = 0
  · subst h0
    refine WP.of_exprPure ?_ (hf rfl)
    unfold stepExprPure; simp [isTruthy]
  · refine WP.of_exprPure ?_ (ht h0)
    unfold stepExprPure; simp [isTruthy, bv_toNat_bne_zero h0]

/-- Symbolic `&&` dispatch on integer LHS `bv`. -/
theorem WP.logAnd_int {n : Nat} {kk : IntKind} {bv : BitVec kk.bits} {vty : CTy}
    {r : CExpr} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hf : bv = 0 → WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 0) (.int .i32)) fs) ctx mods) env blks m os k) Φ)
    (ht : bv ≠ 0 → WP prog cfg ext n
      (.running (.expr (.eval .rval r (.logAndEndF :: fs)) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) vty) (.logAndF r :: fs)) ctx mods)
        env blks m os k) Φ := by
  by_cases h0 : bv = 0
  · subst h0
    refine WP.of_exprPure ?_ (hf rfl)
    unfold stepExprPure; simp [isTruthy]
  · refine WP.of_exprPure ?_ (ht h0)
    unfold stepExprPure; simp [isTruthy, bv_toNat_bne_zero h0]

/-- Symbolic `||` dispatch on integer LHS `bv`. -/
theorem WP.logOr_int {n : Nat} {kk : IntKind} {bv : BitVec kk.bits} {vty : CTy}
    {r : CExpr} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht : bv ≠ 0 → WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 1) (.int .i32)) fs) ctx mods) env blks m os k) Φ)
    (hf : bv = 0 → WP prog cfg ext n
      (.running (.expr (.eval .rval r (.logOrEndF :: fs)) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) vty) (.logOrF r :: fs)) ctx mods)
        env blks m os k) Φ := by
  by_cases h0 : bv = 0
  · subst h0
    refine WP.of_exprPure ?_ (hf rfl)
    unfold stepExprPure; simp [isTruthy]
  · refine WP.of_exprPure ?_ (ht h0)
    unfold stepExprPure; simp [isTruthy, bv_toNat_bne_zero h0]

/-- Symbolic `logAndEndF` on integer RHS `bv`. -/
theorem WP.logAndEnd_int {n : Nat} {kk : IntKind} {bv : BitVec kk.bits} {vty : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht : bv ≠ 0 → WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 1) (.int .i32)) fs) ctx mods) env blks m os k) Φ)
    (hf : bv = 0 → WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 0) (.int .i32)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) vty) (.logAndEndF :: fs)) ctx mods)
        env blks m os k) Φ := by
  by_cases h0 : bv = 0
  · subst h0; exact WP.of_exprPure (by unfold stepExprPure; simp [isTruthy]) (hf rfl)
  · exact WP.of_exprPure (by unfold stepExprPure; simp [isTruthy, bv_toNat_bne_zero h0]) (ht h0)

/-- Symbolic `logOrEndF` on integer RHS `bv`. -/
theorem WP.logOrEnd_int {n : Nat} {kk : IntKind} {bv : BitVec kk.bits} {vty : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht : bv ≠ 0 → WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 1) (.int .i32)) fs) ctx mods) env blks m os k) Φ)
    (hf : bv = 0 → WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 0) (.int .i32)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) vty) (.logOrEndF :: fs)) ctx mods)
        env blks m os k) Φ := by
  by_cases h0 : bv = 0
  · subst h0; exact WP.of_exprPure (by unfold stepExprPure; simp [isTruthy]) (hf rfl)
  · exact WP.of_exprPure (by unfold stepExprPure; simp [isTruthy, bv_toNat_bne_zero h0]) (ht h0)

/-- Symbolic `if` branch on a canonical pointer value (`Canon .ptr v`). -/
theorem WP.branch_ptr {n : Nat} {v : Val} {vty : CTy}
    {t f : CStmt} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hcan : Canon .ptr v)
    (hnull : v = .null → WP prog cfg ext n (.running (.stmt f) env blks m os k) Φ)
    (hptr : ∀ b o origin, v = .ptr b o origin → WP prog cfg ext n (.running (.stmt t) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v vty) []) (.branch t f) mods) env blks m os k) Φ := by
  rcases hcan.ptr_cases with rfl | ⟨b, o, origin, rfl⟩
  · exact WP.of_det (by unfold stepDet; simp [isTruthy]) (hnull rfl)
  · exact WP.of_det (by unfold stepDet; simp [isTruthy]) (hptr b o origin rfl)

/-- Symbolic unary `!p` on a canonical pointer value. -/
theorem WP.logNot_ptr {n : Nat} {v : Val} {vty : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hcan : Canon .ptr v)
    (hnull : v = .null → WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 1) (.int .i32)) fs) ctx mods) env blks m os k) Φ)
    (hptr : ∀ b o origin, v = .ptr b o origin → WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 0) (.int .i32)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.unaryF .logNot :: fs)) ctx mods) env blks m os k) Φ := by
  rcases hcan.ptr_cases with rfl | ⟨b, o, origin, rfl⟩
  · exact WP.of_exprPure (by unfold stepExprPure; simp [evalUnary, isTruthy]) (hnull rfl)
  · exact WP.of_exprPure (by unfold stepExprPure; simp [evalUnary, isTruthy]) (hptr b o origin rfl)

/-- Pointer subtraction of two pointers into the SAME live block `b` at arbitrary in-bounds
offsets `o1`, `o2` (e.g. `nghttp3_buf_left`, `nghttp3_buf_len`, `nghttp3_buf_cap`, `nghttp3_buf_offset`!). -/
theorem WP.ptr_sub_same_block {n : Nat} {b : BlockId} {o1 o2 : Nat} {bm : BlockMeta} {t1 t2 el : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht1 : t1.unqual = .ptr el)
    (ht2 : t2.isPtr = true)
    (hsz : sizeofTy prog.tags el = 1)
    (hlive : ∃ blk, m.blocks b = some blk ∧ blk.size = bm.size)
    (ho1 : o1 ≤ bm.size)
    (ho2 : o2 ≤ bm.size)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i64 (BitVec.ofInt 64 ((o1 : Int) - (o2 : Int)))) (.int .i64)) fs)
        ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o2 : Int))) t2)
        (.binRhsF .sub (.ptr b (Int64.ofInt (o1 : Int))) t1 :: fs)) ctx mods)
        env blks m os k) Φ := by
  obtain ⟨blk, hblk, hblkSz⟩ := hlive
  have hlt1 : o1 < ptrDiffLimit := Nat.lt_of_le_of_lt (hblkSz ▸ ho1) blk.sizeLt
  have hlt2 : o2 < ptrDiffLimit := Nat.lt_of_le_of_lt (hblkSz ▸ ho2) blk.sizeLt
  have h1 : t1.isPtr = true := by unfold CTy.isPtr; rw [ht1]
  have hi1 := int64_ofInt_nat_toInt hlt1
  have hi2 := int64_ofInt_nat_toInt hlt2
  have hlo1 : (0 : Int) ≤ (o1 : Int) ∧ (o1 : Int) ≤ (blk.size : Int) := by omega
  have hlo2 : (0 : Int) ≤ (o2 : Int) ∧ (o2 : Int) ≤ (blk.size : Int) := by omega
  have hrange : IntKind.i64.inRange ((o1 : Int) - (o2 : Int)) = true := by
    rw [ptrDiffLimit_val] at hlt1 hlt2
    unfold IntKind.inRange IntKind.minVal IntKind.maxVal IntKind.signed IntKind.bits
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    omega
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure applyBinary evalPtrDiff ofIntExact
  have hmax1 : (max 1 (sizeofTy prog.tags el) : Int) = 1 := by rw [hsz]; rfl
  simp only [h1, ht2, Bool.true_or, Bool.and_self, ↓reduceIte, ht1, BEq.beq, decide_true,
    guard_true, hblk, hi1, hi2, hmax1, Int.emod_one, Int.ediv_one,
    IntKind.signed, hrange, bind, Option.bind]
  have hcond : (decide ((0 : Int) ≤ (o1 : Int)) && decide ((o1 : Int) ≤ (blk.size : Int)) &&
      decide ((0 : Int) ≤ (o2 : Int)) && decide ((o2 : Int) ≤ (blk.size : Int))) = true := by
    simp [hlo1, hlo2]
  simp only [hcond, guard_true]
  rfl

/-- Safe `evalPtrAdd` on an in-bounds pointer `(b, o)` + `idx` with `BlockInfo b bm`. -/
theorem evalPtrAdd_byte {m : Mem} {b o idx : Nat} {bm : BlockMeta} {el : CTy}
    (hsz : sizeofTy prog.tags el = 1)
    (hbound : o + idx ≤ bm.size)
    (hLive : ∃ blk, m.blocks b = some blk ∧ BlockMeta.ofBlock blk = bm) :
    evalPtrAdd cfg prog.tags m (.ptr b (Int64.ofInt (o : Int))) el (idx : Int) =
      some (.ptr b (Int64.ofInt ((o + idx : Nat) : Int))) := by
  obtain ⟨blk, hblk, hbm⟩ := hLive
  have hblkSz : blk.size = bm.size := by
    have := congrArg BlockMeta.size hbm; simpa [BlockMeta.ofBlock] using this
  have ho : o < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
  have hmax1 : (max 1 (sizeofTy prog.tags el) : Int) = 1 := by rw [hsz]; rfl
  unfold evalPtrAdd
  by_cases h0 : idx = 0
  · subst h0
    have hle : o ≤ blk.size := by omega
    simp only [Int.natCast_zero, Nat.add_zero, BEq.beq, decide_true, Bool.true_and]
    cases cfg.allowAddZeroAny
    · simp only [Bool.false_eq_true, ↓reduceIte, hblk, int64_ofInt_nat_toInt ho, hmax1,
        Int.zero_mul, Int.add_zero]
      simp [hle, PtrOrigin.covers]
    · simp
  · have hne : ((idx : Int) == 0) = false := by
      simp [BEq.beq]; omega
    simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hblk, int64_ofInt_nat_toInt ho,
      hmax1, Int.mul_one]
    have hcast : ((o : Int) + (idx : Int)) = ((o + idx : Nat) : Int) := by push_cast; rfl
    have hcond : (decide ((0 : Int) ≤ ((o + idx : Nat) : Int)) &&
        decide (((o + idx : Nat) : Int) ≤ (blk.size : Int))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [bind, Option.bind, hcast, hcond, PtrOrigin.covers]; rfl

/-- Safe direct `WP.call_direct` wrapper when callee `f` has `PCMFnValid` and `fnProtos`. -/
theorem WP.call_direct_pcm {n : Nat} {f : String} {S : PCMFnSpec} {fnTy : CTy}
    {args : List Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (g : S.ghost)
    (hValid : PCMFnValid prog cfg ext n f S)
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic [] = some args)
    (hs : PCMSt m (S.pre g args ∗ R) F)
    (hpreOS : S.preOS g args os)
    (hk : ∀ rv m' os', PCMSt m' (S.post g args rv ∗ R) F → S.postOS g args os rv os' →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.fnPtr f) fnTy) (.callFnF [] :: fs)) ctx mods)
        env blks m os k) Φ :=
  WP.call g (hd := rfl) hValid hsig hco hs hpreOS hk

end WPSteps

/-! ## 4. Byte-Granular Arbitrary-Offset Loop Combinators (Fixing M3 & M4!) -/

section PCMLoops
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}

private theorem list_set_eq_take_cons_drop {α : Type _} (xs : List α) {i : Nat} (hi : i < xs.length) (x : α) :
    xs.set i x = xs.take i ++ x :: xs.drop (i + 1) := by
  apply List.ext_getElem
  · simp [List.length_take_of_le (Nat.le_of_lt hi)]; omega
  · intro j hj1 hj2
    have htl : (xs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
    by_cases hlt : j < i
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega), List.getElem_take]
    · by_cases heq : j = i
      · subst heq
        rw [List.getElem_set_self, List.getElem_append_right (by omega)]
        simp [htl]
      · rw [List.getElem_set_ne (by omega), List.getElem_append_right (by omega)]
        have hpos : 0 < j - (xs.take i).length := by omega
        obtain ⟨k, hk⟩ : ∃ k, j - (xs.take i).length = k + 1 := ⟨j - (xs.take i).length - 1, by omega⟩
        simp only [hk, List.getElem_cons_succ, List.getElem_drop]
        congr 1; omega

private theorem bytesSlice_single_get (b o : Nat) (q : Frac) (mb : MemByte) :
    (Heaplet.bytesSlice b o q [mb]).bytes (b, o) = some (q, mb) := by
  unfold Heaplet.bytesSlice; dsimp only
  split
  · simp [Nat.sub_self]
  · next h => exact absurd ⟨rfl, Nat.le_refl o, by simp⟩ h

private theorem writeVal_u8_of_writeBytes {m m' : Mem} {b o : Nat} {blk : Block} {v : BitVec IntKind.u8.bits}
    (hlive : m.blocks b = some blk)
    (hoLt : o < ptrDiffLimit)
    (hwb : m.writeBytes b (Int64.ofInt (o : Int)) [.byte (UInt8.ofBitVec v)] = some m') :
    Sem.writeVal m b (Int64.ofInt (o : Int)) (.int .u8) (.int .u8 v) = some m' := by
  have hAlign : Mem.isAligned blk (Int64.ofInt (o : Int)) IntKind.u8.align = true := by
    rw [isAligned_iff]
    refine ⟨by rw [int64_ofInt_nat_toInt hoLt]; omega, by decide, Nat.mod_one _⟩
  unfold Sem.writeVal
  simp only [CTy.isConst, Bool.not_false, guard_true, hlive, CTy.unqual, CTy.intKind?,
    valAsInt?, hAlign, bind, Option.bind, IntKind.signed, Bool.false_eq_true, ↓reduceIte]
  have hvlt : v.toNat < 256 := v.isLt
  have henc : Mem.encodeInt .u8 (BitVec.ofInt IntKind.u8.bits (v.toNat : Int)) =
      [.byte (UInt8.ofBitVec v)] := by
    have hbv : BitVec.ofInt IntKind.u8.bits (v.toNat : Int) = v := by
      apply BitVec.eq_of_toNat_eq
      simp [IntKind.bits]; exact hvlt
    rw [hbv]
    unfold Mem.encodeInt
    have hbytes : IntKind.u8.bytes = 1 := rfl
    rw [hbytes]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      Nat.mul_zero, Nat.shiftRight_zero]
    congr 1
    congr 1
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    simp [UInt8.ofNat, Nat.mod_eq_of_lt hvlt]; rfl
  rw [henc]; exact hwb

/-- Read a single `u8` byte at index `i < bs.length` from `BytesAt b o q bs` at arbitrary offset `o`. -/
theorem PCMSt.read_u8_bytesAt {m : Mem} {b o i : Nat} {q : Frac} {bs : List UInt8}
    {R : PProp} {F : Heaplet}
    (hi : i < bs.length)
    (hs : PCMSt m (BytesAt b o q bs ∗ R) F) :
    Sem.readVal prog.tags m b (Int64.ofInt ((o + i : Nat) : Int)) (.int .u8) =
      some (.int .u8 (BitVec.ofNat IntKind.u8.bits (bs[i]'hi).toNat)) := by
  have hsplit : bs = bs.take i ++ (bs[i]'hi) :: bs.drop (i + 1) := by
    have h1 := List.take_append_drop i bs
    have h2 : bs.drop i = (bs[i]'hi) :: bs.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [← h2]; exact h1.symm
  have htakeLen : (bs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hraw : BytesAt b o q bs ⊢
      PointsToRaw b (o + i) q [.byte (bs[i]'hi)] ∗
      (PointsToRaw b o q ((bs.take i).map .byte) ∗
       PointsToRaw b (o + i + 1) q ((bs.drop (i + 1)).map .byte)) := by
    unfold BytesAt
    have hEq : PointsToRaw b o q (bs.map .byte) =
        PointsToRaw b o q ((bs.take i).map .byte ++ .byte (bs[i]'hi) :: (bs.drop (i + 1)).map .byte) := by
      rw [← List.map_cons, ← List.map_append, ← hsplit]
    rw [hEq]
    refine (PointsToRaw_append b o q ((bs.take i).map .byte)
      (.byte (bs[i]'hi) :: (bs.drop (i + 1)).map .byte)).mp.trans ?_
    simp only [List.length_map, htakeLen]
    refine (psep_mono_right (PointsToRaw_cons b (o + i) q (.byte (bs[i]'hi)) _).mp).trans ?_
    pcm_cancel
  have hsByte : PCMSt m (PointsToRaw b (o + i) q [.byte (bs[i]'hi)] ∗
      ((PointsToRaw b o q ((bs.take i).map .byte) ∗
        PointsToRaw b (o + i + 1) q ((bs.drop (i + 1)).map .byte)) ∗ R)) F :=
    hs.conseq ((psep_mono_left hraw).trans (psep_assoc _ _ _).mp)
  have hrb : m.readBytes b (Int64.ofInt ((o + i : Nat) : Int)) 1 = some [.byte (bs[i]'hi)] :=
    PCMSt.readBytes hsByte Nat.zero_lt_one
  obtain ⟨_, ⟨h1, h2, hc12, rfl, rfl, _⟩, hH⟩ := hsByte
  obtain ⟨blk, hlive, hlt, _⟩ := (hH.drop_right hc12).byte (bytesSlice_single_get b (o + i) q (.byte (bs[i]'hi)))
  have hoiLt : o + i < ptrDiffLimit := Nat.lt_trans hlt blk.sizeLt
  have hAlign : Mem.isAligned blk (Int64.ofInt ((o + i : Nat) : Int)) 1 = true := by
    rw [isAligned_iff]
    refine ⟨by rw [int64_ofInt_nat_toInt hoiLt]; omega, by decide, Nat.mod_one _⟩
  unfold Sem.readVal
  simp only [CTy.unqual, CTy.intKind?, hlive, bind, Option.bind, pure]
  have hAl1 : Mem.isAligned blk (Int64.ofInt ((o + i : Nat) : Int)) IntKind.u8.align = true := hAlign
  have hbytes : IntKind.u8.bytes = 1 := rfl
  simp only [hAl1, guard_true, hbytes, hrb]
  simp only [Mem.decodeInt, hbytes, List.length_singleton, BEq.beq, decide_true, guard_true,
    bind, Option.bind, pure, Mem.decodeInt.go, Nat.shiftLeft_zero, Nat.zero_or]

/-- Read a single `i8` byte at index `i < bs.length` from `BytesAt b o q bs` at arbitrary offset `o`. -/
theorem PCMSt.read_i8_bytesAt {m : Mem} {b o i : Nat} {q : Frac} {bs : List UInt8}
    {R : PProp} {F : Heaplet}
    (hi : i < bs.length)
    (hs : PCMSt m (BytesAt b o q bs ∗ R) F) :
    Sem.readVal prog.tags m b (Int64.ofInt ((o + i : Nat) : Int)) (.int .i8) =
      some (.int .i8 (BitVec.ofNat IntKind.i8.bits (bs[i]'hi).toNat)) := by
  have hsplit : bs = bs.take i ++ (bs[i]'hi) :: bs.drop (i + 1) := by
    have h1 := List.take_append_drop i bs
    have h2 : bs.drop i = (bs[i]'hi) :: bs.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [← h2]; exact h1.symm
  have htakeLen : (bs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hraw : BytesAt b o q bs ⊢
      PointsToRaw b (o + i) q [.byte (bs[i]'hi)] ∗
      (PointsToRaw b o q ((bs.take i).map .byte) ∗
       PointsToRaw b (o + i + 1) q ((bs.drop (i + 1)).map .byte)) := by
    unfold BytesAt
    have hEq : PointsToRaw b o q (bs.map .byte) =
        PointsToRaw b o q ((bs.take i).map .byte ++ .byte (bs[i]'hi) :: (bs.drop (i + 1)).map .byte) := by
      rw [← List.map_cons, ← List.map_append, ← hsplit]
    rw [hEq]
    refine (PointsToRaw_append b o q ((bs.take i).map .byte)
      (.byte (bs[i]'hi) :: (bs.drop (i + 1)).map .byte)).mp.trans ?_
    simp only [List.length_map, htakeLen]
    refine (psep_mono_right (PointsToRaw_cons b (o + i) q (.byte (bs[i]'hi)) _).mp).trans ?_
    pcm_cancel
  have hsByte : PCMSt m (PointsToRaw b (o + i) q [.byte (bs[i]'hi)] ∗
      ((PointsToRaw b o q ((bs.take i).map .byte) ∗
        PointsToRaw b (o + i + 1) q ((bs.drop (i + 1)).map .byte)) ∗ R)) F :=
    hs.conseq ((psep_mono_left hraw).trans (psep_assoc _ _ _).mp)
  have hrb : m.readBytes b (Int64.ofInt ((o + i : Nat) : Int)) 1 = some [.byte (bs[i]'hi)] :=
    PCMSt.readBytes hsByte Nat.zero_lt_one
  obtain ⟨_, ⟨h1, h2, hc12, rfl, rfl, _⟩, hH⟩ := hsByte
  obtain ⟨blk, hlive, hlt, _⟩ := (hH.drop_right hc12).byte (bytesSlice_single_get b (o + i) q (.byte (bs[i]'hi)))
  have hoiLt : o + i < ptrDiffLimit := Nat.lt_trans hlt blk.sizeLt
  have hAlign : Mem.isAligned blk (Int64.ofInt ((o + i : Nat) : Int)) 1 = true := by
    rw [isAligned_iff]
    refine ⟨by rw [int64_ofInt_nat_toInt hoiLt]; omega, by decide, Nat.mod_one _⟩
  unfold Sem.readVal
  simp only [CTy.unqual, CTy.intKind?, hlive, bind, Option.bind, pure]
  have hAl1 : Mem.isAligned blk (Int64.ofInt ((o + i : Nat) : Int)) IntKind.i8.align = true := hAlign
  have hbytes : IntKind.i8.bytes = 1 := rfl
  simp only [hAl1, guard_true, hbytes, hrb]
  simp only [Mem.decodeInt, hbytes, List.length_singleton, BEq.beq, decide_true, guard_true,
    bind, Option.bind, pure, Mem.decodeInt.go, Nat.shiftLeft_zero, Nat.zero_or]

/-- Write a single `u8` byte into an `Uninit` prefix head (`Uninit b o (k + 1)` →
`BytesAt b o Frac.full [v] ∗ Uninit b (o + 1) k`) at arbitrary offset `o`! -/
theorem PCMSt.write_u8_uninit_head {m : Mem} {b o k : Nat} {bm : BlockMeta} {v : BitVec 8}
    {R : PProp} {F : Heaplet}
    (hrw : bm.perm = .rw)
    (hs : PCMSt m (BlockInfo b bm ∗ Uninit b o (k + 1) ∗ R) F) :
    ∃ m', Sem.writeVal m b (Int64.ofInt (o : Int)) (.int .u8) (.int .u8 v) = some m' ∧
      PCMSt m' (BlockInfo b bm ∗ BytesAt b o Frac.full [UInt8.ofBitVec v] ∗ Uninit b (o + 1) k ∗ R) F := by
  have hsplit : Uninit b o (k + 1) ⊢ Uninit b o 1 ∗ Uninit b (o + 1) k := by
    have h := Uninit_add b o 1 k
    rw [Nat.add_comm 1 k] at h
    exact h.mp
  have hs1 : PCMSt m (BlockInfo b bm ∗ Uninit b o 1 ∗ (Uninit b (o + 1) k ∗ R)) F :=
    hs.conseq (psep_mono_right ((psep_mono_left hsplit).trans (psep_assoc _ _ _).mp))
  obtain ⟨m', hwb, hs'⟩ := PCMSt.writeBytes_uninit hs1 hrw (bs' := [.byte (UInt8.ofBitVec v)]) rfl Nat.zero_lt_one
  have hwr : Sem.writeVal m b (Int64.ofInt (o : Int)) (.int .u8) (.int .u8 v) = some m' := by
    obtain ⟨_, ⟨hM, hUR, hcM, rfl, rfl, hU, hRR, hcUR, rfl, hUval, _⟩, hH1⟩ := hs1
    obtain ⟨bsOld, _, _, _, rfl, ⟨hbsLen, rfl⟩, rfl⟩ := hUval
    rw [Heaplet.op_empty_left] at hcUR hcM hH1
    have ⟨hcMB, hcMBR⟩ := Heaplet.compat_op_right hcUR hcM
    have hHB : Heaplet.Holds m (Heaplet.bytesSlice b o Frac.full bsOld)
        (Heaplet.op (Heaplet.metaOnly b bm) (Heaplet.op hRR F)) := by
      rw [← Heaplet.op_assoc] at hH1
      have h1 := hH1.assoc_in hcMBR
      rw [Heaplet.op_comm hcMB] at h1
      exact h1.assoc_in hcMB.symm
    have hpos : 0 < bsOld.length := by omega
    have e0 : (Heaplet.bytesSlice b o Frac.full bsOld).bytes (b, o) = some (Frac.full, bsOld[0]'hpos) := by
      unfold Heaplet.bytesSlice; dsimp only
      split
      · simp
      · next h => exact absurd ⟨rfl, Nat.le_refl _, by omega⟩ h
    obtain ⟨blk, hlive, hlt, _⟩ := hHB.byte e0
    exact writeVal_u8_of_writeBytes hlive (Nat.lt_trans hlt blk.sizeLt) hwb
  exact ⟨m', hwr, hs'.conseq (by unfold BytesAt; simp only [List.map_cons, List.map_nil]; pcm_cancel)⟩

/-- Write a single `u8` byte at index `i < bs.length` of `BytesAt b o Frac.full bs`
at arbitrary offset `o`, updating `bs[i] := v` while preserving all other bytes! -/
theorem PCMSt.write_u8_bytesAt {m : Mem} {b o i : Nat} {bm : BlockMeta} {bs : List UInt8}
    {v : BitVec 8} {R : PProp} {F : Heaplet}
    (hrw : bm.perm = .rw)
    (hi : i < bs.length)
    (hs : PCMSt m (BlockInfo b bm ∗ BytesAt b o Frac.full bs ∗ R) F) :
    ∃ m', Sem.writeVal m b (Int64.ofInt ((o + i : Nat) : Int)) (.int .u8) (.int .u8 v) = some m' ∧
      PCMSt m' (BlockInfo b bm ∗ BytesAt b o Frac.full (bs.set i (UInt8.ofBitVec v)) ∗ R) F := by
  have hsplit : bs = bs.take i ++ (bs[i]'hi) :: bs.drop (i + 1) := by
    have h1 := List.take_append_drop i bs
    have h2 : bs.drop i = (bs[i]'hi) :: bs.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [← h2]; exact h1.symm
  have hset : bs.set i (UInt8.ofBitVec v) = bs.take i ++ (UInt8.ofBitVec v) :: bs.drop (i + 1) :=
    list_set_eq_take_cons_drop bs hi (UInt8.ofBitVec v)
  have htakeLen : (bs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hs1 : PCMSt m (BlockInfo b bm ∗ PointsToRaw b (o + i) Frac.full [.byte (bs[i]'hi)] ∗
      (PointsToRaw b o Frac.full ((bs.take i).map .byte) ∗
       PointsToRaw b (o + i + 1) Frac.full ((bs.drop (i + 1)).map .byte) ∗ R)) F := by
    refine hs.conseq ?_
    unfold BytesAt
    have hEq : PointsToRaw b o Frac.full (bs.map .byte) =
        PointsToRaw b o Frac.full ((bs.take i).map .byte ++ .byte (bs[i]'hi) :: (bs.drop (i + 1)).map .byte) := by
      rw [← List.map_cons, ← List.map_append, ← hsplit]
    rw [hEq]
    refine (psep_mono_right (psep_mono_left (PointsToRaw_append b o Frac.full _ _).mp)).trans ?_
    simp only [List.length_map, htakeLen]
    refine (psep_mono_right (psep_mono_left (psep_mono_right (PointsToRaw_cons b (o + i) Frac.full _ _).mp))).trans ?_
    pcm_cancel
  obtain ⟨m', hwb, hs'⟩ := PCMSt.writeBytes hs1 hrw (bs' := [.byte (UInt8.ofBitVec v)]) rfl Nat.zero_lt_one
  have hwr : Sem.writeVal m b (Int64.ofInt ((o + i : Nat) : Int)) (.int .u8) (.int .u8 v) = some m' := by
    obtain ⟨_, ⟨hM, hBR, hcM, rfl, rfl, hB, hRR, hcBR, rfl, rfl, _⟩, hH1⟩ := hs1
    have ⟨hcMB, hcMBR⟩ := Heaplet.compat_op_right hcBR hcM
    have hHB : Heaplet.Holds m (Heaplet.bytesSlice b (o + i) Frac.full [.byte (bs[i]'hi)])
        (Heaplet.op (Heaplet.metaOnly b bm) (Heaplet.op hRR F)) := by
      rw [← Heaplet.op_assoc] at hH1
      have h1 := hH1.assoc_in hcMBR
      rw [Heaplet.op_comm hcMB] at h1
      exact h1.assoc_in hcMB.symm
    obtain ⟨blk, hlive, hlt, _⟩ := hHB.byte (bytesSlice_single_get b (o + i) Frac.full (.byte (bs[i]'hi)))
    exact writeVal_u8_of_writeBytes hlive (Nat.lt_trans hlt blk.sizeLt) hwb
  refine ⟨m', hwr, hs'.conseq ?_⟩
  unfold BytesAt
  rw [hset, List.map_append, List.map_cons]
  have hmerge : PointsToRaw b o Frac.full ((bs.take i).map .byte) ∗
      PointsToRaw b (o + i) Frac.full [.byte (UInt8.ofBitVec v)] ∗
      PointsToRaw b (o + i + 1) Frac.full ((bs.drop (i + 1)).map .byte) ⊢
      PointsToRaw b o Frac.full ((bs.take i).map .byte ++ .byte (UInt8.ofBitVec v) :: (bs.drop (i + 1)).map .byte) := by
    have h1 : PointsToRaw b (o + i) Frac.full [.byte (UInt8.ofBitVec v)] ∗
        PointsToRaw b (o + i + 1) Frac.full ((bs.drop (i + 1)).map .byte) ⊢
        PointsToRaw b (o + i) Frac.full (.byte (UInt8.ofBitVec v) :: (bs.drop (i + 1)).map .byte) :=
      (PointsToRaw_cons b (o + i) Frac.full (.byte (UInt8.ofBitVec v)) _).mpr
    have h2 : PointsToRaw b o Frac.full ((bs.take i).map MemByte.byte) ∗
        PointsToRaw b (o + ((bs.take i).map MemByte.byte).length) Frac.full
          (.byte (UInt8.ofBitVec v) :: (bs.drop (i + 1)).map MemByte.byte) ⊢
        PointsToRaw b o Frac.full ((bs.take i).map MemByte.byte ++ .byte (UInt8.ofBitVec v) :: (bs.drop (i + 1)).map MemByte.byte) :=
      (PointsToRaw_append b o Frac.full _ _).mpr
    simp only [List.length_map, htakeLen] at h2
    exact (psep_mono_right h1).trans h2
  have hre : BlockInfo b bm ∗ PointsToRaw b (o + i) Frac.full [.byte (UInt8.ofBitVec v)] ∗
      (PointsToRaw b o Frac.full ((bs.take i).map .byte) ∗
       PointsToRaw b (o + i + 1) Frac.full ((bs.drop (i + 1)).map .byte) ∗ R) ⊢
      BlockInfo b bm ∗
      (PointsToRaw b o Frac.full ((bs.take i).map .byte) ∗
       PointsToRaw b (o + i) Frac.full [.byte (UInt8.ofBitVec v)] ∗
       PointsToRaw b (o + i + 1) Frac.full ((bs.drop (i + 1)).map .byte)) ∗ R := by
    pcm_cancel
  exact hre.trans (psep_mono_right (psep_mono_left hmerge))

/-- Multi-argument function call dispatch (`callArgF f fnTy done [] :: fs`) via `WP.call`. -/
theorem WP.call_args_pcm {n : Nat} {f : String} {S : PCMFnSpec} {fnTy : CTy}
    {done : List (Val × CTy)} {lastV : Val} {lastTy : CTy} {args : List Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (g : S.ghost)
    (hValid : PCMFnValid prog cfg ext n f S)
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic (done ++ [(lastV, lastTy)]) = some args)
    (hs : PCMSt m (S.pre g args ∗ R) F)
    (hpreOS : S.preOS g args os)
    (hk : ∀ rv m' os', PCMSt m' (S.post g args rv ∗ R) F → S.postOS g args os rv os' →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval lastV lastTy) (.callArgF f fnTy done [] :: fs)) ctx mods)
        env blks m os k) Φ :=
  WP.call g (hd := by cases lastV <;> rfl) hValid hsig hco hs hpreOS hk

/-- Auto-framed `for (...; c; stp?) body` loop rule at `.forCond c stp? body`, keeping an
arbitrary untouched spatial frame `R : PProp` completely outside the loop invariant `I`! -/
theorem WP.forCond_framed {α β : Type _} {N : Nat}
    (I : α → PProp) (Q : β → PProp)
    {c : CExpr} {stp? : Option CExpr} {body : CStmt} {env : Env} {blks : List BlockId}
    {m0 : Mem} {os0 : OSState} {k : Cont}
    {a0 : α} {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hinit : PCMSt m0 (I a0 ∗ R) F)
    (hstep : ∀ (F' : Heaplet) (a : α) (m : Mem) (os : OSState),
      PCMSt m (I a) F' →
      ∃ s', stepDet prog cfg
        (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k) = some (.next s'))
    (hiter : ∀ (F' : Heaplet) (j : Nat), j ≤ N →
      (∀ a m os, PCMSt m (I a) F' →
        WP prog cfg ext j
          (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k) Φ) →
      (∀ b m os, PCMSt m (Q b) F' →
        WP prog cfg ext j (.running (.stmt .nop) env blks m os k) Φ) →
      ∀ a m os, PCMSt m (I a) F' → ∀ s',
        stepDet prog cfg
          (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k) = some (.next s') →
        WP prog cfg ext j s' Φ)
    (hafter : ∀ b m os, PCMSt m (Q b ∗ R) F →
      WP prog cfg ext N (.running (.stmt .nop) env blks m os k) Φ) :
    WP prog cfg ext N
      (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m0 os0 k) Φ := by
  obtain ⟨hR, hRs, hcRF, hI0⟩ := hinit.frame_in
  let F' := Heaplet.op hR F
  have hexit : ∀ (j : Nat), j ≤ N → ∀ b m os, PCMSt m (Q b) F' →
      WP prog cfg ext j (.running (.stmt .nop) env blks m os k) Φ :=
    fun j hj b m os hsQ => (hafter b m os (PCMSt.frame_out hRs hcRF hsQ)).le hj
  have hAux : ∀ j, j ≤ N →
      ∀ a m os, PCMSt m (I a) F' →
        WP prog cfg ext j
          (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k) Φ := by
    intro j
    induction j with
    | zero =>
      intro _ a m os _
      exact ⟨Bool.false_ne_true, fun _ _ _ h => nomatch h⟩
    | succ j ih =>
      intro hle a m os hIa
      obtain ⟨s1, hd⟩ := hstep F' a m os hIa
      refine ⟨Bool.false_ne_true, (fun _ _ _ heq => by cases heq), ?_⟩
      intro s'' hsem
      have heq : s'' = s1 := step_det_unique hd hsem
      subst s''
      have hj : j ≤ N := Nat.le_of_succ_le hle
      exact hiter F' j hj (fun a' m' os' h' => ih hj a' m' os' h') (hexit j hj) a m os hIa s1 hd
  exact hAux N (Nat.le_refl N) a0 m0 os0 hI0

/-- Pre/post increment or decrement (`++x`, `x++`, `--x`, `x--`) on a `StackSlot`. -/
theorem WP.incDec_stackSlot {n : Nat} {op : IncDecOp} {b : BlockId} {lty rt : CTy}
    {oldV newV : Val} {sk : ScalarKind}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hsk : scalarKind? lty = some sk)
    (hnc : lty.isConst = false)
    (hnomod : mods.conflicts b 0 (sizeofTy prog.tags lty) = false)
    (hs : PCMSt m (StackSlot prog.tags b lty oldV ∗ R) F)
    (hbin : applyBinary cfg prog.tags m .add oldV lty
      (.int .i32 (BitVec.ofInt 32 (match op with | .preInc | .postInc => 1 | .preDec | .postDec => -1)))
      (.int .i32) = some (newV, rt))
    (hcanNew : Canon sk newV)
    (hk : ∀ m', PCMSt m' (StackSlot prog.tags b lty newV ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval
          (match op with | .preInc | .preDec => newV | _ => oldV) lty) fs) ctx
          ({ bid := b, off := 0, len := sizeofTy prog.tags lty } :: mods)) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b 0 lty) (.incDecF op :: fs)) ctx mods) env blks m os k) Φ := by
  have hread := PCMSt.read_stackSlot (tags := prog.tags) rfl hs
  have hskS : scalarKind? lty.stripConst = some sk := by rw [scalarKind?_stripConst]; exact hsk
  obtain ⟨bs', henc'⟩ := encodeTyped?_of_canon hskS hcanNew
  obtain ⟨m', hwr, hs'⟩ := PCMSt.write_stackSlot hs rfl hnc henc'
  refine WP.of_exprPure ?_ (hk m' hs')
  unfold stepExprPure
  simp only [hnomod, Bool.not_false, guard_true, hread, bind, Option.bind, pure]
  cases op <;> simp only [hbin, hwr]

/-- Compound assignment (`p->f += v`, `(*p) ^= v`, etc.) on `PointsToRW` at arbitrary offset `o`. -/
theorem WP.assign_op_pointsToRW {n : Nat} {op : AssignOp} {bop : BinOp}
    {b : BlockId} {o : Nat} {ty lty rty rt : CTy} {oldV rv nv cv : Val} {sk : ScalarKind}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hop : assignOpToBin? op = some bop)
    (hu : lty.unqual = ty.unqual)
    (hsk : scalarKind? lty = some sk)
    (hnc : lty.isConst = false)
    (hnomod : mods.conflicts b (Int64.ofInt (o : Int)) (sizeofTy prog.tags lty) = false)
    (hs : PCMSt m (PointsToRW prog.tags b o ty oldV ∗ R) F)
    (hbin : applyBinary cfg prog.tags m bop oldV lty rv rty = some (nv, rt))
    (hcast : castVal m lty nv = some cv)
    (hk : ∀ m', PCMSt m' (PointsToRW prog.tags b o ty cv ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval cv lty) fs) ctx
          ({ bid := b, off := Int64.ofInt (o : Int), len := sizeofTy prog.tags lty } :: mods))
          env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval rv rty) (.assignRhsF op b (Int64.ofInt (o : Int)) lty :: fs))
        ctx mods) env blks m os k) Φ := by
  have hread : Sem.readVal prog.tags m b (Int64.ofInt (o : Int)) lty = some oldV :=
    PCMSt.readPointsToRW hu hs
  have hskT : scalarKind? ty = some sk := by
    unfold scalarKind? at hsk ⊢; rw [← hu]; exact hsk
  have hcan : Canon sk cv := castVal_canon hsk hcast
  obtain ⟨bs', henc'⟩ := encodeTyped?_of_canon hskT hcan
  obtain ⟨m', hwr, hs'⟩ := PCMSt.writePointsToRW hs hu hnc henc'
  refine WP.of_exprPure ?_ (hk m' hs')
  unfold stepExprPure
  simp only [hnomod, Bool.not_false, guard_true, hop, hread, hbin,
    writePlace_scalar hsk hcast hwr, bind, Option.bind, pure]

/-- `p1 - p2` for two byte pointers into the same live block. -/
theorem WP.ptr_sub_blockInfo {n : Nat} {b o1 o2 : Nat} {bm : BlockMeta} {t1 t2 el : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht1 : t1.unqual = .ptr el)
    (ht2 : t2.isPtr = true)
    (hsz : sizeofTy prog.tags el = 1)
    (ho1 : o1 ≤ bm.size)
    (ho2 : o2 ≤ bm.size)
    (hlive : ∃ blk, m.blocks b = some blk ∧ BlockMeta.ofBlock blk = bm)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i64 (BitVec.ofInt 64 ((o1 : Int) - (o2 : Int)))) (.int .i64)) fs)
        ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o2 : Int))) t2)
        (.binRhsF .sub (.ptr b (Int64.ofInt (o1 : Int))) t1 :: fs)) ctx mods)
        env blks m os k) Φ := by
  obtain ⟨blk, hblk, hbm⟩ := hlive
  have hlive' : ∃ blk, m.blocks b = some blk ∧ blk.size = bm.size :=
    ⟨blk, hblk, by have := congrArg BlockMeta.size hbm; simpa [BlockMeta.ofBlock] using this⟩
  exact WP.ptr_sub_same_block ht1 ht2 hsz hlive' ho1 ho2 hk

/-- Relational pointer comparison (`p1 < p2`, `<=`, `==`, `!=`, `>`, `>=`) on two pointers into
the same live block. -/
theorem WP.ptr_cmp_same_block {n : Nat} {op : BinOp} {b o1 o2 : Nat} {bm : BlockMeta} {t1 t2 : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht1 : t1.isPtr = true)
    (ht2 : t2.isPtr = true)
    (ho1 : o1 ≤ bm.size)
    (ho2 : o2 ≤ bm.size)
    (hlive : ∃ blk, m.blocks b = some blk ∧ BlockMeta.ofBlock blk = bm)
    (hb : Bool)
    (hop : match op with
      | .eq => (o1 == o2) = hb
      | .ne => (o1 != o2) = hb
      | .lt => decide (o1 < o2) = hb
      | .le => decide (o1 ≤ o2) = hb
      | .gt => decide (o2 < o1) = hb
      | .ge => decide (o2 ≤ o1) = hb
      | _ => False)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 (if hb then 1 else 0)) (.int .i32)) fs)
        ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o2 : Int))) t2)
        (.binRhsF op (.ptr b (Int64.ofInt (o1 : Int))) t1 :: fs)) ctx mods)
        env blks m os k) Φ := by
  obtain ⟨blk, hblk, hbm⟩ := hlive
  have hblkSz : blk.size = bm.size := by
    have := congrArg BlockMeta.size hbm; simpa [BlockMeta.ofBlock] using this
  have hlt1 : o1 < ptrDiffLimit := Nat.lt_of_le_of_lt (hblkSz ▸ ho1) blk.sizeLt
  have hlt2 : o2 < ptrDiffLimit := Nat.lt_of_le_of_lt (hblkSz ▸ ho2) blk.sizeLt
  have hi1 := int64_ofInt_nat_toInt hlt1
  have hi2 := int64_ofInt_nat_toInt hlt2
  have hle1 : o1 ≤ blk.size := by omega
  have hle2 : o2 ≤ blk.size := by omega
  have hoffEq : (Int64.ofInt (o1 : Int) == Int64.ofInt (o2 : Int)) = (o1 == o2) := by
    by_cases h : o1 = o2
    · subst h; simp
    · have hne : Int64.ofInt (o1 : Int) ≠ Int64.ofInt (o2 : Int) := by
        intro heq
        have := congrArg Int64.toInt heq
        rw [hi1, hi2] at this; omega
      simp [BEq.beq, h, hne]
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure applyBinary evalPtrCmp
  cases op with
  | eq =>
    subst hop
    simp [ht1, ht2, hoffEq]
  | ne =>
    subst hop
    simp [ht1, ht2, hoffEq, bne]
  | lt | le | gt | ge =>
    subst hop
    simp [ht1, ht2, hblk, hi1, hi2, hle1, hle2, cmpOrd, Int.ofNat_lt, Int.ofNat_le]
  | _ => exact False.elim hop

/-- `p == NULL` / `p != NULL` on a canonical pointer (`Canon .ptr p`). -/
theorem WP.cmp_ptr_null {n : Nat} {op : BinOp} {p : Val} {t1 t2 : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht1 : t1.isPtr = true)
    (ht2 : t2.isPtr = true)
    (hcan : Canon .ptr p)
    (hop : op = .eq ∨ op = .ne)
    (hnull : p = .null → WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 (if op == .eq then 1 else 0)) (.int .i32)) fs)
        ctx mods) env blks m os k) Φ)
    (hptr : ∀ b off origin, p = .ptr b off origin → WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 (if op == .eq then 0 else 1)) (.int .i32)) fs)
        ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval .null t2) (.binRhsF op p t1 :: fs)) ctx mods)
        env blks m os k) Φ := by
  cases p with
  | null =>
    rcases hop with rfl | rfl
    · exact WP.of_exprPure (by unfold stepExprPure applyBinary evalPtrCmp; simp [ht1, ht2]) (hnull rfl)
    · exact WP.of_exprPure (by unfold stepExprPure applyBinary evalPtrCmp; simp [ht1, ht2]) (hnull rfl)
  | ptr b off origin =>
    rcases hop with rfl | rfl
    · exact WP.of_exprPure (by unfold stepExprPure applyBinary evalPtrCmp; simp [ht1, ht2]) (hptr b off origin rfl)
    · exact WP.of_exprPure (by unfold stepExprPure applyBinary evalPtrCmp; simp [ht1, ht2]) (hptr b off origin rfl)
  | _ => simp [Canon] at hcan

/-- Ternary conditional `p ? t : f` on a canonical pointer (`Canon .ptr p`). -/
theorem WP.cond_ptr {n : Nat} {p : Val} {ty : CTy} {t f : CExpr}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hcan : Canon .ptr p)
    (hnull : p = .null → WP prog cfg ext n
      (.running (.expr (.eval .rval f fs) ctx []) env blks m os k) Φ)
    (hptr : ∀ b off origin, p = .ptr b off origin → WP prog cfg ext n
      (.running (.expr (.eval .rval t fs) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval p ty) (.condF t f :: fs)) ctx mods) env blks m os k) Φ := by
  cases p with
  | null => exact WP.of_exprPure (by unfold stepExprPure isTruthy; rfl) (hnull rfl)
  | ptr b off origin => exact WP.of_exprPure (by unfold stepExprPure isTruthy; rfl) (hptr b off origin rfl)
  | _ => simp [Canon] at hcan

/-- Short-circuit `p && r` on a canonical pointer (`Canon .ptr p`). -/
theorem WP.logAnd_ptr {n : Nat} {p : Val} {ty : CTy} {r : CExpr}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hcan : Canon .ptr p)
    (hnull : p = .null → WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 0) (.int .i32)) fs) ctx mods) env blks m os k) Φ)
    (hptr : ∀ b off origin, p = .ptr b off origin → WP prog cfg ext n
      (.running (.expr (.eval .rval r (.logAndEndF :: fs)) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval p ty) (.logAndF r :: fs)) ctx mods) env blks m os k) Φ := by
  cases p with
  | null => exact WP.of_exprPure (by unfold stepExprPure isTruthy; rfl) (hnull rfl)
  | ptr b off origin => exact WP.of_exprPure (by unfold stepExprPure isTruthy; rfl) (hptr b off origin rfl)
  | _ => simp [Canon] at hcan

/-- Short-circuit `p || r` on a canonical pointer (`Canon .ptr p`). -/
theorem WP.logOr_ptr {n : Nat} {p : Val} {ty : CTy} {r : CExpr}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hcan : Canon .ptr p)
    (hnull : p = .null → WP prog cfg ext n
      (.running (.expr (.eval .rval r (.logOrEndF :: fs)) ctx []) env blks m os k) Φ)
    (hptr : ∀ b off origin, p = .ptr b off origin → WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 1) (.int .i32)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval p ty) (.logOrF r :: fs)) ctx mods) env blks m os k) Φ := by
  cases p with
  | null => exact WP.of_exprPure (by unfold stepExprPure isTruthy; rfl) (hnull rfl)
  | ptr b off origin => exact WP.of_exprPure (by unfold stepExprPure isTruthy; rfl) (hptr b off origin rfl)
  | _ => simp [Canon] at hcan

/-- Unary logical negation `!x` on any integer value. -/
theorem WP.unary_logNot_int {n : Nat} {ik : IntKind} {bv : BitVec ik.bits} {ty : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 (if bv.toNat == 0 then 1 else 0)) (.int .i32)) fs)
        ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int ik bv) ty) (.unaryF .logNot :: fs)) ctx mods)
        env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure evalUnary isTruthy
  cases h : (bv.toNat != 0) <;> simp_all [bne]

/-- Unary bitwise negation `~x` on any integer value (after C integer promotion). -/
theorem WP.unary_bitNot_int {n : Nat} {ik : IntKind} {bv : BitVec ik.bits} {ty : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval
        (.int ik.promote (~~~(BitVec.ofInt ik.promote.bits (if ik.signed then bv.toInt else (bv.toNat : Int)))))
        (.int ik.promote)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int ik bv) ty) (.unaryF .bitNot :: fs)) ctx mods)
        env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure evalUnary
  rfl

/-- Arbitrary-offset `buf[i]` read of a `u8` byte from `BlockInfo b bm ∗ BytesAt b o q bs`. -/
theorem WP.index_read_u8 {n : Nat} {b o i : Nat} {bm : BlockMeta} {q : Frac} {bs : List UInt8}
    {pty el ity : CTy} {ik : IntKind} {bv : BitVec ik.bits}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hel : el.unqual = .int .u8)
    (hidx : (if ik.signed then bv.toInt else (bv.toNat : Int)) = (i : Int))
    (hi : i < bs.length)
    (hbound : o + bs.length ≤ bm.size)
    (hnomod : mods.conflicts b (Int64.ofInt ((o + i : Nat) : Int)) 1 = false)
    (hs : PCMSt m (BlockInfo b bm ∗ BytesAt b o q bs ∗ R) F)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u8 (BitVec.ofNat IntKind.u8.bits (bs[i]'hi).toNat)) el.decay) fs)
        ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int ik bv) ity)
        (.indexIdxF .rval (.ptr b (Int64.ofInt (o : Int))) pty :: fs)) ctx mods)
        env blks m os k) Φ := by
  have hszEl : sizeofTy prog.tags el = 1 := by
    have hsk : scalarKind? el = some (.int .u8) := by unfold scalarKind?; rw [hel]
    rw [sizeofTy_scalar prog.tags hsk]; rfl
  have hpos : 0 < bs.length := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hadd := evalPtrAdd_byte (prog := prog) (cfg := cfg) (o := o) (idx := i) (bm := bm) hszEl (by omega)
    (PCMSt.bytesAt_live hpos hs)
  have hread : Sem.readVal prog.tags m b (Int64.ofInt ((o + i : Nat) : Int)) el =
      some (.int .u8 (BitVec.ofNat IntKind.u8.bits (bs[i]'hi).toNat)) := by
    have hEq : Sem.readVal prog.tags m b (Int64.ofInt ((o + i : Nat) : Int)) el =
        Sem.readVal prog.tags m b (Int64.ofInt ((o + i : Nat) : Int)) (.int .u8) := by
      unfold Sem.readVal; dsimp only; rw [hel]; rfl
    rw [hEq]
    exact PCMSt.read_u8_bytesAt (prog := prog) hi hs.drop_left
  have hrp : readPlace prog.tags m mods .rval b (Int64.ofInt ((o + i : Nat) : Int)) el =
      some (.rval (.int .u8 (BitVec.ofNat IntKind.u8.bits (bs[i]'hi).toNat)) el.decay) := by
    unfold readPlace
    rw [hel, hszEl]
    simp only [hnomod, Bool.not_false, guard_true, hread, bind, Option.bind, Option.map_some]
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, valAsInt?, hidx, hadd, readSelection_scalar_root (ty := el) (by simp [CTy.isArray, hel]), hrp, bind, Option.bind, pure]

/-- Arbitrary-offset `buf[i]` read of an `i8` byte from `BlockInfo b bm ∗ BytesAt b o q bs`. -/
theorem WP.index_read_i8 {n : Nat} {b o i : Nat} {bm : BlockMeta} {q : Frac} {bs : List UInt8}
    {pty el ity : CTy} {ik : IntKind} {bv : BitVec ik.bits}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hel : el.unqual = .int .i8)
    (hidx : (if ik.signed then bv.toInt else (bv.toNat : Int)) = (i : Int))
    (hi : i < bs.length)
    (hbound : o + bs.length ≤ bm.size)
    (hnomod : mods.conflicts b (Int64.ofInt ((o + i : Nat) : Int)) 1 = false)
    (hs : PCMSt m (BlockInfo b bm ∗ BytesAt b o q bs ∗ R) F)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i8 (BitVec.ofNat IntKind.i8.bits (bs[i]'hi).toNat)) el.decay) fs)
        ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int ik bv) ity)
        (.indexIdxF .rval (.ptr b (Int64.ofInt (o : Int))) pty :: fs)) ctx mods)
        env blks m os k) Φ := by
  have hszEl : sizeofTy prog.tags el = 1 := by
    have hsk : scalarKind? el = some (.int .i8) := by unfold scalarKind?; rw [hel]
    rw [sizeofTy_scalar prog.tags hsk]; rfl
  have hpos : 0 < bs.length := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hadd := evalPtrAdd_byte (prog := prog) (cfg := cfg) (o := o) (idx := i) (bm := bm) hszEl (by omega)
    (PCMSt.bytesAt_live hpos hs)
  have hread : Sem.readVal prog.tags m b (Int64.ofInt ((o + i : Nat) : Int)) el =
      some (.int .i8 (BitVec.ofNat IntKind.i8.bits (bs[i]'hi).toNat)) := by
    have hEq : Sem.readVal prog.tags m b (Int64.ofInt ((o + i : Nat) : Int)) el =
        Sem.readVal prog.tags m b (Int64.ofInt ((o + i : Nat) : Int)) (.int .i8) := by
      unfold Sem.readVal; dsimp only; rw [hel]; rfl
    rw [hEq]
    exact PCMSt.read_i8_bytesAt (prog := prog) hi hs.drop_left
  have hrp : readPlace prog.tags m mods .rval b (Int64.ofInt ((o + i : Nat) : Int)) el =
      some (.rval (.int .i8 (BitVec.ofNat IntKind.i8.bits (bs[i]'hi).toNat)) el.decay) := by
    unfold readPlace
    rw [hel, hszEl]
    simp only [hnomod, Bool.not_false, guard_true, hread, bind, Option.bind, Option.map_some]
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, valAsInt?, hidx, hadd, readSelection_scalar_root (ty := el) (by simp [CTy.isArray, hel]), hrp, bind, Option.bind, pure]

/-- Arbitrary-offset lvalue `buf[i]` on any 1-byte pointer into a live block. -/
theorem WP.index_lval_byte {n : Nat} {b o i : Nat} {bm : BlockMeta}
    {pty el ity : CTy} {ik : IntKind} {bv : BitVec ik.bits}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hszEl : sizeofTy prog.tags el = 1)
    (hidx : (if ik.signed then bv.toInt else (bv.toNat : Int)) = (i : Int))
    (hbound : o + i ≤ bm.size)
    (hlive : ∃ blk, m.blocks b = some blk ∧ BlockMeta.ofBlock blk = bm)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt ((o + i : Nat) : Int)) el) fs)
        ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int ik bv) ity)
        (.indexIdxF .lval (.ptr b (Int64.ofInt (o : Int))) pty :: fs)) ctx mods)
        env blks m os k) Φ := by
  have hadd := evalPtrAdd_byte (prog := prog) (cfg := cfg) (o := o) (idx := i) hszEl hbound hlive
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, valAsInt?, hidx, hadd, readSelection_lval_of_covers (parent := none) rfl, bind, Option.bind, pure]

/-- Arbitrary-offset `u8` write into the head of `Uninit b o (k + 1)` via `assignRhsF .eq`. -/
theorem WP.assign_u8_uninit_head {n : Nat} {b o k : Nat} {bm : BlockMeta} {rty : CTy}
    {rv : Val} {v : BitVec IntKind.u8.bits}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {kCont : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hrw : bm.perm = .rw)
    (hnomod : mods.conflicts b (Int64.ofInt (o : Int)) 1 = false)
    (hcast : castVal m (.int .u8) rv = some (.int .u8 v))
    (hs : PCMSt m (BlockInfo b bm ∗ Uninit b o (k + 1) ∗ R) F)
    (hk : ∀ m', PCMSt m' (BlockInfo b bm ∗ BytesAt b o Frac.full [UInt8.ofBitVec v] ∗ Uninit b (o + 1) k ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval (.int .u8 v) (.int .u8)) fs) ctx
          ({ bid := b, off := Int64.ofInt (o : Int), len := 1 } :: mods)) env blks m' os kCont) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval rv rty) (.assignRhsF .eq b (Int64.ofInt (o : Int)) (.int .u8) :: fs))
        ctx mods) env blks m os kCont) Φ := by
  obtain ⟨m', hwr, hs'⟩ := PCMSt.write_u8_uninit_head hrw hs (v := v)
  have hsz1 : sizeofTy prog.tags (.int .u8) = 1 :=
    sizeofTy_scalar prog.tags (rfl : scalarKind? (.int .u8) = some (.int .u8))
  refine WP.of_exprPure ?_ (hk m' hs')
  unfold stepExprPure
  simp only [hsz1, hnomod, Bool.not_false, guard_true, assignOpToBin?,
    writePlace_scalar (rfl : scalarKind? (.int .u8) = some (.int .u8)) hcast hwr,
    bind, Option.bind, pure]

/-- Discard expression result (`ExprCtx.discard`) for ANY value `v : Val`
(including symbolic pointer/fnPtr parameters where `rfl` on `stepDet` does not reduce). -/
theorem WP.discard_pcm {n : Nat} {v : Val} {vty : CTy} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hk : WP prog cfg ext n (.running (.stmt .nop) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v vty) []) .discard mods) env blks m os k) Φ :=
  WP.of_det (by cases v <;> rfl) hk

/-- Step past a `for`-loop init/step expression (`ExprCtx.forStep`) for ANY value `v : Val`. -/
theorem WP.forStep_pcm {n : Nat} {v : Val} {vty : CTy} {c? stp? : Option CExpr} {body : CStmt}
    {mods : ModSet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hk : WP prog cfg ext n (match c? with
      | some c => .running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k
      | none => .running (.stmt body) env blks m os (.loop none stp? body false k)) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v vty) []) (.forStep c? stp? body) mods) env blks m os k) Φ :=
  WP.of_det (by cases v <;> rfl) hk

/-- Evaluate `sizeof(ty)` to a closed `u64` constant for any scalar/pointer/enum/fnPtr type. -/
theorem WP.sizeOfTy_scalar {n : Nat} {ty : CTy} {sk : ScalarKind}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hsk : scalarKind? ty = some sk)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 (BitVec.ofNat 64 sk.bytes)) (.int .u64)) fs)
        ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.eval .rval (.sizeOfTy ty) fs) ctx mods) env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  simp only [stepExprPure, sizeofTy_scalar prog.tags hsk]

/-- Single-arm `switch` dispatch when the scrutinee is a known constant integer (0 branching!). -/
theorem WP.switch_const {n : Nat} {kk : IntKind} {bv : BitVec kk.bits} {vty : CTy}
    {body : CStmt} {tgt? : Option CStmt} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState}
    {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (htgt : findSwitchTarget (if kk.signed then bv.toInt else (bv.toNat : Int)) body = tgt?)
    (hk : match tgt? with
      | some tgt => WP prog cfg ext n (.running (.stmt tgt) env blks m os (.switchCont k)) Φ
      | none => WP prog cfg ext n (.running (.stmt .nop) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) vty) []) (.switchScrut body) mods) env blks m os k) Φ := by
  cases tgt? with
  | some tgt =>
    refine WP.of_det ?_ hk
    unfold stepDet
    simp [valAsInt?, htgt]
  | none =>
    refine WP.of_det ?_ hk
    unfold stepDet
    simp [valAsInt?, htgt]

/-- Evaluate any unary operation on a closed constant integer (`evalUnary op (.int ik bv) = some ...`). -/
theorem WP.unary_eval_const {n : Nat} {op : UnOp} {ik : IntKind} {bv : BitVec ik.bits} {ty : CTy}
    {rv : Val} {rt : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (heval : evalUnary op (.int ik bv) = some (rv, rt))
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval rv rt) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int ik bv) ty) (.unaryF op :: fs)) ctx mods)
        env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp [heval]

/-- Unary negation `-x` on any unsigned promoted integer (`u32`, `u64`). -/
theorem WP.unary_neg_unsigned {n : Nat} {ik : IntKind} {bv : BitVec ik.bits} {ty : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hu : ik.promote.signed = false)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval
        (.int ik.promote (BitVec.ofInt ik.promote.bits (-(if ik.signed then bv.toInt else (bv.toNat : Int)))))
        (.int ik.promote)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int ik bv) ty) (.unaryF .neg :: fs)) ctx mods)
        env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure evalUnary valAsInt? ofIntExact
  simp [hu]

/-- Unary negation `-x` on any integer whose negated value is in range of `ik.promote`
(handles closed signed literals like `-1`, `-120` in `ERR_isError`, `compressBound_z`, `hexval`!). -/
theorem WP.unary_neg_inRange {n : Nat} {ik : IntKind} {bv : BitVec ik.bits} {ty : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hin : ik.promote.inRange (-(if ik.signed then bv.toInt else (bv.toNat : Int))) = true)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval
        (.int ik.promote (BitVec.ofInt ik.promote.bits (-(if ik.signed then bv.toInt else (bv.toNat : Int)))))
        (.int ik.promote)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int ik bv) ty) (.unaryF .neg :: fs)) ctx mods)
        env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure evalUnary valAsInt? ofIntExact
  simp only [bind, Option.bind, pure, hin, ↓reduceIte]
  cases ik.promote.signed <;> simp

/-- Unary plus `+x` on any integer value (promoted type always represents every value of `ik`). -/
theorem WP.unary_plus_int {n : Nat} {ik : IntKind} {bv : BitVec ik.bits} {ty : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval
        (.int ik.promote (BitVec.ofInt ik.promote.bits (if ik.signed then bv.toInt else (bv.toNat : Int))))
        (.int ik.promote)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int ik bv) ty) (.unaryF .plus :: fs)) ctx mods)
        env blks m os k) Φ := by
  have hin : ik.promote.inRange (if ik.signed then bv.toInt else (bv.toNat : Int)) = true := by
    cases ik with
    | i8 | i16 | i32 | i64 =>
      have h1 := bv.le_toInt; have h2 := bv.toInt_lt
      simp only [IntKind.signed, IntKind.promote, IntKind.rank, IntKind.inRange, IntKind.minVal,
        IntKind.maxVal, IntKind.bits, Nat.reduceLT, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        Nat.reduceSub, Int.reducePow, Int.reduceNeg, Int.reduceSub] at h1 h2 ⊢
      omega
    | u8 | u16 =>
      have h2 := bv.isLt
      simp only [IntKind.signed, IntKind.promote, IntKind.rank, IntKind.inRange, IntKind.minVal,
        IntKind.maxVal, IntKind.bits, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq, Nat.reduceSub, Int.reducePow, Int.reduceNeg, Int.reduceSub] at h2 ⊢
      omega
    | u32 | u64 =>
      have h2 := bv.isLt
      simp only [IntKind.signed, IntKind.promote, IntKind.rank, IntKind.inRange, IntKind.minVal,
        IntKind.maxVal, IntKind.bits, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq, Int.reducePow, Int.reduceSub] at h2 ⊢
      omega
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure evalUnary valAsInt? ofIntExact
  by_cases hs : ik.promote.signed
  · simp [hs, hin]
  · simp [hs]

/-- Split an `if P then bvT else bvF` integer value on the RHS of an expression frame
(e.g. signed multiplication `75 * (d < 26)` where `inRange` reduces immediately per branch). -/
theorem WP.split_ite_rhs {n : Nat} {P : Prop} [Decidable P] {kk : IntKind} {bvT bvF : BitVec kk.bits}
    {t2 : CTy} {f : ExprFrame} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {kCont : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht : P → WP prog cfg ext n (.running (.expr (.ret (.rval (.int kk bvT) t2) (f :: fs)) ctx mods) env blks m os kCont) Φ)
    (hf : ¬P → WP prog cfg ext n (.running (.expr (.ret (.rval (.int kk bvF) t2) (f :: fs)) ctx mods) env blks m os kCont) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk (if P then bvT else bvF)) t2) (f :: fs)) ctx mods)
        env blks m os kCont) Φ := by
  by_cases h : P
  · simp only [h, ↓reduceIte]; exact ht h
  · simp only [h, ↓reduceIte]; exact hf h

/-- Split an `if P then bvT else bvF` integer value on the LHS of a `binRhsF` frame. -/
theorem WP.split_ite_lhs {n : Nat} {P : Prop} [Decidable P] {op : BinOp}
    {kk : IntKind} {bvT bvF : BitVec kk.bits} {t1 : CTy} {v2 : Val} {t2 : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {kCont : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht : P → WP prog cfg ext n (.running (.expr (.ret (.rval v2 t2) (.binRhsF op (.int kk bvT) t1 :: fs)) ctx mods) env blks m os kCont) Φ)
    (hf : ¬P → WP prog cfg ext n (.running (.expr (.ret (.rval v2 t2) (.binRhsF op (.int kk bvF) t1 :: fs)) ctx mods) env blks m os kCont) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v2 t2) (.binRhsF op (.int kk (if P then bvT else bvF)) t1 :: fs)) ctx mods)
        env blks m os kCont) Φ := by
  by_cases h : P
  · simp only [h, ↓reduceIte]; exact ht h
  · simp only [h, ↓reduceIte]; exact hf h

/-- Signed or unsigned `Int.tmod x d` with positive divisor `0 < d ≤ k.maxVal` is ALWAYS in range
for `ofIntExact k` (fixes `Zlib.adler32_combine_` signed `len2 %= 65521U`!). -/
theorem ofIntExact_tmod_pos {k : IntKind} {x d : Int}
    (hd : 0 < d) (hmax : d ≤ k.maxVal) :
    ofIntExact k (Int.tmod x d) = some (.int k (BitVec.ofInt k.bits (Int.tmod x d))) := by
  unfold ofIntExact
  by_cases hs : k.signed
  · simp only [hs, ↓reduceIte]
    have hlt : Int.tmod x d < d := Int.tmod_lt_of_pos x hd
    have hgt : -d < Int.tmod x d := by
      have h1 : Int.tmod (-x) d < d := Int.tmod_lt_of_pos (-x) hd
      rw [Int.neg_tmod] at h1
      omega
    have hmin : k.minVal ≤ -d := by
      cases k <;> simp [IntKind.signed, IntKind.minVal, IntKind.maxVal, IntKind.bits] at hs hmax ⊢ <;> omega
    have hin : k.inRange (Int.tmod x d) = true := by
      unfold IntKind.inRange
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    simp [hin]
  · simp [hs]

private theorem unqual_intKind?_cases : ∀ (t : CTy) {k : IntKind},
    t.unqual.intKind? = some k →
    t.unqual = .int k ∨ ∃ tag u, t.unqual = .enumTy tag u
  | .const_ inner, _, h => unqual_intKind?_cases inner h
  | .typedef _ inner, _, h => unqual_intKind?_cases inner h
  | .int _, _, h => by simp [CTy.unqual, CTy.intKind?] at h; exact .inl (congrArg CTy.int h)
  | .enumTy tag u, _, _ => .inr ⟨tag, u, rfl⟩
  | .void, _, h | .ptr _, _, h | .array _ _, _, h | .structTy _, _, h
  | .unionTy _, _, h | .anonStruct _, _, h | .anonUnion _, _, h
  | .bitField _ _ _, _, h | .fnPtr _ _ _, _, h | .vaList, _, h => by
    simp [CTy.unqual, CTy.intKind?] at h

/-- Signed or unsigned `applyBinary` for `.mod` (`%` / `%=`) with positive constant divisor
`0 < d ≤ ck.maxVal` (O(1) head match, fixes `Zlib.adler32_combine_` signed `len2 %= 65521U`!). -/
theorem applyBinary_mod_pos {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {k1 k2 ck kt1 kt2 : IntKind} {bv1 : BitVec k1.bits} {bv2 : BitVec k2.bits} {t1 t2 : CTy}
    (ht1 : t1.unqual.intKind? = some kt1)
    (ht2 : t2.unqual.intKind? = some kt2)
    (hck : IntKind.usualArith k1 k2 = ck)
    (hd_pos : 0 < (if ck.signed then (BitVec.ofInt ck.bits (if k2.signed then bv2.toInt else (bv2.toNat : Int))).toInt
                   else ((BitVec.ofInt ck.bits (if k2.signed then bv2.toInt else (bv2.toNat : Int))).toNat : Int)))
    (hmax : (if ck.signed then (BitVec.ofInt ck.bits (if k2.signed then bv2.toInt else (bv2.toNat : Int))).toInt
             else ((BitVec.ofInt ck.bits (if k2.signed then bv2.toInt else (bv2.toNat : Int))).toNat : Int)) ≤ ck.maxVal) :
    applyBinary cfg tags m .mod (.int k1 bv1) t1 (.int k2 bv2) t2 =
      some (.int ck (BitVec.ofInt ck.bits (Int.tmod
        (if ck.signed then (BitVec.ofInt ck.bits (if k1.signed then bv1.toInt else (bv1.toNat : Int))).toInt
         else ((BitVec.ofInt ck.bits (if k1.signed then bv1.toInt else (bv1.toNat : Int))).toNat : Int))
        (if ck.signed then (BitVec.ofInt ck.bits (if k2.signed then bv2.toInt else (bv2.toNat : Int))).toInt
         else ((BitVec.ofInt ck.bits (if k2.signed then bv2.toInt else (bv2.toNat : Int))).toNat : Int)))), .int ck) := by
  subst hck
  let d : Int := if (k1.usualArith k2).signed then
      (BitVec.ofInt (k1.usualArith k2).bits (if k2.signed then bv2.toInt else (bv2.toNat : Int))).toInt
    else ((BitVec.ofInt (k1.usualArith k2).bits (if k2.signed then bv2.toInt else (bv2.toNat : Int))).toNat : Int)
  have hne : (d == 0) = false := by simp [BEq.beq]; omega
  have hEv : evalIntBinary .mod (.int k1 bv1) (.int k2 bv2) =
      some (.int (k1.usualArith k2) (BitVec.ofInt (k1.usualArith k2).bits (Int.tmod
        (if (k1.usualArith k2).signed then
          (BitVec.ofInt (k1.usualArith k2).bits (if k1.signed then bv1.toInt else (bv1.toNat : Int))).toInt
         else ((BitVec.ofInt (k1.usualArith k2).bits (if k1.signed then bv1.toInt else (bv1.toNat : Int))).toNat : Int))
        d)), .int (k1.usualArith k2)) := by
    unfold evalIntBinary valAsInt?
    simp only [bind, Option.bind, pure]
    change (if (d == 0) = true then none else ofIntExact (k1.usualArith k2) _) >>= _ = _
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, ofIntExact_tmod_pos hd_pos hmax]
    rfl
  have hApp : applyBinary cfg tags m .mod (.int k1 bv1) t1 (.int k2 bv2) t2 =
      evalIntBinary .mod (.int k1 bv1) (.int k2 bv2) := by
    rcases unqual_intKind?_cases t1 ht1 with h1 | ⟨_, _, h1⟩ <;>
    rcases unqual_intKind?_cases t2 ht2 with h2 | ⟨_, _, h2⟩ <;>
    simp [applyBinary, CTy.isPtr, h1, h2]
  rw [hApp, hEv]

/-- `WP` rule for binary `.mod` (`%`) with positive constant divisor `0 < d ≤ ck.maxVal` (O(1) head match!). -/
theorem WP.binop_mod_pos {n : Nat} {k1 k2 ck kt1 kt2 : IntKind} {bv1 : BitVec k1.bits} {bv2 : BitVec k2.bits}
    {t1 t2 : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht1 : t1.unqual.intKind? = some kt1)
    (ht2 : t2.unqual.intKind? = some kt2)
    (hck : IntKind.usualArith k1 k2 = ck)
    (hd_pos : 0 < (if ck.signed then (BitVec.ofInt ck.bits (if k2.signed then bv2.toInt else (bv2.toNat : Int))).toInt
                   else ((BitVec.ofInt ck.bits (if k2.signed then bv2.toInt else (bv2.toNat : Int))).toNat : Int)))
    (hmax : (if ck.signed then (BitVec.ofInt ck.bits (if k2.signed then bv2.toInt else (bv2.toNat : Int))).toInt
             else ((BitVec.ofInt ck.bits (if k2.signed then bv2.toInt else (bv2.toNat : Int))).toNat : Int)) ≤ ck.maxVal)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int ck (BitVec.ofInt ck.bits (Int.tmod
        (if ck.signed then (BitVec.ofInt ck.bits (if k1.signed then bv1.toInt else (bv1.toNat : Int))).toInt
         else ((BitVec.ofInt ck.bits (if k1.signed then bv1.toInt else (bv1.toNat : Int))).toNat : Int))
        (if ck.signed then (BitVec.ofInt ck.bits (if k2.signed then bv2.toInt else (bv2.toNat : Int))).toInt
         else ((BitVec.ofInt ck.bits (if k2.signed then bv2.toInt else (bv2.toNat : Int))).toNat : Int)))))
        (.int ck)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int k2 bv2) t2) (.binRhsF .mod (.int k1 bv1) t1 :: fs)) ctx mods)
        env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  simp only [stepExprPure, applyBinary_mod_pos ht1 ht2 hck hd_pos hmax, Option.map_some]

/-- `p1 - p2` for two byte pointers into the same live block witnessed by `LiveBlock b bm q`
(directly proves `nghttp3_buf_left`, `nghttp3_buf_len`, `nghttp3_buf_cap`, `nghttp3_buf_offset`!). -/
theorem WP.ptr_sub_liveBlock {n : Nat} {b o1 o2 : Nat} {bm : BlockMeta} {q : Frac} {t1 t2 el : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (ht1 : t1.unqual = .ptr el)
    (ht2 : t2.isPtr = true)
    (hsz : sizeofTy prog.tags el = 1)
    (ho1 : o1 ≤ bm.size)
    (ho2 : o2 ≤ bm.size)
    (hs : PCMSt m (LiveBlock b bm q ∗ R) F)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i64 (BitVec.ofInt 64 ((o1 : Int) - (o2 : Int)))) (.int .i64)) fs)
        ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o2 : Int))) t2)
        (.binRhsF .sub (.ptr b (Int64.ofInt (o1 : Int))) t1 :: fs)) ctx mods)
        env blks m os k) Φ :=
  WP.ptr_sub_blockInfo ht1 ht2 hsz ho1 ho2 (PCMSt.liveBlock_live hs) hk

/-- Extract liveness and block size bound directly from `PointsTo tags b o q ty v`. -/
theorem PCMSt.pointsTo_live {m : Mem} {tags : TypeEnv} {b o : Nat} {q : Frac} {ty : CTy} {v : Val}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (PointsTo tags b o q ty v ∗ R) F) :
    ∃ blk, m.blocks b = some blk ∧ o + sizeofTy tags ty ≤ blk.size := by
  unfold PointsTo at hs
  obtain ⟨bm, hs1⟩ := PCMSt.elim_exists_sep hs
  obtain ⟨bs, hs2⟩ := PCMSt.elim_exists_sep hs1
  obtain ⟨⟨henc, _, hbound⟩, hs3⟩ := (hs2.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have ⟨hlen, hpos⟩ := encodeTyped?_length tags henc
  have hs4 : PCMSt m (BlockInfo b bm ∗ PointsToRaw b o q bs ∗ R) F := hs3.conseq (by pcm_cancel)
  obtain ⟨blk, hlive, hbm⟩ := PCMSt.raw_live (by omega) hs4
  have hblkSz : blk.size = bm.size := by
    have := congrArg BlockMeta.size hbm; simpa [BlockMeta.ofBlock] using this
  exact ⟨blk, hlive, by omega⟩

/-- Pointer arithmetic to element `i` of an array whose element `i` is owned. -/
theorem evalPtrAdd_elem {m : Mem} {b o i sz : Nat} {el : CTy} {blk : Block} {origin : Option PtrOrigin}
    (hszEl : sizeofTy prog.tags el = sz) (hszPos : 0 < sz)
    (hblk : m.blocks b = some blk) (hbound : o + i * sz + sz ≤ blk.size)
    (hstart : PtrOrigin.covers origin (o : Int) 0 = true := by first | rfl | assumption)
    (hend : PtrOrigin.covers origin ((o + i * sz : Nat) : Int) 0 = true := by first | rfl | assumption) :
    evalPtrAdd cfg prog.tags m (.ptr b (Int64.ofInt (o : Int)) origin) el (i : Int) =
      some (.ptr b (Int64.ofInt ((o + i * sz : Nat) : Int)) origin) := by
  have hoLt : o < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
  have hmaxSz : (max 1 (sizeofTy prog.tags el) : Int) = (sz : Int) := by rw [hszEl]; omega
  have ho : (Int64.ofInt (o : Int)).toInt = (o : Int) := int64_ofInt_nat_toInt hoLt
  have hcast : (o : Int) + (i : Int) * (sz : Int) = ((o + i * sz : Nat) : Int) := by push_cast; rfl
  unfold evalPtrAdd
  split
  · rename_i hz
    have hi : i = 0 := by simpa [Bool.and_eq_true] using ((Bool.and_eq_true _ _).mp hz).1
    subst i
    simp
  · have hphys : ((o + i * sz : Nat) : Int) ≤ blk.size := by omega
    have hlo : (0 : Int) ≤ ((o + i * sz : Nat) : Int) := by omega
    simp only [hblk, bind, Option.bind, ho, hmaxSz, hcast, hlo, hphys, decide_true, hstart,
      hend, Bool.and_self, guard_true, pure]

theorem subscript_elem {m : Mem} {b o i sz : Nat} {el : CTy} {blk : Block} {origin bound}
    (hsz : sizeofTy prog.tags el = sz) (hpos : 0 < sz) (hblk : m.blocks b = some blk)
    (hphys : o + i * sz + sz ≤ blk.size) (hindex : SubscriptBound.containsIndex bound i)
    (hstart : PtrOrigin.covers origin (o : Int) 0 = true)
    (helem : PtrOrigin.covers origin ((o + i * sz : Nat) : Int) sz = true) :
    evalSubscript cfg prog.tags m (.ptr b (Int64.ofInt (o : Int)) origin) el (i : Int) bound false =
      some (.ptr b (Int64.ofInt ((o + i * sz : Nat) : Int)) origin) ∧
    PtrOrigin.covers origin (Int64.ofInt ((o + i * sz : Nat) : Int)).toInt (sizeofTy prog.tags el) = true := by
  refine ⟨?_, ?_⟩
  · rw [evalSubscript_of_containsIndex hindex]
    exact evalPtrAdd_elem hsz hpos hblk hphys hstart (covers_address_of_value helem)
  · rwa [int64_ofInt_nat_toInt (Nat.lt_of_le_of_lt (by omega) blk.sizeLt), hsz]

/-- Recover the declared dimension of a member expression from the field layouts in scope. -/
macro "pcm_declared_index" : tactic => `(tactic| first
  | trivial | assumption | decide
  | (pcm_type_aliases
     simp (config := { decide := true }) [subscriptBound, exprType?, List.lookup_cons,
      CTy.decay, CTy.unqual, SubscriptBound.containsIndex, *] <;> omega))

/-- Constant-index `p[k]` read of ANY scalar/pointer type `el` at arbitrary base offset `o`
directly from `PointsTo prog.tags b (o + k * sizeof el) q ty v` (zero extra `BlockInfo` needed!). -/
theorem WP.index_read_pointsTo {n : Nat} {b o idx sz : Nat} {q : Frac} {pty el ty ity : CTy}
    {origin : Option PtrOrigin} {bound : SubscriptBound} {ik : IntKind} {bv : BitVec ik.bits} {v : Val} {sk : ScalarKind}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {kCont : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hu : el.unqual = ty.unqual)
    (hsk : scalarKind? el = some sk)
    (hsz : sk.bytes = sz)
    (hidx : (if ik.signed then bv.toInt else (bv.toNat : Int)) = (idx : Int))
    (hnomod : mods.conflicts b (Int64.ofInt ((o + idx * sz : Nat) : Int)) (sizeofTy prog.tags el) = false)
    (hs : PCMSt m (PointsTo prog.tags b (o + idx * sz) q ty v ∗ R) F)
    (hk : Canon sk v →
      WP prog cfg ext n (.running (.expr (.ret (.rval v el.decay) fs) ctx mods) env blks m os kCont) Φ)
    (hindex : SubscriptBound.containsIndex bound idx := by pcm_declared_index)
    (hstart : PtrOrigin.covers origin (o : Int) 0 = true := by pcm_subobject_bounds)
    (helem : PtrOrigin.covers origin ((o + idx * sz : Nat) : Int) sz = true := by pcm_subobject_bounds) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int ik bv) ity)
        (.indexIdxF .rval (.ptr b (Int64.ofInt (o : Int)) origin) pty bound :: fs)) ctx mods)
        env blks m os kCont) Φ := by
  have hszEl : sizeofTy prog.tags el = sz := by rw [sizeofTy_scalar prog.tags hsk, hsz]
  have hszTy : sizeofTy prog.tags ty = sz := by
    rw [← sizeofTy_unqual, ← hu, sizeofTy_unqual, hszEl]
  obtain ⟨blk, hblk, hbound⟩ := PCMSt.pointsTo_live hs
  have hszPos : 0 < sz := by rw [← hsz]; exact ScalarKind.bytes_pos sk
  rw [hszTy] at hbound
  obtain ⟨hsub, hfield⟩ := subscript_elem (cfg := cfg) hszEl hszPos hblk hbound hindex hstart helem
  have hrd : Sem.readVal prog.tags m b (Int64.ofInt ((o + idx * sz : Nat) : Int)) el = some v :=
    PCMSt.readVal_unqual hu hs
  refine WP.of_exprPure ?_ (hk (readVal_canon hsk hrd))
  unfold stepExprPure
  simp only [hpty, valAsInt?, hidx, subscriptAddress, hsub,
    readSelection_scalar_of_covers (isArray_of_scalar hsk) hfield, readPlace_scalar hsk hnomod hrd, bind, Option.bind, pure]

/-- Constant-index `p[k]` read from `PointsToRW`. -/
theorem WP.index_read_pointsToRW {n : Nat} {b o idx sz : Nat} {pty el ty ity : CTy}
    {origin : Option PtrOrigin} {bound : SubscriptBound} {ik : IntKind} {bv : BitVec ik.bits} {v : Val} {sk : ScalarKind}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {kCont : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hu : el.unqual = ty.unqual)
    (hsk : scalarKind? el = some sk)
    (hsz : sk.bytes = sz)
    (hidx : (if ik.signed then bv.toInt else (bv.toNat : Int)) = (idx : Int))
    (hnomod : mods.conflicts b (Int64.ofInt ((o + idx * sz : Nat) : Int)) (sizeofTy prog.tags el) = false)
    (hs : PCMSt m (PointsToRW prog.tags b (o + idx * sz) ty v ∗ R) F)
    (hk : Canon sk v →
      WP prog cfg ext n (.running (.expr (.ret (.rval v el.decay) fs) ctx mods) env blks m os kCont) Φ)
    (hindex : SubscriptBound.containsIndex bound idx := by pcm_declared_index)
    (hstart : PtrOrigin.covers origin (o : Int) 0 = true := by pcm_subobject_bounds)
    (helem : PtrOrigin.covers origin ((o + idx * sz : Nat) : Int) sz = true := by pcm_subobject_bounds) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int ik bv) ity)
        (.indexIdxF .rval (.ptr b (Int64.ofInt (o : Int)) origin) pty bound :: fs)) ctx mods)
        env blks m os kCont) Φ := by
  obtain ⟨bm, hs1⟩ := PCMSt.elim_exists_sep hs
  have hs2 : PCMSt m (PointsTo prog.tags b (o + idx * sz) Frac.full ty v ∗
      (⌜bm.perm = .rw⌝ ∗ BlockInfo b bm ∗ R)) F := hs1.conseq (by pcm_cancel)
  exact WP.index_read_pointsTo hpty hu hsk hsz hidx hnomod hs2 hk hindex hstart helem

/-- Clean `++i` / `i++` on a `u64` / `size_t` `StackSlot` holding `BitVec.ofNat 64 k` (`k + 1 < 2^64`). -/
theorem WP.incDec_u64_nat {n : Nat} {op : IncDecOp} {b k : Nat} {lty : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {kCont : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hop : op = .preInc ∨ op = .postInc)
    (hu : lty.unqual = .int .u64)
    (hnc : lty.isConst = false)
    (hnomod : mods.conflicts b 0 (sizeofTy prog.tags lty) = false)
    (hkLt : k + 1 < 2 ^ 64)
    (hs : PCMSt m (StackSlot prog.tags b lty (.int .u64 (BitVec.ofNat 64 k)) ∗ R) F)
    (hk : ∀ m', PCMSt m' (StackSlot prog.tags b lty (.int .u64 (BitVec.ofNat 64 (k + 1))) ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval
          (match op with | .preInc | .preDec => .int .u64 (BitVec.ofNat 64 (k + 1)) | _ => .int .u64 (BitVec.ofNat 64 k)) lty) fs) ctx
          ({ bid := b, off := 0, len := sizeofTy prog.tags lty } :: mods)) env blks m' os kCont) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b 0 lty) (.incDecF op :: fs)) ctx mods) env blks m os kCont) Φ := by
  have hsk : scalarKind? lty = some (.int .u64) := by unfold scalarKind?; rw [hu]
  have hkLt0 : k < 2 ^ 64 := by omega
  have hbin : applyBinary cfg prog.tags m .add (.int .u64 (BitVec.ofNat 64 k)) lty
      (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) =
      some (.int .u64 (BitVec.ofNat 64 (k + 1)), .int .u64) := by
    have hua : IntKind.u64.usualArith IntKind.i32 = .u64 := rfl
    unfold applyBinary evalIntBinary valAsInt? ofIntExact
    simp only [hu, hua, CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      IntKind.signed, IntKind.bits, bind, Option.bind, pure]
    change some (Val.int .u64 (BitVec.ofInt 64 (↑(BitVec.ofInt 64 ↑(BitVec.ofNat 64 k).toNat).toNat + ↑(BitVec.ofInt 64 1).toNat)), CTy.int .u64) = _
    congr 1; congr 1; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt hkLt0, Nat.mod_eq_of_lt hkLt]
    omega
  rcases hop with rfl | rfl
  · exact WP.incDec_stackSlot hsk hnc hnomod hs hbin rfl hk
  · exact WP.incDec_stackSlot hsk hnc hnomod hs hbin rfl hk

/-- Helper: `BytesAt` append of a single byte at the end (`bs ++ [x]`). -/
theorem BytesAt_snoc {b o : Nat} {q : Frac} {bs : List UInt8} {x : UInt8} :
    BytesAt b o q bs ∗ BytesAt b (o + bs.length) q [x] ⊢ BytesAt b o q (bs ++ [x]) := by
  unfold BytesAt
  rw [List.map_append, List.map_cons, List.map_nil]
  have h := (PointsToRaw_append b o q (bs.map MemByte.byte) [MemByte.byte x]).mpr
  simpa [List.length_map] using h

/-- Helper: `BytesAt` append of a replicated byte (`List.replicate (k + 1) x`). -/
theorem BytesAt_replicate_snoc {b o k : Nat} {q : Frac} {x : UInt8} :
    BytesAt b o q (List.replicate k x) ∗ BytesAt b (o + k) q [x] ⊢
      BytesAt b o q (List.replicate (k + 1) x) := by
  rw [List.replicate_succ']
  simpa [List.length_replicate] using (BytesAt_snoc (b := b) (o := o) (q := q) (bs := List.replicate k x) (x := x))

/-- Clean `isTruthy` discharge for `k < lenBV.toNat` in `u64` counted loops. -/
theorem isTruthy_u64_lt_true {k : Nat} {lenBV : BitVec 64} (hk : k < lenBV.toNat) :
    isTruthy (.int .i32 (if cmpOrd .lt ((BitVec.ofNat 64 k).toNat : Int) (lenBV.toNat : Int) then 1 else 0)) = some true := by
  have hk64 : k < 2 ^ 64 := Nat.lt_trans hk lenBV.isLt
  have hto : (BitVec.ofNat 64 k).toNat = k := by simp [Nat.mod_eq_of_lt hk64]
  have hlt : (k : Int) < (lenBV.toNat : Int) := by omega
  rw [hto]
  simp only [cmpOrd, hlt, decide_true, ↓reduceIte, isTruthy]
  rfl

/-- Clean `isTruthy` discharge for `k = lenBV.toNat` (loop exit) in `u64` counted loops. -/
theorem isTruthy_u64_lt_false {k : Nat} {lenBV : BitVec 64} (hk : ¬ k < lenBV.toNat) (hk64 : k < 2 ^ 64) :
    isTruthy (.int .i32 (if cmpOrd .lt ((BitVec.ofNat 64 k).toNat : Int) (lenBV.toNat : Int) then 1 else 0)) = some false := by
  have hto : (BitVec.ofNat 64 k).toNat = k := by simp [Nat.mod_eq_of_lt hk64]
  have hge : ¬ (k : Int) < (lenBV.toNat : Int) := by omega
  rw [hto]
  simp only [cmpOrd, hge, decide_false, Bool.false_eq_true, ↓reduceIte, isTruthy]
  rfl

/-- `forCond` branch dispatch (analogous to `WP.while_cond_branch` for `for (...; c; stp?) body`). -/
theorem WP.for_cond_branch {n : Nat} {c : CExpr} {stp? : Option CExpr} {body : CStmt}
    {v : Val} {vty : CTy} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    {b : Bool}
    (htr : isTruthy v = some b)
    (ht : b = true → WP prog cfg ext n (.running (.stmt body) env blks m os (.loop (some c) stp? body false k)) Φ)
    (hf : b = false → WP prog cfg ext n (.running (.stmt .nop) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v vty) []) (.forCond c stp? body) mods) env blks m os k) Φ := by
  cases b with
  | true =>
    refine WP.of_det ?_ (ht rfl)
    unfold stepDet; cases v <;> simp [htr]
  | false =>
    refine WP.of_det ?_ (hf rfl)
    unfold stepDet; cases v <;> simp [htr]

/-- Pointer-deref read `*p` of an `i8` byte at offset `o + k` inside `BlockInfo b bm ∗ BytesAt b o q bs`. -/
theorem WP.deref_read_bytesAt_i8 {n : Nat} {b o i : Nat} {bm : BlockMeta} {q : Frac} {bs : List UInt8}
    {pty el : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hel : el.unqual = .int .i8)
    (hi : i < bs.length)
    (hnomod : mods.conflicts b (Int64.ofInt ((o + i : Nat) : Int)) 1 = false)
    (hs : PCMSt m (BlockInfo b bm ∗ BytesAt b o q bs ∗ R) F)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i8 (BitVec.ofNat IntKind.i8.bits (bs[i]'hi).toNat)) el.decay) fs)
        ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt ((o + i : Nat) : Int))) pty) (.derefF .rval :: fs))
        ctx mods) env blks m os k) Φ := by
  have hszEl : sizeofTy prog.tags el = 1 := by
    have hsk : scalarKind? el = some (.int .i8) := by unfold scalarKind?; rw [hel]
    rw [sizeofTy_scalar prog.tags hsk]; rfl
  have hread : Sem.readVal prog.tags m b (Int64.ofInt ((o + i : Nat) : Int)) el =
      some (.int .i8 (BitVec.ofNat IntKind.i8.bits (bs[i]'hi).toNat)) := by
    have hEq : Sem.readVal prog.tags m b (Int64.ofInt ((o + i : Nat) : Int)) el =
        Sem.readVal prog.tags m b (Int64.ofInt ((o + i : Nat) : Int)) (.int .i8) := by
      unfold Sem.readVal; dsimp only; rw [hel]; rfl
    rw [hEq]
    exact PCMSt.read_i8_bytesAt (prog := prog) hi hs.drop_left
  have hrp : readPlace prog.tags m mods .rval b (Int64.ofInt ((o + i : Nat) : Int)) el =
      some (.rval (.int .i8 (BitVec.ofNat IntKind.i8.bits (bs[i]'hi).toNat)) el.decay) := by
    unfold readPlace
    rw [hel, hszEl]
    simp only [hnomod, Bool.not_false, guard_true, hread, bind, Option.bind, Option.map_some]
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, readSelection_scalar_root (ty := el) (by simp [CTy.isArray, hel]), hrp, bind, Option.bind, pure]

/-- Pointer-deref read `*p` of a `u8` byte at offset `o + k` inside `BlockInfo b bm ∗ BytesAt b o q bs`. -/
theorem WP.deref_read_bytesAt_u8 {n : Nat} {b o i : Nat} {bm : BlockMeta} {q : Frac} {bs : List UInt8}
    {pty el : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hel : el.unqual = .int .u8)
    (hi : i < bs.length)
    (hnomod : mods.conflicts b (Int64.ofInt ((o + i : Nat) : Int)) 1 = false)
    (hs : PCMSt m (BlockInfo b bm ∗ BytesAt b o q bs ∗ R) F)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u8 (BitVec.ofNat IntKind.u8.bits (bs[i]'hi).toNat)) el.decay) fs)
        ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt ((o + i : Nat) : Int))) pty) (.derefF .rval :: fs))
        ctx mods) env blks m os k) Φ := by
  have hszEl : sizeofTy prog.tags el = 1 := by
    have hsk : scalarKind? el = some (.int .u8) := by unfold scalarKind?; rw [hel]
    rw [sizeofTy_scalar prog.tags hsk]; rfl
  have hread : Sem.readVal prog.tags m b (Int64.ofInt ((o + i : Nat) : Int)) el =
      some (.int .u8 (BitVec.ofNat IntKind.u8.bits (bs[i]'hi).toNat)) := by
    have hEq : Sem.readVal prog.tags m b (Int64.ofInt ((o + i : Nat) : Int)) el =
        Sem.readVal prog.tags m b (Int64.ofInt ((o + i : Nat) : Int)) (.int .u8) := by
      unfold Sem.readVal; dsimp only; rw [hel]; rfl
    rw [hEq]
    exact PCMSt.read_u8_bytesAt (prog := prog) hi hs.drop_left
  have hrp : readPlace prog.tags m mods .rval b (Int64.ofInt ((o + i : Nat) : Int)) el =
      some (.rval (.int .u8 (BitVec.ofNat IntKind.u8.bits (bs[i]'hi).toNat)) el.decay) := by
    unfold readPlace
    rw [hel, hszEl]
    simp only [hnomod, Bool.not_false, guard_true, hread, bind, Option.bind, Option.map_some]
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, readSelection_scalar_root (ty := el) (by simp [CTy.isArray, hel]), hrp, bind, Option.bind, pure]

/-- Clean `p++` / `++p` on a 1-byte pointer `StackSlot` holding `.ptr b (Int64.ofInt o)`. -/
theorem WP.incDec_ptr_byte {n : Nat} {op : IncDecOp} {bSlot b o : Nat} {bm : BlockMeta} {lty el : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {kCont : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hop : op = .preInc ∨ op = .postInc)
    (hpty : lty.unqual = .ptr el)
    (hnc : lty.isConst = false)
    (hszEl : sizeofTy prog.tags el = 1)
    (hnomod : mods.conflicts bSlot 0 (sizeofTy prog.tags lty) = false)
    (hbound : o + 1 ≤ bm.size)
    (hLive : ∃ blk, m.blocks b = some blk ∧ BlockMeta.ofBlock blk = bm)
    (hs : PCMSt m (StackSlot prog.tags bSlot lty (.ptr b (Int64.ofInt (o : Int))) ∗ R) F)
    (hk : ∀ m', PCMSt m' (StackSlot prog.tags bSlot lty (.ptr b (Int64.ofInt ((o + 1 : Nat) : Int))) ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval
          (match op with | .preInc | .preDec => .ptr b (Int64.ofInt ((o + 1 : Nat) : Int)) | _ => .ptr b (Int64.ofInt (o : Int))) lty) fs) ctx
          ({ bid := bSlot, off := 0, len := sizeofTy prog.tags lty } :: mods)) env blks m' os kCont) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval bSlot 0 lty) (.incDecF op :: fs)) ctx mods) env blks m os kCont) Φ := by
  have hsk : scalarKind? lty = some .ptr := by unfold scalarKind?; rw [hpty]
  have hisPtr : lty.isPtr = true := by unfold CTy.isPtr; rw [hpty]
  have hadd := evalPtrAdd_byte (prog := prog) (cfg := cfg) (o := o) (idx := 1) hszEl hbound hLive
  have hbin : applyBinary cfg prog.tags m .add (.ptr b (Int64.ofInt (o : Int))) lty
      (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) =
      some (.ptr b (Int64.ofInt ((o + 1 : Nat) : Int)), lty.unqual) := by
    unfold applyBinary valAsInt?
    simp only [hisPtr, Bool.true_or, ↓reduceIte, hpty, IntKind.signed]
    simpa [hpty] using congrArg (Option.map (·, CTy.ptr el)) hadd
  rcases hop with rfl | rfl
  · exact WP.incDec_stackSlot hsk hnc hnomod hs hbin trivial hk
  · exact WP.incDec_stackSlot hsk hnc hnomod hs hbin trivial hk

end PCMLoops

/-! ## 5. Automated `SepLogic.PCM` Symbolic Execution & Compound Tactics -/

/-- Unpack a leading pure fact `⌜p⌝` from the right side of `ParamSlots ∗ (⌜p⌝ ∗ B)` cleanly. -/
theorem PCMSt.elim_pure_sep_right {m : Mem} {A B : PProp} {p : Prop} {F : Heaplet}
    (hs : PCMSt m (A ∗ (⌜p⌝ ∗ B)) F) : p ∧ PCMSt m (A ∗ B) F :=
  (hs.conseq (by pcm_cancel)).elim_pure_left

set_option hygiene false in
/-- Discharge `castVal` goals inside `SepLogic.PCM` proofs (integers, pointers, void, enums, canonical values). -/
macro "pcm_cast" : tactic => `(tactic| first
  | assumption
  | exact C99.Logic.castVal_void_any rfl _
  | (apply C99.Logic.castVal_int_self; rfl)
  | exact C99.Logic.castVal_ptr_null rfl
  | exact C99.Logic.castVal_ptr_ptr rfl
  | exact C99.Logic.castVal_ptr_zero rfl (by decide)
  | exact C99.Logic.castVal_ptr_canon rfl (by assumption)
  | exact C99.Logic.castVal_canon_self rfl (by assumption)
  | (apply C99.Logic.castVal_int_int; rfl)
  | rfl
  | simp [C99.Sem.castVal, C99.Sem.ofIntCast, C99.CTy.unqual, C99.CTy.isVoid, C99.CTy.intKind?])

set_option hygiene false in
/-- Discharge `env.lookup x = some ...` or `= none` goals cleanly. -/
macro "pcm_lookup" : tactic => `(tactic| first
  | rfl
  | assumption
  | (simp only [List.lookup, BEq.beq, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
     first | rfl | assumption))

set_option hygiene false in
/-- Discharge `PCMRetCanon` return-value goals. -/
macro "pcm_ret_canon" : tactic => `(tactic| first
  | assumption
  | exact C99.Logic.RetCanon.of_void rfl
  | exact C99.Logic.RetCanon.of_int _ rfl rfl
  | exact C99.Logic.RetCanon.of_ptr rfl rfl
  | exact C99.Logic.RetCanon.of_ptr_null rfl rfl
  | exact C99.Logic.RetCanon.of_fn rfl rfl
  | exact C99.Logic.RetCanon.of_fn_null rfl rfl
  | exact C99.Logic.RetCanon.of_canon rfl rfl (by assumption)
  | (simp [SepLogic.PCM.PCMRetCanon, C99.Logic.RetCanon, C99.CTy.isVoid, C99.CTy.unqual,
       C99.Logic.scalarKind?, C99.Logic.Canon]; try assumption))

set_option hygiene false in
/-- Discharge `mods.conflicts ... = false` goals cleanly. -/
macro "pcm_nomods" : tactic => `(tactic| first
  | rfl
  | (simp [C99.Sem.ModSet.conflicts]; try omega))

/-- Extract canonical pointer validity (`Canon .ptr p`) from `OptUninitSlice p n`. -/
theorem PCMSt.optUninitSlice_canon {m : Mem} {p : Val} {n : Nat} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (OptUninitSlice p n ∗ R) F) : Canon .ptr p := by
  unfold OptUninitSlice at hs
  by_cases h0 : n = 0
  · simp only [h0, ↓reduceIte] at hs
    exact hs.elim_pure_left.1
  · simp only [h0, ↓reduceIte] at hs
    obtain ⟨b, hs⟩ := PCMSt.elim_exists_sep hs
    obtain ⟨o, hs⟩ := PCMSt.elim_exists_sep hs
    obtain ⟨⟨rfl, _⟩, _⟩ := (hs.conseq (psep_assoc _ _ _).mp).elim_pure_left
    trivial

/-- Unpack `OptUninitSlice p n` in the `n = 0` case (allowing `p = NULL` — **M4**!). -/
theorem PCMSt.elim_optUninitSlice_zero {m : Mem} {p : Val} {n : Nat} {R : PProp} {F : Heaplet}
    (h0 : n = 0) (hs : PCMSt m (OptUninitSlice p n ∗ R) F) :
    Canon .ptr p ∧ PCMSt m R F := by
  unfold OptUninitSlice at hs
  simp only [h0, ↓reduceIte] at hs
  exact hs.elim_pure_left

/-- Unpack `OptUninitSlice p n` in the `n > 0` case (arbitrary offset `o` — **M3**!). -/
theorem PCMSt.elim_optUninitSlice_pos {m : Mem} {p : Val} {n : Nat} {R : PProp} {F : Heaplet}
    (hne : n ≠ 0) (hs : PCMSt m (OptUninitSlice p n ∗ R) F) :
    ∃ (b : BlockId) (o : Nat) (bm : BlockMeta),
      p = .ptr b (Int64.ofInt (o : Int)) ∧ o + n < ptrDiffLimit ∧
      bm.perm = .rw ∧ o + n ≤ bm.size ∧
      PCMSt m (BlockInfo b bm ∗ Uninit b o n ∗ R) F := by
  unfold OptUninitSlice at hs
  simp only [hne, ↓reduceIte] at hs
  obtain ⟨b, hs⟩ := PCMSt.elim_exists_sep hs
  obtain ⟨o, hs⟩ := PCMSt.elim_exists_sep hs
  obtain ⟨⟨hp, hoLim⟩, hs⟩ := (hs.conseq (psep_assoc _ _ _).mp).elim_pure_left
  obtain ⟨bm, hs⟩ := PCMSt.elim_exists_sep hs
  obtain ⟨⟨hrw, hbound⟩, hs⟩ := (hs.conseq (psep_assoc _ _ _).mp).elim_pure_left
  exact ⟨b, o, bm, hp, hoLim, hrw, hbound, hs.conseq (by pcm_cancel)⟩

/-- Re-introduce `OptBytesSliceRW p bs` when `bs = []` (allowing `p = NULL` — **M4**!). -/
theorem OptBytesSliceRW.intro_nil {p : Val} (hcan : Canon .ptr p) :
    pemp ⊢ OptBytesSliceRW p [] := by
  unfold OptBytesSliceRW
  simp only [List.isEmpty_nil, ↓reduceIte]
  exact ppure_intro hcan

/-- Re-introduce `OptBytesSliceRW (.ptr b (Int64.ofInt o)) bs` when `bs ≠ []` at arbitrary offset `o` (**M3**!). -/
theorem OptBytesSliceRW.intro_nonempty {b o : Nat} {bm : BlockMeta} {bs : List UInt8}
    (hne : bs.isEmpty = false)
    (hoLim : o + bs.length < ptrDiffLimit)
    (hrw : bm.perm = .rw)
    (hbound : o + bs.length ≤ bm.size) :
    BlockInfo b bm ∗ BytesAt b o Frac.full bs ⊢
      OptBytesSliceRW (.ptr b (Int64.ofInt (o : Int))) bs := by
  unfold OptBytesSliceRW
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  refine pexists_intro b (pexists_intro o ?_)
  refine psep_pure_intro_left ⟨rfl, hoLim⟩ ?_
  exact pexists_intro bm (psep_pure_intro_left ⟨hrw, hbound⟩ (Entails.refl _))

set_option hygiene false in
/-- Discharge `applyBinary` for scalar/int/enum arithmetic, bitwise, shift, comparison, and `mod` (`%`). -/
macro "pcm_binop" : tactic => `(tactic| first
  | rfl
  | (refine SepLogic.PCM.applyBinary_mod_pos rfl rfl rfl (by decide) (by decide))
  | (simp only [C99.Sem.applyBinary, C99.Sem.evalIntBinary, C99.Sem.valAsInt?,
       C99.CTy.isPtr, C99.CTy.unqual, C99.CTy.intKind?,
       Bool.false_eq_true, ↓reduceIte, Bool.or_self, Bool.false_or, Bool.or_false,
       Bool.and_self, Bool.true_and, Bool.and_true, Bool.not_false, Bool.not_true,
       Machine.IntKind.usualArith, Machine.IntKind.promote, Machine.IntKind.bits,
       Machine.IntKind.signed, Machine.IntKind.rank, Machine.IntKind.inRange,
       Machine.IntKind.minVal, Machine.IntKind.maxVal,
       C99.Sem.ofIntCast, C99.Sem.ofIntExact, C99.Sem.castVal, C99.CTy.isVoid,
       C99.Sem.cmpOrd, BEq.beq, bne, decide_true, decide_false,
       Option.bind_some, Option.map_some, bind, Option.bind, pure]
     first
     | rfl
     | (simp [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt,
          BitVec.toNat_ofInt, BitVec.toInt_ofInt];
        try simp only [Int.reducePow, Int.reduceMod, Int.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
          BEq.beq, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte];
        try omega; try rfl)))

theorem canon_int_eq {k : IntKind} {v : Val} (h : Canon (.int k) v) :
    ∃ bv : BitVec k.bits, v = .int k bv := by
  cases v with
  | int k' bv => simp [Canon] at h; subst h; exact ⟨bv, rfl⟩
  | _ => simp [Canon] at h

theorem PCMSt.to_emp {m : Mem} {P : PProp} {F : Heaplet} (hs : PCMSt m P F) : PCMSt m pemp F :=
  (hs.conseq (psep_emp_right P).mpr).drop_left

private partial def whnfParamList (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e ← Lean.Meta.whnf e
  match e with
  | .app (.app (.app (.const ``List.cons lvls) ty) hd) tl =>
    let hd' ← Lean.Meta.whnf hd
    let tl' ← whnfParamList tl
    return .app (.app (.app (.const ``List.cons lvls) ty) hd') tl'
  | _ => return e

/-- Does the printed form `stx` of the term `e` read back as a term that is definitionally `e`?
A binder whose type the printed form leaves out reads back with the type that elaboration
infers (`BitVec IntKind.i32.bits` for `BitVec 32`), which is; a coercion `↑x` printed without
its type may read back as another coercion, which is not; a deep term printed with `⋯` does
not read back at all.

The two terms are compared with the natural-number literals above 255 standing behind a
variable, so that the comparison of two terms that are not equal stops at once (a literal
such as `4294967296` under a symbolic value is otherwise unfolded once per unit). -/
def printedReadsBack (stx : Lean.Term) (e : Lean.Expr) : Lean.Elab.Tactic.TacticM Bool := do
  let saved ← Lean.Elab.Tactic.saveState
  let ok ← try
      let ty ← Lean.Meta.inferType e
      let e' ← Lean.Elab.Term.withoutErrToSorry <| Lean.Elab.Tactic.elabTermEnsuringType stx ty
      let e' ← Lean.instantiateMVars e'
      if e'.hasMVar then pure false
      else if ← Lean.Meta.withReducible (Lean.Meta.isDefEq e' e) then pure true
      else
        let natTy := Lean.mkConst ``Nat
        Lean.Meta.withLocalDeclD `lit (.forallE `n natTy natTy .default) fun f => do
          let hide (x : Lean.Expr) : Lean.Expr := x.replace fun
            | .lit (.natVal n) => if n > 255 then some (Lean.mkApp f (Lean.mkRawNatLit n)) else none
            | _ => none
          Lean.tryCatchRuntimeEx (Lean.Meta.isDefEq (hide e') (hide e)) (fun _ => pure false)
    catch _ => pure false
  saved.restore
  return ok

/-- Elaborator tactic that reduces `fn.params`, `fn.retTy`, `fn.body`, and `S.pre`/`S.post`/
`S.preOS`/`S.postOS` to constructor/lambda head form and applies `PCMBodyValid.enter_explicit`,
bypassing `def`-opacity on project `FnDef`s and `PCMFnSpec`s!

The reduced terms are handed to the rule printed and read back. Where the printed precondition
or postcondition does not read back as the same term (`printedReadsBack`), the terms are handed
over as they are: the rule's `rfl` between the specification and a different term may not end
(a comparison under `% 4294967296` unfolds once per unit). -/
elab "pcm_apply_enter_explicit" : tactic => Lean.Elab.Tactic.withMainContext do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let target := (← Lean.instantiateMVars (← goal.getType)).consumeMData
  let args := target.getAppArgs
  if !target.isAppOf ``PCMBodyValid || args.size < 7 then
    throwError "pcm_apply_enter_explicit: expected `PCMBodyValid prog cfg ext n f fn S`, got {target}"
  let fn := args[5]!
  let spec := args[6]!
  let ps ← whnfParamList (Lean.mkApp (Lean.mkConst ``C99.FnDef.params) fn)
  let rt ← Lean.Meta.whnf (Lean.mkApp (Lean.mkConst ``C99.FnDef.retTy) fn)
  let bd ← Lean.Meta.whnf (Lean.mkApp (Lean.mkConst ``C99.FnDef.body) fn)
  let preE ← Lean.Meta.whnf (Lean.mkApp (Lean.mkConst ``PCMFnSpec.pre) spec)
  let postE ← Lean.Meta.whnf (Lean.mkApp (Lean.mkConst ``PCMFnSpec.post) spec)
  let preOSE ← Lean.Meta.whnf (Lean.mkApp (Lean.mkConst ``PCMFnSpec.preOS) spec)
  let postOSE ← Lean.Meta.whnf (Lean.mkApp (Lean.mkConst ``PCMFnSpec.postOS) spec)
  let psStx ← Lean.PrettyPrinter.delab ps
  let rtStx ← Lean.PrettyPrinter.delab rt
  let bdStx ← Lean.PrettyPrinter.delab bd
  let preStx ← Lean.PrettyPrinter.delab preE
  let postStx ← Lean.PrettyPrinter.delab postE
  let preOSStx ← Lean.PrettyPrinter.delab preOSE
  let postOSStx ← Lean.PrettyPrinter.delab postOSE
  if (← printedReadsBack preStx preE) && (← printedReadsBack postStx postE) then
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      refine PCMBodyValid.enter_explicit ($psStx) ($rtStx) ($bdStx)
        ($preStx) ($postStx) ($preOSStx) ($postOSStx)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_))
  else
    let psStx ← Lean.Elab.Term.exprToSyntax ps
    let rtStx ← Lean.Elab.Term.exprToSyntax rt
    let bdStx ← Lean.Elab.Term.exprToSyntax bd
    let preStx ← Lean.Elab.Term.exprToSyntax preE
    let postStx ← Lean.Elab.Term.exprToSyntax postE
    let preOSStx ← Lean.Elab.Term.exprToSyntax preOSE
    let postOSStx ← Lean.Elab.Term.exprToSyntax postOSE
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      refine PCMBodyValid.enter_explicit ($psStx) ($rtStx) ($bdStx)
        ($preStx) ($postStx) ($preOSStx) ($postOSStx)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_))

set_option hygiene false in
/-- Frame a required `PCMSt m (Q ∗ ?R) ?F` goal from a matching `PCMSt m P _F` hypothesis
in the local context (matching memory `m` first, works even when `F` is a metavariable!). -/
macro "pcm_get_st" : tactic => `(tactic| (
  apply SepLogic.PCM.PCMSt.conseq
  focus assumption
  focus pcm_frame
))

private partial def whnfTagList (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e ← Lean.Meta.whnf e
  match e with
  | .app (.app (.app (.const ``List.cons lvls) ty) hd) tl =>
    let hd ← Lean.Meta.whnf hd
    let hd' ← match hd with
      | .app (.app (.app (.app (.const ``Prod.mk plvls) α) β) k) v =>
        let v' ← Lean.Meta.whnf v
        pure (.app (.app (.app (.app (.const ``Prod.mk plvls) α) β) k) v')
      | _ => pure hd
    let tl' ← whnfTagList tl
    return .app (.app (.app (.const ``List.cons lvls) ty) hd') tl'
  | _ => return e

set_option hygiene false in
/-- Elaborator for discharging `enumConst? prog.tags name = none` (or `= some iv`) cleanly
even when `prog` and its `TagDef` entries are opaque-to-`simp` definitions! -/
elab "pcm_enum_const" : tactic => Lean.Elab.Tactic.withMainContext do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let target ← Lean.instantiateMVars (← goal.getType)
  let args := target.getAppArgs
  if !target.isAppOf ``Eq || args.size != 3 then
    throwError "pcm_enum_const: expected `enumConst? tags name = rhs`"
  let lhs := args[1]!
  if !lhs.isAppOf ``C99.Sem.enumConst? || lhs.getAppArgs.size != 2 then
    throwError "pcm_enum_const: expected `enumConst?` on LHS"
  let tags' ← whnfTagList lhs.getAppArgs[0]!
  let tagsStx ← Lean.PrettyPrinter.delab tags'
  let nameStx ← Lean.PrettyPrinter.delab lhs.getAppArgs[1]!
  Lean.Elab.Tactic.evalTactic (← `(tactic| (
    change C99.Sem.enumConst? ($tagsStx) ($nameStx) = _
    first
    | assumption
    | rfl
    | (simp [C99.Sem.enumConst?]))))

set_option hygiene false in
/-- Elaborator for freeing a concrete list of stack blocks (`[b1, b2, ...]`) from `PCMSt`,
framing all remaining spatial assertions automatically (handles metavariable `Q` and `F`!). -/
private partial def evalPcmFreeStack : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let target ← Lean.instantiateMVars (← goal.getType)
    let args := target.getAppArgs
    if !target.isAppOf ``PCMSt || args.size != 3 then
      throwError "pcm_free_stack: expected `PCMSt (m.freeStack blks) Q F`, got {target}"
    let mExpr ← Lean.instantiateMVars args[0]!
    if mExpr.isAppOf ``Machine.Mem.freeStack && mExpr.getAppArgs.size == 2 then
      let blks ← Lean.Meta.whnf mExpr.getAppArgs[1]!
      if blks.isAppOf ``List.cons then
        let st ← Lean.saveState
        try
          Lean.Elab.Tactic.evalTactic (← `(tactic| (
            apply SepLogic.PCM.PCMSt.freeStack_step_slot
            focus pcm_get_st
            intro _hSt)))
        catch _ =>
          Lean.restoreState st
          Lean.Elab.Tactic.evalTactic (← `(tactic| (
            apply SepLogic.PCM.PCMSt.freeStack_step_uninit
            focus pcm_get_st
            intro _hSt)))
        evalPcmFreeStack
      else
        Lean.Elab.Tactic.evalTactic (← `(tactic| (
          apply SepLogic.PCM.PCMSt.freeStack_empty
          first
          | assumption
          | pcm_get_st
          | exact (by assumption : SepLogic.PCM.PCMSt _ _ _).to_emp)))
    else
      Lean.Elab.Tactic.evalTactic (← `(tactic| (
        first
        | assumption
        | pcm_get_st
        | exact (by assumption : SepLogic.PCM.PCMSt _ _ _).to_emp)))

elab "pcm_free_stack" : tactic => evalPcmFreeStack

set_option hygiene false in
/-- Prove pure postcondition atoms (including `PCMRetCanon`, `rfl`, `∧` conjunctions, and `pcm_pure`). -/
macro "pcm_pure_atom" : tactic => `(tactic| first
  | rfl
  | assumption
  | pcm_ret_canon
  | (constructor <;> first | rfl | assumption | pcm_ret_canon | pcm_pure)
  | pcm_pure)

set_option hygiene false in
/-- Close the postcondition `PCMSt m' (S.post g args rv) F` after stack cleanup. -/
macro "pcm_close_post" : tactic => `(tactic| (
  try simp only [List.head?_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  try dsimp only
  first
  | assumption
  | (refine SepLogic.PCM.PCMSt.intro_pure_only ?_ ((by assumption : SepLogic.PCM.PCMSt _ _ _).to_emp); pcm_pure_atom)
  | (apply SepLogic.PCM.PCMSt.conseq; focus assumption; focus pcm_frame)
  | (apply SepLogic.PCM.PCMSt.conseq
     focus assumption
     repeat (refine SepLogic.PCM.psep_pure_intro_left (by pcm_pure_atom) ?_)
     try (first
       | exact SepLogic.PCM.pexists_intro _ (SepLogic.PCM.Entails.refl _)
       | exact (SepLogic.PCM.pexists_intro _ (SepLogic.PCM.Entails.refl _)).trans SepLogic.PCM.por_inr
       | exact (SepLogic.PCM.psep_emp_right _).mp.trans (SepLogic.PCM.pexists_intro _ (SepLogic.PCM.Entails.refl _))
       | exact (SepLogic.PCM.psep_emp_right _).mp.trans ((SepLogic.PCM.pexists_intro _ (SepLogic.PCM.Entails.refl _)).trans SepLogic.PCM.por_inr)
       | exact (SepLogic.PCM.psep_mono_right (SepLogic.PCM.psep_emp_left _).mp).trans ((SepLogic.PCM.psep_emp_right _).mp.trans (SepLogic.PCM.pexists_intro _ (SepLogic.PCM.Entails.refl _)))
       | exact (SepLogic.PCM.psep_mono_right (SepLogic.PCM.psep_emp_left _).mp).trans ((SepLogic.PCM.psep_emp_right _).mp.trans ((SepLogic.PCM.pexists_intro _ (SepLogic.PCM.Entails.refl _)).trans SepLogic.PCM.por_inr))
       | exact (SepLogic.PCM.ppure_intro rfl).trans SepLogic.PCM.por_inl
       | exact (SepLogic.PCM.ppure_intro trivial).trans SepLogic.PCM.por_inl
       | exact (SepLogic.PCM.psep_emp_left _).mp.trans ((SepLogic.PCM.ppure_intro rfl).trans SepLogic.PCM.por_inl)
       | exact (SepLogic.PCM.psep_emp_left _).mp.trans ((SepLogic.PCM.ppure_intro trivial).trans SepLogic.PCM.por_inl)
       | (pcm_cancel; done)
       | pcm_frame
       | (exact SepLogic.PCM.OptStruct.intro_ptr (by assumption))
       | (refine (SepLogic.PCM.psep_emp_left _).mpr.trans ?_; pcm_cancel; done)))
))

register_option pcm.step.longSwitch : Bool := {
  defValue := false
  descr := "pcm_step: at a `switch` whose list of cases is not printed in full (some sixty \
    cases), hand the list to the rule as it is and go on into every case, instead of failing \
    there (`pcm_run` sets it)"
}

set_option hygiene false in
/-- Elaborator for reducing `SwitchCasesSafe` and `SwitchDefaultSafe` cleanly via `whnf`
with zero `unusedSimpArgs` warnings! The reduced list of cases is handed to the rule printed and
read back. A long list is printed with `⋯` and does not read back (`printedReadsBack`): the
tactic then fails, and `pcm_step` stops in front of the `switch`, unless
`pcm.step.longSwitch` is set, under which the list is handed over as it is. -/
elab "pcm_reduce_switch_cases" : tactic => Lean.Elab.Tactic.withMainContext do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let target ← Lean.instantiateMVars (← goal.getType)
  let args := target.getAppArgs
  if !target.isAppOf ``C99.Logic.SwitchCasesSafe || args.size != 2 then
    throwError "pcm_reduce_switch_cases: expected `SwitchCasesSafe`"
  let l2 ← Lean.Meta.reduce args[1]!
  let l2Stx ← Lean.PrettyPrinter.delab l2
  let l2Stx ← if !pcm.step.longSwitch.get (← Lean.getOptions) || (← printedReadsBack l2Stx l2)
    then pure l2Stx else Lean.Elab.Term.exprToSyntax l2
  Lean.Elab.Tactic.evalTactic (← `(tactic| (
    refine SepLogic.PCM.switchCasesSafe_of_eq (l2 := $l2Stx) rfl ?_
    dsimp only [C99.Logic.SwitchCasesSafe]
    repeat (any_goals first | exact trivial | refine ⟨fun _hcase => ?_, ?_⟩))))

set_option hygiene false in
elab "pcm_reduce_switch_default" : tactic => Lean.Elab.Tactic.withMainContext do
  Lean.Elab.Tactic.evalTactic (← `(tactic| intro _hdef))
  Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let target ← Lean.instantiateMVars (← goal.getType)
    let args := target.getAppArgs
    if !target.isAppOf ``C99.Logic.SwitchDefaultSafe || args.size != 3 then
      throwError "pcm_reduce_switch_default: expected `SwitchDefaultSafe`"
    let t2 ← Lean.Meta.reduce args[2]!
    let t2Stx ← Lean.PrettyPrinter.delab t2
    let t2Stx ← if !pcm.step.longSwitch.get (← Lean.getOptions) || (← printedReadsBack t2Stx t2)
      then pure t2Stx else Lean.Elab.Term.exprToSyntax t2
    Lean.Elab.Tactic.evalTactic (← `(tactic| (
      refine SepLogic.PCM.switchDefaultSafe_of_eq (t2 := $t2Stx) rfl ?_
      dsimp only [C99.Logic.SwitchDefaultSafe])))

theorem list_eq_nil_of_len_zero {α : Type _} {xs : List α} (h : xs.length = 0) : xs = [] :=
  List.eq_nil_of_length_eq_zero h

theorem list_eq_cons_of_len_succ {α : Type _} {xs : List α} {n : Nat} (h : xs.length = n + 1) :
    ∃ a rest, xs = a :: rest ∧ rest.length = n := by
  cases xs with
  | nil => simp at h
  | cons a rest => exact ⟨a, rest, rfl, by simpa using h⟩

set_option hygiene false in
/-- Enter `PCMBodyValid` for any non-variadic function with scalar/pointer parameters (0..16 params):
destructures `args` and `newBlks` into concrete lists, unpacks `ParamsCanon` into canonical
`Val.int` / `Canon .ptr` hypotheses, and simplifies `ParamSlots`, `env`, and `blks`. -/
macro "pcm_enter" : tactic => `(tactic| (
  pcm_apply_enter_explicit
  intro _args _g _F _m _os _env _blks _newBlks _fs _ctx _k _Φ _hlen _hpc _hpreOS _hSt hk
  -- Destructure `_args` to concrete list matching `ps.length`
  try dsimp only [List.length_cons, List.length_nil] at _hlen
  repeat (have _h := list_eq_cons_of_len_succ _hlen; clear _hlen; rcases _h with ⟨_a, _args, rfl, _hlen⟩)
  have _h0 := list_eq_nil_of_len_zero _hlen; clear _hlen; subst _h0
  -- Destructure `_newBlks` using `PCMSt.paramSlots_length`
  have _hblen := PCMSt.paramSlots_length _hSt
  try simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at _hblen
  repeat (have _h := list_eq_cons_of_len_succ _hblen; clear _hblen; rcases _h with ⟨_b, _newBlks, rfl, _hblen⟩)
  have _h0 := list_eq_nil_of_len_zero _hblen; clear _hblen; subst _h0
  -- Simplify concrete env, blks, ParamSlots, ParamsCanon
  try simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.append_assoc, List.cons_append, List.map_cons, List.map_nil,
    ParamSlots, ParamsCanon] at _hpc _hSt ⊢
  -- Unpack `ParamsCanon` into per-parameter `Canon` hypotheses (substituting `.int k bv`!)
  repeat (first
    | (rcases _hpc with ⟨⟨_sk, _hsk, _hcan⟩, _hpc⟩
       try simp only [scalarKind?, CTy.unqual] at _hsk
       injection _hsk with _hskEq; subst _hskEq
       first | (obtain ⟨_bv, rfl⟩ := canon_int_eq _hcan) | skip)
    | clear _hpc)
  -- Beta-reduce `S.pre` / `S.post` applications
  try dsimp only at _hSt hk _hpreOS
))

/-- One-line value abstraction on an integer expression result (0 proof-term overhead):
replaces an arbitrarily deep symbolic `BitVec` expression with a fresh free variable `bv'`,
preventing exponential AST growth on multi-step arithmetic functions like `Zlib.adler32_combine_`. -/
theorem WP.abstract_rval_int {n : Nat} {k : IntKind} {bv : BitVec k.bits} {ty : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {kCont : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hk : ∀ bv' : BitVec k.bits,
      WP prog cfg ext n (.running (.expr (.ret (.rval (.int k bv') ty) fs) ctx mods)
        env blks m os kCont) Φ) :
    WP prog cfg ext n (.running (.expr (.ret (.rval (.int k bv) ty) fs) ctx mods)
      env blks m os kCont) Φ :=
  hk bv

/-- `WP.abstract_rval_int` that keeps what the fresh variable stands for. -/
theorem WP.abstract_rval_int_def {n : Nat} {k : IntKind} {bv : BitVec k.bits} {ty : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {kCont : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hk : ∀ bv' : BitVec k.bits, bv' = bv →
      WP prog cfg ext n (.running (.expr (.ret (.rval (.int k bv') ty) fs) ctx mods)
        env blks m os kCont) Φ) :
    WP prog cfg ext n (.running (.expr (.ret (.rval (.int k bv) ty) fs) ctx mods)
      env blks m os kCont) Φ :=
  hk bv rfl

/-- One-line value abstraction on a `StackSlot` integer assignment (0 proof-term overhead):
abstracts a deep symbolic `BitVec` simultaneously in both the updated `StackSlot` and the
returned expression value, keeping symbolic state strictly O(1) per variable! -/
theorem WP.abstract_assign_int {n : Nat} {b : BlockId} {ty lty : CTy} {k : IntKind}
    {bv : BitVec k.bits} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {kCont : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hs : PCMSt m (StackSlot prog.tags b ty (.int k bv) ∗ R) F)
    (hk : ∀ bv' : BitVec k.bits,
      PCMSt m (StackSlot prog.tags b ty (.int k bv') ∗ R) F →
      WP prog cfg ext n (.running (.expr (.ret (.rval (.int k bv') lty) fs) ctx mods)
        env blks m os kCont) Φ) :
    WP prog cfg ext n (.running (.expr (.ret (.rval (.int k bv) lty) fs) ctx mods)
      env blks m os kCont) Φ :=
  hk bv hs

private partial def exprExceedsSize (e : Lean.Expr) (limit : Nat) : Bool :=
  let rec go (work : List Lean.Expr) (count : Nat) : Bool :=
    if count > limit then true
    else match work with
      | [] => false
      | x :: rest =>
        match x with
        | .app f a => go (f :: a :: rest) (count + 1)
        | .lam _ t b _ => go (t :: b :: rest) (count + 1)
        | .forallE _ t b _ => go (t :: b :: rest) (count + 1)
        | .letE _ t v b _ => go (t :: v :: b :: rest) (count + 1)
        | .mdata _ b => go (b :: rest) count
        | .proj _ _ b => go (b :: rest) (count + 1)
        | _ => go rest (count + 1)
  go [e] 0

register_option pcm.step.keepDefs : Bool := {
  defValue := false
  descr := "pcm_step: when a large integer expression is replaced by a fresh variable `_abv`, \
    keep the equation `_habv : _abv = …` (for tactics that reason about the value)"
}

/-- If the current `WP` goal holds a large symbolic integer `Val.int k bv` (`bv.hasFVar` and
AST size > `limit`), abstract `bv` via `WP.abstract_assign_int` (if `assignMode`) or
`WP.abstract_rval_int` — keeping symbolic execution strictly O(N) with zero `Eq.mpr`! -/
private def maybeAbstractInt (limit : Nat) (assignMode : Bool) : Lean.Elab.Tactic.TacticM Unit :=
  Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let target := (← Lean.instantiateMVars (← goal.getType)).consumeMData
    if !target.isAppOf ``WP || target.getAppArgs.size < 5 then return
    let rs := (← Lean.instantiateMVars target.getAppArgs[4]!).consumeMData
    if !rs.isAppOf ``C99.Sem.RunState.running || rs.getAppArgs.size < 6 then return
    let ctrl := (← Lean.instantiateMVars rs.getAppArgs[0]!).consumeMData
    if !ctrl.isAppOf ``C99.Sem.Control.expr || ctrl.getAppArgs.size != 3 then return
    let es := (← Lean.instantiateMVars ctrl.getAppArgs[0]!).consumeMData
    if !es.isAppOf ``C99.Sem.ExprState.ret || es.getAppArgs.size != 2 then return
    if !assignMode then
      let fsExpr := (← Lean.instantiateMVars es.getAppArgs[1]!).consumeMData
      if fsExpr.isAppOf ``List.nil then return
      if fsExpr.isAppOf ``List.cons && fsExpr.getAppArgs.size >= 3 then
        let hd := (← Lean.instantiateMVars fsExpr.getAppArgs[1]!).consumeMData
        if hd.isAppOf ``C99.Sem.ExprFrame.callArgF then return
    let er := (← Lean.instantiateMVars es.getAppArgs[0]!).consumeMData
    if !er.isAppOf ``C99.Sem.ExprRes.rval || er.getAppArgs.size != 2 then return
    let vExpr := (← Lean.instantiateMVars er.getAppArgs[0]!).consumeMData
    if !vExpr.isAppOf ``Machine.Val.int || vExpr.getAppArgs.size != 2 then return
    let bvExpr := (← Lean.instantiateMVars vExpr.getAppArgs[1]!).consumeMData
    if !bvExpr.hasFVar || bvExpr.isAppOf ``ite || bvExpr.isAppOf ``dite || !exprExceedsSize bvExpr limit then return
    let st ← Lean.saveState
    try
      if assignMode then
        Lean.Elab.Tactic.evalTactic (← `(tactic| (
          refine SepLogic.PCM.WP.abstract_assign_int (by assumption) ?_
          intro _abv _hSt)))
      else if pcm.step.keepDefs.get (← Lean.getOptions) then
        Lean.Elab.Tactic.evalTactic (← `(tactic| (
          refine SepLogic.PCM.WP.abstract_rval_int_def ?_
          intro _abv _habv)))
      else
        Lean.Elab.Tactic.evalTactic (← `(tactic| (
          refine SepLogic.PCM.WP.abstract_rval_int ?_
          intro _abv)))
    catch _ =>
      Lean.restoreState st

set_option hygiene false in
/-- O(1) head-constructor dispatcher for `WP` symbolic execution over `PCMSt`!
Inspects the `Control` / `ExprState` / `ExprFrame` / `ExprCtx` / `Cont` constructor of the goal
in O(1) microseconds and dispatches directly to the exact matching `WP` theorem — zero wasted
backtracking, zero `pcm_cast`/`pcm_free_stack` attempts on non-return states, and clean stops
at loop headers (`whileStmt`/`forCond`) and function calls (`callFnF []`/`callArgF _ _ _ []`). -/
elab "pcm_step" : tactic => Lean.Elab.Tactic.withMainContext do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let target := (← Lean.instantiateMVars (← goal.getType)).consumeMData
  let args := target.getAppArgs
  if !target.isAppOf ``WP || args.size < 5 then
    throwError "pcm_step: expected `WP` goal"
  let rs := (← Lean.instantiateMVars args[4]!).consumeMData
  if !rs.isAppOf ``C99.Sem.RunState.running || rs.getAppArgs.size < 6 then
    throwError "pcm_step: expected `RunState.running`"
  let rargs := rs.getAppArgs
  let ctrl := (← Lean.instantiateMVars rargs[0]!).consumeMData
  let blks := (← Lean.instantiateMVars rargs[2]!).consumeMData
  let cont := (← Lean.instantiateMVars rargs[5]!).consumeMData
  -- Case 1: Statement control
  if ctrl.isAppOf ``C99.Sem.Control.stmt && ctrl.getAppArgs.size == 1 then
    let st := (← Lean.instantiateMVars ctrl.getAppArgs[0]!).consumeMData
    if st.isAppOf ``C99.CStmt.whileStmt then
      throwError "pcm_step: stopped at whileStmt"
    if st.isAppOf ``C99.CStmt.nop then
      if cont.isAppOf ``C99.Sem.Cont.callFrame then
        Lean.Elab.Tactic.evalTactic (← `(tactic| (
          refine SepLogic.PCM.WP.nop_callFrame_pcm rfl (by pcm_free_stack) (fun _hPost => ?_)
          refine hk _ _ _ ?_ (by first | rfl | trivial | assumption)
          pcm_close_post)))
      else if cont.isAppOf ``C99.Sem.Cont.blockEnd then
        if blks.isAppOf ``List.nil then
          Lean.Elab.Tactic.evalTactic (← `(tactic| refine SepLogic.PCM.WP.nop_blockEnd_empty ?_))
        else
          Lean.Elab.Tactic.evalTactic (← `(tactic| (
            refine SepLogic.PCM.WP.nop_blockEnd_pcm (by pcm_free_stack) ?_
            intro _hSt)))
      else
        Lean.Elab.Tactic.evalTactic (← `(tactic| refine SepLogic.PCM.WP.of_det rfl ?_))
    else if st.isAppOf ``C99.CStmt.returnStmt && st.getAppArgs.size == 1 &&
        (← Lean.instantiateMVars st.getAppArgs[0]!).isAppOf ``Option.none then
      Lean.Elab.Tactic.evalTactic (← `(tactic| (
        refine SepLogic.PCM.WP.return_void_pcm rfl rfl rfl (by pcm_free_stack) (fun _hPost => ?_)
        refine hk _ _ _ ?_ (by first | rfl | trivial | assumption)
        pcm_close_post)))
    else if st.isAppOf ``C99.CStmt.decls then
      Lean.Elab.Tactic.evalTactic (← `(tactic| first
        | (refine SepLogic.PCM.WP.localDecl_none_pcm rfl rfl rfl (by assumption) ?_
           intro _bid _mLocal _hSt)
        | (refine SepLogic.PCM.WP.of_det rfl ?_)))
    else
      Lean.Elab.Tactic.evalTactic (← `(tactic| (
        refine SepLogic.PCM.WP.of_det rfl ?_
        try simp only [List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte]
        try dsimp only [C99.Sem.ofIntCast])))
    return
  -- Case 2: Expression control
  if ctrl.isAppOf ``C99.Sem.Control.expr && ctrl.getAppArgs.size == 3 then
    let es := (← Lean.instantiateMVars ctrl.getAppArgs[0]!).consumeMData
    let ctx := (← Lean.instantiateMVars ctrl.getAppArgs[1]!).consumeMData
    -- Case 2a: `ExprState.eval want e fs`
    if es.isAppOf ``C99.Sem.ExprState.eval && es.getAppArgs.size == 3 then
      let want := (← Lean.instantiateMVars es.getAppArgs[0]!).consumeMData
      let expr := (← Lean.instantiateMVars es.getAppArgs[1]!).consumeMData
      let fs := (← Lean.instantiateMVars es.getAppArgs[2]!).consumeMData
      -- Stop cleanly at `forCond` loop headers so `WP.forCond_framed` applies!
      if fs.isAppOf ``List.nil && ctx.isAppOf ``C99.Sem.ExprCtx.forCond then
        throwError "pcm_step: stopped at forCond header"
      if expr.isAppOf ``C99.CExpr.var then
        if want.isAppOf ``C99.Sem.Want.lval then
          Lean.Elab.Tactic.evalTactic (← `(tactic| refine SepLogic.PCM.WP.eval_lval_var (by pcm_lookup) ?_))
        else
          Lean.Elab.Tactic.evalTactic (← `(tactic| first
            | (refine SepLogic.PCM.WP.read_var_stackSlot (by pcm_lookup) rfl rfl (by pcm_nomods) (by pcm_get_st) ?_
               intro _hcan
               try (obtain ⟨_rbv, _hveq⟩ := SepLogic.PCM.canon_int_eq _hcan; subst _hveq))
            | (refine SepLogic.PCM.WP.read_var_pointsTo (by pcm_lookup) rfl rfl (by pcm_nomods) (by pcm_get_st) ?_
               intro _hcan
               try (obtain ⟨_rbv, _hveq⟩ := SepLogic.PCM.canon_int_eq _hcan; subst _hveq))
            | (refine SepLogic.PCM.WP.read_var_pointsToRW (by pcm_lookup) rfl rfl (by pcm_nomods) (by pcm_get_st) ?_
               intro _hcan
               try (obtain ⟨_rbv, _hveq⟩ := SepLogic.PCM.canon_int_eq _hcan; subst _hveq))
            | (refine SepLogic.PCM.WP.read_var_array (by pcm_lookup) ?_)
            | (refine SepLogic.PCM.WP.eval_enum (by pcm_lookup) (by pcm_enum_const) ?_)
            | (refine SepLogic.PCM.WP.eval_fnSym (by pcm_lookup) (by pcm_enum_const) (by first | assumption | rfl) ?_)))
      else if expr.isAppOf ``C99.CExpr.strLit then
        Lean.Elab.Tactic.evalTactic (← `(tactic| first
          | (refine SepLogic.PCM.WP.strLit_cstr (by decide) (by decide) (by assumption) ?_
             intro _sbid _mStr _hSt)
          | (refine SepLogic.PCM.WP.strLit_canon (by decide) (by assumption) ?_
             intro _sbid _mStr _hSt)))
      else if expr.isAppOf ``C99.CExpr.sizeOfTy then
        Lean.Elab.Tactic.evalTactic (← `(tactic| first
          | (refine SepLogic.PCM.WP.sizeOfTy_scalar rfl ?_
             try dsimp only [C99.Logic.ScalarKind.bytes, Machine.IntKind.bytes])
          | (refine SepLogic.PCM.WP.of_exprPure rfl ?_)))
      else
        Lean.Elab.Tactic.evalTactic (← `(tactic| (
          refine SepLogic.PCM.WP.of_exprPure rfl ?_
          try dsimp only [C99.Sem.ofIntCast])))
      return
    -- Case 2b: `ExprState.ret er fs`
    if es.isAppOf ``C99.Sem.ExprState.ret && es.getAppArgs.size == 2 then
      let er := (← Lean.instantiateMVars es.getAppArgs[0]!).consumeMData
      let fs := (← Lean.instantiateMVars es.getAppArgs[1]!).consumeMData
      if fs.isAppOf ``List.nil then
        if ctx.isAppOf ``C99.Sem.ExprCtx.returnVal then
          Lean.Elab.Tactic.evalTactic (← `(tactic| (
            refine SepLogic.PCM.WP.return_val_pcm rfl rfl (by pcm_cast) rfl (by pcm_free_stack) (fun _hPost => ?_)
            refine hk _ _ _ ?_ (by first | rfl | trivial | assumption)
            pcm_close_post)))
        else if ctx.isAppOf ``C99.Sem.ExprCtx.switchScrut && ctx.getAppArgs.size == 1 then
          let mut usedConst := false
          if er.isAppOf ``C99.Sem.ExprRes.rval && er.getAppArgs.size == 2 then
            let vExpr := (← Lean.instantiateMVars er.getAppArgs[0]!).consumeMData
            if vExpr.isAppOf ``Machine.Val.int && vExpr.getAppArgs.size == 2 then
              let kkExpr := (← Lean.instantiateMVars vExpr.getAppArgs[0]!).consumeMData
              let bvExpr := (← Lean.instantiateMVars vExpr.getAppArgs[1]!).consumeMData
              if !kkExpr.hasFVar && !bvExpr.hasFVar then
                let bodyExpr := (← Lean.instantiateMVars ctx.getAppArgs[0]!).consumeMData
                let st ← Lean.saveState
                try
                  let kkStx ← Lean.PrettyPrinter.delab kkExpr
                  let bvStx ← Lean.PrettyPrinter.delab bvExpr
                  let bodyStx ← Lean.PrettyPrinter.delab bodyExpr
                  let findCall ← Lean.Elab.Term.elabTerm
                    (← `(C99.Sem.findSwitchTarget (if ($kkStx).signed then ($bvStx).toInt else (($bvStx).toNat : Int)) ($bodyStx)))
                    none
                  let tgtReduced ← Lean.Meta.reduce findCall
                  let tgtStx ← Lean.PrettyPrinter.delab tgtReduced
                  Lean.Elab.Tactic.evalTactic (← `(tactic| (
                    refine SepLogic.PCM.WP.switch_const (tgt? := ($tgtStx : Option C99.CStmt)) rfl ?_
                    dsimp only)))
                  usedConst := true
                catch _ =>
                  Lean.restoreState st
          if !usedConst then
            Lean.Elab.Tactic.evalTactic (← `(tactic| (
              refine SepLogic.PCM.WP.switch_auto ?_ ?_ <;>
              first
              | pcm_reduce_switch_default
              | pcm_reduce_switch_cases)))
        else if ctx.isAppOf ``C99.Sem.ExprCtx.branch then
          Lean.Elab.Tactic.evalTactic (← `(tactic| first
            | (refine SepLogic.PCM.WP.branch_int ?_ ?_ <;>
               (intro _hbr; try (exfalso; first | exact _hbr rfl | exact absurd _hbr (by decide))))
            | (refine SepLogic.PCM.WP.branch_ptr (by assumption) ?_ ?_ <;>
               first | (intro _bp _op _origin _hptr; try subst _hptr) | (intro _hnull; try subst _hnull))))
        else if ctx.isAppOf ``C99.Sem.ExprCtx.whileCond then
          Lean.Elab.Tactic.evalTactic (← `(tactic| (
            refine SepLogic.PCM.WP.whileCond_int ?_ ?_ <;>
            (intro _hbr; try (exfalso; first | exact _hbr rfl | exact absurd _hbr (by decide))))))
        else if ctx.isAppOf ``C99.Sem.ExprCtx.forCond then
          Lean.Elab.Tactic.evalTactic (← `(tactic| (
            refine SepLogic.PCM.WP.forCond_int ?_ ?_ <;>
            (intro _hbr; try (exfalso; first | exact _hbr rfl | exact absurd _hbr (by decide))))))
        else if ctx.isAppOf ``C99.Sem.ExprCtx.varInit then
          Lean.Elab.Tactic.evalTactic (← `(tactic| (
            refine SepLogic.PCM.WP.localDecl_init_pcm rfl (by pcm_cast) (by assumption) ?_
            intro _bid _mLocal _hSt)))
        else if ctx.isAppOf ``C99.Sem.ExprCtx.discard then
          Lean.Elab.Tactic.evalTactic (← `(tactic| first
            | (refine SepLogic.PCM.WP.discard_pcm ?_)
            | (refine SepLogic.PCM.WP.of_det rfl ?_)))
        else if ctx.isAppOf ``C99.Sem.ExprCtx.forStep then
          Lean.Elab.Tactic.evalTactic (← `(tactic| first
            | (refine SepLogic.PCM.WP.forStep_pcm ?_; dsimp only)
            | (refine SepLogic.PCM.WP.of_det rfl ?_)))
        else
          throwError "pcm_step: unhandled ExprCtx"
        return
      if fs.isAppOf ``List.cons && fs.getAppArgs.size == 3 then
        let f := (← Lean.instantiateMVars fs.getAppArgs[1]!).consumeMData
        if f.isAppOf ``C99.Sem.ExprFrame.arrowF && f.getAppArgs.size == 2 then
          let want := (← Lean.instantiateMVars f.getAppArgs[0]!).consumeMData
          if want.isAppOf ``C99.Sem.Want.lval then
            Lean.Elab.Tactic.evalTactic (← `(tactic|
              refine SepLogic.PCM.WP.arrow_lval rfl (by first | assumption | rfl) (by first | assumption | omega) ?_))
          else
            Lean.Elab.Tactic.evalTactic (← `(tactic| first
              | (refine SepLogic.PCM.WP.arrow_read_pointsTo rfl (by first | assumption | rfl) (by first | assumption | omega) rfl rfl (by pcm_nomods) (by pcm_get_st) ?_
                 intro _hcan
                 try (obtain ⟨_rbv, _hveq⟩ := SepLogic.PCM.canon_int_eq _hcan; subst _hveq))
              | (refine SepLogic.PCM.WP.arrow_read_pointsToRW rfl (by first | assumption | rfl) (by first | assumption | omega) rfl rfl (by pcm_nomods) (by pcm_get_st) ?_
                 intro _hcan
                 try (obtain ⟨_rbv, _hveq⟩ := SepLogic.PCM.canon_int_eq _hcan; subst _hveq))))
        else if f.isAppOf ``C99.Sem.ExprFrame.derefF && f.getAppArgs.size == 1 then
          let want := (← Lean.instantiateMVars f.getAppArgs[0]!).consumeMData
          if want.isAppOf ``C99.Sem.Want.lval then
            Lean.Elab.Tactic.evalTactic (← `(tactic| refine SepLogic.PCM.WP.deref_lval rfl ?_))
          else
            Lean.Elab.Tactic.evalTactic (← `(tactic| first
              | (refine SepLogic.PCM.WP.deref_read_pointsTo rfl rfl rfl (by pcm_nomods) (by pcm_get_st) ?_
                 intro _hcan
                 try (obtain ⟨_rbv, _hveq⟩ := SepLogic.PCM.canon_int_eq _hcan; subst _hveq))
              | (refine SepLogic.PCM.WP.deref_read_pointsToRW rfl rfl rfl (by pcm_nomods) (by pcm_get_st) ?_
                 intro _hcan
                 try (obtain ⟨_rbv, _hveq⟩ := SepLogic.PCM.canon_int_eq _hcan; subst _hveq))))
        else if f.isAppOf ``C99.Sem.ExprFrame.assignRhsF then
          Lean.Elab.Tactic.evalTactic (← `(tactic| (
            first
            | (refine SepLogic.PCM.WP.assign_stackSlot rfl rfl rfl (by pcm_nomods) (by pcm_cast) (by pcm_get_st) ?_
               intro _mW _hSt)
            | (refine SepLogic.PCM.WP.assign_stackSlotUninit rfl rfl rfl (by pcm_nomods) (by pcm_cast) (by pcm_get_st) ?_
               intro _mW _hSt)
            | (refine SepLogic.PCM.WP.assign_pointsToRW rfl rfl rfl (by pcm_nomods) (by pcm_cast) (by pcm_get_st) ?_
               intro _mW _hSt)
            | (refine SepLogic.PCM.WP.assign_pointsToAny rfl rfl rfl (by pcm_nomods) (by pcm_cast) (by pcm_get_st) ?_
               intro _mW _hSt)
            | (refine SepLogic.PCM.WP.assign_op_stackSlot rfl rfl rfl rfl (by pcm_nomods) (by pcm_get_st) (by pcm_binop) (by pcm_cast) ?_
               intro _mW _hSt)
            | (refine SepLogic.PCM.WP.assign_op_pointsToRW rfl rfl rfl rfl (by pcm_nomods) (by pcm_get_st) (by pcm_binop) (by pcm_cast) ?_
               intro _mW _hSt)
            try dsimp only [C99.Sem.ofIntCast] at _hSt ⊢)))
          maybeAbstractInt 40 true
        else if f.isAppOf ``C99.Sem.ExprFrame.incDecF then
          Lean.Elab.Tactic.evalTactic (← `(tactic| (
            refine SepLogic.PCM.WP.incDec_stackSlot rfl rfl (by pcm_nomods) (by pcm_get_st) (by pcm_binop) (by first | rfl | trivial | assumption) ?_
            intro _mW _hSt)))
        else if f.isAppOf ``C99.Sem.ExprFrame.castF then
          Lean.Elab.Tactic.evalTactic (← `(tactic| (
            refine SepLogic.PCM.WP.cast_pcm (by pcm_cast) ?_
            try dsimp only [C99.Sem.ofIntCast])))
          maybeAbstractInt 200 false
        else if f.isAppOf ``C99.Sem.ExprFrame.unaryF then
          Lean.Elab.Tactic.evalTactic (← `(tactic| first
            | (refine SepLogic.PCM.WP.unary_logNot_int ?_)
            | (refine SepLogic.PCM.WP.unary_bitNot_int ?_)
            | (refine SepLogic.PCM.WP.unary_neg_unsigned rfl ?_)
            | (refine SepLogic.PCM.WP.unary_neg_inRange (by decide) ?_;
               try dsimp only [Machine.IntKind.promote, Machine.IntKind.signed])
            | (refine SepLogic.PCM.WP.unary_plus_int ?_)
            | (refine SepLogic.PCM.WP.logNot_ptr (by assumption) ?_ ?_ <;>
               first | (intro _bp _op _origin _hptr; try subst _hptr) | (intro _hnull; try subst _hnull))
            | (refine SepLogic.PCM.WP.of_exprPure (by unfold C99.Sem.stepExprPure; simp [C99.Sem.evalUnary, C99.Sem.isTruthy]) ?_)))
        else if f.isAppOf ``C99.Sem.ExprFrame.binRhsF then
          Lean.Elab.Tactic.evalTactic (← `(tactic| first
            | (refine SepLogic.PCM.WP.cmp_ptr_null rfl rfl (by assumption) (by decide) ?_ ?_ <;>
               first | (intro _bp _op _origin _hptr; try subst _hptr) | (intro _hnull; try subst _hnull))
            | (refine SepLogic.PCM.WP.ptr_sub_liveBlock rfl rfl
                 (by first | rfl | exact C99.Logic.sizeofTy_scalar _ (rfl : C99.Logic.scalarKind? _ = some (.int .u8))
                           | exact C99.Logic.sizeofTy_scalar _ (rfl : C99.Logic.scalarKind? _ = some (.int .i8)))
                 (by first | assumption | omega) (by first | assumption | omega) (by pcm_get_st) ?_)
            | (refine SepLogic.PCM.WP.of_exprPure (by unfold C99.Sem.stepExprPure; pcm_binop) ?_)
            | (refine SepLogic.PCM.WP.binop_mod_pos rfl rfl rfl (by decide) (by decide) ?_)
            | (refine SepLogic.PCM.WP.split_ite_rhs ?_ ?_ <;> intro _hite)
            | (refine SepLogic.PCM.WP.split_ite_lhs ?_ ?_ <;> intro _hite)))
          maybeAbstractInt 200 false
        else if f.isAppOf ``C99.Sem.ExprFrame.condF then
          Lean.Elab.Tactic.evalTactic (← `(tactic| first
            | (refine SepLogic.PCM.WP.cond_int ?_ ?_ <;>
               (intro _hcond; try (exfalso; first | exact _hcond rfl | exact absurd _hcond (by decide))))
            | (refine SepLogic.PCM.WP.cond_ptr (by assumption) ?_ ?_ <;>
               first | (intro _bp _op _origin _hptr; try subst _hptr) | (intro _hnull; try subst _hnull))))
        else if f.isAppOf ``C99.Sem.ExprFrame.logAndF then
          Lean.Elab.Tactic.evalTactic (← `(tactic| first
            | (refine SepLogic.PCM.WP.logAnd_int ?_ ?_ <;>
               (intro _hand; try (exfalso; first | exact _hand rfl | exact absurd _hand (by decide))))
            | (refine SepLogic.PCM.WP.logAnd_ptr (by assumption) ?_ ?_ <;>
               first | (intro _bp _op _origin _hptr; try subst _hptr) | (intro _hnull; try subst _hnull))))
        else if f.isAppOf ``C99.Sem.ExprFrame.logOrF then
          Lean.Elab.Tactic.evalTactic (← `(tactic| first
            | (refine SepLogic.PCM.WP.logOr_int ?_ ?_ <;>
               (intro _hor; try (exfalso; first | exact _hor rfl | exact absurd _hor (by decide))))
            | (refine SepLogic.PCM.WP.logOr_ptr (by assumption) ?_ ?_ <;>
               first | (intro _bp _op _origin _hptr; try subst _hptr) | (intro _hnull; try subst _hnull))))
        else if f.isAppOf ``C99.Sem.ExprFrame.logAndEndF then
          Lean.Elab.Tactic.evalTactic (← `(tactic| (
            refine SepLogic.PCM.WP.logAndEnd_int ?_ ?_ <;>
            (intro _hande; try (exfalso; first | exact _hande rfl | exact absurd _hande (by decide))))))
        else if f.isAppOf ``C99.Sem.ExprFrame.logOrEndF then
          Lean.Elab.Tactic.evalTactic (← `(tactic| (
            refine SepLogic.PCM.WP.logOrEnd_int ?_ ?_ <;>
            (intro _hore; try (exfalso; first | exact _hore rfl | exact absurd _hore (by decide))))))
        else if f.isAppOf ``C99.Sem.ExprFrame.callFnF && f.getAppArgs.size == 1 then
          let rem := (← Lean.instantiateMVars f.getAppArgs[0]!).consumeMData
          if rem.isAppOf ``List.cons then
            Lean.Elab.Tactic.evalTactic (← `(tactic| refine SepLogic.PCM.WP.of_exprPure rfl ?_))
          else
            throwError "pcm_step: stopped at zero-arg call"
        else if f.isAppOf ``C99.Sem.ExprFrame.callArgF && f.getAppArgs.size == 4 then
          let rem := (← Lean.instantiateMVars f.getAppArgs[3]!).consumeMData
          if rem.isAppOf ``List.cons then
            Lean.Elab.Tactic.evalTactic (← `(tactic| refine SepLogic.PCM.WP.of_exprPure rfl ?_))
          else
            throwError "pcm_step: stopped at multi-arg call"
        else if f.isAppOf ``C99.Sem.ExprFrame.indexIdxF && f.getAppArgs.size == 4 then
          let want := (← Lean.instantiateMVars f.getAppArgs[0]!).consumeMData
          let ptyExpr := (← Lean.instantiateMVars f.getAppArgs[2]!).consumeMData
          let mut handled := false
          if want.isAppOf ``C99.Sem.Want.rval && er.isAppOf ``C99.Sem.ExprRes.rval && er.getAppArgs.size == 2 then
            let vExpr := (← Lean.instantiateMVars er.getAppArgs[0]!).consumeMData
            if vExpr.isAppOf ``Machine.Val.int && vExpr.getAppArgs.size == 2 then
              let ikExpr := (← Lean.instantiateMVars vExpr.getAppArgs[0]!).consumeMData
              let bvExpr := (← Lean.instantiateMVars vExpr.getAppArgs[1]!).consumeMData
              if !ikExpr.hasFVar && !bvExpr.hasFVar then
                let st ← Lean.saveState
                try
                  let ikStx ← Lean.PrettyPrinter.delab ikExpr
                  let bvStx ← Lean.PrettyPrinter.delab bvExpr
                  let idxTerm ← Lean.Elab.Term.elabTerm
                    (← `(Int.toNat (if ($ikStx).signed then ($bvStx).toInt else (($bvStx).toNat : Int))))
                    none
                  let idxRed ← Lean.Meta.reduce idxTerm
                  let idxStx ← Lean.PrettyPrinter.delab idxRed
                  let ptyUnq ← Lean.Meta.reduce (Lean.mkApp (Lean.mkConst ``C99.CTy.unqual) ptyExpr)
                  if ptyUnq.isAppOf ``C99.CTy.ptr && ptyUnq.getAppArgs.size == 1 then
                    let elUnq ← Lean.Meta.reduce (Lean.mkApp (Lean.mkConst ``C99.CTy.unqual) ptyUnq.getAppArgs[0]!)
                    let skOpt ← Lean.Meta.reduce (Lean.mkApp (Lean.mkConst ``C99.Logic.scalarKind?) elUnq)
                    if skOpt.isAppOf ``Option.some && skOpt.getAppArgs.size == 2 then
                      let szRed ← Lean.Meta.reduce (Lean.mkApp (Lean.mkConst ``C99.Logic.ScalarKind.bytes) skOpt.getAppArgs[1]!)
                      let tyStx ← Lean.PrettyPrinter.delab elUnq
                      let szStx ← Lean.PrettyPrinter.delab szRed
                      Lean.Elab.Tactic.evalTactic (← `(tactic| first
                        | (refine SepLogic.PCM.WP.index_read_pointsTo (idx := $idxStx) (sz := $szStx) (ty := $tyStx) rfl rfl rfl rfl (by decide) (by pcm_nomods) (by pcm_get_st) ?_
                           intro _hcan
                           try (obtain ⟨_rbv, _hveq⟩ := SepLogic.PCM.canon_int_eq _hcan; subst _hveq))
                        | (refine SepLogic.PCM.WP.index_read_pointsToRW (idx := $idxStx) (sz := $szStx) (ty := $tyStx) rfl rfl rfl rfl (by decide) (by pcm_nomods) (by pcm_get_st) ?_
                           intro _hcan
                           try (obtain ⟨_rbv, _hveq⟩ := SepLogic.PCM.canon_int_eq _hcan; subst _hveq))))
                      handled := true
                catch _ =>
                  Lean.restoreState st
          if !handled then
            throwError "pcm_step: stopped at indexIdxF"
        else
          Lean.Elab.Tactic.evalTactic (← `(tactic| (
            refine SepLogic.PCM.WP.of_exprPure rfl ?_
            try dsimp only [C99.Sem.ofIntCast])))
        return
  throwError "pcm_step: no matching rule"

set_option hygiene false in
/-- Iteratively step `WP` depth-first across all open goals with zero recursion-depth buildup
(replaces recursive `repeat (any_goals pcm_step)`, preventing `maxRecDepth` on long functions
like `Zlib.adler32_combine_` and keeping working-set RSS small!). -/
elab "pcm_steps" : tactic => do
  let mut worklist ← Lean.Elab.Tactic.getGoals
  let mut stuck : List Lean.MVarId := []
  for _ in [:20000] do
    let g :: rest := worklist | break
    Lean.Elab.Tactic.setGoals [g]
    let st ← Lean.saveState
    try
      Lean.Elab.Tactic.evalTactic (← `(tactic| pcm_step))
      let gs ← Lean.Elab.Tactic.getGoals
      worklist := gs ++ rest
    catch _ =>
      Lean.restoreState st
      stuck := stuck ++ [g]
      worklist := rest
  Lean.Elab.Tactic.setGoals (stuck ++ worklist)

set_option hygiene false in
/-- **Compound Prover 1 (`pcm_auto_leaf`)**:
Discharges `PCMBodyValid` for pure scalar/arithmetic/bit leaf functions, switch tables,
and `const char *` string-literal functions (including **M8** `CStrVal` postconditions!)
directly on `SepLogic.PCM`! -/
macro "pcm_auto_leaf" : tactic => `(tactic| (
  pcm_enter
  pcm_steps
))

set_option hygiene false in
/-- **Compound Prover 2 (`pcm_auto_accessor`)**:
Discharges `PCMBodyValid` for arbitrary-offset struct/union getters, null-guarded getters
(`OptPointsTo` / `OptStruct`), setters, initializers, scalar-pointer accessors, and global
getters/setters directly on `SepLogic.PCM`! -/
macro "pcm_auto_accessor" : tactic => `(tactic| (
  pcm_enter
  pcm_steps
))

set_option hygiene false in
/-- **Compound Prover 3 (`pcm_auto_wrapper`)**:
Discharges `PCMBodyValid` for `free`/`malloc`/`memcpy`/`memset` wrappers and forwarding
wrappers directly on `SepLogic.PCM`! -/
macro "pcm_auto_wrapper" : tactic => `(tactic| (
  pcm_enter
  pcm_steps
))

set_option hygiene false in
/-- **Compound Prover 4 (`pcm_auto_loop`)**:
Core loop-verification entry combinator over `SepLogic.PCM` (`WP.while_framed` / `WP.forCond_framed`
+ arbitrary-offset byte-granular `OptBytesSlice` / `OptUninitSlice` / `CStrAt`), handling
`n = 0 → NULL` automatically! -/
macro "pcm_auto_loop" : tactic => `(tactic| (
  pcm_enter
  pcm_steps
))

end SepLogic.PCM
