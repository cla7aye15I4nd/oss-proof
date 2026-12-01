import SepLogic.PCM

/-!
# Self-Test Suite for Byte-Granular Fractional PCM & AC Frame Solver (`SepLogic.PCM.Tests`)

Zero-`sorry`, `leanchecker --fresh`-verified end-to-end demonstrations of:
1. Sub-block struct mutation (mutating 1 field of a multi-field struct with an embedded array
   while automatically framing all sibling fields inside the same block).
2. Disjoint buffer slice splitting, independent mutation, framing, and re-merging (plus `Uninit`).
3. Fractional read-only sharing (`full` → `half ∗ half`), aliased concurrent reads without
   `FnSpec.ro`, and recombining back to `full` for mutation and `free`.
4. Union view switches (`u16 ↔ i16`, `2 × u16 ↔ u32`), `crc32_z`-style word-braiding
   (`4 × u8 ↔ u32`), and `memset(0)` → zero-initialized scalar, array, and struct.
5. Magic-wand (`-∗`) mutable sub-object borrows on `ArrayAt`, `StructFields`, embedded
   arrays inside structs, and nested structs via `PCMSt.borrow_mutate`.
6. Large-heap AC cancellation and frame inference across **28 atoms** in arbitrary order
   (proving zero 16-atom cliff, automatic `BlockInfo` duplication, and fractional splitting).
7. Pure VC offloading (`pcm_pure` via `omega`, `grind`, and `bv_decide`) and legacy `PMem` bridge.
-/

namespace SepLogic.PCM.Tests

open Machine C99 C99.Sem C99.Proof C99.Logic SepLogic.PCM

/-! ## 1. Sub-Block Struct Mutation (Framing Sibling Fields & Embedded Array in the Same Block) -/

/-- Mutate field `count` (offset 4) of a multi-field struct containing:
- `tag : u32` at offset 0,
- `count : u32` at offset 4,
- embedded array `data[4] : u16` at offset 8,
- `next : void*` at offset 16,
all residing inside a SINGLE block `b`, while automatically framing `tag`, `data[0..3]`,
and `next` untouched and verifying that reading `tag` and `count` yields the exact values! -/
theorem test_subblock_struct_mutation
    (tags : TypeEnv) (m : Mem) (b : BlockId) (bm : BlockMeta) (F : Heaplet)
    (vTag vCount vCount' : BitVec 32) (d0 d1 d2 d3 : BitVec 16) (pNext : Val)
    (hrw : bm.perm = .rw)
    (hs : PCMSt m
      (BlockInfo b bm ∗
        StructFields tags b 0 Frac.full
          [ ("tag",   0,  .scalar (.int .u32) (.int .u32 vTag)),
            ("count", 4,  .scalar (.int .u32) (.int .u32 vCount)),
            ("data",  8,  .array  (.int .u16) [.int .u16 d0, .int .u16 d1, .int .u16 d2, .int .u16 d3]),
            ("next",  16, .scalar (.ptr .void) pNext) ]) F) :
    ∃ m', Sem.writeVal m b (Int64.ofInt 4) (.int .u32) (.int .u32 vCount') = some m' ∧
      Sem.readVal tags m' b (Int64.ofInt 0) (.int .u32) = some (.int .u32 vTag) ∧
      Sem.readVal tags m' b (Int64.ofInt 4) (.int .u32) = some (.int .u32 vCount') ∧
      PCMSt m'
        (BlockInfo b bm ∗
          StructFields tags b 0 Frac.full
            [ ("tag",   0,  .scalar (.int .u32) (.int .u32 vTag)),
              ("count", 4,  .scalar (.int .u32) (.int .u32 vCount')),
              ("data",  8,  .array  (.int .u16) [.int .u16 d0, .int .u16 d1, .int .u16 d2, .int .u16 d3]),
              ("next",  16, .scalar (.ptr .void) pNext) ]) F := by
  -- Extract `BlockInfo b bm ∗ PointsTo ... 4 ...` using `pcm_frame` (automatically framing `tag`, `data`, `next`)!
  have hUnfold : PCMSt m
      (BlockInfo b bm ∗ PointsTo tags b 4 Frac.full (.int .u32) (.int .u32 vCount) ∗
        (PointsTo tags b 0 Frac.full (.int .u32) (.int .u32 vTag) ∗
         ArrayAt tags b 8 Frac.full (.int .u16) [.int .u16 d0, .int .u16 d1, .int .u16 d2, .int .u16 d3] ∗
         PointsTo tags b 16 Frac.full (.ptr .void) pNext)) F := by
    refine hs.conseq ?_
    simp only [StructFields, FieldAt, Nat.zero_add]
    pcm_cancel
  obtain ⟨m', hwr, hs'⟩ := PCMSt.writeVal hUnfold hrw rfl (encodeTyped?_int .u32 vCount')
  have hReadTag : Sem.readVal tags m' b (Int64.ofInt 0) (.int .u32) = some (.int .u32 vTag) := by
    have hsTag : ∃ Fr, PCMSt m' (PointsTo tags b 0 Frac.full (.int .u32) (.int .u32 vTag) ∗ Fr) F := by
      pcm_frame
    obtain ⟨_, h⟩ := hsTag
    exact PCMSt.readVal h
  have hReadCount : Sem.readVal tags m' b (Int64.ofInt 4) (.int .u32) = some (.int .u32 vCount') := by
    have hsCnt : ∃ Fr, PCMSt m' (PointsTo tags b 4 Frac.full (.int .u32) (.int .u32 vCount') ∗ Fr) F := by
      pcm_frame
    obtain ⟨_, h⟩ := hsCnt
    exact PCMSt.readVal h
  refine ⟨m', hwr, hReadTag, hReadCount, hs'.conseq ?_⟩
  simp only [StructFields, FieldAt, Nat.zero_add]
  pcm_cancel

/-! ## 2. Disjoint Buffer Slice Splitting, Independent Mutation & Re-Merging -/

/-- Split a single block `[0, k + n)` into `[0, k)` and `[k, k + n)`, mutate `[0, k)` while
framing `[k, k + n)` untouched, verify `[k, k + n)` still reads `bs2`, then re-merge! -/
theorem test_buffer_slice_split_mutate_merge
    (m : Mem) (b : BlockId) (bm : BlockMeta) (F : Heaplet)
    (bs1 bs1' bs2 : List MemByte)
    (hrw : bm.perm = .rw)
    (hlen : bs1'.length = bs1.length)
    (hne1 : 0 < bs1'.length)
    (hne2 : 0 < bs2.length)
    (hs : PCMSt m (BlockInfo b bm ∗ PointsToRaw b 0 Frac.full (bs1 ++ bs2)) F) :
    ∃ m', m.writeBytes b (Int64.ofInt 0) bs1' = some m' ∧
      m'.readBytes b (Int64.ofInt (bs1.length : Int)) bs2.length = some bs2 ∧
      PCMSt m' (BlockInfo b bm ∗ PointsToRaw b 0 Frac.full (bs1' ++ bs2)) F := by
  have hsSplit : PCMSt m
      (BlockInfo b bm ∗ PointsToRaw b 0 Frac.full bs1 ∗ PointsToRaw b bs1.length Frac.full bs2) F := by
    refine hs.conseq ?_
    have h := (PointsToRaw_append b 0 Frac.full bs1 bs2).mp
    rw [Nat.zero_add] at h
    exact psep_mono_right h
  obtain ⟨m', hwr, hs'⟩ := PCMSt.writeBytes hsSplit hrw hlen hne1
  have hRead2 : m'.readBytes b (Int64.ofInt (bs1.length : Int)) bs2.length = some bs2 := by
    have hs2 : ∃ Fr, PCMSt m' (PointsToRaw b bs1.length Frac.full bs2 ∗ Fr) F := by
      pcm_frame
    obtain ⟨_, h⟩ := hs2
    exact PCMSt.readBytes h hne2
  refine ⟨m', hwr, hRead2, hs'.conseq ?_⟩
  have hMerge := (PointsToRaw_append b 0 Frac.full bs1' bs2).mpr
  rw [Nat.zero_add, hlen] at hMerge
  exact psep_mono_right hMerge

/-- Cursor/watermark pattern: split `Uninit b 0 (k + n)` into `Uninit b 0 k ∗ Uninit b k n`,
write concrete bytes into `[0, k)` to produce `Init [0, k) ∗ Uninit [k, k + n)`. -/
theorem test_uninit_watermark_split_write
    (m : Mem) (b k n : Nat) (bm : BlockMeta) (F : Heaplet) (bs : List MemByte)
    (hrw : bm.perm = .rw)
    (hlen : bs.length = k)
    (hne : 0 < bs.length)
    (hs : PCMSt m (BlockInfo b bm ∗ Uninit b 0 (k + n)) F) :
    ∃ m', m.writeBytes b (Int64.ofInt 0) bs = some m' ∧
      PCMSt m' (BlockInfo b bm ∗ PointsToRaw b 0 Frac.full bs ∗ Uninit b k n) F := by
  have hsSplit : PCMSt m (BlockInfo b bm ∗ Uninit b 0 k ∗ Uninit b k n) F := by
    refine hs.conseq ?_
    have h := (Uninit_add b 0 k n).mp
    rw [Nat.zero_add] at h
    exact psep_mono_right h
  exact PCMSt.writeBytes_uninit hsSplit hrw hlen hne

/-! ## 3. Fractional Read-Only Sharing, Aliased Readers, Recombine & Free -/

/-- Split a `full` heap buffer into two `half` shares so two aliased readers both concretely
read the block without `FnSpec.ro`, recombine both `half` shares back into `full` (via
`pcm_cancel`'s automatic fractional merge!), write new bytes, and `free` the block! -/
theorem test_fractional_sharing_read_mutate_free
    (m : Mem) (b : BlockId) (bm : BlockMeta) (F : Heaplet)
    (bs bs' : List MemByte)
    (hrw : bm.perm = .rw)
    (hlen : bs'.length = bs.length)
    (hne : 0 < bs'.length)
    (hs : PCMSt m (Dealloc b bs.length .heap ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full bs) F) :
    m.readBytes b (Int64.ofInt 0) bs.length = some bs ∧
    ∃ m1 m2,
      m.writeBytes b (Int64.ofInt 0) bs' = some m1 ∧
      m1.free b = some m2 ∧
      PCMSt m2 (BlockInfo b bm) F := by
  -- Split `full` into two `half` shares via `pcm_frame`!
  have hsHalves : PCMSt m
      (PointsToRaw b 0 Frac.half bs ∗ PointsToRaw b 0 Frac.half bs ∗
        Dealloc b bs.length .heap ∗ BlockInfo b bm) F := by
    refine hs.conseq ?_
    pcm_cancel
  -- Aliased Reader 1 reads using the first `half` share
  have hRead1 : m.readBytes b (Int64.ofInt 0) bs.length = some bs :=
    PCMSt.readBytes hsHalves (by pcm_pure)
  -- Aliased Reader 2 reads using the second `half` share (framed via `pcm_frame`)
  have _hRead2 : m.readBytes b (Int64.ofInt 0) bs.length = some bs := by
    have hsR2 : ∃ Fr, PCMSt m (PointsToRaw b 0 Frac.half bs ∗ Fr) F := by pcm_frame
    obtain ⟨_, h⟩ := hsR2
    exact PCMSt.readBytes h (by pcm_pure)
  -- Recombine the two `half` shares back into `full` automatically via `pcm_cancel`!
  have hsFull : PCMSt m
      (BlockInfo b bm ∗ PointsToRaw b 0 Frac.full bs ∗ Dealloc b bs.length .heap) F := by
    refine hsHalves.conseq ?_
    pcm_cancel
  -- Mutate under `full` permission
  obtain ⟨m1, hwb, hsMut⟩ := PCMSt.writeBytes hsFull hrw hlen hne
  -- Free the heap block (note duplicable `BlockInfo b bm` remains valid in `PCMSt`!)
  have hsReadyFree : PCMSt m1
      (Dealloc b bs.length .heap ∗ PointsToRaw b 0 Frac.full bs' ∗ BlockInfo b bm) F := by
    refine hsMut.conseq ?_
    pcm_cancel
  obtain ⟨m2, hfree, hsDone⟩ := PCMSt.free hsReadyFree hlen
  exact ⟨hRead1, m1, m2, hwb, hfree, hsDone⟩

/-! ## 4. Union Views, Word-Braiding (`4 × u8 ↔ u32`) & `memset(0)` Reinterpretation -/

/-- `crc32_z`-style word-braiding: 4 individual `u8` cells are reinterpreted as a single `u32`
(reading the packed 32-bit word via `Sem.readVal`) and reinterpreted back into 4 `u8` cells! -/
theorem test_word_braid_u8x4_u32
    (tags : TypeEnv) (m : Mem) (b o : Nat) (bm : BlockMeta) (q : Frac) (F : Heaplet)
    (b0 b1 b2 b3 : UInt8)
    (hal : (bm.baseAddr.toNat + o) % 4 = 0)
    (hbound : o + 4 ≤ bm.size)
    (hs : PCMSt m
      (BlockInfo b bm ∗
        PointsTo tags b o q (.int .u8) (.int .u8 b0.toBitVec) ∗
        PointsTo tags b (o + 1) q (.int .u8) (.int .u8 b1.toBitVec) ∗
        PointsTo tags b (o + 2) q (.int .u8) (.int .u8 b2.toBitVec) ∗
        PointsTo tags b (o + 3) q (.int .u8) (.int .u8 b3.toBitVec)) F) :
    Sem.readVal tags m b (Int64.ofInt (o : Int)) (.int .u32) =
      some (.int .u32 (packU32LE b0 b1 b2 b3)) ∧
    PCMSt m
      (BlockInfo b bm ∗
        PointsTo tags b o q (.int .u8) (.int .u8 b0.toBitVec) ∗
        PointsTo tags b (o + 1) q (.int .u8) (.int .u8 b1.toBitVec) ∗
        PointsTo tags b (o + 2) q (.int .u8) (.int .u8 b2.toBitVec) ∗
        PointsTo tags b (o + 3) q (.int .u8) (.int .u8 b3.toBitVec)) F := by
  have hsU32 : PCMSt m (BlockInfo b bm ∗ PointsTo tags b o q (.int .u32) (.int .u32 (packU32LE b0 b1 b2 b3))) F :=
    hs.conseq (PointsTo_u8x4_iff_u32 hal hbound b0 b1 b2 b3).mp
  have hRead : Sem.readVal tags m b (Int64.ofInt (o : Int)) (.int .u32) =
      some (.int .u32 (packU32LE b0 b1 b2 b3)) := by
    have hF : ∃ Fr, PCMSt m (PointsTo tags b o q (.int .u32) (.int .u32 (packU32LE b0 b1 b2 b3)) ∗ Fr) F := by
      pcm_frame
    obtain ⟨_, h⟩ := hF
    exact PCMSt.readVal h
  exact ⟨hRead, hsU32.conseq (PointsTo_u8x4_iff_u32 hal hbound b0 b1 b2 b3).mpr⟩

/-- `ct_data`-style union reinterpretation: `2 × u16` ↔ `u32` ↔ `i32`! -/
theorem test_union_u16x2_u32_i32
    (tags : TypeEnv) (b o : Nat) (bm : BlockMeta) (q : Frac) (lo hi : BitVec 16)
    (hal : (bm.baseAddr.toNat + o) % 4 = 0)
    (hbound : o + 4 ≤ bm.size) :
    BlockInfo b bm ∗
      PointsTo tags b o q (.int .u16) (.int .u16 lo) ∗
      PointsTo tags b (o + 2) q (.int .u16) (.int .u16 hi)
    ⊣⊢
    BlockInfo b bm ∗
      PointsTo tags b o q (.int .i32) (.int .i32 (packU32FromU16 lo hi)) := by
  exact (PointsTo_union_u16x2_iff_u32 hal hbound lo hi).trans
    (psep_congr (Equiv.refl _) (PointsTo_union_u32_iff_i32 tags b o q (packU32FromU16 lo hi)))

/-- `memset(0)` over 12 bytes initializes a 3-field zero struct `{ u32 a; u32 b; u32 c; }`! -/
theorem test_memset_zero_to_struct
    (tags : TypeEnv) (b : BlockId) (bm : BlockMeta) (q : Frac)
    (hal4 : bm.baseAddr.toNat % 4 = 0)
    (hbound : 12 ≤ bm.size) :
    BlockInfo b bm ∗ PointsToRaw b 0 q (List.replicate 12 (.byte 0)) ⊢
      BlockInfo b bm ∗
        StructFields tags b 0 q
          [ ("a", 0, .scalar (.int .u32) (.int .u32 0)),
            ("b", 4, .scalar (.int .u32) (.int .u32 0)),
            ("c", 8, .scalar (.int .u32) (.int .u32 0)) ] := by
  have hsz4 : sizeofTy tags (.int .u32) = 4 :=
    sizeofTy_scalar tags (ty := .int .u32) (sk := .int .u32) rfl
  have halU32 : alignofTy tags (.int .u32) = 4 :=
    alignofTy_scalar tags (ty := .int .u32) (sk := .int .u32) rfl
  have hz : zeroStructFields tags 0 [("a", .int .u32), ("b", .int .u32), ("c", .int .u32)] =
      some ([ ("a", 0, .scalar (.int .u32) (.int .u32 0)),
              ("b", 4, .scalar (.int .u32) (.int .u32 0)),
              ("c", 8, .scalar (.int .u32) (.int .u32 0)) ], 12) := by
    simp [zeroStructFields, zeroVal?, scalarKind?, CTy.unqual, hsz4]
  have hAlignAll : ∀ (nm : String) (off : Nat) (ty : CTy) (v : Val),
      (nm, off, .scalar ty v) ∈
        [ ("a", 0, FieldVal.scalar (.int .u32) (.int .u32 0)),
          ("b", 4, FieldVal.scalar (.int .u32) (.int .u32 0)),
          ("c", 8, FieldVal.scalar (.int .u32) (.int .u32 0)) ] →
      (bm.baseAddr.toNat + (0 + off)) % alignofTy tags ty = 0 := by
    intro nm off ty v hmem
    simp only [List.mem_cons, Prod.mk.injEq, FieldVal.scalar.injEq, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩ <;>
      · rw [halU32]; pcm_pure
  exact PointsToRaw_zero_to_StructFields [("a", .int .u32), ("b", .int .u32), ("c", .int .u32)] 0
    hz hAlignAll (by pcm_pure)

/-! ## 5. Magic-Wand (`-∗`) Mutable Sub-Object Borrows -/

/-- Helper spec: any frame-polymorphic scalar writer transforming `PointsTo ... v` into `PointsTo ... v'`. -/
theorem helper_write_u32 {tags : TypeEnv} {m : Mem} {b o : Nat} {bm : BlockMeta}
    {v v' : BitVec 32} {F : Heaplet}
    (hrw : bm.perm = .rw)
    (hs : PCMSt m (BlockInfo b bm ∗ PointsTo tags b o Frac.full (.int .u32) (.int .u32 v)) F) :
    ∃ m', Sem.writeVal m b (Int64.ofInt (o : Int)) (.int .u32) (.int .u32 v') = some m' ∧
      PCMSt m' (BlockInfo b bm ∗ PointsTo tags b o Frac.full (.int .u32) (.int .u32 v')) F := by
  have hs' : PCMSt m (BlockInfo b bm ∗ PointsTo tags b o Frac.full (.int .u32) (.int .u32 v) ∗ pemp) F := by
    refine hs.conseq ?_; pcm_cancel
  obtain ⟨m', hwr, hsOut⟩ := PCMSt.writeVal hs' hrw rfl (encodeTyped?_int .u32 v')
  exact ⟨m', hwr, hsOut.conseq (by pcm_cancel)⟩

/-- Magic-wand mutable borrow on `ArrayAt`: focus element `i`, mutate it through a helper spec,
and apply `-∗` via `PCMSt.borrow_mutate` to reassemble `ArrayAt ... (vs.set i v')`! -/
theorem test_wand_borrow_array_elem
    (tags : TypeEnv) (m m' : Mem) (b o i : Nat) (bm : BlockMeta) (F : Heaplet)
    (vs : List Val) (v' : Val)
    (hi : i < vs.length)
    (hHelper : ∀ F',
      PCMSt m (BlockInfo b bm ∗ PointsTo tags b (o + i * sizeofTy tags (.int .u32)) Frac.full (.int .u32) vs[i]) F' →
      PCMSt m' (BlockInfo b bm ∗ PointsTo tags b (o + i * sizeofTy tags (.int .u32)) Frac.full (.int .u32) v') F')
    (hs : PCMSt m (BlockInfo b bm ∗ ArrayAt tags b o Frac.full (.int .u32) vs) F) :
    PCMSt m' (BlockInfo b bm ∗ ArrayAt tags b o Frac.full (.int .u32) (vs.set i v')) F := by
  have hFocus :
      BlockInfo b bm ∗ ArrayAt tags b o Frac.full (.int .u32) vs ⊢
      (BlockInfo b bm ∗ PointsTo tags b (o + i * sizeofTy tags (.int .u32)) Frac.full (.int .u32) vs[i]) ∗
      pforall fun w =>
        (BlockInfo b bm ∗ PointsTo tags b (o + i * sizeofTy tags (.int .u32)) Frac.full (.int .u32) w) -∗
        (BlockInfo b bm ∗ ArrayAt tags b o Frac.full (.int .u32) (vs.set i w)) := by
    refine (psep_mono_right (ArrayAt_focus_wand hi)).trans ?_
    refine (psep_assoc _ _ _).mpr.trans ?_
    refine psep_mono_right (pforall_intro fun w => pwand_intro ?_)
    refine (psep_left_comm _ _ _).mp.trans ?_
    exact psep_mono_right ((psep_mono_left (pforall_elim w)).trans (pwand_mp _ _))
  obtain ⟨_, hsRes⟩ := PCMSt.borrow_mutate (α := Unit) hs
    (hFocus.trans (psep_mono_right (pforall_intro fun _ => pforall_elim v')))
    (fun F' hsPart => ⟨(), hHelper F' hsPart⟩)
  exact hsRes

/-- Magic-wand mutable borrow on an **embedded array element inside `StructFields`**:
focus `s.buf[1]` inside a multi-field struct, mutate it via a helper spec, and reassemble
the entire enclosing struct in 1 step! -/
theorem test_wand_borrow_struct_embedded_array
    (tags : TypeEnv) (m m' : Mem) (b : BlockId) (bm : BlockMeta) (F : Heaplet)
    (hdr : BitVec 32) (e0 e1 e2 e1' : BitVec 32)
    (hHelper : ∀ F',
      PCMSt m (BlockInfo b bm ∗ PointsTo tags b (0 + 4 + 1 * sizeofTy tags (.int .u32)) Frac.full (.int .u32) (.int .u32 e1)) F' →
      PCMSt m' (BlockInfo b bm ∗ PointsTo tags b (0 + 4 + 1 * sizeofTy tags (.int .u32)) Frac.full (.int .u32) (.int .u32 e1')) F')
    (hs : PCMSt m
      (BlockInfo b bm ∗
        StructFields tags b 0 Frac.full
          [ ("hdr", 0, .scalar (.int .u32) (.int .u32 hdr)),
            ("buf", 4, .array (.int .u32) [.int .u32 e0, .int .u32 e1, .int .u32 e2]) ]) F) :
    PCMSt m'
      (BlockInfo b bm ∗
        StructFields tags b 0 Frac.full
          [ ("hdr", 0, .scalar (.int .u32) (.int .u32 hdr)),
            ("buf", 4, .array (.int .u32) [.int .u32 e0, .int .u32 e1', .int .u32 e2]) ]) F := by
  have hBorrow := StructFields_focus_array_elem_wand (tags := tags) (b := b) (o := 0) (q := Frac.full)
    (fields := [ ("hdr", 0, .scalar (.int .u32) (.int .u32 hdr)),
                 ("buf", 4, .array (.int .u32) [.int .u32 e0, .int .u32 e1, .int .u32 e2]) ])
    (fname := "buf") (i := 1) rfl (by simp)
  have hFocus :
      BlockInfo b bm ∗
        StructFields tags b 0 Frac.full
          [ ("hdr", 0, .scalar (.int .u32) (.int .u32 hdr)),
            ("buf", 4, .array (.int .u32) [.int .u32 e0, .int .u32 e1, .int .u32 e2]) ] ⊢
      (BlockInfo b bm ∗ PointsTo tags b (0 + 4 + 1 * sizeofTy tags (.int .u32)) Frac.full (.int .u32) (.int .u32 e1)) ∗
      pforall fun (_ : Unit) =>
        (BlockInfo b bm ∗ PointsTo tags b (0 + 4 + 1 * sizeofTy tags (.int .u32)) Frac.full (.int .u32) (.int .u32 e1')) -∗
        (BlockInfo b bm ∗
          StructFields tags b 0 Frac.full
            [ ("hdr", 0, .scalar (.int .u32) (.int .u32 hdr)),
              ("buf", 4, .array (.int .u32) [.int .u32 e0, .int .u32 e1', .int .u32 e2]) ]) := by
    refine (psep_mono_right hBorrow).trans ?_
    refine (psep_assoc _ _ _).mpr.trans ?_
    refine psep_mono_right (pforall_intro fun _ => pwand_intro ?_)
    refine (psep_left_comm _ _ _).mp.trans ?_
    exact psep_mono_right ((psep_mono_left (pforall_elim (.int .u32 e1'))).trans (pwand_mp _ _))
  obtain ⟨_, hsRes⟩ := PCMSt.borrow_mutate hs hFocus (fun F' hsPart => ⟨(), hHelper F' hsPart⟩)
  exact hsRes

/-- Magic-wand mutable borrow on a **nested struct field** (`outer.inner.val`), mutating it
through a helper spec and reassembling the entire outer struct in 1 step! -/
theorem test_wand_borrow_nested_struct
    (tags : TypeEnv) (m m' : Mem) (b : BlockId) (bm : BlockMeta) (F : Heaplet)
    (outerHdr innerTag innerVal innerVal' : BitVec 32)
    (hHelper : ∀ F',
      PCMSt m (BlockInfo b bm ∗ PointsTo tags b (0 + 4 + 4) Frac.full (.int .u32) (.int .u32 innerVal)) F' →
      PCMSt m' (BlockInfo b bm ∗ PointsTo tags b (0 + 4 + 4) Frac.full (.int .u32) (.int .u32 innerVal')) F')
    (hs : PCMSt m
      (BlockInfo b bm ∗
        StructFields tags b 0 Frac.full
          [ ("outerHdr", 0, .scalar (.int .u32) (.int .u32 outerHdr)),
            ("inner", 4, .nested
              [ ("tag", 0, .scalar (.int .u32) (.int .u32 innerTag)),
                ("val", 4, .scalar (.int .u32) (.int .u32 innerVal)) ]) ]) F) :
    PCMSt m'
      (BlockInfo b bm ∗
        StructFields tags b 0 Frac.full
          [ ("outerHdr", 0, .scalar (.int .u32) (.int .u32 outerHdr)),
            ("inner", 4, .nested
              [ ("tag", 0, .scalar (.int .u32) (.int .u32 innerTag)),
                ("val", 4, .scalar (.int .u32) (.int .u32 innerVal')) ]) ]) F := by
  have hBorrow := StructFields_focus_nested_wand (tags := tags) (b := b) (o := 0) (q := Frac.full)
    (outer := [ ("outerHdr", 0, .scalar (.int .u32) (.int .u32 outerHdr)),
                ("inner", 4, .nested
                  [ ("tag", 0, .scalar (.int .u32) (.int .u32 innerTag)),
                    ("val", 4, .scalar (.int .u32) (.int .u32 innerVal)) ]) ])
    (outerName := "inner") (innerName := "val") rfl rfl
  have hFocus :
      BlockInfo b bm ∗
        StructFields tags b 0 Frac.full
          [ ("outerHdr", 0, .scalar (.int .u32) (.int .u32 outerHdr)),
            ("inner", 4, .nested
              [ ("tag", 0, .scalar (.int .u32) (.int .u32 innerTag)),
                ("val", 4, .scalar (.int .u32) (.int .u32 innerVal)) ]) ] ⊢
      (BlockInfo b bm ∗ PointsTo tags b (0 + 4 + 4) Frac.full (.int .u32) (.int .u32 innerVal)) ∗
      pforall fun (_ : Unit) =>
        (BlockInfo b bm ∗ PointsTo tags b (0 + 4 + 4) Frac.full (.int .u32) (.int .u32 innerVal')) -∗
        (BlockInfo b bm ∗
          StructFields tags b 0 Frac.full
            [ ("outerHdr", 0, .scalar (.int .u32) (.int .u32 outerHdr)),
              ("inner", 4, .nested
                [ ("tag", 0, .scalar (.int .u32) (.int .u32 innerTag)),
                  ("val", 4, .scalar (.int .u32) (.int .u32 innerVal')) ]) ]) := by
    refine (psep_mono_right hBorrow).trans ?_
    refine (psep_assoc _ _ _).mpr.trans ?_
    refine psep_mono_right (pforall_intro fun _ => pwand_intro ?_)
    refine (psep_left_comm _ _ _).mp.trans ?_
    exact psep_mono_right ((psep_mono_left (pforall_elim (FieldVal.scalar (.int .u32) (.int .u32 innerVal')))).trans (pwand_mp _ _))
  obtain ⟨_, hsRes⟩ := PCMSt.borrow_mutate hs hFocus (fun F' hsPart => ⟨(), hHelper F' hsPart⟩)
  exact hsRes

/-- End-to-end concrete lifecycle: `alloc` a fresh 8-byte RW heap block → split into `[0, 4)`
and `[4, 8)` → mutate `[0, 4)` → re-merge → `free` back to the original owned state `P`! -/
theorem test_alloc_split_mutate_free_lifecycle
    (m : Mem) (P : PProp) (F : Heaplet)
    (baseAddr : UInt64) (hba : baseAddr.toNat % 8 = 0)
    (hs : PCMSt m P F) :
    let res := m.alloc 8 8 .rw .heap baseAddr (fun _ => .byte 0) (by decide) (by decide) hba
    let bid := res.1
    let m1 := res.2
    ∃ m2 m3,
      m1.writeBytes bid (Int64.ofInt 0) [.byte 1, .byte 2, .byte 3, .byte 4] = some m2 ∧
      m2.readBytes bid (Int64.ofInt 4) 4 = some [.byte 0, .byte 0, .byte 0, .byte 0] ∧
      m2.free bid = some m3 ∧
      PCMSt m3 P F := by
  intro res bid m1
  have hsAlloc := PCMSt.alloc hs 8 8 .rw .heap baseAddr (fun _ => .byte 0) (by decide) (by decide) hba
  have hInitEq : (List.range 8).map (fun _ => MemByte.byte 0) =
      [.byte 0, .byte 0, .byte 0, .byte 0] ++ [.byte 0, .byte 0, .byte 0, .byte 0] := rfl
  let bm : BlockMeta := ⟨8, 8, .rw, .heap, baseAddr⟩
  have hsSplit : PCMSt m1
      (BlockInfo bid bm ∗
        PointsToRaw bid 0 Frac.full [.byte 0, .byte 0, .byte 0, .byte 0] ∗
        PointsToRaw bid 4 Frac.full [.byte 0, .byte 0, .byte 0, .byte 0] ∗
        Dealloc bid 8 .heap ∗ P) F := by
    refine hsAlloc.conseq ?_
    rw [hInitEq]
    have hSp := (PointsToRaw_append bid 0 Frac.full
      [.byte 0, .byte 0, .byte 0, .byte 0] [.byte 0, .byte 0, .byte 0, .byte 0]).mp
    have hStep : Dealloc bid 8 .heap ∗ BlockInfo bid bm ∗
        PointsToRaw bid 0 Frac.full ([.byte 0, .byte 0, .byte 0, .byte 0] ++ [.byte 0, .byte 0, .byte 0, .byte 0]) ∗ P ⊢
        Dealloc bid 8 .heap ∗ BlockInfo bid bm ∗
        (PointsToRaw bid 0 Frac.full [.byte 0, .byte 0, .byte 0, .byte 0] ∗
         PointsToRaw bid 4 Frac.full [.byte 0, .byte 0, .byte 0, .byte 0]) ∗ P :=
      psep_mono_right (psep_mono_right (psep_mono_left hSp))
    refine hStep.trans ?_
    pcm_cancel
  obtain ⟨m2, hwb, hs2⟩ := PCMSt.writeBytes hsSplit (bs' := [.byte 1, .byte 2, .byte 3, .byte 4]) rfl rfl (by decide)
  have hReadHi : m2.readBytes bid (Int64.ofInt 4) 4 = some [.byte 0, .byte 0, .byte 0, .byte 0] := by
    have hsHi : ∃ Fr, PCMSt m2 (PointsToRaw bid 4 Frac.full [.byte 0, .byte 0, .byte 0, .byte 0] ∗ Fr) F := by
      pcm_frame
    obtain ⟨_, h⟩ := hsHi
    exact PCMSt.readBytes h (by decide)
  have hsMerged : PCMSt m2
      (Dealloc bid 8 .heap ∗
        PointsToRaw bid 0 Frac.full ([.byte 1, .byte 2, .byte 3, .byte 4] ++ [.byte 0, .byte 0, .byte 0, .byte 0]) ∗
        (BlockInfo bid bm ∗ P)) F := by
    have hPre : PCMSt m2
        (Dealloc bid 8 .heap ∗
          (PointsToRaw bid 0 Frac.full [.byte 1, .byte 2, .byte 3, .byte 4] ∗
           PointsToRaw bid 4 Frac.full [.byte 0, .byte 0, .byte 0, .byte 0]) ∗
          (BlockInfo bid bm ∗ P)) F := by
      refine hs2.conseq ?_
      pcm_cancel
    refine hPre.conseq ?_
    exact psep_mono_right (psep_mono_left (PointsToRaw_append bid 0 Frac.full
      [.byte 1, .byte 2, .byte 3, .byte 4] [.byte 0, .byte 0, .byte 0, .byte 0]).mpr)
  obtain ⟨m3, hfree, hs3⟩ := PCMSt.free hsMerged rfl
  -- Drop duplicable `BlockInfo bid bm` from the owned heaplet into the concrete frame / discard
  obtain ⟨h, ⟨hM, hP, hcMP, rfl, rfl, hp⟩, hH⟩ := hs3
  exact ⟨m2, m3, hwb, hReadHi, hfree, ⟨hP, hp, hH.drop_left hcMP⟩⟩

/-- Partial `pcm_cancel` leaves only the clean unmatched residual entailment `L_rem ⊢ R_rem`. -/
theorem test_partial_cancel_residual (A B C D X Y : PProp) (hXY : X ⊢ Y) :
    (D ∗ A ∗ X ∗ C ∗ B) ⊢ (B ∗ Y ∗ D ∗ A ∗ C) := by
  pcm_cancel
  exact hXY

/-! ## 6. Large-Heap AC Cancellation & Frame Inference (28 Atoms — Zero 16-Atom Cliff!) -/

/-- AC-canceling 28 atoms in scrambled order in a single `pcm_cancel` call (far beyond the legacy 16-atom cliff!). -/
theorem test_large_heap_cancel_28
    (A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13
     A14 A15 A16 A17 A18 A19 A20 A21 A22 A23 A24 A25 A26 A27 : PProp) :
    A27 ∗ A14 ∗ A3 ∗ A20 ∗ A8 ∗ A0 ∗ A25 ∗ A11 ∗ A17 ∗ A5 ∗
    A22 ∗ A1 ∗ A19 ∗ A10 ∗ A26 ∗ A6 ∗ A15 ∗ A2 ∗ A24 ∗ A12 ∗
    A18 ∗ A7 ∗ A21 ∗ A4 ∗ A16 ∗ A9 ∗ A23 ∗ A13
    ⊢
    A0 ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗
    A10 ∗ A11 ∗ A12 ∗ A13 ∗ A14 ∗ A15 ∗ A16 ∗ A17 ∗ A18 ∗ A19 ∗
    A20 ∗ A21 ∗ A22 ∗ A23 ∗ A24 ∗ A25 ∗ A26 ∗ A27 := by
  pcm_cancel

/-- AC frame inference across a 28-atom heap: extracts 6 scattered atoms including
duplicable `BlockInfo` (retained in `?Frame`) and a `half` share split from a `full` atom! -/
theorem test_large_heap_frame_28
    (b : BlockId) (bm : BlockMeta) (bs : List MemByte)
    (A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13
     A14 A15 A16 A17 A18 A19 A20 A21 A22 A23 A24 A25 : PProp) :
    ∃ Frame,
      (A25 ∗ A12 ∗ A4 ∗ BlockInfo b bm ∗ A19 ∗ A7 ∗ A0 ∗ A22 ∗ A15 ∗ A9 ∗
       A2 ∗ A18 ∗ PointsToRaw b 0 Frac.full bs ∗ A11 ∗ A24 ∗ A6 ∗ A14 ∗ A1 ∗ A20 ∗ A8 ∗
       A17 ∗ A3 ∗ A23 ∗ A10 ∗ A5 ∗ A16 ∗ A21 ∗ A13)
      ⊢
      (BlockInfo b bm ∗ PointsToRaw b 0 Frac.half bs ∗ A0 ∗ A13 ∗ A25 ∗ A7) ∗ Frame := by
  pcm_frame

/-- AC cancellation across `psepList` with 26 atoms! -/
theorem test_psepList_cancel_26
    (A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12
     A13 A14 A15 A16 A17 A18 A19 A20 A21 A22 A23 A24 A25 : PProp) :
    psepList [A25, A24, A23, A22, A21, A20, A19, A18, A17, A16, A15, A14, A13,
              A12, A11, A10, A9, A8, A7, A6, A5, A4, A3, A2, A1, A0]
    ⊣⊢
    psepList [A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12,
              A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25] := by
  pcm_cancel

/-- `pcm_frame` verifies exact inferred frame equality when splitting `full` → `half`
and preserving duplicable `BlockInfo`. -/
theorem test_frame_exact_remainder
    (b : BlockId) (bm : BlockMeta) (bs : List MemByte) (X Y : PProp) :
    (X ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full bs ∗ Y) ⊢
      (BlockInfo b bm ∗ PointsToRaw b 0 Frac.half bs) ∗
      (PointsToRaw b 0 Frac.half bs ∗ BlockInfo b bm ∗ X ∗ Y) := by
  pcm_cancel

/-! ## 7. Pure VC Backend (`omega`, `grind`, `bv_decide`) & Legacy `PMem` Bridge -/

theorem test_pcm_pure_omega (a b : Nat) (h : a + 4 ≤ b) : pemp ⊢ ⌜a + 2 < b⌝ := by
  pcm_pure

theorem test_pcm_pure_grind (f : Nat → Nat) (x y : Nat) (h1 : x = y) (h2 : f y = 42) :
    pemp ⊢ ⌜f x = 42⌝ := by
  pcm_pure

theorem test_pcm_pure_bv_decide (x y : BitVec 32) :
    pemp ⊢ ⌜((x ^^^ y) ^^^ y) = x ∧ ((x &&& 0xFF#32) ||| (x &&& ~~~0xFF#32)) = x⌝ := by
  pcm_pure

/-- Legacy whole-block `C99.Logic.St` embeds losslessly into `PCMSt`. -/
theorem test_legacy_pmem_bridge {m : Mem} {A B : C99.Logic.HProp} {F : C99.Logic.PMem}
    (hS : C99.Logic.St m [A, B] F) :
    PCMSt m (embedHProp B ∗ embedHProp A) (Heaplet.ofPMem F) := by
  have hP := embedHProp_st hS
  refine hP.conseq ?_
  simp only [List.map]
  pcm_cancel

end SepLogic.PCM.Tests
