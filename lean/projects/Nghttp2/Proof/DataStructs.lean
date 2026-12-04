import Nghttp2.Proof.Simple
import Nghttp2.Proof.StructReturn

/-!
# Verified Safety & Termination Proofs for `rcbuf`, `pq`, `queue`, `map`, `hd_huffman` (`Nghttp2.Proof.DataStructs`)

Proves 10 exported APIs across 5 zero-global translation units on the real linked program
(`Nghttp2.Proof.linked`) using `SepLogic.PCM` + `LoopFreeTerm`:
- `lib/nghttp2_rcbuf.c` (2 public `nghttp2.h` APIs): `nghttp2_rcbuf_incref`, `nghttp2_rcbuf_is_static`
- `lib/nghttp2_pq.c` (3 APIs): `nghttp2_pq_top`, `nghttp2_pq_empty`, `nghttp2_pq_size`
- `lib/nghttp2_queue.c` (1 API): `nghttp2_queue_empty`
- `lib/nghttp2_map.c` (2 APIs): `nghttp2_map_clear`, `nghttp2_map_size`
- `lib/nghttp2_hd_huffman.c` (2 APIs): `nghttp2_hd_huff_decode_context_init`,
  `nghttp2_hd_huff_decode_failure_state`
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace Nghttp2.Proof.DataStructs

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic VCGen.Call SepLogic.PCM
open Nghttp2.Spec Nghttp2.Proof Nghttp2.Proof.PCM Nghttp2.Proof.Callbacks
open Nghttp2.Proof.Simple Nghttp2.Proof.LoopFreeTerm
open Nghttp2.Lib.Rcbuf Nghttp2.Lib.Pq Nghttp2.Lib.Queue Nghttp2.Lib.Map Nghttp2.Lib.HdHuffman

/-! ## 0. Shared Typedefs, Multi-Slice `frameHalfPCM` Builders & `memset` Rule -/

private abbrev u8Td : CTy := .typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))
private abbrev u16Td : CTy := .typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))
private abbrev i32Td : CTy := .typedef "int32_t" (.typedef "__int32_t" (.int .i32))
private abbrev u64Td : CTy := .typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))
private abbrev sizeTd : CTy := .typedef "size_t" (.int .u64)

private abbrev rcbufTy : CTy := .typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")
private abbrev pqTy : CTy := match pqTU_fn_nghttp2_pq_top.params with
  | [⟨_, .ptr t⟩] => t | _ => .void
private abbrev pqEntryTy : CTy := match pqTU_fn_nghttp2_pq_top.retTy with
  | .ptr t => t | _ => .void
private abbrev queueTy : CTy := match queueTU_fn_nghttp2_queue_empty.params with
  | [⟨_, .ptr t⟩] => t | _ => .void
private abbrev queueCellTy : CTy := .typedef "nghttp2_queue_cell" (.structTy "nghttp2_queue_cell")
private abbrev mapTy : CTy := .typedef "nghttp2_map" (.structTy "nghttp2_map")
private abbrev huffCtxTy : CTy := match hdHuffmanTU_fn_nghttp2_hd_huff_decode_context_init.params with
  | [⟨_, .ptr t⟩] => t | _ => .void

/-- `1/8` fraction: up to 4 arbitrary (even overlapping!) RO slices sum to `≤ 1/2`,
always compatible with `frameHalfPCM m allowed`! -/
def frac8 : Frac := Frac.halfOf (Frac.halfOf Frac.half)

theorem bv64_ofInt_toNat (x : BitVec 64) : BitVec.ofInt 64 (x.toNat : Int) = x := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _

theorem bv32_ofInt_toInt (x : BitVec 32) : BitVec.ofInt 32 x.toInt = x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by have := x.le_toInt; omega) (by have := x.toInt_lt; omega)

theorem evalIntBinary_eq_i32_neg1 (v : BitVec 32) :
    evalIntBinary .eq (.int .i32 v) (.int .i32 (-1#32)) =
      some (.int .i32 (if v.toInt == -1 then 1#32 else 0#32), .int .i32) := by
  change some (Val.int .i32 (if cmpOrd .eq (BitVec.ofInt 32 v.toInt).toInt
    (BitVec.ofInt 32 (-1#32 : BitVec 32).toInt).toInt then 1#32 else 0#32), CTy.int .i32) = _
  rw [bv32_ofInt_toInt, show (BitVec.ofInt 32 (-1#32 : BitVec 32).toInt).toInt = (-1 : Int) from rfl]
  simp only [cmpOrd]
  by_cases h : v.toInt = -1 <;> simp [h]

theorem evalIntBinary_eq_u64_zero (x : BitVec 64) :
    evalIntBinary .eq (.int .u64 x) (ofIntCast .i32 0) =
      some (.int .i32 (if x.toNat == 0 then 1#32 else 0#32), .int .i32) := by
  change some (Val.int .i32 (if cmpOrd .eq ((BitVec.ofInt 64 (x.toNat : Int)).toNat : Int)
    ((BitVec.ofInt 64 (0#32 : BitVec 32).toInt).toNat : Int) then 1#32 else 0#32), CTy.int .i32) = _
  rw [bv64_ofInt_toNat, show (BitVec.ofInt 64 (0#32 : BitVec 32).toInt).toNat = 0 from rfl]
  simp only [cmpOrd]
  by_cases h : x.toNat = 0 <;> simp [h]

theorem evalIntBinary_eq_u16_256 (v : BitVec 16) :
    evalIntBinary .eq (.int .u16 v) (ofIntCast .i32 256) =
      some (.int .i32 (if v.toNat == 256 then 1#32 else 0#32), .int .i32) := by
  have hvInt : (BitVec.ofInt 32 (v.toNat : Int)).toInt = (v.toNat : Int) := by
    rw [BitVec.toInt_ofInt]; have := v.isLt; exact Int.bmod_eq_of_le (by omega) (by omega)
  change some (Val.int .i32 (if cmpOrd .eq (BitVec.ofInt 32 (v.toNat : Int)).toInt
    (BitVec.ofInt 32 (256#32 : BitVec 32).toInt).toInt then 1#32 else 0#32), CTy.int .i32) = _
  rw [hvInt, show (BitVec.ofInt 32 (256#32 : BitVec 32).toInt).toInt = (256 : Int) from rfl]
  simp only [cmpOrd]
  by_cases h : v.toNat = 256
  · simp [h]
  · have h' : ¬((v.toNat : Int) = 256) := by omega
    simp [h, h']

theorem int64_eq_ofNat {off : Int64} (hlo : 0 ≤ off.toInt) :
    off = Int64.ofInt (off.toInt.toNat : Int) := by
  rw [Int.toNat_of_nonneg hlo]
  cases off with | ofUInt64 u =>
    cases u with | ofBitVec bv =>
      change Int64.ofUInt64 ⟨bv⟩ = Int64.ofUInt64 ⟨BitVec.ofInt 64 bv.toInt⟩
      congr 2; exact BitVec.ofInt_toInt.symm

theorem PCMSt.readVal_rw {m : Mem} {tags : TypeEnv} {b o : Nat} {ty : CTy} {v : Val}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (PointsToRW tags b o ty v ∗ R) F) :
    readVal tags m b (Int64.ofInt (o : Int)) ty = some v := by
  obtain ⟨bm, hs1⟩ := hs.elim_exists_sep
  have hs2 : PCMSt m (⌜bm.perm = .rw⌝ ∗ (BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v ∗ R)) F :=
    hs1.conseq (by
      calc (⌜bm.perm = .rw⌝ ∗ BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v) ∗ R
          ⊢ ⌜bm.perm = .rw⌝ ∗ ((BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v) ∗ R) := (psep_assoc _ _ _).mp
        _ ⊢ ⌜bm.perm = .rw⌝ ∗ (BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v ∗ R) :=
            psep_mono_right (psep_assoc _ _ _).mp)
  exact PCMSt.readVal hs2.elim_pure_left.2.drop_left

theorem PCMSt.blockMeta_eq_of_blocks {m : Mem} {b : BlockId} {bm : BlockMeta} {blk : Block}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (BlockInfo b bm ∗ R) F) (hb : m.blocks b = some blk) :
    BlockMeta.ofBlock blk = bm := by
  obtain ⟨h, ⟨h1, h2, hc, rfl, rfl, _⟩, hcF, hv⟩ := hs
  have hv1 := ((Heaplet.ValidIn.op_iff hc).mp ((Heaplet.ValidIn.op_iff hcF).mp hv).1).1
  exact (hv1.2.1 b bm (by simp [Heaplet.metaOnly])).2 blk hb

theorem ptr_of_readField_isSome {tags : TypeEnv} {m : Mem} {p : Val} {tag fld : String}
    (h : (readField? tags m p tag fld).isSome) : ∃ b off, p = .ptr b off := by
  rcases p with _ | _ | _ | ⟨b, off⟩ | _ | _ | _
  all_goals first | exact ⟨b, off, rfl⟩ | simp [readField?] at h

theorem ptr_of_readField_eq_some {tags : TypeEnv} {m : Mem} {p : Val} {tag fld : String} {v : Val}
    (h : readField? tags m p tag fld = some v) : ∃ b off, p = .ptr b off :=
  ptr_of_readField_isSome (by rw [h]; rfl)

theorem valHasCTy_size_ret (bv : BitVec 64) : ValHasCTy sizeTd (.int .u64 bv) := ⟨bv, rfl⟩

/-- Single slice heaplet `metaOnly b bm ∘ bytesSlice b o q (blkSlice blk o len)`. -/
def sliceHeaplet (b : BlockId) (blk : Block) (o : Nat) (q : Frac) (len : Nat) : Heaplet :=
  Heaplet.op (Heaplet.metaOnly b (BlockMeta.ofBlock blk))
    (Heaplet.bytesSlice b o q (blkSlice blk o len))

theorem sliceHeaplet_sat (b : BlockId) (blk : Block) (o : Nat) (q : Frac) (len : Nat) :
    (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o q (blkSlice blk o len))
      (sliceHeaplet b blk o q len) := by
  refine ⟨Heaplet.metaOnly b (BlockMeta.ofBlock blk),
    Heaplet.bytesSlice b o q (blkSlice blk o len), ?_, rfl, rfl, rfl⟩
  exact ⟨(fun _ _ _ _ _ e _ => by cases e), (fun _ _ _ _ e => by cases e), fun _ => Or.inl rfl⟩

theorem sliceHeaplet_validIn {m : Mem} {b : BlockId} {blk : Block} {o : Nat} {q : Frac} {len : Nat}
    (hb : m.blocks b = some blk) (hhi : o + len ≤ blk.size) :
    Heaplet.ValidIn m (sliceHeaplet b blk o q len) := by
  have hc : Heaplet.Compat (Heaplet.metaOnly b (BlockMeta.ofBlock blk))
      (Heaplet.bytesSlice b o q (blkSlice blk o len)) :=
    ⟨(fun _ _ _ _ _ e _ => by cases e), (fun _ _ _ _ e => by cases e), fun _ => Or.inl rfl⟩
  refine (Heaplet.ValidIn.op_iff hc).mpr ⟨?_, ?_⟩
  · refine ⟨(fun _ _ _ _ e => by cases e), ?_, (fun _ _ _ e => by cases e)⟩
    intro x bm e
    by_cases hxb : x = b
    · subst hxb; simp only [Heaplet.metaOnly, ↓reduceIte, Option.some.injEq] at e
      refine ⟨Nat.lt_of_not_le (fun hle => by rw [m.fresh x hle] at hb; cases hb), ?_⟩
      intro blk' hb'; rw [hb, Option.some.injEq] at hb'; subst hb'; exact e
    · simp [Heaplet.metaOnly, hxb] at e
  · refine ⟨?_, (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
    intro x i q' v e
    simp only [Heaplet.bytesSlice, blkSlice_length] at e
    split at e
    · next hc' =>
      obtain ⟨hxb, hlo, hhi'⟩ := hc'; subst hxb
      injection e with hpv; simp only [Prod.mk.injEq] at hpv; obtain ⟨_, hveq⟩ := hpv
      refine ⟨blk, hb, by omega, ?_⟩
      rw [← hveq]; simp [blkSlice, Nat.add_sub_cancel' (by omega : o ≤ i)]
    · cases e

theorem sliceHeaplet_bytes_eq {b : BlockId} {blk : Block} {o : Nat} {q : Frac} {len : Nat}
    {p : BlockId × Nat} {q' : Frac} {v : MemByte}
    (he : (sliceHeaplet b blk o q len).bytes p = some (q', v)) :
    p.1 = b ∧ o ≤ p.2 ∧ p.2 < o + len ∧ q' = q ∧ v = blk.bytes p.2 := by
  simp only [sliceHeaplet, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice, blkSlice_length] at he
  split at he
  · next hc =>
    obtain ⟨h1, h2, h3⟩ := hc
    injection he with hpv; simp only [Prod.mk.injEq] at hpv; obtain ⟨rfl, rfl⟩ := hpv
    refine ⟨h1, h2, h3, rfl, ?_⟩
    simp [blkSlice, Nat.add_sub_cancel' h2]
  · cases he

theorem sliceHeaplet_meta_eq {b : BlockId} {blk : Block} {o : Nat} {q : Frac} {len : Nat}
    {x : BlockId} {bm : BlockMeta}
    (he : (sliceHeaplet b blk o q len).blockMeta x = some bm) :
    x = b ∧ bm = BlockMeta.ofBlock blk := by
  simp only [sliceHeaplet, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice] at he
  by_cases hxb : x = b
  · subst hxb; simp only [↓reduceIte, Option.some.injEq] at he; exact ⟨rfl, he.symm⟩
  · simp [hxb] at he

/-- Extract `(o, hEq, PointsTo)` at arbitrary `off : Int64` from `readVal tags m b off ty = some v`. -/
theorem of_frameHalf_readVal_half {tags : TypeEnv} {m : Mem} {allowed : BlockSet}
    {b : BlockId} {off : Int64} {ty : CTy} {sk : ScalarKind} {v : Val}
    (hsk : scalarKind? ty = some sk)
    (hrd : readVal tags m b off ty = some v) :
    ∃ o : Nat, off = Int64.ofInt (o : Int) ∧ o + sizeofTy tags ty < ptrDiffLimit ∧
      PCMSt m (PointsTo tags b o Frac.half ty v) (frameHalfPCM m allowed) := by
  obtain ⟨blk, bs, hb, hlo, hhi, hal, hrb, henc⟩ := readVal_to_raw hsk hrd
  have hsz : bs.length = sizeofTy tags ty := (encodeTyped?_length tags henc).1
  let o := off.toInt.toNat
  have hlim : o + sizeofTy tags ty < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega : o + sizeofTy tags ty ≤ blk.size) blk.sizeLt
  have hoff : off = Int64.ofInt (o : Int) := int64_eq_ofNat hlo
  have hhrd : readVal tags m b (Int64.ofInt (o : Int)) ty = some v := hoff ▸ hrd
  have hraw : PCMSt m (BlockInfo b (BlockMeta.ofBlock blk) ∗
      PointsToRaw b o Frac.half (blkSlice blk o (sizeofTy tags ty))) (frameHalfPCM m allowed) := by
    let h1 := sliceHeaplet b blk o Frac.half (sizeofTy tags ty)
    have hcF : Heaplet.Compat h1 (frameHalfPCM m allowed) := by
      refine ⟨?_, ?_, fun _ => Or.inl rfl⟩
      · intro p q1 v1 q2 v2 e1 e2
        obtain ⟨hpb, _, _, hq1, hv1⟩ := sliceHeaplet_bytes_eq e1
        by_cases hall : allowed p.1
        · simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hall] at e2
        · have hfo : C99.Logic.frameOutside m allowed p.1 = some blk := by
            rw [C99.Logic.frameOutside_of_not_allowed hall, hpb, hb]
          simp only [frameHalfPCM, hfo] at e2
          split at e2
          · injection e2 with hpv; simp only [Prod.mk.injEq] at hpv
            obtain ⟨rfl, rfl⟩ := hpv; rw [hq1, hv1]; exact ⟨by decide, rfl⟩
          · cases e2
      · intro x m1 m2 e1 e2
        obtain ⟨rfl, rfl⟩ := sliceHeaplet_meta_eq e1
        by_cases hall : allowed x
        · simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hall] at e2
        · simp only [frameHalfPCM, C99.Logic.frameOutside_of_not_allowed hall, hb,
            Option.map_some, Option.some.injEq] at e2; exact e2
    exact ⟨h1, sliceHeaplet_sat .., hcF,
      (Heaplet.ValidIn.op_iff hcF).mpr ⟨sliceHeaplet_validIn hb (by omega), validIn_frameHalfPCM m allowed⟩⟩
  exact ⟨o, hoff, hlim, hraw.conseq (raw_pointsTo_of_readVal_gen hsk hb hlim hhrd)⟩

/-- Combine ANY list of pairwise byte-disjoint `(b, blk, o, q, len)` slices with `frameHalfPCM m allowed`. -/
abbrev MultiSliceEntry := BlockId × Block × Nat × Frac × Nat

def multiSliceDisjoint (xs : List MultiSliceEntry) : Prop :=
  match xs with
  | [] => True
  | (b1, _, o1, _, l1) :: rest =>
    (∀ e ∈ rest, b1 = e.1 → o1 + l1 ≤ e.2.2.1 ∨ e.2.2.1 + e.2.2.2.2 ≤ o1) ∧
    multiSliceDisjoint rest

def multiSliceProp : List MultiSliceEntry → PProp
  | [] => pemp
  | (b, blk, o, q, l) :: rest =>
    (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o q (blkSlice blk o l)) ∗
    multiSliceProp rest

private def multiSliceHeap : List MultiSliceEntry → Heaplet
  | [] => Heaplet.empty
  | (b, blk, o, q, l) :: rest =>
    Heaplet.op (sliceHeaplet b blk o q l) (multiSliceHeap rest)

private theorem multiSliceHeap_dealloc_none (xs : List MultiSliceEntry) (b : BlockId) :
    (multiSliceHeap xs).dealloc b = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨b1, blk1, o1, q1, l1⟩
    simp [multiSliceHeap, sliceHeaplet, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice, ih]

private theorem multiSliceHeap_meta_mem {m : Mem} {xs : List MultiSliceEntry}
    (hblks : ∀ e ∈ xs, m.blocks e.1 = some e.2.1) {x : BlockId} {bm : BlockMeta}
    (he : (multiSliceHeap xs).blockMeta x = some bm) :
    ∃ blk, m.blocks x = some blk ∧ bm = BlockMeta.ofBlock blk := by
  induction xs with
  | nil => cases he
  | cons hd tl ih =>
    rcases hd with ⟨b1, blk1, o1, q1, l1⟩
    simp only [multiSliceHeap, Heaplet.op] at he
    cases hm1 : (sliceHeaplet b1 blk1 o1 q1 l1).blockMeta x with
    | some bm1 =>
      rw [hm1, Option.some.injEq] at he; subst he
      obtain ⟨rfl, rfl⟩ := sliceHeaplet_meta_eq hm1
      exact ⟨blk1, hblks _ (List.Mem.head _), rfl⟩
    | none =>
      rw [hm1] at he
      exact ih (fun e he' => hblks e (List.Mem.tail _ he')) he

private theorem multiSliceHeap_bytes_mem {m : Mem} {xs : List MultiSliceEntry}
    (hblks : ∀ e ∈ xs, m.blocks e.1 = some e.2.1 ∧ e.2.2.1 + e.2.2.2.2 ≤ e.2.1.size)
    (hdisj : multiSliceDisjoint xs)
    {p : BlockId × Nat} {q : Frac} {v : MemByte}
    (he : (multiSliceHeap xs).bytes p = some (q, v)) :
    ∃ e ∈ xs, p.1 = e.1 ∧ e.2.2.1 ≤ p.2 ∧ p.2 < e.2.2.1 + e.2.2.2.2 ∧
      q = e.2.2.2.1 ∧ v = e.2.1.bytes p.2 := by
  induction xs generalizing p q v with
  | nil => cases he
  | cons hd tl ih =>
    rcases hd with ⟨b1, blk1, o1, q1, l1⟩
    obtain ⟨hdisj1, hdisjTl⟩ := hdisj
    simp only [multiSliceHeap, Heaplet.op] at he
    rcases p with ⟨pb, pi⟩
    cases he1 : (sliceHeaplet b1 blk1 o1 q1 l1).bytes (pb, pi) with
    | some pv1 =>
      obtain ⟨q1', v1'⟩ := pv1
      obtain ⟨hpb1, hlo, hhi, hq1, hv1⟩ := sliceHeaplet_bytes_eq he1
      dsimp only at hpb1 hlo hhi; subst hpb1 hq1 hv1
      cases he2 : (multiSliceHeap tl).bytes (pb, pi) with
      | none =>
        rw [he1, he2, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨_, List.Mem.head _, rfl, hlo, hhi, rfl, rfl⟩
      | some pv2 =>
        obtain ⟨q2', v2'⟩ := pv2
        obtain ⟨e, heMem, hpb, hlo2, hhi2, _, _⟩ :=
          ih (fun e h => hblks e (List.Mem.tail _ h)) hdisjTl he2
        dsimp only at hpb hlo2 hhi2
        have hd' := hdisj1 e heMem hpb
        omega
    | none =>
      rw [he1] at he
      obtain ⟨e, heMem, hrest⟩ := ih (fun e h => hblks e (List.Mem.tail _ h)) hdisjTl he
      exact ⟨e, List.Mem.tail _ heMem, hrest⟩

theorem of_frameHalf_multi_raw {m : Mem} {allowed : BlockSet} (xs : List MultiSliceEntry)
    (hblks : ∀ e ∈ xs, m.blocks e.1 = some e.2.1 ∧ e.2.2.1 + e.2.2.2.2 ≤ e.2.1.size ∧
      (e.2.2.2.1 = Frac.half ∨ allowed e.1))
    (hdisj : multiSliceDisjoint xs) :
    PCMSt m (multiSliceProp xs) (frameHalfPCM m allowed) := by
  have hsat_valid :
      (multiSliceProp xs) (multiSliceHeap xs) ∧ Heaplet.ValidIn m (multiSliceHeap xs) := by
    induction xs with
    | nil =>
      refine ⟨rfl, ⟨(fun _ _ _ _ e => by cases e), (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩⟩
    | cons hd tl ih =>
      rcases hd with ⟨b1, blk1, o1, q1, l1⟩
      obtain ⟨hdisj1, hdisjTl⟩ := hdisj
      have ⟨hb1, hhi1, _⟩ := hblks _ (List.Mem.head _)
      obtain ⟨hsatTl, hvalTl⟩ := ih (fun e h => hblks e (List.Mem.tail _ h)) hdisjTl
      have hc : Heaplet.Compat (sliceHeaplet b1 blk1 o1 q1 l1) (multiSliceHeap tl) := by
        refine ⟨?_, ?_, fun _ => Or.inr (multiSliceHeap_dealloc_none tl _)⟩
        · intro ⟨pb, pi⟩ q1' v1' q2' v2' e1 e2
          obtain ⟨hpb1, hlo1, hhi1', _, _⟩ := sliceHeaplet_bytes_eq e1
          dsimp only at hpb1 hlo1 hhi1'; subst hpb1
          obtain ⟨e, heMem, hpb, hlo2, hhi2, _, _⟩ :=
            multiSliceHeap_bytes_mem (fun e h => ⟨(hblks e (List.Mem.tail _ h)).1, (hblks e (List.Mem.tail _ h)).2.1⟩)
              hdisjTl e2
          dsimp only at hpb hlo2 hhi2
          have := hdisj1 e heMem hpb; omega
        · intro x m1 m2 e1 e2
          obtain ⟨rfl, rfl⟩ := sliceHeaplet_meta_eq e1
          obtain ⟨blk', hb', rfl⟩ :=
            multiSliceHeap_meta_mem (fun e h => (hblks e (List.Mem.tail _ h)).1) e2
          rw [hb1, Option.some.injEq] at hb'; subst hb'; rfl
      refine ⟨⟨sliceHeaplet b1 blk1 o1 q1 l1, multiSliceHeap tl, hc, rfl,
        sliceHeaplet_sat b1 blk1 o1 q1 l1, hsatTl⟩,
        (Heaplet.ValidIn.op_iff hc).mpr ⟨sliceHeaplet_validIn hb1 hhi1, hvalTl⟩⟩
  have hcF : Heaplet.Compat (multiSliceHeap xs) (frameHalfPCM m allowed) := by
    refine ⟨?_, ?_, fun b => Or.inl (multiSliceHeap_dealloc_none xs b)⟩
    · intro p q1 v1 q2 v2 e1 e2
      obtain ⟨e, heMem, hpb, hlo, hhi, rfl, rfl⟩ :=
        multiSliceHeap_bytes_mem (fun e h => ⟨(hblks e h).1, (hblks e h).2.1⟩) hdisj e1
      obtain ⟨hb, _, hq⟩ := hblks e heMem
      by_cases hall : allowed p.1
      · simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hall] at e2
      · rcases hq with hqh | ha
        · rw [hqh]
          have hfo : C99.Logic.frameOutside m allowed p.1 = some e.2.1 := by
            rw [C99.Logic.frameOutside_of_not_allowed hall, hpb, hb]
          simp only [frameHalfPCM, hfo] at e2
          split at e2
          · injection e2 with hpv; simp only [Prod.mk.injEq] at hpv
            obtain ⟨rfl, rfl⟩ := hpv
            exact ⟨by decide, rfl⟩
          · cases e2
        · exact False.elim (hall (hpb ▸ ha))
    · intro x m1 m2 e1 e2
      obtain ⟨blk, hbx, rfl⟩ := multiSliceHeap_meta_mem (fun e h => (hblks e h).1) e1
      by_cases hall : allowed x
      · simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hall] at e2
      · simp only [frameHalfPCM, C99.Logic.frameOutside_of_not_allowed hall, hbx,
          Option.map_some, Option.some.injEq] at e2
        exact e2
  exact ⟨multiSliceHeap xs, hsat_valid.1, hcF,
    (Heaplet.ValidIn.op_iff hcF).mpr ⟨hsat_valid.2, validIn_frameHalfPCM m allowed⟩⟩

/-- Combine up to 3 arbitrary (possibly overlapping!) RO slices using `frac8 = 1/8`
under `frameHalfPCM m allowed` with ZERO disjointness proof! -/
theorem of_frameHalf_ro3 {m : Mem} {allowed : BlockSet}
    {b1 b2 b3 : BlockId} {blk1 blk2 blk3 : Block} {o1 o2 o3 l1 l2 l3 : Nat}
    (hb1 : m.blocks b1 = some blk1) (hhi1 : o1 + l1 ≤ blk1.size)
    (hb2 : m.blocks b2 = some blk2) (hhi2 : o2 + l2 ≤ blk2.size)
    (hb3 : m.blocks b3 = some blk3) (hhi3 : o3 + l3 ≤ blk3.size) :
    PCMSt m ((BlockInfo b1 (BlockMeta.ofBlock blk1) ∗ PointsToRaw b1 o1 frac8 (blkSlice blk1 o1 l1)) ∗
             (BlockInfo b2 (BlockMeta.ofBlock blk2) ∗ PointsToRaw b2 o2 frac8 (blkSlice blk2 o2 l2)) ∗
             (BlockInfo b3 (BlockMeta.ofBlock blk3) ∗ PointsToRaw b3 o3 frac8 (blkSlice blk3 o3 l3)))
      (frameHalfPCM m allowed) := by
  let h1 := sliceHeaplet b1 blk1 o1 frac8 l1
  let h2 := sliceHeaplet b2 blk2 o2 frac8 l2
  let h3 := sliceHeaplet b3 blk3 o3 frac8 l3
  have hc23 : Heaplet.Compat h2 h3 := by
    refine ⟨?_, ?_, fun _ => Or.inl rfl⟩
    · intro p q1 v1 q2 v2 e1 e2
      obtain ⟨hpb2, _, _, hq2, hv2⟩ := sliceHeaplet_bytes_eq e1
      obtain ⟨hpb3, _, _, hq3, hv3⟩ := sliceHeaplet_bytes_eq e2
      have hbEq : blk2 = blk3 := by
        have h := hb2.symm.trans (hpb2 ▸ hpb3 ▸ hb3); injection h
      subst hbEq; rw [hq2, hq3, hv2, hv3]; exact ⟨by decide, rfl⟩
    · intro x m1 m2 e1 e2
      obtain ⟨rfl, rfl⟩ := sliceHeaplet_meta_eq e1
      obtain ⟨rfl, rfl⟩ := sliceHeaplet_meta_eq e2
      rw [hb2, Option.some.injEq] at hb3; subst hb3; rfl
  have hc1_23 : Heaplet.Compat h1 (Heaplet.op h2 h3) := by
    refine ⟨?_, ?_, fun _ => Or.inl rfl⟩
    · intro p q1 v1 q2 v2 e1 e2
      obtain ⟨hpb1, _, _, hq1, hv1⟩ := sliceHeaplet_bytes_eq e1
      simp only [Heaplet.op] at e2
      cases e2a : h2.bytes p with
      | none =>
        rw [e2a] at e2
        obtain ⟨hpb3, _, _, hq3, hv3⟩ := sliceHeaplet_bytes_eq e2
        have hbEq : blk1 = blk3 := by have h := hb1.symm.trans (hpb1 ▸ hpb3 ▸ hb3); injection h
        subst hbEq; rw [hq1, hq3, hv1, hv3]; exact ⟨by decide, rfl⟩
      | some pv2 =>
        obtain ⟨q2a, v2a⟩ := pv2
        obtain ⟨hpb2, _, _, hq2, hv2⟩ := sliceHeaplet_bytes_eq e2a
        have hbEq : blk1 = blk2 := by have h := hb1.symm.trans (hpb1 ▸ hpb2 ▸ hb2); injection h
        cases e2b : h3.bytes p with
        | none =>
          rw [e2a, e2b, Option.some.injEq, Prod.mk.injEq] at e2
          obtain ⟨rfl, rfl⟩ := e2; subst hbEq; rw [hq1, hq2, hv1, hv2]; exact ⟨by decide, rfl⟩
        | some pv3 =>
          obtain ⟨q3a, v3a⟩ := pv3
          obtain ⟨_, _, _, hq3, _⟩ := sliceHeaplet_bytes_eq e2b
          rw [e2a, e2b, Option.some.injEq, Prod.mk.injEq] at e2
          obtain ⟨rfl, rfl⟩ := e2; subst hbEq; rw [hq1, hq2, hq3, hv1, hv2]; exact ⟨by decide, rfl⟩
    · intro x m1 m2 e1 e2
      obtain ⟨rfl, rfl⟩ := sliceHeaplet_meta_eq e1
      simp only [Heaplet.op] at e2
      cases e2a : h2.blockMeta x with
      | some m2a =>
        rw [e2a, Option.some.injEq] at e2; subst e2
        obtain ⟨rfl, rfl⟩ := sliceHeaplet_meta_eq e2a
        rw [hb1, Option.some.injEq] at hb2; subst hb2; rfl
      | none =>
        rw [e2a] at e2
        obtain ⟨rfl, rfl⟩ := sliceHeaplet_meta_eq e2
        rw [hb1, Option.some.injEq] at hb3; subst hb3; rfl
  have hcF : Heaplet.Compat (Heaplet.op h1 (Heaplet.op h2 h3)) (frameHalfPCM m allowed) := by
    have hde : ∀ b, (Heaplet.op h1 (Heaplet.op h2 h3)).dealloc b = none := fun _ => rfl
    refine ⟨?_, ?_, fun b => Or.inl (hde b)⟩
    · intro p q1 v1 q2 v2 e1 e2
      by_cases hall : allowed p.1
      · simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hall] at e2
      · have hchk : ∀ blk', m.blocks p.1 = some blk' →
            (q1 = frac8 ∨ q1 = Frac.add frac8 frac8 ∨ q1 = Frac.add frac8 (Frac.add frac8 frac8)) →
            v1 = blk'.bytes p.2 → Frac.Compat q1 q2 ∧ v1 = v2 := by
          intro blk' hbp hq hv
          have hfo : C99.Logic.frameOutside m allowed p.1 = some blk' := by
            rw [C99.Logic.frameOutside_of_not_allowed hall, hbp]
          simp only [frameHalfPCM, hfo] at e2
          split at e2
          · injection e2 with hpv; simp only [Prod.mk.injEq] at hpv
            obtain ⟨rfl, rfl⟩ := hpv
            refine ⟨?_, hv⟩
            rcases hq with rfl | rfl | rfl <;> decide
          · cases e2
        simp only [Heaplet.op] at e1
        cases c1 : h1.bytes p <;> cases c2 : h2.bytes p <;> cases c3 : h3.bytes p <;>
          simp only [c1, c2, c3] at e1
        · cases e1
        · obtain ⟨q3a, v3a⟩ := ‹_›
          obtain ⟨hpb, _, _, hq3, hv3⟩ := sliceHeaplet_bytes_eq c3
          cases e1
          exact hchk blk3 (hpb ▸ hb3) (Or.inl hq3) hv3
        · obtain ⟨q2a, v2a⟩ := ‹_›
          obtain ⟨hpb, _, _, hq2, hv2⟩ := sliceHeaplet_bytes_eq c2
          cases e1
          exact hchk blk2 (hpb ▸ hb2) (Or.inl hq2) hv2
        · obtain ⟨q2a, v2a⟩ := ‹_›; obtain ⟨q3a, v3a⟩ := ‹_›
          obtain ⟨hpb2, _, _, hq2, hv2⟩ := sliceHeaplet_bytes_eq c2
          obtain ⟨_, _, _, hq3, _⟩ := sliceHeaplet_bytes_eq c3
          cases e1
          exact hchk blk2 (hpb2 ▸ hb2) (Or.inr (Or.inl (by rw [hq2, hq3]))) hv2
        · obtain ⟨q1a, v1a⟩ := ‹_›
          obtain ⟨hpb, _, _, hq1, hv1⟩ := sliceHeaplet_bytes_eq c1
          cases e1
          exact hchk blk1 (hpb ▸ hb1) (Or.inl hq1) hv1
        · obtain ⟨q1a, v1a⟩ := ‹_›; obtain ⟨q3a, v3a⟩ := ‹_›
          obtain ⟨hpb1, _, _, hq1, hv1⟩ := sliceHeaplet_bytes_eq c1
          obtain ⟨_, _, _, hq3, _⟩ := sliceHeaplet_bytes_eq c3
          cases e1
          exact hchk blk1 (hpb1 ▸ hb1) (Or.inr (Or.inl (by rw [hq1, hq3]))) hv1
        · obtain ⟨q1a, v1a⟩ := ‹_›; obtain ⟨q2a, v2a⟩ := ‹_›
          obtain ⟨hpb1, _, _, hq1, hv1⟩ := sliceHeaplet_bytes_eq c1
          obtain ⟨_, _, _, hq2, _⟩ := sliceHeaplet_bytes_eq c2
          cases e1
          exact hchk blk1 (hpb1 ▸ hb1) (Or.inr (Or.inl (by rw [hq1, hq2]))) hv1
        · obtain ⟨q1a, v1a⟩ := ‹_›; obtain ⟨q2a, v2a⟩ := ‹_›; obtain ⟨q3a, v3a⟩ := ‹_›
          obtain ⟨hpb1, _, _, hq1, hv1⟩ := sliceHeaplet_bytes_eq c1
          obtain ⟨_, _, _, hq2, _⟩ := sliceHeaplet_bytes_eq c2
          obtain ⟨_, _, _, hq3, _⟩ := sliceHeaplet_bytes_eq c3
          cases e1
          exact hchk blk1 (hpb1 ▸ hb1) (Or.inr (Or.inr (by rw [hq1, hq2, hq3]))) hv1
    · intro x m1 m2 e1 e2
      by_cases hall : allowed x
      · simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hall] at e2
      · simp only [Heaplet.op] at e1
        cases c1 : h1.blockMeta x with
        | some m1' =>
          rw [c1, Option.some.injEq] at e1; subst e1
          obtain ⟨rfl, rfl⟩ := sliceHeaplet_meta_eq c1
          simp only [frameHalfPCM, C99.Logic.frameOutside_of_not_allowed hall, hb1,
            Option.map_some, Option.some.injEq] at e2; exact e2
        | none =>
          rw [c1] at e1
          cases c2 : h2.blockMeta x with
          | some m2' =>
            rw [c2, Option.some.injEq] at e1; subst e1
            obtain ⟨rfl, rfl⟩ := sliceHeaplet_meta_eq c2
            simp only [frameHalfPCM, C99.Logic.frameOutside_of_not_allowed hall, hb2,
              Option.map_some, Option.some.injEq] at e2; exact e2
          | none =>
            rw [c2] at e1
            obtain ⟨rfl, rfl⟩ := sliceHeaplet_meta_eq e1
            simp only [frameHalfPCM, C99.Logic.frameOutside_of_not_allowed hall, hb3,
              Option.map_some, Option.some.injEq] at e2; exact e2
  have hv1 := sliceHeaplet_validIn (q := frac8) hb1 hhi1
  have hv2 := sliceHeaplet_validIn (q := frac8) hb2 hhi2
  have hv3 := sliceHeaplet_validIn (q := frac8) hb3 hhi3
  have hv123 : Heaplet.ValidIn m (Heaplet.op h1 (Heaplet.op h2 h3)) :=
    (Heaplet.ValidIn.op_iff hc1_23).mpr ⟨hv1, (Heaplet.ValidIn.op_iff hc23).mpr ⟨hv2, hv3⟩⟩
  refine ⟨Heaplet.op h1 (Heaplet.op h2 h3),
    ⟨h1, Heaplet.op h2 h3, hc1_23, rfl, sliceHeaplet_sat ..,
      ⟨h2, h3, hc23, rfl, sliceHeaplet_sat .., sliceHeaplet_sat ..⟩⟩,
    hcF, (Heaplet.ValidIn.op_iff hcF).mpr ⟨hv123, validIn_frameHalfPCM m allowed⟩⟩

theorem globalsKept_of_framePreserved_allowed {errno : BlockId} {m0 m m' : Mem}
    {allowed : BlockSet}
    (kept : GlobalsKept errno m0 m)
    (hdisj : ∀ b, allowed b → ¬ LibGlobals errno m0 b)
    (hfr : FramePreserved m m' allowed) :
    GlobalsKept errno m0 m' := by
  intro b blk hb0 hne hgk
  have hmb : m.blocks b = some blk := kept b blk hb0 hne hgk
  have hna : ¬ allowed b := fun ha => hdisj b ha ⟨blk, hb0, hne, hgk⟩
  exact (hfr.1 b (by rw [hmb]; rfl) hna).trans hmb

/-- Libc `memset(dst, c, n)` direct `WP` rule on `BlockInfo bd bm ∗ PointsToRaw bd od .full oldBs` (for `n > 0`). -/
theorem wp_ext_memset_raw {prog : Prog} {cfg : PointerConfig} {n : Nat}
    {bd : BlockId} {od : Nat} {bm : BlockMeta} {oldBs : List MemByte}
    {c : BitVec 32} {len : BitVec 64} {dstTy : CTy}
    {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hSt : PCMSt m (BlockInfo bd bm ∗ PointsToRaw bd od Frac.full oldBs ∗ R) F)
    (hrw : bm.perm = .rw)
    (hlen : oldBs.length = len.toNat)
    (hpos : 0 < len.toNat)
    (hfn : prog.fns "memset" = none)
    (hd : stepDet prog cfg (.running (.expr (.ret (.rval (.int .u64 len) (.int .u64))
        (.callArgF "memset" (.fnPtr (.ptr .void) [.ptr .void, .int .i32, sizeTd] false)
          [(.ptr bd (Int64.ofInt (od : Int)), dstTy), (.int .i32 c, .int .i32)] [] :: fs)) ctx [])
        env blks m os k) =
      some (.callFn "memset" (.fnPtr (.ptr .void) [.ptr .void, .int .i32, sizeTd] false)
        [(.ptr bd (Int64.ofInt (od : Int)), dstTy), (.int .i32 c, .int .i32), (.int .u64 len, .int .u64)]
        fs ctx env blks m os k))
    (hcont : ∀ m',
      PCMSt m' (BlockInfo bd bm ∗
        PointsToRaw bd od Frac.full (List.replicate len.toNat (.byte (UInt8.ofNat (c.toNat % 256)))) ∗ R) F →
      m.writeBytes bd (Int64.ofInt (od : Int))
        (List.replicate len.toNat (.byte (UInt8.ofNat (c.toNat % 256)))) = some m' →
      WP prog cfg ng2ExtNoAlloc n
        (.running (.expr (.ret (.rval (.ptr bd (Int64.ofInt (od : Int))) (.ptr .void)) fs) ctx [])
          env blks m' os k) Φ) :
    WP prog cfg ng2ExtNoAlloc n
      (.running (.expr (.ret (.rval (.int .u64 len) (.int .u64))
        (.callArgF "memset" (.fnPtr (.ptr .void) [.ptr .void, .int .i32, sizeTd] false)
          [(.ptr bd (Int64.ofInt (od : Int)), dstTy), (.int .i32 c, .int .i32)] [] :: fs)) ctx [])
        env blks m os k) Φ := by
  have hco : coerceCallArgs m [.ptr .void, .int .i32, sizeTd] false
      [(.ptr bd (Int64.ofInt (od : Int)), dstTy), (.int .i32 c, .int .i32),
       (.int .u64 len, .int .u64)] =
      some [.ptr bd (Int64.ofInt (od : Int)), .int .i32 c, .int .u64 len] := by
    have hc1 : castVal m (.ptr .void) (.ptr bd (Int64.ofInt (od : Int))) =
        some (.ptr bd (Int64.ofInt (od : Int))) := rfl
    have hc2 : castVal m (.int .i32) (.int .i32 c) = some (.int .i32 c) :=
      castVal_int_self m (.int .i32) .i32 rfl c
    have hc3 : castVal m sizeTd (.int .u64 len) = some (.int .u64 len) :=
      castVal_int_self m sizeTd .u64 rfl len
    simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      List.reverse, List.reverseAux, bind, Option.bind_some, pure, Pure.pure, hc1, hc2, hc3]
  let newBs : List MemByte := List.replicate len.toNat (.byte (UInt8.ofNat (c.toNat % 256)))
  have hnewLen : newBs.length = oldBs.length := by simp [newBs, hlen]
  obtain ⟨m1, hm1, hSt1⟩ := PCMSt.writeBytes hSt hrw hnewLen (by simp [newBs]; omega)
  have hok : Libc.ExtOk "memset" [.ptr bd (Int64.ofInt (od : Int)), .int .i32 c, .int .u64 len]
      m os (.ptr bd (Int64.ofInt (od : Int))) m1 os := by
    have hbv : BitVec.ofNat 64 len.toNat = len := by
      rw [BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _
    rw [← hbv]
    exact Libc.ExtOk.memset_ok bd (Int64.ofInt (od : Int)) c len.toNat m m1 os hm1
  have hnoub : ¬ ng2ExtNoAlloc "memset"
      [.ptr bd (Int64.ofInt (od : Int)), .int .i32 c, .int .u64 len] m os .ub := by
    rw [ng2ExtNoAlloc_mem_memset]
    exact fun h => h ⟨_, _, _, hok⟩
  refine WP.of_call_ext hd hfn rfl hco hnoub ?_
  intro ret m' os' hext
  rw [ng2ExtNoAlloc_mem_memset] at hext
  obtain ⟨bd', od', c', n', hargs, rfl, rfl, hwr'⟩ := extOk_memset_inv hext
  injection hargs with ha1 ha2; injection ha2 with ha2 ha3; injection ha3 with ha3 _
  injection ha1 with hbd hod; subst hbd hod
  injection ha2 with _ hc; subst hc
  injection ha3 with _ hn
  have hnNat : n' = len.toNat := by
    have h1 := congrArg BitVec.toNat hn
    simp only [BitVec.toNat_ofNat] at h1
    have hlt : n' < 2 ^ 64 := by
      have hm0 := hwr'; unfold Mem.writeBytes at hm0
      split at hm0
      · cases hm0
      · next blk0 _ =>
        split at hm0
        · next hcond =>
          simp only [Bool.and_eq_true, List.length_replicate] at hcond
          unfold Mem.inBounds at hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hltSz := blk0.sizeLt; unfold ptrDiffLimit at hltSz; omega
        · cases hm0
    omega
  subst hnNat
  have heqM : m' = m1 := by
    have h1 : m.writeBytes bd (Int64.ofInt (od : Int)) newBs = some m' := hwr'
    rw [hm1, Option.some.injEq] at h1; exact h1.symm
  subst heqM
  exact hcont m' hSt1 hm1

/-! ## 1. Struct Layout & Field Offset Lemmas -/

private abbrev rcbufFields : List (String × CTy) :=
  match rcbufTU.items.find? (fun | .tagDecl false (some "nghttp2_rcbuf") _ _ _ => true | _ => false) with
  | some (.tagDecl false (some "nghttp2_rcbuf") _ fs _) => fs
  | _ => []

private theorem rcbuf_fields_lookup :
    linked.tags.lookup "nghttp2_rcbuf" = some (.structDef rcbufFields 1) := rfl

private theorem rcbuf_size : sizeofTy linked.tags (.structTy "nghttp2_rcbuf") = 40 :=
  (sizeofTy_struct_eq_fast rcbuf_fields_lookup (by decide +kernel)).trans (by decide +kernel)

private theorem rcbuf_align : alignofTy linked.tags (.structTy "nghttp2_rcbuf") = 8 :=
  (alignofTy_struct_eq_fast rcbuf_fields_lookup (by decide +kernel)).trans (by decide +kernel)

private theorem rcbuf_field_ref :
    fieldLayout? linked.tags (.structTy "nghttp2_rcbuf") "ref" = some (32, i32Td) :=
  (fieldLayout_struct_eq_fast rcbuf_fields_lookup (by decide +kernel) "ref").trans rfl

private abbrev pqFields : List (String × CTy) :=
  match pqTy with | .typedef _ (.anonStruct fs) => fs | _ => []

private theorem pq_fields_lookup :
    linked.tags.lookup "nghttp2_pq" = some (.structDef pqFields 1) := rfl

private theorem pq_field_q :
    fieldLayout? linked.tags (.structTy "nghttp2_pq") "q" = some (0, .ptr (.ptr pqEntryTy)) :=
  (fieldLayout_struct_eq_fast pq_fields_lookup (by decide +kernel) "q").trans rfl

private theorem pq_field_length :
    fieldLayout? linked.tags (.structTy "nghttp2_pq") "length" = some (16, sizeTd) :=
  (fieldLayout_struct_eq_fast pq_fields_lookup (by decide +kernel) "length").trans rfl

private theorem pq_ty_field_q :
    fieldLayout? linked.tags pqTy "q" = some (0, .ptr (.ptr pqEntryTy)) := by
  have h := pq_field_q; unfold fieldLayout? at h ⊢; dsimp only [CTy.unqual] at h ⊢; rw [pq_fields_lookup] at h; exact h

private theorem pq_ty_field_length :
    fieldLayout? linked.tags pqTy "length" = some (16, sizeTd) := by
  have h := pq_field_length; unfold fieldLayout? at h ⊢; dsimp only [CTy.unqual] at h ⊢; rw [pq_fields_lookup] at h; exact h

private abbrev queueFields : List (String × CTy) :=
  match queueTy with | .typedef _ (.anonStruct fs) => fs | _ => []

private theorem queue_fields_lookup :
    linked.tags.lookup "nghttp2_queue" = some (.structDef queueFields 1) := rfl

private theorem queue_field_front :
    fieldLayout? linked.tags (.structTy "nghttp2_queue") "front" = some (0, .ptr queueCellTy) :=
  (fieldLayout_struct_eq_fast queue_fields_lookup (by decide +kernel) "front").trans rfl

private theorem queue_ty_field_front :
    fieldLayout? linked.tags queueTy "front" = some (0, .ptr queueCellTy) := by
  have h := queue_field_front; unfold fieldLayout? at h ⊢; dsimp only [CTy.unqual] at h ⊢; rw [queue_fields_lookup] at h; exact h

private abbrev mapFields : List (String × CTy) :=
  match mapTU.items.find? (fun | .tagDecl false (some "nghttp2_map") _ _ _ => true | _ => false) with
  | some (.tagDecl false (some "nghttp2_map") _ fs _) => fs
  | _ => []

private theorem map_fields_lookup :
    linked.tags.lookup "nghttp2_map" = some (.structDef mapFields 1) := rfl

private theorem map_size : sizeofTy linked.tags (.structTy "nghttp2_map") = 56 :=
  (sizeofTy_struct_eq_fast map_fields_lookup (by decide +kernel)).trans (by decide +kernel)

private theorem map_align : alignofTy linked.tags (.structTy "nghttp2_map") = 8 :=
  (alignofTy_struct_eq_fast map_fields_lookup (by decide +kernel)).trans (by decide +kernel)

private theorem map_field_psl :
    fieldLayout? linked.tags (.structTy "nghttp2_map") "psl" = some (8, .ptr sizeTd) :=
  (fieldLayout_struct_eq_fast map_fields_lookup (by decide +kernel) "psl").trans rfl

private theorem map_field_size :
    fieldLayout? linked.tags (.structTy "nghttp2_map") "size" = some (40, sizeTd) :=
  (fieldLayout_struct_eq_fast map_fields_lookup (by decide +kernel) "size").trans rfl

private theorem map_field_hashbits :
    fieldLayout? linked.tags (.structTy "nghttp2_map") "hashbits" = some (48, sizeTd) :=
  (fieldLayout_struct_eq_fast map_fields_lookup (by decide +kernel) "hashbits").trans rfl

private abbrev huffCtxFields : List (String × CTy) :=
  match huffCtxTy with | .typedef _ (.anonStruct fs) => fs | _ => []

private theorem huffCtx_fields_lookup :
    linked.tags.lookup "nghttp2_hd_huff_decode_context" = some (.structDef huffCtxFields 1) := rfl

private theorem huffCtx_size : sizeofTy linked.tags (.structTy "nghttp2_hd_huff_decode_context") = 4 :=
  (sizeofTy_struct_eq_fast huffCtx_fields_lookup (by decide +kernel)).trans (by decide +kernel)

private theorem huffCtx_align : alignofTy linked.tags (.structTy "nghttp2_hd_huff_decode_context") = 2 :=
  (alignofTy_struct_eq_fast huffCtx_fields_lookup (by decide +kernel)).trans (by decide +kernel)

private theorem huffCtx_field_fstate :
    fieldLayout? linked.tags (.structTy "nghttp2_hd_huff_decode_context") "fstate" = some (0, u16Td) :=
  (fieldLayout_struct_eq_fast huffCtx_fields_lookup (by decide +kernel) "fstate").trans rfl

private theorem huffCtx_field_flags :
    fieldLayout? linked.tags (.structTy "nghttp2_hd_huff_decode_context") "flags" = some (2, u8Td) :=
  (fieldLayout_struct_eq_fast huffCtx_fields_lookup (by decide +kernel) "flags").trans rfl

private theorem huffCtx_ty_field_fstate :
    fieldLayout? linked.tags huffCtxTy "fstate" = some (0, u16Td) := by
  have h := huffCtx_field_fstate; unfold fieldLayout? at h ⊢; dsimp only [CTy.unqual] at h ⊢; rw [huffCtx_fields_lookup] at h; exact h

private theorem huffCtx_ty_field_flags :
    fieldLayout? linked.tags huffCtxTy "flags" = some (2, u8Td) := by
  have h := huffCtx_field_flags; unfold fieldLayout? at h ⊢; dsimp only [CTy.unqual] at h ⊢; rw [huffCtx_fields_lookup] at h; exact h

/-! ## 2. Generic `size_t` Field Getter (`nghttp2_pq_size`, `nghttp2_map_size`) -/

private def u64FieldGetterSpec (tags : TypeEnv) (paramTy : CTy) (foff : Nat) : PCMFnSpec where
  paramTys := [paramTy]
  retTy := sizeTd
  ghost := BlockId × Int64 × Nat × BitVec 64
  pre := fun g args =>
    let (b, off, oFld, v) := g
    ⌜args = [.ptr b off] ∧ Int64.ofInt (off.toInt + (foff : Nat)) = Int64.ofInt (oFld : Int)⌝ ∗
    PointsTo tags b oFld Frac.half sizeTd (.int .u64 v)
  post := fun g _ rv =>
    let (b, _, oFld, v) := g
    ⌜rv = .int .u64 v⌝ ∗
    PointsTo tags b oFld Frac.half sizeTd (.int .u64 v)

private theorem u64_field_getter_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fnName pName fld : String} {inner : CTy} {foff : Nat} {fn : FnDef}
    (hpt : fn.params = [⟨pName, .ptr inner⟩])
    (hrt : fn.retTy = sizeTd)
    (hbd : fn.body = .block [.returnStmt (some (.arrow (.var pName) fld))])
    (hfl' : fieldLayout? prog.tags inner fld = some (foff, sizeTd)) :
    PCMBodyValid prog cfg ext n fnName fn (u64FieldGetterSpec prog.tags (.ptr inner) foff) := by
  refine PCMBodyValid.enter_explicit
    [{ name := pName, ty := .ptr inner }] sizeTd
    (.block [.returnStmt (some (.arrow (.var pName) fld))])
    (u64FieldGetterSpec prog.tags (.ptr inner) foff).pre
    (u64FieldGetterSpec prog.tags (.ptr inner) foff).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    hpt hrt hbd rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨b, off, oFld, v⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots,
    u64FieldGetterSpec] at hSt ⊢
  obtain ⟨⟨hargs, haddF⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hlook : ((pName, b1, .ptr inner) :: (prog.fnStatics fnName ++ prog.globalEnv)).lookup pName =
      some (b1, .ptr inner) := by simp [List.lookup]
  have hreadP : readVal prog.tags m1 b1 0 (.ptr inner) = some (.ptr b off) :=
    PCMSt.read_stackSlot (ty := .ptr inner) (lty := .ptr inner) rfl (hSt.conseq (psep_assoc _ _ _).mp)
  have hreadF : readVal prog.tags m1 b (Int64.ofInt (oFld : Int)) sizeTd = some (.int .u64 v) :=
    PCMSt.readVal (hSt.drop_left.conseq (psep_emp_right _).mpr)
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlook, hreadP, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    change ((fieldLayout? prog.tags inner fld).bind fun (fo, ft) =>
      (readPlace prog.tags m1 [] .rval b (Int64.ofInt (off.toInt + fo)) ft).bind fun r =>
        some (ExprState.ret r _, m1, [])) = _
    rw [hfl']; dsimp only [Option.bind]; rw [haddF]
    simp only [readPlace, hreadF, sizeTd, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  have hcast := castVal_int_self m1 sizeTd .u64 rfl v
  simp only [List.isEmpty, ↓reduceIte]
  refine WP.of_det (by
    change ((castVal m1 sizeTd (.int .u64 v)).map fun cv => DetStep.next
      (.running (.expr (.ret (.rval cv sizeTd) fs) ctx []) env blks (m1.freeStack [] |>.freeStack [b1]) os k)) = _
    rw [hcast]; rfl) ?_
  rw [freeStack_nil m1]
  exact hk (.int .u64 v) (m1.freeStack [b1]) os
    (PCMSt.freeStack_step_slot
      (hSt.conseq (psep_mono (psep_emp_right _).mp (psep_pure_intro_left rfl (Entails.refl _))))
      PCMSt.freeStack_empty) trivial

private theorem u64_field_getter_call_ok {errno : BlockId} {m0 : Mem}
    {fnName pName tag fld : String} {inner : CTy} {foff : Nat} {fn : FnDef}
    (hneVer : fnName ≠ "nghttp2_version")
    (hfn : linked.fns fnName = some fn)
    (hproto : linked.fnProtos fnName = some (sizeTd, [.ptr inner], false))
    (hpt : fn.params = [⟨pName, .ptr inner⟩])
    (hvar : fn.variadic = false)
    (hrt : fn.retTy = sizeTd)
    (hbd : fn.body = .block [.returnStmt (some (.arrow (.var pName) fld))])
    (hfl' : fieldLayout? linked.tags inner fld = some (foff, sizeTd))
    (hfl : fieldLayout? linked.tags (.structTy tag) fld = some (foff, sizeTd))
    (m : Mem) (kept : GlobalsKept errno m0 m) (os : OSState) (p : Val)
    (hfi : FieldInit linked.tags m p tag fld) :
    ∃ s, callState linked versionEnv m os fnName [p] = some s ∧
      Safe linked strict Libc.ExtStep s ∧
      TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        (fnName = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (linked.fnStatics fnName ++ linked.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy sizeTd rv ∧
        (∃ v : BitVec 64, rv = .int .u64 v ∧ FieldEq linked.tags m' p tag fld (.int .u64 v)) ∧
        FramePreserved m m' (fun _ => False) ∧
        GlobalsKept errno m0 m' := by
  obtain ⟨b, off, rfl⟩ := ptr_of_readField_isSome hfi
  have hrfSome : (readVal linked.tags m b (Int64.ofInt (off.toInt + (foff : Nat))) sizeTd).isSome := by
    unfold FieldInit readField? at hfi; rw [hfl] at hfi; simpa [bind, Option.bind] using hfi
  obtain ⟨val, hrf⟩ := Option.isSome_iff_exists.mp hrfSome
  obtain ⟨v, rfl⟩ : ∃ v : BitVec IntKind.u64.bits, val = .int .u64 v := by
    obtain ⟨_, _, _, _, _, _, _, henc⟩ := readVal_to_raw (rfl : scalarKind? sizeTd = some (.int .u64)) hrf
    unfold encodeTyped? at henc
    rcases val with _ | _ | ⟨k, bv⟩ | _ | _ | _ | _ <;> try cases henc
    cases k <;> try cases henc
    exact ⟨bv, rfl⟩
  obtain ⟨oFld, haddF, _, hSt0⟩ :=
    of_frameHalf_readVal_half (allowed := writes []) (rfl : scalarKind? sizeTd = some (.int .u64)) hrf
  have hcall : ∃ s, callState linked versionEnv m os fnName [.ptr b off] = some s := by
    unfold callState; rw [hproto]; exact ⟨_, rfl⟩
  obtain ⟨s, hcall⟩ := hcall
  refine ⟨s, hcall, ?_⟩
  have hd : stepDet linked strict s = some (.callFn fnName (.fnPtr sizeTd [.ptr inner] false)
      [(.ptr b off, .void)] [] .returnVal versionEnv [] m os (.stop sizeTd)) := by
    unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
  have hco : coerceCallArgs m [.ptr inner] false [(.ptr b off, .void)] = some [.ptr b off] := by
    simp [coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n fnName
      (u64FieldGetterSpec linked.tags (.ptr inner) foff) :=
    fun n => PCMBodyValid.to_fnValid hfn ⟨by rw [hpt]; rfl, hvar, hrt⟩
      (fun i => u64_field_getter_body hpt hrt hbd hfl' (n := i)) n
  have hpreSt : PCMSt m ((u64FieldGetterSpec linked.tags (.ptr inner) foff).pre (b, off, oFld, v) [.ptr b off])
      (frameHalfPCM m (writes [])) := hSt0.intro_pure_left ⟨rfl, haddF⟩
  have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
      PCMSt m' (PointsTo linked.tags b oFld Frac.half sizeTd (.int .u64 v)) (frameHalfPCM m (writes [])) ∧
      rv = .int .u64 v) := by
    intro n
    refine wp_of_callState_val hd (hvalid n) rfl hco hpreSt trivial rfl ?_
    intro rv m' os' hsPost _
    obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
    exact ⟨.int .u64 v, castVal_int_self m' sizeTd .u64 rfl v, hsQ, rfl⟩
  obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
  have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
  have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
    terminatesSafely_of_safe_call (fun _ => false) hd hfn (by rw [hbd]; rfl)
      (fun _ _ => rfl)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
  refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨hsQ, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
  have hfe : FieldEq linked.tags m' (.ptr b off) tag fld (.int .u64 v) := by
    unfold FieldEq readField?; rw [hfl]; simp only [bind, Option.bind]
    rw [haddF]; exact PCMSt.readVal (hsQ.conseq (psep_emp_right _).mpr)
  exact ⟨fun h => absurd h hneVer, valHasCTy_size_ret v, ⟨v, rfl, hfe⟩,
    framePreserved_false_of_writes_nil hfr, globalsKept_of_framePreserved_empty kept hfr⟩

/-! ## 3. `lib/nghttp2_rcbuf.c`: `nghttp2_rcbuf_is_static` & `nghttp2_rcbuf_incref` -/

private def rcbufIsStaticSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr (.const_ rcbufTy)]
  retTy := .int .i32
  ghost := BlockId × Int64 × Nat × BitVec 32
  pre := fun g args =>
    let (b, off, oRef, v) := g
    ⌜args = [.ptr b off] ∧ Int64.ofInt (off.toInt + (32 : Nat)) = Int64.ofInt (oRef : Int)⌝ ∗
    PointsTo tags b oRef Frac.half i32Td (.int .i32 v)
  post := fun g _ rv =>
    let (b, _, oRef, v) := g
    ⌜rv = .int .i32 (if v.toInt == -1 then 1#32 else 0#32)⌝ ∗
    PointsTo tags b oRef Frac.half i32Td (.int .i32 v)

private theorem rcbuf_is_static_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl : fieldLayout? prog.tags (.structTy "nghttp2_rcbuf") "ref" = some (32, i32Td)) :
    PCMBodyValid prog cfg ext n "nghttp2_rcbuf_is_static"
      rcbufTU_fn_nghttp2_rcbuf_is_static (rcbufIsStaticSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "rcbuf", ty := .ptr (.const_ rcbufTy) }] (.int .i32)
    rcbufTU_fn_nghttp2_rcbuf_is_static.body
    (rcbufIsStaticSpec prog.tags).pre (rcbufIsStaticSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨b, off, oRef, v⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots,
    rcbufIsStaticSpec] at hSt ⊢
  obtain ⟨⟨hargs, haddF⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hfl' : fieldLayout? prog.tags (.const_ rcbufTy) "ref" = some (32, i32Td) := by
    simpa [fieldLayout?, CTy.unqual] using hfl
  have hlook : (("rcbuf", b1, .ptr (.const_ rcbufTy)) ::
      (prog.fnStatics "nghttp2_rcbuf_is_static" ++ prog.globalEnv)).lookup "rcbuf" =
      some (b1, .ptr (.const_ rcbufTy)) := rfl
  have hreadP : readVal prog.tags m1 b1 0 (.ptr (.const_ rcbufTy)) = some (.ptr b off) :=
    PCMSt.read_stackSlot (ty := .ptr (.const_ rcbufTy)) (lty := .ptr (.const_ rcbufTy)) rfl
      (hSt.conseq (psep_assoc _ _ _).mp)
  have hreadF : readVal prog.tags m1 b (Int64.ofInt (oRef : Int)) i32Td = some (.int .i32 v) :=
    PCMSt.readVal (hSt.drop_left.conseq (psep_emp_right _).mpr)
  dsimp only [rcbufTU_fn_nghttp2_rcbuf_is_static]
  refine WP.of_det rfl ?_
  simp only [List.isEmpty, ↓reduceIte]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlook, hreadP, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hfl', haddF, hreadF, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have hneg : evalUnary .neg (ofIntCast .i32 1) =
      some (.int .i32 (-1#32), .int .i32) := rfl
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hneg, Option.map]; rfl) ?_
  have heq : applyBinary cfg prog.tags m1 .eq (.int .i32 v) i32Td.decay
      (.int .i32 (-1#32)) (.int .i32) =
      some (.int .i32 (if v.toInt == -1 then 1#32 else 0#32), .int .i32) := by
    unfold applyBinary
    simp only [CTy.isPtr, CTy.unqual, CTy.decay, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact evalIntBinary_eq_i32_neg1 v
  refine WP.of_exprPure (by unfold stepExprPure; simp only [heq, Option.map]; rfl) ?_
  by_cases h : v.toInt = -1
  · simp only [h, beq_self_eq_true, ↓reduceIte]
    refine WP.of_det rfl ?_
    rw [freeStack_nil m1]
    have hsPost := PCMSt.freeStack_step_slot
      (hSt.conseq (psep_mono (psep_emp_right _).mp (psep_pure_intro_left
        (show Val.int .i32 1#32 = .int .i32 (if v.toInt == -1 then 1#32 else 0#32) by simp [h])
        (Entails.refl _))))
      PCMSt.freeStack_empty
    exact hk (.int .i32 1#32) (m1.freeStack [b1]) os hsPost trivial
  · have hne : (v.toInt == -1) = false := beq_false_of_ne h
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    refine WP.of_det rfl ?_
    rw [freeStack_nil m1]
    have hsPost := PCMSt.freeStack_step_slot
      (hSt.conseq (psep_mono (psep_emp_right _).mp (psep_pure_intro_left
        (show Val.int .i32 0#32 = .int .i32 (if v.toInt == -1 then 1#32 else 0#32) by simp [hne])
        (Entails.refl _))))
      PCMSt.freeStack_empty
    exact hk (.int .i32 0#32) (m1.freeStack [b1]) os hsPost trivial

private def rcbufIncrefStaticSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr rcbufTy]
  retTy := .void
  ghost := BlockId × Int64 × Nat
  pre := fun g args =>
    let (b, off, oRef) := g
    ⌜args = [.ptr b off] ∧ Int64.ofInt (off.toInt + (32 : Nat)) = Int64.ofInt (oRef : Int)⌝ ∗
    PointsTo tags b oRef Frac.half i32Td (.int .i32 (-1#32))
  post := fun g _ rv =>
    let (b, _, oRef) := g
    ⌜rv = .void⌝ ∗
    PointsTo tags b oRef Frac.half i32Td (.int .i32 (-1#32))

private def rcbufIncrefDynSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr rcbufTy]
  retTy := .void
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 36 < ptrDiffLimit ∧
      g.2.2.toInt < 2147483647⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 32) i32Td (.int .i32 g.2.2)
  post := fun g _ rv =>
    ⌜rv = .void⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 32) i32Td
      (.int .i32 (if g.2.2.toInt == -1 then g.2.2 else BitVec.ofInt 32 (g.2.2.toInt + 1)))

private theorem rcbuf_incref_static_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl : fieldLayout? prog.tags (.structTy "nghttp2_rcbuf") "ref" = some (32, i32Td)) :
    PCMBodyValid prog cfg ext n "nghttp2_rcbuf_incref"
      rcbufTU_fn_nghttp2_rcbuf_incref (rcbufIncrefStaticSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "rcbuf", ty := .ptr rcbufTy }] .void
    rcbufTU_fn_nghttp2_rcbuf_incref.body
    (rcbufIncrefStaticSpec prog.tags).pre (rcbufIncrefStaticSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨b, off, oRef⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots,
    rcbufIncrefStaticSpec] at hSt ⊢
  obtain ⟨⟨hargs, haddF⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hfl' : fieldLayout? prog.tags rcbufTy "ref" = some (32, i32Td) := by
    simpa [fieldLayout?, CTy.unqual] using hfl
  have hlook : (("rcbuf", b1, .ptr rcbufTy) ::
      (prog.fnStatics "nghttp2_rcbuf_incref" ++ prog.globalEnv)).lookup "rcbuf" =
      some (b1, .ptr rcbufTy) := rfl
  have hreadP : readVal prog.tags m1 b1 0 (.ptr rcbufTy) = some (.ptr b off) :=
    PCMSt.read_stackSlot (ty := .ptr rcbufTy) (lty := .ptr rcbufTy) rfl
      (hSt.conseq (psep_assoc _ _ _).mp)
  have hreadF : readVal prog.tags m1 b (Int64.ofInt (oRef : Int)) i32Td = some (.int .i32 (-1#32)) :=
    PCMSt.readVal (hSt.drop_left.conseq (psep_emp_right _).mpr)
  dsimp only [rcbufTU_fn_nghttp2_rcbuf_incref]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlook, hreadP, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hfl', haddF, hreadF, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have hneg : evalUnary .neg (ofIntCast .i32 1) =
      some (.int .i32 (-1#32), .int .i32) := rfl
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hneg, Option.map]; rfl) ?_
  have heq : applyBinary cfg prog.tags m1 .eq (.int .i32 (-1#32)) i32Td.decay
      (.int .i32 (-1#32)) (.int .i32) = some (.int .i32 1#32, .int .i32) := rfl
  refine WP.of_exprPure (by unfold stepExprPure; simp only [heq, Option.map]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  simp only [List.isEmpty, ↓reduceIte]
  refine WP.of_det rfl ?_
  rw [freeStack_nil m1]
  exact hk .void (m1.freeStack [b1]) os
    (PCMSt.freeStack_step_slot
      (hSt.conseq (psep_mono (psep_emp_right _).mp (psep_pure_intro_left rfl (Entails.refl _))))
      PCMSt.freeStack_empty) trivial

private theorem rcbuf_incref_dyn_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl : fieldLayout? prog.tags (.structTy "nghttp2_rcbuf") "ref" = some (32, i32Td)) :
    PCMBodyValid prog cfg ext n "nghttp2_rcbuf_incref"
      rcbufTU_fn_nghttp2_rcbuf_incref (rcbufIncrefDynSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "rcbuf", ty := .ptr rcbufTy }] .void
    rcbufTU_fn_nghttp2_rcbuf_incref.body
    (rcbufIncrefDynSpec prog.tags).pre (rcbufIncrefDynSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨b, o, v⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots,
    rcbufIncrefDynSpec] at hSt ⊢
  obtain ⟨⟨hargs, hlim, hlt⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hfl' : fieldLayout? prog.tags rcbufTy "ref" = some (32, i32Td) := by
    simpa [fieldLayout?, CTy.unqual] using hfl
  have hlook : (("rcbuf", b1, .ptr rcbufTy) ::
      (prog.fnStatics "nghttp2_rcbuf_incref" ++ prog.globalEnv)).lookup "rcbuf" =
      some (b1, .ptr rcbufTy) := rfl
  have hreadP : readVal prog.tags m1 b1 0 (.ptr rcbufTy) =
      some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr rcbufTy) (lty := .ptr rcbufTy) rfl
      (hSt.conseq (psep_assoc _ _ _).mp)
  have hStF : PCMSt m1 (PointsToRW prog.tags b (o + 32) i32Td (.int .i32 v) ∗
      StackSlot prog.tags b1 (.ptr rcbufTy) (.ptr b (Int64.ofInt (o : Int)))) F :=
    hSt.conseq (by pcm_cancel)
  have hreadF : readVal prog.tags m1 b (Int64.ofInt ((o + 32 : Nat) : Int)) i32Td =
      some (.int .i32 v) :=
    PCMSt.readVal_rw hStF
  have haddF : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (32 : Nat)) =
      Int64.ofInt ((o + 32 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega), Int.natCast_add]
  dsimp only [rcbufTU_fn_nghttp2_rcbuf_incref]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlook, hreadP, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hfl', haddF, hreadF, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have hneg : evalUnary .neg (ofIntCast .i32 1) =
      some (.int .i32 (-1#32), .int .i32) := rfl
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hneg, Option.map]; rfl) ?_
  have heq : applyBinary cfg prog.tags m1 .eq (.int .i32 v) i32Td.decay
      (.int .i32 (-1#32)) (.int .i32) =
      some (.int .i32 (if v.toInt == -1 then 1#32 else 0#32), .int .i32) := by
    unfold applyBinary
    simp only [CTy.isPtr, CTy.unqual, CTy.decay, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact evalIntBinary_eq_i32_neg1 v
  refine WP.of_exprPure (by unfold stepExprPure; simp only [heq, Option.map]; rfl) ?_
  by_cases hneg1 : v.toInt = -1
  · simp only [hneg1, beq_self_eq_true, ↓reduceIte]
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    simp only [List.isEmpty, ↓reduceIte]
    refine WP.of_det rfl ?_
    rw [freeStack_nil m1]
    exact hk .void (m1.freeStack [b1]) os
      (PCMSt.freeStack_step_slot
        (by
          simpa [rcbufIncrefDynSpec, hneg1] using hSt.conseq (psep_mono (psep_emp_right _).mp
            (psep_pure_intro_left (show Val.void = .void from rfl) (Entails.refl _))))
        PCMSt.freeStack_empty) trivial
  · have hne : (v.toInt == -1) = false := beq_false_of_ne hneg1
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hlook, hreadP, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [CTy.unqual, hfl', haddF, bind, Option.bind_some]; rfl) ?_
    obtain ⟨nxt, hnxtEq⟩ : ∃ nxt : BitVec 32, nxt = BitVec.ofInt 32 (v.toInt + 1) := ⟨_, rfl⟩
    have hadd : applyBinary cfg prog.tags m1 .add (.int .i32 v) i32Td
        (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) = some (.int .i32 nxt, .int .i32) := by
      have hlo : (-2147483648 : Int) ≤ v.toInt + 1 := by have := v.le_toInt; omega
      have hhi : v.toInt + 1 ≤ 2147483647 := by omega
      change (ofIntExact .i32 ((BitVec.ofInt 32 v.toInt).toInt +
        (BitVec.ofInt 32 (BitVec.ofInt 32 1 : BitVec 32).toInt).toInt)).bind
        (fun x => some (x, CTy.int .i32)) = some (Val.int .i32 nxt, CTy.int .i32)
      rw [bv32_ofInt_toInt, show (BitVec.ofInt 32 (BitVec.ofInt 32 1 : BitVec 32).toInt).toInt = (1 : Int) from rfl]
      change ((if (decide ((-2147483648 : Int) ≤ v.toInt + 1) && decide (v.toInt + 1 ≤ 2147483647)) = true then
        some (Val.int .i32 (BitVec.ofInt 32 (v.toInt + 1))) else none).bind fun x => some (x, CTy.int .i32)) = _
      rw [show (decide ((-2147483648 : Int) ≤ v.toInt + 1) && decide (v.toInt + 1 ≤ 2147483647)) = true by
        simp [hlo, hhi]]
      simp [hnxtEq]
    obtain ⟨m2, hwr, hStF2⟩ := PCMSt.writePointsToRW hStF (lty := i32Td) (v' := .int .i32 nxt) rfl rfl (by rfl)
    refine WP.of_exprPure (by
      unfold stepExprPure
      simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some,
        hreadF, hadd, hwr]; rfl) ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    rw [freeStack_nil m2]
    exact hk .void (m2.freeStack [b1]) os
      (PCMSt.freeStack_step_slot
        (by
          simpa [rcbufIncrefDynSpec, hne, hnxtEq] using (hStF2.conseq (psep_comm _ _).mp).conseq
            (psep_mono_right (psep_pure_intro_left (show Val.void = .void from rfl) (Entails.refl _))))
        PCMSt.freeStack_empty) trivial

theorem rcbuf_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ rcbufTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (c.fnName = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept 0 m0 m' := by
  obtain ⟨rfl, rfl, rfl⟩ := init_linked hi
  simp only [rcbufTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · -- 1. nghttp2_rcbuf_incref
    dsimp only [nghttp2_rcbuf_incref_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨rcbuf, _ | _⟩ <;> try cases hlen
    have hfn : linked.fns "nghttp2_rcbuf_incref" = some rcbufTU_fn_nghttp2_rcbuf_incref := rfl
    have hproto : linked.fnProtos "nghttp2_rcbuf_incref" = some (.void, [.ptr rcbufTy], false) := rfl
    rcases hpre with hstat | ⟨⟨⟨b, off, blk, rfl, hb, hrw, hin, hal⟩, hdisj⟩, ⟨v, hrf, hlt⟩⟩
    · -- static branch (ref == -1, RO allowed!)
      obtain ⟨b, off, rfl⟩ := ptr_of_readField_eq_some hstat
      have hrf' : readVal linked.tags m b (Int64.ofInt (off.toInt + (32 : Nat))) i32Td =
          some (.int .i32 (-1#32)) := by
        unfold FieldEq readField? at hstat; rw [rcbuf_field_ref] at hstat
        simp only [bind, Option.bind] at hstat
        exact hstat
      obtain ⟨oRef, haddF, _, hSt0⟩ :=
        of_frameHalf_readVal_half (allowed := writes []) (rfl : scalarKind? i32Td = some (.int .i32)) hrf'
      have hcall : ∃ s, callState linked versionEnv m os "nghttp2_rcbuf_incref" [.ptr b off] = some s := by
        unfold callState; rw [hproto]; exact ⟨_, rfl⟩
      obtain ⟨s, hcall⟩ := hcall
      refine ⟨s, hcall, ?_⟩
      have hd : stepDet linked strict s = some (.callFn "nghttp2_rcbuf_incref"
          (.fnPtr .void [.ptr rcbufTy] false) [(.ptr b off, .void)] [] .returnVal versionEnv [] m os (.stop .void)) := by
        unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
      have hco : coerceCallArgs m [.ptr rcbufTy] false [(.ptr b off, .void)] = some [.ptr b off] := rfl
      have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_rcbuf_incref"
          (rcbufIncrefStaticSpec linked.tags) :=
        fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
          (fun i => rcbuf_incref_static_body rcbuf_field_ref (n := i)) n
      have hpreSt : PCMSt m ((rcbufIncrefStaticSpec linked.tags).pre (b, off, oRef) [.ptr b off])
          (frameHalfPCM m (writes [])) := hSt0.intro_pure_left ⟨rfl, haddF⟩
      have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
          PCMSt m' (PointsTo linked.tags b oRef Frac.half i32Td (.int .i32 (-1#32))) (frameHalfPCM m (writes [])) ∧
          rv = .void) := by
        intro n
        refine wp_of_callState_void hd (hvalid n) rfl hco hpreSt trivial rfl ?_
        intro rv m' os' hsPost _
        obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
        exact ⟨hsQ, rfl⟩
      obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
      have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
      have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
        terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
          (fun p hp => by simp [rcbufTU_fn_nghttp2_rcbuf_incref] at hp; subst hp; rfl)
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
      refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hsQ, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
      have hrfOut : readField? linked.tags m' (.ptr b off) "nghttp2_rcbuf" "ref" = some (.int .i32 (-1#32)) := by
        unfold readField?; rw [rcbuf_field_ref]; simp only [bind, Option.bind]
        rw [haddF]; exact PCMSt.readVal (hsQ.conseq (psep_emp_right _).mpr)
      have hfrW : FramePreserved m m' (writes [.ptr b off]) :=
        ⟨fun k hk _ => hfr.1 k hk (by simp [writes]),
         fun k blk' hnone hsome _ => hfr.2 k blk' hnone hsome (by simp [writes])⟩
      exact ⟨fun h => absurd h (by decide), rfl, by simp [FieldInit, hrfOut], hfrW,
        globalsKept_of_framePreserved_empty kept hfr⟩
    · -- dynamic branch (ref < 2147483647, RW)
      rw [rcbuf_size] at hin; rw [rcbuf_align] at hal
      unfold Mem.inBounds at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      obtain ⟨hlo, hhi⟩ := hin
      have hhiNat : off.toInt.toNat + 40 ≤ blk.size := by omega
      have hoff0 : off = Int64.ofInt (off.toInt.toNat : Int) := int64_eq_ofNat hlo
      generalize ho : off.toInt.toNat = o at hhiNat hoff0 ⊢
      have hlim : o + 40 < ptrDiffLimit := by have := blk.sizeLt; omega
      subst hoff0
      have hrf' : readVal linked.tags m b (Int64.ofInt ((o + 32 : Nat) : Int)) i32Td = some (.int .i32 v) := by
        unfold readField? at hrf; rw [rcbuf_field_ref] at hrf
        simp only [bind, Option.bind] at hrf
        rwa [int64_ofNat_toInt (by omega), ← Int.natCast_add] at hrf
      have hraw := of_frameHalf_multi_raw (m := m) (allowed := writes [.ptr b (Int64.ofInt (o : Int))])
        [(b, blk, o + 32, Frac.full, 4)]
        (by intro e he; simp at he; subst he; exact ⟨hb, by dsimp only; omega, Or.inr ⟨.ptr b (Int64.ofInt (o : Int)), List.Mem.head _, rfl⟩⟩)
        ⟨(fun _ h => by cases h), trivial⟩
      have hSt0 : PCMSt m (PointsToRW linked.tags b (o + 32) i32Td (.int .i32 v))
          (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) := by
        have h1 : PCMSt m (BlockInfo b (BlockMeta.ofBlock blk) ∗
            PointsToRaw b (o + 32) Frac.full (blkSlice blk (o + 32) 4))
            (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) := by
          simp only [multiSliceProp] at hraw
          exact hraw.conseq (psep_emp_right _).mp
        have hsz4 : sizeofTy linked.tags i32Td = 4 :=
          sizeofTy_scalar linked.tags (rfl : scalarKind? i32Td = some (.int .i32))
        have hblEq : blkSlice blk (o + 32) 4 = blkSlice blk (o + 32) (sizeofTy linked.tags i32Td) := by rw [hsz4]
        rw [hblEq] at h1
        exact h1.conseq (raw_pointsToRW_of_readVal_gen (rfl : scalarKind? i32Td = some (.int .i32))
          hb hrw (by rw [hsz4]; omega) hrf')
      have hcall : ∃ s, callState linked versionEnv m os "nghttp2_rcbuf_incref" [.ptr b (Int64.ofInt (o : Int))] = some s := by
        unfold callState; rw [hproto]; exact ⟨_, rfl⟩
      obtain ⟨s, hcall⟩ := hcall
      refine ⟨s, hcall, ?_⟩
      have hd : stepDet linked strict s = some (.callFn "nghttp2_rcbuf_incref"
          (.fnPtr .void [.ptr rcbufTy] false) [(.ptr b (Int64.ofInt (o : Int)), .void)] []
          .returnVal versionEnv [] m os (.stop .void)) := by
        unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
      have hco : coerceCallArgs m [.ptr rcbufTy] false [(.ptr b (Int64.ofInt (o : Int)), .void)] =
          some [.ptr b (Int64.ofInt (o : Int))] := rfl
      have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_rcbuf_incref"
          (rcbufIncrefDynSpec linked.tags) :=
        fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
          (fun i => rcbuf_incref_dyn_body rcbuf_field_ref (n := i)) n
      have hpreSt : PCMSt m ((rcbufIncrefDynSpec linked.tags).pre (b, o, v) [.ptr b (Int64.ofInt (o : Int))])
          (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) :=
        hSt0.intro_pure_left ⟨rfl, Nat.lt_trans (by omega : o + 36 < o + 40) hlim, hlt⟩
      have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
          PCMSt m' (PointsToRW linked.tags b (o + 32) i32Td
            (.int .i32 (if v.toInt == -1 then v else BitVec.ofInt 32 (v.toInt + 1))))
            (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) ∧
          rv = .void) := by
        intro n
        refine wp_of_callState_void hd (hvalid n) rfl hco hpreSt trivial rfl ?_
        intro rv m' os' hsPost _
        obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
        exact ⟨hsQ, rfl⟩
      obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
      have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
      have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
        terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
          (fun p hp => by simp [rcbufTU_fn_nghttp2_rcbuf_incref] at hp; subst hp; rfl)
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
      refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hsQ, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
      have hlo' : 0 ≤ (Int64.ofInt (o : Int)).toInt := by rw [int64_ofNat_toInt (by omega)]; omega
      have hnat' : (Int64.ofInt (o : Int)).toInt.toNat = o := by rw [int64_ofNat_toInt (by omega)]; simp
      have hrfOut := readField_of_pointsToRW rcbuf_field_ref hlo'
        (by rw [hnat']; exact hsQ.conseq (psep_emp_right _).mpr)
      exact ⟨fun h => absurd h (by decide), rfl, by simp [FieldInit, hrfOut], hfr,
        globalsKept_of_framePreserved_writes kept hdisj hfr⟩
  · -- 2. nghttp2_rcbuf_get_buf
    dsimp only [nghttp2_rcbuf_get_buf_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨rcbuf, _ | _⟩ <;> try cases hlen
    obtain ⟨hpreB, hpreL⟩ := hpre
    obtain ⟨s, hs, hsafe, hterm, hres⟩ := StructReturn.rcbuf_get_buf_call kept hpreB hpreL
    exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar =>
      let ⟨hvt, hfr, hgk⟩ := hres rv m' os' hstar
      ⟨fun h => absurd h (by decide), hvt, trivial, hfr, hgk⟩⟩
  · -- 3. nghttp2_rcbuf_is_static
    dsimp only [nghttp2_rcbuf_is_static_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨rcbuf, _ | _⟩ <;> try cases hlen
    obtain ⟨b, off, rfl⟩ := ptr_of_readField_isSome hpre
    have hrfSome : (readVal linked.tags m b (Int64.ofInt (off.toInt + (32 : Nat))) i32Td).isSome := by
      unfold FieldInit readField? at hpre; rw [rcbuf_field_ref] at hpre; simpa [bind, Option.bind] using hpre
    obtain ⟨val, hrf⟩ := Option.isSome_iff_exists.mp hrfSome
    obtain ⟨v, rfl⟩ : ∃ v : BitVec 32, val = .int .i32 v := by
      obtain ⟨_, _, _, _, _, _, _, henc⟩ := readVal_to_raw (rfl : scalarKind? i32Td = some (.int .i32)) hrf
      unfold encodeTyped? at henc
      rcases val with _ | _ | ⟨k, bv⟩ | _ | _ | _ | _ <;> try cases henc
      cases k <;> try cases henc
      exact ⟨bv, rfl⟩
    obtain ⟨oRef, haddF, _, hSt0⟩ :=
      of_frameHalf_readVal_half (allowed := writes []) (rfl : scalarKind? i32Td = some (.int .i32)) hrf
    have hfn : linked.fns "nghttp2_rcbuf_is_static" = some rcbufTU_fn_nghttp2_rcbuf_is_static := rfl
    have hproto : linked.fnProtos "nghttp2_rcbuf_is_static" = some (.int .i32, [.ptr (.const_ rcbufTy)], false) := rfl
    have hcall : ∃ s, callState linked versionEnv m os "nghttp2_rcbuf_is_static" [.ptr b off] = some s := by
      unfold callState; rw [hproto]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hd : stepDet linked strict s = some (.callFn "nghttp2_rcbuf_is_static"
        (.fnPtr (.int .i32) [.ptr (.const_ rcbufTy)] false) [(.ptr b off, .void)] []
        .returnVal versionEnv [] m os (.stop (.int .i32))) := by
      unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr (.const_ rcbufTy)] false [(.ptr b off, .void)] = some [.ptr b off] := rfl
    have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_rcbuf_is_static"
        (rcbufIsStaticSpec linked.tags) :=
      fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
        (fun i => rcbuf_is_static_body rcbuf_field_ref (n := i)) n
    have hpreSt : PCMSt m ((rcbufIsStaticSpec linked.tags).pre (b, off, oRef, v) [.ptr b off])
        (frameHalfPCM m (writes [])) := hSt0.intro_pure_left ⟨rfl, haddF⟩
    have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
        PCMSt m' (PointsTo linked.tags b oRef Frac.half i32Td (.int .i32 v)) (frameHalfPCM m (writes [])) ∧
        (rv = .int .i32 0#32 ∨ rv = .int .i32 1#32)) := by
      intro n
      refine wp_of_callState_val hd (hvalid n) rfl hco hpreSt trivial rfl ?_
      intro rv m' os' hsPost _
      dsimp only [rcbufIsStaticSpec] at hsPost
      obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
      by_cases h : v.toInt = -1
      · have hbeq : (v.toInt == -1) = true := beq_iff_eq.mpr h
        rw [hbeq]
        exact ⟨.int .i32 1#32, castVal_int_self m' (.int .i32) .i32 rfl 1#32, hsQ, Or.inr rfl⟩
      · have hne : (v.toInt == -1) = false := beq_false_of_ne h
        rw [hne]
        exact ⟨.int .i32 0#32, castVal_int_self m' (.int .i32) .i32 rfl 0#32, hsQ, Or.inl rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
    have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
    have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
      terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
        (fun p hp => by simp [rcbufTU_fn_nghttp2_rcbuf_is_static] at hp; subst hp; rfl)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨_, hrv, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    rcases hrv with rfl | rfl
    · exact ⟨fun h => absurd h (by decide), valHasCTy_i32_ret 0#32, Or.inl rfl,
        framePreserved_false_of_writes_nil hfr, globalsKept_of_framePreserved_empty kept hfr⟩
    · exact ⟨fun h => absurd h (by decide), valHasCTy_i32_ret 1#32, Or.inr rfl,
        framePreserved_false_of_writes_nil hfr, globalsKept_of_framePreserved_empty kept hfr⟩

/-! ## 4. `lib/nghttp2_pq.c`: `nghttp2_pq_top`, `nghttp2_pq_empty`, `nghttp2_pq_size` -/

private def pqEmptySpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr pqTy]
  retTy := .int .i32
  ghost := BlockId × Int64 × Nat × BitVec 64
  pre := fun g args =>
    let (b, off, oLen, len) := g
    ⌜args = [.ptr b off] ∧ Int64.ofInt (off.toInt + (16 : Nat)) = Int64.ofInt (oLen : Int)⌝ ∗
    PointsTo tags b oLen Frac.half sizeTd (.int .u64 len)
  post := fun g _ rv =>
    let (b, _, oLen, len) := g
    ⌜rv = .int .i32 (if len.toNat == 0 then 1#32 else 0#32)⌝ ∗
    PointsTo tags b oLen Frac.half sizeTd (.int .u64 len)

private theorem pq_empty_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl' : fieldLayout? prog.tags pqTy "length" = some (16, sizeTd)) :
    PCMBodyValid prog cfg ext n "nghttp2_pq_empty"
      pqTU_fn_nghttp2_pq_empty (pqEmptySpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "pq", ty := .ptr pqTy }] (.int .i32)
    pqTU_fn_nghttp2_pq_empty.body
    (pqEmptySpec prog.tags).pre (pqEmptySpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨b, off, oLen, len⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots,
    pqEmptySpec] at hSt ⊢
  obtain ⟨⟨hargs, haddF⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hlook : (("pq", b1, .ptr pqTy) ::
      (prog.fnStatics "nghttp2_pq_empty" ++ prog.globalEnv)).lookup "pq" =
      some (b1, .ptr pqTy) := rfl
  have hreadP : readVal prog.tags m1 b1 0 (.ptr pqTy) = some (.ptr b off) :=
    PCMSt.read_stackSlot (ty := .ptr pqTy) (lty := .ptr pqTy) rfl
      (hSt.conseq (psep_assoc _ _ _).mp)
  have hreadF : readVal prog.tags m1 b (Int64.ofInt (oLen : Int)) sizeTd = some (.int .u64 len) :=
    PCMSt.readVal (hSt.drop_left.conseq (psep_emp_right _).mpr)
  dsimp only [pqTU_fn_nghttp2_pq_empty]
  refine WP.of_det rfl ?_
  simp only [List.isEmpty, ↓reduceIte]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlook, hreadP, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hfl', haddF, hreadF, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have heq : applyBinary cfg prog.tags m1 .eq (.int .u64 len) sizeTd.decay
      (ofIntCast .i32 0) (.int .i32) =
      some (.int .i32 (if len.toNat == 0 then 1#32 else 0#32), .int .i32) := by
    unfold applyBinary
    simp only [CTy.isPtr, CTy.unqual, CTy.decay, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact evalIntBinary_eq_u64_zero len
  refine WP.of_exprPure (by unfold stepExprPure; simp only [heq, Option.map]; rfl) ?_
  by_cases h : len.toNat = 0
  · simp only [h, beq_self_eq_true, ↓reduceIte]
    refine WP.of_det rfl ?_
    rw [freeStack_nil m1]
    have hsPost := PCMSt.freeStack_step_slot
      (hSt.conseq (psep_mono (psep_emp_right _).mp (psep_pure_intro_left
        (show Val.int .i32 1#32 = .int .i32 (if len.toNat == 0 then 1#32 else 0#32) by simp [h])
        (Entails.refl _))))
      PCMSt.freeStack_empty
    exact hk (.int .i32 1#32) (m1.freeStack [b1]) os hsPost trivial
  · have hne : (len.toNat == 0) = false := beq_false_of_ne h
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    refine WP.of_det rfl ?_
    rw [freeStack_nil m1]
    have hsPost := PCMSt.freeStack_step_slot
      (hSt.conseq (psep_mono (psep_emp_right _).mp (psep_pure_intro_left
        (show Val.int .i32 0#32 = .int .i32 (if len.toNat == 0 then 1#32 else 0#32) by simp [hne])
        (Entails.refl _))))
      PCMSt.freeStack_empty
    exact hk (.int .i32 0#32) (m1.freeStack [b1]) os hsPost trivial

private def pqTopZeroSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr pqTy]
  retTy := .ptr pqEntryTy
  ghost := BlockId × Int64 × Nat
  pre := fun g args =>
    let (b, off, oLen) := g
    ⌜args = [.ptr b off] ∧ Int64.ofInt (off.toInt + (16 : Nat)) = Int64.ofInt (oLen : Int)⌝ ∗
    PointsTo tags b oLen Frac.half sizeTd (.int .u64 0#64)
  post := fun g _ rv =>
    let (b, _, oLen) := g
    ⌜rv = .null⌝ ∗
    PointsTo tags b oLen Frac.half sizeTd (.int .u64 0#64)

private def pqTopNonZeroSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr pqTy]
  retTy := .ptr pqEntryTy
  ghost := BlockId × Int64 × Nat × Nat × BitVec 64 × BlockId × Nat × BlockMeta × Val
  pre := fun g args =>
    let (b, off, oLen, oQ, len, qb, qo, qbm, elem) := g
    ⌜args = [.ptr b off] ∧
      Int64.ofInt (off.toInt + (16 : Nat)) = Int64.ofInt (oLen : Int) ∧
      Int64.ofInt (off.toInt + (0 : Nat)) = Int64.ofInt (oQ : Int) ∧
      len ≠ 0#64 ∧ qo + 8 ≤ qbm.size ∧ qo + 8 < ptrDiffLimit ∧
      (elem = .null ∨ ∃ eb eo, elem = .ptr eb eo)⌝ ∗
    PointsTo tags b oLen frac8 sizeTd (.int .u64 len) ∗
    PointsTo tags b oQ frac8 (.ptr (.ptr pqEntryTy)) (.ptr qb (Int64.ofInt (qo : Int))) ∗
    BlockInfo qb qbm ∗
    PointsTo tags qb qo frac8 (.ptr pqEntryTy) elem
  post := fun g _ rv =>
    let (b, _, oLen, oQ, len, qb, qo, qbm, elem) := g
    ⌜rv = elem⌝ ∗
    PointsTo tags b oLen frac8 sizeTd (.int .u64 len) ∗
    PointsTo tags b oQ frac8 (.ptr (.ptr pqEntryTy)) (.ptr qb (Int64.ofInt (qo : Int))) ∗
    BlockInfo qb qbm ∗
    PointsTo tags qb qo frac8 (.ptr pqEntryTy) elem

private theorem pq_top_zero_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl' : fieldLayout? prog.tags pqTy "length" = some (16, sizeTd)) :
    PCMBodyValid prog cfg ext n "nghttp2_pq_top"
      pqTU_fn_nghttp2_pq_top (pqTopZeroSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "pq", ty := .ptr pqTy }] (.ptr pqEntryTy)
    pqTU_fn_nghttp2_pq_top.body
    (pqTopZeroSpec prog.tags).pre (pqTopZeroSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨b, off, oLen⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots,
    pqTopZeroSpec] at hSt ⊢
  obtain ⟨⟨hargs, haddF⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hlook : (("pq", b1, .ptr pqTy) ::
      (prog.fnStatics "nghttp2_pq_top" ++ prog.globalEnv)).lookup "pq" =
      some (b1, .ptr pqTy) := rfl
  have hreadP : readVal prog.tags m1 b1 0 (.ptr pqTy) = some (.ptr b off) :=
    PCMSt.read_stackSlot (ty := .ptr pqTy) (lty := .ptr pqTy) rfl
      (hSt.conseq (psep_assoc _ _ _).mp)
  have hreadF : readVal prog.tags m1 b (Int64.ofInt (oLen : Int)) sizeTd = some (.int .u64 0#64) :=
    PCMSt.readVal (hSt.drop_left.conseq (psep_emp_right _).mpr)
  dsimp only [pqTU_fn_nghttp2_pq_top]
  refine WP.of_det rfl ?_
  simp only [List.isEmpty, ↓reduceIte]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlook, hreadP, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hfl', haddF, hreadF, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have heq : applyBinary cfg prog.tags m1 .eq (.int .u64 0#64) sizeTd.decay
      (ofIntCast .i32 0) (.int .i32) = some (.int .i32 1#32, .int .i32) := rfl
  refine WP.of_exprPure (by unfold stepExprPure; simp only [heq, Option.map]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  simp only [List.isEmpty, ↓reduceIte]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_det rfl ?_
  rw [freeStack_nil m1]
  exact hk .null (m1.freeStack [b1]) os
    (PCMSt.freeStack_step_slot
      (hSt.conseq (psep_mono (psep_emp_right _).mp (psep_pure_intro_left rfl (Entails.refl _))))
      PCMSt.freeStack_empty) trivial

private theorem pq_top_nonzero_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hflLen' : fieldLayout? prog.tags pqTy "length" = some (16, sizeTd))
    (hflQ' : fieldLayout? prog.tags pqTy "q" = some (0, .ptr (.ptr pqEntryTy))) :
    PCMBodyValid prog cfg ext n "nghttp2_pq_top"
      pqTU_fn_nghttp2_pq_top (pqTopNonZeroSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "pq", ty := .ptr pqTy }] (.ptr pqEntryTy)
    pqTU_fn_nghttp2_pq_top.body
    (pqTopNonZeroSpec prog.tags).pre (pqTopNonZeroSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨b, off, oLen, oQ, len, qb, qo, qbm, elem⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots,
    pqTopNonZeroSpec] at hSt ⊢
  obtain ⟨⟨hargs, haddLen, haddQ, hne0, hqhi, hqlim, helemTy⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hlook : (("pq", b1, .ptr pqTy) ::
      (prog.fnStatics "nghttp2_pq_top" ++ prog.globalEnv)).lookup "pq" =
      some (b1, .ptr pqTy) := rfl
  have hreadP : readVal prog.tags m1 b1 0 (.ptr pqTy) = some (.ptr b off) :=
    PCMSt.read_stackSlot (ty := .ptr pqTy) (lty := .ptr pqTy) rfl (hSt.conseq (psep_assoc _ _ _).mp)
  have hSt1 := hSt.drop_left
  have hreadLen : readVal prog.tags m1 b (Int64.ofInt (oLen : Int)) sizeTd = some (.int .u64 len) :=
    PCMSt.readVal hSt1
  have hSt2 := hSt1.drop_left
  have hreadQ : readVal prog.tags m1 b (Int64.ofInt (oQ : Int)) (.ptr (.ptr pqEntryTy)) =
      some (.ptr qb (Int64.ofInt (qo : Int))) :=
    PCMSt.readVal hSt2
  have hSt3 := hSt2.drop_left
  have hreadElem : readVal prog.tags m1 qb (Int64.ofInt (qo : Int)) (.ptr pqEntryTy) = some elem :=
    PCMSt.readVal (hSt3.drop_left.conseq (psep_emp_right _).mpr)
  obtain ⟨qblk, _, hqb, _, _, _, _, _⟩ :=
    readVal_to_raw (rfl : scalarKind? (.ptr pqEntryTy) = some .ptr) hreadElem
  have hqbmEq : BlockMeta.ofBlock qblk = qbm := PCMSt.blockMeta_eq_of_blocks hSt3 hqb
  dsimp only [pqTU_fn_nghttp2_pq_top]
  refine WP.of_det rfl ?_
  simp only [List.isEmpty, ↓reduceIte]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlook, hreadP, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hflLen', haddLen, hreadLen, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have hneNat : len.toNat ≠ 0 := by
    intro h0; apply hne0; apply BitVec.eq_of_toNat_eq; simpa using h0
  have heq : applyBinary cfg prog.tags m1 .eq (.int .u64 len) sizeTd.decay
      (ofIntCast .i32 0) (.int .i32) = some (.int .i32 0#32, .int .i32) := by
    unfold applyBinary
    simp only [CTy.isPtr, CTy.unqual, CTy.decay, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rw [evalIntBinary_eq_u64_zero len]; simp [hneNat]
  refine WP.of_exprPure (by unfold stepExprPure; simp only [heq, Option.map]; rfl) ?_
  -- false branch: return pq->q[0]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  simp only [List.isEmpty, ↓reduceIte]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlook, hreadP, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hflQ', haddQ, hreadQ, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have hqsz : qbm.size = qblk.size := by rw [← hqbmEq]; rfl
  have hidx : evalPtrAdd cfg prog.tags m1 (.ptr qb (Int64.ofInt (qo : Int))) (.ptr pqEntryTy) 0 =
      some (.ptr qb (Int64.ofInt (qo : Int))) := by
    have ho : (Int64.ofInt (qo : Int)).toInt = (qo : Int) := int64_ofNat_toInt (by omega)
    unfold evalPtrAdd
    by_cases hcfg : cfg.allowAddZeroAny
    · simp [hcfg]
    · simp [hcfg, hqb, ho, show qo ≤ qblk.size from by omega]
  refine WP.of_exprPure (by
    dsimp only [stepExprPure, readPlace, valAsInt?, CTy.decay, CTy.unqual, IntKind.signed]
    change ((evalPtrAdd cfg prog.tags m1 (.ptr qb (Int64.ofInt (qo : Int))) (.ptr pqEntryTy) 0).bind fun x =>
      match x with
      | .ptr b off => (Option.map (fun v => ExprRes.rval v (.ptr pqEntryTy)) (readVal prog.tags m1 b off (.ptr pqEntryTy))).bind
          fun r => pure (ExprState.ret r [], m1, [])
      | _ => none) = _
    rw [hidx, Option.bind_some]; dsimp only; rw [hreadElem]; rfl) ?_
  rcases helemTy with rfl | ⟨eb, eo, rfl⟩
  · refine WP.of_det rfl ?_
    rw [freeStack_nil m1]
    exact hk .null (m1.freeStack [b1]) os
      (PCMSt.freeStack_step_slot
        (hSt.conseq (psep_mono (psep_emp_right _).mp (psep_pure_intro_left rfl (Entails.refl _))))
        PCMSt.freeStack_empty) trivial
  · refine WP.of_det rfl ?_
    rw [freeStack_nil m1]
    exact hk (.ptr eb eo) (m1.freeStack [b1]) os
      (PCMSt.freeStack_step_slot
        (hSt.conseq (psep_mono (psep_emp_right _).mp (psep_pure_intro_left rfl (Entails.refl _))))
        PCMSt.freeStack_empty) trivial

theorem pq_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ pqTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (c.fnName = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept 0 m0 m' := by
  obtain ⟨rfl, rfl, rfl⟩ := init_linked hi
  simp only [pqTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · -- 1. nghttp2_pq_top
    dsimp only [nghttp2_pq_top_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨pq, _ | _⟩ <;> try cases hlen
    have hfn : linked.fns "nghttp2_pq_top" = some pqTU_fn_nghttp2_pq_top := rfl
    have hproto : linked.fnProtos "nghttp2_pq_top" = some (.ptr pqEntryTy, [.ptr pqTy], false) := rfl
    have hzeroCase : ∀ (h0 : readField? linked.tags m pq "nghttp2_pq" "length" = some (.int .u64 0#64)),
        ∃ s, callState linked versionEnv m os "nghttp2_pq_top" [pq] = some s ∧
          Safe linked strict Libc.ExtStep s ∧ TerminatesSafely linked strict Libc.ExtStep s ∧
          ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
            ("nghttp2_pq_top" = "nghttp2_version" → rv = .null ∨ ∃ b ty,
              (linked.fnStatics "nghttp2_pq_top" ++ linked.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
            ValHasCTy (.ptr pqEntryTy) rv ∧
            ((readField? linked.tags m pq "nghttp2_pq" "length" = some (.int .u64 0#64) → rv = .null) ∧
             ∀ len : BitVec 64, readField? linked.tags m pq "nghttp2_pq" "length" = some (.int .u64 len) →
               len ≠ 0#64 → ∃ qb qoff, readField? linked.tags m pq "nghttp2_pq" "q" = some (.ptr qb qoff) ∧
                 readVal linked.tags m qb qoff (.ptr (.structTy "nghttp2_pq_entry")) = some rv) ∧
            FramePreserved m m' (fun _ => False) ∧ GlobalsKept 0 m0 m' := by
      intro h0
      obtain ⟨b, off, rfl⟩ := ptr_of_readField_eq_some h0
      have hrf' : readVal linked.tags m b (Int64.ofInt (off.toInt + (16 : Nat))) sizeTd =
          some (.int .u64 0#64) := by
        unfold readField? at h0; rw [pq_field_length] at h0; simpa [bind, Option.bind] using h0
      obtain ⟨oLen, haddF, _, hSt0⟩ :=
        of_frameHalf_readVal_half (allowed := writes []) (rfl : scalarKind? sizeTd = some (.int .u64)) hrf'
      have hcall : ∃ s, callState linked versionEnv m os "nghttp2_pq_top" [.ptr b off] = some s := by
        unfold callState; rw [hproto]; exact ⟨_, rfl⟩
      obtain ⟨s, hcall⟩ := hcall
      refine ⟨s, hcall, ?_⟩
      have hd : stepDet linked strict s = some (.callFn "nghttp2_pq_top"
          (.fnPtr (.ptr pqEntryTy) [.ptr pqTy] false) [(.ptr b off, .void)] []
          .returnVal versionEnv [] m os (.stop (.ptr pqEntryTy))) := by
        unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
      have hco : coerceCallArgs m [.ptr pqTy] false [(.ptr b off, .void)] = some [.ptr b off] := rfl
      have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_pq_top"
          (pqTopZeroSpec linked.tags) :=
        fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
          (fun i => pq_top_zero_body pq_ty_field_length (n := i)) n
      have hpreSt : PCMSt m ((pqTopZeroSpec linked.tags).pre (b, off, oLen) [.ptr b off])
          (frameHalfPCM m (writes [])) := hSt0.intro_pure_left ⟨rfl, haddF⟩
      have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
          PCMSt m' (PointsTo linked.tags b oLen Frac.half sizeTd (.int .u64 0#64)) (frameHalfPCM m (writes [])) ∧
          rv = .null) := by
        intro n
        refine wp_of_callState_val hd (hvalid n) rfl hco hpreSt trivial rfl ?_
        intro rv m' os' hsPost _
        obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
        exact ⟨.null, rfl, hsQ, rfl⟩
      obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
      have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
      have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
        terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
          (fun _ _ => rfl)
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
      refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨_, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
      refine ⟨fun h => absurd h (by decide), Or.inl rfl, ⟨fun _ => rfl, fun len hlen' hne => ?_⟩,
        framePreserved_false_of_writes_nil hfr, globalsKept_of_framePreserved_empty kept hfr⟩
      rw [h0, Option.some.injEq] at hlen'; injection hlen' with _ hEq; exact False.elim (hne hEq.symm)
    rcases hpre with h0 | ⟨hfiLen, ⟨qb, qoff, elem, hrfQ, hrvElem⟩⟩
    · exact hzeroCase h0
    · obtain ⟨b, off, rfl⟩ := ptr_of_readField_isSome hfiLen
      have hrfLenSome : (readVal linked.tags m b (Int64.ofInt (off.toInt + (16 : Nat))) sizeTd).isSome := by
        unfold FieldInit readField? at hfiLen; rw [pq_field_length] at hfiLen
        simpa [bind, Option.bind] using hfiLen
      obtain ⟨lval, hrfLen⟩ := Option.isSome_iff_exists.mp hrfLenSome
      obtain ⟨len, rfl⟩ : ∃ len : BitVec IntKind.u64.bits, lval = .int .u64 len := by
        obtain ⟨_, _, _, _, _, _, _, henc⟩ := readVal_to_raw (rfl : scalarKind? sizeTd = some (.int .u64)) hrfLen
        unfold encodeTyped? at henc
        rcases lval with _ | _ | ⟨k, bv⟩ | _ | _ | _ | _ <;> try cases henc
        cases k <;> try cases henc
        exact ⟨bv, rfl⟩
      by_cases hlen0 : len = 0#64
      · subst hlen0
        have h0 : readField? linked.tags m (.ptr b off) "nghttp2_pq" "length" = some (.int .u64 0#64) := by
          unfold readField?; rw [pq_field_length]; simpa [bind, Option.bind] using hrfLen
        exact hzeroCase h0
      · have hrfQ' : readVal linked.tags m b (Int64.ofInt (off.toInt + (0 : Nat))) (.ptr (.ptr pqEntryTy)) =
            some (.ptr qb qoff) := by
          unfold readField? at hrfQ; rw [pq_field_q] at hrfQ; simpa [bind, Option.bind] using hrfQ
        have hrvElem' : readVal linked.tags m qb qoff (.ptr pqEntryTy) = some elem := hrvElem
        obtain ⟨blkL, bsL, hbL, hloL, hhiL, _, _, hencL⟩ :=
          readVal_to_raw (rfl : scalarKind? sizeTd = some (.int .u64)) hrfLen
        obtain ⟨blkQ, bsQ, hbQ, hloQ, hhiQ, _, _, hencQ⟩ :=
          readVal_to_raw (rfl : scalarKind? (.ptr (.ptr pqEntryTy)) = some .ptr) hrfQ'
        obtain ⟨blkE, bsE, hbE, hloE, hhiE, _, _, hencE⟩ :=
          readVal_to_raw (rfl : scalarKind? (.ptr pqEntryTy) = some .ptr) hrvElem'
        have hsz8s : sizeofTy linked.tags sizeTd = 8 :=
          sizeofTy_scalar linked.tags (rfl : scalarKind? sizeTd = some (.int .u64))
        have hsz8pp : sizeofTy linked.tags (.ptr (.ptr pqEntryTy)) = 8 :=
          sizeofTy_scalar linked.tags (rfl : scalarKind? (.ptr (.ptr pqEntryTy)) = some .ptr)
        have hsz8p : sizeofTy linked.tags (.ptr pqEntryTy) = 8 :=
          sizeofTy_scalar linked.tags (rfl : scalarKind? (.ptr pqEntryTy) = some .ptr)
        have hlenL : bsL.length = 8 := by rw [(encodeTyped?_length linked.tags hencL).1, hsz8s]
        have hlenQ : bsQ.length = 8 := by rw [(encodeTyped?_length linked.tags hencQ).1, hsz8pp]
        have hlenE : bsE.length = 8 := by rw [(encodeTyped?_length linked.tags hencE).1, hsz8p]
        have helemTy : elem = .null ∨ ∃ eb eo, elem = .ptr eb eo := by
          unfold encodeTyped? at hencE
          rcases elem with _ | _ | _ | ⟨eb, eo⟩ | _ | _ | _ <;> try cases hencE
          · exact Or.inr ⟨eb, eo, rfl⟩
          · exact Or.inl rfl
        let oLen := (Int64.ofInt (off.toInt + (16 : Nat))).toInt.toNat
        let oQ := (Int64.ofInt (off.toInt + (0 : Nat))).toInt.toNat
        let qo := qoff.toInt.toNat
        have hlimL : oLen + 8 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega : oLen + 8 ≤ blkL.size) blkL.sizeLt
        have hlimQ : oQ + 8 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega : oQ + 8 ≤ blkQ.size) blkQ.sizeLt
        have hlimE : qo + 8 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega : qo + 8 ≤ blkE.size) blkE.sizeLt
        have haddLen : Int64.ofInt (off.toInt + (16 : Nat)) = Int64.ofInt (oLen : Int) := int64_eq_ofNat hloL
        have haddQ : Int64.ofInt (off.toInt + (0 : Nat)) = Int64.ofInt (oQ : Int) := int64_eq_ofNat hloQ
        have hqoffEq : qoff = Int64.ofInt (qo : Int) := int64_eq_ofNat hloE
        have hraw3 := of_frameHalf_ro3 (m := m) (allowed := writes [])
          hbL (by omega : oLen + 8 ≤ blkL.size)
          hbQ (by omega : oQ + 8 ≤ blkQ.size)
          hbE (by omega : qo + 8 ≤ blkE.size)
        have hPt1 : BlockInfo b (BlockMeta.ofBlock blkL) ∗ PointsToRaw b oLen frac8 (blkSlice blkL oLen 8) ⊢
            PointsTo linked.tags b oLen frac8 sizeTd (.int .u64 len) := by
          have h1 : blkSlice blkL oLen 8 = blkSlice blkL oLen (sizeofTy linked.tags sizeTd) := by rw [hsz8s]
          rw [h1]
          exact raw_pointsTo_of_readVal_gen (rfl : scalarKind? sizeTd = some (.int .u64))
            hbL (by rw [hsz8s]; omega) (haddLen ▸ hrfLen)
        have hPt2 : BlockInfo b (BlockMeta.ofBlock blkQ) ∗ PointsToRaw b oQ frac8 (blkSlice blkQ oQ 8) ⊢
            PointsTo linked.tags b oQ frac8 (.ptr (.ptr pqEntryTy)) (.ptr qb (Int64.ofInt (qo : Int))) := by
          have h1 : blkSlice blkQ oQ 8 = blkSlice blkQ oQ (sizeofTy linked.tags (.ptr (.ptr pqEntryTy))) := by rw [hsz8pp]
          rw [h1]
          exact raw_pointsTo_of_readVal_gen (rfl : scalarKind? (.ptr (.ptr pqEntryTy)) = some .ptr)
            hbQ (by rw [hsz8pp]; omega) (hqoffEq ▸ haddQ ▸ hrfQ')
        have hPt3 : BlockInfo qb (BlockMeta.ofBlock blkE) ∗ PointsToRaw qb qo frac8 (blkSlice blkE qo 8) ⊢
            BlockInfo qb (BlockMeta.ofBlock blkE) ∗ PointsTo linked.tags qb qo frac8 (.ptr pqEntryTy) elem := by
          have hdup : BlockInfo qb (BlockMeta.ofBlock blkE) ∗ PointsToRaw qb qo frac8 (blkSlice blkE qo 8) ⊢
              BlockInfo qb (BlockMeta.ofBlock blkE) ∗
              (BlockInfo qb (BlockMeta.ofBlock blkE) ∗ PointsToRaw qb qo frac8 (blkSlice blkE qo 8)) :=
            (psep_mono_left (BlockInfo_dup_equiv qb (BlockMeta.ofBlock blkE)).mpr).trans (psep_assoc _ _ _).mp
          refine hdup.trans (psep_mono_right ?_)
          have h1 : blkSlice blkE qo 8 = blkSlice blkE qo (sizeofTy linked.tags (.ptr pqEntryTy)) := by rw [hsz8p]
          rw [h1]
          exact raw_pointsTo_of_readVal_gen (rfl : scalarKind? (.ptr pqEntryTy) = some .ptr)
            hbE (by rw [hsz8p]; omega) (hqoffEq ▸ hrvElem')
        have hSt0 : PCMSt m
            (PointsTo linked.tags b oLen frac8 sizeTd (.int .u64 len) ∗
             PointsTo linked.tags b oQ frac8 (.ptr (.ptr pqEntryTy)) (.ptr qb (Int64.ofInt (qo : Int))) ∗
             BlockInfo qb (BlockMeta.ofBlock blkE) ∗
             PointsTo linked.tags qb qo frac8 (.ptr pqEntryTy) elem) (frameHalfPCM m (writes [])) :=
          hraw3.conseq (psep_mono hPt1 (psep_mono hPt2 hPt3))
        have hcall : ∃ s, callState linked versionEnv m os "nghttp2_pq_top" [.ptr b off] = some s := by
          unfold callState; rw [hproto]; exact ⟨_, rfl⟩
        obtain ⟨s, hcall⟩ := hcall
        refine ⟨s, hcall, ?_⟩
        have hd : stepDet linked strict s = some (.callFn "nghttp2_pq_top"
            (.fnPtr (.ptr pqEntryTy) [.ptr pqTy] false) [(.ptr b off, .void)] []
            .returnVal versionEnv [] m os (.stop (.ptr pqEntryTy))) := by
          unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
        have hco : coerceCallArgs m [.ptr pqTy] false [(.ptr b off, .void)] = some [.ptr b off] := rfl
        have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_pq_top"
            (pqTopNonZeroSpec linked.tags) :=
          fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
            (fun i => pq_top_nonzero_body pq_ty_field_length pq_ty_field_q (n := i)) n
        have hpreSt : PCMSt m ((pqTopNonZeroSpec linked.tags).pre
            (b, off, oLen, oQ, len, qb, qo, BlockMeta.ofBlock blkE, elem) [.ptr b off])
            (frameHalfPCM m (writes [])) :=
          hSt0.intro_pure_left ⟨rfl, haddLen, haddQ, hlen0, by change qo + 8 ≤ blkE.size; omega, hlimE, helemTy⟩
        have hwp' : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
            PCMSt m' (PointsTo linked.tags b oLen frac8 sizeTd (.int .u64 len)) (frameHalfPCM m (writes [])) ∧
            rv = elem) := by
          intro n
          refine wp_of_callState_val hd (hvalid n) rfl hco hpreSt trivial rfl ?_
          intro rv m' os' hsPost _
          dsimp only [pqTopNonZeroSpec] at hsPost
          obtain ⟨hrvEq, hsQ⟩ := hsPost.elim_pure_left
          rw [hrvEq]
          have hcastE : castVal m' (.ptr pqEntryTy) elem = some elem := by
            rcases helemTy with rfl | ⟨eb, eo, rfl⟩ <;> rfl
          exact ⟨elem, hcastE, hsQ.drop_right, rfl⟩
        obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp'
        have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
        have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
          terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
            (fun _ _ => rfl)
            (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
        refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
        obtain ⟨_, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
        have hrfLenOut : readField? linked.tags m (.ptr b off) "nghttp2_pq" "length" = some (.int .u64 len) := by
          unfold readField?; rw [pq_field_length]; simpa [bind, Option.bind] using hrfLen
        refine ⟨fun h => absurd h (by decide), ?_, ⟨fun h0 => ?_, fun _ _ _ => ⟨qb, qoff, hrfQ, hrvElem⟩⟩,
          framePreserved_false_of_writes_nil hfr, globalsKept_of_framePreserved_empty kept hfr⟩
        · rcases helemTy with rfl | ⟨eb, eo, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨eb, eo, rfl⟩
        · rw [hrfLenOut, Option.some.injEq] at h0; injection h0 with _ hEq; exact False.elim (hlen0 hEq)
  · -- 2. nghttp2_pq_empty
    dsimp only [nghttp2_pq_empty_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨pq, _ | _⟩ <;> try cases hlen
    obtain ⟨b, off, rfl⟩ := ptr_of_readField_isSome hpre
    have hrfSome : (readVal linked.tags m b (Int64.ofInt (off.toInt + (16 : Nat))) sizeTd).isSome := by
      unfold FieldInit readField? at hpre; rw [pq_field_length] at hpre; simpa [bind, Option.bind] using hpre
    obtain ⟨val, hrf⟩ := Option.isSome_iff_exists.mp hrfSome
    obtain ⟨len, rfl⟩ : ∃ len : BitVec 64, val = .int .u64 len := by
      obtain ⟨_, _, _, _, _, _, _, henc⟩ := readVal_to_raw (rfl : scalarKind? sizeTd = some (.int .u64)) hrf
      unfold encodeTyped? at henc
      rcases val with _ | _ | ⟨k, bv⟩ | _ | _ | _ | _ <;> try cases henc
      cases k <;> try cases henc
      exact ⟨bv, rfl⟩
    obtain ⟨oLen, haddF, _, hSt0⟩ :=
      of_frameHalf_readVal_half (allowed := writes []) (rfl : scalarKind? sizeTd = some (.int .u64)) hrf
    have hfn : linked.fns "nghttp2_pq_empty" = some pqTU_fn_nghttp2_pq_empty := rfl
    have hproto : linked.fnProtos "nghttp2_pq_empty" = some (.int .i32, [.ptr pqTy], false) := rfl
    have hcall : ∃ s, callState linked versionEnv m os "nghttp2_pq_empty" [.ptr b off] = some s := by
      unfold callState; rw [hproto]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hd : stepDet linked strict s = some (.callFn "nghttp2_pq_empty"
        (.fnPtr (.int .i32) [.ptr pqTy] false) [(.ptr b off, .void)] []
        .returnVal versionEnv [] m os (.stop (.int .i32))) := by
      unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr pqTy] false [(.ptr b off, .void)] = some [.ptr b off] := rfl
    have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_pq_empty"
        (pqEmptySpec linked.tags) :=
      fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
        (fun i => pq_empty_body pq_ty_field_length (n := i)) n
    have hpreSt : PCMSt m ((pqEmptySpec linked.tags).pre (b, off, oLen, len) [.ptr b off])
        (frameHalfPCM m (writes [])) := hSt0.intro_pure_left ⟨rfl, haddF⟩
    have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
        PCMSt m' (PointsTo linked.tags b oLen Frac.half sizeTd (.int .u64 len)) (frameHalfPCM m (writes [])) ∧
        (rv = .int .i32 0#32 ∨ rv = .int .i32 1#32)) := by
      intro n
      refine wp_of_callState_val hd (hvalid n) rfl hco hpreSt trivial rfl ?_
      intro rv m' os' hsPost _
      dsimp only [pqEmptySpec] at hsPost
      obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
      by_cases h : len.toNat = 0
      · have hbeq : (len.toNat == 0) = true := beq_iff_eq.mpr h
        rw [hbeq]
        exact ⟨.int .i32 1#32, castVal_int_self m' (.int .i32) .i32 rfl 1#32, hsQ, Or.inr rfl⟩
      · have hne : (len.toNat == 0) = false := beq_false_of_ne h
        rw [hne]
        exact ⟨.int .i32 0#32, castVal_int_self m' (.int .i32) .i32 rfl 0#32, hsQ, Or.inl rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
    have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
    have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
      terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
        (fun _ _ => rfl)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨_, hrv, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    rcases hrv with rfl | rfl
    · exact ⟨fun h => absurd h (by decide), valHasCTy_i32_ret 0#32, Or.inl rfl,
        framePreserved_false_of_writes_nil hfr, globalsKept_of_framePreserved_empty kept hfr⟩
    · exact ⟨fun h => absurd h (by decide), valHasCTy_i32_ret 1#32, Or.inr rfl,
        framePreserved_false_of_writes_nil hfr, globalsKept_of_framePreserved_empty kept hfr⟩
  · -- 3. nghttp2_pq_size
    dsimp only [nghttp2_pq_size_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨pq, _ | _⟩ <;> try cases hlen
    have hok := u64_field_getter_call_ok (fnName := "nghttp2_pq_size") (pName := "pq")
      (tag := "nghttp2_pq") (fld := "length") (inner := pqTy) (foff := 16)
      (fn := pqTU_fn_nghttp2_pq_size)
      (by decide) rfl rfl rfl rfl rfl rfl pq_ty_field_length pq_field_length m kept os pq hpre
    obtain ⟨s, hcs, hsafe, hterm, hpost⟩ := hok
    refine ⟨s, hcs, hsafe, hterm, fun rv m' os' hr => ?_⟩
    obtain ⟨hv, htr, ⟨v, rfl, hfe⟩, hfr, hgl⟩ := hpost rv m' os' hr
    exact ⟨hv, htr, hfe, hfr, hgl⟩

/-! ## 5. `lib/nghttp2_queue.c`: `nghttp2_queue_empty` -/

private def queueEmptySpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr queueTy]
  retTy := .int .i32
  ghost := BlockId × Int64 × Nat × Val
  pre := fun g args =>
    let (b, off, oFront, fv) := g
    ⌜args = [.ptr b off] ∧ Int64.ofInt (off.toInt + (0 : Nat)) = Int64.ofInt (oFront : Int) ∧
      (fv = .null ∨ ∃ fb fo, fv = .ptr fb fo)⌝ ∗
    PointsTo tags b oFront Frac.half (.ptr queueCellTy) fv
  post := fun g _ rv =>
    let (b, _, oFront, fv) := g
    ⌜rv = .int .i32 (if fv == .null then 1#32 else 0#32)⌝ ∗
    PointsTo tags b oFront Frac.half (.ptr queueCellTy) fv

private theorem queue_empty_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl' : fieldLayout? prog.tags queueTy "front" = some (0, .ptr queueCellTy)) :
    PCMBodyValid prog cfg ext n "nghttp2_queue_empty"
      queueTU_fn_nghttp2_queue_empty (queueEmptySpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "queue", ty := .ptr queueTy }] (.int .i32)
    queueTU_fn_nghttp2_queue_empty.body
    (queueEmptySpec prog.tags).pre (queueEmptySpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨b, off, oFront, fv⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots,
    queueEmptySpec] at hSt ⊢
  obtain ⟨⟨hargs, haddF, hfv⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hlook : (("queue", b1, .ptr queueTy) ::
      (prog.fnStatics "nghttp2_queue_empty" ++ prog.globalEnv)).lookup "queue" =
      some (b1, .ptr queueTy) := rfl
  have hreadP : readVal prog.tags m1 b1 0 (.ptr queueTy) = some (.ptr b off) :=
    PCMSt.read_stackSlot (ty := .ptr queueTy) (lty := .ptr queueTy) rfl
      (hSt.conseq (psep_assoc _ _ _).mp)
  have hreadF : readVal prog.tags m1 b (Int64.ofInt (oFront : Int)) (.ptr queueCellTy) = some fv :=
    PCMSt.readVal (hSt.drop_left.conseq (psep_emp_right _).mpr)
  dsimp only [queueTU_fn_nghttp2_queue_empty]
  refine WP.of_det rfl ?_
  simp only [List.isEmpty, ↓reduceIte]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlook, hreadP, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hfl', haddF, hreadF, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure rfl ?_
  rcases hfv with rfl | ⟨fb, fo, rfl⟩
  · refine WP.of_exprPure rfl ?_
    refine WP.of_det rfl ?_
    rw [freeStack_nil m1]
    exact hk (.int .i32 1#32) (m1.freeStack [b1]) os
      (PCMSt.freeStack_step_slot
        (hSt.conseq (psep_mono (psep_emp_right _).mp (psep_pure_intro_left rfl (Entails.refl _))))
        PCMSt.freeStack_empty) trivial
  · refine WP.of_exprPure rfl ?_
    refine WP.of_det rfl ?_
    rw [freeStack_nil m1]
    exact hk (.int .i32 0#32) (m1.freeStack [b1]) os
      (PCMSt.freeStack_step_slot
        (hSt.conseq (psep_mono (psep_emp_right _).mp (psep_pure_intro_left rfl (Entails.refl _))))
        PCMSt.freeStack_empty) trivial

theorem queue_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ queueTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (c.fnName = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept 0 m0 m' := by
  obtain ⟨rfl, rfl, rfl⟩ := init_linked hi
  simp only [queueTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  dsimp only [nghttp2_queue_empty_contract] at hlen hty hpre ⊢
  rcases args with _ | ⟨queue, _ | _⟩ <;> try cases hlen
  obtain ⟨b, off, rfl⟩ := ptr_of_readField_isSome hpre
  have hrfSome : (readVal linked.tags m b (Int64.ofInt (off.toInt + (0 : Nat))) (.ptr queueCellTy)).isSome := by
    unfold FieldInit readField? at hpre; rw [queue_field_front] at hpre; simpa [bind, Option.bind] using hpre
  obtain ⟨fv, hrf⟩ := Option.isSome_iff_exists.mp hrfSome
  have hfv : fv = .null ∨ ∃ fb fo, fv = .ptr fb fo := by
    obtain ⟨_, _, _, _, _, _, _, henc⟩ := readVal_to_raw (rfl : scalarKind? (.ptr queueCellTy) = some .ptr) hrf
    unfold encodeTyped? at henc
    rcases fv with _ | _ | _ | ⟨fb, fo⟩ | _ | _ | _ <;> try cases henc
    · exact Or.inr ⟨fb, fo, rfl⟩
    · exact Or.inl rfl
  obtain ⟨oFront, haddF, _, hSt0⟩ :=
    of_frameHalf_readVal_half (allowed := writes []) (rfl : scalarKind? (.ptr queueCellTy) = some .ptr) hrf
  have hfn : linked.fns "nghttp2_queue_empty" = some queueTU_fn_nghttp2_queue_empty := rfl
  have hproto : linked.fnProtos "nghttp2_queue_empty" = some (.int .i32, [.ptr queueTy], false) := rfl
  have hcall : ∃ s, callState linked versionEnv m os "nghttp2_queue_empty" [.ptr b off] = some s := by
    unfold callState; rw [hproto]; exact ⟨_, rfl⟩
  obtain ⟨s, hcall⟩ := hcall
  refine ⟨s, hcall, ?_⟩
  have hd : stepDet linked strict s = some (.callFn "nghttp2_queue_empty"
      (.fnPtr (.int .i32) [.ptr queueTy] false) [(.ptr b off, .void)] []
      .returnVal versionEnv [] m os (.stop (.int .i32))) := by
    unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
  have hco : coerceCallArgs m [.ptr queueTy] false [(.ptr b off, .void)] = some [.ptr b off] := rfl
  have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_queue_empty"
      (queueEmptySpec linked.tags) :=
    fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
      (fun i => queue_empty_body queue_ty_field_front (n := i)) n
  have hpreSt : PCMSt m ((queueEmptySpec linked.tags).pre (b, off, oFront, fv) [.ptr b off])
      (frameHalfPCM m (writes [])) := hSt0.intro_pure_left ⟨rfl, haddF, hfv⟩
  have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
      PCMSt m' (PointsTo linked.tags b oFront Frac.half (.ptr queueCellTy) fv) (frameHalfPCM m (writes [])) ∧
      (rv = .int .i32 0#32 ∨ rv = .int .i32 1#32)) := by
    intro n
    refine wp_of_callState_val hd (hvalid n) rfl hco hpreSt trivial rfl ?_
    intro rv m' os' hsPost _
    dsimp only [queueEmptySpec] at hsPost
    obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
    rcases hfv with rfl | ⟨fb, fo, rfl⟩
    · exact ⟨.int .i32 1#32, castVal_int_self m' (.int .i32) .i32 rfl 1#32, hsQ, Or.inr rfl⟩
    · exact ⟨.int .i32 0#32, castVal_int_self m' (.int .i32) .i32 rfl 0#32, hsQ, Or.inl rfl⟩
  obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
  have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
  have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
    terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
      (fun p hp => by simp [queueTU_fn_nghttp2_queue_empty] at hp; subst hp; rfl)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
  refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨_, hrv, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
  rcases hrv with rfl | rfl
  · exact ⟨fun h => absurd h (by decide), valHasCTy_i32_ret 0#32, Or.inl rfl,
      framePreserved_false_of_writes_nil hfr, globalsKept_of_framePreserved_empty kept hfr⟩
  · exact ⟨fun h => absurd h (by decide), valHasCTy_i32_ret 1#32, Or.inr rfl,
      framePreserved_false_of_writes_nil hfr, globalsKept_of_framePreserved_empty kept hfr⟩

/-! ## 6. `lib/nghttp2_map.c`: `nghttp2_map_clear` & `nghttp2_map_size` -/

private theorem linked_fnProtos_memset :
    linked.fnProtos "memset" = some (.ptr .void, [.ptr .void, .int .i32, sizeTd], false) := rfl

private theorem linked_enum_memset :
    enumConst? linked.tags "memset" = none := by
  rw [enumConst_eq_aux]; decide +kernel

private def mapClearZeroSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr mapTy]
  retTy := .void
  ghost := BlockId × Int64 × Nat
  pre := fun g args =>
    let (b, off, oSz) := g
    ⌜args = [.ptr b off] ∧ Int64.ofInt (off.toInt + (40 : Nat)) = Int64.ofInt (oSz : Int)⌝ ∗
    PointsTo tags b oSz Frac.half sizeTd (.int .u64 0#64)
  post := fun g _ rv =>
    let (b, _, oSz) := g
    ⌜rv = .void⌝ ∗
    PointsTo tags b oSz Frac.half sizeTd (.int .u64 0#64)

private def mapClearNonZeroSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr mapTy]
  retTy := .void
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BlockId × Nat × BlockMeta × List MemByte
  pre := fun g args =>
    let (b, o, sz, hb, bp, op, pbm, oldBs) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 56 < ptrDiffLimit ∧
      sz ≠ 0#64 ∧ hb.toNat < 61 ∧ pbm.perm = .rw ∧
      oldBs.length = 8 * (1 <<< hb.toNat) ∧
      op + 8 * (1 <<< hb.toNat) ≤ pbm.size ∧
      op + 8 * (1 <<< hb.toNat) < ptrDiffLimit⌝ ∗
    PointsToRW tags b (o + 40) sizeTd (.int .u64 sz) ∗
    PointsTo tags b (o + 8) Frac.half (.ptr sizeTd) (.ptr bp (Int64.ofInt (op : Int))) ∗
    PointsTo tags b (o + 48) Frac.half sizeTd (.int .u64 hb) ∗
    BlockInfo bp pbm ∗
    PointsToRaw bp op Frac.full oldBs
  post := fun g _ rv =>
    let (b, o, _, hb, bp, op, pbm, _) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags b (o + 40) sizeTd (.int .u64 0#64) ∗
    PointsTo tags b (o + 8) Frac.half (.ptr sizeTd) (.ptr bp (Int64.ofInt (op : Int))) ∗
    PointsTo tags b (o + 48) Frac.half sizeTd (.int .u64 hb) ∗
    BlockInfo bp pbm ∗
    PointsToRaw bp op Frac.full (List.replicate (8 * (1 <<< hb.toNat)) (.byte 0))

private theorem map_clear_zero_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hflSz : fieldLayout? prog.tags (.structTy "nghttp2_map") "size" = some (40, sizeTd)) :
    PCMBodyValid prog cfg ext n "nghttp2_map_clear"
      mapTU_fn_nghttp2_map_clear (mapClearZeroSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "map", ty := .ptr mapTy }] .void
    mapTU_fn_nghttp2_map_clear.body
    (mapClearZeroSpec prog.tags).pre (mapClearZeroSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨b, off, oSz⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots,
    mapClearZeroSpec] at hSt ⊢
  obtain ⟨⟨hargs, haddF⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hfl' : fieldLayout? prog.tags mapTy "size" = some (40, sizeTd) := by
    simpa [fieldLayout?, CTy.unqual] using hflSz
  have hlook : (("map", b1, .ptr mapTy) ::
      (prog.fnStatics "nghttp2_map_clear" ++ prog.globalEnv)).lookup "map" =
      some (b1, .ptr mapTy) := rfl
  have hreadP : readVal prog.tags m1 b1 0 (.ptr mapTy) = some (.ptr b off) :=
    PCMSt.read_stackSlot (ty := .ptr mapTy) (lty := .ptr mapTy) rfl
      (hSt.conseq (psep_assoc _ _ _).mp)
  have hreadF : readVal prog.tags m1 b (Int64.ofInt (oSz : Int)) sizeTd = some (.int .u64 0#64) :=
    PCMSt.readVal (hSt.drop_left.conseq (psep_emp_right _).mpr)
  dsimp only [mapTU_fn_nghttp2_map_clear]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlook, hreadP, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hfl', haddF, hreadF, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have heq : applyBinary cfg prog.tags m1 .eq (.int .u64 0#64) sizeTd.decay
      (ofIntCast .i32 0) (.int .i32) = some (.int .i32 1#32, .int .i32) := rfl
  refine WP.of_exprPure (by unfold stepExprPure; simp only [heq, Option.map]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  simp only [List.isEmpty, ↓reduceIte]
  refine WP.of_det rfl ?_
  rw [freeStack_nil m1]
  exact hk .void (m1.freeStack [b1]) os
    (PCMSt.freeStack_step_slot
      (hSt.conseq (psep_mono (psep_emp_right _).mp (psep_pure_intro_left rfl (Entails.refl _))))
      PCMSt.freeStack_empty) trivial

private theorem map_clear_nonzero_body {prog : Prog} {cfg : PointerConfig} {n : Nat}
    (hflPsl : fieldLayout? prog.tags (.structTy "nghttp2_map") "psl" = some (8, .ptr sizeTd))
    (hflSz : fieldLayout? prog.tags (.structTy "nghttp2_map") "size" = some (40, sizeTd))
    (hflHb : fieldLayout? prog.tags (.structTy "nghttp2_map") "hashbits" = some (48, sizeTd))
    (hfnMemset : prog.fns "memset" = none)
    (hprotoMemset : prog.fnProtos "memset" = some (.ptr .void, [.ptr .void, .int .i32, sizeTd], false))
    (henumMemset : enumConst? prog.tags "memset" = none)
    (hlookMemset : (prog.fnStatics "nghttp2_map_clear" ++ prog.globalEnv).lookup "memset" = none) :
    PCMBodyValid prog cfg ng2ExtNoAlloc n "nghttp2_map_clear"
      mapTU_fn_nghttp2_map_clear (mapClearNonZeroSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "map", ty := .ptr mapTy }] .void
    mapTU_fn_nghttp2_map_clear.body
    (mapClearNonZeroSpec prog.tags).pre (mapClearNonZeroSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨b, o, sz, hb, bp, op, pbm, oldBs⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots,
    mapClearNonZeroSpec] at hSt ⊢
  obtain ⟨⟨hargs, hlim, hne0, hhbLt, hpbmRw, hbsLen, hphi, hplim⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hflPsl' : fieldLayout? prog.tags mapTy "psl" = some (8, .ptr sizeTd) := by
    simpa [fieldLayout?, CTy.unqual] using hflPsl
  have hflSz' : fieldLayout? prog.tags mapTy "size" = some (40, sizeTd) := by
    simpa [fieldLayout?, CTy.unqual] using hflSz
  have hflHb' : fieldLayout? prog.tags mapTy "hashbits" = some (48, sizeTd) := by
    simpa [fieldLayout?, CTy.unqual] using hflHb
  have hlookMap : (("map", b1, .ptr mapTy) ::
      (prog.fnStatics "nghttp2_map_clear" ++ prog.globalEnv)).lookup "map" =
      some (b1, .ptr mapTy) := rfl
  have hlookMs : (("map", b1, .ptr mapTy) ::
      (prog.fnStatics "nghttp2_map_clear" ++ prog.globalEnv)).lookup "memset" = none := by
    simpa [List.lookup] using hlookMemset
  have hreadP : readVal prog.tags m1 b1 0 (.ptr mapTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr mapTy) (lty := .ptr mapTy) rfl (hSt.conseq (psep_assoc _ _ _).mp)
  have hSt1 := hSt.drop_left
  have hreadSz : readVal prog.tags m1 b (Int64.ofInt ((o + 40 : Nat) : Int)) sizeTd = some (.int .u64 sz) :=
    PCMSt.readVal_rw hSt1
  have hSt2 := hSt1.drop_left
  have hreadPsl : readVal prog.tags m1 b (Int64.ofInt ((o + 8 : Nat) : Int)) (.ptr sizeTd) =
      some (.ptr bp (Int64.ofInt (op : Int))) :=
    PCMSt.readVal hSt2
  have hSt3 := hSt2.drop_left
  have hreadHb : readVal prog.tags m1 b (Int64.ofInt ((o + 48 : Nat) : Int)) sizeTd = some (.int .u64 hb) :=
    PCMSt.readVal hSt3
  have hadd8 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (8 : Nat)) = Int64.ofInt ((o + 8 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega), Int.natCast_add]
  have hadd40 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (40 : Nat)) = Int64.ofInt ((o + 40 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega), Int.natCast_add]
  have hadd48 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (48 : Nat)) = Int64.ofInt ((o + 48 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega), Int.natCast_add]
  dsimp only [mapTU_fn_nghttp2_map_clear]
  -- if (map->size == 0)
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlookMap, hreadP, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hflSz', hadd40, hreadSz, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have hneNat : sz.toNat ≠ 0 := by intro h0; apply hne0; apply BitVec.eq_of_toNat_eq; simpa using h0
  have heq0 : applyBinary cfg prog.tags m1 .eq (.int .u64 sz) sizeTd.decay
      (ofIntCast .i32 0) (.int .i32) = some (.int .i32 0#32, .int .i32) := by
    unfold applyBinary
    simp only [CTy.isPtr, CTy.unqual, CTy.decay, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rw [evalIntBinary_eq_u64_zero sz]; simp [hneNat]
  refine WP.of_exprPure (by unfold stepExprPure; simp only [heq0, Option.map]; rfl) ?_
  -- false branch -> memset(map->psl, 0, sizeof(*map->psl) * ((size_t)1 << map->hashbits))
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hlookMs, henumMemset, hprotoMemset]; rfl) ?_
  -- arg1: map->psl
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlookMap, hreadP, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hflPsl', hadd8, hreadPsl, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  -- arg2: 0
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  -- arg3: (sizeof((*map->psl))) * ((size_t)1 << map->hashbits)
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_ -- paren (sizeof (...))
  have hszof : exprType? prog.tags
      (("map", b1, .ptr mapTy) :: (prog.fnStatics "nghttp2_map_clear" ++ prog.globalEnv))
      prog.fnProtos (.paren (.paren (.deref (.arrow (.var "map") "psl")))) = some sizeTd := by
    have h1 : exprType? prog.tags
        (("map", b1, .ptr mapTy) :: (prog.fnStatics "nghttp2_map_clear" ++ prog.globalEnv))
        prog.fnProtos (.var "map") = some (.ptr mapTy) := by
      unfold exprType?; simp only [hlookMap]; rfl
    have h2 : exprType? prog.tags
        (("map", b1, .ptr mapTy) :: (prog.fnStatics "nghttp2_map_clear" ++ prog.globalEnv))
        prog.fnProtos (.arrow (.var "map") "psl") = some (.ptr sizeTd) := by
      unfold exprType?; simp only [h1, CTy.unqual, CTy.decay, hflPsl', bind, Option.bind_some, pure, Pure.pure]
    have h3 : exprType? prog.tags
        (("map", b1, .ptr mapTy) :: (prog.fnStatics "nghttp2_map_clear" ++ prog.globalEnv))
        prog.fnProtos (.deref (.arrow (.var "map") "psl")) = some sizeTd := by
      unfold exprType?; simp only [h2, CTy.unqual, CTy.decay, bind, Option.bind_some, pure, Pure.pure]
    exact h3
  have hsz8 : sizeofTy prog.tags sizeTd = 8 :=
    sizeofTy_scalar prog.tags (rfl : scalarKind? sizeTd = some (.int .u64))
  refine WP.of_exprPure (by
    dsimp only [stepExprPure]; rw [hszof]; rfl) ?_
  rw [hsz8]
  -- binLhsF .mul ((size_t)1 << map->hashbits)
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_ -- paren
  refine WP.of_det rfl ?_ -- shl -> lhs cast
  refine WP.of_det rfl ?_ -- cast -> lit 1
  refine WP.of_det rfl ?_ -- lit 1
  refine WP.of_exprPure (by
    change some (ExprState.ret (ExprRes.rval (Val.int .u64 1#64) sizeTd) _, m1, []) = _
    rfl) ?_ -- cast (size_t) 1
  refine WP.of_det rfl ?_ -- binLhsF .shl (map->hashbits)
  refine WP.of_det rfl ?_ -- arrow -> var map
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlookMap, hreadP, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hflHb', hadd48, hreadHb, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  -- binRhsF .shl
  obtain ⟨shVal, hshEq⟩ : ∃ shVal : BitVec 64, shVal = (1#64 : BitVec 64) <<< hb.toNat := ⟨_, rfl⟩
  have hshValNat : shVal.toNat = 1 <<< hb.toNat := by
    rw [hshEq]; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    have hlt2 : 1 <<< hb.toNat < 2 ^ 64 := by
      rw [Nat.shiftLeft_eq]; simp only [Nat.one_mul]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    exact Nat.mod_eq_of_lt hlt2
  have hshl : applyBinary cfg prog.tags m1 .shl (.int .u64 1#64) sizeTd (.int .u64 hb) sizeTd.decay =
      some (.int .u64 shVal, .int .u64) := by
    change Option.bind (guard ((0 : Int) ≤ (hb.toNat : Int) && (hb.toNat : Int) < 64)) (fun _ =>
      some (Val.int .u64 ((BitVec.ofInt 64 ((1#64 : BitVec 64).toNat : Int)) <<< (hb.toNat : Int).toNat), CTy.int .u64)) = _
    rw [show ((0 : Int) ≤ (hb.toNat : Int) && (hb.toNat : Int) < 64) = true by
      simp [show (hb.toNat : Int) < 64 by omega]]
    simp only [guard_true, Option.bind_some, Int.toNat_natCast,
      show BitVec.ofInt 64 ((1#64 : BitVec 64).toNat : Int) = 1#64 from rfl, hshEq]
  refine WP.of_exprPure (by dsimp only [stepExprPure]; rw [hshl]; rfl) ?_
  -- binRhsF .mul: 8 * shVal
  obtain ⟨totLen, htotEq⟩ : ∃ totLen : BitVec 64, totLen = BitVec.ofInt 64 (8 * (shVal.toNat : Int)) := ⟨_, rfl⟩
  have htotNat : totLen.toNat = 8 * (1 <<< hb.toNat) := by
    rw [htotEq, show (8 : Int) * (shVal.toNat : Int) = ((8 * shVal.toNat : Nat) : Int) by omega,
      BitVec.ofInt_natCast, BitVec.toNat_ofNat, hshValNat]
    have hlt2 : 8 * (1 <<< hb.toNat) < 2 ^ 64 := by
      rw [Nat.shiftLeft_eq]; simp only [Nat.one_mul]
      have : 2 ^ hb.toNat < 2 ^ 61 := Nat.pow_lt_pow_right (by decide) hhbLt
      omega
    exact Nat.mod_eq_of_lt hlt2
  have hmul : applyBinary cfg prog.tags m1 .mul (.int .u64 (BitVec.ofNat 64 8)) (.int .u64) (.int .u64 shVal) (.int .u64) =
      some (.int .u64 totLen, .int .u64) := by
    change some (Val.int .u64 (BitVec.ofInt 64
      (((8#64 : BitVec 64).toNat : Int) * ((BitVec.ofInt 64 (shVal.toNat : Int)).toNat : Int))), CTy.int .u64) = _
    rw [bv64_ofInt_toNat, show (8#64 : BitVec 64).toNat = 8 from rfl, htotEq]; rfl
  refine WP.of_exprPure (by dsimp only [stepExprPure]; rw [hmul]; rfl) ?_
  -- call memset!
  have hStRaw : PCMSt m1 (BlockInfo bp pbm ∗ PointsToRaw bp op Frac.full oldBs ∗
      (StackSlot prog.tags b1 (.ptr mapTy) (.ptr b (Int64.ofInt (o : Int))) ∗
       PointsToRW prog.tags b (o + 40) sizeTd (.int .u64 sz) ∗
       PointsTo prog.tags b (o + 8) Frac.half (.ptr sizeTd) (.ptr bp (Int64.ofInt (op : Int))) ∗
       PointsTo prog.tags b (o + 48) Frac.half sizeTd (.int .u64 hb))) F :=
    hSt.conseq (by pcm_cancel)
  have htotPos : 0 < totLen.toNat := by
    rw [htotNat, Nat.shiftLeft_eq]; simp only [Nat.one_mul]
    have : 0 < 2 ^ hb.toNat := Nat.pow_pos (by decide : 0 < 2)
    omega
  refine wp_ext_memset_raw hStRaw hpbmRw (by rw [htotNat]; exact hbsLen) htotPos
    hfnMemset (by rfl) ?_
  intro m2 hSt2 _
  -- discard return of memset, then map->size = 0
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have hSt2P : PCMSt m2 (StackSlot prog.tags b1 (.ptr mapTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      (PointsToRW prog.tags b (o + 40) sizeTd (.int .u64 sz) ∗
       PointsTo prog.tags b (o + 8) Frac.half (.ptr sizeTd) (.ptr bp (Int64.ofInt (op : Int))) ∗
       PointsTo prog.tags b (o + 48) Frac.half sizeTd (.int .u64 hb) ∗
       BlockInfo bp pbm ∗
       PointsToRaw bp op Frac.full (List.replicate totLen.toNat (.byte (UInt8.ofNat ((0#32 : BitVec 32).toNat % 256)))))) F :=
    hSt2.conseq (by pcm_cancel)
  have hreadP2 : readVal prog.tags m2 b1 0 (.ptr mapTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr mapTy) (lty := .ptr mapTy) rfl hSt2P
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlookMap, hreadP2, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hflSz', hadd40, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have hSt2Sz : PCMSt m2 (PointsToRW prog.tags b (o + 40) sizeTd (.int .u64 sz) ∗
      (StackSlot prog.tags b1 (.ptr mapTy) (.ptr b (Int64.ofInt (o : Int))) ∗
       PointsTo prog.tags b (o + 8) Frac.half (.ptr sizeTd) (.ptr bp (Int64.ofInt (op : Int))) ∗
       PointsTo prog.tags b (o + 48) Frac.half sizeTd (.int .u64 hb) ∗
       BlockInfo bp pbm ∗
       PointsToRaw bp op Frac.full (List.replicate totLen.toNat (.byte 0)))) F :=
    hSt2P.conseq (by pcm_cancel)
  obtain ⟨m3, hwr3, hSt3'⟩ := PCMSt.writePointsToRW hSt2Sz (lty := sizeTd) (v' := .int .u64 0#64) rfl rfl (by rfl)
  refine WP.of_exprPure (by
    unfold stepExprPure
    simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some,
      assignOpToBin?,
      writePlace_scalar (rfl : scalarKind? sizeTd = some (.int .u64))
        (show castVal m2 sizeTd (ofIntCast .i32 0) = some (.int .u64 0#64) from rfl) hwr3]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  rw [freeStack_nil m3]
  have hStEnd : PCMSt m3 (StackSlot prog.tags b1 (.ptr mapTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      (⌜Val.void = .void⌝ ∗
       PointsToRW prog.tags b (o + 40) sizeTd (.int .u64 0#64) ∗
       PointsTo prog.tags b (o + 8) Frac.half (.ptr sizeTd) (.ptr bp (Int64.ofInt (op : Int))) ∗
       PointsTo prog.tags b (o + 48) Frac.half sizeTd (.int .u64 hb) ∗
       BlockInfo bp pbm ∗
       PointsToRaw bp op Frac.full (List.replicate (8 * (1 <<< hb.toNat)) (.byte 0)))) F := by
    rw [htotNat] at hSt3'
    have hSt3'' : PCMSt m3 (StackSlot prog.tags b1 (.ptr mapTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        (PointsToRW prog.tags b (o + 40) sizeTd (.int .u64 0#64) ∗
         PointsTo prog.tags b (o + 8) Frac.half (.ptr sizeTd) (.ptr bp (Int64.ofInt (op : Int))) ∗
         PointsTo prog.tags b (o + 48) Frac.half sizeTd (.int .u64 hb) ∗
         BlockInfo bp pbm ∗
         PointsToRaw bp op Frac.full (List.replicate (8 * (1 <<< hb.toNat)) (.byte 0)))) F :=
      hSt3'.conseq (by pcm_cancel)
    exact hSt3''.conseq (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _)))
  have hsPost := PCMSt.freeStack_step_slot hStEnd PCMSt.freeStack_empty
  exact hk .void (m3.freeStack [b1]) os hsPost trivial

theorem map_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ mapTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (c.fnName = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept 0 m0 m' := by
  obtain ⟨rfl, rfl, rfl⟩ := init_linked hi
  simp only [mapTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · -- 1. nghttp2_map_clear
    dsimp only [nghttp2_map_clear_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨map, _ | _⟩ <;> try cases hlen
    have hfn : linked.fns "nghttp2_map_clear" = some mapTU_fn_nghttp2_map_clear := rfl
    have hproto : linked.fnProtos "nghttp2_map_clear" = some (.void, [.ptr mapTy], false) := rfl
    let modS : BlockSet := fun b => writes [map] b ∨
      ∃ off, readField? linked.tags m map "nghttp2_map" "psl" = some (.ptr b off)
    have hctMs : CalleeTerminates linked strict Libc.ExtStep "memset" :=
      calleeTerminates_ext linked_fns_memset (libcExtStep_total "memset")
    have hzeroCase : ∀ (h0 : readField? linked.tags m map "nghttp2_map" "size" = some (.int .u64 0#64)),
        ∃ s, callState linked versionEnv m os "nghttp2_map_clear" [map] = some s ∧
          Safe linked strict Libc.ExtStep s ∧ TerminatesSafely linked strict Libc.ExtStep s ∧
          ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
            ("nghttp2_map_clear" = "nghttp2_version" → rv = .null ∨ ∃ b ty,
              (linked.fnStatics "nghttp2_map_clear" ++ linked.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
            ValHasCTy .void rv ∧
            (match rv with | .void => FieldEq linked.tags m' map "nghttp2_map" "size" (.int .u64 0#64) | _ => False) ∧
            FramePreserved m m' modS ∧ GlobalsKept 0 m0 m' := by
      intro h0
      obtain ⟨b, off, rfl⟩ := ptr_of_readField_eq_some h0
      have hrf' : readVal linked.tags m b (Int64.ofInt (off.toInt + (40 : Nat))) sizeTd =
          some (.int .u64 0#64) := by
        unfold readField? at h0; rw [map_field_size] at h0; simpa [bind, Option.bind] using h0
      obtain ⟨oSz, haddF, _, hSt0⟩ :=
        of_frameHalf_readVal_half (allowed := writes []) (rfl : scalarKind? sizeTd = some (.int .u64)) hrf'
      have hcall : ∃ s, callState linked versionEnv m os "nghttp2_map_clear" [.ptr b off] = some s := by
        unfold callState; rw [hproto]; exact ⟨_, rfl⟩
      obtain ⟨s, hcall⟩ := hcall
      refine ⟨s, hcall, ?_⟩
      have hd : stepDet linked strict s = some (.callFn "nghttp2_map_clear"
          (.fnPtr .void [.ptr mapTy] false) [(.ptr b off, .void)] []
          .returnVal versionEnv [] m os (.stop .void)) := by
        unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
      have hco : coerceCallArgs m [.ptr mapTy] false [(.ptr b off, .void)] = some [.ptr b off] := rfl
      have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_map_clear"
          (mapClearZeroSpec linked.tags) :=
        fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
          (fun i => map_clear_zero_body map_field_size (n := i)) n
      have hpreSt : PCMSt m ((mapClearZeroSpec linked.tags).pre (b, off, oSz) [.ptr b off])
          (frameHalfPCM m (writes [])) := hSt0.intro_pure_left ⟨rfl, haddF⟩
      have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
          PCMSt m' (PointsTo linked.tags b oSz Frac.half sizeTd (.int .u64 0#64)) (frameHalfPCM m (writes [])) ∧
          rv = .void) := by
        intro n
        refine wp_of_callState_void hd (hvalid n) rfl hco hpreSt trivial rfl ?_
        intro rv m' os' hsPost _
        obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
        exact ⟨hsQ, rfl⟩
      obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
      have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
      have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
        terminatesSafely_of_safe_call (fun g => g == "memset") hd hfn rfl
          (fun p hp => by simp [mapTU_fn_nghttp2_map_clear] at hp; subst hp; rfl)
          (fun sym hsym => by simp at hsym; subst hsym; rfl)
          (fun g hg => by simp at hg; subst hg; exact linked_enum_memset)
          (fun g hg => by simp at hg; subst hg; exact hctMs) hsafe
      refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hsQ, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
      have hfe : FieldEq linked.tags m' (.ptr b off) "nghttp2_map" "size" (.int .u64 0#64) := by
        unfold FieldEq readField?; rw [map_field_size]; simp only [bind, Option.bind]
        rw [haddF]; exact PCMSt.readVal (hsQ.conseq (psep_emp_right _).mpr)
      have hfrM : FramePreserved m m' modS :=
        ⟨fun k hk _ => hfr.1 k hk (by simp [writes]),
         fun k blk' hnone hsome _ => hfr.2 k blk' hnone hsome (by simp [writes])⟩
      exact ⟨fun h => absurd h (by decide), rfl, hfe, hfrM,
        globalsKept_of_framePreserved_empty kept hfr⟩
    rcases hpre with h0 | ⟨⟨⟨b, off, blk, rfl, hb, hrw, hin, hal⟩, hdisjM⟩, hfiSz,
        ⟨hbv, psl, hrfHb, hhbLt, hrfPsl, hwrPsl, hdisjPsl, hsepPM⟩⟩
    · exact hzeroCase h0
    · rw [map_size] at hin; rw [map_align] at hal
      unfold Mem.inBounds at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      obtain ⟨hlo, hhi⟩ := hin
      have hhiNat : off.toInt.toNat + 56 ≤ blk.size := by omega
      have hoff0 : off = Int64.ofInt (off.toInt.toNat : Int) := int64_eq_ofNat hlo
      generalize ho : off.toInt.toNat = o at hhiNat hoff0 ⊢
      have hlim : o + 56 < ptrDiffLimit := by have := blk.sizeLt; omega
      subst hoff0
      have hrfSzSome : (readVal linked.tags m b (Int64.ofInt ((o + 40 : Nat) : Int)) sizeTd).isSome := by
        unfold FieldInit readField? at hfiSz; rw [map_field_size] at hfiSz
        simp only [bind, Option.bind] at hfiSz
        rwa [int64_ofNat_toInt (by omega), ← Int.natCast_add] at hfiSz
      obtain ⟨szVal, hrfSz⟩ := Option.isSome_iff_exists.mp hrfSzSome
      obtain ⟨sz, rfl⟩ : ∃ sz : BitVec IntKind.u64.bits, szVal = .int .u64 sz := by
        obtain ⟨_, _, _, _, _, _, _, henc⟩ := readVal_to_raw (rfl : scalarKind? sizeTd = some (.int .u64)) hrfSz
        unfold encodeTyped? at henc
        rcases szVal with _ | _ | ⟨k, bv⟩ | _ | _ | _ | _ <;> try cases henc
        cases k <;> try cases henc
        exact ⟨bv, rfl⟩
      by_cases hsz0 : sz = 0#64
      · subst hsz0
        have h0 : readField? linked.tags m (.ptr b (Int64.ofInt (o : Int))) "nghttp2_map" "size" =
            some (.int .u64 0#64) := by
          unfold readField?; rw [map_field_size]; simp only [bind, Option.bind]
          rwa [int64_ofNat_toInt (by omega), ← Int.natCast_add]
        exact hzeroCase h0
      · obtain ⟨bp, poff, pblk, rfl, hbp, hprw, hpin⟩ := hwrPsl
        unfold Mem.inBounds at hpin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hpin
        obtain ⟨hplo, hphi⟩ := hpin
        have hphiNat : poff.toInt.toNat + 8 * (1 <<< hbv.toNat) ≤ pblk.size := by omega
        have hpoff0 : poff = Int64.ofInt (poff.toInt.toNat : Int) := int64_eq_ofNat hplo
        generalize hop : poff.toInt.toNat = op at hphiNat hpoff0 ⊢
        have hplim : op + 8 * (1 <<< hbv.toNat) < ptrDiffLimit := by have := pblk.sizeLt; omega
        subst hpoff0
        have hrfPsl' : readVal linked.tags m b (Int64.ofInt ((o + 8 : Nat) : Int)) (.ptr sizeTd) =
            some (.ptr bp (Int64.ofInt (op : Int))) := by
          unfold readField? at hrfPsl; rw [map_field_psl] at hrfPsl; simp only [bind, Option.bind] at hrfPsl
          rwa [int64_ofNat_toInt (by omega), ← Int.natCast_add] at hrfPsl
        have hrfHb' : readVal linked.tags m b (Int64.ofInt ((o + 48 : Nat) : Int)) sizeTd =
            some (.int .u64 hbv) := by
          unfold readField? at hrfHb; rw [map_field_hashbits] at hrfHb; simp only [bind, Option.bind] at hrfHb
          rwa [int64_ofNat_toInt (by omega), ← Int.natCast_add] at hrfHb
        have hsepNat : b = bp → op + 8 * (1 <<< hbv.toNat) ≤ o ∨ o + 56 ≤ op := by
          intro hbb; subst hbb
          have h := hsepPM b (Int64.ofInt (o : Int)) (Int64.ofInt (op : Int)) rfl rfl
          rw [int64_ofNat_toInt (by omega), int64_ofNat_toInt (by omega)] at h
          omega
        have hallB : modS b := Or.inl ⟨.ptr b (Int64.ofInt (o : Int)), List.Mem.head _, rfl⟩
        have hallBp : modS bp := Or.inr ⟨Int64.ofInt (op : Int), hrfPsl⟩
        let nbytes := 8 * (1 <<< hbv.toNat)
        have hraw4 := of_frameHalf_multi_raw (m := m) (allowed := modS)
          [(b, blk, o + 40, Frac.full, 8),
           (b, blk, o + 8, Frac.half, 8),
           (b, blk, o + 48, Frac.half, 8),
           (bp, pblk, op, Frac.full, nbytes)]
          (by
            intro e he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl
            · exact ⟨hb, by dsimp only; omega, Or.inr hallB⟩
            · exact ⟨hb, by dsimp only; omega, Or.inl rfl⟩
            · exact ⟨hb, by dsimp only; omega, Or.inl rfl⟩
            · exact ⟨hbp, by dsimp only [nbytes]; omega, Or.inr hallBp⟩)
          (by
            refine ⟨?_, ?_, ?_, ?_, trivial⟩
            · intro e he hbb
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl
              · right; dsimp only; omega
              · left; dsimp only; omega
              · have := hsepNat hbb; dsimp only; omega
            · intro e he hbb
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl
              · left; dsimp only; omega
              · have := hsepNat hbb; dsimp only; omega
            · intro e he hbb
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl
              have := hsepNat hbb; dsimp only; omega
            · intro e he; cases he)
        have hsz8 : sizeofTy linked.tags sizeTd = 8 :=
          sizeofTy_scalar linked.tags (rfl : scalarKind? sizeTd = some (.int .u64))
        have hsz8p : sizeofTy linked.tags (.ptr sizeTd) = 8 :=
          sizeofTy_scalar linked.tags (rfl : scalarKind? (.ptr sizeTd) = some .ptr)
        have hPt1 : BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 40) Frac.full (blkSlice blk (o + 40) 8) ⊢
            PointsToRW linked.tags b (o + 40) sizeTd (.int .u64 sz) := by
          have h1 : blkSlice blk (o + 40) 8 = blkSlice blk (o + 40) (sizeofTy linked.tags sizeTd) := by rw [hsz8]
          rw [h1]
          exact raw_pointsToRW_of_readVal_gen (rfl : scalarKind? sizeTd = some (.int .u64))
            hb hrw (by rw [hsz8]; omega) hrfSz
        have hPt2 : BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 8) Frac.half (blkSlice blk (o + 8) 8) ⊢
            PointsTo linked.tags b (o + 8) Frac.half (.ptr sizeTd) (.ptr bp (Int64.ofInt (op : Int))) := by
          have h1 : blkSlice blk (o + 8) 8 = blkSlice blk (o + 8) (sizeofTy linked.tags (.ptr sizeTd)) := by rw [hsz8p]
          rw [h1]
          exact raw_pointsTo_of_readVal_gen (rfl : scalarKind? (.ptr sizeTd) = some .ptr)
            hb (by rw [hsz8p]; omega) hrfPsl'
        have hPt3 : BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 48) Frac.half (blkSlice blk (o + 48) 8) ⊢
            PointsTo linked.tags b (o + 48) Frac.half sizeTd (.int .u64 hbv) := by
          have h1 : blkSlice blk (o + 48) 8 = blkSlice blk (o + 48) (sizeofTy linked.tags sizeTd) := by rw [hsz8]
          rw [h1]
          exact raw_pointsTo_of_readVal_gen (rfl : scalarKind? sizeTd = some (.int .u64))
            hb (by rw [hsz8]; omega) hrfHb'
        have hSt0 : PCMSt m
            (PointsToRW linked.tags b (o + 40) sizeTd (.int .u64 sz) ∗
             PointsTo linked.tags b (o + 8) Frac.half (.ptr sizeTd) (.ptr bp (Int64.ofInt (op : Int))) ∗
             PointsTo linked.tags b (o + 48) Frac.half sizeTd (.int .u64 hbv) ∗
             BlockInfo bp (BlockMeta.ofBlock pblk) ∗
             PointsToRaw bp op Frac.full (blkSlice pblk op nbytes)) (frameHalfPCM m modS) := by
          simp only [multiSliceProp] at hraw4
          exact hraw4.conseq (psep_mono hPt1 (psep_mono hPt2 (psep_mono hPt3 (by pcm_cancel))))
        have hcall : ∃ s, callState linked versionEnv m os "nghttp2_map_clear"
            [.ptr b (Int64.ofInt (o : Int))] = some s := by
          unfold callState; rw [hproto]; exact ⟨_, rfl⟩
        obtain ⟨s, hcall⟩ := hcall
        refine ⟨s, hcall, ?_⟩
        have hd : stepDet linked strict s = some (.callFn "nghttp2_map_clear"
            (.fnPtr .void [.ptr mapTy] false) [(.ptr b (Int64.ofInt (o : Int)), .void)] []
            .returnVal versionEnv [] m os (.stop .void)) := by
          unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
        have hco : coerceCallArgs m [.ptr mapTy] false [(.ptr b (Int64.ofInt (o : Int)), .void)] =
            some [.ptr b (Int64.ofInt (o : Int))] := rfl
        have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_map_clear"
            (mapClearNonZeroSpec linked.tags) :=
          fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
            (fun i => map_clear_nonzero_body map_field_psl map_field_size map_field_hashbits
              linked_fns_memset linked_fnProtos_memset linked_enum_memset rfl (n := i)) n
        have hpreSt : PCMSt m ((mapClearNonZeroSpec linked.tags).pre
            (b, o, sz, hbv, bp, op, BlockMeta.ofBlock pblk, blkSlice pblk op nbytes)
            [.ptr b (Int64.ofInt (o : Int))]) (frameHalfPCM m modS) :=
          hSt0.intro_pure_left
            ⟨rfl, hlim, hsz0, hhbLt, hprw, blkSlice_length pblk op nbytes, hphiNat, hplim⟩
        have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
            PCMSt m' (PointsToRW linked.tags b (o + 40) sizeTd (.int .u64 0#64)) (frameHalfPCM m modS) ∧
            rv = .void) := by
          intro n
          refine wp_of_callState_void hd (hvalid n) rfl hco hpreSt trivial rfl ?_
          intro rv m' os' hsPost _
          obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
          exact ⟨hsQ.drop_right, rfl⟩
        obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
        have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
        have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
          terminatesSafely_of_safe_call (fun g => g == "memset") hd hfn rfl
            (fun p hp => by simp [mapTU_fn_nghttp2_map_clear] at hp; subst hp; rfl)
            (fun sym hsym => by simp at hsym; subst hsym; rfl)
            (fun g hg => by simp at hg; subst hg; exact linked_enum_memset)
            (fun g hg => by simp at hg; subst hg; exact hctMs) hsafe
        refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
        obtain ⟨hsQ, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
        have hlo' : 0 ≤ (Int64.ofInt (o : Int)).toInt := by rw [int64_ofNat_toInt (by omega)]; omega
        have hnat' : (Int64.ofInt (o : Int)).toInt.toNat = o := by rw [int64_ofNat_toInt (by omega)]; simp
        have hfe : FieldEq linked.tags m' (.ptr b (Int64.ofInt (o : Int))) "nghttp2_map" "size" (.int .u64 0#64) :=
          readField_of_pointsToRW map_field_size hlo' (by rw [hnat']; exact hsQ.conseq (psep_emp_right _).mpr)
        have hdisjMod : ∀ k, modS k → ¬ LibGlobals 0 m0 k := by
          intro k hk
          rcases hk with ⟨p', hp', hpb⟩ | ⟨off', hrf'⟩
          · simp only [List.mem_singleton] at hp'; subst hp'
            exact hdisjM k hpb
          · rw [hrfPsl, Option.some.injEq] at hrf'; injection hrf' with hkb _
            subst hkb; exact hdisjPsl bp rfl
        exact ⟨fun h => absurd h (by decide), rfl, hfe, hfr,
          globalsKept_of_framePreserved_allowed kept hdisjMod hfr⟩
  · -- 2. nghttp2_map_size
    dsimp only [nghttp2_map_size_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨map, _ | _⟩ <;> try cases hlen
    have hok := u64_field_getter_call_ok (fnName := "nghttp2_map_size") (pName := "map")
      (tag := "nghttp2_map") (fld := "size") (inner := .const_ mapTy) (foff := 40)
      (fn := mapTU_fn_nghttp2_map_size)
      (by decide) rfl rfl rfl rfl rfl rfl
      (by simpa [fieldLayout?, CTy.unqual] using map_field_size) map_field_size m kept os map hpre
    obtain ⟨s, hcs, hsafe, hterm, hpost⟩ := hok
    refine ⟨s, hcs, hsafe, hterm, fun rv m' os' hr => ?_⟩
    obtain ⟨hv, htr, ⟨v, rfl, hfe⟩, hfr, hgl⟩ := hpost rv m' os' hr
    exact ⟨hv, htr, hfe, hfr, hgl⟩

/-! ## 7. `lib/nghttp2_hd_huffman.c`: `decode_context_init` & `decode_failure_state` -/

private def huffInitSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr huffCtxTy]
  retTy := .void
  ghost := BlockId × Nat
  pre := fun g args =>
    let (b, o) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 4 < ptrDiffLimit⌝ ∗
    PointsToAny tags b o u16Td ∗
    PointsToAny tags b (o + 2) u8Td
  post := fun g _ rv =>
    let (b, o) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags b o u16Td (.int .u16 0#16) ∗
    PointsToRW tags b (o + 2) u8Td (.int .u8 1#8)

private theorem huff_init_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hflFs' : fieldLayout? prog.tags huffCtxTy "fstate" = some (0, u16Td))
    (hflFl' : fieldLayout? prog.tags huffCtxTy "flags" = some (2, u8Td)) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_huff_decode_context_init"
      hdHuffmanTU_fn_nghttp2_hd_huff_decode_context_init (huffInitSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "ctx", ty := .ptr huffCtxTy }] .void
    hdHuffmanTU_fn_nghttp2_hd_huff_decode_context_init.body
    (huffInitSpec prog.tags).pre (huffInitSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨b, o⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots,
    huffInitSpec] at hSt ⊢
  obtain ⟨⟨hargs, hlim⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hlook : (("ctx", b1, .ptr huffCtxTy) ::
      (prog.fnStatics "nghttp2_hd_huff_decode_context_init" ++ prog.globalEnv)).lookup "ctx" =
      some (b1, .ptr huffCtxTy) := rfl
  have hadd0 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (0 : Nat)) = Int64.ofInt (o : Int) := by
    rw [int64_ofNat_toInt (by omega)]; simp
  have hadd2 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (2 : Nat)) = Int64.ofInt ((o + 2 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega), Int.natCast_add]
  have hreadP : readVal prog.tags m1 b1 0 (.ptr huffCtxTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr huffCtxTy) (lty := .ptr huffCtxTy) rfl (hSt.conseq (psep_assoc _ _ _).mp)
  dsimp only [hdHuffmanTU_fn_nghttp2_hd_huff_decode_context_init]
  -- ctx->fstate = 0
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlook, hreadP, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hflFs', hadd0, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have hStFs : PCMSt m1 (PointsToAny prog.tags b o u16Td ∗
      (StackSlot prog.tags b1 (.ptr huffCtxTy) (.ptr b (Int64.ofInt (o : Int))) ∗
       PointsToAny prog.tags b (o + 2) u8Td)) F := hSt.conseq (by pcm_cancel)
  obtain ⟨m2, hwr2, hSt2⟩ :=
    PCMSt.writePointsToAny hStFs (lty := u16Td) (v' := .int .u16 0#16) rfl rfl (by rfl)
  refine WP.of_exprPure (by
    unfold stepExprPure
    simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some,
      assignOpToBin?,
      writePlace_scalar (rfl : scalarKind? u16Td = some (.int .u16))
        (show castVal m1 u16Td (ofIntCast .i32 0) = some (.int .u16 0#16) from rfl) hwr2]; rfl) ?_
  -- discard, then ctx->flags = 1U
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have hSt2P : PCMSt m2 (StackSlot prog.tags b1 (.ptr huffCtxTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      (PointsToRW prog.tags b o u16Td (.int .u16 0#16) ∗
       PointsToAny prog.tags b (o + 2) u8Td)) F := hSt2.conseq (by pcm_cancel)
  have hreadP2 : readVal prog.tags m2 b1 0 (.ptr huffCtxTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr huffCtxTy) (lty := .ptr huffCtxTy) rfl hSt2P
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlook, hreadP2, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hflFl', hadd2, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have hSt2Fl : PCMSt m2 (PointsToAny prog.tags b (o + 2) u8Td ∗
      (StackSlot prog.tags b1 (.ptr huffCtxTy) (.ptr b (Int64.ofInt (o : Int))) ∗
       PointsToRW prog.tags b o u16Td (.int .u16 0#16))) F := hSt2P.conseq (by pcm_cancel)
  obtain ⟨m3, hwr3, hSt3⟩ :=
    PCMSt.writePointsToAny hSt2Fl (lty := u8Td) (v' := .int .u8 1#8) rfl rfl (by rfl)
  refine WP.of_exprPure (by
    unfold stepExprPure
    simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some,
      assignOpToBin?,
      writePlace_scalar (rfl : scalarKind? u8Td = some (.int .u8))
        (show castVal m2 u8Td (ofIntCast .u32 1) = some (.int .u8 1#8) from rfl) hwr3]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  rw [freeStack_nil m3]
  have hStEnd0 : PCMSt m3 (StackSlot prog.tags b1 (.ptr huffCtxTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      (PointsToRW prog.tags b o u16Td (.int .u16 0#16) ∗
       PointsToRW prog.tags b (o + 2) u8Td (.int .u8 1#8))) F :=
    hSt3.conseq (by pcm_cancel)
  have hStEnd : PCMSt m3 (StackSlot prog.tags b1 (.ptr huffCtxTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      (⌜Val.void = .void⌝ ∗
       PointsToRW prog.tags b o u16Td (.int .u16 0#16) ∗
       PointsToRW prog.tags b (o + 2) u8Td (.int .u8 1#8))) F :=
    hStEnd0.conseq (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _)))
  have hsPost := PCMSt.freeStack_step_slot hStEnd PCMSt.freeStack_empty
  exact hk .void (m3.freeStack [b1]) os hsPost trivial

private def huffFailSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr huffCtxTy]
  retTy := .int .i32
  ghost := BlockId × Int64 × Nat × BitVec 16
  pre := fun g args =>
    let (b, off, oFs, fs) := g
    ⌜args = [.ptr b off] ∧ Int64.ofInt (off.toInt + (0 : Nat)) = Int64.ofInt (oFs : Int)⌝ ∗
    PointsTo tags b oFs Frac.half u16Td (.int .u16 fs)
  post := fun g _ rv =>
    let (b, _, oFs, fs) := g
    ⌜rv = .int .i32 (if fs.toNat == 256 then 1#32 else 0#32)⌝ ∗
    PointsTo tags b oFs Frac.half u16Td (.int .u16 fs)

private theorem huff_fail_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl' : fieldLayout? prog.tags huffCtxTy "fstate" = some (0, u16Td)) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_huff_decode_failure_state"
      hdHuffmanTU_fn_nghttp2_hd_huff_decode_failure_state (huffFailSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "ctx", ty := .ptr huffCtxTy }] (.int .i32)
    hdHuffmanTU_fn_nghttp2_hd_huff_decode_failure_state.body
    (huffFailSpec prog.tags).pre (huffFailSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨b, off, oFs, v⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots,
    huffFailSpec] at hSt ⊢
  obtain ⟨⟨hargs, haddF⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hlook : (("ctx", b1, .ptr huffCtxTy) ::
      (prog.fnStatics "nghttp2_hd_huff_decode_failure_state" ++ prog.globalEnv)).lookup "ctx" =
      some (b1, .ptr huffCtxTy) := rfl
  have hreadP : readVal prog.tags m1 b1 0 (.ptr huffCtxTy) = some (.ptr b off) :=
    PCMSt.read_stackSlot (ty := .ptr huffCtxTy) (lty := .ptr huffCtxTy) rfl
      (hSt.conseq (psep_assoc _ _ _).mp)
  have hreadF : readVal prog.tags m1 b (Int64.ofInt (oFs : Int)) u16Td = some (.int .u16 v) :=
    PCMSt.readVal (hSt.drop_left.conseq (psep_emp_right _).mpr)
  dsimp only [hdHuffmanTU_fn_nghttp2_hd_huff_decode_failure_state]
  refine WP.of_det rfl ?_
  simp only [List.isEmpty, ↓reduceIte]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlook, hreadP, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hfl', haddF, hreadF, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have heq : applyBinary cfg prog.tags m1 .eq (.int .u16 v) u16Td.decay
      (ofIntCast .i32 256) (.int .i32) =
      some (.int .i32 (if v.toNat == 256 then 1#32 else 0#32), .int .i32) := by
    unfold applyBinary
    simp only [CTy.isPtr, CTy.unqual, CTy.decay, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact evalIntBinary_eq_u16_256 v
  refine WP.of_exprPure (by unfold stepExprPure; simp only [heq, Option.map]; rfl) ?_
  by_cases h : v.toNat = 256
  · simp only [h, beq_self_eq_true, ↓reduceIte]
    refine WP.of_det rfl ?_
    rw [freeStack_nil m1]
    have hsPost := PCMSt.freeStack_step_slot
      (hSt.conseq (psep_mono (psep_emp_right _).mp (psep_pure_intro_left
        (show Val.int .i32 1#32 = .int .i32 (if v.toNat == 256 then 1#32 else 0#32) by simp [h])
        (Entails.refl _))))
      PCMSt.freeStack_empty
    exact hk (.int .i32 1#32) (m1.freeStack [b1]) os hsPost trivial
  · have hne : (v.toNat == 256) = false := beq_false_of_ne h
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    refine WP.of_det rfl ?_
    rw [freeStack_nil m1]
    have hsPost := PCMSt.freeStack_step_slot
      (hSt.conseq (psep_mono (psep_emp_right _).mp (psep_pure_intro_left
        (show Val.int .i32 0#32 = .int .i32 (if v.toNat == 256 then 1#32 else 0#32) by simp [hne])
        (Entails.refl _))))
      PCMSt.freeStack_empty
    exact hk (.int .i32 0#32) (m1.freeStack [b1]) os hsPost trivial

theorem hdHuffman_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ hdHuffmanTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (c.fnName = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept 0 m0 m' := by
  obtain ⟨rfl, rfl, rfl⟩ := init_linked hi
  simp only [hdHuffmanTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · -- 1. nghttp2_hd_huff_decode_context_init
    dsimp only [nghttp2_hd_huff_decode_context_init_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨ctx, _ | _⟩ <;> try cases hlen
    obtain ⟨⟨b, off, blk, rfl, hb, hrw, hin, hal⟩, hdisj⟩ := hpre
    rw [huffCtx_size] at hin; rw [huffCtx_align] at hal
    unfold Mem.inBounds at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
    obtain ⟨hlo, hhi⟩ := hin
    have hhiNat : off.toInt.toNat + 4 ≤ blk.size := by omega
    have hoff0 : off = Int64.ofInt (off.toInt.toNat : Int) := int64_eq_ofNat hlo
    generalize ho : off.toInt.toNat = o at hhiNat hal hoff0 ⊢
    have hlim : o + 4 < ptrDiffLimit := by have := blk.sizeLt; omega
    subst hoff0
    have hal2 : (blk.baseAddr.toNat + o) % 2 = 0 := by
      unfold Mem.isAligned at hal
      rw [int64_ofNat_toInt (by omega), Int.toNat_natCast] at hal
      simpa using hal
    have hraw2 := of_frameHalf_multi_raw (m := m) (allowed := writes [.ptr b (Int64.ofInt (o : Int))])
      [(b, blk, o, Frac.full, 2), (b, blk, o + 2, Frac.full, 1)]
      (by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨hb, by dsimp only; omega, Or.inr ⟨.ptr b (Int64.ofInt (o : Int)), List.Mem.head _, rfl⟩⟩
        · exact ⟨hb, by dsimp only; omega, Or.inr ⟨.ptr b (Int64.ofInt (o : Int)), List.Mem.head _, rfl⟩⟩)
      ⟨fun e he _ => by
        simp only [List.mem_singleton] at he; subst he; left; dsimp only; omega,
       (fun _ h => by cases h), trivial⟩
    have hSt0 : PCMSt m (PointsToAny linked.tags b o u16Td ∗ PointsToAny linked.tags b (o + 2) u8Td)
        (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) := by
      simp only [multiSliceProp] at hraw2
      have h1 : BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full (blkSlice blk o 2) ⊢
          PointsToAny linked.tags b o u16Td := by
        have hsz2 : sizeofTy linked.tags u16Td = 2 :=
          sizeofTy_scalar linked.tags (rfl : scalarKind? u16Td = some (.int .u16))
        have halu16 : alignofTy linked.tags u16Td = 2 :=
          alignofTy_scalar linked.tags (rfl : scalarKind? u16Td = some (.int .u16))
        have hbl : blkSlice blk o 2 = blkSlice blk o (sizeofTy linked.tags u16Td) := by rw [hsz2]
        rw [hbl]
        exact pointsToAny_of_raw_slice hrw (by rw [halu16]; exact hal2) (by rw [hsz2]; omega)
      have h2 : BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 2) Frac.full (blkSlice blk (o + 2) 1) ⊢
          PointsToAny linked.tags b (o + 2) u8Td := by
        have hsz1 : sizeofTy linked.tags u8Td = 1 :=
          sizeofTy_scalar linked.tags (rfl : scalarKind? u8Td = some (.int .u8))
        have halu8 : alignofTy linked.tags u8Td = 1 :=
          alignofTy_scalar linked.tags (rfl : scalarKind? u8Td = some (.int .u8))
        have hbl : blkSlice blk (o + 2) 1 = blkSlice blk (o + 2) (sizeofTy linked.tags u8Td) := by rw [hsz1]
        rw [hbl]
        exact pointsToAny_of_raw_slice hrw (by rw [halu8]; exact Nat.mod_one _) (by rw [hsz1]; omega)
      exact hraw2.conseq (psep_mono h1 (Entails.trans (psep_emp_right _).mp h2))
    have hfn : linked.fns "nghttp2_hd_huff_decode_context_init" =
        some hdHuffmanTU_fn_nghttp2_hd_huff_decode_context_init := rfl
    have hproto : linked.fnProtos "nghttp2_hd_huff_decode_context_init" =
        some (.void, [.ptr huffCtxTy], false) := rfl
    have hcall : ∃ s, callState linked versionEnv m os "nghttp2_hd_huff_decode_context_init"
        [.ptr b (Int64.ofInt (o : Int))] = some s := by
      unfold callState; rw [hproto]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hd : stepDet linked strict s = some (.callFn "nghttp2_hd_huff_decode_context_init"
        (.fnPtr .void [.ptr huffCtxTy] false) [(.ptr b (Int64.ofInt (o : Int)), .void)] []
        .returnVal versionEnv [] m os (.stop .void)) := by
      unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr huffCtxTy] false [(.ptr b (Int64.ofInt (o : Int)), .void)] =
        some [.ptr b (Int64.ofInt (o : Int))] := rfl
    have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_hd_huff_decode_context_init"
        (huffInitSpec linked.tags) :=
      fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
        (fun i => huff_init_body huffCtx_ty_field_fstate huffCtx_ty_field_flags (n := i)) n
    have hpreSt : PCMSt m ((huffInitSpec linked.tags).pre (b, o) [.ptr b (Int64.ofInt (o : Int))])
        (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) :=
      hSt0.intro_pure_left ⟨rfl, hlim⟩
    have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
        PCMSt m' (PointsToRW linked.tags b o u16Td (.int .u16 0#16) ∗
          PointsToRW linked.tags b (o + 2) u8Td (.int .u8 1#8))
          (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) ∧
        rv = .void) := by
      intro n
      refine wp_of_callState_void hd (hvalid n) rfl hco hpreSt trivial rfl ?_
      intro rv m' os' hsPost _
      obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
      exact ⟨hsQ, rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
    have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
    have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
      terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
        (fun p hp => by simp [hdHuffmanTU_fn_nghttp2_hd_huff_decode_context_init] at hp; subst hp; rfl)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hsQ, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hlo' : 0 ≤ (Int64.ofInt (o : Int)).toInt := by rw [int64_ofNat_toInt (by omega)]; omega
    have hnat' : (Int64.ofInt (o : Int)).toInt.toNat = o := by rw [int64_ofNat_toInt (by omega)]; simp
    have hfe1 : FieldEq linked.tags m' (.ptr b (Int64.ofInt (o : Int))) "nghttp2_hd_huff_decode_context"
        "fstate" (.int .u16 0#16) :=
      readField_of_pointsToRW huffCtx_field_fstate hlo'
        (by rw [hnat', Nat.add_zero]; exact hsQ)
    have hfe2 : FieldEq linked.tags m' (.ptr b (Int64.ofInt (o : Int))) "nghttp2_hd_huff_decode_context"
        "flags" (.int .u8 1#8) :=
      readField_of_pointsToRW huffCtx_field_flags hlo'
        (by rw [hnat']; exact hsQ.conseq (psep_comm _ _).mp)
    exact ⟨fun h => absurd h (by decide), rfl, ⟨hfe1, hfe2⟩, hfr,
      globalsKept_of_framePreserved_writes kept hdisj hfr⟩
  · -- 2. nghttp2_hd_huff_decode_failure_state
    dsimp only [nghttp2_hd_huff_decode_failure_state_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨ctx, _ | _⟩ <;> try cases hlen
    obtain ⟨b, off, rfl⟩ := ptr_of_readField_isSome hpre
    have hrfSome : (readVal linked.tags m b (Int64.ofInt (off.toInt + (0 : Nat))) u16Td).isSome := by
      unfold FieldInit readField? at hpre; rw [huffCtx_field_fstate] at hpre
      simpa [bind, Option.bind] using hpre
    obtain ⟨val, hrf⟩ := Option.isSome_iff_exists.mp hrfSome
    obtain ⟨v, rfl⟩ : ∃ v : BitVec 16, val = .int .u16 v := by
      obtain ⟨_, _, _, _, _, _, _, henc⟩ := readVal_to_raw (rfl : scalarKind? u16Td = some (.int .u16)) hrf
      unfold encodeTyped? at henc
      rcases val with _ | _ | ⟨k, bv⟩ | _ | _ | _ | _ <;> try cases henc
      cases k <;> try cases henc
      exact ⟨bv, rfl⟩
    obtain ⟨oFs, haddF, _, hSt0⟩ :=
      of_frameHalf_readVal_half (allowed := writes []) (rfl : scalarKind? u16Td = some (.int .u16)) hrf
    have hfn : linked.fns "nghttp2_hd_huff_decode_failure_state" =
        some hdHuffmanTU_fn_nghttp2_hd_huff_decode_failure_state := rfl
    have hproto : linked.fnProtos "nghttp2_hd_huff_decode_failure_state" =
        some (.int .i32, [.ptr huffCtxTy], false) := rfl
    have hcall : ∃ s, callState linked versionEnv m os "nghttp2_hd_huff_decode_failure_state" [.ptr b off] = some s := by
      unfold callState; rw [hproto]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hd : stepDet linked strict s = some (.callFn "nghttp2_hd_huff_decode_failure_state"
        (.fnPtr (.int .i32) [.ptr huffCtxTy] false) [(.ptr b off, .void)] []
        .returnVal versionEnv [] m os (.stop (.int .i32))) := by
      unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr huffCtxTy] false [(.ptr b off, .void)] = some [.ptr b off] := rfl
    have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_hd_huff_decode_failure_state"
        (huffFailSpec linked.tags) :=
      fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
        (fun i => huff_fail_body huffCtx_ty_field_fstate (n := i)) n
    have hpreSt : PCMSt m ((huffFailSpec linked.tags).pre (b, off, oFs, v) [.ptr b off])
        (frameHalfPCM m (writes [])) := hSt0.intro_pure_left ⟨rfl, haddF⟩
    have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
        PCMSt m' (PointsTo linked.tags b oFs Frac.half u16Td (.int .u16 v)) (frameHalfPCM m (writes [])) ∧
        (rv = .int .i32 0#32 ∨ rv = .int .i32 1#32)) := by
      intro n
      refine wp_of_callState_val hd (hvalid n) rfl hco hpreSt trivial rfl ?_
      intro rv m' os' hsPost _
      dsimp only [huffFailSpec] at hsPost
      obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
      by_cases h : v.toNat = 256
      · have hbeq : (v.toNat == 256) = true := beq_iff_eq.mpr h
        rw [hbeq]
        exact ⟨.int .i32 1#32, castVal_int_self m' (.int .i32) .i32 rfl 1#32, hsQ, Or.inr rfl⟩
      · have hne : (v.toNat == 256) = false := beq_false_of_ne h
        rw [hne]
        exact ⟨.int .i32 0#32, castVal_int_self m' (.int .i32) .i32 rfl 0#32, hsQ, Or.inl rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
    have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
    have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
      terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
        (fun p hp => by simp [hdHuffmanTU_fn_nghttp2_hd_huff_decode_failure_state] at hp; subst hp; rfl)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨_, hrv, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    rcases hrv with rfl | rfl
    · exact ⟨fun h => absurd h (by decide), valHasCTy_i32_ret 0#32, Or.inl rfl,
        framePreserved_false_of_writes_nil hfr, globalsKept_of_framePreserved_empty kept hfr⟩
    · exact ⟨fun h => absurd h (by decide), valHasCTy_i32_ret 1#32, Or.inr rfl,
        framePreserved_false_of_writes_nil hfr, globalsKept_of_framePreserved_empty kept hfr⟩

end Nghttp2.Proof.DataStructs
