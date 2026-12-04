import Nghttp3.Proof.PCMHelpers
import Nghttp3.Proof.RingbufAlloc
import Nghttp3.Proof.LoopFreeTerm
import Nghttp3.Proof.Buf
import Nghttp3.Proof.StructReturn
import SepLogic.PCM.AutoPCM

/-!
# Full `SepLogic.PCM` + Public API Verification of `lib/nghttp3_rcbuf.c`

Proves **all 6 non-struct-return functions** of `lib/nghttp3_rcbuf.c` (plus `nghttp3_downcase_byte`
and a compositional `SepLogic.PCM` spec for `nghttp3_cpymem`) and wires all **3 non-struct-return
public APIs** into `Nghttp3.Spec.Goal.safety`:

1. `nghttp3_downcase_byte` (table read from `nghttp3_downcase_tbl`)
2. `nghttp3_cpymem` (PCM byte-copy + pointer-advance wrapper over `memcpy`)
3. `nghttp3_rcbuf_new` (allocator-parameterized `32 + size` heap allocation, OOM `-901`, header init)
4. `nghttp3_rcbuf_new2` (`srclen + 1` allocation, conditional `nghttp3_cpymem`, NUL terminator)
5. `nghttp3_rcbuf_del` (allocator-parameterized deallocation via `nghttp3_mem_free`)
6. `nghttp3_rcbuf_incref` (**PUBLIC API**: static `-1` no-op + overflow-safe `++rcbuf->ref`)
7. `nghttp3_rcbuf_decref` (**PUBLIC API**: NULL/static no-op, `ref > 1` decrement, `ref == 1` free)
8. `nghttp3_rcbuf_is_static` (**PUBLIC API**: exact `rcbuf->ref == -1` predicate)
-/

namespace Nghttp3.Proof.Rcbuf

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic VCGen VCGen.Call SepLogic.PCM
open Nghttp3.Spec Nghttp3.Lib.Rcbuf Nghttp3.Mem Nghttp3.Str Nghttp3.Proof
open Nghttp3.Proof.PCM Nghttp3.Proof.Ringbuf Nghttp3.Proof.LoopFreeTerm

private abbrev sizeTy := CTy.typedef "size_t" (.int .u64)
private abbrev strU8Ty := CTy.typedef "uint8_t" (.int .u8)

/-! ## 1. Layout, `RcbufFields`, and Low-Level Stepping Helpers -/

structure RcbufLayout (tags : TypeEnv) : Prop where
  hSz   : sizeofTy tags (.structTy "nghttp3_rcbuf") = 32
  hAl   : alignofTy tags (.structTy "nghttp3_rcbuf") = 8
  hMem  : fieldLayout? tags (.structTy "nghttp3_rcbuf") "mem" = some (0, .ptr (.const_ ngMemTy))
  hBase : fieldLayout? tags (.structTy "nghttp3_rcbuf") "base" = some (8, .ptr u8sTy)
  hLen  : fieldLayout? tags (.structTy "nghttp3_rcbuf") "len" = some (16, sizeTy)
  hRef  : fieldLayout? tags (.structTy "nghttp3_rcbuf") "ref" = some (24, i32sTy)

theorem RcbufLayout.szTy {tags : TypeEnv} (L : RcbufLayout tags) :
    sizeofTy tags rcbufTy = 32 := by simpa [sizeofTy, sizeofAux, rcbufTy] using L.hSz
theorem RcbufLayout.memTy {tags : TypeEnv} (L : RcbufLayout tags) :
    fieldLayout? tags rcbufTy "mem" = some (0, .ptr (.const_ ngMemTy)) := by
  simpa [fieldLayout?, CTy.unqual, rcbufTy] using L.hMem
theorem RcbufLayout.baseTy {tags : TypeEnv} (L : RcbufLayout tags) :
    fieldLayout? tags rcbufTy "base" = some (8, .ptr u8sTy) := by
  simpa [fieldLayout?, CTy.unqual, rcbufTy] using L.hBase
theorem RcbufLayout.lenTy {tags : TypeEnv} (L : RcbufLayout tags) :
    fieldLayout? tags rcbufTy "len" = some (16, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, rcbufTy] using L.hLen
theorem RcbufLayout.refTy {tags : TypeEnv} (L : RcbufLayout tags) :
    fieldLayout? tags rcbufTy "ref" = some (24, i32sTy) := by
  simpa [fieldLayout?, CTy.unqual, rcbufTy] using L.hRef
theorem RcbufLayout.refConstTy {tags : TypeEnv} (L : RcbufLayout tags) :
    fieldLayout? tags (.const_ rcbufTy) "ref" = some (24, i32sTy) := by
  simpa [fieldLayout?, CTy.unqual, rcbufTy] using L.hRef

/-- Writable 4-field header of `struct nghttp3_rcbuf` at arbitrary offset `o`. -/
def RcbufFields (tags : TypeEnv) (b : BlockId) (o : Nat)
    (memV baseV : Val) (lenV : BitVec 64) (refV : BitVec 32) : PProp :=
  PointsToRW tags b (o + 0) (.ptr (.const_ ngMemTy)) memV ∗
  PointsToRW tags b (o + 8) (.ptr u8sTy) baseV ∗
  PointsToRW tags b (o + 16) sizeTy (.int .u64 lenV) ∗
  PointsToRW tags b (o + 24) i32sTy (.int .i32 refV)

private theorem elim_pure_right {m : Mem} {R : PProp} {P : Prop} {F : Heaplet}
    (hs : PCMSt m (R ∗ ⌜P⌝) F) : P ∧ PCMSt m R F :=
  (hs.conseq (psep_comm _ _).mp).elim_pure_left

private theorem elim_or_right {m : Mem} {R P Q : PProp} {F : Heaplet}
    (hs : PCMSt m (R ∗ por P Q) F) : PCMSt m (R ∗ P) F ∨ PCMSt m (R ∗ Q) F := by
  obtain ⟨h, ⟨h1, h2, hc, rfl, hR, hPQ⟩, hcF, hv⟩ := hs
  rcases hPQ with hP | hQ
  · exact Or.inl ⟨_, ⟨h1, h2, hc, rfl, hR, hP⟩, hcF, hv⟩
  · exact Or.inr ⟨_, ⟨h1, h2, hc, rfl, hR, hQ⟩, hcF, hv⟩

private theorem elim_or_mid {m : Mem} {A B P Q : PProp} {F : Heaplet}
    (hs : PCMSt m ((A ∗ por P Q) ∗ B) F) : PCMSt m ((A ∗ B) ∗ P) F ∨ PCMSt m ((A ∗ B) ∗ Q) F :=
  elim_or_right (hs.conseq ((psep_assoc _ _ _).mp.trans ((psep_mono_right (psep_comm _ _).mp).trans (psep_assoc _ _ _).mpr)))

private theorem elim_exists_right {α : Type} {m : Mem} {R : PProp} {P : α → PProp} {F : Heaplet}
    (hs : PCMSt m (R ∗ pexists P) F) : ∃ x, PCMSt m (R ∗ P x) F := by
  obtain ⟨h, ⟨h1, h2, hc, rfl, hR, x, hPx⟩, hcF, hv⟩ := hs
  exact ⟨x, _, ⟨h1, h2, hc, rfl, hR, hPx⟩, hcF, hv⟩

private theorem pcmConseqRight {m : Mem} {A B C : PProp} {F : Heaplet}
    (hs : PCMSt m (A ∗ B) F) (h : B ⊢ C) : PCMSt m (C ∗ A) F :=
  hs.conseq ((psep_comm A B).mp.trans (psep_mono_left h))

private theorem pcmConseqRightSplit {m : Mem} {A B C1 C2 : PProp} {F : Heaplet}
    (hs : PCMSt m (A ∗ B) F) (h : B ⊢ C1 ∗ C2) : PCMSt m (C1 ∗ C2 ∗ A) F :=
  hs.conseq ((psep_comm A B).mp.trans ((psep_mono_left h).trans (psep_assoc _ _ _).mp))

private theorem pcmConseqRight2 {m : Mem} {A B C D E : PProp} {F : Heaplet}
    (hs : PCMSt m (A ∗ (B ∗ C)) F) (h : C ⊢ D ∗ E) : PCMSt m (D ∗ (E ∗ (A ∗ B))) F := by
  have h1 : A ∗ (B ∗ C) ⊢ (A ∗ B) ∗ C := (psep_assoc _ _ _).mpr
  have h2 : (A ∗ B) ∗ C ⊢ D ∗ (E ∗ (A ∗ B)) :=
    (psep_comm _ _).mp.trans ((psep_mono_left h).trans (psep_assoc _ _ _).mp)
  exact hs.conseq (h1.trans h2)

private theorem elim_exists_mid {α : Type} {m : Mem} {P : α → PProp} {B C : PProp} {F : Heaplet}
    (hs : PCMSt m ((pexists P ∗ B) ∗ C) F) : ∃ x, PCMSt m ((B ∗ C) ∗ P x) F :=
  elim_exists_right (hs.conseq ((psep_assoc _ _ _).mp.trans ((psep_comm _ _).mp)))

private theorem pcm_extract_cpy {m : Mem} {A1 A2 A3 A4 A6 A7 A8 A9 A10 A11 A13 A14 A15 A16 S1 S2 B1 U1 R1 R2 : PProp} {F : Heaplet}
    (hs : PCMSt m (A1 ∗ A2 ∗ A3 ∗ A4 ∗ (S1 ∗ S2) ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ B1 ∗ A13 ∗ A14 ∗ A15 ∗ A16 ∗ U1) F)
    (h : (B1 ∗ U1) ∗ (S1 ∗ S2) ⊢ R1 ∗ R2) :
    PCMSt m (R1 ∗ R2 ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ A13 ∗ A14 ∗ A15 ∗ A16) F :=
  hs.conseq ((show _ ⊢ ((B1 ∗ U1) ∗ (S1 ∗ S2)) ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ A13 ∗ A14 ∗ A15 ∗ A16) by pcm_cancel).trans
    ((psep_mono_left h).trans (psep_assoc _ _ _).mp))

private theorem pcm_conseq_r11 {m : Mem} {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 P Q : PProp} {F : Heaplet}
    (hs : PCMSt m (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ P) F)
    (h : P ⊢ Q) :
    PCMSt m (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ Q) F :=
  hs.conseq (psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right
    (psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right h)))))))))))

private theorem live_of_dealloc_pos3 {m : Mem} {A B C R : PProp} {b sz : Nat} {kd : AllocKind} {F : Heaplet}
    (hs : PCMSt m (A ∗ B ∗ C ∗ Dealloc b sz kd ∗ R) F) :
    ∃ blk, m.blocks b = some blk ∧ blk.size = sz ∧ blk.kind = kd :=
  Ringbuf.live_of_dealloc
    (hs.conseq (show A ∗ B ∗ C ∗ Dealloc b sz kd ∗ R ⊢ Dealloc b sz kd ∗ (A ∗ B ∗ C ∗ R) by pcm_cancel))

private theorem uninit_split {b o k n : Nat} (hk : k ≤ n) :
    Uninit b o n ⊢ Uninit b o k ∗ Uninit b (o + k) (n - k) := by
  have heq : n = k + (n - k) := by omega
  conv => lhs; rw [heq]
  exact (Uninit_add b o k (n - k)).mp

private theorem uninit_join {b o k n : Nat} :
    Uninit b o k ∗ Uninit b (o + k) n ⊢ Uninit b o (k + n) :=
  (Uninit_add b o k n).mpr

private theorem blockInfo_absorb {b : BlockId} {bm bm' : BlockMeta} :
    BlockInfo b bm ∗ BlockInfo b bm' ⊢ BlockInfo b bm :=
  (BlockInfo_agree b bm bm').trans (ppure_sep_left fun _ => Entails.refl _)

private theorem pointsToAny_to_meta_uninit {tags : TypeEnv} {b o : Nat} {ty : CTy} :
    PointsToAny tags b o ty ⊢ (pexists fun bm => BlockInfo b bm) ∗ Uninit b o (sizeofTy tags ty) := by
  unfold PointsToAny
  refine pexists_elim fun bm => ppure_sep_left fun _ => ?_
  exact psep_mono_left (pexists_intro bm (Entails.refl _))

private theorem pointsToRW_to_meta_uninit {tags : TypeEnv} {b o : Nat} {ty : CTy} {v : Val} :
    PointsToRW tags b o ty v ⊢ (pexists fun bm => BlockInfo b bm) ∗ Uninit b o (sizeofTy tags ty) :=
  PointsToRW.to_pointsToAny.trans pointsToAny_to_meta_uninit

private theorem pointsToAny_of_blockInfo_uninit {tags : TypeEnv} {b o : Nat} {bm : BlockMeta} {ty : CTy}
    (hrw : bm.perm = .rw)
    (hal : (bm.baseAddr.toNat + o) % alignofTy tags ty = 0)
    (hhi : o + sizeofTy tags ty ≤ bm.size) :
    BlockInfo b bm ∗ Uninit b o (sizeofTy tags ty) ⊢ PointsToAny tags b o ty :=
  pexists_intro bm (psep_pure_intro_left ⟨hrw, hal, hhi⟩ (Entails.refl _))

private theorem bmod32_self {x : Int} (hlo : -2147483648 ≤ x) (hhi : x ≤ 2147483647) :
    x.bmod (2 ^ 32) = x := by
  unfold Int.bmod
  dsimp only
  split <;> omega

private theorem encodeTyped?_u8 (v : BitVec 8) :
    encodeTyped? u8sTy (.int .u8 v) = some [.byte (UInt8.ofBitVec v)] := by
  unfold encodeTyped? encodeScalar? Mem.encodeInt
  simp only [scalarKind?, CTy.unqual, IntKind.bytes, IntKind.bits, ↓reduceDIte,
    Option.bind, Option.some.injEq,
    List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    Nat.mul_zero, Nat.shiftRight_zero, List.cons.injEq, and_true, MemByte.byte.injEq]
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have := v.isLt; simp [Nat.mod_eq_of_lt (by omega)]

private theorem blockInfo_pointsToRW_u8_to_raw {tags : TypeEnv} {b o : Nat} {bm : BlockMeta} {v : BitVec 8} :
    BlockInfo b bm ∗ PointsToRW tags b o u8sTy (.int .u8 v) ⊢
      BlockInfo b bm ∗ PointsToRaw b o Frac.full [.byte (UInt8.ofBitVec v)] := by
  unfold PointsToRW
  refine (psep_exists_right _ _).mp.trans (pexists_elim fun bm1 => ?_)
  refine (show BlockInfo b bm ∗ (⌜bm1.perm = .rw⌝ ∗ BlockInfo b bm1 ∗ PointsTo tags b o Frac.full u8sTy (.int .u8 v)) ⊢
      ⌜bm1.perm = .rw⌝ ∗ (BlockInfo b bm ∗ BlockInfo b bm1) ∗ PointsTo tags b o Frac.full u8sTy (.int .u8 v) by pcm_cancel).trans ?_
  refine ppure_sep_left fun _ => (psep_mono_left blockInfo_absorb).trans ?_
  unfold PointsTo
  refine (psep_exists_right _ _).mp.trans (pexists_elim fun bm2 => ?_)
  refine (psep_exists_right _ _).mp.trans (pexists_elim fun bs => ?_)
  refine (show BlockInfo b bm ∗ (⌜encodeTyped? u8sTy (.int .u8 v) = some bs ∧
        (bm2.baseAddr.toNat + o) % alignofTy tags u8sTy = 0 ∧ o + bs.length ≤ bm2.size⌝ ∗
        BlockInfo b bm2 ∗ PointsToRaw b o Frac.full bs) ⊢
      ⌜encodeTyped? u8sTy (.int .u8 v) = some bs ∧
        (bm2.baseAddr.toNat + o) % alignofTy tags u8sTy = 0 ∧ o + bs.length ≤ bm2.size⌝ ∗
        (BlockInfo b bm ∗ BlockInfo b bm2) ∗ PointsToRaw b o Frac.full bs by pcm_cancel).trans ?_
  refine ppure_sep_left fun ⟨henc, _, _⟩ => ?_
  rw [encodeTyped?_u8] at henc; cases henc
  exact psep_mono_left blockInfo_absorb

private theorem live_block_of_raw_blockInfo {m : Mem} {b o : Nat} {q : Frac} {bs : List MemByte}
    {bm : BlockMeta} {R : PProp} {F : Heaplet}
    (hpos : 0 < bs.length)
    (hs : PCMSt m (BlockInfo b bm ∗ PointsToRaw b o q bs ∗ R) F) :
    ∃ blk, m.blocks b = some blk ∧ BlockMeta.ofBlock blk = bm := by
  obtain ⟨_, ⟨hM, hBR, hc1, rfl, rfl, hB, hR, hc2, rfl, rfl, _⟩, hH⟩ := hs
  have hHcomm : Heaplet.Holds m (Heaplet.op (Heaplet.bytesSlice b o q bs) hR) (Heaplet.op (Heaplet.metaOnly b bm) F) := by
    have h1 := hH
    rw [Heaplet.op_comm hc1] at h1
    exact h1.assoc_in hc1.symm
  have hHB := hHcomm.assoc_in hc2
  have e0 : (Heaplet.bytesSlice b o q bs).bytes (b, o) = some (q, bs[0]) := by
    unfold Heaplet.bytesSlice
    have hlt : o < o + bs.length := by omega
    simp only [Nat.le_refl, hlt, and_self, ↓reduceDIte, Nat.sub_self]
  obtain ⟨blk, hlive, _, _⟩ := hHB.byte e0
  have hbm : BlockMeta.ofBlock blk = bm := (hH.drop_right hc1).meta_eq (by simp [Heaplet.metaOnly]) hlive
  exact ⟨blk, hlive, hbm⟩

private theorem applyBinary_i32_add_const (cfg : PointerConfig) (tags : TypeEnv) (m : Mem)
    (v : BitVec 32) (c : Int) (res : BitVec 32)
    (hcr : -2147483648 ≤ c ∧ c ≤ 2147483647)
    (hrange : -2147483648 ≤ v.toInt + c ∧ v.toInt + c ≤ 2147483647)
    (hres : res.toInt = v.toInt + c) :
    applyBinary cfg tags m .add (.int .i32 v) i32sTy (.int .i32 (BitVec.ofInt 32 c)) (.int .i32) =
      some (.int .i32 res, .int .i32) := by
  have hc : (BitVec.ofInt 32 c).toInt = c := by
    rw [BitVec.toInt_ofInt]; exact bmod32_self hcr.1 hcr.2
  have hnp : applyBinary cfg tags m .add (.int .i32 v) i32sTy (.int .i32 (BitVec.ofInt 32 c)) (.int .i32) =
      evalIntBinary .add (.int .i32 v) (.int .i32 (BitVec.ofInt 32 c)) := by
    unfold applyBinary; rfl
  rw [hnp]
  change (do
    let r ← ofIntExact .i32 ((BitVec.ofInt 32 v.toInt).toInt + (BitVec.ofInt 32 (BitVec.ofInt 32 c).toInt).toInt)
    return (r, CTy.int .i32)) = some (Val.int .i32 res, CTy.int .i32)
  rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt, hc]
  have hcond : IntKind.i32.inRange (v.toInt + c) = true := by
    change (decide ((-2147483648 : Int) ≤ v.toInt + c) && decide (v.toInt + c ≤ 2147483647)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hrange
  unfold ofIntExact
  rw [hcond]
  simp only [IntKind.signed, ↓reduceIte, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq, and_true]
  congr 1; apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt]
  change (v.toInt + c).bmod (2 ^ 32) = res.toInt
  rw [hres]
  exact bmod32_self hrange.1 hrange.2

private theorem vcBinary_i32_cmp {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {op : BinOp} {t1 t2 : CTy} {v1 v2 : BitVec IntKind.i32.bits} {b : Bool} {K : Val → CTy → Prop}
    (ht1 : t1.intKind? = some .i32) (ht2 : t2.intKind? = some .i32)
    (hop : op = .eq ∨ op = .gt)
    (hcmp : cmpOrd op v1.toInt v2.toInt = b) :
    vcBinary cfg tags m op (.int .i32 v1) t1 (.int .i32 v2) t2 K ↔
      K (.int .i32 (if b then 1#32 else 0#32)) (.int .i32) := by
  unfold vcBinary
  rw [ht1, ht2]
  rcases hop with rfl | rfl
  · change (True ∧ K (.int .i32 (if cmpOrd .eq (BitVec.ofInt IntKind.i32.bits v1.toInt).toInt
        (BitVec.ofInt IntKind.i32.bits v2.toInt).toInt then 1#32 else 0#32)) (.int .i32)) ↔ _
    rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt, hcmp]
    exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  · change (True ∧ K (.int .i32 (if cmpOrd .gt (BitVec.ofInt IntKind.i32.bits v1.toInt).toInt
        (BitVec.ofInt IntKind.i32.bits v2.toInt).toInt then 1#32 else 0#32)) (.int .i32)) ↔ _
    rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt, hcmp]
    exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

private theorem vcBinary_i32_add_const {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {t1 t2 : CTy} {v res : BitVec IntKind.i32.bits} {c : Int} {K : Val → CTy → Prop}
    (ht1 : t1.intKind? = some .i32) (ht2 : t2.intKind? = some .i32)
    (hcr : -2147483648 ≤ c ∧ c ≤ 2147483647)
    (hrange : -2147483648 ≤ v.toInt + c ∧ v.toInt + c ≤ 2147483647)
    (hres : res = v + BitVec.ofInt IntKind.i32.bits c) :
    vcBinary cfg tags m .add (.int .i32 v) t1 (.int .i32 (BitVec.ofInt IntKind.i32.bits c)) t2 K ↔
      K (.int .i32 res) (.int .i32) := by
  have hc : (BitVec.ofInt IntKind.i32.bits c).toInt = c := by
    rw [BitVec.toInt_ofInt]; exact bmod32_self hcr.1 hcr.2
  unfold vcBinary
  rw [ht1, ht2]
  change ((true = true → IntKind.i32.inRange ((BitVec.ofInt IntKind.i32.bits v.toInt).toInt +
        (BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits c).toInt).toInt) = true) ∧
      K (.int .i32 (BitVec.ofInt IntKind.i32.bits v.toInt +
        BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits c).toInt)) (.int .i32)) ↔
    K (.int .i32 res) (.int .i32)
  rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt, hc, ← hres]
  have hin : IntKind.i32.inRange (v.toInt + c) = true := by
    change (decide ((-2147483648 : Int) ≤ v.toInt + c) && decide (v.toInt + c ≤ 2147483647)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hrange
  rw [hin]
  exact ⟨fun h => h.2, fun h => ⟨fun _ => rfl, h⟩⟩

/-- Step `++rcbuf->ref` (`preInc`) or `--rcbuf->ref` (`preDec`) on a `PointsToRW` `int32_t` field. -/
private theorem wp_incDec_i32_field {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {op : IncDecOp} (b : BlockId) (off : Nat) (v : BitVec 32)
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hop : (op = .preInc ∧ v.toInt < 2147483647) ∨ (op = .preDec ∧ -2147483648 < v.toInt))
    (hnomod : mods.conflicts b (Int64.ofInt (off : Int)) 4 = false)
    (hs : PCMSt m (PointsToRW prog.tags b off i32sTy (.int .i32 v) ∗ R) F)
    (hk : ∀ m',
      PCMSt m' (PointsToRW prog.tags b off i32sTy
          (.int .i32 (match op with | .preInc | .postInc => v + 1#32 | .preDec | .postDec => v - 1#32)) ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval (.int .i32 (match op with
            | .preInc | .postInc => v + 1#32
            | .preDec | .postDec => v - 1#32)) i32sTy) fs)
          ctx (⟨b, Int64.ofInt (off : Int), 4⟩ :: mods)) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (off : Int)) i32sTy) (.incDecF op :: fs)) ctx mods)
        env blks m os k) Φ := by
  have hsz : sizeofTy prog.tags i32sTy = 4 :=
    sizeofTy_scalar prog.tags (rfl : scalarKind? i32sTy = some (.int .i32))
  have hread : readVal prog.tags m b (Int64.ofInt (off : Int)) i32sTy = some (.int .i32 v) :=
    PCMSt.readPointsToRW rfl hs
  have hvLo : -2147483648 ≤ v.toInt := by have := v.le_toInt; omega
  have hvHi : v.toInt ≤ 2147483647 := by have := v.toInt_lt; omega
  rcases hop with ⟨rfl, hlt⟩ | ⟨rfl, hgt⟩
  · have hbin := applyBinary_i32_add_const cfg prog.tags m v 1 (v + 1#32) (by omega) (by omega) (by
      rw [BitVec.toInt_add]
      have h1b : (1#32 : BitVec 32).toInt = 1 := rfl
      rw [h1b]; exact bmod32_self (by omega) (by omega))
    have henc : encodeTyped? i32sTy (.int .i32 (v + 1#32)) = some (Mem.encodeInt .i32 (v + 1#32)) := rfl
    obtain ⟨m', hwr, hs'⟩ := PCMSt.writePointsToRW hs rfl rfl henc
    refine WP.of_exprPure ?_ (hk m' hs')
    unfold stepExprPure
    simp only [hsz, hnomod, Bool.not_false, guard_true, hread, hbin, hwr, bind, Option.bind, pure]
  · have hbin := applyBinary_i32_add_const cfg prog.tags m v (-1) (v - 1#32) (by omega) (by omega) (by
      rw [BitVec.toInt_sub]
      have h1b : (1#32 : BitVec 32).toInt = 1 := rfl
      rw [h1b]
      have h1 : (v.toInt - 1).bmod (2 ^ 32) = v.toInt - 1 := bmod32_self (by omega) (by omega)
      omega)
    have henc : encodeTyped? i32sTy (.int .i32 (v - 1#32)) = some (Mem.encodeInt .i32 (v - 1#32)) := rfl
    obtain ⟨m', hwr, hs'⟩ := PCMSt.writePointsToRW hs rfl rfl henc
    refine WP.of_exprPure ?_ (hk m' hs')
    unfold stepExprPure
    simp only [hsz, hnomod, Bool.not_false, guard_true, hread, hbin, hwr, bind, Option.bind, pure]

/-- Evaluate `p + k` on a `uint8_t *` pointer at arbitrary offset `off` with `off + k ≤ blk.size`. -/
private theorem wp_ptr_add_u8_off {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {b : BlockId} {blk : Block} {off : Nat} {el t1 t2 : CTy} {bv : BitVec 64} {k : Nat}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {kCont : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht1 : t1.unqual = .ptr el)
    (hel : scalarKind? el = some (.int .u8))
    (hb : m.blocks b = some blk)
    (hlim : off + k < ptrDiffLimit)
    (hval : bv.toNat = k)
    (hle : off + k ≤ blk.size)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt ((off + k : Nat) : Int))) (.ptr el)) fs) ctx mods)
        env blks m os kCont) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 bv) t2)
        (.binRhsF .add (.ptr b (Int64.ofInt (off : Int))) t1 :: fs)) ctx mods)
        env blks m os kCont) Φ := by
  have hp1 : t1.isPtr = true := by unfold CTy.isPtr; rw [ht1]
  have hva : valAsInt? (.int .u64 bv) = some (IntKind.u64, (k : Int)) := by
    change some (IntKind.u64, (bv.toNat : Int)) = some (IntKind.u64, (k : Int)); rw [hval]
  have hsz1 : sizeofTy prog.tags el = 1 := sizeofTy_scalar prog.tags hel
  have hoff_toInt : (Int64.ofInt (off : Int)).toInt = (off : Int) := int64_ofNat_toInt (by omega)
  have hpa : evalPtrAdd cfg prog.tags m (.ptr b (Int64.ofInt (off : Int))) el (k : Int) =
      some (.ptr b (Int64.ofInt ((off + k : Nat) : Int))) := by
    unfold evalPtrAdd
    by_cases hk0 : k = 0
    · subst hk0
      have h0i : ((0 : Nat) : Int) = 0 := rfl
      have hle0 : off ≤ blk.size := by omega
      simp only [Nat.add_zero, h0i]
      cases cfg.allowAddZeroAny <;> simp [hb, hoff_toInt, hle0, guard_true]
    · have hne : ((k : Int) == 0) = false := beq_false_of_ne (by omega)
      simp only [hne, hb, hsz1, hoff_toInt, bind, Option.bind]
      have h1 : (off : Int) + (k : Int) * max 1 ((1 : Nat) : Int) = ((off + k : Nat) : Int) := by
        have hm : max (1 : Int) ((1 : Nat) : Int) = 1 := rfl
        rw [hm]; omega
      rw [h1]
      have hlo : (0 : Int) ≤ (off : Int) + (k : Int) := by omega
      have hhi : (off : Int) + (k : Int) ≤ (blk.size : Int) := by omega
      have hcast : ((off + k : Nat) : Int) = (off : Int) + (k : Int) := by omega
      rw [hcast]
      have hcond : (0 ≤ (off : Int) + (k : Int) ∧ (off : Int) + (k : Int) ≤ (blk.size : Int)) := ⟨hlo, hhi⟩
      simp [hcond, guard_true]
  have hbin : applyBinary cfg prog.tags m .add (.ptr b (Int64.ofInt (off : Int))) t1 (.int .u64 bv) t2 =
      some (.ptr b (Int64.ofInt ((off + k : Nat) : Int)), .ptr el) := by
    unfold applyBinary
    simp only [hp1, Bool.true_or, ↓reduceIte, ht1, hva, hpa, Option.map]
  refine WP.of_exprPure ?_ hk
  dsimp only [stepExprPure]; rw [hbin]; rfl

/-! ## 2. Helpers: `nghttp3_downcase_byte` & `nghttp3_cpymem` (PCM Specs) -/

def downcaseByteSpec (tags : TypeEnv) (tblB : BlockId) : PCMFnSpec where
  paramTys := [u8sTy]
  retTy := u8sTy
  ghost := BitVec IntKind.u8.bits × Frac × BitVec IntKind.u8.bits
  pre := fun g args =>
    let (c, q, outB) := g
    ⌜args = [.int .u8 c]⌝ ∗ PointsTo tags tblB c.toNat q u8sTy (.int .u8 outB)
  post := fun g _ rv =>
    let (c, q, outB) := g
    ⌜rv = .int .u8 outB⌝ ∗ PointsTo tags tblB c.toNat q u8sTy (.int .u8 outB)

theorem downcase_byte_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {tblB : BlockId} {tblTy : CTy}
    (hlook : (prog.fnStatics "nghttp3_downcase_byte" ++ prog.globalEnv).lookup "nghttp3_downcase_tbl" =
      some (tblB, tblTy))
    (htbl : (∃ sz, tblTy = .array (.const_ u8sTy) sz) ∨ (∃ sz, tblTy = .array (.const_ strU8Ty) sz)) :
    PCMBodyValid prog cfg ext n "nghttp3_downcase_byte"
      rcbufTU_fn_nghttp3_downcase_byte (downcaseByteSpec prog.tags tblB) := by
  pcm_enter
  rcases _g with ⟨c, q, outB⟩
  dsimp only [downcaseByteSpec] at _hSt hk
  have hStInit := _hSt; clear _hSt
  obtain ⟨hargs, _hSt⟩ := hStInit.elim_pure_sep_right; clear hStInit
  injection hargs with ha1; injection ha1 with _ ha1'
  rw [ha1'] at _hSt
  have hcLt : c.toNat < 256 := c.isLt
  have hlim : c.toNat < ptrDiffLimit := Nat.lt_trans hcLt (by rw [ptrDiffLimit_val]; decide)
  have hread0 : readVal prog.tags _m tblB (Int64.ofInt (c.toNat : Int)) u8sTy = some (.int .u8 outB) :=
    PCMSt.readVal (_hSt.conseq (psep_comm _ _).mp)
  have hblkMeta : ∃ blk, _m.blocks tblB = some blk ∧ c.toNat + 1 ≤ blk.size := by
    have h0 := hread0
    unfold readVal at h0
    cases hmb : _m.blocks tblB with
    | none => simp [CTy.unqual, CTy.intKind?, hmb, Mem.readBytes, bind, Option.bind] at h0
    | some blk =>
      have hu8a : IntKind.u8.align = 1 := rfl
      have hu8b : IntKind.u8.bytes = 1 := rfl
      simp only [CTy.unqual, CTy.intKind?, hmb, hu8a, hu8b, Mem.readBytes, bind, Option.bind] at h0
      cases hal : Mem.isAligned blk (Int64.ofInt (c.toNat : Int)) 1 with
      | false => rw [hal] at h0; cases h0
      | true =>
        rw [hal] at h0; simp only [guard_true] at h0
        cases hin : Mem.inBounds blk (Int64.ofInt (c.toNat : Int)) 1 with
        | false => rw [hin] at h0; cases h0
        | true =>
          have ⟨_, hhi⟩ := inBounds_iff.mp hin
          have hnat : (Int64.ofInt (c.toNat : Int)).toInt.toNat = c.toNat := by
            rw [int64_ofNat_toInt hlim]; rfl
          rw [hnat] at hhi
          exact ⟨blk, rfl, hhi⟩
  obtain ⟨blk, hblk, hszBlk⟩ := hblkMeta
  have hread : readVal prog.tags _m tblB (Int64.ofInt (c.toNat : Int)) (.const_ u8sTy) = some (.int .u8 outB) := by
    simpa [readVal, CTy.unqual] using hread0
  have hread2 : readVal prog.tags _m tblB (Int64.ofInt (c.toNat : Int)) (.const_ strU8Ty) = some (.int .u8 outB) := by
    simpa [readVal, CTy.unqual] using hread0
  refine WP.of_det rfl ?_; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_
  rcases htbl with ⟨sz, rfl⟩ | ⟨sz, rfl⟩
  · have hstepVar : stepExprPure prog cfg
        (("c", _b, u8sTy) :: (prog.fnStatics "nghttp3_downcase_byte" ++ prog.globalEnv)) _m []
        (.eval .rval (.var "nghttp3_downcase_tbl") [.indexBaseF .rval (.var "c")]) =
        some (.ret (.rval (.ptr tblB 0) (.ptr (.const_ u8sTy))) [.indexBaseF .rval (.var "c")], _m, []) := by
      unfold stepExprPure
      simp only [List.lookup, show ("nghttp3_downcase_tbl" == "c") = false from rfl, hlook,
        readPlace, CTy.unqual, CTy.decay, Option.map, Option.orElse]
    refine WP.of_exprPure hstepVar ?_
    refine WP.of_exprPure rfl ?_
    pcm_step
    have hstepIdx : stepExprPure prog cfg
        (("c", _b, u8sTy) :: (prog.fnStatics "nghttp3_downcase_byte" ++ prog.globalEnv)) _m []
        (.ret (.rval (.int .u8 c) u8sTy.decay)
          [.indexIdxF .rval (.ptr tblB 0) (.ptr (.const_ u8sTy))]) =
        some (.ret (.rval (.int .u8 outB) (CTy.const_ u8sTy).decay) [], _m, []) := by
      unfold stepExprPure
      simp only [evalPtrAdd, CTy.unqual, valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte]
      have hsz1 : sizeofTy prog.tags (.const_ u8sTy) = 1 :=
        sizeofTy_scalar (sk := .int .u8) prog.tags rfl
      have hrp : readPlace prog.tags _m [] .rval tblB (Int64.ofInt (c.toNat : Int)) (.const_ u8sTy) =
          some (.rval (.int .u8 outB) (CTy.const_ u8sTy).decay) := by
        unfold readPlace; simp only [CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
          guard_true, hread, bind, Option.bind]; rfl
      by_cases hc0 : c.toNat = 0
      · have h0i : ((0 : Nat) : Int) = 0 := rfl
        have hz : Int64.ofInt (0 : Int) = 0 := rfl
        have h0le : (0 : Int) ≤ (blk.size : Int) := by omega
        have hrp0 : readPlace prog.tags _m [] .rval tblB 0 (.const_ u8sTy) =
            some (.rval (.int .u8 outB) (CTy.const_ u8sTy).decay) := by
          simpa [hc0, h0i, hz] using hrp
        simp only [hc0, h0i]
        cases cfg.allowAddZeroAny <;> simp [hblk, h0le, guard_true, hrp0]
      · have hne : ((c.toNat : Int) == 0) = false := beq_false_of_ne (by omega)
        have h0to : (0 : Int64).toInt = 0 := rfl
        simp only [hblk, hsz1, h0to, bind, Option.bind]
        have h1 : (0 : Int) + (c.toNat : Int) * max 1 ((1 : Nat) : Int) = (c.toNat : Int) := by
          have hm : max (1 : Int) ((1 : Nat) : Int) = 1 := rfl
          rw [hm]; omega
        rw [h1]
        have hlo : (0 : Int) ≤ (c.toNat : Int) := by omega
        have hhi : (c.toNat : Int) ≤ (blk.size : Int) := by omega
        simp [hne, hlo, hhi, guard_true, hrp]
    refine WP.of_exprPure hstepIdx ?_
    pcm_steps
  · have hstepVar : stepExprPure prog cfg
        (("c", _b, u8sTy) :: (prog.fnStatics "nghttp3_downcase_byte" ++ prog.globalEnv)) _m []
        (.eval .rval (.var "nghttp3_downcase_tbl") [.indexBaseF .rval (.var "c")]) =
        some (.ret (.rval (.ptr tblB 0) (.ptr (.const_ strU8Ty))) [.indexBaseF .rval (.var "c")], _m, []) := by
      unfold stepExprPure
      simp only [List.lookup, show ("nghttp3_downcase_tbl" == "c") = false from rfl, hlook,
        readPlace, CTy.unqual, CTy.decay, Option.map, Option.orElse]
    refine WP.of_exprPure hstepVar ?_
    refine WP.of_exprPure rfl ?_
    pcm_step
    have hstepIdx : stepExprPure prog cfg
        (("c", _b, u8sTy) :: (prog.fnStatics "nghttp3_downcase_byte" ++ prog.globalEnv)) _m []
        (.ret (.rval (.int .u8 c) u8sTy.decay)
          [.indexIdxF .rval (.ptr tblB 0) (.ptr (.const_ strU8Ty))]) =
        some (.ret (.rval (.int .u8 outB) (CTy.const_ strU8Ty).decay) [], _m, []) := by
      unfold stepExprPure
      simp only [evalPtrAdd, CTy.unqual, valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte]
      have hsz1 : sizeofTy prog.tags (.const_ strU8Ty) = 1 :=
        sizeofTy_scalar (sk := .int .u8) prog.tags rfl
      have hrp : readPlace prog.tags _m [] .rval tblB (Int64.ofInt (c.toNat : Int)) (.const_ strU8Ty) =
          some (.rval (.int .u8 outB) (CTy.const_ strU8Ty).decay) := by
        unfold readPlace; simp only [CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
          guard_true, hread2, bind, Option.bind]; rfl
      by_cases hc0 : c.toNat = 0
      · have h0i : ((0 : Nat) : Int) = 0 := rfl
        have hz : Int64.ofInt (0 : Int) = 0 := rfl
        have h0le : (0 : Int) ≤ (blk.size : Int) := by omega
        have hrp0 : readPlace prog.tags _m [] .rval tblB 0 (.const_ strU8Ty) =
            some (.rval (.int .u8 outB) (CTy.const_ strU8Ty).decay) := by
          simpa [hc0, h0i, hz] using hrp
        simp only [hc0, h0i]
        cases cfg.allowAddZeroAny <;> simp [hblk, h0le, guard_true, hrp0]
      · have hne : ((c.toNat : Int) == 0) = false := beq_false_of_ne (by omega)
        have h0to : (0 : Int64).toInt = 0 := rfl
        simp only [hblk, hsz1, h0to, bind, Option.bind]
        have h1 : (0 : Int) + (c.toNat : Int) * max 1 ((1 : Nat) : Int) = (c.toNat : Int) := by
          have hm : max (1 : Int) ((1 : Nat) : Int) = 1 := rfl
          rw [hm]; omega
        rw [h1]
        have hlo : (0 : Int) ≤ (c.toNat : Int) := by omega
        have hhi : (c.toNat : Int) ≤ (blk.size : Int) := by omega
        simp [hne, hlo, hhi, guard_true, hrp]
    refine WP.of_exprPure hstepIdx ?_
    pcm_steps

/-- Compositional PCM spec for `nghttp3_cpymem(dest, src, n)` parameterized by the `uint8_t` typedef. -/
def cpymemSpec (u8t : CTy) : PCMFnSpec where
  paramTys := [.ptr u8t, .ptr (.const_ u8t), sizeTy]
  retTy := .ptr u8t
  ghost := BlockId × Nat × BlockId × Nat × Frac × List MemByte
  pre := fun g args =>
    let (bd, oD, bs, oS, q, srcBytes) := g
    ⌜args = [.ptr bd (Int64.ofInt (oD : Int)), .ptr bs (Int64.ofInt (oS : Int)),
        .int .u64 (BitVec.ofNat 64 srcBytes.length)] ∧
      0 < srcBytes.length ∧
      oD + srcBytes.length < ptrDiffLimit ∧ oS + srcBytes.length < ptrDiffLimit⌝ ∗
    (pexists fun bmD => ⌜bmD.perm = .rw ∧ oD + srcBytes.length ≤ bmD.size⌝ ∗ BlockInfo bd bmD) ∗
    (pexists fun bmS => ⌜oS + srcBytes.length ≤ bmS.size⌝ ∗ BlockInfo bs bmS) ∗
    Uninit bd oD srcBytes.length ∗
    PointsToRaw bs oS q srcBytes
  post := fun g _ rv =>
    let (bd, oD, bs, oS, q, srcBytes) := g
    ⌜rv = .ptr bd (Int64.ofInt ((oD + srcBytes.length : Nat) : Int))⌝ ∗
    (pexists fun bmD => ⌜bmD.perm = .rw ∧ oD + srcBytes.length ≤ bmD.size⌝ ∗ BlockInfo bd bmD) ∗
    (pexists fun bmS => ⌜oS + srcBytes.length ≤ bmS.size⌝ ∗ BlockInfo bs bmS) ∗
    PointsToRaw bd oD Frac.full srcBytes ∗
    PointsToRaw bs oS q srcBytes

theorem cpymem_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfnMemcpy : prog.fns "memcpy" = none)
    (hprotoMemcpy : prog.fnProtos "memcpy" = some (.ptr .void, [.ptr .void, .ptr (.const_ .void), sizeTy], false))
    (hlookMemcpy : (prog.fnStatics "nghttp3_cpymem" ++ prog.globalEnv).lookup "memcpy" = none)
    (henumMemcpy : enumConst? prog.tags "memcpy" = none)
    (hextMemcpy : ∀ args m os out, ext "memcpy" args m os out ↔ Libc.ExtStep "memcpy" args m os out) :
    PCMBodyValid prog cfg ext n "nghttp3_cpymem"
      strTU_fn_nghttp3_cpymem (cpymemSpec strU8Ty) := by
  pcm_enter
  rcases _g with ⟨bd, oD, bs, oS, q, srcBytes⟩
  dsimp only [cpymemSpec] at _hSt hk
  obtain ⟨⟨hargs, hpos, hlimD, hlimS⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2 ha34; injection ha34 with ha3; injection ha3 with _ ha3'
  subst ha1 ha2; rw [ha3'] at _hSt
  have hlen64 : srcBytes.length < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  pcm_steps
  have hcoMC : coerceCallArgs _m (ngMemcpySpec sizeTy).paramTys (ngMemcpySpec sizeTy).variadic
      (([] ++ [(.ptr bd (Int64.ofInt (oD : Int)), (CTy.ptr strU8Ty).decay)] ++
        [(.ptr bs (Int64.ofInt (oS : Int)), (CTy.ptr (.const_ strU8Ty)).decay)]) ++
        [(.int .u64 (BitVec.ofNat 64 srcBytes.length), sizeTy.decay)]) =
      some [.ptr bd (Int64.ofInt (oD : Int)), .ptr bs (Int64.ofInt (oS : Int)),
            .int .u64 (BitVec.ofNat 64 srcBytes.length)] := by
    simp [ngMemcpySpec, coerceCallArgs, castVal, CTy.decay, CTy.unqual, CTy.isVoid, CTy.intKind?,
      IntKind.signed, ofIntCast]
    congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt hlen64]
  have hStPreMC := pcmConseqRight _hSt
    (C := (ngMemcpySpec sizeTy).pre (bd, oD, bs, oS, q, srcBytes)
      [.ptr bd (Int64.ofInt (oD : Int)), .ptr bs (Int64.ofInt (oS : Int)),
       .int .u64 (BitVec.ofNat 64 srcBytes.length)]) (by
    dsimp only [ngMemcpySpec]
    exact psep_pure_intro_left ⟨rfl, hpos, hlimD, hlimS⟩ (Entails.refl _))
  refine WP.call_args_pcm (S := ngMemcpySpec sizeTy) (bd, oD, bs, oS, q, srcBytes)
    (ngMemcpy_valid hfnMemcpy hextMemcpy n) rfl hcoMC hStPreMC trivial ?_
  intro rvMC m1 os1 hSt1Raw _
  dsimp only [ngMemcpySpec] at hSt1Raw
  obtain ⟨hrvMC, hSt1⟩ := (hSt1Raw.conseq (psep_assoc _ _ _).mp).elim_pure_left
  clear hSt1Raw; subst hrvMC
  obtain ⟨bmD, hSt1'⟩ := elim_exists_mid hSt1
  obtain ⟨⟨hrwD, hszD⟩, hSt1''⟩ := hSt1'.elim_pure_sep_right
  have hSt1RawB := hSt1''.conseq ((psep_comm _ _).mp.trans (psep_mono_right
    ((psep_assoc _ _ _).mp.trans ((psep_mono_right (psep_assoc _ _ _).mp).trans
      ((psep_left_comm _ _ _).mp.trans (psep_mono_right (psep_assoc _ _ _).mpr))))))
  obtain ⟨blkD, hblkD, hmetaD⟩ := live_block_of_raw_blockInfo hpos hSt1RawB
  have hleD : oD + srcBytes.length ≤ blkD.size := by
    have hEq : blkD.size = bmD.size := congrArg BlockMeta.size hmetaD
    omega
  have _hSt := hSt1; clear hSt1 hSt1' hSt1''
  pcm_steps
  refine wp_ptr_add_u8_off rfl rfl hblkD hlimD (Ringbuf.bv64_ofNat_toNat hlen64) hleD ?_
  pcm_steps

/-! ## 3. `nghttp3_rcbuf_new`, `nghttp3_rcbuf_new2`, `nghttp3_rcbuf_del` -/

def rcbufNewSpec (tags : TypeEnv) (memPred : BlockId → Nat → PProp) : PCMFnSpec where
  paramTys := [.ptr (.ptr rcbufTy), sizeTy, .ptr (.const_ ngMemTy)]
  retTy := .int .i32
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat
  pre := fun g args =>
    let (ptrB, ptrO, szBV, memB, memO) := g
    ⌜args = [.ptr ptrB (Int64.ofInt (ptrO : Int)), .int .u64 szBV,
        .ptr memB (Int64.ofInt (memO : Int))] ∧
      32 + szBV.toNat < 2 ^ 64 ∧ ptrO + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags ptrB ptrO (.ptr rcbufTy) ∗
    memPred memB memO
  post := fun g _ rv =>
    let (ptrB, ptrO, szBV, memB, memO) := g
    memPred memB memO ∗
    por (⌜rv = .int .i32 (-901#32)⌝ ∗ PointsToAny tags ptrB ptrO (.ptr rcbufTy))
        (pexists fun blkB => pexists fun bmBlk =>
          ⌜rv = .int .i32 0#32 ∧ bmBlk.perm = .rw ∧ bmBlk.size = 32 + szBV.toNat ∧
            bmBlk.kind = .heap ∧ bmBlk.baseAddr.toNat % 16 = 0 ∧ 32 + szBV.toNat < ptrDiffLimit⌝ ∗
          PointsToRW tags ptrB ptrO (.ptr rcbufTy) (.ptr blkB 0) ∗
          Dealloc blkB (32 + szBV.toNat) .heap ∗ BlockInfo blkB bmBlk ∗
          RcbufFields tags blkB 0 (.ptr memB (Int64.ofInt (memO : Int))) (.ptr blkB 32) szBV 1#32 ∗
          Uninit blkB 28 4 ∗ Uninit blkB 32 szBV.toNat)

set_option maxHeartbeats 800000 in
theorem rcbuf_new_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {memPred : BlockId → Nat → PProp}
    (L : RcbufLayout prog.tags)
    (hMalValid : PCMFnValid prog cfg ext n "nghttp3_mem_malloc" (ngMemMallocSpec memPred sizeTy))
    (hprotoMal : prog.fnProtos "nghttp3_mem_malloc" = some (.ptr .void, [.ptr (.const_ ngMemTy), sizeTy], false))
    (hlookMal : (prog.fnStatics "nghttp3_rcbuf_new" ++ prog.globalEnv).lookup "nghttp3_mem_malloc" = none)
    (henumMal : enumConst? prog.tags "nghttp3_mem_malloc" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_rcbuf_new"
      rcbufTU_fn_nghttp3_rcbuf_new (rcbufNewSpec prog.tags memPred) := by
  pcm_enter
  rcases _g with ⟨ptrB, ptrO, szBV, memB, memO⟩
  dsimp only [rcbufNewSpec] at _hSt hk
  obtain ⟨⟨hargs, hnoOv, hlimPtr⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2 ha34; injection ha2 with _ ha2'; injection ha34 with ha3
  subst ha1 ha3; rw [ha2'] at _hSt
  have hszT := L.szTy; have hflM := L.memTy; have hflB := L.baseTy; have hflL := L.lenTy; have hflR := L.refTy
  have htotBV : BitVec.ofNat 64 32 + szBV = BitVec.ofNat 64 (32 + szBV.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, Ringbuf.bv64_ofNat_toNat (by decide), Ringbuf.bv64_ofNat_toNat hnoOv, Nat.mod_eq_of_lt hnoOv]
  -- Step `uint8_t *p; p = nghttp3_mem_malloc(mem, sizeof(nghttp3_rcbuf) + size);`
  pcm_steps
  rw [hszT]
  pcm_steps
  have hStPreMal' := pcmConseqRight2 _hSt
    (D := (ngMemMallocSpec memPred sizeTy).pre (memB, memO, BitVec.ofNat 64 (32 + szBV.toNat))
      [.ptr memB (Int64.ofInt (memO : Int)), .int .u64 (BitVec.ofNat 64 (32 + szBV.toNat))])
    (E := PointsToAny prog.tags ptrB ptrO (.ptr rcbufTy)) (by
      dsimp only [ngMemMallocSpec]
      exact (psep_comm _ _).mp.trans (psep_mono_left (psep_pure_intro_left rfl (Entails.refl _))))
  refine WP.call_args_pcm (S := ngMemMallocSpec memPred sizeTy)
    (memB, memO, BitVec.ofNat 64 (32 + szBV.toNat)) hMalValid rfl ?_ hStPreMal' trivial ?_
  · simp [ngMemMallocSpec, coerceCallArgs, castVal, CTy.decay, CTy.unqual, CTy.isVoid, CTy.intKind?,
      IntKind.usualArith, IntKind.promote, IntKind.rank, IntKind.signed, IntKind.bits, ofIntCast]
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    omega
  intro rvM m1 os1 hSt1Raw _
  dsimp only [ngMemMallocSpec] at hSt1Raw
  rw [Ringbuf.bv64_ofNat_toNat hnoOv] at hSt1Raw
  rcases elim_or_mid hSt1Raw with hOOM | hOk
  · -- OOM branch: `p == NULL` → `return -901;`
    obtain ⟨hrvN, _hSt⟩ := elim_pure_right hOOM
    subst hrvN; clear hSt1Raw hOOM
    pcm_steps
    · refine (show _ ⊢ memPred memB memO ∗ PointsToAny prog.tags ptrB ptrO (.ptr rcbufTy) by pcm_cancel).trans ?_
      exact psep_mono_right ((psep_pure_intro_left rfl (Entails.refl _)).trans por_inl)
    · contradiction
  · -- Success branch: `p = .ptr blkB 0`, split `Uninit blkB 0 (32 + szBV.toNat)` into header + pad + payload
    obtain ⟨blkB, hOk1⟩ := elim_exists_right hOk
    obtain ⟨bmBlk, hOk2⟩ := elim_exists_right hOk1
    obtain ⟨⟨hrvP, hbrw, hbsz, hbk, hba, hszL⟩, hSt2⟩ := hOk2.elim_pure_sep_right
    subst hrvP; clear hSt1Raw hOk hOk1 hOk2
    -- Split `Uninit blkB 0 (32 + szBV.toNat)` into 4 header slots (8,8,8,4) + 4B tail pad + `szBV.toNat` payload
    have hsplit : BlockInfo blkB bmBlk ∗ Uninit blkB 0 (32 + szBV.toNat) ⊢
        BlockInfo blkB bmBlk ∗
        PointsToAny prog.tags blkB 0 (.ptr (.const_ ngMemTy)) ∗
        PointsToAny prog.tags blkB 8 (.ptr u8sTy) ∗
        PointsToAny prog.tags blkB 16 sizeTy ∗
        PointsToAny prog.tags blkB 24 i32sTy ∗
        Uninit blkB 28 4 ∗ Uninit blkB 32 szBV.toNat := by
      have hU32 : Uninit blkB 0 (32 + szBV.toNat) ⊢
          Uninit blkB 0 8 ∗ Uninit blkB 8 8 ∗ Uninit blkB 16 8 ∗ Uninit blkB 24 4 ∗
          Uninit blkB 28 4 ∗ Uninit blkB 32 szBV.toNat := by
        refine (uninit_split (b := blkB) (o := 0) (k := 32) (n := 32 + szBV.toNat) (by omega)).trans ?_
        rw [show 32 + szBV.toNat - 32 = szBV.toNat by omega]
        have h0_8 : Uninit blkB 0 32 ⊢ Uninit blkB 0 8 ∗ Uninit blkB 8 24 :=
          uninit_split (b := blkB) (o := 0) (k := 8) (n := 32) (by decide)
        have h8_8 : Uninit blkB 8 24 ⊢ Uninit blkB 8 8 ∗ Uninit blkB 16 16 :=
          uninit_split (b := blkB) (o := 8) (k := 8) (n := 24) (by decide)
        have h16_8 : Uninit blkB 16 16 ⊢ Uninit blkB 16 8 ∗ Uninit blkB 24 8 :=
          uninit_split (b := blkB) (o := 16) (k := 8) (n := 16) (by decide)
        have h24_4 : Uninit blkB 24 8 ⊢ Uninit blkB 24 4 ∗ Uninit blkB 28 4 :=
          uninit_split (b := blkB) (o := 24) (k := 4) (n := 8) (by decide)
        have h32s : Uninit blkB 0 32 ⊢ Uninit blkB 0 8 ∗ Uninit blkB 8 8 ∗ Uninit blkB 16 8 ∗ Uninit blkB 24 4 ∗ Uninit blkB 28 4 :=
          h0_8.trans (psep_mono_right (h8_8.trans (psep_mono_right (h16_8.trans (psep_mono_right h24_4)))))
        exact (psep_mono_left h32s).trans (by pcm_cancel)
      have hal8 : ∀ k, (bmBlk.baseAddr.toNat + 8 * k) % 8 = 0 := fun k => by omega
      have hal4 : (bmBlk.baseAddr.toNat + 24) % 4 = 0 := by omega
      have hM : BlockInfo blkB bmBlk ∗ Uninit blkB 0 8 ⊢ PointsToAny prog.tags blkB 0 (.ptr (.const_ ngMemTy)) := by
        simpa [sizeofTy, sizeofAux] using pointsToAny_of_blockInfo_uninit (tags := prog.tags) (b := blkB) (o := 0) (ty := .ptr (.const_ ngMemTy)) hbrw
          (by simpa [alignofTy, alignofAux] using hal8 0) (by simp [sizeofTy]; omega)
      have hB : BlockInfo blkB bmBlk ∗ Uninit blkB 8 8 ⊢ PointsToAny prog.tags blkB 8 (.ptr u8sTy) := by
        simpa [sizeofTy, sizeofAux] using pointsToAny_of_blockInfo_uninit (tags := prog.tags) (b := blkB) (o := 8) (ty := .ptr u8sTy) hbrw
          (by simpa [alignofTy, alignofAux] using hal8 1) (by simp [sizeofTy]; omega)
      have hL : BlockInfo blkB bmBlk ∗ Uninit blkB 16 8 ⊢ PointsToAny prog.tags blkB 16 sizeTy := by
        simpa [sizeofTy, IntKind.bytes, IntKind.bits] using pointsToAny_of_blockInfo_uninit (tags := prog.tags) (b := blkB) (o := 16) (ty := sizeTy) hbrw
          (by simpa [alignofTy, alignofAux, IntKind.align, IntKind.bytes, IntKind.bits] using hal8 2) (by simp [sizeofTy, IntKind.bytes, IntKind.bits]; omega)
      have hR : BlockInfo blkB bmBlk ∗ Uninit blkB 24 4 ⊢ PointsToAny prog.tags blkB 24 i32sTy := by
        simpa [sizeofTy, IntKind.bytes, IntKind.bits] using pointsToAny_of_blockInfo_uninit (tags := prog.tags) (b := blkB) (o := 24) (ty := i32sTy) hbrw
          (by simpa [alignofTy, alignofAux, IntKind.align, IntKind.bytes, IntKind.bits] using hal4) (by simp [sizeofTy, IntKind.bytes, IntKind.bits]; omega)
      have hdup : BlockInfo blkB bmBlk ⊢
          BlockInfo blkB bmBlk ∗ BlockInfo blkB bmBlk ∗ BlockInfo blkB bmBlk ∗ BlockInfo blkB bmBlk ∗ BlockInfo blkB bmBlk := by
        have d := duplicable_dup (BlockInfo blkB bmBlk)
        exact d.trans (psep_mono_right (d.trans (psep_mono_right (d.trans (psep_mono_right d)))))
      refine (psep_mono hdup hU32).trans ?_
      refine (show _ ⊢ BlockInfo blkB bmBlk ∗
          (BlockInfo blkB bmBlk ∗ Uninit blkB 0 8) ∗
          (BlockInfo blkB bmBlk ∗ Uninit blkB 8 8) ∗
          (BlockInfo blkB bmBlk ∗ Uninit blkB 16 8) ∗
          (BlockInfo blkB bmBlk ∗ Uninit blkB 24 4) ∗
          Uninit blkB 28 4 ∗ Uninit blkB 32 szBV.toNat by pcm_cancel).trans ?_
      exact psep_mono_right (psep_mono hM (psep_mono hB (psep_mono hL (psep_mono_left hR))))
    have _hSt := hSt2.conseq ((psep_comm _ _).mp.trans ((psep_assoc _ _ _).mp.trans
      (psep_mono_right (psep_mono_left hsplit))))
    have h0lim : (0 : Nat) < ptrDiffLimit := by rw [ptrDiffLimit_val]; decide
    pcm_steps
    · contradiction
    -- Step `*rcbuf_ptr = (void *)p; (*rcbuf_ptr)->mem = mem; (*rcbuf_ptr)->base = p + sizeof(nghttp3_rcbuf); ...`
    pcm_steps
    rw [hszT]
    obtain ⟨blkBlk, hblkBlk, hszBlk, _⟩ := live_of_dealloc_pos3 _hSt
    have hle32 : 0 + 32 ≤ blkBlk.size := by omega
    refine wp_ptr_add_u8_off rfl rfl hblkBlk (by change 0 + 32 < ptrDiffLimit; omega) rfl hle32 ?_
    pcm_steps
    unfold RcbufFields
    refine (show _ ⊢ memPred memB memO ∗
        (PointsToRW prog.tags ptrB ptrO (.ptr rcbufTy) (.ptr blkB 0) ∗
         Dealloc blkB (32 + szBV.toNat) .heap ∗ BlockInfo blkB bmBlk ∗
         (PointsToRW prog.tags blkB (0 + 0) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
          PointsToRW prog.tags blkB (0 + 8) (.ptr u8sTy) (.ptr blkB 32) ∗
          PointsToRW prog.tags blkB (0 + 16) sizeTy (.int .u64 szBV) ∗
          PointsToRW prog.tags blkB (0 + 24) i32sTy (.int .i32 1#32)) ∗
         Uninit blkB 28 4 ∗ Uninit blkB 32 szBV.toNat) by pcm_cancel).trans ?_
    refine psep_mono_right ?_
    refine Entails.trans ?_ por_inr
    refine pexists_intro blkB (pexists_intro bmBlk ?_)
    exact psep_pure_intro_left ⟨rfl, hbrw, hbsz, hbk, hba, hszL⟩ (Entails.refl _)

def rcbufDelSpec (tags : TypeEnv) (memPred : BlockId → Nat → PProp) : PCMFnSpec where
  paramTys := [.ptr rcbufTy]
  retTy := .void
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    let (blkB, sz, memB, memO) := g
    ⌜args = [.ptr blkB 0] ∧ 8 ≤ sz⌝ ∗
    Dealloc blkB sz .heap ∗
    PointsToRW tags blkB 0 (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
    Uninit blkB 8 (sz - 8) ∗
    memPred memB memO
  post := fun g _ rv =>
    let (_, _, memB, memO) := g
    ⌜rv = .void⌝ ∗ memPred memB memO

theorem rcbuf_del_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {memPred : BlockId → Nat → PProp}
    (L : RcbufLayout prog.tags)
    (hFreeValid : PCMFnValid prog cfg ext n "nghttp3_mem_free" (ngMemFreeSpec memPred))
    (hprotoFree : prog.fnProtos "nghttp3_mem_free" = some (.void, [.ptr (.const_ ngMemTy), .ptr .void], false))
    (hlookFree : (prog.fnStatics "nghttp3_rcbuf_del" ++ prog.globalEnv).lookup "nghttp3_mem_free" = none)
    (henumFree : enumConst? prog.tags "nghttp3_mem_free" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_rcbuf_del"
      rcbufTU_fn_nghttp3_rcbuf_del (rcbufDelSpec prog.tags memPred) := by
  pcm_enter
  rcases _g with ⟨blkB, sz, memB, memO⟩
  dsimp only [rcbufDelSpec] at _hSt hk
  obtain ⟨⟨hargs, hsz8⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1; subst ha1
  have hflM := L.memTy
  have h0lim : (0 : Nat) < ptrDiffLimit := by rw [ptrDiffLimit_val]; decide
  pcm_steps
  have hcoFree : coerceCallArgs _m (ngMemFreeSpec memPred).paramTys false
      (([] ++ [(.ptr memB (Int64.ofInt (memO : Int)), (CTy.ptr (.const_ ngMemTy)).decay)]) ++
        [(.ptr blkB 0, (CTy.ptr rcbufTy).decay)]) =
      some [.ptr memB (Int64.ofInt (memO : Int)), .ptr blkB 0] := by
    simp [ngMemFreeSpec, coerceCallArgs, castVal, CTy.decay, CTy.unqual, CTy.isVoid, CTy.intKind?]
  have hJoinU : PointsToRW prog.tags blkB 0 (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
      Uninit blkB 8 (sz - 8) ⊢ (pexists fun bm => BlockInfo blkB bm) ∗ Uninit blkB 0 sz := by
    have hszP : sizeofTy prog.tags (.ptr (.const_ ngMemTy)) = 8 := by simp [sizeofTy]
    have h1 : PointsToRW prog.tags blkB 0 (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ⊢
        (pexists fun bm => BlockInfo blkB bm) ∗ Uninit blkB 0 8 := by
      simpa [hszP] using pointsToRW_to_meta_uninit (tags := prog.tags) (b := blkB) (o := 0)
        (ty := .ptr (.const_ ngMemTy)) (v := .ptr memB (Int64.ofInt (memO : Int)))
    have hEq : 8 + (sz - 8) = sz := by omega
    refine (psep_mono_left h1).trans ((psep_assoc _ _ _).mp.trans (psep_mono_right ?_))
    simpa [hEq] using uninit_join (b := blkB) (o := 0) (k := 8) (n := sz - 8)
  have _hSt := (_hSt.conseq ((show _ ⊢ (PointsToRW prog.tags blkB 0 (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
      Uninit blkB 8 (sz - 8)) ∗ (StackSlot prog.tags _b (.ptr rcbufTy) (.ptr blkB 0) ∗ Dealloc blkB sz .heap ∗ memPred memB memO) by pcm_cancel).trans ((psep_mono_left hJoinU).trans (psep_assoc _ _ _).mp))).drop_left
  have hStPreFree := _hSt.conseq (by
    show Uninit blkB 0 sz ∗ StackSlot prog.tags _b (.ptr rcbufTy) (.ptr blkB 0) ∗ Dealloc blkB sz .heap ∗ memPred memB memO ⊢
      (ngMemFreeSpec memPred).pre (memB, memO, .ptr blkB 0, blkB, sz)
          [.ptr memB (Int64.ofInt (memO : Int)), .ptr blkB 0] ∗
        StackSlot prog.tags _b (.ptr rcbufTy) (.ptr blkB 0)
    dsimp only [ngMemFreeSpec]
    refine (show _ ⊢ (memPred memB memO ∗ Dealloc blkB sz .heap ∗ Uninit blkB 0 sz) ∗
        StackSlot prog.tags _b (.ptr rcbufTy) (.ptr blkB 0) by pcm_cancel).trans ?_
    refine psep_mono_left (psep_pure_intro_left rfl (psep_mono_right ?_))
    exact (psep_pure_intro_left rfl (Entails.refl _)).trans por_inr)
  refine WP.call_args_pcm (S := ngMemFreeSpec memPred)
    (memB, memO, .ptr blkB 0, blkB, sz) hFreeValid rfl hcoFree hStPreFree trivial ?_
  intro rvF m1 os1 hSt1Raw _
  dsimp only [ngMemFreeSpec] at hSt1Raw
  obtain ⟨hrvF, _hSt⟩ := (hSt1Raw.conseq (psep_assoc _ _ _).mp).elim_pure_left
  clear hSt1Raw; subst hrvF
  pcm_steps

/-! ## 4. `nghttp3_rcbuf_new2` (PCM Spec & Proof) -/

def rcbufNew2Spec (tags : TypeEnv) (memPred : BlockId → Nat → PProp) : PCMFnSpec where
  paramTys := [.ptr (.ptr rcbufTy), .ptr (.const_ u8sTy), sizeTy, .ptr (.const_ ngMemTy)]
  retTy := .int .i32
  ghost := BlockId × Nat × Val × BlockId × Nat × BlockMeta × Frac × List MemByte × BitVec 64 × BlockId × Nat
  pre := fun g args =>
    let (ptrB, ptrO, srcV, srcB, srcO, bmS, q, srcBytes, srclen, memB, memO) := g
    ⌜args = [.ptr ptrB (Int64.ofInt (ptrO : Int)), srcV, .int .u64 srclen,
        .ptr memB (Int64.ofInt (memO : Int))] ∧
      srclen.toNat = srcBytes.length ∧
      32 + srclen.toNat + 1 < 2 ^ 64 ∧ ptrO + 8 < ptrDiffLimit ∧
      (0 < srclen.toNat → srcV = .ptr srcB (Int64.ofInt (srcO : Int)) ∧
        srcO + srcBytes.length ≤ bmS.size ∧ srcO + srcBytes.length < ptrDiffLimit)⌝ ∗
    PointsToAny tags ptrB ptrO (.ptr rcbufTy) ∗
    memPred memB memO ∗
    (if 0 < srclen.toNat then BlockInfo srcB bmS ∗ PointsToRaw srcB srcO q srcBytes else pemp)
  post := fun g _ rv =>
    let (ptrB, ptrO, _, srcB, srcO, bmS, q, srcBytes, srclen, memB, memO) := g
    memPred memB memO ∗
    (if 0 < srclen.toNat then BlockInfo srcB bmS ∗ PointsToRaw srcB srcO q srcBytes else pemp) ∗
    por (⌜rv = .int .i32 (-901#32)⌝ ∗ PointsToAny tags ptrB ptrO (.ptr rcbufTy))
        (pexists fun blkB => pexists fun bmBlk =>
          ⌜rv = .int .i32 0#32 ∧ bmBlk.perm = .rw ∧ bmBlk.size = 32 + (srclen.toNat + 1) ∧
            bmBlk.kind = .heap ∧ bmBlk.baseAddr.toNat % 16 = 0 ∧ 32 + (srclen.toNat + 1) < ptrDiffLimit⌝ ∗
          PointsToRW tags ptrB ptrO (.ptr rcbufTy) (.ptr blkB 0) ∗
          Dealloc blkB (32 + (srclen.toNat + 1)) .heap ∗ BlockInfo blkB bmBlk ∗
          RcbufFields tags blkB 0 (.ptr memB (Int64.ofInt (memO : Int))) (.ptr blkB 32) srclen 1#32 ∗
          Uninit blkB 28 4 ∗
          PointsToRaw blkB 32 Frac.full (srcBytes ++ [.byte 0]))

set_option maxHeartbeats 1200000 in
theorem rcbuf_new2_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {memPred : BlockId → Nat → PProp}
    (L : RcbufLayout prog.tags)
    (hNewValid : PCMFnValid prog cfg ext n "nghttp3_rcbuf_new" (rcbufNewSpec prog.tags memPred))
    (hprotoNew : prog.fnProtos "nghttp3_rcbuf_new" = some (.int .i32, [.ptr (.ptr rcbufTy), sizeTy, .ptr (.const_ ngMemTy)], false))
    (hCpyValid : PCMFnValid prog cfg ext n "nghttp3_cpymem" (cpymemSpec strU8Ty))
    (hprotoCpy : prog.fnProtos "nghttp3_cpymem" = some (.ptr strU8Ty, [.ptr strU8Ty, .ptr (.const_ strU8Ty), sizeTy], false))
    (hlookNew : (prog.fnStatics "nghttp3_rcbuf_new2" ++ prog.globalEnv).lookup "nghttp3_rcbuf_new" = none)
    (hlookCpy : (prog.fnStatics "nghttp3_rcbuf_new2" ++ prog.globalEnv).lookup "nghttp3_cpymem" = none)
    (henumNew : enumConst? prog.tags "nghttp3_rcbuf_new" = none)
    (henumCpy : enumConst? prog.tags "nghttp3_cpymem" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_rcbuf_new2"
      rcbufTU_fn_nghttp3_rcbuf_new2 (rcbufNew2Spec prog.tags memPred) := by
  pcm_enter
  rcases _g with ⟨ptrB, ptrO, srcV, srcB, srcO, bmS, q, srcBytes, srclen, memB, memO⟩
  dsimp only [rcbufNew2Spec] at _hSt hk
  have hStInit := _hSt; clear _hSt
  obtain ⟨⟨hargs, hslen, hnoOv, hlimPtr, hsrcInfo⟩, _hSt⟩ := hStInit.elim_pure_sep_right
  clear hStInit
  injection hargs with ha1 ha23; injection ha23 with ha2 ha34; injection ha34 with ha3 ha45
  injection ha3 with _ ha3'; injection ha45 with ha4
  subst ha1 ha2 ha4; rw [ha3'] at _hSt
  have hflB := L.baseTy; have hflL := L.lenTy
  -- Step `int rv; uint8_t *p; rv = nghttp3_rcbuf_new(rcbuf_ptr, srclen + 1, mem);`
  pcm_steps
  have hStPreNew' := pcmConseqRight2 (_hSt.conseq (psep_assoc _ _ _).mpr)
    (D := (rcbufNewSpec prog.tags memPred).pre (ptrB, ptrO, BitVec.ofNat 64 (srclen.toNat + 1), memB, memO)
      [.ptr ptrB (Int64.ofInt (ptrO : Int)), .int .u64 (BitVec.ofNat 64 (srclen.toNat + 1)),
       .ptr memB (Int64.ofInt (memO : Int))])
    (E := if 0 < srclen.toNat then BlockInfo srcB bmS ∗ PointsToRaw srcB srcO q srcBytes else pemp) (by
      show PointsToAny prog.tags ptrB ptrO (.ptr rcbufTy) ∗ memPred memB memO ∗
          (if 0 < srclen.toNat then BlockInfo srcB bmS ∗ PointsToRaw srcB srcO q srcBytes else pemp) ⊢
        (⌜[Val.ptr ptrB (Int64.ofInt (ptrO : Int)), .int .u64 (BitVec.ofNat 64 (srclen.toNat + 1)),
            .ptr memB (Int64.ofInt (memO : Int))] =
           [Val.ptr ptrB (Int64.ofInt (ptrO : Int)), .int .u64 (BitVec.ofNat 64 (srclen.toNat + 1)),
            .ptr memB (Int64.ofInt (memO : Int))] ∧
          32 + (BitVec.ofNat 64 (srclen.toNat + 1)).toNat < 2 ^ 64 ∧ ptrO + 8 < ptrDiffLimit⌝ ∗
         PointsToAny prog.tags ptrB ptrO (.ptr rcbufTy) ∗ memPred memB memO) ∗
        (if 0 < srclen.toNat then BlockInfo srcB bmS ∗ PointsToRaw srcB srcO q srcBytes else pemp)
      refine (psep_assoc _ _ _).mpr.trans (psep_mono_left (psep_pure_intro_left ⟨rfl, ?_, hlimPtr⟩ (Entails.refl _)))
      rw [Ringbuf.bv64_ofNat_toNat (by omega)]; omega)
  refine WP.call_args_pcm (S := rcbufNewSpec prog.tags memPred)
    (ptrB, ptrO, BitVec.ofNat 64 (srclen.toNat + 1), memB, memO) hNewValid rfl ?_ hStPreNew' trivial ?_
  · simp [rcbufNewSpec, coerceCallArgs, castVal, CTy.decay, CTy.unqual, CTy.isVoid, CTy.intKind?,
      IntKind.usualArith, IntKind.promote, IntKind.rank, IntKind.signed, IntKind.bits, ofIntCast]
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    omega
  intro rvN m1 os1 hSt1Raw _
  dsimp only [rcbufNewSpec] at hSt1Raw
  rw [Ringbuf.bv64_ofNat_toNat (by omega)] at hSt1Raw
  rcases elim_or_mid hSt1Raw with hFail | hSucc
  · -- OOM branch: `rv == -901 != 0` → `return rv;`
    obtain ⟨hrvF, _hSt⟩ := hFail.elim_pure_sep_right
    subst hrvF; clear hSt1Raw hFail
    pcm_steps
    refine (show _ ⊢ memPred memB memO ∗
        (if 0 < srclen.toNat then BlockInfo srcB bmS ∗ PointsToRaw srcB srcO q srcBytes else pemp) ∗
        PointsToAny prog.tags ptrB ptrO (.ptr rcbufTy) by pcm_cancel).trans ?_
    exact psep_mono_right (psep_mono_right ((psep_pure_intro_left trivial (Entails.refl _)).trans por_inl))
  · -- Success branch: `rv == 0`, set `len = srclen`, copy if `srclen != 0`, write `'\0'`
    obtain ⟨blkB, hS1⟩ := elim_exists_right hSucc
    obtain ⟨bmBlk, hS2⟩ := elim_exists_right hS1
    obtain ⟨⟨hrv0, hbrw, hbsz, hbk, hba, hszL⟩, hSt2⟩ := hS2.elim_pure_sep_right
    subst hrv0; clear hSt1Raw hSucc hS1 hS2
    unfold RcbufFields at hSt2
    have _hSt := hSt2; clear hSt2
    have h0lim : (0 : Nat) < ptrDiffLimit := by rw [ptrDiffLimit_val]; decide
    pcm_steps
    · -- Branch 1 (`_hbr : ¬srclen = 0#64`): call `nghttp3_cpymem`, write NUL at `32 + srclen`
      have hpos : 0 < srclen.toNat :=
        Nat.pos_of_ne_zero fun h0 => _hbr (BitVec.eq_of_toNat_eq (h0.trans rfl))
      obtain ⟨hsrcEq, hszS, hlimS⟩ := hsrcInfo hpos
      subst hsrcEq
      simp only [hpos, ↓reduceIte] at _hSt hk
      have hSplitP : BlockInfo blkB bmBlk ∗ Uninit blkB 32 (srclen.toNat + 1) ⊢
          BlockInfo blkB bmBlk ∗
          (pexists fun bmD => ⌜bmD.perm = .rw ∧ 32 + srcBytes.length ≤ bmD.size⌝ ∗ BlockInfo blkB bmD) ∗
          Uninit blkB 32 srcBytes.length ∗
          PointsToAny prog.tags blkB (32 + srcBytes.length) u8sTy := by
        have hU : Uninit blkB 32 (srclen.toNat + 1) ⊢ Uninit blkB 32 srcBytes.length ∗ Uninit blkB (32 + srcBytes.length) 1 := by
          rw [hslen]
          have h1 := uninit_split (b := blkB) (o := 32) (k := srcBytes.length) (n := srcBytes.length + 1) (by omega)
          simpa [Nat.add_sub_cancel_left] using h1
        have hD : BlockInfo blkB bmBlk ⊢ pexists fun bmD => ⌜bmD.perm = .rw ∧ 32 + srcBytes.length ≤ bmD.size⌝ ∗ BlockInfo blkB bmD :=
          pexists_intro bmBlk (psep_pure_intro_left ⟨hbrw, by omega⟩ (Entails.refl _))
        have hNul : BlockInfo blkB bmBlk ∗ Uninit blkB (32 + srcBytes.length) 1 ⊢
            PointsToAny prog.tags blkB (32 + srcBytes.length) u8sTy := by
          simpa [sizeofTy, IntKind.bytes, IntKind.bits] using
            pointsToAny_of_blockInfo_uninit (tags := prog.tags) (b := blkB) (o := 32 + srcBytes.length) (ty := u8sTy) hbrw
              (by simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits, Nat.mod_one])
              (by simp [sizeofTy, IntKind.bytes, IntKind.bits]; omega)
        have hdup : BlockInfo blkB bmBlk ⊢ BlockInfo blkB bmBlk ∗ BlockInfo blkB bmBlk ∗ BlockInfo blkB bmBlk :=
          (duplicable_dup _).trans (psep_mono_right (duplicable_dup _))
        refine (psep_mono hdup hU).trans ?_
        refine (show _ ⊢ BlockInfo blkB bmBlk ∗ BlockInfo blkB bmBlk ∗
            Uninit blkB 32 srcBytes.length ∗ (BlockInfo blkB bmBlk ∗ Uninit blkB (32 + srcBytes.length) 1) by pcm_cancel).trans ?_
        exact psep_mono_right (psep_mono hD (psep_mono_right hNul))
      have hBS : BlockInfo srcB bmS ⊢ BlockInfo srcB bmS ∗
          (pexists fun bm => ⌜srcO + srcBytes.length ≤ bm.size⌝ ∗ BlockInfo srcB bm) :=
        (duplicable_dup _).trans (psep_mono_right (pexists_intro bmS (psep_pure_intro_left hszS (Entails.refl _))))
      have hlenEqBV : srclen = BitVec.ofNat 64 srcBytes.length := by
        apply BitVec.eq_of_toNat_eq; rw [Ringbuf.bv64_ofNat_toNat (by omega)]; exact hslen
      have hcoCpy : coerceCallArgs _mW (cpymemSpec strU8Ty).paramTys false
          (([] ++ [(.ptr blkB 32, (CTy.ptr u8sTy).decay)] ++
            [(.ptr srcB (Int64.ofInt (srcO : Int)), (CTy.ptr (.const_ u8sTy)).decay)]) ++
            [(.int .u64 srclen, sizeTy.decay)]) =
          some [.ptr blkB (Int64.ofInt (32 : Int)), .ptr srcB (Int64.ofInt (srcO : Int)),
                .int .u64 (BitVec.ofNat 64 srcBytes.length)] := by
        rw [hlenEqBV]
        simp [cpymemSpec, coerceCallArgs, castVal, CTy.decay, CTy.unqual, CTy.isVoid, CTy.intKind?,
          IntKind.signed, ofIntCast]
        congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ofNat, IntKind.bits]
      have hStPreCpy := pcm_extract_cpy _hSt (by
        show (BlockInfo blkB bmBlk ∗ Uninit blkB 32 (srclen.toNat + 1)) ∗
            (BlockInfo srcB bmS ∗ PointsToRaw srcB srcO q srcBytes) ⊢
          (cpymemSpec strU8Ty).pre (blkB, 32, srcB, srcO, q, srcBytes)
              [.ptr blkB (Int64.ofInt (32 : Int)), .ptr srcB (Int64.ofInt (srcO : Int)),
               .int .u64 (BitVec.ofNat 64 srcBytes.length)] ∗
          (BlockInfo blkB bmBlk ∗ BlockInfo srcB bmS ∗ PointsToAny prog.tags blkB (32 + srcBytes.length) u8sTy)
        dsimp only [cpymemSpec]
        refine (psep_mono hSplitP (psep_mono_left hBS)).trans ?_
        refine (show _ ⊢ ((pexists fun bmD => ⌜bmD.perm = .rw ∧ 32 + srcBytes.length ≤ bmD.size⌝ ∗ BlockInfo blkB bmD) ∗
            (pexists fun bm => ⌜srcO + srcBytes.length ≤ bm.size⌝ ∗ BlockInfo srcB bm) ∗
            Uninit blkB 32 srcBytes.length ∗ PointsToRaw srcB srcO q srcBytes) ∗
            (BlockInfo blkB bmBlk ∗ BlockInfo srcB bmS ∗ PointsToAny prog.tags blkB (32 + srcBytes.length) u8sTy) by pcm_cancel).trans ?_
        exact psep_mono_left (psep_pure_intro_left ⟨rfl, by omega, by omega, hlimS⟩ (Entails.refl _)))
      refine WP.call_args_pcm (S := cpymemSpec strU8Ty) (blkB, 32, srcB, srcO, q, srcBytes)
        hCpyValid rfl hcoCpy hStPreCpy trivial ?_
      intro rvC m2 os2 hSt2Raw _
      dsimp only [cpymemSpec] at hSt2Raw
      obtain ⟨hrvC, hSt2⟩ := (hSt2Raw.conseq (psep_assoc _ _ _).mp).elim_pure_left
      clear hSt2Raw; subst hrvC
      have _hSt := ((hSt2.conseq (psep_assoc _ _ _).mp).drop_left.conseq (psep_assoc _ _ _).mp).drop_left
      pcm_steps
      -- Combine `BlockInfo blkB bmBlk ∗ PointsToRaw blkB 32 full srcBytes ∗ PointsToRW blkB (32 + srcBytes.length) u8sTy 0`
      have hJoinB : BlockInfo blkB bmBlk ∗ PointsToRaw blkB 32 Frac.full srcBytes ∗
          PointsToRW prog.tags blkB (32 + srcBytes.length) u8sTy (.int .u8 0#8) ⊢
          BlockInfo blkB bmBlk ∗ PointsToRaw blkB 32 Frac.full (srcBytes ++ [.byte 0]) := by
        refine (show _ ⊢ (BlockInfo blkB bmBlk ∗ PointsToRW prog.tags blkB (32 + srcBytes.length) u8sTy (.int .u8 0#8)) ∗
            PointsToRaw blkB 32 Frac.full srcBytes by pcm_cancel).trans ?_
        refine (psep_mono_left blockInfo_pointsToRW_u8_to_raw).trans ?_
        refine (show _ ⊢ BlockInfo blkB bmBlk ∗ (PointsToRaw blkB 32 Frac.full srcBytes ∗
            PointsToRaw blkB (32 + srcBytes.length) Frac.full [.byte (UInt8.ofBitVec 0#8)]) by pcm_cancel).trans ?_
        exact psep_mono_right (PointsToRaw_append blkB 32 Frac.full srcBytes [.byte 0]).mpr
      unfold RcbufFields
      refine (show _ ⊢ (BlockInfo blkB bmBlk ∗ PointsToRaw blkB 32 Frac.full srcBytes ∗
          PointsToRW prog.tags blkB (32 + srcBytes.length) u8sTy (.int .u8 0#8)) ∗
          (PointsToRaw srcB srcO q srcBytes ∗ BlockInfo srcB bmS ∗
           PointsToRW prog.tags blkB (0 + 16) sizeTy (.int .u64 srclen) ∗
           memPred memB memO ∗
           PointsToRW prog.tags ptrB ptrO (.ptr rcbufTy) (.ptr blkB 0) ∗
           Dealloc blkB (32 + (srclen.toNat + 1)) .heap ∗
           PointsToRW prog.tags blkB (0 + 0) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
           PointsToRW prog.tags blkB (0 + 8) (.ptr u8sTy) (.ptr blkB 32) ∗
           PointsToRW prog.tags blkB (0 + 24) i32sTy (.int .i32 1#32) ∗
           Uninit blkB 28 4) by pcm_cancel).trans ?_
      refine (psep_mono_left hJoinB).trans ?_
      refine (show _ ⊢ memPred memB memO ∗ (BlockInfo srcB bmS ∗ PointsToRaw srcB srcO q srcBytes) ∗
          (PointsToRW prog.tags ptrB ptrO (.ptr rcbufTy) (.ptr blkB 0) ∗
           Dealloc blkB (32 + (srclen.toNat + 1)) .heap ∗ BlockInfo blkB bmBlk ∗
           (PointsToRW prog.tags blkB (0 + 0) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
            PointsToRW prog.tags blkB (0 + 8) (.ptr u8sTy) (.ptr blkB 32) ∗
            PointsToRW prog.tags blkB (0 + 16) sizeTy (.int .u64 srclen) ∗
            PointsToRW prog.tags blkB (0 + 24) i32sTy (.int .i32 1#32)) ∗
           Uninit blkB 28 4 ∗ PointsToRaw blkB 32 Frac.full (srcBytes ++ [.byte 0])) by pcm_cancel).trans ?_
      refine psep_mono_right (psep_mono_right (Entails.trans ?_ por_inr))
      refine pexists_intro blkB (pexists_intro bmBlk ?_)
      exact psep_pure_intro_left ⟨rfl, hbrw, hbsz, hbk, hba, hszL⟩ (Entails.refl _)
    · -- Branch 2 (`_hbr : srclen = 0`): skip `nghttp3_cpymem`, write `'\0'` directly at `blkB + 32`
      have h0 : srclen.toNat = 0 := by rw [_hbr]; rfl
      have hpos : ¬(0 < srclen.toNat) := by omega
      have hnil : srcBytes = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp only [hpos, ↓reduceIte] at _hSt hk
      have hNul : BlockInfo blkB bmBlk ∗ Uninit blkB 32 (srclen.toNat + 1) ⊢
          BlockInfo blkB bmBlk ∗ PointsToAny prog.tags blkB 32 u8sTy := by
        rw [h0]
        refine (psep_mono_left (duplicable_dup _)).trans ?_
        refine (psep_assoc _ _ _).mp.trans (psep_mono_right ?_)
        simpa [sizeofTy, IntKind.bytes, IntKind.bits] using
          pointsToAny_of_blockInfo_uninit (tags := prog.tags) (b := blkB) (o := 32) (ty := u8sTy) hbrw
            (by simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits, Nat.mod_one])
            (by simp [sizeofTy, IntKind.bytes, IntKind.bits]; omega)
      have hStB2 := _hSt; clear _hSt
      have _hSt := pcm_conseq_r11 hStB2
        ((show BlockInfo blkB bmBlk ∗
            PointsToRW prog.tags blkB (0 + 0) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
            PointsToRW prog.tags blkB (0 + 8) (.ptr u8sTy) (.ptr blkB 32) ∗
            PointsToRW prog.tags blkB (0 + 24) i32sTy (.int .i32 1#32) ∗
            Uninit blkB 28 4 ∗ Uninit blkB 32 (srclen.toNat + 1) ⊢
          (BlockInfo blkB bmBlk ∗ Uninit blkB 32 (srclen.toNat + 1)) ∗
            (PointsToRW prog.tags blkB (0 + 0) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
             PointsToRW prog.tags blkB (0 + 8) (.ptr u8sTy) (.ptr blkB 32) ∗
             PointsToRW prog.tags blkB (0 + 24) i32sTy (.int .i32 1#32) ∗
             Uninit blkB 28 4) by pcm_cancel).trans (psep_mono_left hNul))
      clear hStB2
      -- Write `*p = '\0'; return 0;`
      pcm_steps
      unfold RcbufFields
      refine (show _ ⊢ (BlockInfo blkB bmBlk ∗ PointsToRW prog.tags blkB 32 u8sTy (.int .u8 0#8)) ∗
          (PointsToRW prog.tags blkB (0 + 16) sizeTy (.int .u64 srclen) ∗
           memPred memB memO ∗
           PointsToRW prog.tags ptrB ptrO (.ptr rcbufTy) (.ptr blkB 0) ∗
           Dealloc blkB (32 + (srclen.toNat + 1)) .heap ∗
           PointsToRW prog.tags blkB (0 + 0) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
           PointsToRW prog.tags blkB (0 + 8) (.ptr u8sTy) (.ptr blkB 32) ∗
           PointsToRW prog.tags blkB (0 + 24) i32sTy (.int .i32 1#32) ∗
           Uninit blkB 28 4) by pcm_cancel).trans ?_
      refine (psep_mono_left blockInfo_pointsToRW_u8_to_raw).trans ?_
      refine (show _ ⊢ memPred memB memO ∗ pemp ∗
          (PointsToRW prog.tags ptrB ptrO (.ptr rcbufTy) (.ptr blkB 0) ∗
           Dealloc blkB (32 + (srclen.toNat + 1)) .heap ∗ BlockInfo blkB bmBlk ∗
           (PointsToRW prog.tags blkB (0 + 0) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
            PointsToRW prog.tags blkB (0 + 8) (.ptr u8sTy) (.ptr blkB 32) ∗
            PointsToRW prog.tags blkB (0 + 16) sizeTy (.int .u64 srclen) ∗
            PointsToRW prog.tags blkB (0 + 24) i32sTy (.int .i32 1#32)) ∗
           Uninit blkB 28 4 ∗ PointsToRaw blkB 32 Frac.full ([] ++ [.byte 0])) by pcm_cancel).trans ?_
      refine psep_mono_right (psep_mono_right (Entails.trans ?_ por_inr))
      refine pexists_intro blkB (pexists_intro bmBlk ?_)
      exact psep_pure_intro_left ⟨rfl, hbrw, hbsz, hbk, hba, hszL⟩ (Entails.refl _)

/-! ## 5. Public API PCM Specs & Proofs: `is_static`, `incref`, `decref` -/

def rcbufIsStaticSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr (.const_ rcbufTy)]
  retTy := .int .i32
  ghost := BlockId × Nat × Frac × BitVec IntKind.i32.bits
  pre := fun g args =>
    let (b, o, q, refV) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags b (o + 24) q i32sTy (.int .i32 refV)
  post := fun g _ rv =>
    let (b, o, q, refV) := g
    ⌜rv = .int .i32 (if refV.toInt = -1 then 1#32 else 0#32)⌝ ∗
    PointsTo tags b (o + 24) q i32sTy (.int .i32 refV)

theorem rcbuf_is_static_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : RcbufLayout prog.tags) :
    PCMBodyValid prog cfg ext n "nghttp3_rcbuf_is_static"
      rcbufTU_fn_nghttp3_rcbuf_is_static (rcbufIsStaticSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, q, refV⟩
  dsimp only [rcbufIsStaticSpec] at _hSt hk
  have hStInit := _hSt; clear _hSt
  obtain ⟨⟨hargs, hlim⟩, _hSt⟩ := hStInit.elim_pure_sep_right; clear hStInit
  injection hargs with ha1; subst ha1
  have hflR := L.refConstTy
  have hk0 := hk; clear hk
  pcm_steps
  change WP prog cfg ext n
    (.running (.expr (.ret (.rval (.int .i32
        (if cmpOrd .eq (BitVec.ofInt IntKind.i32.bits refV.toInt).toInt
            (BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits
              (-(BitVec.ofInt IntKind.i32.bits 1).toInt)).toInt).toInt = true
         then (1 : BitVec IntKind.i32.bits) else 0)) (.int .i32)) []) .returnVal []) _ _ _ _ _) _Φ
  rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  have h2 : (BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 1).toInt)).toInt = -1 := rfl
  rw [h2]
  have hEq : (if cmpOrd .eq refV.toInt (-1) = true then (1 : BitVec IntKind.i32.bits) else 0) =
      if refV.toInt = -1 then 1#32 else 0#32 := by
    by_cases h : refV.toInt = -1 <;> simp [cmpOrd, h] <;> rfl
  rw [hEq]
  have hk := hk0; clear hk0
  pcm_steps

def rcbufIncrefSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr rcbufTy]
  retTy := .void
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    let (b, o, q, refV) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 32 < ptrDiffLimit ∧
      (refV.toInt = -1 ∨ refV.toInt < 2147483647)⌝ ∗
    if refV.toInt = -1 then PointsTo tags b (o + 24) q i32sTy (.int .i32 refV)
    else PointsToRW tags b (o + 24) i32sTy (.int .i32 refV)
  post := fun g _ rv =>
    let (b, o, q, refV) := g
    ⌜rv = .void⌝ ∗
    if refV.toInt = -1 then PointsTo tags b (o + 24) q i32sTy (.int .i32 refV)
    else PointsToRW tags b (o + 24) i32sTy (.int .i32 (refV + 1#32))

theorem rcbuf_incref_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : RcbufLayout prog.tags) :
    PCMBodyValid prog cfg ext n "nghttp3_rcbuf_incref"
      rcbufTU_fn_nghttp3_rcbuf_incref (rcbufIncrefSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, q, refV⟩
  dsimp only [rcbufIncrefSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim, hsafeV⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1; subst ha1
  have hflR := L.refTy
  by_cases hm1 : refV.toInt = -1
  · simp only [hm1, ↓reduceIte] at _hSt hk
    pcm_steps
    · simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits, hm1] at _hbr
  · simp only [hm1, ↓reduceIte] at _hSt hk
    have hlt : refV.toInt < 2147483647 := hsafeV.resolve_left hm1
    pcm_steps
    · simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits, hm1] at _hbr
    -- Step `++rcbuf->ref;` via `wp_incDec_i32_field`
    refine wp_incDec_i32_field b (o + 24) refV (Or.inl ⟨rfl, hlt⟩) rfl
      (_hSt.conseq (psep_comm _ _).mp) ?_
    intro m' _hSt
    pcm_steps

def rcbufDecrefSpec (tags : TypeEnv) (memPred : BlockId → Nat → PProp) : PCMFnSpec where
  paramTys := [.ptr rcbufTy]
  retTy := .void
  ghost := Val × BlockId × Nat × Frac × BitVec 32 × Nat × BlockId × Nat
  pre := fun g args =>
    let (p, b, o, q, refV, sz, memB, memO) := g
    ⌜args = [p]⌝ ∗
    if p = .null then pemp
    else
      ⌜p = .ptr b (Int64.ofInt (o : Int)) ∧ o + 32 < ptrDiffLimit ∧
        (refV.toInt = -1 ∨ 0 < refV.toInt)⌝ ∗
      if refV.toInt = -1 then PointsTo tags b (o + 24) q i32sTy (.int .i32 refV)
      else if refV.toInt = 1 then
        ⌜o = 0 ∧ 32 ≤ sz⌝ ∗ Dealloc b sz .heap ∗
        PointsToRW tags b 0 (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
        Uninit b 8 16 ∗ PointsToRW tags b 24 i32sTy (.int .i32 refV) ∗ Uninit b 28 (sz - 28) ∗
        memPred memB memO
      else PointsToRW tags b (o + 24) i32sTy (.int .i32 refV)
  post := fun g _ rv =>
    let (p, b, o, q, refV, _, memB, memO) := g
    ⌜rv = .void⌝ ∗
    if p = .null then pemp
    else if refV.toInt = -1 then PointsTo tags b (o + 24) q i32sTy (.int .i32 refV)
    else if refV.toInt = 1 then memPred memB memO
    else PointsToRW tags b (o + 24) i32sTy (.int .i32 (refV - 1#32))

theorem rcbuf_decref_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {memPred : BlockId → Nat → PProp}
    (L : RcbufLayout prog.tags)
    (hDelValid : PCMFnValid prog cfg ext n "nghttp3_rcbuf_del" (rcbufDelSpec prog.tags memPred))
    (hprotoDel : prog.fnProtos "nghttp3_rcbuf_del" = some (.void, [.ptr rcbufTy], false))
    (hlookDel : (prog.fnStatics "nghttp3_rcbuf_decref" ++ prog.globalEnv).lookup "nghttp3_rcbuf_del" = none)
    (henumDel : enumConst? prog.tags "nghttp3_rcbuf_del" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_rcbuf_decref"
      rcbufTU_fn_nghttp3_rcbuf_decref (rcbufDecrefSpec prog.tags memPred) := by
  pcm_enter
  rcases _g with ⟨p, b, o, q, refV, sz, memB, memO⟩
  dsimp only [rcbufDecrefSpec] at _hSt hk
  obtain ⟨hargs, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1; rw [← ha1] at _hSt hk; clear ha1
  have hflR := L.refTy
  by_cases hpNull : _a = .null
  · subst hpNull
    simp only [↓reduceIte] at _hSt hk
    pcm_steps
    · contradiction
  · simp only [hpNull, ↓reduceIte] at _hSt hk
    obtain ⟨⟨hpEq, hlim, hrefOk⟩, _hSt⟩ := _hSt.elim_pure_sep_right
    subst hpEq
    by_cases hm1 : refV.toInt = -1
    · simp only [hm1, ↓reduceIte] at _hSt hk
      pcm_steps
      · simp [cmpOrd, IntKind.usualArith, IntKind.promote, IntKind.rank, IntKind.signed, IntKind.bits, hm1] at _hore
      · simp [cmpOrd, IntKind.usualArith, IntKind.promote, IntKind.rank, IntKind.signed, IntKind.bits, hm1] at _hore
    · simp only [hm1, ↓reduceIte] at _hSt hk
      have hpos : 0 < refV.toInt := hrefOk.resolve_left hm1
      have hgtMin : -2147483648 < refV.toInt := by omega
      have hbm : refV.toInt.bmod (2 ^ 32) = refV.toInt := by
        have := refV.le_toInt; have := refV.toInt_lt; exact bmod32_self (by omega) (by omega)
      by_cases h1 : refV.toInt = 1
      · simp only [h1, ↓reduceIte] at _hSt hk
        obtain ⟨⟨ho0, hsz32⟩, _hSt⟩ := _hSt.elim_pure_sep_right
        subst ho0
        pcm_steps
        · cases _hnull
        · exfalso
          simp [cmpOrd, IntKind.usualArith, IntKind.promote, IntKind.rank, IntKind.signed, IntKind.bits, h1] at _hore
        · -- Step `--rcbuf->ref` → `0#32`, then call `nghttp3_rcbuf_del(rcbuf)`
          refine wp_incDec_i32_field b 24 refV (Or.inr ⟨rfl, hgtMin⟩) rfl
            (_hSt.conseq (show _ ⊢ PointsToRW prog.tags b 24 i32sTy (.int .i32 refV) ∗
              (StackSlot prog.tags _b (.ptr rcbufTy) (.ptr b 0) ∗ Dealloc b sz .heap ∗
               PointsToRW prog.tags b 0 (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
               Uninit b 8 16 ∗ Uninit b 28 (sz - 28) ∗ memPred memB memO) by pcm_cancel)) ?_
          intro m1 _hSt
          have hsub0 : refV - 1#32 = 0#32 := by
            apply BitVec.eq_of_toInt_eq
            rw [BitVec.toInt_sub, h1]; decide
          rw [hsub0] at _hSt ⊢
          pcm_steps
          · have hcoDel : coerceCallArgs m1 (rcbufDelSpec prog.tags memPred).paramTys false
                ([] ++ [(.ptr b 0, (CTy.ptr rcbufTy).decay)]) = some [.ptr b 0] := by
              simp [rcbufDelSpec, coerceCallArgs, castVal, CTy.decay, CTy.unqual, CTy.isVoid, CTy.intKind?]
            have hJoin8 : Uninit b 8 16 ∗ PointsToRW prog.tags b 24 i32sTy (.int .i32 0#32) ∗
                Uninit b 28 (sz - 28) ⊢ (pexists fun bm => BlockInfo b bm) ∗ Uninit b 8 (sz - 8) := by
              have hsz4 : sizeofTy prog.tags i32sTy = 4 := by simp [sizeofTy, IntKind.bytes, IntKind.bits]
              have hU24 : PointsToRW prog.tags b 24 i32sTy (.int .i32 0#32) ⊢
                  (pexists fun bm => BlockInfo b bm) ∗ Uninit b 24 4 := by
                simpa [hsz4] using pointsToRW_to_meta_uninit (tags := prog.tags) (b := b) (o := 24) (ty := i32sTy) (v := .int .i32 0#32)
              refine (psep_mono_right (psep_mono_left hU24)).trans ?_
              have h16_4 : Uninit b 8 16 ∗ Uninit b 24 4 ⊢ Uninit b 8 20 := uninit_join
              have h20_r : Uninit b 8 20 ∗ Uninit b 28 (sz - 28) ⊢ Uninit b 8 (sz - 8) := by
                have hEq : 20 + (sz - 28) = sz - 8 := by omega
                simpa [hEq] using uninit_join (b := b) (o := 8) (k := 20) (n := sz - 28)
              refine (show _ ⊢ (pexists fun bm => BlockInfo b bm) ∗ ((Uninit b 8 16 ∗ Uninit b 24 4) ∗ Uninit b 28 (sz - 28)) by pcm_cancel).trans ?_
              exact psep_mono_right ((psep_mono_left h16_4).trans h20_r)
            have _hSt := (_hSt.conseq ((show _ ⊢ (Uninit b 8 16 ∗ PointsToRW prog.tags b 24 i32sTy (.int .i32 0#32) ∗
                Uninit b 28 (sz - 28)) ∗ (StackSlot prog.tags _b (.ptr rcbufTy) (.ptr b 0) ∗ Dealloc b sz .heap ∗
                PointsToRW prog.tags b 0 (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
                memPred memB memO) by pcm_cancel).trans ((psep_mono_left hJoin8).trans (psep_assoc _ _ _).mp))).drop_left
            have hStPreDel := _hSt.conseq (by
              show Uninit b 8 (sz - 8) ∗ StackSlot prog.tags _b (.ptr rcbufTy) (.ptr b 0) ∗ Dealloc b sz .heap ∗
                  PointsToRW prog.tags b 0 (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
                  memPred memB memO ⊢
                (rcbufDelSpec prog.tags memPred).pre (b, sz, memB, memO) [.ptr b 0] ∗
                  StackSlot prog.tags _b (.ptr rcbufTy) (.ptr b 0)
              dsimp only [rcbufDelSpec]
              refine (show _ ⊢ (Dealloc b sz .heap ∗
                  PointsToRW prog.tags b 0 (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
                  Uninit b 8 (sz - 8) ∗ memPred memB memO) ∗ StackSlot prog.tags _b (.ptr rcbufTy) (.ptr b 0) by pcm_cancel).trans ?_
              exact psep_mono_left (psep_pure_intro_left ⟨rfl, by omega⟩ (Entails.refl _)))
            refine WP.call_args_pcm (S := rcbufDelSpec prog.tags memPred)
              (b, sz, memB, memO) hDelValid rfl hcoDel hStPreDel trivial ?_
            intro rvD m2 os2 hSt2Raw _
            dsimp only [rcbufDelSpec] at hSt2Raw
            obtain ⟨hrvD, _hSt⟩ := (hSt2Raw.conseq (psep_assoc _ _ _).mp).elim_pure_left
            subst hrvD; clear hSt2Raw
            pcm_steps
        · simp [cmpOrd, IntKind.usualArith, IntKind.promote, IntKind.rank, IntKind.signed, IntKind.bits, h1] at _hbr
      · -- `1 < refV.toInt`: decrement `ref`, skip `nghttp3_rcbuf_del`
        simp only [h1, ↓reduceIte] at _hSt hk
        pcm_steps
        · cases _hnull
        · exfalso
          simp [cmpOrd, IntKind.usualArith, IntKind.promote, IntKind.rank, IntKind.signed, IntKind.bits, hm1] at _hore
        · refine wp_incDec_i32_field b (o + 24) refV (Or.inr ⟨rfl, hgtMin⟩) rfl
            (_hSt.conseq (psep_comm _ _).mp) ?_
          intro m1 _hSt
          have hvHi : refV.toInt ≤ 2147483647 := by have := refV.toInt_lt; omega
          pcm_steps
          · simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits] at _hbr
            have hbmd : (refV.toInt - 1).bmod 4294967296 = refV.toInt - 1 := bmod32_self (by omega) (by omega)
            rw [hbmd] at _hbr; omega
        · simp [cmpOrd, IntKind.usualArith, IntKind.promote, IntKind.rank, IntKind.signed, IntKind.bits] at _hbr
          omega

/-! ## 6. Public API Bridges & `rcbuf_calls` (`Goal.safety`) -/

private theorem readVal_i32_block_some {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {v : Val} (h : readVal tags m b off i32sTy = some v) :
    ∃ blk, m.blocks b = some blk := by
  unfold readVal at h
  cases hmb : m.blocks b with
  | none => simp [CTy.unqual, CTy.intKind?, hmb, Mem.readBytes, bind, Option.bind] at h
  | some blk => exact ⟨blk, rfl⟩

private theorem readField_eq_of_blocks_eq {tags : TypeEnv} {m1 m2 : Mem} {p : Val} {st fld : String}
    (heq : ∀ b, m2.blocks b = m1.blocks b) :
    readField? tags m2 p st fld = readField? tags m1 p st fld := by
  unfold readField?
  cases p with
  | ptr b off =>
    simp only [bind, Option.bind]
    cases fieldLayout? tags (.structTy st) fld with
    | none => rfl
    | some fl =>
      dsimp only
      unfold readVal
      cases fl.2.unqual <;> simp only [bind, Option.bind, Mem.readBytes, heq]
  | _ => rfl

private theorem valScalarTyped_of_readVal_ptr {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {el : CTy} {v : Val} (hr : readVal tags m b off (.ptr el) = some v) :
    ValScalarTyped (.ptr el) v := by
  unfold readVal at hr
  simp only [CTy.unqual, bind, Option.bind] at hr
  cases hmb : m.blocks b with
  | none => simp [hmb] at hr
  | some blk =>
    simp only [hmb] at hr
    cases hal : Mem.isAligned blk off 8 with
    | false => simp [hal, guard] at hr
    | true =>
      simp only [hal, guard_true] at hr
      cases hrb : m.readBytes b off 8 with
      | none => simp [hrb] at hr
      | some bs =>
        simp only [hrb] at hr
        cases hd : Mem.decodePtr bs with
        | none => simp [hd] at hr
        | some pv =>
          simp only [hd] at hr
          cases pv with
          | null => cases hr; exact Or.inl rfl
          | ptr pb po => cases hr; exact Or.inr ⟨pb, po, rfl⟩
          | fnPtr _ => cases hr

private theorem writeBytes_readBytes_disjoint {m m' : Mem} {b : BlockId} {oW oR : Int64}
    {bs : List MemByte} {k : Nat}
    (hwr : m.writeBytes b oW bs = some m')
    (hdisj : oR.toInt.toNat + k ≤ oW.toInt.toNat ∨ oW.toInt.toNat + bs.length ≤ oR.toInt.toNat) :
    m'.readBytes b oR k = m.readBytes b oR k := by
  unfold Mem.writeBytes at hwr
  split at hwr
  · cases hwr
  · next blk hmb =>
    by_cases hcond : (blk.perm == .rw && Mem.inBounds blk oW bs.length) = true
    · simp only [hcond, ↓reduceIte, Option.some.injEq] at hwr
      subst hwr
      unfold Mem.readBytes
      simp only [beq_self_eq_true, ↓reduceIte, hmb, Mem.inBounds]
      by_cases hin : (decide (0 ≤ oR.toInt) && decide (oR.toInt.toNat + k ≤ blk.size)) = true
      · simp only [hin, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
        refine List.map_congr_left fun i hi => ?_
        have hilt : i < k := List.mem_range.mp hi
        have hnot : ¬ (oW.toInt.toNat ≤ oR.toInt.toNat + i ∧ oR.toInt.toNat + i < oW.toInt.toNat + bs.length) := by omega
        simp only [hnot, ↓reduceIte]
      · simp only [hin, Bool.false_eq_true, ↓reduceIte, guard, failure, bind, Option.bind]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hwr; cases hwr

private theorem writeBytes_readBytes_same {m m' : Mem} {b : BlockId} {o : Int64} {bs : List MemByte}
    (hwr : m.writeBytes b o bs = some m') :
    m'.readBytes b o bs.length = some bs := by
  unfold Mem.writeBytes at hwr
  split at hwr
  · cases hwr
  · next blk hmb =>
    by_cases hcond : (blk.perm == .rw && Mem.inBounds blk o bs.length) = true
    · simp only [hcond, ↓reduceIte, Option.some.injEq] at hwr
      subst hwr
      have hin : Mem.inBounds blk o bs.length = true := (Bool.and_eq_true _ _ |>.mp hcond).2
      unfold Mem.readBytes
      simp only [beq_self_eq_true, ↓reduceIte]
      have hin' : Mem.inBounds
          { size := blk.size, align := blk.align, perm := blk.perm, kind := blk.kind,
            baseAddr := blk.baseAddr,
            bytes := fun i => if o.toInt.toNat ≤ i ∧ i < o.toInt.toNat + bs.length then
              bs[i - o.toInt.toNat]?.getD .undef else blk.bytes i,
            sizeLt := blk.sizeLt, alignPos := blk.alignPos, baseAligned := blk.baseAligned }
          o bs.length = true := hin
      simp only [hin', guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_range]
      have hge : o.toInt.toNat ≤ o.toInt.toNat + i := by omega
      have hlt : o.toInt.toNat + i < o.toInt.toNat + bs.length := by omega
      simp only [hge, hlt, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
      have hget : bs[i]? = some bs[i] := List.getElem?_eq_getElem hi2
      rw [hget]; rfl
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hwr; cases hwr

private theorem writeVal_i32_ok {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {off : Int64}
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (hlo : 0 ≤ off.toInt) (hhi : off.toInt.toNat + 32 ≤ blk.size)
    (hal : (blk.baseAddr.toNat + off.toInt.toNat) % 8 = 0)
    (v' : BitVec IntKind.i32.bits) :
    ∃ m', writeVal m b (Int64.ofInt (off.toInt + 24)) i32sTy (.int .i32 v') = some m' ∧
      m.writeBytes b (Int64.ofInt (off.toInt + 24)) (Mem.encodeInt .i32 v') = some m' ∧
      readVal tags m' b (Int64.ofInt (off.toInt + 24)) i32sTy = some (.int .i32 v') ∧
      (∀ x, x ≠ b → m'.blocks x = m.blocks x) ∧
      (∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk.size ∧ blk'.align = blk.align ∧
        blk'.perm = blk.perm ∧ blk'.kind = blk.kind ∧ blk'.baseAddr = blk.baseAddr) := by
  have hlim : off.toInt.toNat + 32 < ptrDiffLimit := Nat.lt_of_le_of_lt hhi blk.sizeLt
  have hoff24 : (Int64.ofInt (off.toInt + 24)).toInt = off.toInt + 24 := by
    have h1 : off.toInt + 24 = ((off.toInt.toNat + 24 : Nat) : Int) := by omega
    rw [h1, int64_ofNat_toInt (by omega)]
  have hnat24 : (Int64.ofInt (off.toInt + 24)).toInt.toNat = off.toInt.toNat + 24 := by omega
  have hal24 : Mem.isAligned blk (Int64.ofInt (off.toInt + 24)) 4 = true := by
    unfold Mem.isAligned; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨by omega, by omega⟩
  have hin24 : Mem.inBounds blk (Int64.ofInt (off.toInt + 24)) 4 = true := by
    rw [inBounds_iff]; exact ⟨by omega, by omega⟩
  have hlen4 : (Mem.encodeInt .i32 v').length = 4 := encodeInt_length .i32 v'
  have hwrB : ∃ m', m.writeBytes b (Int64.ofInt (off.toInt + 24)) (Mem.encodeInt .i32 v') = some m' := by
    unfold Mem.writeBytes
    split
    · next hnone => rw [hb] at hnone; cases hnone
    · next blk0 hsome =>
      rw [hb, Option.some.injEq] at hsome; subst hsome
      simp only [hrw, hlen4, hin24, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      exact ⟨_, rfl⟩
  obtain ⟨m', hwrB⟩ := hwrB
  have hwrV : writeVal m b (Int64.ofInt (off.toInt + 24)) i32sTy (.int .i32 v') = some m' := by
    unfold writeVal
    have hnc : (!i32sTy.isConst) = true := rfl
    have hia : IntKind.i32.align = 4 := rfl
    simp only [hnc, CTy.unqual, CTy.intKind?, hb, hia,
      hal24, guard_true, valAsInt?, IntKind.signed, ↓reduceIte, BitVec.ofInt_toInt, bind, Option.bind]
    exact hwrB
  have hne : ∀ x, x ≠ b → m'.blocks x = m.blocks x := fun x hxb => writeBytes_blocks_ne hwrB hxb
  have hblk' : ∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk.size ∧ blk'.align = blk.align ∧
      blk'.perm = blk.perm ∧ blk'.kind = blk.kind ∧ blk'.baseAddr = blk.baseAddr := by
    have hwrB' := hwrB
    unfold Mem.writeBytes at hwrB'
    split at hwrB'
    · cases hwrB'
    · next blk0 hsome =>
      rw [hb, Option.some.injEq] at hsome; subst hsome
      simp only [hrw, hlen4, hin24, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.some.injEq] at hwrB'
      subst hwrB'
      let blk' : Block := {
        size := blk.size, align := blk.align, perm := blk.perm, kind := blk.kind, baseAddr := blk.baseAddr,
        bytes := fun i =>
          if (Int64.ofInt (off.toInt + 24)).toInt.toNat ≤ i ∧ i < (Int64.ofInt (off.toInt + 24)).toInt.toNat + 4 then
            (Mem.encodeInt .i32 v')[i - (Int64.ofInt (off.toInt + 24)).toInt.toNat]?.getD .undef
          else blk.bytes i,
        sizeLt := blk.sizeLt, alignPos := blk.alignPos, baseAligned := blk.baseAligned }
      refine ⟨blk', ?_, rfl, rfl, rfl, rfl, rfl⟩
      simp only [blk', hrw, beq_self_eq_true, ↓reduceIte]
  obtain ⟨blk', hb', hsz', hal', hperm', hkind', hbase'⟩ := hblk'
  have hrdV : readVal tags m' b (Int64.ofInt (off.toInt + 24)) i32sTy = some (.int .i32 v') := by
    unfold readVal
    have hrb := writeBytes_readBytes_same hwrB
    rw [hlen4] at hrb
    have hal24' : Mem.isAligned blk' (Int64.ofInt (off.toInt + 24)) 4 = true := by
      unfold Mem.isAligned; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      rw [hbase']; exact ⟨by omega, by omega⟩
    simp only [CTy.unqual, CTy.intKind?, hb', IntKind.align, IntKind.bytes, IntKind.bits,
      hal24', guard_true, hrb, bind, Option.bind, pure]
    have hde : Mem.decodeInt .i32 (Mem.encodeInt .i32 v') = some v' := decodeInt_encodeInt .i32 v'
    rw [hde]
  exact ⟨m', hwrV, hwrB, hrdV, hne, ⟨blk', hb', hsz', hal', hperm', hkind', hbase'⟩⟩

private theorem rcbufRefEq_of_writeRef {tags : TypeEnv} {m m' : Mem} {b : BlockId} {blk blk' : Block}
    {off : Int64} {v' : BitVec 32}
    (hflM : fieldLayout? tags (.structTy "nghttp3_rcbuf") "mem" = some (0, .ptr (.const_ ngMemTy)))
    (hflB : fieldLayout? tags (.structTy "nghttp3_rcbuf") "base" = some (8, .ptr u8sTy))
    (hflL : fieldLayout? tags (.structTy "nghttp3_rcbuf") "len" = some (16, sizeTy))
    (hflR : fieldLayout? tags (.structTy "nghttp3_rcbuf") "ref" = some (24, i32sTy))
    (hb : m.blocks b = some blk) (hb' : m'.blocks b = some blk')
    (hbase' : blk'.baseAddr = blk.baseAddr)
    (hlo : 0 ≤ off.toInt) (hhi : off.toInt.toNat + 32 ≤ blk.size)
    (hwrB : m.writeBytes b (Int64.ofInt (off.toInt + 24)) (Mem.encodeInt .i32 v') = some m')
    (hrdR : readVal tags m' b (Int64.ofInt (off.toInt + 24)) i32sTy = some (.int .i32 v')) :
    RcbufRefEq tags m m' (.ptr b off) v' := by
  have hlim : off.toInt.toNat + 32 < ptrDiffLimit := Nat.lt_of_le_of_lt hhi blk.sizeLt
  have hoff_nat : ∀ k : Nat, k ≤ 24 → (Int64.ofInt (off.toInt + (k : Int))).toInt.toNat = off.toInt.toNat + k := fun k hk => by
    have h1 : off.toInt + (k : Int) = ((off.toInt.toNat + k : Nat) : Int) := by omega
    rw [h1, int64_ofNat_toInt (by omega)]; rfl
  have halEq : ∀ (o : Int64) (a : Nat), Mem.isAligned blk' o a = Mem.isAligned blk o a := fun o a => by
    unfold Mem.isAligned; rw [hbase']
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold readField?; simp only [hflR, bind, Option.bind]; exact hrdR
  · unfold readField?; simp only [hflM, bind, Option.bind]
    unfold readVal; simp only [CTy.unqual, hb, hb', halEq, bind, Option.bind]
    have hdisj : (Int64.ofInt (off.toInt + ((0 : Nat) : Int))).toInt.toNat + 8 ≤
        (Int64.ofInt (off.toInt + ((24 : Nat) : Int))).toInt.toNat := by
      rw [hoff_nat 0 (by decide), hoff_nat 24 (by decide)]; omega
    rw [writeBytes_readBytes_disjoint hwrB (Or.inl hdisj)]
  · unfold readField?; simp only [hflB, bind, Option.bind]
    unfold readVal; simp only [CTy.unqual, hb, hb', halEq, bind, Option.bind]
    have hdisj : (Int64.ofInt (off.toInt + ((8 : Nat) : Int))).toInt.toNat + 8 ≤
        (Int64.ofInt (off.toInt + ((24 : Nat) : Int))).toInt.toNat := by
      rw [hoff_nat 8 (by decide), hoff_nat 24 (by decide)]; omega
    rw [writeBytes_readBytes_disjoint hwrB (Or.inl hdisj)]
  · unfold readField?; simp only [hflL, bind, Option.bind]
    unfold readVal; simp only [CTy.unqual, CTy.intKind?, IntKind.align, IntKind.bytes, IntKind.bits,
      hb, hb', halEq, bind, Option.bind]
    have hdisj : (Int64.ofInt (off.toInt + ((16 : Nat) : Int))).toInt.toNat + 8 ≤
        (Int64.ofInt (off.toInt + ((24 : Nat) : Int))).toInt.toNat := by
      rw [hoff_nat 16 (by decide), hoff_nat 24 (by decide)]; omega
    rw [writeBytes_readBytes_disjoint hwrB (Or.inl hdisj)]; rfl

private theorem framePreserved_of_single_block {m m' : Mem} {b : BlockId} {p : Val}
    (hp : ∃ off, p = .ptr b off) (hne : ∀ x, x ≠ b → m'.blocks x = m.blocks x) :
    FramePreserved m m' (writes [p]) := by
  obtain ⟨off, rfl⟩ := hp
  constructor
  · intro x _ hnot
    exact hne x (fun h => hnot ⟨.ptr b off, List.Mem.head _, by subst h; rfl⟩)
  · intro x blkx habs hpres hnot
    rw [hne x (fun h => hnot ⟨.ptr b off, List.Mem.head _, by subst h; rfl⟩), habs] at hpres
    cases hpres

private theorem globalsKept_of_single_block {eb : BlockId} {m0 m m' : Mem} {b : BlockId} {off : Int64}
    (kept : GlobalsKept eb m0 m)
    (hdisj : DisjointFrom (.ptr b off) (LibGlobals eb m0))
    (hne : ∀ x, x ≠ b → m'.blocks x = m.blocks x) :
    GlobalsKept eb m0 m' := by
  intro x blkx hb0 hneb hgk
  have hxb : x ≠ b := fun h => by subst h; exact hdisj x rfl ⟨blkx, hb0, hneb, hgk⟩
  exact (hne x hxb).trans (kept x blkx hb0 hneb hgk)

/-! ### `VCGen` proofs of `nghttp3_rcbuf_is_static`, `nghttp3_rcbuf_incref`, `nghttp3_rcbuf_del`, `nghttp3_rcbuf_decref` -/

private theorem rcbuf_is_static_vcFn (prog : Prog) (mEntry : Mem) (p : Val)
    (hflR : fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "ref" = some (24, i32sTy)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep)
      rcbufTU_fn_nghttp3_rcbuf_is_static (annotateCStmt {} rcbufTU_fn_nghttp3_rcbuf_is_static.body)
      (fun m _ args => m = mEntry ∧ args = [p] ∧ RcbufIsStaticPre prog.tags m p)
      (fun m _ _ rv m' _ => ∃ rvBV : BitVec 32, rv = .int .i32 rvBV ∧
        RcbufIsStaticPost prog.tags m p (Int32.ofBitVec rvBV) ∧ (∀ x, m'.blocks x = m.blocks x)) := by
  intro m os args _ _ ⟨hm_eq, hargs, v, hr⟩
  subst hm_eq hargs
  have hr0 := hr
  unfold readField? at hr0
  cases p with
  | ptr b off =>
    simp only [hflR, bind, Option.bind] at hr0
    have hbSome := readVal_i32_block_some hr0
    have hflR' : fieldLayout? prog.tags (.const_ rcbufTy) "ref" = some (24, i32sTy) := by
      simpa [fieldLayout?, CTy.unqual, rcbufTy] using hflR
    dsimp only [rcbufTU_fn_nghttp3_rcbuf_is_static, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
      fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
      List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
    iterate 8 vc_unfold
    rw [hflR']; dsimp only
    refine ⟨rfl, hbSome, ?_⟩
    rw [hr0]; dsimp only
    iterate 4 vc_unfold
    refine ⟨⟨by decide, by decide⟩, ?_⟩
    have h1 : (BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 1).toInt)).toInt = -1 := rfl
    by_cases h : v.toInt = -1
    · refine (vcBinary_i32_cmp (t1 := .int .i32) (t2 := .int .i32) (b := true) rfl rfl (Or.inl rfl)
        (by rw [h1]; unfold cmpOrd; exact beq_iff_eq.mpr h)).mpr ?_
      simp only [vcCast, castVal, CTy.unqual, CTy.intKind?, IntKind.signed, IntKind.bits,
        ↓reduceIte, ofIntCast, BitVec.ofInt_toInt]
      refine ⟨1#32, rfl, ?_⟩
      intro v2 hr2; rw [hr] at hr2; injection hr2 with hr2; injection hr2 with _ hvEq; subst hvEq
      simp [h]
    · refine (vcBinary_i32_cmp (t1 := .int .i32) (t2 := .int .i32) (b := false) rfl rfl (Or.inl rfl)
        (by rw [h1]; unfold cmpOrd; exact beq_false_of_ne h)).mpr ?_
      simp only [vcCast, castVal, CTy.unqual, CTy.intKind?, IntKind.signed, IntKind.bits,
        ↓reduceIte, ofIntCast, BitVec.ofInt_toInt]
      refine ⟨0#32, rfl, ?_⟩
      intro v2 hr2; rw [hr] at hr2; injection hr2 with hr2; injection hr2 with _ hvEq; subst hvEq
      simp [h]
  | _ => cases hr0

private theorem rcbuf_incref_vcFn (prog : Prog) (owned : BlockSet) (mEntry : Mem) (p : Val)
    (hszR : sizeofTy prog.tags (.structTy "nghttp3_rcbuf") = 32)
    (halR : alignofTy prog.tags (.structTy "nghttp3_rcbuf") = 8)
    (hflM : fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "mem" = some (0, .ptr (.const_ ngMemTy)))
    (hflB : fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "base" = some (8, .ptr u8sTy))
    (hflL : fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "len" = some (16, sizeTy))
    (hflR : fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "ref" = some (24, i32sTy)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep)
      rcbufTU_fn_nghttp3_rcbuf_incref (annotateCStmt {} rcbufTU_fn_nghttp3_rcbuf_incref.body)
      (fun m _ args => m = mEntry ∧ args = [p] ∧ RcbufIncrefPre prog.tags owned m p)
      (fun m _ _ rv m' _ => rv = .void ∧ RcbufIncrefPost prog.tags m m' p ∧
        FramePreserved m m' (writes [p]) ∧ ∀ x, owned x → m'.blocks x = m.blocks x) := by
  intro m os args _ _ ⟨hm_eq, hargs, hpre⟩
  subst hm_eq hargs
  obtain ⟨v, hr, hcase⟩ : ∃ v : BitVec IntKind.i32.bits,
      readField? prog.tags m p "nghttp3_rcbuf" "ref" = some (.int .i32 v) ∧
      (v.toInt = -1 ∨ (v.toInt < 2147483647 ∧
        TypedCell prog.tags m p (.structTy "nghttp3_rcbuf") ∧ DisjointFrom p owned)) := hpre
  have hr0 := hr
  unfold readField? at hr0
  cases p with
  | ptr b off =>
    simp only [hflR, bind, Option.bind] at hr0
    have hbSome := readVal_i32_block_some hr0
    have hflR' : fieldLayout? prog.tags rcbufTy "ref" = some (24, i32sTy) := by
      simpa [fieldLayout?, CTy.unqual, rcbufTy] using hflR
    dsimp only [rcbufTU_fn_nghttp3_rcbuf_incref, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
      fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
      List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
    rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
    dsimp only
    iterate 8 vc_unfold
    rw [hflR']; dsimp only
    refine ⟨rfl, hbSome, ?_⟩
    rw [hr0]; dsimp only
    iterate 4 vc_unfold
    refine ⟨⟨by decide, by decide⟩, ?_⟩
    have hm1v : (BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 1).toInt)).toInt = -1 := rfl
    rcases hcase with hm1 | ⟨hlt, hcell, hdisj⟩
    · -- Case 1: static (`ref == -1`) → early return
      rw [hm1v, hm1]
      refine ⟨fun _ => ⟨?_, FramePreserved.refl m _⟩, fun h => absurd (by decide) h⟩
      intro v2 hr2
      rw [hr] at hr2; injection hr2 with hr2; injection hr2 with _ hvEq; subst hvEq
      change if v.toInt = -1 then ∀ b, m.blocks b = m.blocks b else _
      simp only [hm1, ↓reduceIte]; intro _; trivial
    · -- Case 2: mutable (`ref < INT32_MAX`) → check `ref == -1` (either `-1` or `++rcbuf->ref`)
      by_cases hm1 : v.toInt = -1
      · rw [hm1v, hm1]
        refine ⟨fun _ => ⟨?_, FramePreserved.refl m _⟩, fun h => absurd (by decide) h⟩
        intro v2 hr2
        rw [hr] at hr2; injection hr2 with hr2; injection hr2 with _ hvEq; cases hvEq
        change if v.toInt = -1 then ∀ b, m.blocks b = m.blocks b else _
        simp only [hm1, ↓reduceIte]; intro _; trivial
      · obtain ⟨b2, off2, blk, hpEq, hb, hrw, hin, hal⟩ := hcell
        injection hpEq with hbEq hoffEq; subst hbEq hoffEq
        rw [hszR] at hin; rw [halR] at hal
        obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
        have halNat : (blk.baseAddr.toNat + off.toInt.toNat) % 8 = 0 := by
          unfold Mem.isAligned at hal; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal; exact hal.2
        have hv1eq : (v + 1 : BitVec IntKind.i32.bits) = v + BitVec.ofInt IntKind.i32.bits 1 := rfl
        obtain ⟨m', hwrV, hwrB, hrdR, hne, blk', hb', _, _, _, _, hbase'⟩ :=
          writeVal_i32_ok (tags := prog.tags) hb hrw hlo hhi halNat (v + 1)
        have hvLo : -2147483648 ≤ v.toInt := by
          have h := v.le_toInt; change -(2 ^ (32 - 1) : Int) ≤ v.toInt at h; omega
        rw [hm1v, beq_false_of_ne hm1]
        refine ⟨fun h => absurd h (by decide), fun _ => ⟨⟨blk, hb⟩, ⟨?_, ?_⟩, ?_⟩⟩
        · change decide ((-2147483648 : Int) ≤ v.toInt + 1) = true
          exact decide_eq_true (by omega)
        · change decide (v.toInt + 1 ≤ (2147483647 : Int)) = true
          exact decide_eq_true (by omega)
        · have hwrV' : writeVal m b (Int64.ofInt (off.toInt + ((24 : Nat) : Int))) i32sTy
              (.int .i32 (v + BitVec.ofInt IntKind.i32.bits 1)) = some m' := by
            rw [← hv1eq]; exact hwrV
          rw [hwrV']; dsimp only
          refine ⟨?_, framePreserved_of_single_block ⟨off, rfl⟩ hne, fun x hx =>
            hne x (fun h => by subst h; exact hdisj x rfl hx)⟩
          intro v2 hr2
          rw [hr] at hr2; injection hr2 with hr2; injection hr2 with _ hvEq; cases hvEq
          let vp1 : BitVec IntKind.i32.bits := v + 1
          change if v.toInt = -1 then _ else RcbufRefEq prog.tags m m' (.ptr b off) vp1
          simp only [hm1, ↓reduceIte]
          exact rcbufRefEq_of_writeRef hflM hflB hflL hflR hb hb' hbase' hlo hhi hwrB hrdR
  | _ => cases hr0

private def rcbufDelVCPre (tags : TypeEnv) (m : Mem) (_ : OSState) (args : List Val) : Prop :=
  ∃ b blk mem, args = [.ptr b 0] ∧ m.blocks b = some blk ∧ blk.kind = .heap ∧
    readField? tags m (.ptr b 0) "nghttp3_rcbuf" "mem" = some mem ∧
    DefaultMemInfo tags m mem

private def rcbufDelVCPost (tags : TypeEnv) (m : Mem) (os : OSState) (args : List Val)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ b blk mem, args = [.ptr b 0] ∧ m.blocks b = some blk ∧ blk.kind = .heap ∧
    readField? tags m (.ptr b 0) "nghttp3_rcbuf" "mem" = some mem ∧
    DefaultMemInfo tags m mem ∧
    FreePost m os [.ptr b 0] rv m' os'

private theorem rcbuf_del_vcFn (prog : Prog)
    (hfn_mf : prog.fns "nghttp3_mem_free" = some memTU_fn_nghttp3_mem_free)
    (hproto_mf : prog.fnProtos "nghttp3_mem_free" = some (.void, [.ptr (.const_ ngMemTy), .ptr .void], false))
    (hfn_df : prog.fns "default_free" = some memTU_fn_default_free)
    (hfn_free : prog.fns "free" = none)
    (hproto_free : prog.fnProtos "free" = some (.void, [.ptr .void], false))
    (hlookup_mf : (prog.fnStatics "nghttp3_rcbuf_del" ++ prog.globalEnv).lookup "nghttp3_mem_free" = none)
    (hlookup_free : (prog.fnStatics "default_free" ++ prog.globalEnv).lookup "free" = none)
    (henum : ∀ x, isNgEnum x = false → enumConst? prog.tags x = none)
    (hflM : fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "mem" = some (0, .ptr (.const_ ngMemTy)))
    (hlay_ud : fieldLayout? prog.tags (.structTy "nghttp3_mem") "user_data" = some (0, .ptr .void))
    (hlay_m : ∃ off ty, fieldLayout? prog.tags (.structTy "nghttp3_mem") "malloc" = some (off, ty) ∧
      ∃ r ps var, ty.unqual = .fnPtr r ps var)
    (hlay_free : fieldLayout? prog.tags (.structTy "nghttp3_mem") "free" =
      some (16, .typedef "nghttp3_free" (.fnPtr .void [.ptr .void, .ptr .void] false)))
    (hlay_c : ∃ off ty, fieldLayout? prog.tags (.structTy "nghttp3_mem") "calloc" = some (off, ty) ∧
      ∃ r ps var, ty.unqual = .fnPtr r ps var)
    (hlay_r : ∃ off ty, fieldLayout? prog.tags (.structTy "nghttp3_mem") "realloc" = some (off, ty) ∧
      ∃ r ps var, ty.unqual = .fnPtr r ps var) :
    vcFn prog strict
      (SpecEnv.insert (Buf.memFreeSpec prog hfn_mf hfn_df hfn_free hproto_free hlookup_free henum hlay_ud hlay_m hlay_free hlay_c hlay_r)
        (SpecEnv.empty prog strict Libc.ExtStep))
      rcbufTU_fn_nghttp3_rcbuf_del (annotateCStmt {} rcbufTU_fn_nghttp3_rcbuf_del.body)
      (rcbufDelVCPre prog.tags) (rcbufDelVCPost prog.tags) := by
  intro m os args _ _ ⟨b, blk, mem, hargs, hb, hheap, hrmem, hinfo⟩
  subst hargs
  have hrmem0 := hrmem
  unfold readField? at hrmem0
  simp only [hflM, bind, Option.bind] at hrmem0
  have hflM' : fieldLayout? prog.tags rcbufTy "mem" = some (0, .ptr (.const_ ngMemTy)) := by
    simpa [fieldLayout?, CTy.unqual, rcbufTy] using hflM
  have hmem_vt := valScalarTyped_of_readVal_ptr hrmem0
  dsimp only [rcbufTU_fn_nghttp3_rcbuf_del, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  iterate 6 vc_unfold
  rw [hlookup_mf, henum _ (by decide), hproto_mf]; dsimp only
  simp only [Option.map, SpecEnv.insert_apply, Buf.memFreeSpec, CallSpec.of_vcFn, CallSpec.of_vcFn_frame,
    memTU_fn_nghttp3_mem_free, CTy.unqual, List.map]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  iterate 4 vc_unfold
  rw [hflM']; dsimp only
  refine ⟨rfl, ⟨blk, hb⟩, ?_⟩
  rw [hrmem0]; dsimp only
  have hco : coerceCallArgs m [.ptr (.const_ ngMemTy), .ptr .void] false
      [(mem, CTy.decay (.ptr (.const_ ngMemTy))), (.ptr b 0, .ptr rcbufTy)] =
      some [mem, .ptr b 0] := by
    rcases hmem_vt with rfl | ⟨mb, mo, rfl⟩ <;> rfl
  rw [hco]
  refine ⟨⟨mem, .ptr b 0, rfl, hinfo, Or.inr ⟨b, rfl, blk, hb, hheap⟩⟩, ?_⟩
  intro rv m' os' ⟨mem', p', hargs', _, _, hpost⟩
  injection hargs' with h1 h2; injection h2 with h2; subst h1 h2
  have hrv := hpost.1; subst hrv
  exact ⟨b, blk, mem, rfl, hb, hheap, hrmem, hinfo, hpost⟩

private def rcbufDelCallSpec (prog : Prog)
    (hfn_del : prog.fns "nghttp3_rcbuf_del" = some rcbufTU_fn_nghttp3_rcbuf_del)
    (hfn_mf : prog.fns "nghttp3_mem_free" = some memTU_fn_nghttp3_mem_free)
    (hproto_mf : prog.fnProtos "nghttp3_mem_free" = some (.void, [.ptr (.const_ ngMemTy), .ptr .void], false))
    (hfn_df : prog.fns "default_free" = some memTU_fn_default_free)
    (hfn_free : prog.fns "free" = none)
    (hproto_free : prog.fnProtos "free" = some (.void, [.ptr .void], false))
    (hlookup_mf : (prog.fnStatics "nghttp3_rcbuf_del" ++ prog.globalEnv).lookup "nghttp3_mem_free" = none)
    (hlookup_free : (prog.fnStatics "default_free" ++ prog.globalEnv).lookup "free" = none)
    (henum : ∀ x, isNgEnum x = false → enumConst? prog.tags x = none)
    (hflM : fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "mem" = some (0, .ptr (.const_ ngMemTy)))
    (hlay_ud : fieldLayout? prog.tags (.structTy "nghttp3_mem") "user_data" = some (0, .ptr .void))
    (hlay_m : ∃ off ty, fieldLayout? prog.tags (.structTy "nghttp3_mem") "malloc" = some (off, ty) ∧
      ∃ r ps var, ty.unqual = .fnPtr r ps var)
    (hlay_free : fieldLayout? prog.tags (.structTy "nghttp3_mem") "free" =
      some (16, .typedef "nghttp3_free" (.fnPtr .void [.ptr .void, .ptr .void] false)))
    (hlay_c : ∃ off ty, fieldLayout? prog.tags (.structTy "nghttp3_mem") "calloc" = some (off, ty) ∧
      ∃ r ps var, ty.unqual = .fnPtr r ps var)
    (hlay_r : ∃ off ty, fieldLayout? prog.tags (.structTy "nghttp3_mem") "realloc" = some (off, ty) ∧
      ∃ r ps var, ty.unqual = .fnPtr r ps var) :
    CallSpec prog strict Libc.ExtStep :=
  CallSpec.of_vcFn
    (SpecEnv.insert (Buf.memFreeSpec prog hfn_mf hfn_df hfn_free hproto_free hlookup_free henum hlay_ud hlay_m hlay_free hlay_c hlay_r)
      (SpecEnv.empty prog strict Libc.ExtStep))
    rcbufTU_fn_nghttp3_rcbuf_del (annotateCStmt {} rcbufTU_fn_nghttp3_rcbuf_del.body)
    (rcbufDelVCPre prog.tags) (rcbufDelVCPost prog.tags)
    hfn_del (erase_annotateCStmt {} _)
    (fun p hp => by
      change p ∈ [⟨"rcbuf", .ptr rcbufTy⟩] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, hfp⟩ => hfp.1⟩)
    (fun _ _ _ _ _ _ _ hle heq ⟨b, blk, mem, hargs, hb, hheap, hrmem, hinfo, hrv, hos, hnb, hnull, hptr⟩ =>
      ⟨b, blk, mem, hargs, hb, hheap, hrmem, hinfo, hrv, hos, Nat.le_trans hnb hle,
        fun h x => (heq x).trans (hnull h x),
        fun bx h => ⟨(heq bx).trans (hptr bx h).1, fun x hx => (heq x).trans ((hptr bx h).2 x hx)⟩⟩)
    (fun {m1 m2 _ _} blks _ habs hagree _ _ ⟨b, blk, mem, hargs, hb, hheap, hrmem, hinfo⟩ => by
      have hnot : b ∉ blks := fun hmem => by rw [habs b hmem] at hb; cases hb
      have hrmem' : readField? prog.tags m2 (.ptr b 0) "nghttp3_rcbuf" "mem" = some mem := by
        unfold readField? at hrmem ⊢; simp only [hflM, bind, Option.bind] at hrmem ⊢
        exact Buf.readVal_ptr_or_fn_mono habs hagree (Or.inl ⟨.const_ ngMemTy, rfl⟩) hrmem
      exact ⟨b, blk, mem, hargs, (hagree b hnot).trans hb, hheap, hrmem',
        Buf.defaultMemInfo_mono habs hagree hlay_ud hlay_m hlay_free hlay_c hlay_r hinfo⟩)
    (fun {_ _ _ _ _ _} ⟨b, blk, _, _, hb, hheap, _, _, hpost⟩ =>
      Buf.freePost_pres (Or.inr ⟨b, rfl, blk, hb, hheap⟩) hpost)
    (fun {_ _ _ _ _ _ _} _ hle habs hagree _ _ ⟨b, blk, mem, hargs, hb, hheap, hrmem, hinfo⟩ ⟨b', _, _, hargs', _, _, _, _, hpost⟩ => by
      rw [hargs] at hargs'; injection hargs' with h1; injection h1 with hbEq; subst hbEq
      exact ⟨b, blk, mem, hargs, hb, hheap, hrmem, hinfo,
        Buf.freePost_drop hle habs hagree (Or.inr ⟨b, rfl, blk, hb, hheap⟩) hpost⟩)
    (rcbuf_del_vcFn prog hfn_mf hproto_mf hfn_df hfn_free hproto_free hlookup_mf hlookup_free henum
      hflM hlay_ud hlay_m hlay_free hlay_c hlay_r)

set_option maxHeartbeats 800000 in
private theorem rcbuf_decref_vcFn (prog : Prog) (owned : BlockSet) (mEntry : Mem) (p : Val)
    (hfn_del : prog.fns "nghttp3_rcbuf_del" = some rcbufTU_fn_nghttp3_rcbuf_del)
    (hproto_del : prog.fnProtos "nghttp3_rcbuf_del" = some (.void, [.ptr rcbufTy], false))
    (hlookup_del : (prog.fnStatics "nghttp3_rcbuf_decref" ++ prog.globalEnv).lookup "nghttp3_rcbuf_del" = none)
    (hfn_mf : prog.fns "nghttp3_mem_free" = some memTU_fn_nghttp3_mem_free)
    (hproto_mf : prog.fnProtos "nghttp3_mem_free" = some (.void, [.ptr (.const_ ngMemTy), .ptr .void], false))
    (hfn_df : prog.fns "default_free" = some memTU_fn_default_free)
    (hfn_free : prog.fns "free" = none)
    (hproto_free : prog.fnProtos "free" = some (.void, [.ptr .void], false))
    (hlookup_mf : (prog.fnStatics "nghttp3_rcbuf_del" ++ prog.globalEnv).lookup "nghttp3_mem_free" = none)
    (hlookup_free : (prog.fnStatics "default_free" ++ prog.globalEnv).lookup "free" = none)
    (henum : ∀ x, isNgEnum x = false → enumConst? prog.tags x = none)
    (hszR : sizeofTy prog.tags (.structTy "nghttp3_rcbuf") = 32)
    (halR : alignofTy prog.tags (.structTy "nghttp3_rcbuf") = 8)
    (hflM : fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "mem" = some (0, .ptr (.const_ ngMemTy)))
    (hflB : fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "base" = some (8, .ptr u8sTy))
    (hflL : fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "len" = some (16, sizeTy))
    (hflR : fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "ref" = some (24, i32sTy))
    (hlay_ud : fieldLayout? prog.tags (.structTy "nghttp3_mem") "user_data" = some (0, .ptr .void))
    (hlay_m : ∃ off ty, fieldLayout? prog.tags (.structTy "nghttp3_mem") "malloc" = some (off, ty) ∧
      ∃ r ps var, ty.unqual = .fnPtr r ps var)
    (hlay_free : fieldLayout? prog.tags (.structTy "nghttp3_mem") "free" =
      some (16, .typedef "nghttp3_free" (.fnPtr .void [.ptr .void, .ptr .void] false)))
    (hlay_c : ∃ off ty, fieldLayout? prog.tags (.structTy "nghttp3_mem") "calloc" = some (off, ty) ∧
      ∃ r ps var, ty.unqual = .fnPtr r ps var)
    (hlay_r : ∃ off ty, fieldLayout? prog.tags (.structTy "nghttp3_mem") "realloc" = some (off, ty) ∧
      ∃ r ps var, ty.unqual = .fnPtr r ps var) :
    vcFn prog strict
      (SpecEnv.insert (rcbufDelCallSpec prog hfn_del hfn_mf hproto_mf hfn_df hfn_free hproto_free
          hlookup_mf hlookup_free henum hflM hlay_ud hlay_m hlay_free hlay_c hlay_r)
        (SpecEnv.empty prog strict Libc.ExtStep))
      rcbufTU_fn_nghttp3_rcbuf_decref (annotateCStmt {} rcbufTU_fn_nghttp3_rcbuf_decref.body)
      (fun m _ args => m = mEntry ∧ args = [p] ∧ RcbufDecrefPre prog.tags owned m p)
      (fun m _ _ rv m' _ => rv = .void ∧ RcbufDecrefPost prog.tags m m' p ∧
        FramePreserved m m' (writes [p]) ∧ ∀ x, owned x → m'.blocks x = m.blocks x) := by
  intro m os args _ _ ⟨hm_eq, hargs, hpre⟩
  subst hm_eq hargs
  have hflR' : fieldLayout? prog.tags rcbufTy "ref" = some (24, i32sTy) := by
    simpa [fieldLayout?, CTy.unqual, rcbufTy] using hflR
  dsimp only [rcbufTU_fn_nghttp3_rcbuf_decref, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  dsimp only
  rcases hpre with rfl | hnonnull
  · -- Case 1: `p == NULL` → short-circuit `||` returns immediately
    iterate 10 vc_unfold
    refine ⟨fun _ => ⟨fun _ => ⟨?_, FramePreserved.refl m _⟩, fun h => absurd (by decide) h⟩,
      fun h => absurd (by decide) h⟩
    exact ⟨fun _ _ => rfl, fun _ hr2 => by unfold readField? at hr2; cases hr2⟩
  · obtain ⟨v, hr, hcase⟩ : ∃ v : BitVec IntKind.i32.bits,
        readField? prog.tags m p "nghttp3_rcbuf" "ref" = some (.int .i32 v) ∧
        (v.toInt = -1 ∨ (0 < v.toInt ∧ TypedCell prog.tags m p (.structTy "nghttp3_rcbuf") ∧
          DisjointFrom p owned ∧
          (v.toInt = 1 → ∃ b blk mem, p = .ptr b 0 ∧ m.blocks b = some blk ∧ blk.kind = .heap ∧
            readField? prog.tags m p "nghttp3_rcbuf" "mem" = some mem ∧
            DefaultMemInfo prog.tags m mem ∧ DisjointFrom mem (writes [p])))) := hnonnull
    have hr0 := hr
    unfold readField? at hr0
    cases p with
    | ptr b off =>
      simp only [hflR, bind, Option.bind] at hr0
      have hbSome := readVal_i32_block_some hr0
      iterate 12 vc_unfold
      rw [hflR']; dsimp only
      refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
      dsimp only [CTy.unqual, i32sTy]
      refine ⟨rfl, hbSome, ?_⟩
      rw [hr0]; dsimp only
      refine ⟨⟨by decide, by decide⟩, ?_⟩
      have hm1v : (BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 1).toInt)).toInt = -1 := rfl
      rcases hcase with hm1 | ⟨hpos, hcell, hdisj, h1info⟩
      · -- Case 2: static (`ref == -1`) → early return
        refine (vcBinary_i32_cmp (v1 := v) (t1 := i32sTy.decay) (t2 := .int .i32) (b := true) rfl rfl (Or.inl rfl)
          (by rw [hm1v, hm1]; rfl)).mpr ?_
        dsimp only [vcBranch, ↓reduceIte]
        refine ⟨fun _ => ⟨fun _ => ⟨?_, FramePreserved.refl m _⟩, fun h => absurd (by decide) h⟩,
          fun h => absurd (by decide) h⟩
        refine ⟨(fun h => by cases h), fun v2 hr2 => ?_⟩
        rw [hr] at hr2; injection hr2 with hr2; injection hr2 with _ hvEq; cases hvEq
        change if v.toInt = -1 then ∀ b, m.blocks b = m.blocks b else _
        simp only [hm1, ↓reduceIte]; intro _; trivial
      · -- Case 3 & 4: `0 < ref`, writable cell, disjoint from `owned`
        have hm1 : v.toInt ≠ -1 := by omega
        obtain ⟨b2, off2, blk, hpEq, hb, hrw, hin, hal⟩ := hcell
        injection hpEq with hbEq hoffEq; subst hbEq hoffEq
        rw [hszR] at hin; rw [halR] at hal
        obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
        have halNat : (blk.baseAddr.toNat + off.toInt.toNat) % 8 = 0 := by
          unfold Mem.isAligned at hal; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal; exact hal.2
        obtain ⟨m1, hwrV, hwrB, hrdR, hne1, blk1, hb1, hsz1, hal1, hperm1, hkind1, hbase1⟩ :=
          writeVal_i32_ok (tags := prog.tags) hb hrw hlo hhi halNat (v - 1)
        have hvHi : v.toInt ≤ 2147483647 := by
          have h := v.toInt_lt; change v.toInt < 2 ^ (32 - 1) at h; omega
        have hsubToInt : (v - 1 : BitVec IntKind.i32.bits).toInt = v.toInt - 1 := by
          rw [BitVec.toInt_sub]
          have h1b : (1 : BitVec IntKind.i32.bits).toInt = 1 := rfl; rw [h1b]
          exact bmod32_self (by omega) (by omega)
        have hsubEqAdd : (v - 1 : BitVec IntKind.i32.bits) = v + BitVec.ofInt IntKind.i32.bits (-1) := by
          apply BitVec.eq_of_toInt_eq
          rw [BitVec.toInt_add, hsubToInt]
          have hm1b : (BitVec.ofInt IntKind.i32.bits (-1)).toInt = -1 := rfl
          rw [hm1b]; symm; exact bmod32_self (by omega) (by omega)
        refine (vcBinary_i32_cmp (v1 := v) (t1 := i32sTy.decay) (t2 := .int .i32) (b := false) rfl rfl (Or.inl rfl)
          (by rw [hm1v]; unfold cmpOrd; exact beq_false_of_ne hm1)).mpr ?_
        dsimp only [vcBranch, ↓reduceIte]
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        -- Step `if (rcbuf->ref > 0) {} else { __assert_fail(...); }`
        refine ⟨rfl, ⟨blk, hb⟩, ?_⟩
        have h0v : (0 : BitVec IntKind.i32.bits).toInt = 0 := rfl
        refine (vcBinary_i32_cmp (v1 := v) (t1 := i32sTy.decay) (t2 := .int .i32) (b := true) rfl rfl (Or.inr rfl)
          (by rw [h0v]; unfold cmpOrd; exact decide_eq_true (by omega))).mpr ?_
        dsimp only [vcTruthy, ↓reduceIte]
        refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
        -- Step `if (--rcbuf->ref == 0) { nghttp3_rcbuf_del(rcbuf); }`
        refine ⟨⟨blk, hb⟩, ?_⟩
        refine (vcBinary_i32_add_const (t1 := i32sTy) (t2 := .int .i32) (res := v - 1) rfl rfl
          (by omega) (by omega) hsubEqAdd).mpr ?_
        have hwrV' : writeVal m b (Int64.ofInt (off.toInt + ((24 : Nat) : Int))) i32sTy (.int .i32 (v - 1)) = some m1 := hwrV
        rw [hwrV']; dsimp only
        by_cases hv1 : v.toInt = 1
        · -- Case 3: `ref == 1` → `--ref == 0`, call `nghttp3_rcbuf_del(rcbuf)`
          refine (vcBinary_i32_cmp (v1 := v - 1) (t1 := i32sTy) (t2 := .int .i32) (b := true) rfl rfl (Or.inl rfl)
            (by rw [h0v, hsubToInt, hv1]; rfl)).mpr ?_
          dsimp only [vcTruthy, ↓reduceIte]
          obtain ⟨b3, blk3, mem, hpEq3, hb3, hheap3, hrmem3, hinfo3, hdisjMem⟩ := h1info hv1
          injection hpEq3 with hbEq3 hoffEq3; subst hbEq3 hoffEq3
          rw [hb, Option.some.injEq] at hb3; subst hb3
          have hrmem1 : readField? prog.tags m1 (.ptr b 0) "nghttp3_rcbuf" "mem" = some mem := by
            have hEq := (rcbufRefEq_of_writeRef hflM hflB hflL hflR hb hb1 hbase1 hlo hhi hwrB hrdR).2.1
            rw [hEq, hrmem3]
          have hinfo1 : DefaultMemInfo prog.tags m1 mem := by
            cases mem with
            | ptr mb mo =>
              have hmbNe : mb ≠ b := fun h => by
                subst h; exact hdisjMem mb rfl ⟨.ptr mb 0, List.Mem.head _, rfl⟩
              have hmbEq : m1.blocks mb = m.blocks mb := hne1 mb hmbNe
              obtain ⟨i0, i1, i2, i3, i4⟩ := hinfo3
              unfold DefaultMemInfo; unfold readField? at i0 i1 i2 i3 i4 ⊢
              obtain ⟨om, tm, hfm, rm, psm, vm, hum⟩ := hlay_m
              obtain ⟨oc, tc, hfc, rc, psc, vc, huc⟩ := hlay_c
              obtain ⟨or_, tr, hfr, rr, psr, vr, hur⟩ := hlay_r
              simp only [hlay_ud, hfm, hlay_free, hfc, hfr, bind, Option.bind] at i0 i1 i2 i3 i4 ⊢
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · unfold readVal at i0 ⊢; simp only [CTy.unqual, Mem.readBytes, hmbEq] at i0 ⊢; exact i0
              · unfold readVal at i1 ⊢; simp only [hum, Mem.readBytes, hmbEq] at i1 ⊢; exact i1
              · unfold readVal at i2 ⊢; simp only [CTy.unqual, Mem.readBytes, hmbEq] at i2 ⊢; exact i2
              · unfold readVal at i3 ⊢; simp only [huc, Mem.readBytes, hmbEq] at i3 ⊢; exact i3
              · unfold readVal at i4 ⊢; simp only [hur, Mem.readBytes, hmbEq] at i4 ⊢; exact i4
            | _ => unfold DefaultMemInfo readField? at hinfo3; cases hinfo3.1
          refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
          iterate 6 vc_unfold
          rw [hlookup_del, henum _ (by decide), hproto_del]; dsimp only
          simp only [Option.map, SpecEnv.insert_apply, rcbufDelCallSpec, CallSpec.of_vcFn, CallSpec.of_vcFn_frame,
            rcbufTU_fn_nghttp3_rcbuf_del, CTy.unqual, List.map]
          refine ⟨rfl, rfl, rfl, rfl, ?_⟩
          iterate 2 vc_unfold
          refine ⟨⟨b, blk1, mem, rfl, hb1, hkind1.trans hheap3, hrmem1, hinfo1⟩, ?_⟩
          intro rv m2 os2 ⟨b', _, _, hargs', _, _, _, _, _, _, _, _, hptr⟩
          injection hargs' with hbEq'; injection hbEq' with hbEq'; subst hbEq'
          obtain ⟨hnone, hne2⟩ := hptr b rfl
          have hneAll : ∀ x, x ≠ b → m2.blocks x = m.blocks x := fun x hx => (hne2 x hx).trans (hne1 x hx)
          refine ⟨⟨(fun h => by cases h), fun v2 hr2 => ?_⟩,
            framePreserved_of_single_block ⟨0, rfl⟩ hneAll,
            fun x hx => hneAll x (fun h => by subst h; exact hdisj x rfl hx)⟩
          rw [hr] at hr2; injection hr2 with hr2; injection hr2 with _ hvEq; cases hvEq
          change if v.toInt = -1 then _ else if v.toInt = 1 then ∀ bx, Val.ptr b 0 = Val.ptr bx 0 → m2.blocks bx = none else _
          simp only [hv1, ↓reduceIte]
          intro bx hbx; injection hbx with hbx; subst hbx; exact hnone
        · -- Case 4: `1 < ref` → `--ref != 0`, skip `nghttp3_rcbuf_del`
          refine (vcBinary_i32_cmp (v1 := v - 1) (t1 := i32sTy) (t2 := .int .i32) (b := false) rfl rfl (Or.inl rfl)
            (by rw [h0v, hsubToInt]; unfold cmpOrd; exact beq_false_of_ne (show v.toInt - 1 ≠ 0 by omega))).mpr ?_
          dsimp only [vcTruthy, ↓reduceIte]
          refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          refine ⟨⟨(fun h => by cases h), fun v2 hr2 => ?_⟩,
            framePreserved_of_single_block ⟨off, rfl⟩ hne1,
            fun x hx => hne1 x (fun h => by subst h; exact hdisj x rfl hx)⟩
          rw [hr] at hr2; injection hr2 with hr2; injection hr2 with _ hvEq; cases hvEq
          let vm1 : BitVec IntKind.i32.bits := v - 1
          change if v.toInt = -1 then _ else if v.toInt = 1 then _ else RcbufRefEq prog.tags m m1 (.ptr b off) vm1
          simp only [hm1, hv1, ↓reduceIte]
          exact rcbufRefEq_of_writeRef hflM hflB hflL hflR hb hb1 hbase1 hlo hhi hwrB hrdR
    | _ => cases hr0

theorem rcbuf_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {c} (hc : c ∈ Lib.Rcbuf.rcbufTUContracts)
    {m} (kept : GlobalsKept os0.errnoBlk m0 m) {os args}
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy ty v)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧ TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (c.fnName = "nghttp3_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧
          rv = .ptr b 0) ∧ ValHasCTy c.retTy rv ∧
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨⟨_, _, _, hfDel, hpDel, hfInc, hpInc, hfDec, hpDec, hfStat, hpStat, _⟩,
    ⟨_, _, hfMF, hpMF, hfDF, hfFree, hpFree, _, _, hstat, hgenv, henum⟩,
    ⟨hszR, halR, hflM, hflB, hflL, hflR, hlay_ud, _, hlay_free⟩⟩ := rcbuf_link hi
  obtain ⟨hlay_m, hlay_c, hlay_r, _⟩ := mem_fn_layouts hi
  change c ∈ [nghttp3_rcbuf_del_contract, nghttp3_rcbuf_incref_contract, nghttp3_rcbuf_decref_contract,
    nghttp3_rcbuf_get_buf_contract, nghttp3_rcbuf_is_static_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · -- 0. `nghttp3_rcbuf_del`
    rcases args with _ | ⟨p, _ | _⟩ <;> try cases hlen
    obtain ⟨b, blk, mem, rfl, hnotOwn, hb, hheap, hrmem, hinfo⟩ := hpre
    have hcall : ∃ s, callState prog env m os "nghttp3_rcbuf_del" [.ptr b 0] = some s := by
      unfold callState; rw [hpDel]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hlkMF : (prog.fnStatics "nghttp3_rcbuf_del" ++ prog.globalEnv).lookup "nghttp3_mem_free" = none := by
      rw [hstat, hgenv]; rfl
    have hlkFree : (prog.fnStatics "default_free" ++ prog.globalEnv).lookup "free" = none := by
      rw [hstat, hgenv]; rfl
    have hwt := WPTerm.callState_of_vcFn (fn := rcbufTU_fn_nghttp3_rcbuf_del)
      hfDel hpDel rfl (erase_annotateCStmt {} _)
      (fun q hq => by
        change q ∈ [⟨"rcbuf", .ptr rcbufTy⟩] at hq
        rw [List.mem_singleton] at hq; subst hq; rfl)
      (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => by
        rcases h with ⟨_, _, _, _, _, _, _, _, hfp⟩; exact hfp.1⟩)
      (fun _ _ _ _ _ _ _ hnb_ext heq h => by
        rcases h with ⟨b', blk', mem', h1, h2, h3, h4, h5, ⟨hrv, hos, hnb, hnull, hptr⟩⟩
        exact ⟨b', blk', mem', h1, h2, h3, h4, h5,
          ⟨hrv, hos, Nat.le_trans hnb hnb_ext, fun h0 x => (heq x).trans (hnull h0 x),
           fun bx hbx => ⟨(heq bx).trans (hptr bx hbx).1, fun x hx => (heq x).trans ((hptr bx hbx).2 x hx)⟩⟩⟩)
      (rcbuf_del_vcFn prog hfMF hpMF hfDF hfFree hpFree hlkMF hlkFree henum hflM hlay_ud hlay_m hlay_free hlay_c hlay_r) rfl
      (fun pv hpv => by
        change pv ∈ [(⟨"rcbuf", .ptr rcbufTy⟩, .ptr b 0)] at hpv
        rw [List.mem_singleton] at hpv; subst hpv; exact Or.inr ⟨b, 0, rfl⟩)
      ⟨b, blk, mem, rfl, hb, hheap, hrmem, hinfo⟩ hcall
    refine ⟨hwt.safe, hwt.terminatesSafely, fun rv m' os' hstar => ?_⟩
    obtain ⟨b', _, _, hargs', _, _, _, _, ⟨rfl, _, _, _, hptr⟩⟩ := hwt.post hstar
    injection hargs' with h1; injection h1 with h1; subst h1
    obtain ⟨hnone, hne⟩ := hptr b rfl
    have hfr : FramePreserved m m' (writes [.ptr b 0]) := by
      constructor
      · intro x _ hnot
        exact hne x (fun h => hnot ⟨.ptr b 0, List.Mem.head _, by subst h; rfl⟩)
      · intro x blkx habs hpres hnot
        rw [hne x (fun h => hnot ⟨.ptr b 0, List.Mem.head _, by subst h; rfl⟩), habs] at hpres
        cases hpres
    have hkept' : GlobalsKept os0.errnoBlk m0 m' := fun x blkx hb0 hne0 hgk => by
      have hxb : x ≠ b := fun h => by subst h; exact hnotOwn ⟨blkx, hb0, hne0, hgk⟩
      exact (hne x hxb).trans (kept x blkx hb0 hne0 hgk)
    refine ⟨fun h => absurd h (by decide), rfl,
      ⟨(fun h => by cases h), (fun bx hbx => by injection hbx with hbx; subst hbx; exact hnone)⟩, hfr, hkept'⟩
  · -- 1. `nghttp3_rcbuf_incref`
    rcases args with _ | ⟨p, _ | _⟩ <;> try cases hlen
    have hp_ty := hty _ _ (List.Mem.head _)
    have hcall : ∃ s, callState prog env m os "nghttp3_rcbuf_incref" [p] = some s := by
      unfold callState; rw [hpInc]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hwt := WPTerm.callState_of_vcFn (fn := rcbufTU_fn_nghttp3_rcbuf_incref)
      hfInc hpInc rfl (erase_annotateCStmt {} _)
      (fun q hq => by
        change q ∈ [⟨"rcbuf", .ptr rcbufTy⟩] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; rfl)
      (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
      (fun m1 _ _ _ m2 m3 _ _ heq h =>
        ⟨h.1,
         fun v hr => by
           have hv := h.2.1 v hr
           by_cases h1 : v.toInt = -1
           · simp only [h1, ↓reduceIte] at hv ⊢
             exact fun b => (heq b).trans (hv b)
           · simp only [h1, ↓reduceIte] at hv ⊢
             exact ⟨by rw [readField_eq_of_blocks_eq heq]; exact hv.1,
                    by rw [readField_eq_of_blocks_eq heq]; exact hv.2.1,
                    by rw [readField_eq_of_blocks_eq heq]; exact hv.2.2.1,
                    by rw [readField_eq_of_blocks_eq heq]; exact hv.2.2.2⟩,
         FramePreserved.of_blocks_eq heq h.2.2.1,
         fun x hx => (heq x).trans (h.2.2.2 x hx)⟩)
      (rcbuf_incref_vcFn prog (LibGlobals os0.errnoBlk m0) m p hszR halR hflM hflB hflL hflR) rfl
      (fun pv hpv => by
        change pv ∈ [(⟨"rcbuf", .ptr rcbufTy⟩, p)] at hpv
        rw [List.mem_singleton] at hpv; subst hpv
        exact valScalarTyped_of_valHasCTy rfl hp_ty)
      ⟨rfl, rfl, hpre⟩ hcall
    refine ⟨hwt.safe, hwt.terminatesSafely, fun rv m' os' hstar => ?_⟩
    obtain ⟨rfl, hpost, hfr, hown⟩ := hwt.post hstar
    have hkept' : GlobalsKept os0.errnoBlk m0 m' := fun x blkx hb0 hne hgk =>
      (hown x ⟨blkx, hb0, hne, hgk⟩).trans (kept x blkx hb0 hne hgk)
    refine ⟨fun h => absurd h (by decide), rfl, hpost, hfr, hkept'⟩
  · -- 2. `nghttp3_rcbuf_decref`
    rcases args with _ | ⟨p, _ | _⟩ <;> try cases hlen
    have hp_ty := hty _ _ (List.Mem.head _)
    have hcall : ∃ s, callState prog env m os "nghttp3_rcbuf_decref" [p] = some s := by
      unfold callState; rw [hpDec]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hlkDel : (prog.fnStatics "nghttp3_rcbuf_decref" ++ prog.globalEnv).lookup "nghttp3_rcbuf_del" = none := by
      rw [hstat, hgenv]; rfl
    have hlkMF : (prog.fnStatics "nghttp3_rcbuf_del" ++ prog.globalEnv).lookup "nghttp3_mem_free" = none := by
      rw [hstat, hgenv]; rfl
    have hlkFree : (prog.fnStatics "default_free" ++ prog.globalEnv).lookup "free" = none := by
      rw [hstat, hgenv]; rfl
    have hwt := WPTerm.callState_of_vcFn (fn := rcbufTU_fn_nghttp3_rcbuf_decref)
      hfDec hpDec rfl (erase_annotateCStmt {} _)
      (fun q hq => by
        change q ∈ [⟨"rcbuf", .ptr rcbufTy⟩] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; rfl)
      (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
      (fun m1 _ _ _ m2 m3 _ _ heq h =>
        ⟨h.1,
         ⟨fun hnull b => (heq b).trans (h.2.1.1 hnull b),
          fun v hr => by
            have hv := h.2.1.2 v hr
            by_cases h1 : v.toInt = -1
            · simp only [h1, ↓reduceIte] at hv ⊢
              exact fun b => (heq b).trans (hv b)
            · simp only [h1, ↓reduceIte] at hv ⊢
              by_cases h2 : v.toInt = 1
              · simp only [h2, ↓reduceIte] at hv ⊢
                exact fun b hb => (heq b).trans (hv b hb)
              · simp only [h2, ↓reduceIte] at hv ⊢
                exact ⟨by rw [readField_eq_of_blocks_eq heq]; exact hv.1,
                       by rw [readField_eq_of_blocks_eq heq]; exact hv.2.1,
                       by rw [readField_eq_of_blocks_eq heq]; exact hv.2.2.1,
                       by rw [readField_eq_of_blocks_eq heq]; exact hv.2.2.2⟩⟩,
         FramePreserved.of_blocks_eq heq h.2.2.1,
         fun x hx => (heq x).trans (h.2.2.2 x hx)⟩)
      (rcbuf_decref_vcFn prog (LibGlobals os0.errnoBlk m0) m p hfDel hpDel hlkDel hfMF hpMF hfDF hfFree hpFree
        hlkMF hlkFree henum hszR halR hflM hflB hflL hflR hlay_ud hlay_m hlay_free hlay_c hlay_r) rfl
      (fun pv hpv => by
        change pv ∈ [(⟨"rcbuf", .ptr rcbufTy⟩, p)] at hpv
        rw [List.mem_singleton] at hpv; subst hpv
        exact valScalarTyped_of_valHasCTy rfl hp_ty)
      ⟨rfl, rfl, hpre⟩ hcall
    refine ⟨hwt.safe, hwt.terminatesSafely, fun rv m' os' hstar => ?_⟩
    obtain ⟨rfl, hpost, hfr, hown⟩ := hwt.post hstar
    have hkept' : GlobalsKept os0.errnoBlk m0 m' := fun x blkx hb0 hne hgk =>
      (hown x ⟨blkx, hb0, hne, hgk⟩).trans (kept x blkx hb0 hne hgk)
    refine ⟨fun h => absurd h (by decide), rfl, hpost, hfr, hkept'⟩
  · -- 3. `nghttp3_rcbuf_get_buf`
    exact StructReturn.rcbuf_get_buf_callState hi kept hlen hty hpre
  · -- 4. `nghttp3_rcbuf_is_static`
    rcases args with _ | ⟨p, _ | _⟩ <;> try cases hlen
    have hp_ty := hty _ _ (List.Mem.head _)
    have hcall : ∃ s, callState prog env m os "nghttp3_rcbuf_is_static" [p] = some s := by
      unfold callState; rw [hpStat]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hwt := WPTerm.callState_of_vcFn (fn := rcbufTU_fn_nghttp3_rcbuf_is_static)
      hfStat hpStat rfl (erase_annotateCStmt {} _)
      (fun q hq => by
        change q ∈ [⟨"rcbuf", .ptr (.const_ rcbufTy)⟩] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; rfl)
      (Or.inr ⟨rfl, fun _ _ _ _ _ _ h => ⟨h.choose, h.choose_spec.1⟩⟩)
      (fun _ _ _ _ _ _ _ _ heq h =>
        let ⟨rvBV, hrv, hpost, hblk⟩ := h
        ⟨rvBV, hrv, hpost, fun x => (heq x).trans (hblk x)⟩)
      (rcbuf_is_static_vcFn prog m p hflR) rfl
      (fun pv hpv => by
        change pv ∈ [(⟨"rcbuf", .ptr (.const_ rcbufTy)⟩, p)] at hpv
        rw [List.mem_singleton] at hpv; subst hpv
        exact valScalarTyped_of_valHasCTy rfl hp_ty)
      ⟨rfl, rfl, hpre⟩ hcall
    refine ⟨hwt.safe, hwt.terminatesSafely, fun rv m' os' hstar => ?_⟩
    obtain ⟨rvBV, rfl, hpost, heq⟩ := hwt.post hstar
    have hkept' : GlobalsKept os0.errnoBlk m0 m' := fun x blkx hb0 hne hgk =>
      (heq x).trans (kept x blkx hb0 hne hgk)
    refine ⟨fun h => absurd h (by decide), ⟨rvBV, rfl⟩, hpost, FramePreserved.of_unchanged (fun x _ => heq x), hkept'⟩

end Nghttp3.Proof.Rcbuf
