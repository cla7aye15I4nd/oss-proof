import Nghttp3.Proof.ConvBswap

namespace Nghttp3.Proof.Conv

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM
open Nghttp3.Spec Nghttp3.Conv Nghttp3.Str Nghttp3.Proof Nghttp3.Proof.PCM Nghttp3.Proof.LoopFreeTerm

/-! ### 3.7 `nghttp3_get_uvarint` (Public API — Both Disjoint & Same-Block Overlapping Aliasing!) -/

/-- General `SepLogic.PCM` spec for `nghttp3_get_uvarint` covering **BOTH**
byte-disjoint `(dest, p)` (including `&n` in `nghttp3_get_varint`) AND arbitrary
same-block overlapping `(dest, p)`! -/
def getUvarintSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := convTU_fn_nghttp3_get_uvarint.params.map (·.ty)
  retTy := convTU_fn_nghttp3_get_uvarint.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockMeta × Frac × List UInt8 × PProp × PProp
  pre := fun g args =>
    let (bd, oD, bp, oP, bmP, q, bs, Rdest, Rafter) := g
    ⌜args = [.ptr bd (Int64.ofInt (oD : Int)), .ptr bp (Int64.ofInt (oP : Int))] ∧
      (∃ b0, bs.head? = some b0 ∧ bs.length = uvarintLen b0) ∧
      oD + 8 < ptrDiffLimit ∧ oP + bs.length ≤ bmP.size ∧ oP + bs.length < ptrDiffLimit ∧
      (BlockInfo bp bmP ∗ BytesAt bp oP q bs ∗ Rdest ⊢ PointsToAny tags bd oD (.int .u64) ∗ Rafter) ∧
      (bd = bp ∨ ∃ R0, Rafter = BytesAt bp oP q bs ∗ R0)⌝ ∗
    BlockInfo bp bmP ∗ BytesAt bp oP q bs ∗ Rdest
  post := fun g _ rv =>
    let (bd, oD, bp, oP, _, _, bs, _, Rafter) := g
    ⌜rv = .ptr bp (Int64.ofInt ((oP + bs.length : Nat) : Int))⌝ ∗
    PointsToRW tags bd oD (.int .u64) (.int .u64 (uvarintVal bs).toBitVec) ∗ Rafter

/-- Extract liveness of `bp` from `PointsToRW bd` + `BlockInfo bp bmP` + `Rafter`. -/
private theorem live_bp_after_write {tags : TypeEnv} {m : Mem} {bd oD bp oP : Nat}
    {bmP : BlockMeta} {q : Frac} {bs : List UInt8} {val : BitVec 64} {Rafter Rrest : PProp} {F : Heaplet}
    (hlive : bd = bp ∨ ∃ R0, Rafter = BytesAt bp oP q bs ∗ R0)
    (hne : 0 < bs.length)
    (hs : PCMSt m (PointsToRW tags bd oD (.int .u64) (.int .u64 val) ∗ Rafter ∗ BlockInfo bp bmP ∗ Rrest) F) :
    ∃ blkP, m.blocks bp = some blkP ∧ BlockMeta.ofBlock blkP = bmP := by
  have hInfo : PCMSt m (BlockInfo bp bmP) F :=
    (hs.conseq (by pcm_cancel : _ ⊢ BlockInfo bp bmP ∗ (PointsToRW tags bd oD (.int .u64) (.int .u64 val) ∗ Rafter ∗ Rrest))).drop_right
  rcases hlive with rfl | ⟨R0, rfl⟩
  · have hPt : PCMSt m (PointsToRW tags bd oD (.int .u64) (.int .u64 val) ∗ pemp) F :=
      hs.drop_right.conseq (psep_emp_right _).mpr
    have hrd := PCMSt.readPointsToRW (tags := tags) rfl hPt
    unfold readVal Mem.readBytes at hrd
    cases hmb : m.blocks bd with
    | none => simp only [CTy.unqual, hmb] at hrd; cases hrd
    | some blkP => exact ⟨blkP, rfl, pcmSt_blockInfo_meta hInfo hmb⟩
  · have hBs : PCMSt m (BytesAt bp oP q bs) F :=
      (hs.conseq (by pcm_cancel : _ ⊢ BytesAt bp oP q bs ∗ (PointsToRW tags bd oD (.int .u64) (.int .u64 val) ∗ BlockInfo bp bmP ∗ R0 ∗ Rrest))).drop_right
    have hrb := PCMSt.readBytes (hs := hBs.conseq (psep_emp_right _).mpr) (by simp; exact hne)
    unfold Mem.readBytes at hrb
    cases hmb : m.blocks bp with
    | none => rw [hmb] at hrb; cases hrb
    | some blkP => exact ⟨blkP, rfl, pcmSt_blockInfo_meta hInfo hmb⟩

/-- Helper for `p + k` (`k ∈ {2, 4, 8}`) on `const uint8_t *p`. -/
private theorem applyBinary_add_const_u8 {prog : Prog} {cfg : PointerConfig} {m : Mem}
    {bp oP k : Nat} {bmP : BlockMeta}
    (hkpos : 0 < k) (hklt : k < 2 ^ 31)
    (hsz : oP + k ≤ bmP.size) (hlim : oP + k < ptrDiffLimit)
    (hlive : ∃ blkP, m.blocks bp = some blkP ∧ BlockMeta.ofBlock blkP = bmP) :
    applyBinary cfg prog.tags m .add (.ptr bp (Int64.ofInt (oP : Int))) u8Ty.const_.ptr.decay
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (k : Int))) (.int .i32) =
      some (.ptr bp (Int64.ofInt ((oP + k : Nat) : Int)), u8Ty.const_.ptr.decay) := by
  obtain ⟨blkP, hbp, hbmP⟩ := hlive
  have hszEq : blkP.size = bmP.size := by rw [← hbmP]; rfl
  have hszU : sizeofTy prog.tags (.const_ u8Ty) = 1 :=
    sizeofTy_scalar prog.tags (rfl : scalarKind? (.const_ u8Ty) = some (.int .u8))
  have hkInt : (BitVec.ofInt IntKind.i32.bits (k : Int)).toInt = (k : Int) := by
    rw [BitVec.toInt_ofInt]
    simp only [IntKind.bits]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold applyBinary evalPtrAdd valAsInt?
  simp only [CTy.decay, CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte, IntKind.signed, hkInt, hbp,
    hszU, bind, Option.bind, Option.map]
  have hne0 : ((k : Int) == 0) = false := beq_false_of_ne (by omega)
  simp only [hne0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [int64_ofNat_toInt (by omega)]
  have hmax : (k : Int) * max 1 ((1 : Nat) : Int) = (k : Int) := by simp
  have hcast : (oP : Int) + (k : Int) = ((oP + k : Nat) : Int) := by omega
  have hlo : (0 : Int) ≤ ((oP + k : Nat) : Int) := by omega
  have hhi : ((oP + k : Nat) : Int) ≤ (blkP.size : Int) := by omega
  rw [hmax, hcast]
  simp only [hlo, hhi, decide_true, Bool.and_self, guard_true]
  rfl

private theorem pull_bytesAt_4 {A B C D E F G : PProp} :
    A ∗ (B ∗ (C ∗ (D ∗ (E ∗ F ∗ G)))) ⊢ E ∗ F ∗ (G ∗ A ∗ B ∗ C ∗ D) := by pcm_cancel

private theorem rot_slot_1of3 {A B C D E : PProp} :
    A ∗ (B ∗ (C ∗ (D ∗ E))) ⊢ A ∗ ((B ∗ C ∗ D) ∗ E) := by pcm_cancel

private theorem rot_slot_2of3 {A B C D E : PProp} :
    A ∗ (B ∗ (C ∗ (D ∗ E))) ⊢ B ∗ ((A ∗ C ∗ D) ∗ E) := by pcm_cancel

private theorem rot_slot_3of3 {A B C D E : PProp} :
    A ∗ (B ∗ (C ∗ (D ∗ E))) ⊢ C ∗ ((A ∗ B ∗ D) ∗ E) := by pcm_cancel

private theorem rot_case0_live {A B C D E F G : PProp} :
    A ∗ (B ∗ (C ∗ (D ∗ (E ∗ F ∗ G)))) ⊢ (E ∗ F) ∗ (G ∗ A ∗ B ∗ C ∗ D) := by pcm_cancel

private theorem rot_case0_inc {A B C D E F G H : PProp} :
    A ∗ (B ∗ (C ∗ ((D ∗ E ∗ pemp) ∗ (F ∗ G ∗ H)))) ⊢
    E ∗ (F ∗ G ∗ H ∗ A ∗ B ∗ C ∗ D) := by pcm_cancel

private theorem rot_case0_deref {E F G H A B C D : PProp} :
    E ∗ (F ∗ G ∗ H ∗ A ∗ B ∗ C ∗ D) ⊢
    F ∗ G ∗ (H ∗ E ∗ A ∗ B ∗ C ∗ D) := by pcm_cancel

private theorem rot_case0_trans {E F G H A B C D : PProp} :
    E ∗ (F ∗ G ∗ H ∗ A ∗ B ∗ C ∗ D) ⊢
    (F ∗ G ∗ H) ∗ (E ∗ A ∗ B ∗ C ∗ D) := by pcm_cancel

private theorem prep_get_memcpy {b1 b2 : BlockId} {bm1 bm2 : BlockMeta} {P D U Rloc B R : PProp} :
    P ∗ (D ∗ BlockInfo b1 bm1 ∗ U) ∗ (Rloc ∗ BlockInfo b2 bm2 ∗ B ∗ R) ⊢
    (P ∗ BlockInfo b1 bm1 ∗ BlockInfo b2 bm2 ∗ U ∗ B) ∗
    (D ∗ BlockInfo b1 bm1 ∗ BlockInfo b2 bm2 ∗ R ∗ Rloc) := by pcm_cancel

private theorem post_get_memcpy {b2 : BlockId} {bm2 : BlockMeta} {Q1 Q2 Raw1 Raw2 D BN R Rloc : PProp} :
    (Q1 ∗ Q2 ∗ Raw1 ∗ Raw2) ∗ (D ∗ BN ∗ BlockInfo b2 bm2 ∗ R ∗ Rloc) ⊢
    ((D ∗ BN ∗ Raw1) ∗ (BlockInfo b2 bm2 ∗ Raw2 ∗ R) ∗ BlockInfo b2 bm2 ∗ Rloc) ∗ (Q1 ∗ Q2) := by pcm_cancel

private theorem rot_second_pair {A B C D E : PProp} :
    A ∗ (B ∗ C) ∗ D ∗ E ⊢ B ∗ (C ∗ D ∗ A ∗ E) := by pcm_cancel

private theorem drop_third_blockInfo {A B C D : PProp} :
    A ∗ (B ∗ C ∗ D) ⊢ (A ∗ B ∗ D) ∗ C := by pcm_cancel

private theorem prep_get_uvarint {b : BlockId} {bm : BlockMeta} {P D U S1 S2 B1 B2 R : PProp} :
    P ∗ (D ∗ BlockInfo b bm ∗ U) ∗ ((S1 ∗ S2 ∗ pemp) ∗ B1 ∗ B2 ∗ R) ⊢
    (P ∗ B1 ∗ B2 ∗ (BlockInfo b bm ∗ U)) ∗ (D ∗ BlockInfo b bm ∗ R ∗ S1 ∗ S2) := by pcm_cancel

private theorem post_get_uvarint {PR B1 B2 D BN R S1 S2 : PProp} :
    (PR ∗ B2 ∗ B1) ∗ D ∗ BN ∗ R ∗ S1 ∗ S2 ⊢
    (D ∗ BN ∗ PR) ∗ (B1 ∗ B2 ∗ R) ∗ S1 ∗ S2 := by pcm_cancel

private theorem rot_case0_ne {P R1 S R2 : PProp} :
    (P ∗ R1) ∗ (S ∗ R2) ⊢ S ∗ P ∗ (R1 ∗ R2) := by pcm_cancel

private theorem rot_case0_ne_raw {S B P R : PProp} :
    S ∗ B ∗ P ∗ R ⊢ S ∗ P ∗ (B ∗ R) := by pcm_cancel

private theorem wp_switch_drop {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {bv : BitVec IntKind.i32.bits} {ss : List CStmt} (idx : Nat) {mods : ModSet} {env : Env}
    {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (ht : findSwitchTarget bv.toInt (.block ss) = some (.block (.nop :: ss.drop idx)))
    (hk : WP prog cfg ext n (.running (.stmt (.block (.nop :: ss.drop idx))) env blks m os (.switchCont k)) Φ) :
    WP prog cfg ext n (.running (.expr (.ret (.rval (.int .i32 bv) (.int .i32)) []) (.switchScrut (.block ss)) mods) env blks m os k) Φ :=
  WP.of_det (by unfold stepDet valAsInt?; simp only [Option.bind, Option.map, IntKind.signed, ↓reduceIte, ht]) hk

private theorem encodeInt_u16_le2 (b0 b1 : UInt8) :
    Mem.encodeInt .u16 (BitVec.ofNat 16 (b0.toNat + b1.toNat * 256)) = [.byte b0, .byte b1] := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have hv : (BitVec.ofNat 16 (b0.toNat + b1.toNat * 256)).toNat = b0.toNat + b1.toNat * 256 := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b0.toNat + b1.toNat * 256 < 65536)]
  simp only [Mem.encodeInt, IntKind.bytes, IntKind.bits, List.range, List.range.loop,
    List.map, hv, Nat.mul_zero, Nat.mul_one, nat_shiftRight_eq_div, List.cons.injEq, MemByte.byte.injEq, and_true]
  refine ⟨?_, ?_⟩
  · apply uint8_eq_of_toNat; simp
  · apply uint8_eq_of_toNat; simp; omega

private theorem encodeInt_u32_le4 (b0 b1 b2 b3 : UInt8) :
    Mem.encodeInt .u32 (BitVec.ofNat 32 (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)) =
      [.byte b0, .byte b1, .byte b2, .byte b3] := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have ⟨e0, e1, e2, e3⟩ := le4_byte_extract _ _ _ _ h0 h1 h2 h3
  have hv : (BitVec.ofNat 32 (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)).toNat =
      b0.toNat + b1.toNat * 2^8 + b2.toNat * 2^16 + b3.toNat * 2^24 := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [Mem.encodeInt, IntKind.bytes, IntKind.bits, List.range, List.range.loop,
    List.map, hv, nat_shiftRight_eq_div, List.cons.injEq, MemByte.byte.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply uint8_eq_of_toNat; simp only [uint8_ofNat_toNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one, e0]; omega
  · apply uint8_eq_of_toNat; simp only [uint8_ofNat_toNat, Nat.mul_one, e1]; omega
  · apply uint8_eq_of_toNat; simp only [uint8_ofNat_toNat, show 8 * 2 = 16 from rfl, e2]; omega
  · apply uint8_eq_of_toNat; simp only [uint8_ofNat_toNat, show 8 * 3 = 24 from rfl, e3]; omega

private theorem encodeInt_u64_le8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    Mem.encodeInt .u64 (BitVec.ofNat 64
      (b0.toNat + b1.toNat * 2^8 + b2.toNat * 2^16 + b3.toNat * 2^24 +
       b4.toNat * 2^32 + b5.toNat * 2^40 + b6.toNat * 2^48 + b7.toNat * 2^56)) =
      [.byte b0, .byte b1, .byte b2, .byte b3, .byte b4, .byte b5, .byte b6, .byte b7] := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have h4 : b4.toNat < 256 := b4.toBitVec.isLt
  have h5 : b5.toNat < 256 := b5.toBitVec.isLt
  have h6 : b6.toNat < 256 := b6.toBitVec.isLt
  have h7 : b7.toNat < 256 := b7.toBitVec.isLt
  have ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := le8_byte_extract _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7
  have hv : (BitVec.ofNat 64
      (b0.toNat + b1.toNat * 2^8 + b2.toNat * 2^16 + b3.toNat * 2^24 +
       b4.toNat * 2^32 + b5.toNat * 2^40 + b6.toNat * 2^48 + b7.toNat * 2^56)).toNat =
      b0.toNat + b1.toNat * 2^8 + b2.toNat * 2^16 + b3.toNat * 2^24 +
      b4.toNat * 2^32 + b5.toNat * 2^40 + b6.toNat * 2^48 + b7.toNat * 2^56 := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [Mem.encodeInt, IntKind.bytes, IntKind.bits, List.range, List.range.loop,
    List.map, hv, nat_shiftRight_eq_div, List.cons.injEq, MemByte.byte.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply uint8_eq_of_toNat; simp only [uint8_ofNat_toNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one, e0]; exact Nat.mod_eq_of_lt h0
  · apply uint8_eq_of_toNat; simp only [uint8_ofNat_toNat, Nat.mul_one, e1]; exact Nat.mod_eq_of_lt h1
  · apply uint8_eq_of_toNat; simp only [uint8_ofNat_toNat, show 8 * 2 = 16 from rfl, e2]; exact Nat.mod_eq_of_lt h2
  · apply uint8_eq_of_toNat; simp only [uint8_ofNat_toNat, show 8 * 3 = 24 from rfl, e3]; exact Nat.mod_eq_of_lt h3
  · apply uint8_eq_of_toNat; simp only [uint8_ofNat_toNat, show 8 * 4 = 32 from rfl, e4]; exact Nat.mod_eq_of_lt h4
  · apply uint8_eq_of_toNat; simp only [uint8_ofNat_toNat, show 8 * 5 = 40 from rfl, e5]; exact Nat.mod_eq_of_lt h5
  · apply uint8_eq_of_toNat; simp only [uint8_ofNat_toNat, show 8 * 6 = 48 from rfl, e6]; exact Nat.mod_eq_of_lt h6
  · apply uint8_eq_of_toNat; simp only [uint8_ofNat_toNat, show 8 * 7 = 56 from rfl, e7]; exact Nat.mod_eq_of_lt h7

private theorem castVal_uint_self_get {m : Mem} {ty : CTy} {ik : IntKind}
    (hu : ty.unqual = .int ik) (hsig : ik.signed = false) (bv : BitVec ik.bits) :
    castVal m ty (.int ik bv) = some (.int ik bv) := by
  unfold castVal
  simp only [hu, CTy.unqual, CTy.isVoid, CTy.intKind?, hsig, ofIntCast, Bool.false_eq_true, ↓reduceIte,
    Option.some.injEq]
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  have hlt : bv.toNat < 2 ^ ik.bits := bv.isLt
  rw [← Int.natCast_emod, Nat.mod_eq_of_lt hlt, Int.toNat_natCast]

private theorem wp_stmt_andEq_u16 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {b : BlockId} {ty : CTy} {v : BitVec 16} {R : PProp} {F : Heaplet}
    {s1 : LitSuffix} {r1 : LitRadix} {o1 : Option String}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlook : env.lookup x = some (b, ty)) (hu : ty.unqual = .int .u16) (hnc : ty.isConst = false)
    (hs : PCMSt m (StackSlot prog.tags b ty (.int .u16 v) ∗ R) F)
    (hk : ∀ m', PCMSt m' (StackSlot prog.tags b ty (.int .u16 (v &&& 0x3FFF#16)) ∗ R) F →
      WP prog cfg ext n (.running (.stmt .nop) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.stmt (.expr (.assign .andEq (.var x) (.lit 0x3FFF .u32 s1 r1 o1)))) env blks m os k) Φ := by
  have hsk : scalarKind? ty = some (.int .u16) := by unfold scalarKind?; rw [hu]
  have hbin : applyBinary cfg prog.tags m .bitAnd (.int .u16 v) ty (.int .u32 (BitVec.ofInt 32 0x3FFF)) (.int .u32) =
      some (.int .u32 (BitVec.ofInt 32 (v.toNat : Int) &&& 0x3FFF#32), .int .u32) := by
    have hp : IntKind.u16.usualArith .u32 = .u32 := rfl
    unfold applyBinary evalIntBinary valAsInt?
    simp only [CTy.isPtr, CTy.unqual, hu, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      hp, IntKind.signed, IntKind.bits, bind, Option.bind, pure, Pure.pure]
    rfl
  have hcast : castVal m ty (.int .u32 (BitVec.ofInt 32 (v.toNat : Int) &&& 0x3FFF#32)) =
      some (.int .u16 (v &&& 0x3FFF#16)) := by
    unfold castVal
    simp only [hu, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, IntKind.bits, ofIntCast,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    congr 1; apply BitVec.eq_of_toNat_eq
    have hlt : v.toNat < 65536 := v.isLt
    simp only [BitVec.toNat_ofInt, BitVec.toNat_and, show (0x3FFF#32 : BitVec 32).toNat = 16383 from rfl,
      show (0x3FFF#16 : BitVec 16).toNat = 16383 from rfl,
      show (16383 : Nat) = 2 ^ 14 - 1 from rfl, nat_land_pow_sub_one]
    have : (v.toNat : Int) % ↑(2 ^ 32 : Nat) = (v.toNat : Int) := by omega
    rw [this, Int.toNat_natCast]; omega
  refine WP.of_det rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure]; rw [hlook]; rfl) ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.assign_op_stackSlot (bop := .bitAnd) rfl rfl hnc hsk rfl hs hbin hcast ?_
  intro m' hs'
  exact WP.of_det rfl (hk m' hs')

private theorem wp_stmt_andEq_u32 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {b : BlockId} {ty : CTy} {v : BitVec 32} {R : PProp} {F : Heaplet}
    {s1 : LitSuffix} {r1 : LitRadix} {o1 : Option String}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlook : env.lookup x = some (b, ty)) (hu : ty.unqual = .int .u32) (hnc : ty.isConst = false)
    (hs : PCMSt m (StackSlot prog.tags b ty (.int .u32 v) ∗ R) F)
    (hk : ∀ m', PCMSt m' (StackSlot prog.tags b ty (.int .u32 (v &&& 0x3FFFFFFF#32)) ∗ R) F →
      WP prog cfg ext n (.running (.stmt .nop) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.stmt (.expr (.assign .andEq (.var x) (.lit 0x3FFFFFFF .u32 s1 r1 o1)))) env blks m os k) Φ := by
  have hsk : scalarKind? ty = some (.int .u32) := by unfold scalarKind?; rw [hu]
  have hbin : applyBinary cfg prog.tags m .bitAnd (.int .u32 v) ty (.int .u32 (BitVec.ofInt 32 0x3FFFFFFF)) (.int .u32) =
      some (.int .u32 (v &&& 0x3FFFFFFF#32), .int .u32) := by
    have hp : IntKind.u32.usualArith .u32 = .u32 := rfl
    have hlt : v.toNat < 2 ^ 32 := v.isLt
    unfold applyBinary evalIntBinary valAsInt?
    simp only [CTy.isPtr, CTy.unqual, hu, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      hp, IntKind.signed, IntKind.bits, bind, Option.bind, pure, Pure.pure]
    change some (Val.int .u32 (BitVec.ofInt 32 (v.toNat : Int) &&& BitVec.ofInt 32 ((BitVec.ofInt 32 0x3FFFFFFF).toNat : Int)), CTy.int .u32) = _
    congr 2; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofInt]
    have : (v.toNat : Int) % ↑(2 ^ 32 : Nat) = (v.toNat : Int) := by omega
    rw [this, Int.toNat_natCast]; rfl
  refine WP.of_det rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure]; rw [hlook]; rfl) ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.assign_op_stackSlot (bop := .bitAnd) rfl rfl hnc hsk rfl hs hbin (castVal_uint_self_get hu rfl _) ?_
  intro m' hs'
  exact WP.of_det rfl (hk m' hs')

private theorem wp_stmt_andEq_u64 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {b : BlockId} {ty : CTy} {v : BitVec 64} {R : PProp} {F : Heaplet}
    {s1 : LitSuffix} {r1 : LitRadix} {o1 : Option String}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlook : env.lookup x = some (b, ty)) (hu : ty.unqual = .int .u64) (hnc : ty.isConst = false)
    (hs : PCMSt m (StackSlot prog.tags b ty (.int .u64 v) ∗ R) F)
    (hk : ∀ m', PCMSt m' (StackSlot prog.tags b ty (.int .u64 (v &&& 0x3FFFFFFFFFFFFFFF#64)) ∗ R) F →
      WP prog cfg ext n (.running (.stmt .nop) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.stmt (.expr (.assign .andEq (.var x) (.lit 0x3FFFFFFFFFFFFFFF .u64 s1 r1 o1)))) env blks m os k) Φ := by
  have hsk : scalarKind? ty = some (.int .u64) := by unfold scalarKind?; rw [hu]
  have hbin : applyBinary cfg prog.tags m .bitAnd (.int .u64 v) ty (.int .u64 (BitVec.ofInt 64 0x3FFFFFFFFFFFFFFF)) (.int .u64) =
      some (.int .u64 (v &&& 0x3FFFFFFFFFFFFFFF#64), .int .u64) := by
    have hp : IntKind.u64.usualArith .u64 = .u64 := rfl
    have hlt : v.toNat < 2 ^ 64 := v.isLt
    unfold applyBinary evalIntBinary valAsInt?
    simp only [CTy.isPtr, CTy.unqual, hu, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      hp, IntKind.signed, IntKind.bits, bind, Option.bind, pure, Pure.pure]
    change some (Val.int .u64 (BitVec.ofInt 64 (v.toNat : Int) &&& BitVec.ofInt 64 ((BitVec.ofInt 64 0x3FFFFFFFFFFFFFFF).toNat : Int)), CTy.int .u64) = _
    congr 2; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofInt]
    have : (v.toNat : Int) % ↑(2 ^ 64 : Nat) = (v.toNat : Int) := by omega
    rw [this, Int.toNat_natCast]; rfl
  refine WP.of_det rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure]; rw [hlook]; rfl) ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.assign_op_stackSlot (bop := .bitAnd) rfl rfl hnc hsk rfl hs hbin (castVal_uint_self_get hu rfl _) ?_
  intro m' hs'
  exact WP.of_det rfl (hk m' hs')

private theorem rot_second_varint {A B C D : PProp} :
    A ∗ (B ∗ C) ∗ D ⊢ B ∗ (A ∗ C ∗ D) := by pcm_cancel

private theorem live_of_bytesAt {m : Mem} {b : BlockId} {o : Nat} {bm : BlockMeta} {q : Frac}
    {bs : List UInt8} {R : PProp} {F : Heaplet}
    (hs : PCMSt m ((BlockInfo b bm ∗ BytesAt b o q bs) ∗ R) F) (hne : 0 < bs.length) :
    ∃ blk, m.blocks b = some blk ∧ BlockMeta.ofBlock blk = bm := by
  have hB : PCMSt m (BlockInfo b bm ∗ BytesAt b o q bs) F := hs.drop_right
  have hrb := PCMSt.readBytes (hs := hB.drop_left.conseq (psep_emp_right _).mpr) (by simpa using hne)
  unfold Mem.readBytes at hrb
  cases hmb : m.blocks b with
  | none => rw [hmb] at hrb; cases hrb
  | some blk => exact ⟨blk, rfl, pcmSt_blockInfo_meta hB.drop_right hmb⟩

private theorem pcm_full_raw_ne_raw {m : Mem} {b1 b2 o2 : Nat} {q : Frac} {bs1 bs2 : List MemByte}
    {R : PProp} {F : Heaplet} (ho : o2 < bs1.length) (hne : 0 < bs2.length)
    (hs : PCMSt m (PointsToRaw b1 0 Frac.full bs1 ∗ PointsToRaw b2 o2 q bs2 ∗ R) F) : b1 ≠ b2 := by
  intro heq; subst heq
  have h0 : PCMSt m (PointsToRaw b1 0 Frac.full bs1 ∗ PointsToRaw b1 o2 q bs2) F :=
    (hs.conseq (psep_assoc _ _ _).mpr).drop_right
  obtain ⟨_, ⟨h1, h2, hcompat, _, rfl, rfl⟩, _, _⟩ := h0
  have e1 : (Heaplet.bytesSlice b1 0 Frac.full bs1).bytes (b1, o2) = some (Frac.full, bs1[o2]'ho) := by
    simp [Heaplet.bytesSlice, ho]
  have e2 : (Heaplet.bytesSlice b1 o2 q bs2).bytes (b1, o2) = some (q, bs2[0]'hne) := by
    simp [Heaplet.bytesSlice, hne]
  have hc := (hcompat.1 (b1, o2) Frac.full _ q _ e1 e2).1
  simp only [Frac.Compat, Frac.full] at hc; have := q.numPos; omega

private theorem stackSlot_ptr_ne_raw {tags : TypeEnv} {m : Mem} {b1 b2 o2 : Nat}
    {el : CTy} {v : Val} {bm2 : BlockMeta} {q : Frac} {bs2 : List MemByte}
    {R : PProp} {F : Heaplet} (hhi : o2 + 1 ≤ bm2.size) (hne : 0 < bs2.length)
    (hs : PCMSt m (StackSlot tags b1 (.ptr el) v ∗ BlockInfo b2 bm2 ∗ PointsToRaw b2 o2 q bs2 ∗ R) F) :
    b1 ≠ b2 := by
  intro heq; subst heq
  unfold StackSlot at hs
  obtain ⟨bm1, hs1⟩ := PCMSt.elim_exists_sep hs
  obtain ⟨⟨_, _, hsz1, _⟩, hs2⟩ := (hs1.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hs3 : PCMSt m ((BlockInfo b1 bm1 ∗ BlockInfo b1 bm2) ∗
      (PointsTo tags b1 0 Frac.full (CTy.ptr el).stripConst v ∗ PointsToRaw b1 o2 q bs2 ∗ Dealloc b1 bm1.size .stack ∗ R)) F :=
    hs2.conseq (by pcm_cancel)
  have hs4 := hs3.conseq (psep_mono_left (BlockInfo_agree b1 bm1 bm2))
  obtain ⟨hbm, hs5⟩ := (hs4.conseq (psep_assoc _ _ _).mp).elim_pure_left
  subst hbm
  have hsP : PCMSt m (PointsTo tags b1 0 Frac.full (CTy.ptr el).stripConst v ∗ PointsToRaw b1 o2 q bs2 ∗ (BlockInfo b1 bm1 ∗ Dealloc b1 bm1.size .stack ∗ R)) F :=
    hs5.conseq (by pcm_cancel)
  unfold PointsTo at hsP
  obtain ⟨bm1', hsP1⟩ := PCMSt.elim_exists_sep hsP
  obtain ⟨bs1, hsP2⟩ := PCMSt.elim_exists_sep hsP1
  obtain ⟨⟨henc, _, _⟩, hsP3⟩ := (hsP2.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hlen1 : bs1.length = 8 := by
    have h1 := encodeTyped?_length tags henc
    have h2 : sizeofTy tags (CTy.ptr el).stripConst = 8 := sizeofTy_scalar tags (rfl : scalarKind? (CTy.ptr el).stripConst = some .ptr)
    omega
  have hsz1' : bm1.size = 8 := by
    have h2 : sizeofTy tags (.ptr el) = 8 := sizeofTy_scalar tags (rfl : scalarKind? (.ptr el) = some .ptr)
    omega
  have hrotRaw : ∀ {A B C D : PProp}, (A ∗ B) ∗ C ∗ D ⊢ B ∗ C ∗ (A ∗ D) := fun {_ _ _ _} => by pcm_cancel
  exact pcm_full_raw_ne_raw (by omega) hne (hsP3.conseq hrotRaw) rfl

private theorem stackSlot_ptr_ne_pointsToAny {tags : TypeEnv} {m : Mem} {b1 b2 o2 : Nat}
    {el : CTy} {ik : IntKind} {v : Val} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (StackSlot tags b1 (.ptr el) v ∗ PointsToAny tags b2 o2 (.int ik) ∗ R) F) :
    b1 ≠ b2 := by
  have hs' : PCMSt m (PointsToAny tags b2 o2 (.int ik) ∗ StackSlot tags b1 (.ptr el) v ∗ R) F :=
    hs.conseq (by pcm_cancel)
  unfold PointsToAny at hs'
  obtain ⟨bm2, hs'⟩ := PCMSt.elim_exists_sep hs'
  obtain ⟨⟨_, _, hsz2⟩, hs'⟩ := (hs'.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hszPos : 0 < sizeofTy tags (.int ik) := by
    rw [sizeofTy_scalar tags (rfl : scalarKind? (.int ik) = some (.int ik))]
    cases ik <;> decide
  have hsU : PCMSt m (Uninit b2 o2 (sizeofTy tags (.int ik)) ∗ (StackSlot tags b1 (.ptr el) v ∗ BlockInfo b2 bm2 ∗ R)) F :=
    hs'.conseq (by pcm_cancel)
  unfold Uninit UninitFrac at hsU
  obtain ⟨bs2, hsU⟩ := PCMSt.elim_exists_sep hsU
  obtain ⟨hlen2, hsU⟩ := (hsU.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hrotU : ∀ {A B C D : PProp}, A ∗ (B ∗ C ∗ D) ⊢ B ∗ C ∗ A ∗ D := fun {_ _ _ _} => by pcm_cancel
  exact stackSlot_ptr_ne_raw (by omega) (by omega) (hsU.conseq hrotU)

theorem get_uvarint_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfnMemcpy : prog.fns "memcpy" = none)
    (hprotoMemcpy : prog.fnProtos "memcpy" = some (.ptr .void, [.ptr .void, .ptr (.const_ .void), .typedef "size_t" (.int .u64)], false))
    (hlookMemcpy : (prog.fnStatics "nghttp3_get_uvarint" ++ prog.globalEnv).lookup "memcpy" = none)
    (henum : enumConst? prog.tags "memcpy" = none)
    (hextMemcpy : ∀ args m os out, ext "memcpy" args m os out ↔ Libc.ExtStep "memcpy" args m os out) :
    PCMBodyValid prog cfg ext n "nghttp3_get_uvarint" convTU_fn_nghttp3_get_uvarint (getUvarintSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨bd, oD, bp, oP, bmP, q, bs, Rdest, Rafter⟩
  have ⟨⟨hargs, ⟨b0, hhead, hblen⟩, hlimD, hszP, hlimP, htrans, hliveAfter⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2
  subst ha1 ha2
  cases bs with
  | nil => cases hhead
  | cons b0' rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    -- Step `.block`, 3 local decls (`n16`, `n32`, `n64`), `switch (*p >> 6)` up to `*p` deref, then read head byte via `WP.deref_read_bytesAt_u8`!
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_; pcm_step; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_; pcm_step; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_; pcm_step; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure rfl ?_
    refine WP.of_exprPure rfl ?_
    pcm_step
    refine WP.deref_read_bytesAt_u8 (b := bp) (o := oP) (i := 0) (bm := bmP) (q := q) (bs := b0' :: rest)
      rfl rfl (Nat.zero_lt_succ _) rfl (_hSt.conseq pull_bytesAt_4) ?_
    refine WP.of_exprPure rfl ?_
    refine WP.of_exprPure rfl ?_
    have hshr6 : applyBinary cfg prog.tags _m .shr (.int .u8 (BitVec.ofNat 8 b0'.toNat)) (.int .u8)
        (.int .i32 (BitVec.ofInt 32 6)) (.int .i32) =
        some (.int .i32 ((BitVec.ofInt 32 ((BitVec.ofNat 8 b0'.toNat).toNat : Int)).sshiftRight 6), .int .i32) := by
      have hp : IntKind.u8.promote = .i32 := rfl
      have h6 : (BitVec.ofInt 32 6).toInt = 6 := by decide
      unfold applyBinary evalIntBinary valAsInt?
      simp only [CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        hp, IntKind.signed, IntKind.bits, h6, bind, Option.bind, pure, Pure.pure]
      rfl
    refine WP.of_exprPure (by dsimp only [stepExprPure]; exact congrArg (Option.map _) hshr6) ?_
    have hlt0 : b0'.toNat < 256 := b0'.toBitVec.isLt
    have hshr : ((BitVec.ofInt 32 ((BitVec.ofNat 8 b0'.toNat).toNat : Int)).sshiftRight 6).toInt = ((b0'.toNat / 64 : Nat) : Int) := by
      have hb0n : (BitVec.ofNat 8 b0'.toNat).toNat = b0'.toNat := Nat.mod_eq_of_lt hlt0
      rw [hb0n]
      have h32 : (BitVec.ofInt 32 (b0'.toNat : Int)).toNat = b0'.toNat := by rw [BitVec.toNat_ofInt]; omega
      have hmsb : (BitVec.ofInt 32 (b0'.toNat : Int)).msb = false := by
        rw [BitVec.msb_eq_decide, h32]; exact decide_eq_false (by omega)
      rw [BitVec.sshiftRight_eq_of_msb_false hmsb, BitVec.toInt_eq_toNat_of_lt]
      · simp only [BitVec.toNat_ushiftRight, h32, nat_shiftRight_eq_div]
      · simp only [BitVec.toNat_ushiftRight, h32, nat_shiftRight_eq_div]; omega
    rcases uvarintLen_cases b0' with ⟨hq, hlen⟩ | ⟨hq, hlen⟩ | ⟨hq, hlen⟩ | ⟨hq, hlen⟩
    · -- CASE 0: 1-byte varint
      rw [hlen] at hblen; rw [hblen] at hszP hlimP
      cases rest with
      | cons _ _ => simp at hblen
      | nil =>
        have hscrut : ((BitVec.ofInt 32 ((BitVec.ofNat 8 b0'.toNat).toNat : Int)).sshiftRight 6) = 0#32 := by
          apply BitVec.eq_of_toInt_eq; rw [hshr, hq]; rfl
        rw [hscrut]
        refine wp_switch_drop 1 rfl ?_
        dsimp only [List.drop]
        pcm_steps
        have hliveP := live_of_bytesAt (_hSt.conseq rot_case0_live) (Nat.zero_lt_succ _)
        refine WP.incDec_ptr_byte (op := .postInc) (b := bp) (o := oP) (bm := bmP) (el := .const_ u8Ty)
          (Or.inr rfl) rfl rfl (sizeofTy_scalar prog.tags (rfl : scalarKind? u8Ty.const_ = some (.int .u8)))
          ?_ hszP hliveP (_hSt.conseq rot_case0_inc) ?_
        · rfl
        intro m1 _hSt1
        have hneBP : _ ≠ bp := stackSlot_ptr_ne_raw (bs2 := [.byte b0']) (by omega) (Nat.zero_lt_succ _)
          (_hSt1.conseq (by unfold BytesAt; exact Entails.refl _))
        refine WP.deref_read_bytesAt_u8 (b := bp) (o := oP) (i := 0) (bm := bmP) (q := q) (bs := [b0'])
          rfl rfl (Nat.zero_lt_succ _) (by simp [ModSet.conflicts, hneBP]) (_hSt1.conseq rot_case0_deref) ?_
        have _hSt2 := (_hSt1.conseq rot_case0_trans).conseq (psep_mono_left htrans)
        have hneBD : _ ≠ bd := stackSlot_ptr_ne_pointsToAny (_hSt2.conseq rot_case0_ne)
        have hval0 : (uvarintVal [b0']).toBitVec = BitVec.ofNat 64 b0'.toNat := get_uvarint_case0_val b0' hq
        have hcast0 : castVal m1 u64Ty (.int .u8 (BitVec.ofNat 8 b0'.toNat)) =
            some (.int .u64 (uvarintVal [b0']).toBitVec) := by
          rw [hval0]; unfold castVal
          simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, IntKind.bits, ofIntCast,
            Bool.false_eq_true, ↓reduceIte, Option.some.injEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt0]
          rfl
        refine WP.assign_pointsToAny (ty := .int .u64) rfl rfl rfl (by simp [ModSet.conflicts, hneBD]) hcast0 (_hSt2.conseq (psep_assoc _ _ _).mp) ?_
        intro m2 _hSt3
        pcm_steps
    · -- CASE 1: 2-byte varint
      rw [hlen] at hblen; rw [hblen] at hszP hlimP
      rcases rest with _ | ⟨b1, _ | _⟩ <;> try (simp at hblen)
      have hscrut : ((BitVec.ofInt 32 ((BitVec.ofNat 8 b0'.toNat).toNat : Int)).sshiftRight 6) = 1#32 := by
        apply BitVec.eq_of_toInt_eq; rw [hshr, hq]; rfl
      rw [hscrut]
      refine wp_switch_drop 4 rfl ?_
      dsimp only [List.drop]
      pcm_steps
      have _hStN := (_hSt.conseq rot_slot_3of3).conseq (psep_mono_left (stackSlotUninit_int_unpack (ik := .u16) rfl))
      obtain ⟨bm16, _hStN⟩ := PCMSt.elim_exists_sep _hStN
      obtain ⟨⟨hrw16, hkd16, hsz16, hal16⟩, _hStN⟩ := (_hStN.conseq (psep_assoc _ _ _).mp).elim_pure_left
      dsimp only [IntKind.bytes, IntKind.bits, BytesAt, List.map] at _hStN
      have hD : ∀ b, BlockInfo b bm16 ⊢ pexists fun bm => ⌜bm.perm = .rw ∧ 0 + 2 ≤ bm.size⌝ ∗ BlockInfo b bm :=
        fun b => pexists_intro bm16 (psep_pure_intro_left ⟨hrw16, by rw [hsz16]; decide⟩ (Entails.refl _))
      have hS : BlockInfo bp bmP ⊢ pexists fun bm => ⌜oP + 2 ≤ bm.size⌝ ∗ BlockInfo bp bm :=
        pexists_intro bmP (psep_pure_intro_left hszP (Entails.refl _))
      refine WP.call_args_pcm (S := ngMemcpySpec) (_, 0, bp, oP, q, [.byte b0', .byte b1])
        (ngMemcpy_valid hfnMemcpy hextMemcpy n) ?_ ?_
        (_hStN.conseq ((psep_pure_intro_left ⟨rfl, Nat.zero_lt_succ _, by simp [ptrDiffLimit_val], hlimP⟩ (Entails.refl _)).trans
          (prep_get_memcpy.trans (psep_mono_left (psep_mono_right (psep_mono (hD _) (psep_mono_left hS)))))))
        trivial ?_
      · rfl
      · simp [ngMemcpySpec, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, IntKind.bits, ofIntCast]
      intro rv m1 os1 _hStPost _
      dsimp only [ngMemcpySpec] at _hStPost
      obtain ⟨hrv, _hSt1⟩ := (_hStPost.conseq (psep_assoc _ _ _).mp).elim_pure_left; subst hrv
      let v16 : BitVec 16 := BitVec.ofNat 16 (b0'.toNat + b1.toNat * 256)
      have hpack16 : ∀ b, Dealloc b 2 .stack ∗ BlockInfo b bm16 ∗ PointsToRaw b 0 Frac.full [.byte b0', .byte b1] ⊢
          StackSlot prog.tags b (.typedef "uint16_t" (.int .u16)) (.int .u16 v16) := fun b => by
        rw [← encodeInt_u16_le2 b0' b1]; exact stackSlot_int_pack rfl hrw16 hkd16 hsz16 hal16
      have _hSt1' := (_hSt1.conseq (post_get_memcpy.trans (psep_mono_left (psep_mono (hpack16 _) (by dsimp only [BytesAt, List.map] at htrans; exact psep_mono_left htrans))))).drop_right
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine wp_stmt_assign_bswap16 rfl rfl rfl rfl _hSt1' ?_
      intro m1' _hSt1'
      refine WP.of_det rfl ?_
      refine wp_stmt_andEq_u16 rfl rfl rfl _hSt1' ?_
      intro m1'' _hSt1''
      pcm_steps
      have hval1 : (bswap16BV v16 &&& 0x3FFF#16).toNat = (uvarintVal [b0', b1]).toNat :=
        get_uvarint_case1_val b0' b1
      have hcast1 : castVal m1'' u64Ty (.int .u16 (bswap16BV v16 &&& 0x3FFF#16)) =
          some (.int .u64 (uvarintVal [b0', b1]).toBitVec) := by
        unfold castVal
        simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, IntKind.bits, ofIntCast,
          Bool.false_eq_true, ↓reduceIte, Option.some.injEq, hval1]
        congr 1; apply BitVec.eq_of_toNat_eq
        have hlt64 : (uvarintVal [b0', b1]).toNat < 2 ^ 64 := (uvarintVal [b0', b1]).toBitVec.isLt
        have : ((uvarintVal [b0', b1]).toNat : Int) % ↑(2 ^ 64 : Nat) = ((uvarintVal [b0', b1]).toNat : Int) := by omega
        simp only [BitVec.toNat_ofInt, this, Int.toNat_natCast]; rfl
      refine WP.assign_pointsToAny (ty := .int .u64) rfl rfl rfl rfl hcast1 (_hSt1''.conseq rot_second_pair) ?_
      intro m2 _hSt2
      pcm_steps
      have hliveP2 := live_bp_after_write hliveAfter (Nat.zero_lt_succ _) _hSt2
      refine WP.of_exprPure (by dsimp only [stepExprPure]; exact congrArg (Option.map _) (applyBinary_add_const_u8 (by decide) (by decide) hszP hlimP hliveP2)) ?_
      have _hSt3 := (_hSt2.conseq drop_third_blockInfo).drop_right
      pcm_steps
    · -- CASE 2: 4-byte varint
      rw [hlen] at hblen; rw [hblen] at hszP hlimP
      rcases rest with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩ <;> try (simp at hblen)
      have hscrut : ((BitVec.ofInt 32 ((BitVec.ofNat 8 b0'.toNat).toNat : Int)).sshiftRight 6) = 2#32 := by
        apply BitVec.eq_of_toInt_eq; rw [hshr, hq]; rfl
      rw [hscrut]
      refine wp_switch_drop 10 rfl ?_
      dsimp only [List.drop]
      pcm_steps
      have _hStN := (_hSt.conseq rot_slot_2of3).conseq (psep_mono_left (stackSlotUninit_int_unpack (ik := .u32) rfl))
      obtain ⟨bm32, _hStN⟩ := PCMSt.elim_exists_sep _hStN
      obtain ⟨⟨hrw32, hkd32, hsz32, hal32⟩, _hStN⟩ := (_hStN.conseq (psep_assoc _ _ _).mp).elim_pure_left
      dsimp only [IntKind.bytes, IntKind.bits, BytesAt, List.map] at _hStN
      have hD : ∀ b, BlockInfo b bm32 ⊢ pexists fun bm => ⌜bm.perm = .rw ∧ 0 + 4 ≤ bm.size⌝ ∗ BlockInfo b bm :=
        fun b => pexists_intro bm32 (psep_pure_intro_left ⟨hrw32, by rw [hsz32]; decide⟩ (Entails.refl _))
      have hS : BlockInfo bp bmP ⊢ pexists fun bm => ⌜oP + 4 ≤ bm.size⌝ ∗ BlockInfo bp bm :=
        pexists_intro bmP (psep_pure_intro_left hszP (Entails.refl _))
      refine WP.call_args_pcm (S := ngMemcpySpec) (_, 0, bp, oP, q, [.byte b0', .byte b1, .byte b2, .byte b3])
        (ngMemcpy_valid hfnMemcpy hextMemcpy n) ?_ ?_
        (_hStN.conseq ((psep_pure_intro_left ⟨rfl, Nat.zero_lt_succ _, by simp [ptrDiffLimit_val], hlimP⟩ (Entails.refl _)).trans
          (prep_get_memcpy.trans (psep_mono_left (psep_mono_right (psep_mono (hD _) (psep_mono_left hS)))))))
        trivial ?_
      · rfl
      · simp [ngMemcpySpec, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, IntKind.bits, ofIntCast]
      intro rv m1 os1 _hStPost _
      dsimp only [ngMemcpySpec] at _hStPost
      obtain ⟨hrv, _hSt1⟩ := (_hStPost.conseq (psep_assoc _ _ _).mp).elim_pure_left; subst hrv
      let v32 : BitVec 32 := BitVec.ofNat 32 (b0'.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)
      have hpack32 : ∀ b, Dealloc b 4 .stack ∗ BlockInfo b bm32 ∗ PointsToRaw b 0 Frac.full [.byte b0', .byte b1, .byte b2, .byte b3] ⊢
          StackSlot prog.tags b (.typedef "uint32_t" (.int .u32)) (.int .u32 v32) := fun b => by
        rw [← encodeInt_u32_le4 b0' b1 b2 b3]; exact stackSlot_int_pack rfl hrw32 hkd32 hsz32 hal32
      have _hSt1' := (_hSt1.conseq (post_get_memcpy.trans (psep_mono_left (psep_mono (hpack32 _) (by dsimp only [BytesAt, List.map] at htrans; exact psep_mono_left htrans))))).drop_right
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine wp_stmt_assign_bswap32 rfl rfl rfl _hSt1' ?_
      intro m1' _hSt1'
      refine WP.of_det rfl ?_
      refine wp_stmt_andEq_u32 rfl rfl rfl _hSt1' ?_
      intro m1'' _hSt1''
      pcm_steps
      have hval2 : (bswap32BV v32 &&& 0x3FFFFFFF#32).toNat = (uvarintVal [b0', b1, b2, b3]).toNat :=
        get_uvarint_case2_val b0' b1 b2 b3
      have hcast2 : castVal m1'' u64Ty (.int .u32 (bswap32BV v32 &&& 0x3FFFFFFF#32)) =
          some (.int .u64 (uvarintVal [b0', b1, b2, b3]).toBitVec) := by
        unfold castVal
        simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, IntKind.bits, ofIntCast,
          Bool.false_eq_true, ↓reduceIte, Option.some.injEq, hval2]
        congr 1; apply BitVec.eq_of_toNat_eq
        have hlt64 : (uvarintVal [b0', b1, b2, b3]).toNat < 2 ^ 64 := (uvarintVal [b0', b1, b2, b3]).toBitVec.isLt
        have : ((uvarintVal [b0', b1, b2, b3]).toNat : Int) % ↑(2 ^ 64 : Nat) = ((uvarintVal [b0', b1, b2, b3]).toNat : Int) := by omega
        simp only [BitVec.toNat_ofInt, this, Int.toNat_natCast]; rfl
      refine WP.assign_pointsToAny (ty := .int .u64) rfl rfl rfl rfl hcast2 (_hSt1''.conseq rot_second_pair) ?_
      intro m2 _hSt2
      pcm_steps
      have hliveP2 := live_bp_after_write hliveAfter (Nat.zero_lt_succ _) _hSt2
      refine WP.of_exprPure (by dsimp only [stepExprPure]; exact congrArg (Option.map _) (applyBinary_add_const_u8 (by decide) (by decide) hszP hlimP hliveP2)) ?_
      have _hSt3 := (_hSt2.conseq drop_third_blockInfo).drop_right
      pcm_steps
    · -- CASE 3: 8-byte varint
      rw [hlen] at hblen; rw [hblen] at hszP hlimP
      rcases rest with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hblen)
      have hscrut : ((BitVec.ofInt 32 ((BitVec.ofNat 8 b0'.toNat).toNat : Int)).sshiftRight 6) = 3#32 := by
        apply BitVec.eq_of_toInt_eq; rw [hshr, hq]; rfl
      rw [hscrut]
      refine wp_switch_drop 16 rfl ?_
      dsimp only [List.drop]
      pcm_steps
      have _hStN := (_hSt.conseq rot_slot_1of3).conseq (psep_mono_left (stackSlotUninit_int_unpack (ik := .u64) rfl))
      obtain ⟨bm64, _hStN⟩ := PCMSt.elim_exists_sep _hStN
      obtain ⟨⟨hrw64, hkd64, hsz64, hal64⟩, _hStN⟩ := (_hStN.conseq (psep_assoc _ _ _).mp).elim_pure_left
      dsimp only [IntKind.bytes, IntKind.bits, BytesAt, List.map] at _hStN
      let raw8 : List MemByte := [.byte b0', .byte b1, .byte b2, .byte b3, .byte b4, .byte b5, .byte b6, .byte b7]
      have hD : ∀ b, BlockInfo b bm64 ⊢ pexists fun bm => ⌜bm.perm = .rw ∧ 0 + 8 ≤ bm.size⌝ ∗ BlockInfo b bm :=
        fun b => pexists_intro bm64 (psep_pure_intro_left ⟨hrw64, by rw [hsz64]; decide⟩ (Entails.refl _))
      have hS : BlockInfo bp bmP ⊢ pexists fun bm => ⌜oP + 8 ≤ bm.size⌝ ∗ BlockInfo bp bm :=
        pexists_intro bmP (psep_pure_intro_left hszP (Entails.refl _))
      refine WP.call_args_pcm (S := ngMemcpySpec) (_, 0, bp, oP, q, raw8)
        (ngMemcpy_valid hfnMemcpy hextMemcpy n) ?_ ?_
        (_hStN.conseq ((psep_pure_intro_left ⟨rfl, Nat.zero_lt_succ _, by simp [raw8, ptrDiffLimit_val], hlimP⟩ (Entails.refl _)).trans
          (prep_get_memcpy.trans (psep_mono_left (psep_mono_right (psep_mono (hD _) (by dsimp only [raw8]; exact psep_mono_left hS)))))))
        trivial ?_
      · rfl
      · simp [ngMemcpySpec, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, IntKind.bits, ofIntCast, raw8]
      intro rv m1 os1 _hStPost _
      dsimp only [ngMemcpySpec] at _hStPost
      obtain ⟨hrv, _hSt1⟩ := (_hStPost.conseq (psep_assoc _ _ _).mp).elim_pure_left; subst hrv
      let v64 : BitVec 64 := BitVec.ofNat 64
        (b0'.toNat + b1.toNat * 2^8 + b2.toNat * 2^16 + b3.toNat * 2^24 +
         b4.toNat * 2^32 + b5.toNat * 2^40 + b6.toNat * 2^48 + b7.toNat * 2^56)
      have hpack64 : ∀ b, Dealloc b 8 .stack ∗ BlockInfo b bm64 ∗ PointsToRaw b 0 Frac.full raw8 ⊢
          StackSlot prog.tags b u64Ty (.int .u64 v64) := fun b => by
        rw [show raw8 = Mem.encodeInt .u64 v64 from (encodeInt_u64_le8 b0' b1 b2 b3 b4 b5 b6 b7).symm]
        exact stackSlot_int_pack rfl hrw64 hkd64 hsz64 hal64
      have _hSt1' := (_hSt1.conseq (post_get_memcpy.trans (psep_mono_left (psep_mono (hpack64 _) (by dsimp only [BytesAt, List.map] at htrans; exact psep_mono_left htrans))))).drop_right
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine wp_stmt_assign_bswap64 rfl rfl rfl _hSt1' ?_
      intro m1' _hSt1'
      refine WP.of_det rfl ?_
      refine wp_stmt_andEq_u64 rfl rfl rfl _hSt1' ?_
      intro m1'' _hSt1''
      have hval3 : (bswap64BV v64 &&& 0x3FFFFFFFFFFFFFFF#64) = (uvarintVal [b0', b1, b2, b3, b4, b5, b6, b7]).toBitVec := by
        apply BitVec.eq_of_toNat_eq; exact get_uvarint_case3_val b0' b1 b2 b3 b4 b5 b6 b7
      rw [hval3] at _hSt1''
      pcm_steps
      refine WP.assign_pointsToAny (ty := .int .u64) rfl rfl rfl rfl (castVal_uint_self_get (by rfl) rfl _) (_hSt1''.conseq rot_second_pair) ?_
      intro m2 _hSt2
      pcm_steps
      have hliveP2 := live_bp_after_write hliveAfter (Nat.zero_lt_succ _) _hSt2
      refine WP.of_exprPure (by dsimp only [stepExprPure]; exact congrArg (Option.map _) (applyBinary_add_const_u8 (by decide) (by decide) hszP hlimP hliveP2)) ?_
      have _hSt3 := (_hSt2.conseq drop_third_blockInfo).drop_right
      pcm_steps

/-! ### 3.8 `nghttp3_get_varint` (Public API — Calls `nghttp3_get_uvarint(&n, p)`) -/

def getVarintSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := convTU_fn_nghttp3_get_varint.params.map (·.ty)
  retTy := convTU_fn_nghttp3_get_varint.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockMeta × Frac × List UInt8 × PProp × PProp
  pre := fun g args =>
    let (bd, oD, bp, oP, bmP, q, bs, Rdest, Rafter) := g
    ⌜args = [.ptr bd (Int64.ofInt (oD : Int)), .ptr bp (Int64.ofInt (oP : Int))] ∧
      (∃ b0, bs.head? = some b0 ∧ bs.length = uvarintLen b0) ∧
      oD + 8 < ptrDiffLimit ∧ oP + bs.length ≤ bmP.size ∧ oP + bs.length < ptrDiffLimit ∧
      (BlockInfo bp bmP ∗ BytesAt bp oP q bs ∗ Rdest ⊢ PointsToAny tags bd oD (.int .i64) ∗ Rafter)⌝ ∗
    BlockInfo bp bmP ∗ BytesAt bp oP q bs ∗ Rdest
  post := fun g _ rv =>
    let (bd, oD, bp, oP, _, _, bs, _, Rafter) := g
    ⌜rv = .ptr bp (Int64.ofInt ((oP + bs.length : Nat) : Int))⌝ ∗
    PointsToRW tags bd oD (.int .i64) (.int .i64 (uvarintVal bs).toBitVec) ∗ Rafter

theorem get_varint_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hGetU : PCMFnValid prog cfg ext n "nghttp3_get_uvarint" (getUvarintSpec prog.tags))
    (hprotoGetU : prog.fnProtos "nghttp3_get_uvarint" = some (.ptr (.const_ u8Ty), [.ptr u64Ty, .ptr (.const_ u8Ty)], false))
    (hlookGetU : (prog.fnStatics "nghttp3_get_varint" ++ prog.globalEnv).lookup "nghttp3_get_uvarint" = none)
    (henum : enumConst? prog.tags "nghttp3_get_uvarint" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_get_varint" convTU_fn_nghttp3_get_varint (getVarintSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨bd, oD, bp, oP, bmP, q, bs, Rdest, Rafter⟩
  have ⟨⟨hargs, hvar, hlimD, hszP, hlimP, htrans⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2
  subst ha1 ha2
  pcm_steps
  -- Convert `StackSlotUninit bn u64Ty` into `Dealloc bn 8 .stack ∗ PointsToAny prog.tags bn 0 (.int .u64)`!
  have _hStN := _hSt.conseq (psep_mono_left (stackSlotUninit_int_unpack (ik := .u64) rfl))
  obtain ⟨bmN, _hStN⟩ := PCMSt.elim_exists_sep _hStN
  obtain ⟨⟨hrwN, hkdN, hszN, halN⟩, _hStN⟩ := (_hStN.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hAnyN : ∀ b, BlockInfo b bmN ∗ Uninit b 0 8 ⊢ PointsToAny prog.tags b 0 (.int .u64) := fun b => by
    unfold PointsToAny
    rw [sizeofTy_scalar prog.tags (rfl : scalarKind? (.int .u64) = some (.int .u64)),
        alignofTy_scalar prog.tags (rfl : scalarKind? (.int .u64) = some (.int .u64))]
    refine pexists_intro bmN (psep_pure_intro_left ⟨hrwN,
      by change (bmN.baseAddr.toNat + 0) % 8 = 0; simpa [IntKind.align, IntKind.bytes, IntKind.bits] using halN,
      by change 0 + 8 ≤ bmN.size; simp [IntKind.bytes, IntKind.bits] at hszN; omega⟩ (Entails.refl _))
  have htr : ∀ b, BlockInfo bp bmP ∗ BytesAt bp oP q bs ∗ PointsToAny prog.tags b 0 (.int .u64) ⊢
      PointsToAny prog.tags b 0 (.int .u64) ∗ (BytesAt bp oP q bs ∗ BlockInfo bp bmP) := fun _ => by pcm_cancel
  refine WP.call_args_pcm (S := getUvarintSpec prog.tags)
    (_, 0, bp, oP, bmP, q, bs, PointsToAny prog.tags _ 0 (.int .u64), BytesAt bp oP q bs ∗ BlockInfo bp bmP)
    hGetU rfl
    (by simp [getUvarintSpec, convTU_fn_nghttp3_get_uvarint, coerceCallArgs, castVal, CTy.decay, CTy.unqual, CTy.isVoid, CTy.intKind?])
    (_hStN.conseq ((psep_pure_intro_left ⟨rfl, hvar, by simp [ptrDiffLimit_val], hszP, hlimP, htr _, Or.inr ⟨BlockInfo bp bmP, rfl⟩⟩ (Entails.refl _)).trans
      (prep_get_uvarint.trans (psep_mono_left (psep_mono_right (psep_mono_right (psep_mono_right (hAnyN _))))))))
    trivial ?_
  intro rv m1 os1 _hStPost _
  dsimp only [getUvarintSpec] at _hStPost
  obtain ⟨hrv, _hSt1⟩ := (_hStPost.conseq (psep_assoc _ _ _).mp).elim_pure_left; subst hrv
  have hpackN : ∀ b, Dealloc b IntKind.u64.bytes .stack ∗ BlockInfo b bmN ∗ PointsToRW prog.tags b 0 (.int .u64) (.int .u64 (uvarintVal bs).toBitVec) ⊢
      StackSlot prog.tags b u64Ty (.int .u64 (uvarintVal bs).toBitVec) := fun b => by
    unfold PointsToRW StackSlot
    refine (psep_mono_right (psep_exists_right _ _).mp).trans ((psep_exists_right _ _).mp.trans (pexists_elim fun bm' => ?_))
    have hpeel : Dealloc b IntKind.u64.bytes .stack ∗ BlockInfo b bmN ∗ (⌜bm'.perm = .rw⌝ ∗ BlockInfo b bm' ∗ PointsTo prog.tags b 0 Frac.full (.int .u64) (.int .u64 (uvarintVal bs).toBitVec)) ⊢
        ⌜bm'.perm = .rw⌝ ∗ (Dealloc b IntKind.u64.bytes .stack ∗ BlockInfo b bmN ∗ (BlockInfo b bm' ∗ PointsTo prog.tags b 0 Frac.full (.int .u64) (.int .u64 (uvarintVal bs).toBitVec))) := by pcm_cancel
    refine hpeel.trans (ppure_sep_left fun _ => ?_)
    have hagree : Dealloc b IntKind.u64.bytes .stack ∗ BlockInfo b bmN ∗ (BlockInfo b bm' ∗ PointsTo prog.tags b 0 Frac.full (.int .u64) (.int .u64 (uvarintVal bs).toBitVec)) ⊢
        ⌜bmN = bm'⌝ ∗ (Dealloc b IntKind.u64.bytes .stack ∗ BlockInfo b bmN ∗ PointsTo prog.tags b 0 Frac.full (.int .u64) (.int .u64 (uvarintVal bs).toBitVec)) := by
      calc _ ⊢ (BlockInfo b bmN ∗ BlockInfo b bm') ∗ (Dealloc b IntKind.u64.bytes .stack ∗ PointsTo prog.tags b 0 Frac.full (.int .u64) (.int .u64 (uvarintVal bs).toBitVec)) := by pcm_cancel
        _ ⊢ (⌜bmN = bm'⌝ ∗ BlockInfo b bmN) ∗ (Dealloc b IntKind.u64.bytes .stack ∗ PointsTo prog.tags b 0 Frac.full (.int .u64) (.int .u64 (uvarintVal bs).toBitVec)) := psep_mono_left (BlockInfo_agree b bmN bm')
        _ ⊢ _ := by pcm_cancel
    refine hagree.trans (ppure_sep_left fun hbm => ?_)
    subst hbm
    have hptEq : PointsTo prog.tags b 0 Frac.full (.int .u64) (.int .u64 (uvarintVal bs).toBitVec) ⊢
        PointsTo prog.tags b 0 Frac.full u64Ty.stripConst (.int .u64 (uvarintVal bs).toBitVec) := by
      unfold PointsTo
      refine pexists_elim fun bm => pexists_elim fun bs0 => ppure_sep_left fun ⟨henc, hal, hhi⟩ => ?_
      refine pexists_intro bm (pexists_intro bs0 (psep_pure_intro_left ⟨?_, ?_, hhi⟩ (Entails.refl _)))
      · unfold encodeTyped? scalarKind? CTy.unqual at henc ⊢; exact henc
      · rw [alignofTy_scalar prog.tags (rfl : scalarKind? u64Ty.stripConst = some (.int .u64)),
            ← alignofTy_scalar prog.tags (rfl : scalarKind? (.int .u64) = some (.int .u64))]
        exact hal
    refine pexists_intro bmN (psep_pure_intro_left ⟨hrwN, hkdN,
      by rw [sizeofTy_scalar prog.tags (rfl : scalarKind? u64Ty = some (.int .u64))]; exact hszN,
      by rw [hszN]; decide⟩ ?_)
    rw [hszN]
    exact psep_mono_right (psep_mono_right hptEq)
  have _hSt2 := _hSt1.conseq (post_get_uvarint.trans (psep_mono (hpackN _) (psep_mono_left htrans)))
  pcm_steps
  have hcastAssign : ∀ m, castVal m (.typedef "int64_t" (.int .i64))
      (.int .i64 (BitVec.ofInt IntKind.i64.bits
        (if IntKind.u64.signed = true then (uvarintVal bs).toBitVec.toInt
         else ↑(uvarintVal bs).toBitVec.toNat))) =
      some (.int .i64 (uvarintVal bs).toBitVec) := fun m => by
    unfold castVal
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, IntKind.bits, ofIntCast,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    congr 1; rw [BitVec.ofInt_toInt]
    apply BitVec.eq_of_toNat_eq
    have hlt : (uvarintVal bs).toBitVec.toNat < 2 ^ 64 := (uvarintVal bs).toBitVec.isLt
    simp only [BitVec.toNat_ofInt]; omega
  refine WP.assign_pointsToAny (ty := .int .i64) rfl rfl rfl rfl (hcastAssign _) (by pcm_get_st) ?_
  intro m2 _hSt3
  pcm_steps

end Nghttp3.Proof.Conv
