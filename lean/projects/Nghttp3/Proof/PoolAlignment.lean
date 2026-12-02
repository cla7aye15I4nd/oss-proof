import Nghttp3.Safety

/-! The aligned payload address calculated by the pinned LP64 pool allocator. -/

namespace Nghttp3.Proof.PoolAlignment

open C99 C99.Sem Machine

/-- The integer operand of the cast to `uint8_t *` in `nghttp3_balloc_get`.
The header size is a parameter so the arithmetic does not assume its layout. -/
def payloadAddress (base header : BitVec 64) : BitVec 64 :=
  (base + header + 15) &&& ~~~(15 : BitVec 64)

private theorem clear_four (x : BitVec 64) : x &&& ~~~(15 : BitVec 64) = (x >>> (4 : Nat)) <<< (4 : Nat) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have mask : (15 : BitVec 64).getLsbD i = decide (i < 4) :=
    Nat.testBit_two_pow_sub_one 4 i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, mask, hi, decide_true, Bool.true_and]
  by_cases small : i < 4
  · simp [small]
  · simp [small, show 4 + (i - 4) = i by omega]

/-- If the address sum fits, the mask consumes at most fifteen bytes past the header. -/
theorem payload_bounds (base header : BitVec 64) (fits : base.toNat + header.toNat + 15 < 2^64) :
    let addr := (payloadAddress base header).toNat
    addr % 16 = 0 ∧ base.toNat + header.toNat ≤ addr ∧ addr ≤ base.toNat + header.toNat + 15 := by
  have sum : (base + header + 15).toNat = base.toNat + header.toNat + 15 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : base.toNat + header.toNat < 2^64)]
    exact Nat.mod_eq_of_lt fits
  unfold payloadAddress
  rw [clear_four, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, sum]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reducePow]
  omega

/-- Expressing the aligned address as an offset in the original block preserves space
for the requested payload. Both predicates are the ones used by the memory model. -/
theorem payload_slice (blk : Block) (header : BitVec 64) (len : Nat)
    (room : header.toNat + 15 + len ≤ blk.size)
    (fits : blk.baseAddr.toNat + header.toNat + 15 < 2^64) :
    let addr := (payloadAddress blk.baseAddr.toBitVec header).toNat
    let off := Int64.ofNat (addr - blk.baseAddr.toNat)
    Mem.inBounds blk off len = true ∧ Mem.isAligned blk off 16 = true ∧
      blk.baseAddr.toNat + off.toInt.toNat = addr := by
  let addr := (payloadAddress blk.baseAddr.toBitVec header).toNat
  obtain ⟨aligned, lower, upper⟩ := payload_bounds blk.baseAddr.toBitVec header fits
  change addr % 16 = 0 at aligned
  change blk.baseAddr.toNat + header.toNat ≤ addr at lower
  change addr ≤ blk.baseAddr.toNat + header.toNat + 15 at upper
  have limit : blk.size < 2^63 := blk.sizeLt
  have small : addr - blk.baseAddr.toNat < 2^63 := by omega
  have exactAddr : blk.baseAddr.toNat + (addr - blk.baseAddr.toNat) = addr := by omega
  have span : addr - blk.baseAddr.toNat + len ≤ blk.size := by omega
  let off := Int64.ofNat (addr - blk.baseAddr.toNat)
  change Mem.inBounds blk off len = true ∧ Mem.isAligned blk off 16 = true ∧
    blk.baseAddr.toNat + off.toInt.toNat = addr
  unfold Mem.inBounds Mem.isAligned
  rw [show off.toInt = (addr - blk.baseAddr.toNat : Nat) from Int64.toInt_ofNat_of_lt small]
  simp [span, exactAddr, aligned]

/-- Computing the offset from a known live allocation retains its block identity under
strict pointer addition and gives exactly the machine address of the upstream mask. -/
theorem payload_pointer (tags : TypeEnv) (m : Mem) (b : BlockId) (blk : Block)
    (live : m.blocks b = some blk) (header : BitVec 64) (len : Nat)
    (room : header.toNat + 15 + len ≤ blk.size)
    (fits : blk.baseAddr.toNat + header.toNat + 15 < 2^64) :
    let addr := payloadAddress blk.baseAddr.toBitVec header
    let delta := addr.toNat - blk.baseAddr.toNat
    evalPtrAdd Nghttp3.Spec.strict tags m (.ptr b 0) (.int .u8) delta =
        some (.ptr b (Int64.ofNat delta)) ∧
      m.addrOf b (Int64.ofNat delta) = some (UInt64.ofBitVec addr) := by
  let addr := payloadAddress blk.baseAddr.toBitVec header
  let delta := addr.toNat - blk.baseAddr.toNat
  have ⟨_, _, eq⟩ := payload_slice blk header len room fits
  have limit : blk.size < 2^63 := blk.sizeLt
  have bounds := payload_bounds blk.baseAddr.toBitVec header fits
  have upper : addr.toNat ≤ blk.baseAddr.toNat + header.toNat + 15 := bounds.2.2
  have deltaLe : delta ≤ blk.size := by dsimp [delta]; omega
  have off : (Int64.ofNat delta).toInt = (delta : Int) :=
    Int64.toInt_ofNat_of_lt (by omega)
  change blk.baseAddr.toNat + (Int64.ofNat delta).toInt.toNat = addr.toNat at eq
  rw [off, Int.toNat_natCast] at eq
  constructor
  · change evalPtrAdd Nghttp3.Spec.strict tags m (.ptr b 0) (.int .u8) delta =
      some (.ptr b (Int64.ofNat delta))
    have sz : sizeofTy tags (.int .u8) = 1 := by
      simp [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
    simp [evalPtrAdd, Nghttp3.Spec.strict, live, sz, deltaLe]
    rfl
  · change m.addrOf b (Int64.ofNat delta) = some (UInt64.ofBitVec addr)
    simp only [Mem.addrOf, live, off, Int.toNat_natCast, Int.natCast_nonneg, Int.ofNat_le,
      deltaLe, decide_true, Bool.true_and, ↓reduceIte]
    congr 1
    apply UInt64.toNat_inj.mp
    change (blk.baseAddr.toNat + delta % (2^64)) % (2^64) = addr.toNat
    have dlt : delta < UInt64.size := by change delta < 2^64; omega
    rw [Nat.mod_eq_of_lt dlt, eq, Nat.mod_eq_of_lt addr.isLt]

/-- The current C semantics cannot recover a data pointer from the resulting positive
integer address. The conclusion concerns the cast operation in the model. -/
theorem payload_cast (m : Mem) (base header : BitVec 64)
    (positive : 0 < header.toNat) (fits : base.toNat + header.toNat + 15 < 2^64) :
    castVal m (.ptr (.int .u8)) (.int .u64 (payloadAddress base header)) = none := by
  have lo := (payload_bounds base header fits).2.1
  change (if (payloadAddress base header).toNat == 0 then some Val.null else none) = none
  simp [show (payloadAddress base header).toNat ≠ 0 by omega]

end Nghttp3.Proof.PoolAlignment
