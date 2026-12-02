import Nghttp3.Proof.LoopFreeTerm

/-!
# Full `SepLogic.PCM` + `AutoPCM` Verification of `lib/nghttp3_conv.c` (`Nghttp3.Proof.Conv`)

Proves all 9 functions of `lib/nghttp3_conv.c` (plus `nghttp3_cpymem` PCM spec):
- Internal helpers:
  - `nghttp3_cpymem` (from `lib/nghttp3_str.c`, calling verified `ngMemcpySpec`)
  - `nghttp3_ord_stream_id` (pure arithmetic, proved via `AutoPCM`)
  - `nghttp3_put_uint16be`, `nghttp3_put_uint32be`, `nghttp3_put_uint64be` (big-endian byte encoding via `nghttp3_cpymem`)
- Public APIs (all 5 wired into `Nghttp3.Proof.safety : Goal.safety` with exact functional
  postconditions, `FramePreserved`, `GlobalsKept`, and `TerminatesSafely`):
  - `nghttp3_get_uvarintlen`
  - `nghttp3_put_uvarintlen`
  - `nghttp3_put_uvarint`
  - `nghttp3_get_uvarint` (supporting arbitrary `dest`/`p` aliasing, including same-block overlap!)
  - `nghttp3_get_varint` (calling `nghttp3_get_uvarint(&n, p)`)
-/

namespace Nghttp3.Proof.Conv

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM
open Nghttp3.Spec Nghttp3.Conv Nghttp3.Str Nghttp3.Proof Nghttp3.Proof.PCM Nghttp3.Proof.LoopFreeTerm

/-! ## 1. Pure Kernel-Native Bit-Level Varint & Big-Endian Byte-Swap Algebra -/

def be16Bytes (n : BitVec 16) : List UInt8 :=
  [UInt8.ofNat (n.toNat / 256), UInt8.ofNat (n.toNat % 256)]

def be32Bytes (n : BitVec 32) : List UInt8 :=
  [UInt8.ofNat ((n.toNat / 16777216) % 256),
   UInt8.ofNat ((n.toNat / 65536) % 256),
   UInt8.ofNat ((n.toNat / 256) % 256),
   UInt8.ofNat (n.toNat % 256)]

def be64Bytes (n : BitVec 64) : List UInt8 :=
  [UInt8.ofNat ((n.toNat / 2^56) % 256),
   UInt8.ofNat ((n.toNat / 2^48) % 256),
   UInt8.ofNat ((n.toNat / 2^40) % 256),
   UInt8.ofNat ((n.toNat / 2^32) % 256),
   UInt8.ofNat ((n.toNat / 2^24) % 256),
   UInt8.ofNat ((n.toNat / 2^16) % 256),
   UInt8.ofNat ((n.toNat / 2^8) % 256),
   UInt8.ofNat (n.toNat % 256)]

theorem uint8_ofNat_toNat (k : Nat) : (UInt8.ofNat k).toNat = k % 256 := by
  simp [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]

theorem uint64_ofNat_toNat (k : Nat) : (UInt64.ofNat k).toNat = k % 2 ^ 64 := by
  simp [UInt64.toNat, UInt64.ofNat, BitVec.toNat_ofNat]

theorem uint8_eq_of_toNat {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  cases a with | ofBitVec av =>
  cases b with | ofBitVec bv =>
  congr 1
  exact BitVec.eq_of_toNat_eq h

theorem nat_shiftRight_eq_div (x k : Nat) : x >>> k = x / 2 ^ k := Nat.shiftRight_eq_div_pow x k
theorem nat_shiftLeft_eq_mul (x k : Nat) : x <<< k = x * 2 ^ k := Nat.shiftLeft_eq x k

theorem nat_testBit_of_lt {x k i : Nat} (hx : x < 2 ^ k) (hi : k ≤ i) :
    x.testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  have hdiv : x / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx hpow)
  simp [hdiv]

theorem nat_lor_shift_eq_add {a b k : Nat} (ha : a < 2 ^ k) :
    a ||| (b <<< k) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · have hge : ¬ (k ≤ i) := by omega
    simp only [hge, decide_false, Bool.false_and, Bool.or_false]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hmul : a + b * 2 ^ k = a + (b * 2 ^ (k - i)) * 2 ^ i := by rw [hpow]; ac_rfl
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    have hpow2 : 2 ^ (k - i) = 2 ^ (k - i - 1) * 2 := by
      rw [← Nat.pow_succ]; congr 1; omega
    have heven : (b * 2 ^ (k - i)) % 2 = 0 := by
      rw [hpow2, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ 2
    have hmod : (a / 2 ^ i + b * 2 ^ (k - i)) % 2 = (a / 2 ^ i) % 2 := by
      rw [Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
    rw [hmod]
  · have hge : k ≤ i := by omega
    have ha0 : a.testBit i = false := nat_testBit_of_lt ha hge
    simp only [ha0, hge, decide_true, Bool.true_and, Bool.false_or]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
      Nat.div_eq_of_lt ha, Nat.zero_add]

theorem nat_land_pow_sub_one (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := by
  simp [Nat.and_two_pow_sub_one_eq_mod]

theorem nat_byte_extract (x k : Nat) : ((x >>> (8 * k)) &&& 255) = (x / 2 ^ (8 * k)) % 256 := by
  rw [nat_shiftRight_eq_div, show (255 : Nat) = 2 ^ 8 - 1 from rfl, nat_land_pow_sub_one]

/-- Exact 16-bit byte swap formula matching `bswap16(n)`. -/
def bswap16BV (x : BitVec 16) : BitVec 16 :=
  BitVec.ofNat 16 ((x.toNat % 256) * 256 + x.toNat / 256)

/-- Exact 32-bit byte swap formula matching `bswap32(n)`. -/
def bswap32BV (x : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32
    ((x.toNat % 256) * 2 ^ 24 +
     ((x.toNat / 256) % 256) * 2 ^ 16 +
     ((x.toNat / 65536) % 256) * 2 ^ 8 +
     (x.toNat / 16777216) % 256)

/-- Exact 64-bit byte swap formula matching `bswap64(n)`. -/
def bswap64BV (x : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64
    ((x.toNat % 256) * 2 ^ 56 +
     ((x.toNat / 2 ^ 8) % 256) * 2 ^ 48 +
     ((x.toNat / 2 ^ 16) % 256) * 2 ^ 40 +
     ((x.toNat / 2 ^ 24) % 256) * 2 ^ 32 +
     ((x.toNat / 2 ^ 32) % 256) * 2 ^ 24 +
     ((x.toNat / 2 ^ 40) % 256) * 2 ^ 16 +
     ((x.toNat / 2 ^ 48) % 256) * 2 ^ 8 +
     (x.toNat / 2 ^ 56) % 256)

theorem le4_byte_extract (a0 a1 a2 a3 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256) :
    let S := a0 + a1 * 2^8 + a2 * 2^16 + a3 * 2^24
    S % 256 = a0 ∧ S / 2^8 % 256 = a1 ∧ S / 2^16 % 256 = a2 ∧ S / 2^24 % 256 = a3 := by
  intro S
  have hS : S = a0 + 256 * (a1 + 256 * (a2 + 256 * a3)) := by dsimp [S]; omega
  refine ⟨by rw [hS]; omega, ?_, ?_, ?_⟩
  · have : S / 2^8 = a1 + 256 * (a2 + 256 * a3) := by rw [hS]; omega
    rw [this]; omega
  · have : S / 2^16 = a2 + 256 * a3 := by rw [hS]; omega
    rw [this]; omega
  · have : S / 2^24 = a3 := by rw [hS]; omega
    rw [this]; omega

theorem le8_byte_extract (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256) :
    let S := a0 + a1 * 2^8 + a2 * 2^16 + a3 * 2^24 + a4 * 2^32 + a5 * 2^40 + a6 * 2^48 + a7 * 2^56
    S % 256 = a0 ∧ S / 2^8 % 256 = a1 ∧ S / 2^16 % 256 = a2 ∧ S / 2^24 % 256 = a3 ∧
    S / 2^32 % 256 = a4 ∧ S / 2^40 % 256 = a5 ∧ S / 2^48 % 256 = a6 ∧ S / 2^56 % 256 = a7 := by
  intro S
  have hS : S = a0 + 256 * (a1 + 256 * (a2 + 256 * (a3 + 256 * (a4 + 256 * (a5 + 256 * (a6 + 256 * a7)))))) := by
    dsimp [S]; omega
  refine ⟨by rw [hS]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : S / 2^8 = a1 + 256 * (a2 + 256 * (a3 + 256 * (a4 + 256 * (a5 + 256 * (a6 + 256 * a7))))) := by rw [hS]; omega
    rw [this]; omega
  · have : S / 2^16 = a2 + 256 * (a3 + 256 * (a4 + 256 * (a5 + 256 * (a6 + 256 * a7)))) := by rw [hS]; omega
    rw [this]; omega
  · have : S / 2^24 = a3 + 256 * (a4 + 256 * (a5 + 256 * (a6 + 256 * a7))) := by rw [hS]; omega
    rw [this]; omega
  · have : S / 2^32 = a4 + 256 * (a5 + 256 * (a6 + 256 * a7)) := by rw [hS]; omega
    rw [this]; omega
  · have : S / 2^40 = a5 + 256 * (a6 + 256 * a7) := by rw [hS]; omega
    rw [this]; omega
  · have : S / 2^48 = a6 + 256 * a7 := by rw [hS]; omega
    rw [this]; omega
  · have : S / 2^56 = a7 := by rw [hS]; omega
    rw [this]; omega

theorem encodeInt_u16_bswap (n : BitVec 16) :
    Mem.encodeInt .u16 (bswap16BV n) = (be16Bytes n).map MemByte.byte := by
  have hlt : n.toNat < 65536 := n.isLt
  have hb : (bswap16BV n).toNat = n.toNat / 256 + (n.toNat % 256) * 256 := by
    simp only [bswap16BV, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h0 : (n.toNat / 256 + (n.toNat % 256) * 256) % 256 = n.toNat / 256 := by omega
  have h1 : (n.toNat / 256 + (n.toNat % 256) * 256) / 256 = n.toNat % 256 := by omega
  simp only [Mem.encodeInt, IntKind.bytes, IntKind.bits, List.range, List.range.loop,
    List.map, be16Bytes, hb, Nat.mul_zero, Nat.mul_one, nat_shiftRight_eq_div,
    List.cons.injEq, MemByte.byte.injEq, and_true]
  constructor
  · simp only [Nat.pow_zero, Nat.div_one, h0]
  · simp only [show (2 ^ 8 : Nat) = 256 from rfl, h1]
    apply uint8_eq_of_toNat; simp only [uint8_ofNat_toNat]; omega

private theorem byte_sum4_comm (a0 a1 a2 a3 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256) :
    (a3 * 2^24 + a2 * 2^16 + a1 * 2^8 + a0) % 2^32 =
      a0 + a1 * 2^8 + a2 * 2^16 + a3 * 2^24 := by
  omega

theorem encodeInt_u32_bswap (n : BitVec 32) :
    Mem.encodeInt .u32 (bswap32BV n) = (be32Bytes n).map MemByte.byte := by
  let a0 := (n.toNat / 16777216) % 256
  let a1 := (n.toNat / 65536) % 256
  let a2 := (n.toNat / 256) % 256
  let a3 := n.toNat % 256
  have ha0 : a0 < 256 := Nat.mod_lt _ (by decide)
  have ha1 : a1 < 256 := Nat.mod_lt _ (by decide)
  have ha2 : a2 < 256 := Nat.mod_lt _ (by decide)
  have ha3 : a3 < 256 := Nat.mod_lt _ (by decide)
  have ⟨e0, e1, e2, e3⟩ := le4_byte_extract a0 a1 a2 a3 ha0 ha1 ha2 ha3
  have hb : (bswap32BV n).toNat = a0 + a1 * 2 ^ 8 + a2 * 2 ^ 16 + a3 * 2 ^ 24 := by
    simp only [bswap32BV, BitVec.toNat_ofNat]
    exact byte_sum4_comm a0 a1 a2 a3 ha0 ha1 ha2 ha3
  simp only [Mem.encodeInt, IntKind.bytes, IntKind.bits, List.range, List.range.loop,
    List.map, be32Bytes, hb, nat_shiftRight_eq_div, List.cons.injEq, MemByte.byte.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, e0]; rfl
  · simp only [Nat.mul_one, e1]; rfl
  · simp only [show 8 * 2 = 16 from rfl, e2]; rfl
  · simp only [show 8 * 3 = 24 from rfl, e3]; rfl

private theorem byte_sum8_comm (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256) :
    (a7 * 2^56 + a6 * 2^48 + a5 * 2^40 + a4 * 2^32 + a3 * 2^24 + a2 * 2^16 + a1 * 2^8 + a0) % 2^64 =
      a0 + a1 * 2^8 + a2 * 2^16 + a3 * 2^24 + a4 * 2^32 + a5 * 2^40 + a6 * 2^48 + a7 * 2^56 := by
  omega

private theorem byte_lor8_eq (t0 t1 t2 t3 t4 t5 t6 t7 : Nat)
    (h0 : t0 < 256) (h1 : t1 < 256) (h2 : t2 < 256) (h3 : t3 < 256)
    (h4 : t4 < 256) (h5 : t5 < 256) (h6 : t6 < 256) (h7 : t7 < 256) :
    (((((((t0 ||| t1 * 2^8) ||| t2 * 2^16) ||| t3 * 2^24) ||| t4 * 2^32) |||
        t5 * 2^40) ||| t6 * 2^48) ||| t7 * 2^56) =
      (t7 * 2^56 + t6 * 2^48 + t5 * 2^40 + t4 * 2^32 + t3 * 2^24 + t2 * 2^16 + t1 * 2^8 + t0) % 2^64 := by
  rw [← nat_shiftLeft_eq_mul t1 8, nat_lor_shift_eq_add (k := 8) (by omega)]
  rw [← nat_shiftLeft_eq_mul t2 16, nat_lor_shift_eq_add (k := 16) (by omega)]
  rw [← nat_shiftLeft_eq_mul t3 24, nat_lor_shift_eq_add (k := 24) (by omega)]
  rw [← nat_shiftLeft_eq_mul t4 32, nat_lor_shift_eq_add (k := 32) (by omega)]
  rw [← nat_shiftLeft_eq_mul t5 40, nat_lor_shift_eq_add (k := 40) (by omega)]
  rw [← nat_shiftLeft_eq_mul t6 48, nat_lor_shift_eq_add (k := 48) (by omega)]
  rw [← nat_shiftLeft_eq_mul t7 56, nat_lor_shift_eq_add (k := 56) (by omega)]
  omega

private theorem byte_horner2_mod14 (a0 a1 : Nat) (h1 : a1 < 256) :
    (a0 * 256 + a1) % 2^14 = (a0 % 2^6 * 256 + a1) % 2^64 := by
  omega

private theorem byte_horner4_mod30 (a0 a1 a2 a3 : Nat)
    (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256) :
    (a0 * 2^24 + a1 * 2^16 + a2 * 2^8 + a3) % 2^30 =
      (((a0 % 2^6 * 256 + a1) * 256 + a2) * 256 + a3) % 2^64 := by
  omega

private theorem byte_horner8_mod62 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256) :
    (a0 * 2^56 + a1 * 2^48 + a2 * 2^40 + a3 * 2^32 + a4 * 2^24 + a5 * 2^16 + a6 * 2^8 + a7) % 2^62 =
      ((((((((a0 % 2^6) * 256 + a1) * 256 + a2) * 256 + a3) * 256 + a4) * 256 + a5) * 256 + a6) * 256 + a7) % 2^64 := by
  omega

private theorem nat_decomp_step (n k : Nat) :
    n / 2 ^ k = (n / 2 ^ (k + 8)) * 256 + (n / 2 ^ k) % 256 := by
  have h : 2 ^ (k + 8) = 2 ^ k * 256 := by rw [Nat.pow_add]
  rw [h, ← Nat.div_div_eq_div_mul, Nat.mul_comm]
  exact (Nat.div_add_mod (n / 2 ^ k) 256).symm

private theorem nat_decomp_8 (n : Nat) (hn : n < 2 ^ 64) :
    ((((((((n / 2^56) % 256) * 256 + (n / 2^48) % 256) * 256 + (n / 2^40) % 256) * 256 +
        (n / 2^32) % 256) * 256 + (n / 2^24) % 256) * 256 + (n / 2^16) % 256) * 256 +
        (n / 2^8) % 256) * 256 + n % 256 = n := by
  have h56 : (n / 2^56) % 256 = n / 2^56 := by
    have := nat_decomp_step n 56
    rw [show 56 + 8 = 64 from rfl, Nat.div_eq_of_lt hn, Nat.zero_mul, Nat.zero_add] at this
    exact this.symm
  rw [h56]
  rw [← nat_decomp_step n 48]
  rw [← nat_decomp_step n 40]
  rw [← nat_decomp_step n 32]
  rw [← nat_decomp_step n 24]
  rw [← nat_decomp_step n 16]
  rw [← nat_decomp_step n 8]
  have h0 := nat_decomp_step n 0
  simp only [Nat.pow_zero, Nat.div_one, Nat.zero_add] at h0
  exact h0.symm

private theorem nat_decomp_4 (n : Nat) (hn : n < 2 ^ 32) :
    ((((n / 2^24) % 256) * 256 + (n / 2^16) % 256) * 256 + (n / 2^8) % 256) * 256 + n % 256 = n := by
  have h24 : (n / 2^24) % 256 = n / 2^24 := by
    have := nat_decomp_step n 24
    rw [show 24 + 8 = 32 from rfl, Nat.div_eq_of_lt hn, Nat.zero_mul, Nat.zero_add] at this
    exact this.symm
  rw [h24, ← nat_decomp_step n 16, ← nat_decomp_step n 8]
  have h0 := nat_decomp_step n 0
  simp only [Nat.pow_zero, Nat.div_one, Nat.zero_add] at h0
  exact h0.symm

theorem encodeInt_u64_bswap (n : BitVec 64) :
    Mem.encodeInt .u64 (bswap64BV n) = (be64Bytes n).map MemByte.byte := by
  let a0 := (n.toNat / 2 ^ 56) % 256
  let a1 := (n.toNat / 2 ^ 48) % 256
  let a2 := (n.toNat / 2 ^ 40) % 256
  let a3 := (n.toNat / 2 ^ 32) % 256
  let a4 := (n.toNat / 2 ^ 24) % 256
  let a5 := (n.toNat / 2 ^ 16) % 256
  let a6 := (n.toNat / 2 ^ 8) % 256
  let a7 := n.toNat % 256
  have ha0 : a0 < 256 := Nat.mod_lt _ (by decide)
  have ha1 : a1 < 256 := Nat.mod_lt _ (by decide)
  have ha2 : a2 < 256 := Nat.mod_lt _ (by decide)
  have ha3 : a3 < 256 := Nat.mod_lt _ (by decide)
  have ha4 : a4 < 256 := Nat.mod_lt _ (by decide)
  have ha5 : a5 < 256 := Nat.mod_lt _ (by decide)
  have ha6 : a6 < 256 := Nat.mod_lt _ (by decide)
  have ha7 : a7 < 256 := Nat.mod_lt _ (by decide)
  have ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := le8_byte_extract a0 a1 a2 a3 a4 a5 a6 a7 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7
  have hb : (bswap64BV n).toNat =
      a0 + a1 * 2^8 + a2 * 2^16 + a3 * 2^24 + a4 * 2^32 + a5 * 2^40 + a6 * 2^48 + a7 * 2^56 := by
    simp only [bswap64BV, BitVec.toNat_ofNat]
    exact byte_sum8_comm a0 a1 a2 a3 a4 a5 a6 a7 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7
  simp only [Mem.encodeInt, IntKind.bytes, IntKind.bits, List.range, List.range.loop,
    List.map, be64Bytes, hb, nat_shiftRight_eq_div, List.cons.injEq, MemByte.byte.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, e0]; rfl
  · simp only [Nat.mul_one, e1]; rfl
  · simp only [show 8 * 2 = 16 from rfl, e2]; rfl
  · simp only [show 8 * 3 = 24 from rfl, e3]; rfl
  · simp only [show 8 * 4 = 32 from rfl, e4]; rfl
  · simp only [show 8 * 5 = 40 from rfl, e5]; rfl
  · simp only [show 8 * 6 = 48 from rfl, e6]; rfl
  · simp only [show 8 * 7 = 56 from rfl, e7]; rfl

theorem decodeInt_u16_bytes (b0 b1 : UInt8) :
    Mem.decodeInt .u16 [.byte b0, .byte b1] =
      some (BitVec.ofNat 16 (b0.toNat + b1.toNat * 256)) := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  simp only [Mem.decodeInt, Mem.decodeInt.go, IntKind.bytes, IntKind.bits, List.length_cons,
    List.length_nil, beq_self_eq_true, guard_true, bind, Option.bind, pure, Pure.pure,
    Nat.zero_or, Nat.shiftLeft_zero]
  rw [nat_lor_shift_eq_add (k := 8) (by omega)]

theorem decodeInt_u32_bytes (b0 b1 b2 b3 : UInt8) :
    Mem.decodeInt .u32 [.byte b0, .byte b1, .byte b2, .byte b3] =
      some (BitVec.ofNat 32 (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)) := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  simp only [Mem.decodeInt, Mem.decodeInt.go, IntKind.bytes, IntKind.bits, List.length_cons,
    List.length_nil, beq_self_eq_true, guard_true, bind, Option.bind, pure, Pure.pure,
    Nat.zero_or, Nat.shiftLeft_zero]
  rw [nat_lor_shift_eq_add (k := 8) (by omega),
      nat_lor_shift_eq_add (k := 16) (by omega),
      nat_lor_shift_eq_add (k := 24) (by omega)]

theorem decodeInt_u64_bytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    Mem.decodeInt .u64 [.byte b0, .byte b1, .byte b2, .byte b3, .byte b4, .byte b5, .byte b6, .byte b7] =
      some (BitVec.ofNat 64
        (b0.toNat + b1.toNat * 2^8 + b2.toNat * 2^16 + b3.toNat * 2^24 +
         b4.toNat * 2^32 + b5.toNat * 2^40 + b6.toNat * 2^48 + b7.toNat * 2^56)) := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have h4 : b4.toNat < 256 := b4.toBitVec.isLt
  have h5 : b5.toNat < 256 := b5.toBitVec.isLt
  have h6 : b6.toNat < 256 := b6.toBitVec.isLt
  simp only [Mem.decodeInt, Mem.decodeInt.go, IntKind.bytes, IntKind.bits, List.length_cons,
    List.length_nil, beq_self_eq_true, guard_true, bind, Option.bind, pure, Pure.pure,
    Nat.zero_or, Nat.shiftLeft_zero]
  rw [nat_lor_shift_eq_add (k := 8) (by omega),
      nat_lor_shift_eq_add (k := 16) (by omega),
      nat_lor_shift_eq_add (k := 24) (by omega),
      nat_lor_shift_eq_add (k := 32) (by omega),
      nat_lor_shift_eq_add (k := 40) (by omega),
      nat_lor_shift_eq_add (k := 48) (by omega),
      nat_lor_shift_eq_add (k := 56) (by omega)]

/-- Helper connecting C's `bswap16` expression to `bswap16BV`. -/
theorem c_bswap16_eq (x : BitVec 16) :
    BitVec.ofInt 16
      ((((BitVec.ofInt 32 (((BitVec.ofInt 32 (x.toNat : Int)).sshiftRight 8).toInt) &&& 255#32) |||
         ((BitVec.ofInt 32 (x.toNat : Int) &&& 255#32) <<< 8))).toNat : Int) =
    bswap16BV x := by
  have hlt : x.toNat < 65536 := x.isLt
  apply BitVec.eq_of_toNat_eq
  have hx32 : (BitVec.ofInt 32 (x.toNat : Int)).toNat = x.toNat := by
    rw [BitVec.toNat_ofInt]; omega
  have hshr : ((BitVec.ofInt 32 (x.toNat : Int)).sshiftRight 8).toInt = (x.toNat / 256 : Int) := by
    have hnonneg : (BitVec.ofInt 32 (x.toNat : Int)).msb = false := by
      rw [BitVec.msb_eq_decide, hx32]; exact decide_eq_false (by omega)
    rw [BitVec.sshiftRight_eq_of_msb_false hnonneg]
    rw [BitVec.toInt_eq_toNat_of_lt]
    · simp only [BitVec.toNat_ushiftRight, hx32, nat_shiftRight_eq_div]; rfl
    · simp only [BitVec.toNat_ushiftRight, hx32, nat_shiftRight_eq_div]; omega
  rw [hshr]
  simp only [bswap16BV, BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toNat_or,
    BitVec.toNat_and, BitVec.toNat_shiftLeft]
  have h1 : ((x.toNat / 256 : Int) % ↑(2 ^ 32 : Nat)).toNat = x.toNat / 256 := by omega
  have h2 : ((x.toNat : Int) % ↑(2 ^ 32 : Nat)).toNat = x.toNat := by omega
  rw [h1, h2, show (255 % 2 ^ 32 : Nat) = 255 from rfl,
      show (255 : Nat) = 2 ^ 8 - 1 from rfl, nat_land_pow_sub_one, nat_land_pow_sub_one,
      Nat.mod_eq_of_lt (by omega : x.toNat / 256 < 2 ^ 8)]
  have h3 : (x.toNat % 256) <<< 8 % 2 ^ 32 = (x.toNat % 256) <<< 8 := by
    rw [nat_shiftLeft_eq_mul]; exact Nat.mod_eq_of_lt (by omega)
  rw [h3, nat_lor_shift_eq_add (k := 8) (by omega)]
  omega

/-- Helper connecting C's `bswap32` expression to `bswap32BV`. -/
theorem c_bswap32_eq (x : BitVec 32) :
    (((x &&& 0xFF000000#32) >>> 24) ||| ((x &&& 0x00FF0000#32) >>> 8) |||
     ((x &&& 0x0000FF00#32) <<< 8) ||| ((x &&& 0x000000FF#32) <<< 24)) =
    bswap32BV x := by
  have hlt : x.toNat < 2 ^ 32 := x.isLt
  apply BitVec.eq_of_toNat_eq
  have hmask : ∀ (a : Nat) (k : Nat),
      ((a &&& ((255 : Nat) * 2 ^ (8 * k))) / 2 ^ (8 * k)) = (a / 2 ^ (8 * k)) % 256 := by
    intro a k
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_and, show (256 : Nat) = 2 ^ 8 from rfl,
      Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : i < 8
    · have h255 : ((255 : Nat) * 2 ^ (8 * k)).testBit (8 * k + i) = true := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        simp only [show 8 * k ≤ 8 * k + i by omega, decide_true, Bool.true_and,
          show 8 * k + i - 8 * k = i by omega]
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [Nat.add_comm i (8 * k), h255]; simp [hi]
    · have h255 : ((255 : Nat) * 2 ^ (8 * k)).testBit (8 * k + i) = false := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        simp only [show 8 * k ≤ 8 * k + i by omega, decide_true, Bool.true_and,
          show 8 * k + i - 8 * k = i by omega]
        exact nat_testBit_of_lt (k := 8) (by omega) (by omega)
      rw [Nat.add_comm i (8 * k), h255]; simp [hi]
  have hmod0 : ∀ (a : Nat) (k : Nat), (a &&& (255 * 2 ^ (8 * k))) % 2 ^ (8 * k) = 0 := by
    intro a k
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < 8 * k
    · have h0 : (255 * 2 ^ (8 * k) : Nat).testBit i = false := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp [show ¬(8 * k ≤ i) by omega]
      simp [hi, h0]
    · simp [hi]
  have hterm : ∀ (k : Nat), (x.toNat &&& (255 * 2 ^ (8 * k))) = ((x.toNat / 2 ^ (8 * k)) % 256) * 2 ^ (8 * k) := by
    intro k
    have h1 := hmask x.toNat k
    have h2 := hmod0 x.toNat k
    have := Nat.div_add_mod (x.toNat &&& (255 * 2 ^ (8 * k))) (2 ^ (8 * k))
    rw [h1, h2, Nat.add_zero, Nat.mul_comm] at this
    exact this.symm
  have b3 : (x &&& 0xFF000000#32).toNat >>> 24 = (x.toNat / 16777216) % 256 := by
    rw [BitVec.toNat_and, nat_shiftRight_eq_div, show (0xFF000000#32 : BitVec 32).toNat = 255 * 2 ^ (8 * 3) from rfl,
      hterm 3]; omega
  have b2 : (x &&& 0x00FF0000#32).toNat >>> 8 = ((x.toNat / 65536) % 256) * 2 ^ 8 := by
    rw [BitVec.toNat_and, nat_shiftRight_eq_div, show (0x00FF0000#32 : BitVec 32).toNat = 255 * 2 ^ (8 * 2) from rfl,
      hterm 2]; omega
  have b1 : ((x &&& 0x0000FF00#32).toNat <<< 8) % 2 ^ 32 = ((x.toNat / 256) % 256) * 2 ^ 16 := by
    rw [BitVec.toNat_and, nat_shiftLeft_eq_mul, show (0x0000FF00#32 : BitVec 32).toNat = 255 * 2 ^ (8 * 1) from rfl,
      hterm 1]; omega
  have b0 : ((x &&& 0x000000FF#32).toNat <<< 24) % 2 ^ 32 = (x.toNat % 256) * 2 ^ 24 := by
    rw [BitVec.toNat_and, nat_shiftLeft_eq_mul,
        show (0x000000FF#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl, nat_land_pow_sub_one]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [bswap32BV, BitVec.toNat_ofNat, BitVec.toNat_or, BitVec.toNat_ushiftRight,
    BitVec.toNat_shiftLeft]
  rw [b3, b2, b1, b0]
  rw [← nat_shiftLeft_eq_mul _ 8, nat_lor_shift_eq_add (k := 8) (by omega)]
  rw [← nat_shiftLeft_eq_mul _ 16, nat_lor_shift_eq_add (k := 16) (by omega)]
  rw [← nat_shiftLeft_eq_mul _ 24, nat_lor_shift_eq_add (k := 24) (by omega)]
  simp only [nat_shiftLeft_eq_mul]
  omega

/-- Helper connecting C's `bswap64` expression to `bswap64BV`. -/
theorem c_bswap64_eq (x : BitVec 64) :
    (((x &&& 0xFF00000000000000#64) >>> 56) |||
     ((x &&& 0x00FF000000000000#64) >>> 40) |||
     ((x &&& 0x0000FF0000000000#64) >>> 24) |||
     ((x &&& 0x000000FF00000000#64) >>> 8) |||
     ((x &&& 0x00000000FF000000#64) <<< 8) |||
     ((x &&& 0x0000000000FF0000#64) <<< 24) |||
     ((x &&& 0x000000000000FF00#64) <<< 40) |||
     ((x &&& 0x00000000000000FF#64) <<< 56)) =
    bswap64BV x := by
  have hlt : x.toNat < 2 ^ 64 := x.isLt
  apply BitVec.eq_of_toNat_eq
  have hmask : ∀ (a : Nat) (k : Nat),
      ((a &&& ((255 : Nat) * 2 ^ (8 * k))) / 2 ^ (8 * k)) = (a / 2 ^ (8 * k)) % 256 := by
    intro a k
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_and, show (256 : Nat) = 2 ^ 8 from rfl,
      Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : i < 8
    · have h255 : ((255 : Nat) * 2 ^ (8 * k)).testBit (8 * k + i) = true := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        simp only [show 8 * k ≤ 8 * k + i by omega, decide_true, Bool.true_and,
          show 8 * k + i - 8 * k = i by omega]
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [Nat.add_comm i (8 * k), h255]; simp [hi]
    · have h255 : ((255 : Nat) * 2 ^ (8 * k)).testBit (8 * k + i) = false := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        simp only [show 8 * k ≤ 8 * k + i by omega, decide_true, Bool.true_and,
          show 8 * k + i - 8 * k = i by omega]
        exact nat_testBit_of_lt (k := 8) (by omega) (by omega)
      rw [Nat.add_comm i (8 * k), h255]; simp [hi]
  have hmod0 : ∀ (a : Nat) (k : Nat), (a &&& (255 * 2 ^ (8 * k))) % 2 ^ (8 * k) = 0 := by
    intro a k
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < 8 * k
    · have h0 : (255 * 2 ^ (8 * k) : Nat).testBit i = false := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp [show ¬(8 * k ≤ i) by omega]
      simp [hi, h0]
    · simp [hi]
  have hterm : ∀ (k : Nat), (x.toNat &&& (255 * 2 ^ (8 * k))) = ((x.toNat / 2 ^ (8 * k)) % 256) * 2 ^ (8 * k) := by
    intro k
    have h1 := hmask x.toNat k
    have h2 := hmod0 x.toNat k
    have := Nat.div_add_mod (x.toNat &&& (255 * 2 ^ (8 * k))) (2 ^ (8 * k))
    rw [h1, h2, Nat.add_zero, Nat.mul_comm] at this
    exact this.symm
  simp only [bswap64BV, BitVec.toNat_ofNat, BitVec.toNat_or, BitVec.toNat_ushiftRight,
    BitVec.toNat_shiftLeft, BitVec.toNat_and, nat_shiftRight_eq_div, nat_shiftLeft_eq_mul]
  have c7 : (18374686479671623680 : Nat) % 2 ^ 64 = 255 * 2 ^ (8 * 7) := rfl
  have c6 : (71776119061217280 : Nat) % 2 ^ 64 = 255 * 2 ^ (8 * 6) := rfl
  have c5 : (280375465082880 : Nat) % 2 ^ 64 = 255 * 2 ^ (8 * 5) := rfl
  have c4 : (1095216660480 : Nat) % 2 ^ 64 = 255 * 2 ^ (8 * 4) := rfl
  have c3 : (4278190080 : Nat) % 2 ^ 64 = 255 * 2 ^ (8 * 3) := rfl
  have c2 : (16711680 : Nat) % 2 ^ 64 = 255 * 2 ^ (8 * 2) := rfl
  have c1 : (65280 : Nat) % 2 ^ 64 = 255 * 2 ^ (8 * 1) := rfl
  have c0 : (255 : Nat) % 2 ^ 64 = 255 * 2 ^ (8 * 0) := rfl
  rw [c7, c6, c5, c4, c3, c2, c1, c0,
      hterm 7, hterm 6, hterm 5, hterm 4, hterm 3, hterm 2, hterm 1, hterm 0]
  have hshR : ∀ (a k s : Nat), s ≤ k → (a % 256) * 2 ^ k / 2 ^ s = (a % 256) * 2 ^ (k - s) := by
    intro a k s hsk
    have hp : 2 ^ k = 2 ^ (k - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
    rw [hp, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos s)]
  have hshL : ∀ (a k s : Nat), k + s + 8 ≤ 64 → ((a % 256) * 2 ^ k * 2 ^ s) % 2 ^ 64 = (a % 256) * 2 ^ (k + s) := by
    intro a k s hks
    rw [Nat.mul_assoc, ← Nat.pow_add]
    have hlt1 : a % 256 < 2 ^ 8 := Nat.mod_lt _ (by decide)
    have hlt2 : (a % 256) * 2 ^ (k + s) < 2 ^ 8 * 2 ^ (k + s) := Nat.mul_lt_mul_of_pos_right hlt1 (Nat.two_pow_pos _)
    have hle : 2 ^ (8 + (k + s)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← Nat.pow_add] at hlt2
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt2 hle)
  have d7 : ((x.toNat / 2 ^ (8 * 7)) % 256) * 2 ^ (8 * 7) / 2 ^ 56 = (x.toNat / 2 ^ 56) % 256 := by
    rw [show 8 * 7 = 56 from rfl, hshR _ 56 56 (by decide)]; simp
  have d6 : ((x.toNat / 2 ^ (8 * 6)) % 256) * 2 ^ (8 * 6) / 2 ^ 40 = ((x.toNat / 2 ^ 48) % 256) * 2 ^ 8 := by
    rw [show 8 * 6 = 48 from rfl, hshR _ 48 40 (by decide)]
  have d5 : ((x.toNat / 2 ^ (8 * 5)) % 256) * 2 ^ (8 * 5) / 2 ^ 24 = ((x.toNat / 2 ^ 40) % 256) * 2 ^ 16 := by
    rw [show 8 * 5 = 40 from rfl, hshR _ 40 24 (by decide)]
  have d4 : ((x.toNat / 2 ^ (8 * 4)) % 256) * 2 ^ (8 * 4) / 2 ^ 8 = ((x.toNat / 2 ^ 32) % 256) * 2 ^ 24 := by
    rw [show 8 * 4 = 32 from rfl, hshR _ 32 8 (by decide)]
  have d3 : (((x.toNat / 2 ^ (8 * 3)) % 256) * 2 ^ (8 * 3) * 2 ^ 8) % 2 ^ 64 = ((x.toNat / 2 ^ 24) % 256) * 2 ^ 32 := by
    rw [show 8 * 3 = 24 from rfl, hshL _ 24 8 (by decide)]
  have d2 : (((x.toNat / 2 ^ (8 * 2)) % 256) * 2 ^ (8 * 2) * 2 ^ 24) % 2 ^ 64 = ((x.toNat / 2 ^ 16) % 256) * 2 ^ 40 := by
    rw [show 8 * 2 = 16 from rfl, hshL _ 16 24 (by decide)]
  have d1 : (((x.toNat / 2 ^ (8 * 1)) % 256) * 2 ^ (8 * 1) * 2 ^ 40) % 2 ^ 64 = ((x.toNat / 2 ^ 8) % 256) * 2 ^ 48 := by
    rw [show 8 * 1 = 8 from rfl, hshL _ 8 40 (by decide)]
  have d0 : (((x.toNat / 2 ^ (8 * 0)) % 256) * 2 ^ (8 * 0) * 2 ^ 56) % 2 ^ 64 = (x.toNat % 256) * 2 ^ 56 := by
    rw [show 8 * 0 = 0 from rfl, Nat.pow_zero, Nat.div_one, show (1 : Nat) = 2 ^ 0 from rfl, hshL _ 0 56 (by decide)]
  rw [d7, d6, d5, d4, d3, d2, d1, d0]
  exact byte_lor8_eq
    ((x.toNat / 2 ^ 56) % 256) ((x.toNat / 2 ^ 48) % 256) ((x.toNat / 2 ^ 40) % 256) ((x.toNat / 2 ^ 32) % 256)
    ((x.toNat / 2 ^ 24) % 256) ((x.toNat / 2 ^ 16) % 256) ((x.toNat / 2 ^ 8) % 256) (x.toNat % 256)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

theorem map_byte_inj : ∀ {xs ys : List UInt8}, xs.map MemByte.byte = ys.map MemByte.byte → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq, MemByte.byte.injEq] at h
    rw [h.1, map_byte_inj h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- `VarintAt m p bs` uniquely determines `bs`. -/
theorem VarintAt_unique {m : Mem} {p : Val} {bs1 bs2 : List UInt8}
    (h1 : VarintAt m p bs1) (h2 : VarintAt m p bs2) : bs1 = bs2 := by
  obtain ⟨b1, off1, b01, hp1, hh1, hl1, hr1⟩ := h1
  obtain ⟨b2, off2, b02, hp2, hh2, hl2, hr2⟩ := h2
  rw [hp1] at hp2; injection hp2 with hb hoff; subst hb hoff
  cases bs1 with
  | nil => cases hh1
  | cons a1 rest1 =>
    cases bs2 with
    | nil => cases hh2
    | cons a2 rest2 =>
      simp only [List.head?_cons, Option.some.injEq] at hh1 hh2
      subst hh1 hh2
      have hb0_eq : a1 = a2 := by
        unfold Mem.readBytes at hr1 hr2
        cases hmb : m.blocks b1 with
        | none => rw [hmb] at hr1; cases hr1
        | some blk =>
          rw [hmb] at hr1 hr2
          simp only [bind, Option.bind, pure, Pure.pure, guard] at hr1 hr2
          split at hr1
          · cases hr1
          · split at hr2
            · cases hr2
            · simp only [List.map_cons, Option.some.injEq] at hr1 hr2
              have e1 : blk.bytes off1.toInt.toNat = MemByte.byte a1 := by
                have := congrArg List.head? hr1
                simpa [List.range_succ_eq_map] using this
              have e2 : blk.bytes off1.toInt.toNat = MemByte.byte a2 := by
                have := congrArg List.head? hr2
                simpa [List.range_succ_eq_map] using this
              rw [e1] at e2; injection e2
      subst hb0_eq
      have hlenEq : (a1 :: rest1).length = (a1 :: rest2).length := hl1.trans hl2.symm
      rw [hlenEq] at hr1
      rw [hr1, Option.some.injEq] at hr2
      exact map_byte_inj hr2

/-- `uvarintLen b0` is always 1, 2, 4, or 8 depending on `b0.toNat / 64`. -/
theorem uvarintLen_cases (b0 : UInt8) :
    (b0.toNat / 64 = 0 ∧ uvarintLen b0 = 1) ∨
    (b0.toNat / 64 = 1 ∧ uvarintLen b0 = 2) ∨
    (b0.toNat / 64 = 2 ∧ uvarintLen b0 = 4) ∨
    (b0.toNat / 64 = 3 ∧ uvarintLen b0 = 8) := by
  have hlt : b0.toNat < 256 := b0.toBitVec.isLt
  have hq : b0.toNat / 64 = 0 ∨ b0.toNat / 64 = 1 ∨ b0.toNat / 64 = 2 ∨ b0.toNat / 64 = 3 := by omega
  rcases hq with h | h | h | h
  · left; exact ⟨h, by simp [uvarintLen, nat_shiftRight_eq_div, h]⟩
  · right; left; exact ⟨h, by simp [uvarintLen, nat_shiftRight_eq_div, h]⟩
  · right; right; left; exact ⟨h, by simp [uvarintLen, nat_shiftRight_eq_div, h]⟩
  · right; right; right; exact ⟨h, by simp [uvarintLen, nat_shiftRight_eq_div, h]⟩

theorem get_uvarint_case0_val (b0 : UInt8) (h : b0.toNat / 64 = 0) :
    (uvarintVal [b0]).toBitVec = BitVec.ofNat 64 b0.toNat := by
  have hlt : b0.toNat < 64 := by omega
  have hand : b0.toNat &&& 0x3f = b0.toNat := by
    rw [show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, nat_land_pow_sub_one, Nat.mod_eq_of_lt hlt]
  apply BitVec.eq_of_toNat_eq
  change (UInt64.ofNat (b0.toNat &&& 0x3f)).toNat = (BitVec.ofNat 64 b0.toNat).toNat
  rw [hand, uint64_ofNat_toNat, BitVec.toNat_ofNat]

theorem uint64_mul256_add (a b : Nat) :
    UInt64.ofNat a * 256 + UInt64.ofNat b = UInt64.ofNat (a * 256 + b) := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (UInt64.ofNat a * 256 + UInt64.ofNat b).toNat = (UInt64.ofNat (a * 256 + b)).toNat
  simp only [UInt64.toNat_add, UInt64.toNat_mul, uint64_ofNat_toNat, show (256 : UInt64).toNat = 256 from rfl]
  omega

theorem get_uvarint_case1_val (b0 b1 : UInt8) :
    (bswap16BV (BitVec.ofNat 16 (b0.toNat + b1.toNat * 256)) &&& 0x3FFF#16).toNat =
      (uvarintVal [b0, b1]).toNat := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have hlo : (BitVec.ofNat 16 (b0.toNat + b1.toNat * 256)).toNat = b0.toNat + b1.toNat * 256 := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hbs : (bswap16BV (BitVec.ofNat 16 (b0.toNat + b1.toNat * 256))).toNat = b0.toNat * 256 + b1.toNat := by
    simp only [bswap16BV, hlo, BitVec.toNat_ofNat]
    have h1' : (b0.toNat + b1.toNat * 256) % 256 = b0.toNat := by omega
    have h2' : (b0.toNat + b1.toNat * 256) / 256 = b1.toNat := by omega
    rw [h1', h2']; exact Nat.mod_eq_of_lt (by omega)
  simp only [BitVec.toNat_and, hbs, show (0x3FFF#16 : BitVec 16).toNat = 2 ^ 14 - 1 from rfl,
    nat_land_pow_sub_one, uvarintVal, List.foldl, show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, nat_land_pow_sub_one]
  rw [uint64_mul256_add, uint64_ofNat_toNat]
  exact byte_horner2_mod14 _ _ h1

theorem get_uvarint_case2_val (b0 b1 b2 b3 : UInt8) :
    (bswap32BV (BitVec.ofNat 32 (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)) &&&
      0x3FFFFFFF#32).toNat = (uvarintVal [b0, b1, b2, b3]).toNat := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have hlo : (BitVec.ofNat 32 (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)).toNat =
      b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hbs : (bswap32BV (BitVec.ofNat 32 (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216))).toNat =
      b0.toNat * 2^24 + b1.toNat * 2^16 + b2.toNat * 2^8 + b3.toNat := by
    simp only [bswap32BV, hlo, BitVec.toNat_ofNat]
    have e0 : (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216) % 256 = b0.toNat := by omega
    have e1 : (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216) / 256 % 256 = b1.toNat := by omega
    have e2 : (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216) / 65536 % 256 = b2.toNat := by omega
    have e3 : (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216) / 16777216 % 256 = b3.toNat := by omega
    rw [e0, e1, e2, e3]; exact Nat.mod_eq_of_lt (by omega)
  simp only [BitVec.toNat_and, hbs, show (0x3FFFFFFF#32 : BitVec 32).toNat = 2 ^ 30 - 1 from rfl,
    nat_land_pow_sub_one, uvarintVal, List.foldl, show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, nat_land_pow_sub_one]
  rw [uint64_mul256_add, uint64_mul256_add, uint64_mul256_add, uint64_ofNat_toNat]
  exact byte_horner4_mod30 _ _ _ _ h1 h2 h3

theorem get_uvarint_case3_val (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (bswap64BV (BitVec.ofNat 64
      (b0.toNat + b1.toNat * 2^8 + b2.toNat * 2^16 + b3.toNat * 2^24 +
       b4.toNat * 2^32 + b5.toNat * 2^40 + b6.toNat * 2^48 + b7.toNat * 2^56)) &&&
      0x3FFFFFFFFFFFFFFF#64).toNat = (uvarintVal [b0, b1, b2, b3, b4, b5, b6, b7]).toNat := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have h4 : b4.toNat < 256 := b4.toBitVec.isLt
  have h5 : b5.toNat < 256 := b5.toBitVec.isLt
  have h6 : b6.toNat < 256 := b6.toBitVec.isLt
  have h7 : b7.toNat < 256 := b7.toBitVec.isLt
  have ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := le8_byte_extract _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7
  have hltSum : b0.toNat + b1.toNat * 2^8 + b2.toNat * 2^16 + b3.toNat * 2^24 +
      b4.toNat * 2^32 + b5.toNat * 2^40 + b6.toNat * 2^48 + b7.toNat * 2^56 < 2^64 := by
    clear e0 e1 e2 e3 e4 e5 e6 e7; omega
  have hlo : (BitVec.ofNat 64
      (b0.toNat + b1.toNat * 2^8 + b2.toNat * 2^16 + b3.toNat * 2^24 +
       b4.toNat * 2^32 + b5.toNat * 2^40 + b6.toNat * 2^48 + b7.toNat * 2^56)).toNat =
      b0.toNat + b1.toNat * 2^8 + b2.toNat * 2^16 + b3.toNat * 2^24 +
      b4.toNat * 2^32 + b5.toNat * 2^40 + b6.toNat * 2^48 + b7.toNat * 2^56 := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hltSum
  have hbs : (bswap64BV (BitVec.ofNat 64
      (b0.toNat + b1.toNat * 2^8 + b2.toNat * 2^16 + b3.toNat * 2^24 +
       b4.toNat * 2^32 + b5.toNat * 2^40 + b6.toNat * 2^48 + b7.toNat * 2^56))).toNat =
      b0.toNat * 2^56 + b1.toNat * 2^48 + b2.toNat * 2^40 + b3.toNat * 2^32 +
      b4.toNat * 2^24 + b5.toNat * 2^16 + b6.toNat * 2^8 + b7.toNat := by
    simp only [bswap64BV, hlo, BitVec.toNat_ofNat]
    rw [e0, e1, e2, e3, e4, e5, e6, e7]
    exact Nat.mod_eq_of_lt (by clear e0 e1 e2 e3 e4 e5 e6 e7 hlo hltSum; omega)
  simp only [BitVec.toNat_and, hbs, show (0x3FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 62 - 1 from rfl,
    nat_land_pow_sub_one, uvarintVal, List.foldl, show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, nat_land_pow_sub_one]
  rw [uint64_mul256_add, uint64_mul256_add, uint64_mul256_add, uint64_mul256_add,
      uint64_mul256_add, uint64_mul256_add, uint64_mul256_add, uint64_ofNat_toNat]
  exact byte_horner8_mod62 _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7

/-- Round-trip properties for `nghttp3_put_uvarint` (4 widths). -/
theorem put_uvarint_case0 (n : UInt64) (h : n.toNat < 64) :
    let b0 := UInt8.ofNat n.toNat
    uvarintLen b0 = 1 ∧ uvarintVal [b0] = n := by
  have hb0 : (UInt8.ofNat n.toNat).toNat = n.toNat := by rw [uint8_ofNat_toNat]; omega
  refine ⟨by unfold uvarintLen; rw [hb0, nat_shiftRight_eq_div, show n.toNat / 64 = 0 by omega]; rfl, ?_⟩
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (UInt64.ofNat ((UInt8.ofNat n.toNat).toNat &&& 0x3f)).toNat = n.toNat
  rw [hb0, show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, nat_land_pow_sub_one,
    Nat.mod_eq_of_lt h, uint64_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]

theorem put_uvarint_case1 (n : UInt64) (hlo : 64 ≤ n.toNat) (hhi : n.toNat < 16384) :
    let b0 := UInt8.ofNat (n.toNat / 256 ||| 0x40)
    let b1 := UInt8.ofNat (n.toNat % 256)
    uvarintLen b0 = 2 ∧ uvarintVal [b0, b1] = n := by
  have hq : n.toNat / 256 < 64 := by omega
  have hor : n.toNat / 256 ||| 0x40 = n.toNat / 256 + 64 := by
    have := nat_lor_shift_eq_add (a := n.toNat / 256) (b := 1) (k := 6) hq
    simpa using this
  have hb0 : (UInt8.ofNat (n.toNat / 256 ||| 0x40)).toNat = n.toNat / 256 + 64 := by
    rw [hor, uint8_ofNat_toNat]; omega
  have hb1 : (UInt8.ofNat (n.toNat % 256)).toNat = n.toNat % 256 := by
    rw [uint8_ofNat_toNat]; omega
  refine ⟨by unfold uvarintLen; rw [hb0, nat_shiftRight_eq_div, show (n.toNat / 256 + 64) / 64 = 1 by omega]; rfl, ?_⟩
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (uvarintVal [UInt8.ofNat (n.toNat / 256 ||| 0x40), UInt8.ofNat (n.toNat % 256)]).toNat = n.toNat
  simp only [uvarintVal, List.foldl, hb0, hb1, show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, nat_land_pow_sub_one]
  rw [uint64_mul256_add, uint64_ofNat_toNat]
  omega

theorem put_uvarint_case2 (n : UInt64) (hhi : n.toNat < 1073741824) :
    let b0 := UInt8.ofNat ((n.toNat / 2^24) % 256 ||| 0x80)
    let b1 := UInt8.ofNat ((n.toNat / 2^16) % 256)
    let b2 := UInt8.ofNat ((n.toNat / 2^8) % 256)
    let b3 := UInt8.ofNat (n.toNat % 256)
    uvarintLen b0 = 4 ∧ uvarintVal [b0, b1, b2, b3] = n := by
  have hq : (n.toNat / 2^24) % 256 < 64 := by omega
  have hor : (n.toNat / 2^24) % 256 ||| 0x80 = (n.toNat / 2^24) % 256 + 128 := by
    have := nat_lor_shift_eq_add (a := (n.toNat / 2^24) % 256) (b := 2) (k := 6) hq
    simpa using this
  have hb0 : (UInt8.ofNat ((n.toNat / 2^24) % 256 ||| 0x80)).toNat = (n.toNat / 2^24) % 256 + 128 := by
    rw [hor, uint8_ofNat_toNat]; omega
  have hb1 : (UInt8.ofNat ((n.toNat / 2^16) % 256)).toNat = (n.toNat / 2^16) % 256 := by
    rw [uint8_ofNat_toNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have hb2 : (UInt8.ofNat ((n.toNat / 2^8) % 256)).toNat = (n.toNat / 2^8) % 256 := by
    rw [uint8_ofNat_toNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have hb3 : (UInt8.ofNat (n.toNat % 256)).toNat = n.toNat % 256 := by
    rw [uint8_ofNat_toNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have hm0 : ((n.toNat / 2 ^ 24) % 256 + 128) % 2 ^ 6 = (n.toNat / 2 ^ 24) % 256 := by
    clear hb0 hb1 hb2 hb3 hor; omega
  have hlen4 : ((n.toNat / 2^24) % 256 + 128) / 64 = 2 := by clear hb0 hb1 hb2 hb3 hor hm0; omega
  refine ⟨by unfold uvarintLen; rw [hb0, nat_shiftRight_eq_div, hlen4]; rfl, ?_⟩
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (uvarintVal [_, _, _, _]).toNat = n.toNat
  simp only [uvarintVal, List.foldl, hb0, hb1, hb2, hb3, show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, nat_land_pow_sub_one]
  rw [hm0, uint64_mul256_add, uint64_mul256_add, uint64_mul256_add,
      uint64_ofNat_toNat, nat_decomp_4 n.toNat (by clear hb0 hb1 hb2 hb3 hor hm0 hlen4 hq; omega)]
  exact Nat.mod_eq_of_lt n.toBitVec.isLt

theorem put_uvarint_case3 (n : UInt64) (hhi : n.toNat < 2 ^ 62) :
    let b0 := UInt8.ofNat ((n.toNat / 2^56) % 256 ||| 0xC0)
    let b1 := UInt8.ofNat ((n.toNat / 2^48) % 256)
    let b2 := UInt8.ofNat ((n.toNat / 2^40) % 256)
    let b3 := UInt8.ofNat ((n.toNat / 2^32) % 256)
    let b4 := UInt8.ofNat ((n.toNat / 2^24) % 256)
    let b5 := UInt8.ofNat ((n.toNat / 2^16) % 256)
    let b6 := UInt8.ofNat ((n.toNat / 2^8) % 256)
    let b7 := UInt8.ofNat (n.toNat % 256)
    uvarintLen b0 = 8 ∧ uvarintVal [b0, b1, b2, b3, b4, b5, b6, b7] = n := by
  have hq : (n.toNat / 2^56) % 256 < 64 := by omega
  have hor : (n.toNat / 2^56) % 256 ||| 0xC0 = (n.toNat / 2^56) % 256 + 192 := by
    have := nat_lor_shift_eq_add (a := (n.toNat / 2^56) % 256) (b := 3) (k := 6) hq
    simpa using this
  have hmod192 : ∀ a, a < 64 → (a + 192) % 2 ^ 6 = a := fun a ha => by omega
  have hdiv192 : ∀ a, a < 64 → (a + 192) / 64 = 3 := fun a ha => by omega
  have hb0 : (UInt8.ofNat ((n.toNat / 2^56) % 256 ||| 0xC0)).toNat = (n.toNat / 2^56) % 256 + 192 := by
    rw [hor, uint8_ofNat_toNat]; exact Nat.mod_eq_of_lt (Nat.add_lt_add_right hq 192)
  have hb1 : (UInt8.ofNat ((n.toNat / 2^48) % 256)).toNat = (n.toNat / 2^48) % 256 := by rw [uint8_ofNat_toNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have hb2 : (UInt8.ofNat ((n.toNat / 2^40) % 256)).toNat = (n.toNat / 2^40) % 256 := by rw [uint8_ofNat_toNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have hb3 : (UInt8.ofNat ((n.toNat / 2^32) % 256)).toNat = (n.toNat / 2^32) % 256 := by rw [uint8_ofNat_toNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have hb4 : (UInt8.ofNat ((n.toNat / 2^24) % 256)).toNat = (n.toNat / 2^24) % 256 := by rw [uint8_ofNat_toNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have hb5 : (UInt8.ofNat ((n.toNat / 2^16) % 256)).toNat = (n.toNat / 2^16) % 256 := by rw [uint8_ofNat_toNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have hb6 : (UInt8.ofNat ((n.toNat / 2^8) % 256)).toNat = (n.toNat / 2^8) % 256 := by rw [uint8_ofNat_toNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have hb7 : (UInt8.ofNat (n.toNat % 256)).toNat = n.toNat % 256 := by rw [uint8_ofNat_toNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  refine ⟨by unfold uvarintLen; rw [hb0, nat_shiftRight_eq_div, hdiv192 _ hq]; rfl, ?_⟩
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (uvarintVal [_, _, _, _, _, _, _, _]).toNat = n.toNat
  simp only [uvarintVal, List.foldl, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7,
    show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, nat_land_pow_sub_one]
  rw [hmod192 _ hq, uint64_mul256_add, uint64_mul256_add, uint64_mul256_add, uint64_mul256_add,
      uint64_mul256_add, uint64_mul256_add, uint64_mul256_add,
      uint64_ofNat_toNat, nat_decomp_8 n.toNat n.toBitVec.isLt]
  exact Nat.mod_eq_of_lt n.toBitVec.isLt

/-! ## 2. Small `SepLogic.PCM` Stack/Raw Conversion Lemmas -/

theorem encodeTyped_int_eq (ik : IntKind) (v : BitVec ik.bits) :
    encodeTyped? (.int ik) (.int ik v) = some (Mem.encodeInt ik v) := by
  simp [encodeTyped?, scalarKind?, CTy.unqual, encodeScalar?]

theorem encodeInt_length_eq (ik : IntKind) (v : BitVec ik.bits) :
    (Mem.encodeInt ik v).length = ik.bytes := by
  simp [Mem.encodeInt]

theorem encodeTyped_u8_byte (b0 : UInt8) :
    encodeTyped? (.int .u8) (.int .u8 b0.toBitVec) = some [.byte b0] := by
  simp only [encodeTyped?, scalarKind?, CTy.unqual, encodeScalar?, Option.bind,
    ↓reduceDIte, Option.some.injEq, Mem.encodeInt, IntKind.bytes, IntKind.bits,
    List.range, List.range.loop, List.map, Nat.mul_zero, Nat.shiftRight_zero,
    List.cons.injEq, MemByte.byte.injEq, and_true]
  apply uint8_eq_of_toNat; rw [uint8_ofNat_toNat]
  have hlt : b0.toBitVec.toNat < 256 := b0.toBitVec.isLt
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]; rfl

/-- Unpack an integer `StackSlot` into `Dealloc ∗ BlockInfo ∗ PointsToRaw (encodeInt ik v)`. -/
theorem stackSlot_int_unpack {tags : TypeEnv} {b : BlockId} {ty : CTy} {ik : IntKind}
    {v : BitVec ik.bits} (hu : ty.unqual = .int ik) :
    StackSlot tags b ty (.int ik v) ⊢
      pexists fun bm =>
        ⌜bm.perm = .rw ∧ bm.kind = .stack ∧ bm.size = ik.bytes ∧
         bm.baseAddr.toNat % ik.align = 0⌝ ∗
        Dealloc b ik.bytes .stack ∗ BlockInfo b bm ∗
        PointsToRaw b 0 Frac.full (Mem.encodeInt ik v) := by
  have hsk : scalarKind? ty = some (.int ik) := by unfold scalarKind?; rw [hu]
  have hsz : sizeofTy tags ty = ik.bytes := by rw [sizeofTy_scalar tags hsk]; rfl
  have hsk' : scalarKind? ty.stripConst = some (.int ik) := by
    unfold scalarKind?; rw [stripConst_unqual, hu]
  have hal' : alignofTy tags ty.stripConst = ik.align := by rw [alignofTy_scalar tags hsk']; rfl
  have henc : encodeTyped? ty.stripConst (.int ik v) = some (Mem.encodeInt ik v) := by
    rw [← encodeTyped?_unqual, stripConst_unqual, hu]; exact encodeTyped_int_eq ik v
  unfold StackSlot
  refine pexists_elim fun bm => ppure_sep_left fun ⟨hrw, hkd, hbmSz, _⟩ => ?_
  rw [hsz] at hbmSz
  unfold PointsTo
  have hpull : Dealloc b bm.size .stack ∗ BlockInfo b bm ∗
      (pexists fun bm' => pexists fun bs =>
        ⌜encodeTyped? ty.stripConst (.int ik v) = some bs ∧
         (bm'.baseAddr.toNat + 0) % alignofTy tags ty.stripConst = 0 ∧ 0 + bs.length ≤ bm'.size⌝ ∗
        BlockInfo b bm' ∗ PointsToRaw b 0 Frac.full bs) ⊢
      pexists fun bm' => pexists fun bs =>
        ⌜encodeTyped? ty.stripConst (.int ik v) = some bs ∧
         (bm'.baseAddr.toNat + 0) % alignofTy tags ty.stripConst = 0 ∧ 0 + bs.length ≤ bm'.size⌝ ∗
        Dealloc b bm.size .stack ∗ BlockInfo b bm ∗ BlockInfo b bm' ∗ PointsToRaw b 0 Frac.full bs := by
    refine ((psep_assoc _ _ _).mpr.trans ((psep_exists_right _ _).mp)).trans (pexists_elim fun bm' => ?_)
    refine (psep_exists_right _ _).mp.trans (pexists_elim fun bs => ?_)
    exact pexists_intro bm' (pexists_intro bs (by pcm_cancel))
  refine hpull.trans (pexists_elim fun bm' => pexists_elim fun bs => ppure_sep_left fun ⟨henc', hal, _⟩ => ?_)
  rw [henc, Option.some.injEq] at henc'; subst henc'
  rw [hal', Nat.add_zero] at hal
  have hagree : Dealloc b bm.size .stack ∗ BlockInfo b bm ∗ BlockInfo b bm' ∗
      PointsToRaw b 0 Frac.full (Mem.encodeInt ik v) ⊢
      ⌜bm = bm'⌝ ∗ (Dealloc b bm.size .stack ∗ BlockInfo b bm ∗
        PointsToRaw b 0 Frac.full (Mem.encodeInt ik v)) := by
    calc Dealloc b bm.size .stack ∗ BlockInfo b bm ∗ BlockInfo b bm' ∗
          PointsToRaw b 0 Frac.full (Mem.encodeInt ik v)
        ⊢ (BlockInfo b bm ∗ BlockInfo b bm') ∗
            (Dealloc b bm.size .stack ∗ PointsToRaw b 0 Frac.full (Mem.encodeInt ik v)) := by pcm_cancel
      _ ⊢ (⌜bm = bm'⌝ ∗ BlockInfo b bm) ∗
            (Dealloc b bm.size .stack ∗ PointsToRaw b 0 Frac.full (Mem.encodeInt ik v)) :=
          psep_mono_left (BlockInfo_agree b bm bm')
      _ ⊢ ⌜bm = bm'⌝ ∗ (Dealloc b bm.size .stack ∗ BlockInfo b bm ∗
            PointsToRaw b 0 Frac.full (Mem.encodeInt ik v)) := by pcm_cancel
  refine hagree.trans (ppure_sep_left fun hbmEq => ?_)
  subst hbmEq; rw [hbmSz]
  exact pexists_intro bm (psep_pure_intro_left ⟨hrw, hkd, hbmSz, hal⟩ (Entails.refl _))

/-- Repack `Dealloc ∗ BlockInfo ∗ PointsToRaw (encodeInt ik v)` back into `StackSlot`. -/
theorem stackSlot_int_pack {tags : TypeEnv} {b : BlockId} {bm : BlockMeta}
    {ty : CTy} {ik : IntKind} {v : BitVec ik.bits}
    (hu : ty.unqual = .int ik)
    (hrw : bm.perm = .rw) (hkd : bm.kind = .stack) (hbmSz : bm.size = ik.bytes)
    (hal : bm.baseAddr.toNat % ik.align = 0) :
    Dealloc b ik.bytes .stack ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full (Mem.encodeInt ik v) ⊢
      StackSlot tags b ty (.int ik v) := by
  have hsk : scalarKind? ty = some (.int ik) := by unfold scalarKind?; rw [hu]
  have hsz : sizeofTy tags ty = ik.bytes := by rw [sizeofTy_scalar tags hsk]; rfl
  have hsk' : scalarKind? ty.stripConst = some (.int ik) := by
    unfold scalarKind?; rw [stripConst_unqual, hu]
  have hal' : alignofTy tags ty.stripConst = ik.align := by rw [alignofTy_scalar tags hsk']; rfl
  have henc : encodeTyped? ty.stripConst (.int ik v) = some (Mem.encodeInt ik v) := by
    rw [← encodeTyped?_unqual, stripConst_unqual, hu]; exact encodeTyped_int_eq ik v
  have hpos : 0 < ik.bytes := by cases ik <;> decide
  have hlen : (Mem.encodeInt ik v).length = ik.bytes := encodeInt_length_eq ik v
  unfold StackSlot
  refine pexists_intro bm (psep_pure_intro_left ⟨hrw, hkd, by omega, by omega⟩ ?_)
  rw [hbmSz]
  have hpt : BlockInfo b bm ∗ PointsToRaw b 0 Frac.full (Mem.encodeInt ik v) ⊢
      PointsTo tags b 0 Frac.full ty.stripConst (.int ik v) := by
    unfold PointsTo
    refine pexists_intro bm (pexists_intro (Mem.encodeInt ik v) ?_)
    exact psep_pure_intro_left ⟨henc, by rw [hal', Nat.add_zero]; exact hal, by omega⟩ (Entails.refl _)
  calc Dealloc b ik.bytes .stack ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full (Mem.encodeInt ik v)
      ⊢ Dealloc b ik.bytes .stack ∗ (BlockInfo b bm ∗ (BlockInfo b bm ∗ PointsToRaw b 0 Frac.full (Mem.encodeInt ik v))) := by
        pcm_cancel
    _ ⊢ Dealloc b ik.bytes .stack ∗ BlockInfo b bm ∗ PointsTo tags b 0 Frac.full ty.stripConst (.int ik v) :=
        psep_mono_right (psep_mono_right hpt)

/-- Unpack an uninitialized integer `StackSlotUninit` into `Dealloc ∗ BlockInfo ∗ Uninit`. -/
theorem stackSlotUninit_int_unpack {tags : TypeEnv} {b : BlockId} {ty : CTy} {ik : IntKind}
    (hu : ty.unqual = .int ik) :
    StackSlotUninit tags b ty ⊢
      pexists fun bm =>
        ⌜bm.perm = .rw ∧ bm.kind = .stack ∧ bm.size = ik.bytes ∧
         bm.baseAddr.toNat % ik.align = 0⌝ ∗
        Dealloc b ik.bytes .stack ∗ BlockInfo b bm ∗ Uninit b 0 ik.bytes := by
  have hsk : scalarKind? ty = some (.int ik) := by unfold scalarKind?; rw [hu]
  have hsz : sizeofTy tags ty = ik.bytes := by rw [sizeofTy_scalar tags hsk]; rfl
  have hal : alignofTy tags ty = ik.align := by rw [alignofTy_scalar tags hsk]; rfl
  have hpos : 0 < ik.bytes := by cases ik <;> decide
  unfold StackSlotUninit
  refine pexists_elim fun bm => ppure_sep_left fun ⟨hrw, hkd, hbmSz, hba, _⟩ => ?_
  rw [hsz, Nat.max_eq_right (by omega)] at hbmSz
  rw [hal] at hba
  rw [hbmSz]
  exact pexists_intro bm (psep_pure_intro_left ⟨hrw, hkd, hbmSz, hba⟩ (Entails.refl _))

/-- Upgrade `BlockInfo ∗ PointsToRaw b o q [.byte b0]` into `PointsTo tags b o q (.int .u8) (.int .u8 b0.toBitVec)`. -/
theorem raw_byte_to_pointsTo {tags : TypeEnv} {b o : Nat} {bm : BlockMeta} {q : Frac} {b0 : UInt8}
    (hhi : o + 1 ≤ bm.size) :
    BlockInfo b bm ∗ PointsToRaw b o q [.byte b0] ⊢
      PointsTo tags b o q (.int .u8) (.int .u8 b0.toBitVec) := by
  have hal1 : alignofTy tags (.int .u8) = 1 := alignofTy_scalar tags (rfl : scalarKind? (.int .u8) = some (.int .u8))
  unfold PointsTo
  exact pexists_intro bm (pexists_intro [.byte b0]
    (psep_pure_intro_left ⟨encodeTyped_u8_byte b0, by rw [hal1]; exact Nat.mod_one _, by simpa using hhi⟩
      (Entails.refl _)))

/-- Unpack `PointsTo tags b o q (.int .u8) (.int .u8 b0.toBitVec)` back into `PointsToRaw b o q [.byte b0]`. -/
theorem pointsTo_u8_to_raw {tags : TypeEnv} {b o : Nat} {q : Frac} {b0 : UInt8} :
    PointsTo tags b o q (.int .u8) (.int .u8 b0.toBitVec) ⊢
      pexists fun bm => BlockInfo b bm ∗ PointsToRaw b o q [.byte b0] := by
  unfold PointsTo
  refine pexists_elim fun bm => pexists_elim fun bs => ppure_sep_left fun ⟨henc', _, _⟩ => ?_
  rw [encodeTyped_u8_byte b0, Option.some.injEq] at henc'; subst henc'
  exact pexists_intro bm (Entails.refl _)

/-- Upgrade `PointsToRaw b o Frac.full [.byte b0]` + `BlockInfo` (`bm.perm = .rw`) into `PointsToRW` for `.int .u8`. -/
theorem raw_byte_to_pointsToRW {tags : TypeEnv} {b o : Nat} {bm : BlockMeta} {b0 : UInt8}
    (hrw : bm.perm = .rw) (hhi : o + 1 ≤ bm.size) :
    BlockInfo b bm ∗ PointsToRaw b o Frac.full [.byte b0] ⊢
      PointsToRW tags b o (.int .u8) (.int .u8 b0.toBitVec) := by
  unfold PointsToRW
  refine pexists_intro bm (psep_pure_intro_left hrw ?_)
  exact (by pcm_cancel : BlockInfo b bm ∗ PointsToRaw b o Frac.full [.byte b0] ⊢
      BlockInfo b bm ∗ (BlockInfo b bm ∗ PointsToRaw b o Frac.full [.byte b0])).trans
    (psep_mono_right (raw_byte_to_pointsTo hhi))

/-- Unpack `PointsToRW` for `.int .u8` back into `BlockInfo ∗ PointsToRaw [.byte ...]`. -/
theorem pointsToRW_u8_to_raw {tags : TypeEnv} {b o : Nat} {v : BitVec 8} :
    PointsToRW tags b o (.int .u8) (.int .u8 v) ⊢
      pexists fun bm => ⌜bm.perm = .rw ∧ o + 1 ≤ bm.size⌝ ∗
        BlockInfo b bm ∗ PointsToRaw b o Frac.full [.byte (UInt8.ofBitVec v)] := by
  have henc : encodeTyped? (.int .u8) (.int .u8 v) = some [.byte (UInt8.ofBitVec v)] :=
    encodeTyped_u8_byte (UInt8.ofBitVec v)
  unfold PointsToRW PointsTo
  refine pexists_elim fun bm => ppure_sep_left fun hrw => ?_
  refine (psep_exists_right _ _).mp.trans (pexists_elim fun bm' => ?_)
  refine (psep_exists_right _ _).mp.trans (pexists_elim fun bs => ?_)
  refine (psep_left_comm _ _ _).mp.trans (ppure_sep_left fun ⟨henc', _, hhi⟩ => ?_)
  rw [henc, Option.some.injEq] at henc'; subst henc'
  have h1 : BlockInfo b bm ∗ (BlockInfo b bm' ∗ PointsToRaw b o Frac.full [.byte (UInt8.ofBitVec v)]) ⊢
      ⌜bm = bm'⌝ ∗ (BlockInfo b bm ∗ PointsToRaw b o Frac.full [.byte (UInt8.ofBitVec v)]) := by
    calc BlockInfo b bm ∗ (BlockInfo b bm' ∗ PointsToRaw b o Frac.full [.byte (UInt8.ofBitVec v)])
        ⊢ (BlockInfo b bm ∗ BlockInfo b bm') ∗ PointsToRaw b o Frac.full [.byte (UInt8.ofBitVec v)] :=
          (psep_assoc _ _ _).mpr
      _ ⊢ (⌜bm = bm'⌝ ∗ BlockInfo b bm) ∗ PointsToRaw b o Frac.full [.byte (UInt8.ofBitVec v)] :=
          psep_mono_left (BlockInfo_agree b bm bm')
      _ ⊢ ⌜bm = bm'⌝ ∗ (BlockInfo b bm ∗ PointsToRaw b o Frac.full [.byte (UInt8.ofBitVec v)]) :=
          (psep_assoc _ _ _).mp
  refine h1.trans (ppure_sep_left fun hbmEq => ?_)
  subst hbmEq
  exact pexists_intro bm (psep_pure_intro_left ⟨hrw, by simpa using hhi⟩ (Entails.refl _))

/-- Upgrade `PointsToRaw b o Frac.full (bs.map .byte)` to `PointsToRaw b o Frac.full (Mem.encodeInt ...)`
or `PointsToRaw` split/merge at head byte. -/
theorem pointsToRaw_cons_iff (b o : Nat) (q : Frac) (x : MemByte) (xs : List MemByte) :
    PointsToRaw b o q (x :: xs) ⊣⊢ PointsToRaw b o q [x] ∗ PointsToRaw b (o + 1) q xs := by
  have h := PointsToRaw_append b o q [x] xs
  simpa using h

/-- Extract `BlockMeta.ofBlock blk = bm` from `PCMSt m (BlockInfo b bm) F` and `m.blocks b = some blk`. -/
theorem pcmSt_blockInfo_meta {m : Mem} {b : BlockId} {bm : BlockMeta} {blk : Block}
    {F : Heaplet} (hs : PCMSt m (BlockInfo b bm) F) (hb : m.blocks b = some blk) :
    BlockMeta.ofBlock blk = bm := by
  obtain ⟨_, rfl, hcF, hv⟩ := hs
  exact (((Heaplet.ValidIn.op_iff hcF).mp hv).1.2.1 b bm (by simp [Heaplet.metaOnly])).2 blk hb


end Nghttp3.Proof.Conv
