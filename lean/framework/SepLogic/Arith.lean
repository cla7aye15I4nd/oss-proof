import SepLogic.Arr
import SepLogic.Kinds

/-!
# Normalising Arithmetic Side Conditions (`SepLogic.Arith`)

Path conditions and bound checks come out of the semantics as bit-vector terms wrapped
in C's promotion and conversion rules. `c_norm` rewrites them into plain statements
about `Int` (`e.toInt < -6`), which `omega` can then decide. `bv_decide` and
`native_decide` are not used.
-/

namespace C99.Logic

open Machine C99 C99.Sem

theorem toInt_bmod32 (e : BitVec 32) : e.toInt.bmod 4294967296 = e.toInt := by
  have h1 : (BitVec.ofInt 32 e.toInt).toInt = e.toInt.bmod (2 ^ 32) := BitVec.toInt_ofInt _
  rw [BitVec.ofInt_toInt] at h1
  exact h1.symm

/-- The same fact for a variable whose type is spelled `BitVec IntKind.i32.bits`, as the
values bound by a spec are. -/
theorem toInt_bmod_i32 (e : BitVec IntKind.i32.bits) : e.toInt.bmod 4294967296 = e.toInt :=
  toInt_bmod32 e

/-- A value in the range of `int` survives the round trip through 32 bits. -/
theorem bmod32_of_range {x : Int} (h1 : -2147483648 ≤ x) (h2 : x ≤ 2147483647) :
    x.bmod 4294967296 = x := by
  unfold Int.bmod
  simp only []
  split <;> omega

theorem toInt_range32 (e : BitVec 32) : -2147483648 ≤ e.toInt ∧ e.toInt ≤ 2147483647 := by
  have h1 := BitVec.toInt_lt (x := e)
  have h2 := BitVec.le_toInt (x := e)
  omega

theorem ite_bit_toNat_eq_zero {c : Prop} [Decidable c] :
    ((if c then 1#32 else 0#32).toNat = 0) ↔ ¬ c := by
  by_cases h : c <;> simp [h]

theorem ite_bit_toNat_ne_zero {c : Prop} [Decidable c] :
    ((if c then 1#32 else 0#32).toNat ≠ 0) ↔ c := by
  by_cases h : c <;> simp [h]

theorem ite_bit'_toNat_eq_zero {c : Prop} [Decidable c] :
    ((if c then 0#32 else 1#32).toNat = 0) ↔ c := by
  by_cases h : c <;> simp [h]

theorem ite_bit'_toNat_ne_zero {c : Prop} [Decidable c] :
    ((if c then 0#32 else 1#32).toNat ≠ 0) ↔ ¬ c := by
  by_cases h : c <;> simp [h]

/-! `Int.bmod` by a power of two, in the form `omega` understands. -/

theorem bmod_256 (x : Int) : x.bmod 256 = (x + 128) % 256 - 128 := by
  rw [Int.bmod_def]; split <;> omega

theorem bmod_65536 (x : Int) : x.bmod 65536 = (x + 32768) % 65536 - 32768 := by
  rw [Int.bmod_def]; split <;> omega

theorem bmod_4294967296 (x : Int) :
    x.bmod 4294967296 = (x + 2147483648) % 4294967296 - 2147483648 := by
  rw [Int.bmod_def]; split <;> omega

theorem bmod_18446744073709551616 (x : Int) :
    x.bmod 18446744073709551616 =
      (x + 9223372036854775808) % 18446744073709551616 - 9223372036854775808 := by
  rw [Int.bmod_def]; split <;> omega

/-- A bit-and with a small mask is non-negative and at most the mask. The width is
left general so that the statement matches the term the semantics produced. -/
theorem and_toInt_bounds {w : Nat} (a b : BitVec w) (hw : w = 32) {n : Nat} (hb : b.toNat = n)
    (hn : n ≤ 2147483647) : 0 ≤ (a &&& b).toInt ∧ (a &&& b).toInt ≤ n := by
  subst hw
  have h1 : (a &&& b).toNat ≤ n := by
    rw [BitVec.toNat_and, ← hb]; exact Nat.and_le_right
  have h2 := BitVec.toInt_eq_toNat_bmod (a &&& b)
  rw [show ((2:Nat) ^ 32 : Nat) = 4294967296 from rfl] at h2
  rw [h2, bmod_4294967296]
  omega

theorem and_toNat_le {w : Nat} (a b : BitVec w) {n : Nat} (hb : b.toNat = n) :
    (a &&& b).toNat ≤ n := by
  rw [BitVec.toNat_and, ← hb]; exact Nat.and_le_right

/-! ## Shifts of operands that promote to `int`

A shift of a signed (promoted) operand is defined only for a non-negative value and a
representable result; the shift count is a literal in practice. -/

section
variable {cfg : PointerConfig}

theorem ofInt32_toInt_small {c : Int} (hc : 0 ≤ c ∧ c < 32) : (BitVec.ofInt 32 c).toInt = c := by
  rw [BitVec.toInt_ofInt]
  show c.bmod 4294967296 = c
  rw [bmod_4294967296]; omega

theorem toInt_range8 (e : BitVec 8) : -128 ≤ e.toInt ∧ e.toInt ≤ 127 := by
  have h1 := BitVec.toInt_lt (x := e)
  have h2 := BitVec.le_toInt (x := e)
  omega

/-- A byte is zero as a signed number exactly when it is zero as an unsigned one. -/
theorem toInt_eq_zero_iff8 (e : BitVec 8) : e.toInt = 0 ↔ e.toNat = 0 := by
  have h1 := BitVec.toInt_eq_toNat_bmod e
  have h2 := e.isLt
  rw [show ((2 : Nat) ^ 8 : Nat) = 256 from rfl, bmod_256] at h1
  omega

theorem toInt_range16 (e : BitVec 16) : -32768 ≤ e.toInt ∧ e.toInt ≤ 32767 := by
  have h1 := BitVec.toInt_lt (x := e)
  have h2 := BitVec.le_toInt (x := e)
  omega

private theorem in_i32_s8 (a : BitVec 8) : -2147483648 ≤ a.toInt ∧ a.toInt ≤ 2147483647 := by
  have := toInt_range8 a; omega
private theorem in_i32_u8 (a : BitVec 8) :
    -2147483648 ≤ (a.toNat : Int) ∧ (a.toNat : Int) ≤ 2147483647 := by omega
private theorem in_i32_s16 (a : BitVec 16) : -2147483648 ≤ a.toInt ∧ a.toInt ≤ 2147483647 := by
  have := toInt_range16 a; omega
private theorem in_i32_u16 (a : BitVec 16) :
    -2147483648 ≤ (a.toNat : Int) ∧ (a.toNat : Int) ≤ 2147483647 := by omega

/-- The value of an operand whose type promotes to `int` fits in `int`. -/
theorem promote_i32_range {k1 : IntKind} {a : BitVec k1.bits} {i1 : Int}
    (hk : k1.promote = .i32)
    (hi1 : (k1.signed = true ∧ i1 = a.toInt) ∨ (k1.signed = false ∧ i1 = (a.toNat : Int))) :
    -2147483648 ≤ i1 ∧ i1 ≤ 2147483647 := by
  cases k1 <;> simp [IntKind.promote, IntKind.rank] at hk <;>
    simp [IntKind.signed] at hi1 <;> subst hi1
  · exact in_i32_s8 a
  · exact in_i32_u8 a
  · exact in_i32_s16 a
  · exact in_i32_u16 a
  · exact toInt_range32 a

/-- `a >> c` for an operand that promotes to `int`. -/
theorem applyBinary_shr_i32 {tags : TypeEnv} {m : Mem} {k1 : IntKind} {a : BitVec k1.bits}
    {t1 t2 : CTy} {i1 c : Int}
    (hty : applyBinary cfg tags m .shr (.int k1 a) t1 (.int .i32 (BitVec.ofInt 32 c)) t2 =
      evalIntBinary .shr (.int k1 a) (.int .i32 (BitVec.ofInt 32 c)))
    (hk : k1.promote = .i32)
    (hi1 : (k1.signed = true ∧ i1 = a.toInt) ∨ (k1.signed = false ∧ i1 = (a.toNat : Int)))
    (hc : 0 ≤ c ∧ c < 32) (h1 : 0 ≤ i1) :
    applyBinary cfg tags m .shr (.int k1 a) t1 (.int .i32 (BitVec.ofInt 32 c)) t2 =
      some (.int .i32 (BitVec.ofInt 32 (i1 / 2 ^ c.toNat)), .int .i32) := by
  rw [hty]
  have hcv : @BitVec.toInt IntKind.i32.bits (BitVec.ofInt 32 c) = c := ofInt32_toInt_small hc
  have hrng := promote_i32_range hk hi1
  have hpow : (0 : Int) < 2 ^ c.toNat := Int.pow_pos (by decide)
  have hdiv0 : 0 ≤ i1 / 2 ^ c.toNat := Int.ediv_nonneg h1 (Int.le_of_lt hpow)
  have hdiv1 : i1 / 2 ^ c.toNat ≤ i1 := Int.ediv_le_self _ h1
  have hshEq : (BitVec.ofInt 32 i1).sshiftRight c.toNat = BitVec.ofInt 32 (i1 / 2 ^ c.toNat) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    have hi1b : (BitVec.ofInt 32 i1).toInt = i1 := by
      rw [BitVec.toInt_ofInt]; exact bmod32_of_range hrng.1 hrng.2
    have hdivb : (BitVec.ofInt 32 (i1 / 2 ^ c.toNat)).toInt = i1 / 2 ^ c.toNat := by
      rw [BitVec.toInt_ofInt]; exact bmod32_of_range (by omega) (by omega)
    rw [hi1b, hdivb, Int.natCast_pow]
    rfl
  have hv1 : valAsInt? (.int k1 a) = some (k1, i1) := by
    rcases hi1 with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ <;> simp [valAsInt?, hs]
  have hv2 : valAsInt? (.int .i32 (BitVec.ofInt 32 c)) = some (.i32, c) := by
    simp [valAsInt?, IntKind.signed, hcv]
  have hguard : (decide (0 ≤ c) && decide (c < (IntKind.i32.bits : Int))) = true := by
    change (decide (0 ≤ c) && decide (c < (32 : Int))) = true
    simp [hc.1, hc.2]
  simp only [evalIntBinary, hv1, hv2, bind, Option.bind]
  rw [hk]
  simp only [guard, hguard, ↓reduceIte, IntKind.signed, beq_iff_eq, reduceCtorEq, pure]
  exact congrArg (fun x => some (Val.int .i32 x, CTy.int .i32)) hshEq

/-- `a << c` for an operand that promotes to `int`. -/
theorem applyBinary_shl_i32 {tags : TypeEnv} {m : Mem} {k1 : IntKind} {a : BitVec k1.bits}
    {t1 t2 : CTy} {i1 c : Int}
    (hty : applyBinary cfg tags m .shl (.int k1 a) t1 (.int .i32 (BitVec.ofInt 32 c)) t2 =
      evalIntBinary .shl (.int k1 a) (.int .i32 (BitVec.ofInt 32 c)))
    (hk : k1.promote = .i32)
    (hi1 : (k1.signed = true ∧ i1 = a.toInt) ∨ (k1.signed = false ∧ i1 = (a.toNat : Int)))
    (hc : 0 ≤ c ∧ c < 32) (h1 : 0 ≤ i1) (h2 : i1 * 2 ^ c.toNat ≤ 2147483647) :
    applyBinary cfg tags m .shl (.int k1 a) t1 (.int .i32 (BitVec.ofInt 32 c)) t2 =
      some (.int .i32 (BitVec.ofInt 32 (i1 * 2 ^ c.toNat)), .int .i32) := by
  rw [hty]
  have hcv : @BitVec.toInt IntKind.i32.bits (BitVec.ofInt 32 c) = c := ofInt32_toInt_small hc
  have hpow : (0 : Int) < 2 ^ c.toNat := Int.pow_pos (by decide)
  have hmul0 : 0 ≤ i1 * 2 ^ c.toNat := Int.mul_nonneg h1 (Int.le_of_lt hpow)
  have hr : IntKind.i32.inRange (i1 * 2 ^ c.toNat) = true := by
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
      Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte]
    omega
  have hv1 : valAsInt? (.int k1 a) = some (k1, i1) := by
    rcases hi1 with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ <;> simp [valAsInt?, hs]
  have hv2 : valAsInt? (.int .i32 (BitVec.ofInt 32 c)) = some (.i32, c) := by
    simp [valAsInt?, IntKind.signed, hcv]
  have hguard : (decide (0 ≤ c) && decide (c < (IntKind.i32.bits : Int))) = true := by
    change (decide (0 ≤ c) && decide (c < (32 : Int))) = true
    simp [hc.1, hc.2]
  simp only [evalIntBinary, hv1, hv2, bind, Option.bind]
  rw [hk]
  simp only [guard, hguard, h1, ↓reduceIte, IntKind.signed, beq_self_eq_true, ofIntExact, hr, pure]
  rfl

end

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}

/-- `a >> sh`, `a` promoting to `int`, `sh` a literal. The shift count is a variable with
an equation, as in `SafeN.u64_sub_assign`. -/
theorem SafeN.shr_i32 {n : Nat} {k1 : IntKind} {a : BitVec k1.bits} {t1 t2 : CTy} {i1 c : Int}
    {sh : Nat} {v : Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hv : v = .int .i32 (BitVec.ofInt 32 c))
    (hty : applyBinary cfg prog.tags m .shr (.int k1 a) t1 (.int .i32 (BitVec.ofInt 32 c)) t2 =
      evalIntBinary .shr (.int k1 a) (.int .i32 (BitVec.ofInt 32 c)))
    (hk1 : k1.promote = .i32)
    (hi1 : (k1.signed = true ∧ i1 = a.toInt) ∨ (k1.signed = false ∧ i1 = (a.toNat : Int)))
    (hc : c = (sh : Int)) (hsh : sh < 32) (h1 : 0 ≤ i1)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 (BitVec.ofInt 32 (i1 / 2 ^ sh))) (.int .i32)) fs)
        ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v t2)
        (.binRhsF .shr (.int k1 a) t1 :: fs)) ctx mods) env blks m os k) := by
  subst hc hv
  have h := applyBinary_shr_i32 hty hk1 hi1 ⟨by omega, by omega⟩ h1
  rw [Int.toNat_natCast] at h
  exact SafeN.binop h hk

/-- `a << sh`, `a` promoting to `int`, `sh` a literal. -/
theorem SafeN.shl_i32 {n : Nat} {k1 : IntKind} {a : BitVec k1.bits} {t1 t2 : CTy} {i1 c : Int}
    {sh : Nat} {v : Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hv : v = .int .i32 (BitVec.ofInt 32 c))
    (hty : applyBinary cfg prog.tags m .shl (.int k1 a) t1 (.int .i32 (BitVec.ofInt 32 c)) t2 =
      evalIntBinary .shl (.int k1 a) (.int .i32 (BitVec.ofInt 32 c)))
    (hk1 : k1.promote = .i32)
    (hi1 : (k1.signed = true ∧ i1 = a.toInt) ∨ (k1.signed = false ∧ i1 = (a.toNat : Int)))
    (hc : c = (sh : Int)) (hsh : sh < 32) (h1 : 0 ≤ i1) (h2 : i1 * 2 ^ sh ≤ 2147483647)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 (BitVec.ofInt 32 (i1 * 2 ^ sh))) (.int .i32)) fs)
        ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v t2)
        (.binRhsF .shl (.int k1 a) t1 :: fs)) ctx mods) env blks m os k) := by
  subst hc hv
  have h := applyBinary_shl_i32 hty hk1 hi1 ⟨by omega, by omega⟩ h1
    (by rw [Int.toNat_natCast]; exact h2)
  rw [Int.toNat_natCast] at h
  exact SafeN.binop h hk

end

/-! ## Unsigned counters -/

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}

/-- `unsigned + int`: wraps, and equals plain bit-vector addition. -/
theorem applyBinary_u32_addi {tags : TypeEnv} {m : Mem} {a : BitVec 32} {lty : CTy} {d : Int}
    (hty : applyBinary cfg tags m .add (.int .u32 a) lty (.int .i32 (BitVec.ofInt 32 d)) (.int .i32) =
      evalIntBinary .add (.int .u32 a) (.int .i32 (BitVec.ofInt 32 d)))
    (hd : -2147483648 ≤ d ∧ d ≤ 2147483647) :
    applyBinary cfg tags m .add (.int .u32 a) lty (.int .i32 (BitVec.ofInt 32 d)) (.int .i32) =
      some (.int .u32 (a + BitVec.ofInt 32 d), .int .u32) := by
  rw [hty]
  have hdv : (BitVec.ofInt 32 d).toInt = d := by
    rw [BitVec.toInt_ofInt]
    show d.bmod 4294967296 = d
    rw [bmod_4294967296]; omega
  have hs : IntKind.i32.signed = true := rfl
  have hu : IntKind.u32.signed = false := rfl
  have hua : IntKind.usualArith .u32 .i32 = .u32 := rfl
  have hb : IntKind.u32.bits = 32 := rfl
  simp only [evalIntBinary, valAsInt?, hs, hu, hua, ofIntExact, bind, Option.bind,
    Bool.false_eq_true, ↓reduceIte]
  show some (Val.int .u32 (BitVec.ofInt 32 (((BitVec.ofInt 32 (a.toNat : Int)).toNat : Int) +
    ((BitVec.ofInt 32 (BitVec.ofInt 32 d).toInt).toNat : Int))), CTy.int .u32) = _
  rw [hdv]
  refine congrArg some (congrArg (fun x => (Val.int .u32 x, CTy.int .u32)) ?_)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_add, Nat.reducePow]
  omega

/-- `unsigned long + int`. -/
theorem applyBinary_u64_addi {tags : TypeEnv} {m : Mem} {a : BitVec 64} {lty : CTy} {d : Int}
    (hty : applyBinary cfg tags m .add (.int .u64 a) lty (.int .i32 (BitVec.ofInt 32 d)) (.int .i32) =
      evalIntBinary .add (.int .u64 a) (.int .i32 (BitVec.ofInt 32 d)))
    (hd : -2147483648 ≤ d ∧ d ≤ 2147483647) :
    applyBinary cfg tags m .add (.int .u64 a) lty (.int .i32 (BitVec.ofInt 32 d)) (.int .i32) =
      some (.int .u64 (a + BitVec.ofInt 64 d), .int .u64) := by
  rw [hty]
  have hdv : (BitVec.ofInt 32 d).toInt = d := by
    rw [BitVec.toInt_ofInt]
    show d.bmod 4294967296 = d
    rw [bmod_4294967296]; omega
  have hs : IntKind.i32.signed = true := rfl
  have hu : IntKind.u64.signed = false := rfl
  have hua : IntKind.usualArith .u64 .i32 = .u64 := rfl
  have hb : IntKind.u64.bits = 64 := rfl
  simp only [evalIntBinary, valAsInt?, hs, hu, hua, ofIntExact, bind, Option.bind,
    Bool.false_eq_true, ↓reduceIte]
  show some (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (a.toNat : Int)).toNat : Int) +
    ((BitVec.ofInt 64 (BitVec.ofInt 32 d).toInt).toNat : Int))), CTy.int .u64) = _
  rw [hdv]
  refine congrArg some (congrArg (fun x => (Val.int .u64 x, CTy.int .u64)) ?_)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_add, Nat.reducePow]
  omega

theorem toNat_add_one32 (a : BitVec 32) (h : a.toNat < 4294967295) :
    (a + BitVec.ofInt 32 1).toNat = a.toNat + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofInt, Nat.reducePow]
  omega

theorem toNat_add_one64 (a : BitVec 64) (h : a.toNat < 18446744073709551615) :
    (a + BitVec.ofInt 64 1).toNat = a.toNat + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofInt, Nat.reducePow]
  omega

theorem add_ofInt_neg_one {w : Nat} (a : BitVec w) :
    a + BitVec.ofInt w (-1) = a - BitVec.ofInt w 1 := by
  rw [BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]

/-- A decrement that does not wrap. -/
theorem toNat_dec32 (a : BitVec 32) (h : 0 < a.toNat) :
    (a + BitVec.ofInt 32 (-1)).toNat = a.toNat - 1 := by
  rw [add_ofInt_neg_one, BitVec.toNat_sub, BitVec.toNat_ofInt]
  simp only [Nat.reducePow]
  omega

theorem toNat_dec64 (a : BitVec 64) (h : 0 < a.toNat) :
    (a + BitVec.ofInt 64 (-1)).toNat = a.toNat - 1 := by
  rw [add_ofInt_neg_one, BitVec.toNat_sub, BitVec.toNat_ofInt]
  simp only [Nat.reducePow]
  omega

/-- Subtracting a small non-negative constant that does not wrap. -/
theorem toNat_sub_lit64 (a : BitVec 64) (d : Int) (h0 : 0 ≤ d) (h1 : d ≤ a.toNat) :
    (a - BitVec.ofInt 64 d).toNat = a.toNat - d.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofInt]
  simp only [Nat.reducePow]
  omega

/-- `(unsigned long)(p - q)` for a non-negative pointer difference `d`: the value that
ends up in an `unsigned long` object is `d`. -/
theorem toNat_u64_of_ptrdiff {d : Int} (h0 : 0 ≤ d) (h1 : d < 9223372036854775808) :
    (BitVec.ofInt 64 ↑(BitVec.ofInt 64 (BitVec.ofInt 64 d).toInt).toNat).toNat = d.toNat := by
  have h2 : (BitVec.ofInt 64 d).toInt = d := by
    rw [BitVec.toInt_ofInt]
    simp only [Nat.reducePow, bmod_18446744073709551616]
    omega
  rw [h2, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  simp only [Nat.reducePow]
  omega

/-- `unsigned long - int`: wraps, and equals plain bit-vector subtraction. -/
theorem applyBinary_u64_subi {tags : TypeEnv} {m : Mem} {a : BitVec 64} {lty vty : CTy} {d : Int}
    (hty : applyBinary cfg tags m .sub (.int .u64 a) lty (.int .i32 (BitVec.ofInt 32 d)) vty =
      evalIntBinary .sub (.int .u64 a) (.int .i32 (BitVec.ofInt 32 d)))
    (hd : -2147483648 ≤ d ∧ d ≤ 2147483647) :
    applyBinary cfg tags m .sub (.int .u64 a) lty (.int .i32 (BitVec.ofInt 32 d)) vty =
      some (.int .u64 (a - BitVec.ofInt 64 d), .int .u64) := by
  rw [hty]
  have hdv : (BitVec.ofInt 32 d).toInt = d := by
    rw [BitVec.toInt_ofInt]
    show d.bmod 4294967296 = d
    rw [bmod_4294967296]; omega
  have hs : IntKind.i32.signed = true := rfl
  have hu : IntKind.u64.signed = false := rfl
  have hua : IntKind.usualArith .u64 .i32 = .u64 := rfl
  simp only [evalIntBinary, valAsInt?, hs, hu, hua, ofIntExact, bind, Option.bind,
    Bool.false_eq_true, ↓reduceIte]
  show some (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (a.toNat : Int)).toNat : Int) -
    ((BitVec.ofInt 64 (BitVec.ofInt 32 d).toInt).toNat : Int))), CTy.int .u64) = _
  rw [hdv]
  refine congrArg some (congrArg (fun x => (Val.int .u64 x, CTy.int .u64)) ?_)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_sub, Nat.reducePow]
  omega

/-- `long % unsigned` with a positive constant divisor: the remainder is representable. -/
theorem applyBinary_i64_mod_u32 {tags : TypeEnv} {m : Mem} {a : BitVec 64} {t1 t2 : CTy} {c : Int}
    (hty : applyBinary cfg tags m .mod (.int .i64 a) t1 (.int .u32 (BitVec.ofInt 32 c)) t2 =
      evalIntBinary .mod (.int .i64 a) (.int .u32 (BitVec.ofInt 32 c)))
    (hc : 0 < c ∧ c < 4294967296) :
    applyBinary cfg tags m .mod (.int .i64 a) t1 (.int .u32 (BitVec.ofInt 32 c)) t2 =
      some (.int .i64 (BitVec.ofInt 64 (Int.tmod a.toInt c)), .int .i64) := by
  rw [hty]
  have h1 : (((BitVec.ofInt 32 c).toNat : Nat) : Int) = c := by
    rw [BitVec.toNat_ofInt]; simp only [Nat.reducePow]; omega
  have h2 : (BitVec.ofInt 64 a.toInt).toInt = a.toInt := by rw [BitVec.ofInt_toInt]
  have h3 : (BitVec.ofInt 64 c).toInt = c := by
    rw [BitVec.toInt_ofInt]
    show c.bmod 18446744073709551616 = c
    rw [bmod_18446744073709551616]; omega
  have hs : IntKind.i64.signed = true := rfl
  have hu : IntKind.u32.signed = false := rfl
  have hua : IntKind.usualArith .i64 .u32 = .i64 := rfl
  have hlo := Int.lt_tmod_of_pos a.toInt hc.1
  have hhi := Int.tmod_lt_of_pos a.toInt hc.1
  have hr : IntKind.i64.inRange (Int.tmod a.toInt c) = true := by
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
      Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte]
    omega
  have hne : (c == 0) = false := by
    have : c ≠ 0 := by omega
    simpa using this
  simp only [evalIntBinary, valAsInt?, ofIntExact, bind, Option.bind]
  dsimp only [usualArith_i64_u32, IntKind.signed, IntKind.bits]
  simp only [Bool.false_eq_true, ↓reduceIte, h1, h2, h3, hne, hr]
  rfl

/-- A value of integer type passes unchanged through a cast to that type, whatever
`typedef` or qualifier the type is written with. -/
theorem castVal_int_same {m : Mem} {ty : CTy} {k : IntKind} (hu : ty.unqual = .int k)
    (bv : BitVec k.bits) : castVal m ty (.int k bv) = some (.int k bv) := by
  have h := C99.Proof.castVal_int_self m k bv
  unfold castVal at h ⊢
  rw [hu]
  exact h

/-- `x -= c` on an `unsigned long` object, `c` an `int` constant. The operand is a
variable with an equation, so that applying the rule to a state with another frame fails
on the frame instead of unifying `BitVec.ofInt 32 ?d` with whatever value is on top. -/
theorem SafeN.u64_sub_assign {n : Nat} {b : BlockId} {ty vty : CTy} {kd : AllocKind}
    {a : BitVec 64} {d : Int} {v : Val} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hv : v = .int .i32 (BitVec.ofInt 32 d))
    (hS : St m atoms F)
    (hi : nth? atoms i = some (slot prog.tags kd b ty (some (.int .u64 a))))
    (hu : ty.unqual = .int .u64) (hnc : ty.isConst = false)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags ty) = false)
    (hty : applyBinary cfg prog.tags m .sub (.int .u64 a) ty (.int .i32 (BitVec.ofInt 32 d)) vty =
      evalIntBinary .sub (.int .u64 a) (.int .i32 (BitVec.ofInt 32 d)))
    (hd : -2147483648 ≤ d ∧ d ≤ 2147483647)
    (hk : ∀ m', St m'
        (replaceAt atoms i (slot prog.tags kd b ty (some (.int .u64 (a - BitVec.ofInt 64 d))))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (.int .u64 (a - BitVec.ofInt 64 d)) ty) fs) ctx
          (⟨b, 0, sizeofTy prog.tags ty⟩ :: mods)) env blks m' os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v vty)
        (.assignRhsF .subEq b 0 ty :: fs)) ctx mods) env blks m os k) := by
  subst hv
  exact SafeN.assign_op rfl hS hi (by unfold scalarKind?; rw [hu]) hnc hmods
    (applyBinary_u64_subi hty hd) (castVal_int_same hu _) hk

/-- `x %= c` on a `long` object, `c` a positive `unsigned` constant. -/
theorem SafeN.i64_mod_assign_u32 {n : Nat} {b : BlockId} {ty vty : CTy} {kd : AllocKind}
    {a : BitVec 64} {c : Int} {v : Val} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hv : v = .int .u32 (BitVec.ofInt 32 c))
    (hS : St m atoms F)
    (hi : nth? atoms i = some (slot prog.tags kd b ty (some (.int .i64 a))))
    (hu : ty.unqual = .int .i64) (hnc : ty.isConst = false)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags ty) = false)
    (hty : applyBinary cfg prog.tags m .mod (.int .i64 a) ty (.int .u32 (BitVec.ofInt 32 c)) vty =
      evalIntBinary .mod (.int .i64 a) (.int .u32 (BitVec.ofInt 32 c)))
    (hc : 0 < c ∧ c < 4294967296)
    (hk : ∀ m', St m'
        (replaceAt atoms i
          (slot prog.tags kd b ty (some (.int .i64 (BitVec.ofInt 64 (Int.tmod a.toInt c)))))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (.int .i64 (BitVec.ofInt 64 (Int.tmod a.toInt c))) ty) fs) ctx
          (⟨b, 0, sizeofTy prog.tags ty⟩ :: mods)) env blks m' os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v vty)
        (.assignRhsF .modEq b 0 ty :: fs)) ctx mods) env blks m os k) := by
  subst hv
  exact SafeN.assign_op rfl hS hi (by unfold scalarKind?; rw [hu]) hnc hmods
    (applyBinary_i64_mod_u32 hty hc) (castVal_int_same hu _) hk

/-- `++x`, `x++`, `--x`, `x--` on an `unsigned` object: it wraps, and the new value is
plain bit-vector arithmetic. -/
theorem SafeN.u32_inc_dec {n : Nat} {b : BlockId} {ty lty : CTy} {kd : AllocKind} {op : IncDecOp}
    {a : BitVec 32} {res : Val} {d : Int} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (slot prog.tags kd b ty (some (.int .u32 a))))
    (hlty : lty.unqual = ty.unqual) (hsk : scalarKind? ty = some (.int .u32))
    (hnc : lty.isConst = false)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags lty) = false)
    (hd : d = incDecDelta op)
    (hty : applyBinary cfg prog.tags m .add (.int .u32 a) lty (.int .i32 (BitVec.ofInt 32 d)) (.int .i32) =
      evalIntBinary .add (.int .u32 a) (.int .i32 (BitVec.ofInt 32 d)))
    (hres : (incDecIsPre op = true ∧ res = .int .u32 (a + BitVec.ofInt 32 d)) ∨
      (incDecIsPre op = false ∧ res = .int .u32 a))
    (hk : ∀ m', St m'
        (replaceAt atoms i (slot prog.tags kd b ty (some (.int .u32 (a + BitVec.ofInt 32 d))))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval res lty) fs) ctx (⟨b, 0, sizeofTy prog.tags lty⟩ :: mods))
          env blks m' os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b 0 lty) (.incDecF op :: fs)) ctx mods) env blks m os k) := by
  subst hd
  have hb : -2147483648 ≤ incDecDelta op ∧ incDecDelta op ≤ 2147483647 := by
    cases op <;> (simp only [incDecDelta]; omega)
  exact SafeN.inc_dec hS hi hlty hsk hnc hmods (applyBinary_u32_addi hty hb) rfl hres hk

/-- `++x`, `x++`, `--x`, `x--` on an `unsigned long` object: it wraps, and the new value is
plain bit-vector arithmetic. -/
theorem SafeN.u64_inc_dec {n : Nat} {b : BlockId} {ty lty : CTy} {kd : AllocKind} {op : IncDecOp}
    {a : BitVec 64} {res : Val} {d : Int} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (slot prog.tags kd b ty (some (.int .u64 a))))
    (hlty : lty.unqual = ty.unqual) (hsk : scalarKind? ty = some (.int .u64))
    (hnc : lty.isConst = false)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags lty) = false)
    (hd : d = incDecDelta op)
    (hty : applyBinary cfg prog.tags m .add (.int .u64 a) lty (.int .i32 (BitVec.ofInt 32 d)) (.int .i32) =
      evalIntBinary .add (.int .u64 a) (.int .i32 (BitVec.ofInt 32 d)))
    (hres : (incDecIsPre op = true ∧ res = .int .u64 (a + BitVec.ofInt 64 d)) ∨
      (incDecIsPre op = false ∧ res = .int .u64 a))
    (hk : ∀ m', St m'
        (replaceAt atoms i (slot prog.tags kd b ty (some (.int .u64 (a + BitVec.ofInt 64 d))))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval res lty) fs) ctx (⟨b, 0, sizeofTy prog.tags lty⟩ :: mods))
          env blks m' os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b 0 lty) (.incDecF op :: fs)) ctx mods) env blks m os k) := by
  subst hd
  have hb : -2147483648 ≤ incDecDelta op ∧ incDecDelta op ≤ 2147483647 := by
    cases op <;> (simp only [incDecDelta]; omega)
  exact SafeN.inc_dec hS hi hlty hsk hnc hmods (applyBinary_u64_addi hty hb) rfl hres hk

/-! ## Signed counters -/

/-- A value in the range of `int`, stored in 32 bits and read back. -/
theorem ofInt32_toInt_of_range {x : Int} (h : -2147483648 ≤ x ∧ x ≤ 2147483647) :
    (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  exact bmod32_of_range h.1 h.2

/-- `int + int` where the right operand is a constant: defined when the sum is
representable. -/
theorem applyBinary_i32_addi {tags : TypeEnv} {m : Mem} {a : BitVec 32} {lty : CTy} {d : Int}
    (hty : applyBinary cfg tags m .add (.int .i32 a) lty (.int .i32 (BitVec.ofInt 32 d)) (.int .i32) =
      evalIntBinary .add (.int .i32 a) (.int .i32 (BitVec.ofInt 32 d)))
    (hd : -2147483648 ≤ d ∧ d ≤ 2147483647)
    (h : -2147483648 ≤ a.toInt + d ∧ a.toInt + d ≤ 2147483647) :
    applyBinary cfg tags m .add (.int .i32 a) lty (.int .i32 (BitVec.ofInt 32 d)) (.int .i32) =
      some (.int .i32 (BitVec.ofInt 32 (a.toInt + d)), .int .i32) := by
  have hdv : (BitVec.ofInt 32 d).toInt = d := ofInt32_toInt_of_range hd
  have h2 := applyBinary_i32_add (cfg := cfg) (tags := tags) (m := m) (a := a)
    (b := BitVec.ofInt 32 d) (by rw [hdv]; exact h)
  have h3 : applyBinary cfg tags m .add (.int .i32 a) (.int .i32) (.int .i32 (BitVec.ofInt 32 d))
      (.int .i32) = evalIntBinary .add (.int .i32 a) (.int .i32 (BitVec.ofInt 32 d)) := rfl
  rw [hty, ← h3, h2, hdv]

/-- `++x`, `x++`, `--x`, `x--` on an `int` object: the new value must be representable
(signed overflow is undefined). -/
theorem SafeN.i32_inc_dec {n : Nat} {b : BlockId} {ty lty : CTy} {kd : AllocKind} {op : IncDecOp}
    {a : BitVec 32} {res : Val} {d : Int} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (slot prog.tags kd b ty (some (.int .i32 a))))
    (hlty : lty.unqual = ty.unqual) (hsk : scalarKind? ty = some (.int .i32))
    (hnc : lty.isConst = false)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags lty) = false)
    (hd : d = incDecDelta op)
    (hty : applyBinary cfg prog.tags m .add (.int .i32 a) lty (.int .i32 (BitVec.ofInt 32 d)) (.int .i32) =
      evalIntBinary .add (.int .i32 a) (.int .i32 (BitVec.ofInt 32 d)))
    (hrange : -2147483648 ≤ a.toInt + d ∧ a.toInt + d ≤ 2147483647)
    (hres : (incDecIsPre op = true ∧ res = .int .i32 (BitVec.ofInt 32 (a.toInt + d))) ∨
      (incDecIsPre op = false ∧ res = .int .i32 a))
    (hk : ∀ m', St m'
        (replaceAt atoms i (slot prog.tags kd b ty (some (.int .i32 (BitVec.ofInt 32 (a.toInt + d)))))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval res lty) fs) ctx (⟨b, 0, sizeofTy prog.tags lty⟩ :: mods))
          env blks m' os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b 0 lty) (.incDecF op :: fs)) ctx mods) env blks m os k) := by
  subst hd
  have hb : -2147483648 ≤ incDecDelta op ∧ incDecDelta op ≤ 2147483647 := by
    cases op <;> (simp only [incDecDelta]; omega)
  exact SafeN.inc_dec hS hi hlty hsk hnc hmods (applyBinary_i32_addi hty hb hrange) rfl hres hk

end

/-! ## Comparisons, as propositions

These are equations between propositions, and their proofs are not `rfl`: `c_norm`
rewrites with them (before it looks inside the comparison) instead of unfolding `cmpOrd`
definitionally. After a definitional unfolding the proof term no longer says how
`cmpOrd .lt a b` became `decide (a < b)`, and the kernel finds out by evaluating
`Int.decLt a b`; with `a` the cast of a natural number and `b` a literal that evaluation
recurses once per unit of `b`, which the kernel gives up on for a constant like `16180`. -/

theorem cmpOrd_lt_true (a b : Int) : (cmpOrd .lt a b = true) = (a < b) := by simp [cmpOrd]

theorem cmpOrd_le_true (a b : Int) : (cmpOrd .le a b = true) = (a ≤ b) := by simp [cmpOrd]

theorem cmpOrd_gt_true (a b : Int) : (cmpOrd .gt a b = true) = (b < a) := by simp [cmpOrd]

theorem cmpOrd_ge_true (a b : Int) : (cmpOrd .ge a b = true) = (b ≤ a) := by simp [cmpOrd]

theorem cmpOrd_eq_true (a b : Int) : (cmpOrd .eq a b = true) = (a = b) := by simp [cmpOrd]

theorem cmpOrd_ne_true (a b : Int) : (cmpOrd .ne a b = true) = (¬ a = b) := by simp [cmpOrd]

/-! ## `+`, `-`, `*` in `int`, for operands of any type that promotes to `int` -/

/-- The mathematical result of the three operators whose `int` result must be
representable. -/
def arithInt : BinOp → Int → Int → Option Int
  | .add, x, y => some (x + y)
  | .sub, x, y => some (x - y)
  | .mul, x, y => some (x * y)
  | _, _, _ => none

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}

/-- `a op b` for `op` one of `+`, `-`, `*` and operands that both promote to `int`
(`char`, `unsigned char`, `short`, `int`, …): defined when the mathematical result `r` is
representable in `int`. -/
theorem applyBinary_i32_arith {tags : TypeEnv} {m : Mem} {op : BinOp} {k1 k2 : IntKind}
    {a : BitVec k1.bits} {b : BitVec k2.bits} {t1 t2 : CTy} {i1 i2 r : Int}
    (hty : applyBinary cfg tags m op (.int k1 a) t1 (.int k2 b) t2 =
      evalIntBinary op (.int k1 a) (.int k2 b))
    (hk1 : k1.promote = .i32) (hk2 : k2.promote = .i32)
    (hi1 : (k1.signed = true ∧ i1 = a.toInt) ∨ (k1.signed = false ∧ i1 = (a.toNat : Int)))
    (hi2 : (k2.signed = true ∧ i2 = b.toInt) ∨ (k2.signed = false ∧ i2 = (b.toNat : Int)))
    (hop : arithInt op i1 i2 = some r)
    (hr : -2147483648 ≤ r ∧ r ≤ 2147483647) :
    applyBinary cfg tags m op (.int k1 a) t1 (.int k2 b) t2 =
      some (.int .i32 (BitVec.ofInt 32 r), .int .i32) := by
  rw [hty]
  have h1 := promote_i32_range hk1 hi1
  have h2 := promote_i32_range hk2 hi2
  have hv1 : valAsInt? (.int k1 a) = some (k1, i1) := by
    rcases hi1 with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ <;> simp [valAsInt?, hs]
  have hv2 : valAsInt? (.int k2 b) = some (k2, i2) := by
    rcases hi2 with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ <;> simp [valAsInt?, hs]
  have hua : IntKind.usualArith k1 k2 = .i32 := by
    unfold IntKind.usualArith
    simp [hk1, hk2]
  have hb1 : i1.bmod 4294967296 = i1 := bmod32_of_range h1.1 h1.2
  have hb2 : i2.bmod 4294967296 = i2 := bmod32_of_range h2.1 h2.2
  have hr' : IntKind.i32.inRange r = true := by
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
      Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte]
    omega
  cases op <;> simp [arithInt] at hop <;> subst hop <;>
    (simp only [evalIntBinary, hv1, hv2, bind, Option.bind]
     rw [hua]
     simp [IntKind.signed, IntKind.bits, hb1, hb2, ofIntExact, hr'])

/-- The rule for `applyBinary_i32_arith`. -/
theorem SafeN.arith_i32 {n : Nat} {op : BinOp} {k1 k2 : IntKind}
    {a : BitVec k1.bits} {b : BitVec k2.bits} {t1 t2 : CTy} {i1 i2 r : Int}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hty : applyBinary cfg prog.tags m op (.int k1 a) t1 (.int k2 b) t2 =
      evalIntBinary op (.int k1 a) (.int k2 b))
    (hk1 : k1.promote = .i32) (hk2 : k2.promote = .i32)
    (hi1 : (k1.signed = true ∧ i1 = a.toInt) ∨ (k1.signed = false ∧ i1 = (a.toNat : Int)))
    (hi2 : (k2.signed = true ∧ i2 = b.toInt) ∨ (k2.signed = false ∧ i2 = (b.toNat : Int)))
    (hop : arithInt op i1 i2 = some r)
    (hr : -2147483648 ≤ r ∧ r ≤ 2147483647)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 (BitVec.ofInt 32 r)) (.int .i32)) fs) ctx mods)
        env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int k2 b) t2) (.binRhsF op (.int k1 a) t1 :: fs)) ctx mods)
        env blks m os k) :=
  SafeN.binop (applyBinary_i32_arith hty hk1 hk2 hi1 hi2 hop hr) hk

end

/-! ## `unsigned / unsigned` -/

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}

/-- `a / b` and `a % b` on `unsigned`: defined when the divisor is not zero. The rule does
not say what the result is. -/
theorem applyBinary_u32_divmod {tags : TypeEnv} {m : Mem} {op : BinOp} {a b : BitVec 32}
    {t1 t2 : CTy}
    (hty : applyBinary cfg tags m op (.int .u32 a) t1 (.int .u32 b) t2 =
      evalIntBinary op (.int .u32 a) (.int .u32 b))
    (hop : op = .div ∨ op = .mod) (hb : b.toNat ≠ 0) :
    ∃ r : BitVec 32, applyBinary cfg tags m op (.int .u32 a) t1 (.int .u32 b) t2 =
      some (.int .u32 r, .int .u32) := by
  rw [hty]
  have hu : IntKind.u32.signed = false := rfl
  have hua : IntKind.usualArith .u32 .u32 = .u32 := rfl
  rcases hop with rfl | rfl <;>
    (simp only [evalIntBinary, valAsInt?, hu, bind, Option.bind, Bool.false_eq_true, ↓reduceIte]
     rw [hua]
     simp [IntKind.signed, IntKind.bits, ofIntExact, hb]
     exact ⟨_, rfl⟩)

/-- The rule for `applyBinary_u32_divmod`. -/
theorem SafeN.udivmod_u32 {n : Nat} {op : BinOp} {a b : BitVec 32} {t1 t2 : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hty : applyBinary cfg prog.tags m op (.int .u32 a) t1 (.int .u32 b) t2 =
      evalIntBinary op (.int .u32 a) (.int .u32 b))
    (hop : op = .div ∨ op = .mod) (hb : b.toNat ≠ 0)
    (hk : ∀ r : BitVec 32, SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u32 r) (.int .u32)) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u32 b) t2) (.binRhsF op (.int .u32 a) t1 :: fs)) ctx mods)
        env blks m os k) := by
  obtain ⟨r, hr⟩ := applyBinary_u32_divmod (cfg := cfg) (tags := prog.tags) (m := m) hty hop hb
  exact SafeN.binop hr (hk r)

end

/-- Rewrite a path condition or a bound check into integer arithmetic. -/
macro "c_norm" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp [IntKind.usualArith, IntKind.promote, IntKind.rank, IntKind.signed, IntKind.bits,
      ↓cmpOrd_lt_true, ↓cmpOrd_le_true, ↓cmpOrd_gt_true, ↓cmpOrd_ge_true, ↓cmpOrd_eq_true,
      ↓cmpOrd_ne_true,
      cmpOrd, ofIntCast, BitVec.ofInt_toInt, BitVec.toInt_ofInt,
      BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow,
      toInt_bmod32, toInt_bmod_i32, ite_bit_toNat_eq_zero, ite_bit_toNat_ne_zero,
      ite_bit'_toNat_eq_zero, ite_bit'_toNat_ne_zero] $[$loc]?)

/-- Decide a linear side condition: directly, or after turning the remaining
bit-vector conversions into `%` by a literal. Only the main goal is looked at. -/
macro "c_arith" : tactic =>
  `(tactic| focus (first
    | omega
    | ((try dsimp only); omega)
    | (simp only [bmod_256, bmod_65536, bmod_4294967296, bmod_18446744073709551616] at *;
       first | done | omega)
    | ((try c_norm at *);
       (try simp only [bmod_256, bmod_65536, bmod_4294967296, bmod_18446744073709551616] at *);
       (try simp (disch := omega) only [IntKind.bits, ofInt32_toInt_of_range]);
       first | done | omega)))

end C99.Logic
