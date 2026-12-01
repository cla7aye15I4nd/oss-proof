import SepLogic.Tactic

/-!
# More Integer Operators (`SepLogic.IntOps`)

Rules for the integer operators whose result the semantics only defines under a side
condition that `rfl` cannot decide on a symbolic operand, beyond those of
`SepLogic.Arith`:

* `-a` for an operand that promotes to `int` (`SafeN.neg_i32`): `a` is not `INT_MIN`;
* `+`, `-`, `*` in `long` (`SafeN.arith_i64`): the result is representable;
* `a << c` in `long` with a symbolic count (`SafeN.shl_i64`);
* `a << c` and `a >> c` on `unsigned` and `unsigned long` with a symbolic count
  (`SafeN.shl_u`, `SafeN.shr_u`): the count is less than the width.

As everywhere, the operand on top of the expression stack is a variable with an equation.
-/

namespace C99.Logic

open Machine C99 C99.Sem

theorem toInt_range64 (e : BitVec 64) :
    -9223372036854775808 ≤ e.toInt ∧ e.toInt ≤ 9223372036854775807 := by
  have h1 := BitVec.toInt_lt (x := e)
  have h2 := BitVec.le_toInt (x := e)
  omega

/-- A non-negative `int` read as `unsigned` is the same number. -/
theorem toNat_eq_toInt_of_nonneg32 (x : BitVec 32) (h : 0 ≤ x.toInt) : (x.toNat : Int) = x.toInt := by
  have h1 := BitVec.toInt_eq_toNat_cond x
  have h2 := x.isLt
  simp only [Nat.reducePow] at h1
  split at h1 <;> omega

/-- A value in the range of `long` survives the round trip through 64 bits. -/
theorem ofInt64_toInt_of_range {x : Int}
    (h : -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  show x.bmod 18446744073709551616 = x
  rw [bmod_18446744073709551616]; omega

/-- `(long)((unsigned long)(long)x << 16)` for an `int` `x` is `x * 65536`: the shift of
the sign-extended value loses no bit, so the result is far from the ends of `long`. -/
theorem sext32_shl16_toInt (x : BitVec 32) :
    (BitVec.ofInt 64 ↑(BitVec.ofInt 64 (BitVec.ofInt 64 x.toInt).toInt <<< 16).toNat).toInt =
      x.toInt * 65536 := by
  have hx := toInt_range32 x
  rw [BitVec.ofInt_toInt, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.toInt_mul]
  have h1 : (BitVec.ofInt 64 x.toInt).toInt = x.toInt := ofInt64_toInt_of_range (by omega)
  have h2 : (BitVec.twoPow 64 16).toInt = 65536 := by decide
  rw [h1, h2]
  show (x.toInt * 65536).bmod 18446744073709551616 = _
  rw [bmod_18446744073709551616]
  omega

private theorem in_i64_s8 (a : BitVec 8) :
    -9223372036854775808 ≤ a.toInt ∧ a.toInt ≤ 9223372036854775807 := by
  have := toInt_range8 a; omega
private theorem in_i64_u8 (a : BitVec 8) :
    -9223372036854775808 ≤ (a.toNat : Int) ∧ (a.toNat : Int) ≤ 9223372036854775807 := by omega
private theorem in_i64_s16 (a : BitVec 16) :
    -9223372036854775808 ≤ a.toInt ∧ a.toInt ≤ 9223372036854775807 := by
  have := toInt_range16 a; omega
private theorem in_i64_u16 (a : BitVec 16) :
    -9223372036854775808 ≤ (a.toNat : Int) ∧ (a.toNat : Int) ≤ 9223372036854775807 := by omega
private theorem in_i64_s32 (a : BitVec 32) :
    -9223372036854775808 ≤ a.toInt ∧ a.toInt ≤ 9223372036854775807 := by
  have := toInt_range32 a; omega
private theorem in_i64_u32 (a : BitVec 32) :
    -9223372036854775808 ≤ (a.toNat : Int) ∧ (a.toNat : Int) ≤ 9223372036854775807 := by omega

/-- The value of an operand of any kind but `unsigned long` fits in `long`. -/
theorem intOf_range_i64 {k : IntKind} {a : BitVec k.bits} {i : Int} (hk : k ≠ .u64)
    (hi : IntOf k a i) : -9223372036854775808 ≤ i ∧ i ≤ 9223372036854775807 := by
  unfold IntOf at hi
  cases k <;> simp [IntKind.signed] at hi hk <;> subst hi
  · exact in_i64_s8 a
  · exact in_i64_u8 a
  · exact in_i64_s16 a
  · exact in_i64_u16 a
  · exact in_i64_s32 a
  · exact in_i64_u32 a
  · exact toInt_range64 a

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}

/-- Neither operand type is a pointer or a function pointer, so a binary operator on them
is integer arithmetic. For two concrete types it holds by `fun _ _ _ _ _ _ => rfl`
(`c_int_tys`), which computes on the types alone: the operator and the operands are
variables there, so unlike `rfl` on the equation for the operands at hand it cannot
start evaluating the operator (for a comparison with a large constant that does not come
back). -/
def IntTys (t1 t2 : CTy) : Prop :=
  ∀ (cfg : PointerConfig) (tags : TypeEnv) (m : Mem) (op : BinOp) (v1 v2 : Val),
    applyBinary cfg tags m op v1 t1 v2 t2 = evalIntBinary op v1 v2

theorem applyBinary_intTys {tags : TypeEnv} {m : Mem} {op : BinOp} {v1 v2 : Val} {t1 t2 : CTy}
    (h : IntTys t1 t2) : applyBinary cfg tags m op v1 t1 v2 t2 = evalIntBinary op v1 v2 :=
  h cfg tags m op v1 v2

/-! ## `-a` in `int` -/

/-- `-a` for an operand that promotes to `int`: defined unless `a` is `INT_MIN`. -/
theorem evalUnary_neg_i32 {k1 : IntKind} {a : BitVec k1.bits} {i1 : Int}
    (hk1 : k1.promote = .i32) (hi1 : IntOf k1 a i1) (hr : -2147483647 ≤ i1) :
    evalUnary .neg (.int k1 a) = some (.int .i32 (BitVec.ofInt 32 (-i1)), .int .i32) := by
  have h1 := promote_i32_range hk1 hi1
  have hr' : IntKind.i32.inRange (-i1) = true := by
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
      Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte]
    omega
  simp only [evalUnary, hi1.valAsInt, bind, Option.bind, hk1]
  simp only [ofIntExact, hr']
  rfl

/-- The rule for `evalUnary_neg_i32`. -/
theorem SafeN.neg_i32 {n : Nat} {k1 : IntKind} {a : BitVec k1.bits} {v : Val} {vty : CTy}
    {i1 : Int}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hv : v = .int k1 a) (hk1 : k1.promote = .i32) (hi1 : IntOf k1 a i1)
    (hr : -2147483647 ≤ i1)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 (BitVec.ofInt 32 (-i1))) (.int .i32)) fs) ctx mods)
        env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.unaryF .neg :: fs)) ctx mods) env blks m os k) := by
  subst hv
  exact SafeN.unop (evalUnary_neg_i32 hk1 hi1 hr) hk

/-! ## `+`, `-`, `*` in `long` -/

/-- `a op b` for `op` one of `+`, `-`, `*` when the usual arithmetic conversions give
`long` (one operand is `long`, the other any type but `unsigned long`): defined when the
mathematical result `r` is representable in `long`. -/
theorem applyBinary_i64_arith {tags : TypeEnv} {m : Mem} {op : BinOp} {k1 k2 : IntKind}
    {a : BitVec k1.bits} {b : BitVec k2.bits} {t1 t2 : CTy} {i1 i2 r : Int}
    (hty : applyBinary cfg tags m op (.int k1 a) t1 (.int k2 b) t2 =
      evalIntBinary op (.int k1 a) (.int k2 b))
    (hua : IntKind.usualArith k1 k2 = .i64)
    (hi1 : IntOf k1 a i1) (hi2 : IntOf k2 b i2)
    (hop : arithInt op i1 i2 = some r)
    (hr : -9223372036854775808 ≤ r ∧ r ≤ 9223372036854775807) :
    applyBinary cfg tags m op (.int k1 a) t1 (.int k2 b) t2 =
      some (.int .i64 (BitVec.ofInt 64 r), .int .i64) := by
  rw [hty]
  have hk1 : k1 ≠ .u64 := by rintro rfl; cases k2 <;> cases hua
  have hk2 : k2 ≠ .u64 := by rintro rfl; cases k1 <;> cases hua
  have h1 := intOf_range_i64 hk1 hi1
  have h2 := intOf_range_i64 hk2 hi2
  have hb1 : (BitVec.ofInt 64 i1).toInt = i1 := ofInt64_toInt_of_range h1
  have hb2 : (BitVec.ofInt 64 i2).toInt = i2 := ofInt64_toInt_of_range h2
  have hr' : IntKind.i64.inRange r = true := by
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
      Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte]
    omega
  cases op <;> simp [arithInt] at hop <;> subst hop <;>
    (simp only [evalIntBinary, hi1.valAsInt, hi2.valAsInt, bind, Option.bind]
     rw [hua]
     simp [IntKind.signed, IntKind.bits, ofIntExact, hb1, hb2, hr'])

/-- The rule for `applyBinary_i64_arith`. The cheap conditions come first: the rule is
tried on every binary operator. -/
theorem SafeN.arith_i64 {n : Nat} {op : BinOp} {k1 k2 : IntKind}
    {a : BitVec k1.bits} {b : BitVec k2.bits} {v : Val} {t1 t2 : CTy} {i1 i2 r : Int}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hv : v = .int k2 b)
    (hua : IntKind.usualArith k1 k2 = .i64)
    (hi1 : IntOf k1 a i1) (hi2 : IntOf k2 b i2)
    (hop : arithInt op i1 i2 = some r)
    (hty : IntTys t1 t2)
    (hr : -9223372036854775808 ≤ r ∧ r ≤ 9223372036854775807)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i64 (BitVec.ofInt 64 r)) (.int .i64)) fs) ctx mods)
        env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v t2) (.binRhsF op (.int k1 a) t1 :: fs)) ctx mods)
        env blks m os k) := by
  subst hv
  exact SafeN.binop (applyBinary_i64_arith (applyBinary_intTys hty) hua hi1 hi2 hop hr) hk

/-! ## Shifts by a symbolic count -/

/-- `a << c` in `long`: the count is in `0 .. 63`, `a` is not negative and the result is
representable. -/
theorem applyBinary_shl_i64 {tags : TypeEnv} {m : Mem} {k2 : IntKind} {a : BitVec 64}
    {b : BitVec k2.bits} {t1 t2 : CTy} {i2 : Int}
    (hty : applyBinary cfg tags m .shl (.int .i64 a) t1 (.int k2 b) t2 =
      evalIntBinary .shl (.int .i64 a) (.int k2 b))
    (hi2 : IntOf k2 b i2) (h0 : 0 ≤ i2) (h1 : i2 < 64) (ha : 0 ≤ a.toInt)
    (hr : a.toInt * 2 ^ i2.toNat ≤ 9223372036854775807) :
    applyBinary cfg tags m .shl (.int .i64 a) t1 (.int k2 b) t2 =
      some (.int .i64 (BitVec.ofInt 64 (a.toInt * 2 ^ i2.toNat)), .int .i64) := by
  rw [hty]
  have hpow : (0 : Int) < 2 ^ i2.toNat := Int.pow_pos (by decide)
  have hmul0 : 0 ≤ a.toInt * 2 ^ i2.toNat := Int.mul_nonneg ha (Int.le_of_lt hpow)
  have hr' : IntKind.i64.inRange (a.toInt * 2 ^ i2.toNat) = true := by
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
      Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte]
    omega
  have hv1 : valAsInt? (.int .i64 a) = some (.i64, a.toInt) := rfl
  have hg : (decide (0 ≤ i2) && decide (i2 < ((IntKind.i64.promote.bits : Nat) : Int))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h0, h1⟩
  simp only [evalIntBinary, hv1, hi2.valAsInt, bind, Option.bind, guard, hg, ↓reduceIte]
  simp [IntKind.promote, IntKind.rank, IntKind.signed, IntKind.bits, ha, ofIntExact, hr']

/-- The rule for `applyBinary_shl_i64`. -/
theorem SafeN.shl_i64 {n : Nat} {k2 : IntKind} {a : BitVec 64} {b : BitVec k2.bits} {v : Val}
    {t1 t2 : CTy} {i2 : Int} {sh : Nat}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hv : v = .int k2 b) (hty : IntTys t1 t2)
    (hi2 : IntOf k2 b i2) (hsh : i2.toNat = sh) (h0 : 0 ≤ i2) (h1 : i2 < 64) (ha : 0 ≤ a.toInt)
    (hr : a.toInt * 2 ^ sh ≤ 9223372036854775807)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i64 (BitVec.ofInt 64 (a.toInt * 2 ^ sh))) (.int .i64)) fs)
        ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v t2) (.binRhsF .shl (.int .i64 a) t1 :: fs)) ctx mods)
        env blks m os k) := by
  subst hv hsh
  exact SafeN.binop (applyBinary_shl_i64 (applyBinary_intTys hty) hi2 h0 h1 ha hr) hk

/-- `1L << c` is representable for a count up to 62. The count is given as the integer
the rule read off the operand, so that the two conditions are linear. -/
theorem one_shl_le_i64 {a i2 : Int} (ha : a = 1) (h0 : 0 ≤ i2) (h : i2 ≤ 62) :
    a * 2 ^ i2.toNat ≤ 9223372036854775807 := by
  subst ha
  have hsh : i2.toNat ≤ 62 := by omega
  have h1 : (2 : Nat) ^ i2.toNat ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) hsh
  have h2 : ((2 ^ i2.toNat : Nat) : Int) ≤ ((2 ^ 62 : Nat) : Int) := Int.ofNat_le.mpr h1
  rw [Int.natCast_pow] at h2
  simp only [Int.one_mul]
  have h3 : (((2 : Nat) : Int)) ^ i2.toNat = (2 : Int) ^ i2.toNat := rfl
  rw [h3] at h2
  exact Int.le_trans h2 (by decide)

/-- Bounds of a power of two with a bounded exponent, for `omega` to use: the power is an
atom to it. -/
theorem two_pow_bounds {sh N : Nat} (h : sh ≤ N) : (1 : Int) ≤ 2 ^ sh ∧ (2 : Int) ^ sh ≤ 2 ^ N := by
  have h1 : (2 : Nat) ^ sh ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) h
  have h0 : 1 ≤ (2 : Nat) ^ sh := Nat.one_le_two_pow
  have h2 : ((2 ^ sh : Nat) : Int) ≤ ((2 ^ N : Nat) : Int) := Int.ofNat_le.mpr h1
  have h4 : ((1 : Nat) : Int) ≤ ((2 ^ sh : Nat) : Int) := Int.ofNat_le.mpr h0
  rw [Int.natCast_pow] at h2 h4
  rw [Int.natCast_pow] at h2
  exact ⟨h4, h2⟩

/-- An unsigned kind that the integer promotions leave alone. -/
def IsUWide (k : IntKind) : Prop := k = .u32 ∨ k = .u64

/-- `a << c` and `a >> c` on `unsigned` or `unsigned long`: defined when the count is
non-negative and less than the width; the result is the bit-vector shift. -/
theorem applyBinary_shift_u {tags : TypeEnv} {m : Mem} {op : BinOp} {k1 k2 : IntKind}
    {a : BitVec k1.bits} {b : BitVec k2.bits} {t1 t2 : CTy} {i2 : Int}
    (hty : applyBinary cfg tags m op (.int k1 a) t1 (.int k2 b) t2 =
      evalIntBinary op (.int k1 a) (.int k2 b))
    (hk1 : IsUWide k1) (hop : op = .shl ∨ op = .shr)
    (hi2 : IntOf k2 b i2) (h0 : 0 ≤ i2) (h1 : i2 < (k1.bits : Int)) :
    applyBinary cfg tags m op (.int k1 a) t1 (.int k2 b) t2 =
      some (.int k1 (if op = .shl then a <<< i2.toNat else a >>> i2.toNat), .int k1) := by
  rw [hty]
  have hs : k1.signed = false := by rcases hk1 with rfl | rfl <;> rfl
  have hp : k1.promote = k1 := by rcases hk1 with rfl | rfl <;> rfl
  have hv1 : valAsInt? (.int k1 a) = some (k1, (a.toNat : Int)) := by simp [valAsInt?, hs]
  have hg : (decide (0 ≤ i2) && decide (i2 < ((k1.promote.bits : Nat) : Int))) = true := by
    rw [hp]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h0, h1⟩
  have hbv : ∀ (w : Nat) (x : BitVec w), BitVec.ofNat w x.toNat = x :=
    fun w x => (BitVec.ofNat_toNat _ x).trans (BitVec.setWidth_eq x)
  rcases hk1 with rfl | rfl <;> rcases hop with rfl | rfl <;>
    (simp only [evalIntBinary, hv1, hi2.valAsInt, bind, Option.bind, guard, hg, ↓reduceIte]
     simp [IntKind.promote, IntKind.rank, IntKind.signed, IntKind.bits]
     (first | rw [hbv 32 a] | rw [hbv 64 a])
     try rfl)

/-- `a << c` on `unsigned` or `unsigned long`, any count. -/
theorem SafeN.shl_u {n : Nat} {k1 k2 : IntKind} {a : BitVec k1.bits} {b : BitVec k2.bits}
    {v : Val} {t1 t2 : CTy} {i2 : Int} {sh : Nat}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hv : v = .int k2 b) (hk1 : IsUWide k1) (hty : IntTys t1 t2) (hi2 : IntOf k2 b i2) (hsh : i2.toNat = sh)
    (h0 : 0 ≤ i2) (h1 : i2 < (k1.bits : Int))
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int k1 (a <<< sh)) (.int k1)) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v t2) (.binRhsF .shl (.int k1 a) t1 :: fs)) ctx mods)
        env blks m os k) := by
  subst hv hsh
  have h := applyBinary_shift_u (cfg := cfg) (tags := prog.tags) (m := m) (a := a) (applyBinary_intTys hty) hk1 (.inl rfl) hi2 h0 h1
  simp only [↓reduceIte] at h
  exact SafeN.binop h hk

/-- `a >> c` on `unsigned` or `unsigned long`, any count. -/
theorem SafeN.shr_u {n : Nat} {k1 k2 : IntKind} {a : BitVec k1.bits} {b : BitVec k2.bits}
    {v : Val} {t1 t2 : CTy} {i2 : Int} {sh : Nat}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hv : v = .int k2 b) (hk1 : IsUWide k1) (hty : IntTys t1 t2) (hi2 : IntOf k2 b i2) (hsh : i2.toNat = sh)
    (h0 : 0 ≤ i2) (h1 : i2 < (k1.bits : Int))
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int k1 (a >>> sh)) (.int k1)) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v t2) (.binRhsF .shr (.int k1 a) t1 :: fs)) ctx mods)
        env blks m os k) := by
  subst hv hsh
  have h := applyBinary_shift_u (cfg := cfg) (tags := prog.tags) (m := m) (a := a) (applyBinary_intTys hty) hk1 (.inr rfl) hi2 h0 h1
  simp only [reduceCtorEq, ↓reduceIte] at h
  exact SafeN.binop h hk

/-- `a << c` on `unsigned`, any count. The operand is typed `BitVec 32`, so that the
shift in the result is the instance at the literal width (with `BitVec IntKind.u32.bits`
the width inside the instance is not normalised by `dsimp`, and rewriting with lemmas about
`BitVec 32` then fails to match). -/
theorem SafeN.shl_u32 {n : Nat} {k2 : IntKind} {a : BitVec 32} {b : BitVec k2.bits}
    {v : Val} {t1 t2 : CTy} {i2 : Int} {sh : Nat}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hv : v = .int k2 b) (hty : IntTys t1 t2) (hi2 : IntOf k2 b i2) (hsh : i2.toNat = sh)
    (h0 : 0 ≤ i2) (h1 : i2 < 32)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u32 (a <<< sh)) (.int .u32)) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v t2) (.binRhsF .shl (.int .u32 a) t1 :: fs)) ctx mods)
        env blks m os k) :=
  SafeN.shl_u (k1 := .u32) hv (.inl rfl) hty hi2 hsh h0 h1 hk

/-- `a << c` on `unsigned long`, any count. The operand is typed `BitVec 64`, so that the
shift in the result is the instance at the literal width (with `BitVec IntKind.u64.bits`
the width inside the instance is not normalised by `dsimp`, and rewriting with lemmas about
`BitVec 64` then fails to match). -/
theorem SafeN.shl_u64 {n : Nat} {k2 : IntKind} {a : BitVec 64} {b : BitVec k2.bits}
    {v : Val} {t1 t2 : CTy} {i2 : Int} {sh : Nat}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hv : v = .int k2 b) (hty : IntTys t1 t2) (hi2 : IntOf k2 b i2) (hsh : i2.toNat = sh)
    (h0 : 0 ≤ i2) (h1 : i2 < 64)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 (a <<< sh)) (.int .u64)) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v t2) (.binRhsF .shl (.int .u64 a) t1 :: fs)) ctx mods)
        env blks m os k) :=
  SafeN.shl_u (k1 := .u64) hv (.inr rfl) hty hi2 hsh h0 h1 hk

/-- `a >> c` on `unsigned`, any count. The operand is typed `BitVec 32`, so that the
shift in the result is the instance at the literal width (with `BitVec IntKind.u32.bits`
the width inside the instance is not normalised by `dsimp`, and rewriting with lemmas about
`BitVec 32` then fails to match). -/
theorem SafeN.shr_u32 {n : Nat} {k2 : IntKind} {a : BitVec 32} {b : BitVec k2.bits}
    {v : Val} {t1 t2 : CTy} {i2 : Int} {sh : Nat}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hv : v = .int k2 b) (hty : IntTys t1 t2) (hi2 : IntOf k2 b i2) (hsh : i2.toNat = sh)
    (h0 : 0 ≤ i2) (h1 : i2 < 32)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u32 (a >>> sh)) (.int .u32)) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v t2) (.binRhsF .shr (.int .u32 a) t1 :: fs)) ctx mods)
        env blks m os k) :=
  SafeN.shr_u (k1 := .u32) hv (.inl rfl) hty hi2 hsh h0 h1 hk

/-- `a >> c` on `unsigned long`, any count. The operand is typed `BitVec 64`, so that the
shift in the result is the instance at the literal width (with `BitVec IntKind.u64.bits`
the width inside the instance is not normalised by `dsimp`, and rewriting with lemmas about
`BitVec 64` then fails to match). -/
theorem SafeN.shr_u64 {n : Nat} {k2 : IntKind} {a : BitVec 64} {b : BitVec k2.bits}
    {v : Val} {t1 t2 : CTy} {i2 : Int} {sh : Nat}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hv : v = .int k2 b) (hty : IntTys t1 t2) (hi2 : IntOf k2 b i2) (hsh : i2.toNat = sh)
    (h0 : 0 ≤ i2) (h1 : i2 < 64)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 (a >>> sh)) (.int .u64)) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v t2) (.binRhsF .shr (.int .u64 a) t1 :: fs)) ctx mods)
        env blks m os k) :=
  SafeN.shr_u (k1 := .u64) hv (.inr rfl) hty hi2 hsh h0 h1 hk

end

/-! ## The executor's rules -/

/-- The value of an integer operand: signed or unsigned. -/
macro "c_intof" : tactic => `(tactic| first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩)

/-- A shift count as a natural number: of an unsigned operand, or of a signed one. The
first alternative must not unfold `Int.toNat`, or it applies to a signed count too and
leaves the count as an unfolded `match`. -/
macro "c_shift_count" : tactic =>
  `(tactic| first | (with_reducible exact Int.toNat_natCast _) | exact Eq.refl _)

/-- The representability condition of a shift in `long`: linear arithmetic, or `1L << c`. -/
macro "c_shl_range" : tactic =>
  `(tactic| first | omega | exact one_shl_le_i64 (by decide) (by c_side) (by c_side))

open Lean Elab Tactic Meta in
/-- `c_top_frame C₁ C₂ …`: fail unless the goal's state can be an expression result whose
top frame is built with one of the constructors `ExprFrame.Cᵢ`. Only the syntax of the
goal is looked at (nothing is unfolded), and a state that is not in constructor form is
let through. A set of extension rules starts with this test, so that on every other
state it costs one look at the goal instead of one failed `apply` per rule. -/
elab "c_top_frame" ids:(ppSpace colGt ident)+ : tactic => withMainContext do
  let g := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta
  let args := g.getAppArgs
  unless g.isAppOf ``C99.Logic.SafeN && args.size == 5 do return
  let s := args[4]!
  unless s.isAppOf ``C99.Sem.RunState.running do return
  let ctrl := s.getAppArgs[0]!
  if ctrl.isAppOf ``C99.Sem.Control.stmt then throwError "c_top_frame: a statement"
  unless ctrl.isAppOf ``C99.Sem.Control.expr do return
  let es := ctrl.getAppArgs[0]!
  if es.isAppOf ``C99.Sem.ExprState.eval then throwError "c_top_frame: an expression to evaluate"
  unless es.isAppOf ``C99.Sem.ExprState.ret do return
  let fs := es.getAppArgs[1]!
  if fs.isAppOf ``List.nil then throwError "c_top_frame: no frame"
  unless fs.isAppOfArity ``List.cons 3 do return
  let some c := fs.getAppArgs[1]!.getAppFn.constName? | return
  unless (`C99.Sem.ExprFrame).isPrefixOf c do return
  let short := c.componentsRev.head!
  -- the names arrive from inside a macro, with macro scopes
  unless ids.any (fun i => i.getId.eraseMacroScopes == short) do
    throwError "c_top_frame: another frame"

/-- Both operand types are integer types. -/
macro "c_int_tys" : tactic => `(tactic| exact fun _ _ _ _ _ _ => rfl)

macro_rules
  | `(tactic| c_step_ext) => `(tactic| (c_top_frame unaryF binRhsF; first
    | (apply SafeN.neg_i32; rfl; rfl; c_intof; c_range)
    | (apply SafeN.arith_i64; rfl; rfl; c_intof; c_intof; exact rfl; c_int_tys; c_range)
    | (apply SafeN.arith_i64 (hr := ?_); rfl; rfl; c_intof; c_intof; exact rfl; c_int_tys)
    | (apply SafeN.shl_i64; rfl; c_int_tys; c_intof; c_shift_count; c_side; c_side;
       (first | decide | c_side); c_shl_range)
    | (apply SafeN.shl_u64; rfl; c_int_tys; c_intof; c_shift_count; c_side; c_side)
    | (apply SafeN.shr_u64; rfl; c_int_tys; c_intof; c_shift_count; c_side; c_side)
    | (apply SafeN.shl_u32; rfl; c_int_tys; c_intof; c_shift_count; c_side; c_side)
    | (apply SafeN.shr_u32; rfl; c_int_tys; c_intof; c_shift_count; c_side; c_side)))

end C99.Logic
