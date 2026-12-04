import SepLogic.PCM.AutoSegment

/-!
# Lemmas for Loops over Buffers (`SepLogic.PCM.LoopLemmas`)

Steps and facts that proofs of loops over arrays and byte buffers use where `pcm_run` has no
rule of its own. None of them is about one library.

- **Pointers to elements of any size.** `evalPtrAdd_elem_le` (`p + i` up to one past the end),
  `WP.incDec_ptr_elem` (`p++` / `++p` on a pointer variable), `WP.ptr_sub_elem` (`p1 - p2` in
  one live block), `WP.index_lval_elem` (the lvalue `p[i]`). The element size `sz` is a
  hypothesis `sizeofTy tags el = sz`, and liveness is `∃ blk, m.blocks b = some blk ∧ … ≤ blk.size`.
- **Guards and counters.** `lt_guard_true` / `lt_guard_false` (`i < n` on `size_t`),
  `gt_guard_true` (`n > 0`), `applyBinary_u64_dec` (the value `n--` computes),
  `toInt_ofInt32_u16` (a 16-bit unit promoted to `int`), and `PCMSt.name_slot`, which names the
  value of a variable so that a computed value can be rewritten to a closed form.
- **Distinct blocks.** A modification set records the block a store wrote; the absence of a
  conflict with a later access follows from a block inequality: two variables
  (`stackSlot_ne_stackSlot`), a pointer variable and owned bytes (`stackSlot_ptr_ne_bytes`,
  from `full_raw_ne_raw`).
- **String literals and byte indices.** `PCMSt.cstrVal_bytes` turns the `CStrVal` of a
  literal's fresh block into `BlockInfo ∗ BytesAt` with the terminator; `shr4_idx` and
  `and15_idx` give the values of `c >> 4` and `c & 15U` for a byte `c`.
- **An array split at the loop index.** A loop over `ArrayAt tags b o q el xs` keeps the
  elements already visited, `xs.take k` at `o`, and the rest, `xs.drop k` at `o + k * sz`:
  `ArrayAt_drop_cons` takes element `k` out of the rest, `ArrayAt_take_succ` adds it to the
  visited part, `ArrayAt_take_drop` / `ArrayAt_take_cons_drop` join the parts again, and
  `PCMSt.arrayAt_live` bounds the block by the end of the array.
-/

namespace SepLogic.PCM

open Machine C99 C99.Sem C99.Proof C99.Logic

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}

/-- `evalPtrAdd` of `i` elements of size `sz` from offset `o` of a live block, the result at
most one past the end of the block. -/
theorem evalPtrAdd_elem_le {m : Mem} {b o i sz : Nat} {el : CTy}
    (hszEl : sizeofTy prog.tags el = sz) (hsz0 : 0 < sz)
    (hlive : ∃ blk, m.blocks b = some blk ∧ o + i * sz ≤ blk.size) :
    evalPtrAdd cfg prog.tags m (.ptr b (Int64.ofInt (o : Int))) el (i : Int) =
      some (.ptr b (Int64.ofInt ((o + i * sz : Nat) : Int))) := by
  obtain ⟨blk, hblk, hbound⟩ := hlive
  have hoLt : o < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
  have hmaxSz : (max 1 (sizeofTy prog.tags el) : Int) = (sz : Int) := by
    rw [hszEl]; omega
  unfold evalPtrAdd
  by_cases h0 : i = 0
  · subst h0
    have hle : o ≤ blk.size := by omega
    simp only [Int.natCast_zero, Nat.zero_mul, Nat.add_zero, BEq.beq, decide_true, Bool.true_and]
    cases cfg.allowAddZeroAny
    · simp only [Bool.false_eq_true, ↓reduceIte, hblk, int64_ofInt_nat_toInt hoLt, hmaxSz,
        Int.zero_mul, Int.add_zero]
      simp [hle, PtrOrigin.covers]
    · simp
  · have hne : ((i : Int) == 0) = false := by simp [BEq.beq]; omega
    simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hblk,
      int64_ofInt_nat_toInt hoLt, hmaxSz]
    have hcast : ((o : Int) + (i : Int) * (sz : Int)) = ((o + i * sz : Nat) : Int) := by
      push_cast; rfl
    have hcond : (decide ((0 : Int) ≤ ((o + i * sz : Nat) : Int)) &&
        decide (((o + i * sz : Nat) : Int) ≤ (blk.size : Int))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [bind, Option.bind, hcast, hcond]; rfl

/-- `p++` / `++p` on a pointer `StackSlot` holding `.ptr b (Int64.ofInt o)`, elements of size
`sz`, `o + sz` within the live block. -/
theorem WP.incDec_ptr_elem {n : Nat} {op : IncDecOp} {bSlot b o sz : Nat} {lty el : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {kCont : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hop : op = .preInc ∨ op = .postInc)
    (hpty : lty.unqual = .ptr el)
    (hnc : lty.isConst = false)
    (hszEl : sizeofTy prog.tags el = sz)
    (hsz0 : 0 < sz)
    (hnomod : mods.conflicts bSlot 0 (sizeofTy prog.tags lty) = false)
    (hLive : ∃ blk, m.blocks b = some blk ∧ o + 1 * sz ≤ blk.size)
    (hs : PCMSt m (StackSlot prog.tags bSlot lty (.ptr b (Int64.ofInt (o : Int))) ∗ R) F)
    (hk : ∀ m', PCMSt m' (StackSlot prog.tags bSlot lty
        (.ptr b (Int64.ofInt ((o + 1 * sz : Nat) : Int))) ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval
          (match op with
            | .preInc | .preDec => .ptr b (Int64.ofInt ((o + 1 * sz : Nat) : Int))
            | _ => .ptr b (Int64.ofInt (o : Int))) lty) fs) ctx
          ({ bid := bSlot, off := 0, len := sizeofTy prog.tags lty } :: mods)) env blks m' os kCont) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval bSlot 0 lty) (.incDecF op :: fs)) ctx mods) env blks m os kCont) Φ := by
  have hsk : scalarKind? lty = some .ptr := by unfold scalarKind?; rw [hpty]
  have hisPtr : lty.isPtr = true := by unfold CTy.isPtr; rw [hpty]
  have hadd := evalPtrAdd_elem_le (prog := prog) (cfg := cfg) (m := m) (b := b) (o := o) (i := 1)
    hszEl hsz0 hLive
  have hbin : applyBinary cfg prog.tags m .add (.ptr b (Int64.ofInt (o : Int))) lty
      (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) =
      some (.ptr b (Int64.ofInt ((o + 1 * sz : Nat) : Int)), lty.unqual) := by
    unfold applyBinary valAsInt?
    simp only [hisPtr, Bool.true_or, ↓reduceIte, hpty, IntKind.signed]
    simpa [hpty] using congrArg (Option.map (·, CTy.ptr el)) hadd
  rcases hop with rfl | rfl
  · exact WP.incDec_stackSlot hsk hnc hnomod hs hbin trivial hk
  · exact WP.incDec_stackSlot hsk hnc hnomod hs hbin trivial hk

/-- `p1 - p2` for pointers into the same live block, `p1` `c` elements of size `sz` past `p2`. -/
theorem WP.ptr_sub_elem {n : Nat} {b o c sz : Nat} {t1 t2 el : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht1 : t1.unqual = .ptr el)
    (ht2 : t2.isPtr = true)
    (hsz : sizeofTy prog.tags el = sz)
    (hsz0 : 0 < sz)
    (hlive : ∃ blk, m.blocks b = some blk ∧ o + c * sz ≤ blk.size)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i64 (BitVec.ofInt 64 (c : Int))) (.int .i64)) fs)
        ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o : Int))) t2)
        (.binRhsF .sub (.ptr b (Int64.ofInt ((o + c * sz : Nat) : Int))) t1 :: fs)) ctx mods)
        env blks m os k) Φ := by
  obtain ⟨blk, hblk, hbound⟩ := hlive
  have hlt1 : o + c * sz < ptrDiffLimit := Nat.lt_of_le_of_lt hbound blk.sizeLt
  have hlt2 : o < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
  have h1 : t1.isPtr = true := by unfold CTy.isPtr; rw [ht1]
  have hi1 := int64_ofInt_nat_toInt hlt1
  have hi2 := int64_ofInt_nat_toInt hlt2
  have hcsz : c ≤ c * sz := Nat.le_mul_of_pos_right c hsz0
  have hrange : IntKind.i64.inRange (c : Int) = true := by
    rw [ptrDiffLimit_val] at hlt1 hlt2
    unfold IntKind.inRange IntKind.minVal IntKind.maxVal IntKind.signed IntKind.bits
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    omega
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure applyBinary evalPtrDiff ofIntExact
  have hmax : (max 1 (sizeofTy prog.tags el) : Int) = (sz : Int) := by rw [hsz]; omega
  have hdiff : ((o + c * sz : Nat) : Int) - (o : Int) = (c : Int) * (sz : Int) := by push_cast; omega
  have hszI : (sz : Int) ≠ 0 := by omega
  have hmodI : (c : Int) * (sz : Int) % (sz : Int) = 0 := Int.mul_emod_left _ _
  have hdivI : (c : Int) * (sz : Int) / (sz : Int) = (c : Int) := Int.mul_ediv_cancel _ hszI
  have hcond : (decide ((0 : Int) ≤ ((o + c * sz : Nat) : Int)) &&
      decide (((o + c * sz : Nat) : Int) ≤ (blk.size : Int)) &&
      decide ((0 : Int) ≤ (o : Int)) && decide ((o : Int) ≤ (blk.size : Int))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [h1, ht2, Bool.true_or, Bool.and_self, ↓reduceIte, ht1, BEq.beq, decide_true,
    guard_true, hblk, hi1, hi2, hmax, hdiff, hmodI, hdivI, IntKind.signed, hrange, bind,
    Option.bind, hcond]
  rfl

/-- The lvalue `p[i]` of a pointer to elements of size `sz` into a live block, `i` within it. -/
theorem WP.index_lval_elem {n : Nat} {b o i sz : Nat}
    {pty el ity : CTy} {ik : IntKind} {bv : BitVec ik.bits}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hszEl : sizeofTy prog.tags el = sz)
    (hsz0 : 0 < sz)
    (hidx : (if ik.signed then bv.toInt else (bv.toNat : Int)) = (i : Int))
    (hlive : ∃ blk, m.blocks b = some blk ∧ o + i * sz ≤ blk.size)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt ((o + i * sz : Nat) : Int)) el) fs)
        ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int ik bv) ity)
        (.indexIdxF .lval (.ptr b (Int64.ofInt (o : Int))) pty :: fs)) ctx mods)
        env blks m os k) Φ := by
  have hadd := evalPtrAdd_elem_le (prog := prog) (cfg := cfg) hszEl hsz0 hlive
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, valAsInt?, hidx, hadd, readSelection_lval_of_covers (parent := none) rfl, bind, Option.bind, pure]

end

/-! ## Loop guards and counters of type `size_t` -/

/-- The guard `i < n` of a `size_t` loop, evaluated to false. -/
theorem lt_guard_false {x : BitVec 64} {y : BitVec IntKind.u64.bits}
    (h : (if cmpOrd .lt ((BitVec.ofInt 64 (x.toNat : Int)).toNat : Int)
        ((BitVec.ofInt 64 (y.toNat : Int)).toNat : Int) = true then (1 : BitVec 32) else 0) = 0) :
    ¬ x.toNat < y.toNat := by
  intro hlt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  simp [cmpOrd, BitVec.ofInt_natCast] at h
  omega

/-- The guard `i < n` of a `size_t` loop, evaluated to true. -/
theorem lt_guard_true {x : BitVec 64} {y : BitVec IntKind.u64.bits}
    (h : (if cmpOrd .lt ((BitVec.ofInt 64 (x.toNat : Int)).toNat : Int)
        ((BitVec.ofInt 64 (y.toNat : Int)).toNat : Int) = true then (1 : BitVec 32) else 0) ≠ 0) :
    x.toNat < y.toNat := by
  apply Classical.byContradiction
  intro hlt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  apply h
  simp [cmpOrd, BitVec.ofInt_natCast]
  omega

/-- The guard `n > 0` of a `size_t` loop, evaluated to true. -/
theorem gt_guard_true {y : BitVec IntKind.u64.bits}
    (h : (if cmpOrd .gt ((BitVec.ofInt 64 (y.toNat : Int)).toNat : Int)
        ((BitVec.ofInt 64 (BitVec.ofInt 32 0).toInt).toNat : Int) = true then (1 : BitVec 32) else 0) ≠ 0) :
    0 < y.toNat := by
  apply Classical.byContradiction
  intro hlt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  apply h
  simp [cmpOrd, BitVec.ofInt_natCast]
  omega

/-- `n - 1` on a `size_t` holding `nb > 0`: the step of `n--`. -/
theorem applyBinary_u64_dec {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {lty : CTy}
    {nb : BitVec 64} (hu : lty.unqual = .int .u64) (hpos : 0 < nb.toNat) :
    applyBinary cfg tags m .add (.int .u64 nb) lty (.int .i32 (BitVec.ofInt 32 (-1))) (.int .i32) =
      some (.int .u64 (BitVec.ofNat 64 (nb.toNat - 1)), .int .u64) := by
  have hua : IntKind.u64.usualArith IntKind.i32 = .u64 := rfl
  unfold applyBinary evalIntBinary valAsInt? ofIntExact
  simp only [hu, hua, CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    IntKind.signed, IntKind.bits, bind, Option.bind, pure]
  change some (Val.int .u64 (BitVec.ofInt 64 (↑(BitVec.ofInt 64 ↑nb.toNat).toNat +
    ↑(BitVec.ofInt 64 (BitVec.ofInt 32 (-1)).toInt).toNat)), CTy.int .u64) = _
  have hn : nb.toNat < 2 ^ 64 := nb.isLt
  have e : BitVec.ofInt 64 (↑(BitVec.ofInt 64 ↑nb.toNat).toNat +
      ↑(BitVec.ofInt 64 (BitVec.ofInt 32 (-1)).toInt).toNat) = BitVec.ofNat 64 (nb.toNat - 1) := by
    apply BitVec.eq_of_toNat_eq
    have e1 : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
    rw [e1]
    simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    omega
  rw [e]

/-- A 16-bit unit promoted to `int` keeps its value. -/
theorem toInt_ofInt32_u16 (x : BitVec 16) :
    (BitVec.ofInt 32 (x.toNat : Int)).toInt = (x.toNat : Int) := by
  have h := x.isLt
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by simp; omega)

/-- Name the value of the first slot of an assertion. -/
theorem PCMSt.name_slot {m : Mem} {tags : TypeEnv} {b : BlockId} {ty : CTy} {v : Val} {R : PProp}
    {F : Heaplet} (h : PCMSt m (StackSlot tags b ty v ∗ R) F) :
    ∃ v', v' = v ∧ PCMSt m (StackSlot tags b ty v' ∗ R) F :=
  ⟨v, rfl, h⟩

/-! ## Distinct blocks, string literals, byte indices -/

/-- A fully owned byte list at offset 0 and a byte list at an offset inside it are in
different blocks. -/
theorem full_raw_ne_raw {m : Mem} {b1 b2 o2 : Nat} {q : Frac} {bs1 bs2 : List MemByte}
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

/-- The block of a pointer variable is not the block of bytes owned at an offset inside its
block (`BlockInfo`): the variable owns its whole block. -/
theorem stackSlot_ptr_ne_bytes {tags : TypeEnv} {m : Mem} {b1 b2 o2 : Nat}
    {el : CTy} {v : Val} {bm2 : BlockMeta} {q : Frac} {bs2 : List UInt8}
    {R : PProp} {F : Heaplet} (hhi : o2 + 1 ≤ bm2.size) (hne : 0 < bs2.length)
    (hs : PCMSt m ((StackSlot tags b1 (.ptr el) v ∗ BlockInfo b2 bm2 ∗ BytesAt b2 o2 q bs2) ∗ R) F) :
    b1 ≠ b2 := by
  intro heq; subst heq
  have hs := hs.conseq (psep_assoc _ _ _).mp
  unfold StackSlot at hs
  obtain ⟨bm1, hs1⟩ := PCMSt.elim_exists_sep hs
  obtain ⟨⟨_, _, hsz1, _⟩, hs2⟩ := (hs1.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hs3 : PCMSt m ((BlockInfo b1 bm1 ∗ BlockInfo b1 bm2) ∗
      (PointsTo tags b1 0 Frac.full (CTy.ptr el).stripConst v ∗ BytesAt b1 o2 q bs2 ∗
        Dealloc b1 bm1.size .stack ∗ R)) F :=
    hs2.conseq (by pcm_cancel)
  have hs4 := hs3.conseq (psep_mono_left (BlockInfo_agree b1 bm1 bm2))
  obtain ⟨hbm, hs5⟩ := (hs4.conseq (psep_assoc _ _ _).mp).elim_pure_left
  subst hbm
  have hsP : PCMSt m (PointsTo tags b1 0 Frac.full (CTy.ptr el).stripConst v ∗ BytesAt b1 o2 q bs2 ∗
      (BlockInfo b1 bm1 ∗ Dealloc b1 bm1.size .stack ∗ R)) F :=
    hs5.conseq (by pcm_cancel)
  unfold PointsTo at hsP
  obtain ⟨bm1', hsP1⟩ := PCMSt.elim_exists_sep hsP
  obtain ⟨bs1, hsP2⟩ := PCMSt.elim_exists_sep hsP1
  obtain ⟨⟨henc, _, _⟩, hsP3⟩ := (hsP2.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hlen1 : bs1.length = 8 := by
    have h1 := encodeTyped?_length tags henc
    have h2 : sizeofTy tags (CTy.ptr el).stripConst = 8 :=
      sizeofTy_scalar tags (rfl : scalarKind? (CTy.ptr el).stripConst = some .ptr)
    omega
  have hsz1' : bm1.size = 8 := by
    have h2 : sizeofTy tags (.ptr el) = 8 := sizeofTy_scalar tags (rfl : scalarKind? (.ptr el) = some .ptr)
    omega
  have hrotRaw : ∀ {A B C D : PProp}, (A ∗ B) ∗ C ∗ D ⊢ B ∗ C ∗ (A ∗ D) :=
    fun {_ _ _ _} => by pcm_cancel
  exact full_raw_ne_raw (bs2 := bs2.map MemByte.byte) (by omega) (by simpa using hne)
    (hsP3.conseq hrotRaw) rfl

/-- Two variables are in different blocks. -/
theorem stackSlot_ne_stackSlot {tags : TypeEnv} {m : Mem} {b1 b2 : BlockId}
    {t1 t2 : CTy} {v1 v2 : Val} {R : PProp} {F : Heaplet}
    (hs : PCMSt m ((StackSlot tags b1 t1 v1 ∗ StackSlot tags b2 t2 v2) ∗ R) F) : b1 ≠ b2 := by
  intro heq; subst heq
  have h1 : PCMSt m (StackSlot tags b1 t1 v1 ∗ StackSlot tags b1 t2 v2) F := hs.drop_right
  unfold StackSlot at h1
  obtain ⟨bm1, h1⟩ := PCMSt.elim_exists_sep h1
  obtain ⟨⟨_, _, _, _⟩, h1⟩ := (h1.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have h2 := h1.conseq (psep_comm _ _).mp
  obtain ⟨bm2, h2⟩ := PCMSt.elim_exists_sep h2
  obtain ⟨⟨_, _, _, _⟩, h2⟩ := (h2.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hrot : ∀ {A B C D : PProp}, (A ∗ B) ∗ (C ∗ D) ⊢ (A ∗ C) ∗ (B ∗ D) :=
    fun {_ _ _ _} => by pcm_cancel
  have hd : PCMSt m (Dealloc b1 bm2.size .stack ∗ Dealloc b1 bm1.size .stack) F :=
    (h2.conseq hrot).drop_right
  obtain ⟨_, ⟨x, y, hcompat, _, rfl, rfl⟩, _, _⟩ := hd
  rcases hcompat.2.2 b1 with hx | hy
  · simp [Heaplet.deallocOnly] at hx
  · simp [Heaplet.deallocOnly] at hy

/-- A string literal's `CStrVal` at the start of its block, as a byte array: the bytes and
the terminator, with the block's `BlockInfo`. -/
theorem PCMSt.cstrVal_bytes {m : Mem} {bid : BlockId} {q : Frac} {bs : List UInt8}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (CStrVal (.ptr bid 0) q bs ∗ R) F) :
    ∃ bm, PCMSt m ((BlockInfo bid bm ∗ BytesAt bid 0 q (bs ++ [0])) ∗ R) F := by
  unfold CStrVal at hs
  obtain ⟨b, hs⟩ := PCMSt.elim_exists_sep hs
  obtain ⟨o, hs⟩ := PCMSt.elim_exists_sep hs
  obtain ⟨hv, hs⟩ := (hs.conseq (psep_assoc _ _ _).mp).elim_pure_left
  unfold CStrAt at hs
  obtain ⟨⟨_, hlim⟩, hs⟩ := (hs.conseq (psep_assoc _ _ _).mp).elim_pure_left
  obtain ⟨bm, hs⟩ := PCMSt.elim_exists_sep hs
  obtain ⟨_, hs⟩ := (hs.conseq (psep_assoc _ _ _).mp).elim_pure_left
  injection hv with hb ho
  subst hb
  have ho0 : o = 0 := by
    have h1 := int64_ofInt_nat_toInt (o := o) (by omega)
    rw [← ho] at h1
    have h0 : (0 : Int64).toInt = 0 := rfl
    omega
  subst ho0
  refine ⟨bm, hs.conseq (psep_mono_left (psep_mono_right ?_))⟩
  unfold BytesAt
  simp only [List.map_append, List.map_cons, List.map_nil]
  exact Entails.refl _

/-- A byte `c` promoted to `int` and shifted right by 4 (`x >> 4` on an `unsigned char`) is
`c / 16`. -/
theorem shr4_idx (c : Nat) (hc : c < 256) :
    (if IntKind.u8.promote.signed = true then
      ((BitVec.ofInt IntKind.u8.promote.bits
              (if IntKind.u8.signed = true then (BitVec.ofNat IntKind.u8.bits c).toInt
              else ↑(BitVec.ofNat IntKind.u8.bits c).toNat)).sshiftRight
          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt
            else ↑(BitVec.ofInt IntKind.i32.bits 4).toNat).toNat).toInt
    else
      ↑((BitVec.ofInt IntKind.u8.promote.bits
                (if IntKind.u8.signed = true then (BitVec.ofNat IntKind.u8.bits c).toInt
                else ↑(BitVec.ofNat IntKind.u8.bits c).toNat)).sshiftRight
            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt
              else ↑(BitVec.ofInt IntKind.i32.bits 4).toNat).toNat).toNat) =
    ((c / 16 : Nat) : Int) := by
  show ((BitVec.ofInt 32 ((c % 2 ^ 8 : Nat) : Int)).sshiftRight 4).toInt = _
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_ofInt, Nat.mod_eq_of_lt hc]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

/-- A byte `c` converted to `unsigned int` and masked with `15U` (`x & 15U` on an
`unsigned char`) is `c % 16`. -/
theorem and15_idx (c : Nat) (hc : c < 256) :
    (if (IntKind.u8.usualArith IntKind.u32).signed = true then
      (BitVec.ofInt (IntKind.u8.usualArith IntKind.u32).bits
          (if IntKind.u8.signed = true then (BitVec.ofNat IntKind.u8.bits c).toInt
          else ↑(BitVec.ofNat IntKind.u8.bits c).toNat) &&&
        BitVec.ofInt (IntKind.u8.usualArith IntKind.u32).bits
          (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 15).toInt
          else ↑(BitVec.ofInt IntKind.u32.bits 15).toNat)).toInt
    else
      ↑(BitVec.ofInt (IntKind.u8.usualArith IntKind.u32).bits
          (if IntKind.u8.signed = true then (BitVec.ofNat IntKind.u8.bits c).toInt
          else ↑(BitVec.ofNat IntKind.u8.bits c).toNat) &&&
        BitVec.ofInt (IntKind.u8.usualArith IntKind.u32).bits
          (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 15).toInt
          else ↑(BitVec.ofInt IntKind.u32.bits 15).toNat)).toNat) =
    ((c % 16 : Nat) : Int) := by
  show (((BitVec.ofInt 32 ((c % 2 ^ 8 : Nat) : Int) &&& BitVec.ofInt 32 ((15 % 2 ^ 32 : Nat) : Int)).toNat : Nat) : Int) = _
  congr 1
  rw [BitVec.toNat_and, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.mod_eq_of_lt hc]
  have h15 : (((15 % 2 ^ 32 : Nat) : Int) % ((2 ^ 32 : Nat) : Int)).toNat = 15 := by decide
  have hc' : (((c : Nat) : Int) % ((2 ^ 32 : Nat) : Int)).toNat = c := by omega
  rw [h15, hc']
  exact Nat.and_two_pow_sub_one_eq_mod c 4

/-! ## An array split at the loop index: `ArrayAt` with elements of size `sz` -/

/-- The first `k` elements of an array and the elements from `k` on give the whole array. -/
theorem ArrayAt_take_drop {tags : TypeEnv} {b : BlockId} {o : Nat} {q : Frac} {el : CTy} {sz : Nat}
    (hsz : sizeofTy tags el = sz) (xs : List Val) (k : Nat) (hk : k ≤ xs.length) :
    ArrayAt tags b o q el (xs.take k) ∗ ArrayAt tags b (o + k * sz) q el (xs.drop k) ⊢
      ArrayAt tags b o q el xs := by
  have h := (ArrayAt_append tags b o q el (xs.take k) (xs.drop k)).mpr
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hk, hsz] at h
  exact h

/-- The elements of an array from `k < length` on are element `k` and the elements from
`k + 1` on. -/
theorem ArrayAt_drop_cons {tags : TypeEnv} {b : BlockId} {o : Nat} {q : Frac} {el : CTy} {sz : Nat}
    (hsz : sizeofTy tags el = sz) (xs : List Val) (k : Nat) (hk : k < xs.length) :
    ArrayAt tags b (o + k * sz) q el (xs.drop k) =
      (PointsTo tags b (o + k * sz) q el xs[k] ∗
        ArrayAt tags b (o + (k + 1) * sz) q el (xs.drop (k + 1))) := by
  have he : o + k * sz + sz = o + (k + 1) * sz := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  rw [List.drop_eq_getElem_cons hk, ArrayAt_cons, hsz, he]

/-- The first `k` elements of an array and element `k` give the first `k + 1` elements. -/
theorem ArrayAt_take_succ {tags : TypeEnv} {b : BlockId} {o : Nat} {q : Frac} {el : CTy} {sz : Nat}
    (hsz : sizeofTy tags el = sz) (xs : List Val) (k : Nat) (hk : k < xs.length) :
    ArrayAt tags b o q el (xs.take k) ∗ PointsTo tags b (o + k * sz) q el xs[k] ⊢
      ArrayAt tags b o q el (xs.take (k + 1)) := by
  rw [List.take_succ_eq_append_getElem hk]
  refine (psep_mono_right (ArrayAt_singleton tags b _ q el xs[k]).mpr).trans ?_
  have h := (ArrayAt_append tags b o q el (xs.take k) [xs[k]]).mpr
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk), hsz] at h
  exact h

/-- The first `k` elements of an array, element `k` and the elements from `k + 1` on give the
whole array. -/
theorem ArrayAt_take_cons_drop {tags : TypeEnv} {b : BlockId} {o : Nat} {q : Frac} {el : CTy}
    {sz : Nat} (hsz : sizeofTy tags el = sz) (xs : List Val) (k : Nat) (hk : k < xs.length) :
    ArrayAt tags b o q el (xs.take k) ∗ PointsTo tags b (o + k * sz) q el xs[k] ∗
      ArrayAt tags b (o + (k + 1) * sz) q el (xs.drop (k + 1)) ⊢
      ArrayAt tags b o q el xs := by
  rw [← ArrayAt_drop_cons hsz xs k hk]
  exact ArrayAt_take_drop hsz xs k (Nat.le_of_lt hk)

/-- Owning a nonempty array keeps its block live up to the end of the array. -/
theorem PCMSt.arrayAt_live {tags : TypeEnv} {b : BlockId} {q : Frac} {el : CTy} {sz : Nat}
    (hsz : sizeofTy tags el = sz) :
    ∀ (xs : List Val) (o : Nat) {m : Mem} {R : PProp} {F : Heaplet}, xs ≠ [] →
      PCMSt m (ArrayAt tags b o q el xs ∗ R) F →
      ∃ blk, m.blocks b = some blk ∧ o + xs.length * sz ≤ blk.size
  | [], _, _, _, _, h, _ => absurd rfl h
  | [_], _, _, _, _, _, hs => by
    obtain ⟨blk, hblk, hbd⟩ := PCMSt.pointsTo_live (hs.conseq (psep_assoc _ _ _).mp)
    refine ⟨blk, hblk, ?_⟩
    rw [hsz] at hbd
    simp only [List.length_singleton, Nat.one_mul]
    exact hbd
  | _ :: y :: ys, o, _, _, _, _, hs => by
    have hs' := hs.conseq ((psep_assoc _ _ _).mp.trans (psep_left_comm _ _ _).mp)
    obtain ⟨blk, hblk, hbd⟩ :=
      PCMSt.arrayAt_live hsz (y :: ys) (o + sizeofTy tags el) (List.cons_ne_nil _ _) hs'
    refine ⟨blk, hblk, ?_⟩
    rw [hsz] at hbd
    have he : (ys.length + 1 + 1) * sz = (ys.length + 1) * sz + sz := Nat.succ_mul _ _
    simp only [List.length_cons] at hbd ⊢
    omega

end SepLogic.PCM
