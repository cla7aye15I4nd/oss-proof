import Libunistring.Safety
import Libunistring.Proof.PureAndTables
import Libunistring.Proof.U16Strnlen
import Libunistring.Proof.U16Strlen
import Libunistring.Proof.U32Strlen
import VCGen.Stateless
import VCGen.AutoCore
import Libunistring.Proof.Inferred
import Libunistring.Proof.Inferred2

/-!
# Proof of `u32_check` (`Libunistring.Proof`)

Memory safety, bounded termination, read-only frame preservation, and UTF-32 validation
correctness for `u32_check` under strict C17 pointer semantics.
-/

namespace Libunistring.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libunistring.Spec Libunistring.U32Check

private abbrev u32Ty : CTy := .typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))
private abbrev constU32Ty : CTy := .const_ u32Ty
private abbrev constU32PtrTy : CTy := .ptr constU32Ty
private abbrev sizeTy : CTy := .typedef "size_t" (.int .u64)

private def u32Meas (s : SymState) : Nat :=
  match s.regs.lookup "s", s.regs.lookup "s_end" with
  | some (.ptr _ o, _), some (.ptr _ e, _) => (e.toInt - o.toInt).toNat
  | _, _ => 0

private def u32Regs (b : BlockId) (off : Int64) (N : BitVec IntKind.u64.bits) (k : Nat) : RegEnv :=
  [("s_end", .ptr b (Int64.ofInt (off.toInt + 4 * (N.toNat : Int))), constU32PtrTy),
   ("n", .int .u64 N, sizeTy),
   ("s", .ptr b (Int64.ofInt (off.toInt + 4 * (k : Int))), constU32PtrTy)]

private def u32Inv (s0 : SymState) (c : Nat) (s1 : SymState) : Prop :=
  c = u32Meas s1 ∧ s1.stack = [] ∧ s1.mem = s0.mem ∧ s1.os = s0.os ∧
  ∃ (b : BlockId) (off : Int64) (blk : Block) (N : BitVec IntKind.u64.bits) (k : Nat),
    s0.regs = u32Regs b off N 0 ∧
    s1.regs = u32Regs b off N k ∧
    s0.mem.blocks b = some blk ∧
    Mem.inBounds blk off (4 * N.toNat) = true ∧
    (N.toNat = 0 ∨ Mem.isAligned blk off 4 = true) ∧
    (∀ i < 4 * N.toNat, ∃ byte, blk.bytes (off.toInt.toNat + i) = .byte byte) ∧
    k ≤ N.toNat ∧
    (∀ j < k, ∃ ch, readU32At s0.mem b off j = some ch ∧ ValidUnicodeScalar ch)

private def u32Cfg : AnnConfig where
  loops := fun _ => some ⟨u32Inv, u32Meas⟩

private abbrev U32Post (s : Val) (N : BitVec IntKind.u64.bits)
    (m : Mem) (_ : OSState) (_ : List Val) (rv : Val) (m' : Mem) (_ : OSState) :=
  U32CheckResult m' s (UInt64.ofBitVec N) rv ∧
  ValHasCTy constU32PtrTy rv ∧
  ∀ b, m'.blocks b = m.blocks b

private theorem u32Meas_eq (b : BlockId) (off : Int64) (N : BitVec IntKind.u64.bits) (k : Nat) (m : Mem) (os : OSState) :
    u32Meas { regs := u32Regs b off N k, stack := [], mem := m, os := os } =
      ((Int64.ofInt (off.toInt + 4 * (N.toNat : Int))).toInt -
        (Int64.ofInt (off.toInt + 4 * (k : Int))).toInt).toNat := rfl

private theorem bitvec_ofInt_u32_toNat (bv : BitVec IntKind.u32.bits) :
    BitVec.ofInt IntKind.u32.bits (bv.toNat : Int) = bv := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  have hlt : bv.toNat < 2 ^ 32 := bv.isLt
  change ((bv.toNat : Int) % (2 ^ 32 : Int)).toNat = bv.toNat
  omega

private theorem vcBranch_i32_one {Kt Kf : Prop} (ht : Kt) : vcBranch (.int .i32 1) Kt Kf :=
  ⟨fun _ => ht, fun h => absurd (by decide) h⟩

private theorem vcBranch_i32_zero {Kt Kf : Prop} (hf : Kf) : vcBranch (.int .i32 0) Kt Kf :=
  ⟨fun h => absurd h (by decide), fun _ => hf⟩

private theorem vcIntBinOp_u32_cmp (op : BinOp)
    (hop : op = .lt ∨ op = .ge) (bv : BitVec IntKind.u32.bits) (c : Int) (hc0 : 0 ≤ c) (hc : c < 2 ^ 31) :
    vcIntBinOp op .u32 bv .i32 (BitVec.ofInt IntKind.i32.bits c) =
      (True, .int .i32 (if cmpOrd op (bv.toNat : Int) c then 1 else 0), .int .i32) := by
  have hck : IntKind.usualArith .u32 .i32 = .u32 := rfl
  have hi2 : (BitVec.ofInt IntKind.i32.bits c).toInt = c := by
    change (BitVec.ofInt 32 c).toInt = c
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hc2 : ((BitVec.ofInt IntKind.u32.bits c).toNat : Int) = c := by
    change ((BitVec.ofInt 32 c).toNat : Int) = c
    rw [BitVec.toNat_ofInt]
    have hmod : c % (2 ^ 32 : Int) = c := Int.emod_eq_of_lt hc0 (by omega)
    change ((c % (2 ^ 32 : Int)).toNat : Int) = c
    rw [hmod]
    omega
  rcases hop with rfl | rfl <;> (
    unfold vcIntBinOp valIntNum
    rw [hck]
    simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, bitvec_ofInt_u32_toNat, hi2, hc2])

private theorem sizeof_constU32 (tags : TypeEnv) : sizeofTy tags constU32Ty = 4 := by
  simp [constU32Ty, u32Ty, sizeofTy, IntKind.bytes, IntKind.bits]

private theorem int64_ofInt_add_zero (off : Int64) :
    Int64.ofInt (off.toInt + 4 * ((0 : Nat) : Int)) = off := by
  change Int64.ofInt (off.toInt + 4 * 0) = off
  rw [Int.mul_zero, Int.add_zero]
  cases off with
  | ofUInt64 u =>
    cases u with
    | ofBitVec bv =>
      change Int64.ofUInt64 (UInt64.ofBitVec (BitVec.ofInt 64 bv.toInt)) = Int64.ofUInt64 (UInt64.ofBitVec bv)
      rw [BitVec.ofInt_toInt]

private theorem evalPtrAdd_u32 {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {off : Int64} {idx : Int} (hb : m.blocks b = some blk)
    (hlo : 0 ≤ off.toInt + idx * 4) (hhi : off.toInt + idx * 4 ≤ (blk.size : Int)) :
    evalPtrAdd strict tags m (.ptr b off) constU32Ty idx =
      some (.ptr b (Int64.ofInt (off.toInt + idx * 4))) := by
  unfold evalPtrAdd
  have hmax : (max 1 (sizeofTy tags constU32Ty) : Int) = 4 := by rw [sizeof_constU32]; decide
  have hcond : (decide (0 ≤ off.toInt + idx * 4) && decide (off.toInt + idx * 4 ≤ (blk.size : Int))) = true := by
    simp [hlo, hhi]
  simp only [strict, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hb, hmax, bind, Option.bind,
    hcond, guard_true]
  rfl

private theorem readU32_at_elem (tags : TypeEnv) {m : Mem} {b : BlockId} {blk : Block}
    {off : Int64} {n k : Nat} (hb : m.blocks b = some blk)
    (hin : Mem.inBounds blk off (4 * n) = true)
    (hal : Mem.isAligned blk off 4 = true)
    (hbytes : ∀ i < 4 * n, ∃ byte, blk.bytes (off.toInt.toNat + i) = .byte byte)
    (hk : k < n) :
    ∃ bv : BitVec IntKind.u32.bits,
      Sem.readVal tags m b (Int64.ofInt (off.toInt + 4 * (k : Int))) constU32Ty = some (.int .u32 bv) ∧
      readU32At m b off k = some (UInt32.ofBitVec bv) := by
  have hin' := inBounds_iff.mp hin
  have hsz := blk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have hlt : off.toInt + (4 * k : Nat) < 2 ^ 63 := by omega
  have hcast : (off.toInt + 4 * (k : Int)) = off.toInt + ((4 * k : Nat) : Int) := by omega
  have hoff : (Int64.ofInt (off.toInt + 4 * (k : Int))).toInt = off.toInt + 4 * (k : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  have hal_k : Mem.isAligned blk (Int64.ofInt (off.toInt + 4 * (k : Int))) IntKind.u32.align = true := by
    rw [hcast]
    exact isAligned_add hal ⟨k, rfl⟩ hlt
  have hin_k : Mem.inBounds blk (Int64.ofInt (off.toInt + 4 * (k : Int))) IntKind.u32.bytes = true := by
    rw [hcast]
    exact inBounds_add hin (by change 4 * k + 4 ≤ 4 * n; omega)
  have hconcr : ∀ i < IntKind.u32.bytes,
      ∃ u : UInt8, blk.bytes ((Int64.ofInt (off.toInt + 4 * (k : Int))).toInt.toNat + i) = .byte u := by
    intro i hi
    have hbytes4 : IntKind.u32.bytes = 4 := rfl
    rw [hoff]
    have heq : (off.toInt + 4 * (k : Int)).toNat + i = off.toInt.toNat + (4 * k + i) := by omega
    rw [heq]
    exact hbytes (4 * k + i) (by omega)
  obtain ⟨bv, hrv⟩ := readVal_int_of_bytes [] hb hal_k hin_k hconcr
  have hsame : Sem.readVal tags m b (Int64.ofInt (off.toInt + 4 * (k : Int))) constU32Ty =
      Sem.readVal [] m b (Int64.ofInt (off.toInt + 4 * (k : Int))) (.int .u32) := by
    rfl
  refine ⟨bv, hsame.trans hrv, ?_⟩
  unfold readU32At
  rw [hrv]
  rfl

private abbrev u32CondExpr : CExpr :=
  (CExpr.binary .lt (.var "c") (.lit 55296)).logOr
    ((CExpr.binary .ge (.var "c") (.lit 57344)).logAnd (.binary .lt (.var "c") (.lit 1114112))).paren

private theorem u32_cmp_step {prog : Prog} {baseEnv : Env} {contracts : ContractEnv}
    {r : RegEnv} {m : Mem} {os : OSState} {bv : BitVec IntKind.u32.bits}
    (op : BinOp) (hop : op = .lt ∨ op = .ge) (c : Int) (hc0 : 0 ≤ c) (hc : c < 2 ^ 31)
    {K' : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hK' : K' (.int .i32 (if cmpOrd op (bv.toNat : Int) c then 1 else 0)) (.int .i32)
      { regs := ("c", .int .u32 bv, u32Ty) :: r, stack := [], mem := m, os := os } [] []) :
    vcExprR prog strict contracts baseEnv
      { regs := ("c", .int .u32 bv, u32Ty) :: r, stack := [], mem := m, os := os } [] []
      (.binary op (.var "c") (.lit c)) K' := by
  rw [vcExprR_binary_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
  refine ⟨by simp [isScalarPlaceTy, CTy.unqual], by simp, by simp, ?_⟩
  rw [vcExprR_lit_mk]
  unfold vcBinary Sem.ofIntCast
  simp only [CTy.intKind?, CTy.decay, CTy.unqual, u32Ty]
  rw [vcIntBinOp_u32_cmp op hop bv c hc0 hc]
  exact ⟨trivial, hK'⟩

private theorem cmpOrd_lt_true (a c : Int) (h : a < c) : cmpOrd .lt a c = true := decide_eq_true h
private theorem cmpOrd_lt_false (a c : Int) (h : ¬ a < c) : cmpOrd .lt a c = false := decide_eq_false h
private theorem cmpOrd_ge_true (a c : Int) (h : a ≥ c) : cmpOrd .ge a c = true := decide_eq_true h
private theorem cmpOrd_ge_false (a c : Int) (h : ¬ a ≥ c) : cmpOrd .ge a c = false := decide_eq_false h

/-- Evaluate `c < 55296 || (c >= 57344 && c < 1114112)` without duplicating the continuation `K`. -/
private theorem u32_cond_ok {prog : Prog} {baseEnv : Env} {contracts : ContractEnv}
    {r : RegEnv} {m : Mem} {os : OSState} {bv : BitVec IntKind.u32.bits}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hvalid : ValidUnicodeScalar (UInt32.ofBitVec bv) →
      K (.int .i32 1) (.int .i32) { regs := ("c", .int .u32 bv, u32Ty) :: r, stack := [], mem := m, os := os } [] [])
    (hinvalid : ¬ ValidUnicodeScalar (UInt32.ofBitVec bv) →
      K (.int .i32 0) (.int .i32) { regs := ("c", .int .u32 bv, u32Ty) :: r, stack := [], mem := m, os := os } [] []) :
    vcExprR prog strict contracts baseEnv
      { regs := ("c", .int .u32 bv, u32Ty) :: r, stack := [], mem := m, os := os } [] []
      u32CondExpr K := by
  have h55_0 : (0 : Int) ≤ 55296 := Int.natCast_nonneg 55296
  have h55_hi : (55296 : Int) < 2 ^ 31 := Int.ofNat_lt.mpr (by decide)
  have h57_0 : (0 : Int) ≤ 57344 := Int.natCast_nonneg 57344
  have h57_hi : (57344 : Int) < 2 ^ 31 := Int.ofNat_lt.mpr (by decide)
  have h11_0 : (0 : Int) ≤ 1114112 := Int.natCast_nonneg 1114112
  have h11_hi : (1114112 : Int) < 2 ^ 31 := Int.ofNat_lt.mpr (by decide)
  rw [vcExprR_logOr_mk]
  apply u32_cmp_step .lt (.inl rfl) 55296 h55_0 h55_hi
  by_cases h1 : (bv.toNat : Int) < 55296
  · rw [cmpOrd_lt_true _ _ h1]
    simp only [↓reduceIte]
    exact vcBranch_i32_one (hvalid (Or.inl (Int.ofNat_lt.mp h1)))
  · rw [cmpOrd_lt_false _ _ h1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply vcBranch_i32_zero
    rw [vcExprR_paren_mk, vcExprR_logAnd_mk]
    apply u32_cmp_step .ge (.inr rfl) 57344 h57_0 h57_hi
    by_cases h2 : (bv.toNat : Int) ≥ 57344
    · rw [cmpOrd_ge_true _ _ h2]
      simp only [↓reduceIte]
      apply vcBranch_i32_one
      apply u32_cmp_step .lt (.inl rfl) 1114112 h11_0 h11_hi
      by_cases h3 : (bv.toNat : Int) < 1114112
      · rw [cmpOrd_lt_true _ _ h3]
        simp only [↓reduceIte]
        exact vcBranch_i32_one (vcBranch_i32_one (hvalid (Or.inr ⟨Int.ofNat_le.mp h2, Int.ofNat_lt.mp h3⟩)))
      · rw [cmpOrd_lt_false _ _ h3]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact vcBranch_i32_zero (vcBranch_i32_zero (hinvalid (by
          rintro (ha | ⟨_, hc⟩)
          · exact h1 (Int.ofNat_lt.mpr ha)
          · exact h3 (Int.ofNat_lt.mpr hc))))
    · rw [cmpOrd_ge_false _ _ h2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact vcBranch_i32_zero (vcBranch_i32_zero (hinvalid (by
        rintro (ha | ⟨hb, _⟩)
        · exact h1 (Int.ofNat_lt.mpr ha)
        · exact h2 (Int.ofNat_le.mpr hb))))

/-- One iteration of the loop body for an abstract continuation `k`. -/
private theorem u32_loop_body {prog : Prog} {baseEnv : Env} {contracts : ContractEnv}
    {m : Mem} {os : OSState} {b : BlockId} {off : Int64} {blk : Block}
    {N : BitVec IntKind.u64.bits} {j : Nat} {kCont : ContPost}
    (hblk : m.blocks b = some blk)
    (hin : Mem.inBounds blk off (4 * N.toNat) = true)
    (hal : Mem.isAligned blk off 4 = true)
    (hbytes : ∀ i < 4 * N.toNat, ∃ byte, blk.bytes (off.toInt.toNat + i) = .byte byte)
    (hj : j < N.toNat)
    (hinc : ∀ bv : BitVec IntKind.u32.bits,
      readU32At m b off j = some (UInt32.ofBitVec bv) →
      ValidUnicodeScalar (UInt32.ofBitVec bv) →
      kCont.normal { regs := u32Regs b off N (j + 1), stack := [], mem := m, os := os })
    (hret : ∀ bv : BitVec IntKind.u32.bits,
      readU32At m b off j = some (UInt32.ofBitVec bv) →
      ¬ ValidUnicodeScalar (UInt32.ofBitVec bv) →
      kCont.onReturn (.ptr b (Int64.ofInt (off.toInt + 4 * (j : Int)))) m os) :
    vcStmtGen true prog strict contracts baseEnv constU32PtrTy kCont
      { regs := u32Regs b off N j, stack := [], mem := m, os := os }
      (.block [
        .decl { name := "c", ty := u32Ty, init? := some (.expr (.deref (.var "s"))) },
        .ifStmt u32CondExpr
          (.expr (.incDec .postInc (.var "s")))
          (some (.returnStmt (some (.var "s"))))]) := by
  have hin' := inBounds_iff.mp hin
  have hsz := blk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have hoffj : (Int64.ofInt (off.toInt + 4 * (j : Int))).toInt = off.toInt + 4 * (j : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  obtain ⟨bv, hread, hreadU32⟩ := readU32_at_elem prog.tags hblk hin hal hbytes hj
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  unfold vcDeclList
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_deref_mk, vcExprR_var_mk]
  simp only [u32Regs, RegEnv.lookup,
    (show ("s_end" == "s") = false by decide), (show ("n" == "s") = false by decide),
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, vcVarCont_some]
  refine ⟨by simp [isScalarPlaceTy, CTy.unqual], by simp, by simp, ?_⟩
  unfold vcReadDerefPlace
  simp only [constU32PtrTy, CTy.decay, CTy.unqual, constU32Ty, u32Ty]
  refine ⟨rfl, ⟨blk, hblk⟩, (fun _ h => by cases h), ?_⟩
  change match Sem.readVal prog.tags m b (Int64.ofInt (off.toInt + 4 * (j : Int))) constU32Ty with
    | some v => _ | none => False
  rw [hread]
  unfold vcCast
  dsimp only
  unfold vcPureCast?
  simp only [CTy.stripConst, CTy.unqual, CTy.isVoid, CTy.intKind?, valIntNum, IntKind.signed,
    Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast, bitvec_ofInt_u32_toNat]
  refine ⟨by simp [sizeofTy, IntKind.bytes, IntKind.bits, ptrDiffLimit_val],
    by simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits],
    rfl, ⟨bv, rfl⟩, fun bv' hbv' => ?_⟩
  subst bv'
  unfold vcDeclList
  dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_some_mk]
  apply u32_cond_ok
  · intro hok
    unfold vcBranch
    refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
    rw [vcStmtGen_expr_mk]
    unfold vcExprDiscard vcExprR
    simp only [RegEnv.lookup,
      (show ("c" == "s") = false by decide), (show ("s_end" == "s") = false by decide),
      (show ("n" == "s") = false by decide), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simp, by simp, rfl, ?_⟩
    unfold vcBinary
    have hadd1 : applyBinary strict prog.tags m .add
        (.ptr b (Int64.ofInt (off.toInt + 4 * (j : Int)))) constU32PtrTy
        (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) =
        some (.ptr b (Int64.ofInt (off.toInt + 4 * ((j + 1 : Nat) : Int))), constU32PtrTy) := by
      unfold applyBinary
      simp only [constU32PtrTy, CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte, valAsInt?,
        IntKind.signed]
      have h1_i32 : (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 := by decide
      rw [h1_i32]
      have h1 := evalPtrAdd_u32 (tags := prog.tags) (idx := 1)
        (off := Int64.ofInt (off.toInt + 4 * (j : Int)))
        hblk (by rw [hoffj]; omega) (by rw [hoffj]; omega)
      rw [h1, hoffj]
      have heq : off.toInt + 4 * (j : Int) + 1 * 4 = off.toInt + 4 * ((j + 1 : Nat) : Int) := by omega
      rw [heq]
      rfl
    rw [hadd1]
    unfold vcCast Sem.castVal
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
    refine ⟨Or.inr ⟨_, _, rfl⟩, fun _ hne => ?_⟩
    subst hne
    simpa [SymState.exitBlock, RegEnv.set, u32Regs] using hinc bv hreadU32 hok
  · intro hbad
    unfold vcBranch
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    rw [vcStmtGen_returnStmt_some_mk, vcExprR_var_mk]
    simp only [RegEnv.lookup,
      (show ("c" == "s") = false by decide), (show ("s_end" == "s") = false by decide),
      (show ("n" == "s") = false by decide), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      vcVarCont_some]
    refine ⟨by simp [isScalarPlaceTy, CTy.unqual], by simp, by simp, ?_⟩
    unfold vcCast Sem.castVal
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
      SymState.exitFn]
    exact hret bv hreadU32 hbad

private theorem u32_vcFn (prog : Prog) (s : Val) (N : BitVec IntKind.u64.bits) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) sourceTU_fn_u32_check
      (annotateCStmt u32Cfg sourceTU_fn_u32_check.body)
      (fun m _ args => args = [s, .int .u64 N] ∧ ReadableU32 m s (UInt64.ofBitVec N))
      (U32Post s N) := by
  intro m os args hvt hlen hpre
  obtain ⟨rfl, b, off, blk, rfl, hblk, hin, hal, hbytes⟩ := hpre
  have hN : (UInt64.ofBitVec N).toNat = N.toNat := rfl
  rw [hN] at hin hal hbytes
  have hin' := inBounds_iff.mp hin
  have hsz := blk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  dsimp only [sourceTU_fn_u32_check, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, u32Cfg,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  unfold vcStmt
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  unfold vcDeclList
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_binary_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, (show ("n" == "s") = false by decide),
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, vcVarCont_some]
  refine ⟨by simp [isScalarPlaceTy, CTy.unqual], by simp, by simp, ?_⟩
  rw [vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
  refine ⟨by simp [isScalarPlaceTy, CTy.unqual], by simp, by simp, ?_⟩
  unfold vcBinary
  have hmulN : (N.toNat : Int) * 4 = 4 * (N.toNat : Int) := by omega
  have haddN : applyBinary strict prog.tags m .add (.ptr b off) constU32PtrTy
      (.int .u64 N) (.int .u64) =
      some (.ptr b (Int64.ofInt (off.toInt + 4 * (N.toNat : Int))), constU32PtrTy) := by
    unfold applyBinary
    simp only [constU32PtrTy, CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte, valAsInt?,
      IntKind.signed, Bool.false_eq_true]
    have h1 := evalPtrAdd_u32 (tags := prog.tags) (off := off) (idx := (N.toNat : Int)) hblk
      (by omega) (by omega)
    rw [hmulN] at h1
    change Option.map (·, constU32PtrTy) (evalPtrAdd strict prog.tags m (.ptr b off) constU32Ty (N.toNat : Int)) = _
    rw [h1]
    rfl
  change match applyBinary strict prog.tags m .add (.ptr b off) constU32PtrTy (.int .u64 N) (.int .u64) with
    | some (rv, rt) => _ | none => False
  rw [haddN]
  unfold vcCast Sem.castVal
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by rw [sizeofTy_ptr, ptrDiffLimit_val]; decide, by rw [alignofTy_ptr]; decide,
    rfl, Or.inr ⟨_, _, rfl⟩, fun bv' hbv' => ?_⟩
  subst hbv'
  unfold vcDeclList
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_whileLoop_mk]
  refine ⟨?_, fun nn s1 hinv => ?_⟩
  · -- `s_end = s + n` establishes the loop invariant at `k = 0`
    have hregs0 : [("s_end", Val.ptr b (Int64.ofInt (off.toInt + 4 * (N.toNat : Int))), constU32PtrTy),
        ("n", Val.int .u64 N, sizeTy), ("s", Val.ptr b off, constU32PtrTy)] = u32Regs b off N 0 := by
      simp only [u32Regs, int64_ofInt_add_zero]
    exact ⟨rfl, rfl, rfl, rfl, b, off, blk, N, 0, hregs0, hregs0, hblk, hin, hal, hbytes,
      Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  -- Loop head: `while (s < s_end)`
  obtain ⟨hnn, hstk, hmem, hos, b', off', blk', N', k, hs0, hs1, hblk', hin0, hal0, hbytes0, hk, hvalid⟩ := hinv
  have hs0' : [("s_end", Val.ptr b (Int64.ofInt (off.toInt + 4 * (N.toNat : Int))), constU32PtrTy),
      ("n", Val.int .u64 N, sizeTy), ("s", Val.ptr b off, constU32PtrTy)] = u32Regs b' off' N' 0 := hs0
  simp only [u32Regs, int64_ofInt_add_zero, List.cons.injEq, Prod.mk.injEq, Val.ptr.injEq,
    Val.int.injEq, heq_eq_eq, true_and, and_true] at hs0'
  obtain ⟨⟨rfl, _⟩, rfl, ⟨_, rfl⟩⟩ := hs0'
  rcases s1 with ⟨r1, st1, m1, os1⟩
  dsimp only at hnn hstk hmem hos hs1 hblk' hin0 hal0 hbytes0 hk hvalid
  subst hnn hstk m1 os1 hs1
  rw [hblk] at hblk'
  cases hblk'
  have hoffN : (Int64.ofInt (off.toInt + 4 * (N.toNat : Int))).toInt = off.toInt + 4 * (N.toNat : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  have hoffk : (Int64.ofInt (off.toInt + 4 * (k : Int))).toInt = off.toInt + 4 * (k : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  rw [vcExprR_binary_mk, vcExprR_var_mk]
  simp only [u32Regs, RegEnv.lookup,
    (show ("s_end" == "s") = false by decide), (show ("n" == "s") = false by decide),
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, vcVarCont_some]
  refine ⟨by simp [isScalarPlaceTy, CTy.unqual], by simp, by simp, ?_⟩
  rw [vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
  refine ⟨by simp [isScalarPlaceTy, CTy.unqual], by simp, by simp, ?_⟩
  unfold vcBinary
  have hcmp : applyBinary strict prog.tags m .lt
      (.ptr b (Int64.ofInt (off.toInt + 4 * (k : Int)))) constU32PtrTy
      (.ptr b (Int64.ofInt (off.toInt + 4 * (N.toNat : Int)))) constU32PtrTy =
      some (.int .i32 (if decide (off.toInt + 4 * (k : Int) < off.toInt + 4 * (N.toNat : Int)) then 1 else 0), .int .i32) := by
    unfold applyBinary evalPtrCmp cmpOrd
    have hcond : (decide (0 ≤ off.toInt + 4 * (k : Int)) && decide (off.toInt + 4 * (k : Int) ≤ (blk.size : Int)) &&
        decide (0 ≤ off.toInt + 4 * (N.toNat : Int)) && decide (off.toInt + 4 * (N.toNat : Int) ≤ (blk.size : Int))) = true := by
      simp [show 0 ≤ off.toInt + 4 * (k : Int) by omega,
        show off.toInt + 4 * (k : Int) ≤ (blk.size : Int) by omega,
        show 0 ≤ off.toInt + 4 * (N.toNat : Int) by omega,
        show off.toInt + 4 * (N.toNat : Int) ≤ (blk.size : Int) by omega]
    simp only [constU32PtrTy, CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte, beq_self_eq_true,
      guard_true, hblk, hoffk, hoffN, hcond, bind, Option.bind, pure, Pure.pure, Option.map_some]
  change match applyBinary strict prog.tags m .lt (.ptr b (Int64.ofInt (off.toInt + 4 * (k : Int)))) constU32PtrTy
      (.ptr b (Int64.ofInt (off.toInt + 4 * (N.toNat : Int)))) constU32PtrTy with | some (rv, rt) => _ | none => False
  rw [hcmp]
  unfold vcBranch
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · -- Loop body: `s < s_end`, so `k < N.toNat`
    have hkN : k < N.toNat := by
      by_cases hc : k < N.toNat
      · exact hc
      · exfalso; apply hlt; simp only [decide_eq_true_eq]; rw [ite_eq_right (by omega)]
    have hal4 : Mem.isAligned blk off 4 = true := hal.resolve_left (by omega)
    have hoffk1 : (Int64.ofInt (off.toInt + 4 * ((k + 1 : Nat) : Int))).toInt =
        off.toInt + 4 * ((k + 1 : Nat) : Int) :=
      int64_ofInt_toInt (by omega) (by omega)
    apply u32_loop_body hblk hin hal4 hbytes hkN
    · intro bv hreadU32 hok
      refine ⟨?_, rfl, rfl, rfl, rfl, b, off, blk, N, k + 1, ?_, rfl, hblk, hin, hal, hbytes, hkN, ?_⟩
      · change _ < u32Meas { regs := u32Regs b off N k, stack := [], mem := m, os := os }
        rw [u32Meas_eq, u32Meas_eq, hoffN, hoffk, hoffk1]
        omega
      · simp only [u32Regs, int64_ofInt_add_zero]
      · intro j hj
        by_cases hjk : j < k
        · exact hvalid j hjk
        · have : j = k := by omega
          subst this
          exact ⟨UInt32.ofBitVec bv, hreadU32, hok⟩
    · intro bv hreadU32 hbad
      refine ⟨?_, Or.inr ⟨_, _, rfl⟩, fun _ => rfl⟩
      intro b'' off'' heq
      cases heq
      exact Or.inr ⟨k, hkN, rfl, hvalid, ⟨UInt32.ofBitVec bv, hreadU32, hbad⟩⟩
  · -- Loop exit: `s == s_end`, so `k = N.toNat`, return `((void *)0)`
    have hkN : k = N.toNat := by
      by_cases hc : k < N.toNat
      · exfalso; apply hge; simp only [decide_eq_true_eq]; rw [ite_eq_left (by omega)]; decide
      · omega
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_paren_mk, vcExprR_cast_mk, vcExprR_lit_mk]
    unfold vcCast Sem.castVal Sem.ofIntCast
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_ofInt, Int.zero_emod, Int.toNat_zero, beq_self_eq_true, SymState.exitFn]
    refine ⟨?_, Or.inl rfl, fun _ => rfl⟩
    intro b'' off'' heq
    cases heq
    exact Or.inl ⟨rfl, fun i hi => hvalid i (by omega)⟩

private theorem u32_check_call {gb sb str eb prog env m0 os0}
    (init : initProg Libunistring.Contracted.files gb sb str eb = some (prog, env, m0, os0)) :
    StatelessCall strict Libc.ExtStep false prog env m0 u32_check_contract := by
  obtain ⟨_, hfns, hprotos, _, _⟩ := init_prog_eq init
  intro m os args _ len typed pre
  have two : args.length = 2 := len
  obtain ⟨s, n, rfl⟩ := (show ∃ a b, args = [a, b] from ⟨_, _, List.eq_getElem_of_length_eq_two args two⟩)
  have hs_ty := typed _ _ (List.Mem.head (as := [_]))
  obtain ⟨N, rfl⟩ := typed _ _ (List.Mem.tail _ (List.Mem.head (as := [])))
  have hfn : prog.fns "u32_check" = some sourceTU_fn_u32_check :=
    (congrFun hfns _).trans baseProg_fn_u32_check
  have hsig : prog.fnProtos "u32_check" = some (sourceTU_fn_u32_check.retTy,
      sourceTU_fn_u32_check.params.map (·.ty), false) :=
    (congrFun hprotos _).trans baseProg_proto_u32_check
  have hcall : ∃ st, callState prog env m os "u32_check" [s, .int .u64 N] = some st := by
    unfold callState
    rw [hsig]
    exact ⟨_, rfl⟩
  obtain ⟨st, hst⟩ := hcall
  have wp := WPTerm.callState_of_vcFn (fn := sourceTU_fn_u32_check)
    hfn hsig rfl (erase_annotateCStmt u32Cfg _)
    (by intro p hp; simp [sourceTU_fn_u32_check] at hp; rcases hp with rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ h => h.2.1⟩)
    (fun _ _ _ _ _ _ _ _ eq h =>
      ⟨fun b off heq => by simpa [readU32At, readVal, Mem.readBytes, eq] using h.1 b off heq,
       h.2.1, fun b => (eq b).trans (h.2.2 b)⟩)
    (u32_vcFn prog s N) rfl
    (by intro pv hp; simp [sourceTU_fn_u32_check] at hp
        rcases hp with rfl | rfl
        · exact hs_ty
        · exact ⟨_, rfl⟩)
    ⟨rfl, pre⟩ hst
  refine ⟨st, hst, wp.safe, wp.terminatesSafely, ?_⟩
  intro rv m' os' hr
  obtain ⟨hpost, hty, hblocks⟩ := wp.post hr
  exact ⟨hty, hpost, FramePreserved.of_unchanged fun b _ => hblocks b⟩

theorem safety : Goal.safety := by
  refine ⟨init_exists, ?_⟩
  intro gb sb str eb prog env m0 os0 init c hc
  simp only [Libunistring.Contracted.contracts,
    Libunistring.LibUnictype.SyCWhitespace.sourceTUContracts,
    Libunistring.LibUnictype.SyJavaWhitespace.sourceTUContracts,
    Libunistring.LibUnictype.BidiName.sourceTUContracts,
    Libunistring.LibUnictype.BidiLongname.sourceTUContracts,
    Libunistring.LibUnictype.IncbName.sourceTUContracts,
    Libunistring.LibUnictype.JoiningtypeName.sourceTUContracts,
    Libunistring.LibUnictype.JoiningtypeLongname.sourceTUContracts,
    Libunistring.LibUninorm.DecomposingForm.sourceTUContracts,
    Libunistring.Lib.LocalenameUnsafe.sourceTUContracts,
    Libunistring.LibUnistr.U32Mbsnlen.sourceTUContracts,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact u32_check_call init
  · exact PureAndTables.uc_is_c_whitespace_call init
  · exact PureAndTables.uc_is_java_whitespace_call init
  · exact PureAndTables.uc_bidi_class_name_call init
  · exact PureAndTables.uc_bidi_category_name_call init
  · exact PureAndTables.uc_bidi_class_long_name_call init
  · exact PureAndTables.uc_indic_conjunct_break_name_call init
  · exact PureAndTables.uc_joining_type_name_call init
  · exact PureAndTables.uc_joining_type_long_name_call init
  · exact PureAndTables.uninorm_decomposing_form_call init
  · exact PureAndTables.libunistring_gl_locale_name_default_call init
  · exact PureAndTables.u32_mbsnlen_call init

end Libunistring.Proof
