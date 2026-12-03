import C99.Proof.InitNames
import OpenLDAP.Safety
import VCGen.Call
import VCGen.AutoCore
import OpenLDAP.Proof.Inferred
import OpenLDAP.Proof.Inferred2

/-!
# Proof of OpenLDAP `libraries/liblutil/hash.c` (`OpenLDAP.Proof`)

Memory safety, bounded termination, write-frame preservation, and exact 32-bit FNV-1 /
64-bit FNV-1a functional correctness for all six public functions in `libraries/liblutil/hash.c`
under strict C17 pointer semantics.
-/

namespace OpenLDAP.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call OpenLDAP.Spec OpenLDAP.Hash

private abbrev berUintTy : CTy := .typedef "ber_uint_t" (.int .u32)
private abbrev berLenTy : CTy := .typedef "ber_len_t" (.int .u64)
private abbrev ullTy : CTy := .typedef "unsigned long long" (.int .u64)
private abbrev hashUnionTy : CTy := .unionTy "lutil_HASHContext"
private abbrev hashCtxTy : CTy := .typedef "lutil_HASH_CTX" hashUnionTy
private abbrev hashCtxPtrTy : CTy := .ptr hashCtxTy
private abbrev uCharPtrTy : CTy := .ptr (.int .u8)
private abbrev constUCharTy : CTy := .const_ (.int .u8)
private abbrev constUCharPtrTy : CTy := .ptr constUCharTy

private abbrev hashTags : TypeEnv := (progOfTUs OpenLDAP.contractedFiles).tags

private theorem fieldLayout_hash :
    fieldLayout? hashTags hashCtxTy "hash" = some (0, berUintTy) := by cbv

private theorem fieldLayout_hash64 :
    fieldLayout? hashTags hashCtxTy "hash64" = some (0, ullTy) := by cbv

private theorem sizeof_hashUnion : sizeofTy hashTags hashUnionTy = 8 := by cbv
private theorem alignof_hashUnion : alignofTy hashTags hashUnionTy = 8 := by cbv

private theorem sizeof_u8 (tags : TypeEnv) : sizeofTy tags (.int .u8) = 1 := by
  simp [sizeofTy, IntKind.bytes, IntKind.bits]

private theorem sizeof_constU8 (tags : TypeEnv) : sizeofTy tags constUCharTy = 1 := by
  simp [constUCharTy, sizeofTy, IntKind.bytes, IntKind.bits]

private theorem isAligned_8_to_4 {blk : Block} {off : Int64}
    (h : Mem.isAligned blk off 8 = true) : Mem.isAligned blk off 4 = true := by
  unfold Mem.isAligned at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  omega

private theorem inBounds_8_to_4 {blk : Block} {off : Int64}
    (h : Mem.inBounds blk off 8 = true) : Mem.inBounds blk off 4 = true := by
  rw [inBounds_iff] at h ⊢
  omega

private theorem isAligned_u8 (blk : Block) (off : Int64) (h0 : 0 ≤ off.toInt) :
    Mem.isAligned blk off IntKind.u8.align = true := by
  unfold Mem.isAligned
  have hal : IntKind.u8.align = 1 := rfl
  rw [hal]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.mod_one]
  exact ⟨⟨h0, Nat.zero_lt_one⟩, trivial⟩

private theorem int64_ofInt_add_zero (off : Int64) :
    Int64.ofInt (off.toInt + 0) = off := by
  rw [Int.add_zero]
  cases off with
  | ofUInt64 u =>
    cases u with
    | ofBitVec bv =>
      change Int64.ofUInt64 (UInt64.ofBitVec (BitVec.ofInt 64 bv.toInt)) = Int64.ofUInt64 (UInt64.ofBitVec bv)
      rw [BitVec.ofInt_toInt]

private theorem int64_ofInt_add_nat_zero (off : Int64) :
    Int64.ofInt (off.toInt + ((0 : Nat) : Int)) = off :=
  int64_ofInt_add_zero off

private theorem readVal_block_some {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {k : IntKind} {v : Val} (h : Sem.readVal tags m b off (.int k) = some v) :
    ∃ blk, m.blocks b = some blk := by
  unfold Sem.readVal at h
  simp only [CTy.unqual, CTy.intKind?, bind, Option.bind] at h
  cases hb : m.blocks b with
  | none => rw [hb] at h; cases h
  | some blk => exact ⟨blk, rfl⟩

private theorem mem_freeStack_nil (m : Mem) : m.freeStack [] = m := by
  cases m; simp [Mem.freeStack]

private theorem framePreserved_of_blocks_ne {m m' : Mem} {b : BlockId}
    (h : ∀ x, x ≠ b → m'.blocks x = m.blocks x) :
    FramePreserved m m' (fun x => x = b) := by
  constructor
  · intro x _ hne
    exact h x hne
  · intro x blk habs hpres hne
    rw [h x hne, habs] at hpres
    cases hpres

private theorem framePreserved_writeVal_int {m m' : Mem} {b : BlockId} {off : Int64} {ty : CTy}
    {k : IntKind} {v : Val} (hnc : ty.isConst = false) (hu : ty.unqual = .int k)
    (hwr : Sem.writeVal m b off ty v = some m') :
    FramePreserved m m' (fun x => x = b) := by
  apply framePreserved_of_blocks_ne
  intro x hne
  unfold Sem.writeVal at hwr
  rw [hnc] at hwr
  simp only [Bool.not_false, guard_true, bind, Option.bind] at hwr
  cases hb : m.blocks b with
  | none => rw [hb] at hwr; cases hwr
  | some blk =>
    rw [hb, hu] at hwr
    simp only [CTy.intKind?, CTy.unqual] at hwr
    cases hal : Mem.isAligned blk off k.align
    · rw [hal] at hwr; simp [guard] at hwr
    · rw [hal] at hwr
      simp only [guard_true] at hwr
      cases hvi : valAsInt? v with
      | none => rw [hvi] at hwr; cases hwr
      | some p =>
        rw [hvi] at hwr
        exact writeBytes_blocks_ne hwr hne

private theorem bitvec_ofInt_u32_toNat (bv : BitVec 32) :
    BitVec.ofInt 32 (bv.toNat : Int) = bv := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  have hlt : bv.toNat < 2 ^ 32 := bv.isLt
  change ((bv.toNat : Int) % (2 ^ 32 : Int)).toNat = bv.toNat
  omega

private theorem bitvec_ofInt_u64_toNat (bv : BitVec 64) :
    BitVec.ofInt 64 (bv.toNat : Int) = bv := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  have hlt : bv.toNat < 2 ^ 64 := bv.isLt
  change ((bv.toNat : Int) % (2 ^ 64 : Int)).toNat = bv.toNat
  omega

private theorem bitvec_ofInt_u8_toNat (bv : BitVec 8) :
    BitVec.ofInt 8 (bv.toNat : Int) = bv := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  have hlt : bv.toNat < 2 ^ 8 := bv.isLt
  change ((bv.toNat : Int) % (2 ^ 8 : Int)).toNat = bv.toNat
  omega

/-! ## Compact integer-op and cast helpers -/

private theorem vcPureCast_berUint_u32 (v : BitVec 32) :
    vcPureCast? berUintTy (.int .u32 v) = some (.int .u32 v) := by
  unfold vcPureCast? Sem.ofIntCast valIntNum
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
    IntKind.signed, IntKind.bits, bitvec_ofInt_u32_toNat]

private theorem vcPureCast_u64_u64 (v : BitVec 64) :
    vcPureCast? ullTy (.int .u64 v) = some (.int .u64 v) := by
  unfold vcPureCast? Sem.ofIntCast valIntNum
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
    IntKind.signed, IntKind.bits, bitvec_ofInt_u64_toNat]

private theorem vcPureCast_ptr_ptr (ty : CTy) (b : BlockId) (off : Int64) :
    vcPureCast? (.ptr ty) (.ptr b off) = some (.ptr b off) := by
  unfold vcPureCast?
  simp [CTy.unqual, CTy.isVoid, CTy.intKind?]

private theorem vcIntBinOp_u32_mul_prime (h : BitVec 32) :
    vcIntBinOp .mul .u32 h .i32 (BitVec.ofInt IntKind.i32.bits 16777619) =
      (True, .int .u32 (h * (16777619 : BitVec 32)), .int .u32) := by
  have hua : IntKind.usualArith .u32 .i32 = .u32 := rfl
  unfold vcIntBinOp valIntNum
  rw [hua]
  simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, IntKind.bits, bitvec_ofInt_u32_toNat,
    false_implies]
  rfl

private theorem vcIntBinOp_u32_xor_u8 (h : BitVec 32) (u : UInt8) :
    vcIntBinOp .bitXor .u32 h .u8 u.toBitVec =
      (True, .int .u32 (h ^^^ BitVec.ofNat 32 u.toNat), .int .u32) := by
  have hua : IntKind.usualArith .u32 .u8 = .u32 := rfl
  have hbu : BitVec.ofInt 32 (u.toBitVec.toNat : Int) = BitVec.ofNat 32 u.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have hlt : u.toNat < 256 := u.toBitVec.isLt
    change ((u.toNat : Int) % (2 ^ 32 : Int)).toNat = u.toNat % 2 ^ 32
    omega
  unfold vcIntBinOp valIntNum
  rw [hua]
  simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, IntKind.bits, bitvec_ofInt_u32_toNat, hbu]
  rfl

private theorem vcIntBinOp_u64_xor_u8 (h : BitVec 64) (u : UInt8) :
    vcIntBinOp .bitXor .u64 h .u8 u.toBitVec =
      (True, .int .u64 (h ^^^ BitVec.ofNat 64 u.toNat), .int .u64) := by
  have hua : IntKind.usualArith .u64 .u8 = .u64 := rfl
  have hbu : BitVec.ofInt 64 (u.toBitVec.toNat : Int) = BitVec.ofNat 64 u.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have hlt : u.toNat < 256 := u.toBitVec.isLt
    change ((u.toNat : Int) % (2 ^ 64 : Int)).toNat = u.toNat % 2 ^ 64
    omega
  unfold vcIntBinOp valIntNum
  rw [hua]
  simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, IntKind.bits, bitvec_ofInt_u64_toNat, hbu]
  rfl

private theorem vcIntBinOp_u64_add (a b : BitVec 64) :
    vcIntBinOp .add .u64 a .u64 b = (True, .int .u64 (a + b), .int .u64) := by
  have hua : IntKind.usualArith .u64 .u64 = .u64 := rfl
  unfold vcIntBinOp valIntNum
  rw [hua]
  simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, IntKind.bits, bitvec_ofInt_u64_toNat,
    false_implies]
  rfl

private theorem vcIntBinOp_u64_shl (h : BitVec 64) (sh : Nat) (hsh : sh < 64) :
    vcIntBinOp .shl .u64 h .i32 (BitVec.ofInt IntKind.i32.bits (sh : Int)) =
      (0 ≤ (sh : Int) ∧ (sh : Int) < 64, .int .u64 (h <<< sh), .int .u64) := by
  have hpr : IntKind.u64.promote = .u64 := rfl
  have hsh_i32 : (BitVec.ofInt 32 (sh : Int)).toInt = (sh : Int) := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold vcIntBinOp valIntNum
  rw [hpr]
  simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, IntKind.bits, hsh_i32,
    Int.toNat_natCast, bitvec_ofInt_u64_toNat]
  rfl

private theorem vcIntBinOp_u32_shr (h : BitVec 32) (sh : Nat) (hsh : sh < 32) :
    vcIntBinOp .shr .u32 h .i32 (BitVec.ofInt IntKind.i32.bits (sh : Int)) =
      (0 ≤ (sh : Int) ∧ (sh : Int) < 32, .int .u32 (h >>> sh), .int .u32) := by
  have hpr : IntKind.u32.promote = .u32 := rfl
  have hsh_i32 : (BitVec.ofInt 32 (sh : Int)).toInt = (sh : Int) := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold vcIntBinOp valIntNum
  rw [hpr]
  simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, IntKind.bits, hsh_i32,
    Int.toNat_natCast, bitvec_ofInt_u32_toNat]
  rfl

private theorem vcIntBinOp_u64_shr (h : BitVec 64) (sh : Nat) (hsh : sh < 64) :
    vcIntBinOp .shr .u64 h .i32 (BitVec.ofInt IntKind.i32.bits (sh : Int)) =
      (0 ≤ (sh : Int) ∧ (sh : Int) < 64, .int .u64 (h >>> sh), .int .u64) := by
  have hpr : IntKind.u64.promote = .u64 := rfl
  have hsh_i32 : (BitVec.ofInt 32 (sh : Int)).toInt = (sh : Int) := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold vcIntBinOp valIntNum
  rw [hpr]
  simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, IntKind.bits, hsh_i32,
    Int.toNat_natCast, bitvec_ofInt_u64_toNat]
  rfl

private theorem vcIntBinOp_u32_and_255 (h : BitVec 32) :
    vcIntBinOp .bitAnd .u32 h .u32 (BitVec.ofInt IntKind.u32.bits 255) =
      (True, .int .u32 (h &&& 255#32), .int .u32) := by
  have hua : IntKind.usualArith .u32 .u32 = .u32 := rfl
  have hb255 : BitVec.ofInt 32 255 = 255#32 := by decide
  unfold vcIntBinOp valIntNum
  rw [hua]
  simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, IntKind.bits, bitvec_ofInt_u32_toNat, hb255]
  rfl

private theorem vcIntBinOp_u64_and_255 (h : BitVec 64) :
    vcIntBinOp .bitAnd .u64 h .u32 (BitVec.ofInt IntKind.u32.bits 255) =
      (True, .int .u64 (h &&& 255#64), .int .u64) := by
  have hua : IntKind.usualArith .u64 .u32 = .u64 := rfl
  have h255 : (BitVec.ofInt 32 255).toNat = 255 := by decide
  unfold vcIntBinOp valIntNum
  rw [hua]
  simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, IntKind.bits, bitvec_ofInt_u64_toNat,
    h255]
  rfl

private theorem vcPureCast_u8_of_u32_and255 (h : BitVec 32) :
    vcPureCast? (.int .u8) (.int .u32 (h &&& 255#32)) =
      some (.int .u8 (UInt8.ofNat (h.toNat % 256)).toBitVec) := by
  unfold vcPureCast? Sem.ofIntCast valIntNum
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
    IntKind.signed, IntKind.bits]
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_and]
  have h255 : (255#32 : BitVec 32).toNat = 255 := by decide
  rw [h255]
  have hand : h.toNat &&& 255 = h.toNat % 256 := Nat.and_two_pow_sub_one_eq_mod _ 8
  have hlt : h.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
  rw [hand]
  change (((h.toNat % 256 : Nat) : Int) % (2 ^ 8 : Int)).toNat = (BitVec.ofNat 8 (h.toNat % 256)).toNat
  rw [BitVec.toNat_ofNat]
  omega

private theorem vcPureCast_u8_of_u64_and255 (h : BitVec 64) :
    vcPureCast? (.int .u8) (.int .u64 (h &&& 255#64)) =
      some (.int .u8 (UInt8.ofNat (h.toNat % 256)).toBitVec) := by
  unfold vcPureCast? Sem.ofIntCast valIntNum
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
    IntKind.signed, IntKind.bits]
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_and]
  have h255 : (255#64 : BitVec 64).toNat = 255 := by decide
  rw [h255]
  have hand : h.toNat &&& 255 = h.toNat % 256 := Nat.and_two_pow_sub_one_eq_mod _ 8
  have hlt : h.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
  rw [hand]
  change (((h.toNat % 256 : Nat) : Int) % (2 ^ 8 : Int)).toNat = (BitVec.ofNat 8 (h.toNat % 256)).toNat
  rw [BitVec.toNat_ofNat]
  omega

/-! ## Pure FNV-1 / FNV-1a slice lemmas -/

private def byteAt (blk : Block) (off : Int64) (i : Nat) : UInt8 :=
  match blk.bytes (off.toInt.toNat + i) with
  | .byte x => x
  | _ => 0

private def byteSlice (blk : Block) (off : Int64) (n : Nat) : List UInt8 :=
  (List.range n).map (byteAt blk off)

private theorem byteSlice_zero (blk : Block) (off : Int64) :
    byteSlice blk off 0 = [] := rfl

private theorem byteSlice_succ (blk : Block) (off : Int64) (k : Nat) :
    byteSlice blk off (k + 1) = byteSlice blk off k ++ [byteAt blk off k] := by
  simp [byteSlice, List.range_succ]

private theorem fnv1_32_append (h : BitVec 32) (xs ys : List UInt8) :
    fnv1_32 h (xs ++ ys) = fnv1_32 (fnv1_32 h xs) ys := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, fnv1_32]
    exact ih _

private theorem fnv1a_64_append (h : BitVec 64) (xs ys : List UInt8) :
    fnv1a_64 h (xs ++ ys) = fnv1a_64 (fnv1a_64 h xs) ys := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, fnv1a_64]
    exact ih _

private theorem fnv1_32_snoc (h : BitVec 32) (xs : List UInt8) (b : UInt8) :
    fnv1_32 h (xs ++ [b]) = (fnv1_32 h xs * (16777619 : BitVec 32)) ^^^ BitVec.ofNat 32 b.toNat := by
  rw [fnv1_32_append]
  simp only [fnv1_32]

private theorem fnv1a_64_snoc (h : BitVec 64) (xs : List UInt8) (b : UInt8) :
    fnv1a_64 h (xs ++ [b]) =
      let h' := fnv1a_64 h xs ^^^ BitVec.ofNat 64 b.toNat
      h' + ((h' <<< 1) + (h' <<< 4) + (h' <<< 5) + (h' <<< 7) + (h' <<< 8) + (h' <<< 40)) := by
  rw [fnv1a_64_append]
  simp only [fnv1a_64]

private theorem encodeInt_u8 (u : UInt8) :
    Mem.encodeInt .u8 u.toBitVec = [.byte u] := by
  change [MemByte.byte (UInt8.ofNat ((u.toBitVec.toNat >>> 0) % 256))] = [.byte u]
  congr 2
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp

private theorem decodeInt_u8 (u : UInt8) :
    Mem.decodeInt .u8 [.byte u] = some u.toBitVec := by
  change some (BitVec.ofNat 8 (0 ||| (u.toNat <<< 0))) = some u.toBitVec
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp

private theorem readVal_u8_at {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {off : Int64} {n k : Nat} (hb : m.blocks b = some blk)
    (hin : Mem.inBounds blk off n = true)
    (hbytes : ∀ i < n, ∃ byte, blk.bytes (off.toInt.toNat + i) = .byte byte)
    (hk : k < n) :
    Sem.readVal tags m b (Int64.ofInt (off.toInt + (k : Int))) constUCharTy =
      some (.int .u8 (byteAt blk off k).toBitVec) := by
  have hin' := inBounds_iff.mp hin
  have hsz := blk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have hoff : (Int64.ofInt (off.toInt + (k : Int))).toInt = off.toInt + (k : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  have hal : Mem.isAligned blk (Int64.ofInt (off.toInt + (k : Int))) IntKind.u8.align = true :=
    isAligned_u8 blk _ (by rw [hoff]; omega)
  have hink : Mem.inBounds blk (Int64.ofInt (off.toInt + (k : Int))) IntKind.u8.bytes = true := by
    rw [inBounds_iff, hoff]
    change 0 ≤ off.toInt + (k : Int) ∧ (off.toInt + (k : Int)).toNat + 1 ≤ blk.size
    omega
  obtain ⟨u, hu⟩ := hbytes k hk
  have hbyteAt : byteAt blk off k = u := by unfold byteAt; rw [hu]
  rw [hbyteAt]
  have hoff_nat : (Int64.ofInt (off.toInt + (k : Int))).toInt.toNat = off.toInt.toNat + k := by
    rw [hoff]; omega
  have hreadB : m.readBytes b (Int64.ofInt (off.toInt + (k : Int))) IntKind.u8.bytes = some [.byte u] := by
    unfold Mem.readBytes
    simp only [hb, bind, Option.bind, hink, guard_true]
    change some [blk.bytes ((Int64.ofInt (off.toInt + (k : Int))).toInt.toNat + 0)] = some [.byte u]
    rw [hoff_nat, Nat.add_zero, hu]
  unfold Sem.readVal
  simp only [CTy.unqual, CTy.intKind?, hb, hal, guard_true, bind, Option.bind]
  rw [hreadB]
  change (Mem.decodeInt .u8 [.byte u]).map (Val.int .u8) = some (.int .u8 u.toBitVec)
  rw [decodeInt_u8]
  rfl

private theorem write_u8_byte {m : Mem} {b : BlockId} {blk : Block} {off : Int64}
    {n i : Nat} (u : UInt8) (hb : m.blocks b = some blk) (hperm : blk.perm = .rw)
    (hin : Mem.inBounds blk off n = true) (hi : i < n) :
    ∃ m' blk',
      Sem.writeVal m b (Int64.ofInt (off.toInt + (i : Int))) (.int .u8) (.int .u8 u.toBitVec) = some m' ∧
      m'.blocks b = some blk' ∧
      blk'.size = blk.size ∧ blk'.perm = .rw ∧ blk'.baseAddr = blk.baseAddr ∧ blk'.kind = blk.kind ∧
      Mem.inBounds blk' off n = true ∧
      blk'.bytes (off.toInt.toNat + i) = .byte u ∧
      (∀ j, j ≠ off.toInt.toNat + i → blk'.bytes j = blk.bytes j) ∧
      (∀ x, x ≠ b → m'.blocks x = m.blocks x) := by
  have hin' := inBounds_iff.mp hin
  have hsz := blk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have hoff : (Int64.ofInt (off.toInt + (i : Int))).toInt = off.toInt + (i : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  have hoff_nat : (Int64.ofInt (off.toInt + (i : Int))).toInt.toNat = off.toInt.toNat + i := by
    rw [hoff]; omega
  have hal : Mem.isAligned blk (Int64.ofInt (off.toInt + (i : Int))) IntKind.u8.align = true :=
    isAligned_u8 blk _ (by rw [hoff]; omega)
  have hini : Mem.inBounds blk (Int64.ofInt (off.toInt + (i : Int))) 1 = true := by
    rw [inBounds_iff, hoff]
    omega
  have henc : Mem.encodeInt .u8 (BitVec.ofInt 8 (u.toBitVec.toNat : Int)) = [.byte u] := by
    rw [bitvec_ofInt_u8_toNat, encodeInt_u8]
  have hlen : ([MemByte.byte u]).length = 1 := rfl
  obtain ⟨m', hm'⟩ := writeBytes_eq_some hb hperm (hlen.symm ▸ hini)
  have hwr : Sem.writeVal m b (Int64.ofInt (off.toInt + (i : Int))) (.int .u8) (.int .u8 u.toBitVec) = some m' := by
    unfold Sem.writeVal
    simp only [CTy.isConst, Bool.not_false, guard_true, hb, CTy.unqual, CTy.intKind?, hal,
      valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
    change m.writeBytes b (Int64.ofInt (off.toInt + (i : Int)))
      (Mem.encodeInt .u8 (BitVec.ofInt 8 (u.toBitVec.toNat : Int))) = some m'
    rw [henc, hm']
  have hblk' := writeBytes_blocks_eq hb hm'
  refine ⟨m', _, hwr, hblk', rfl, hperm, rfl, rfl, ?_, ?_, ?_, fun _ hne => writeBytes_blocks_ne hm' hne⟩
  · simpa [Mem.inBounds] using hin
  · dsimp only
    rw [hoff_nat]
    have hlt : off.toInt.toNat + i ≤ off.toInt.toNat + i ∧
        off.toInt.toNat + i < off.toInt.toNat + i + ([MemByte.byte u]).length := by
      change off.toInt.toNat + i ≤ off.toInt.toNat + i ∧ off.toInt.toNat + i < off.toInt.toNat + i + 1
      omega
    rw [ite_eq_left hlt, Nat.sub_self]
    rfl
  · intro j hj
    dsimp only
    rw [hoff_nat]
    have hcond : ¬ (off.toInt.toNat + i ≤ j ∧ j < off.toInt.toNat + i + ([MemByte.byte u]).length) := by
      change ¬ (off.toInt.toNat + i ≤ j ∧ j < off.toInt.toNat + i + 1)
      omega
    rw [ite_eq_right hcond]

private theorem evalPtrAdd_u8 {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {off : Int64} {idx : Int} (ty : CTy) (hty : sizeofTy tags ty = 1)
    (hb : m.blocks b = some blk)
    (hlo : 0 ≤ off.toInt + idx) (hhi : off.toInt + idx ≤ (blk.size : Int)) :
    evalPtrAdd strict tags m (.ptr b off) ty idx =
      some (.ptr b (Int64.ofInt (off.toInt + idx))) := by
  unfold evalPtrAdd
  have hmax : (max 1 (sizeofTy tags ty) : Int) = 1 := by rw [hty]; decide
  have hmul : idx * 1 = idx := Int.mul_one idx
  have hcond : (decide (0 ≤ off.toInt + idx) && decide (off.toInt + idx ≤ (blk.size : Int))) = true := by
    simp [hlo, hhi]
  simp only [strict, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hb, hmax, hmul, bind,
    Option.bind, hcond, guard_true]
  rfl

/-! ## 1. `lutil_HASHInit` and `lutil_HASH64Init` -/

private theorem hashInit_body (prog : Prog) (htags : prog.tags = hashTags) (ctx : Val) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) hashTU_fn_lutil_HASHInit
      (annotateCStmt {} hashTU_fn_lutil_HASHInit.body)
      (fun m _ args => args = [ctx] ∧ TypedCell prog.tags m ctx hashUnionTy)
      (fun m _ _ rv m' _ =>
        rv = .void ∧ Hash32Offset prog.tags m' ctx ∧
        FramePreserved m m' (fun b => PtrBlock ctx = some b)) := by
  intro m os args _ _ ⟨hargs, hctx⟩
  subst args
  obtain ⟨cb, coff, cblk, rfl, hcb, hperm, hin8, hal8⟩ := hctx
  rw [htags, sizeof_hashUnion] at hin8
  rw [htags, alignof_hashUnion] at hal8
  have hin4 : Mem.inBounds cblk coff 4 = true := inBounds_8_to_4 hin8
  have hal4 : Mem.isAligned cblk coff 4 = true := isAligned_8_to_4 hal8
  dsimp only [vcStmt, hashTU_fn_lutil_HASHInit, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length, List.take, List.zip, List.zipWith, List.reverse,
    List.reverseAux, List.map]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk,
      vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
  refine ⟨by rfl, by simp, by simp, ?_⟩
  simp only [htags, CTy.decay, CTy.unqual, fieldLayout_hash, isAggTy, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_lit_mk]
  unfold vcAssignPlaceFinish assignOpToBin? vcCast Sem.ofIntCast
  have hv : BitVec.ofInt 32 (2166136261 : Int) = 0x811c9dc5#32 := by decide
  simp only [IntKind.bits, hv, vcPureCast_berUint_u32, List.not_mem_nil, false_implies,
    implies_true, true_and, int64_ofInt_add_nat_zero]
  obtain ⟨m', hm'⟩ := writeVal_int_some (ty := berUintTy) (k := .u32) (v := .int .u32 0x811c9dc5#32)
    (iv := (0x811c9dc5#32 : BitVec 32).toNat) rfl rfl hcb hperm hal4 hin4 rfl
  refine ⟨⟨cblk, hcb⟩, ⟨0x811c9dc5#32, rfl⟩, ?_⟩
  rw [hm']
  simp only [CTy.isVoid, SymState.exitBlock, SymState.exitFn, List.length, Nat.sub_self,
    List.drop, List.take, List.map, mem_freeStack_nil]
  have hrd := readVal_writeVal_same_int hashTags hcb (m' := m') hm'
  have hfr := framePreserved_writeVal_int (k := .u32) rfl rfl hm'
  exact ⟨⟨cb, coff, rfl, hrd⟩, by simpa [PtrBlock, eq_comm] using hfr⟩

private theorem hash64Init_body (prog : Prog) (htags : prog.tags = hashTags) (ctx : Val) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) hashTU_fn_lutil_HASH64Init
      (annotateCStmt {} hashTU_fn_lutil_HASH64Init.body)
      (fun m _ args => args = [ctx] ∧ TypedCell prog.tags m ctx hashUnionTy)
      (fun m _ _ rv m' _ =>
        rv = .void ∧ Hash64Offset prog.tags m' ctx ∧
        FramePreserved m m' (fun b => PtrBlock ctx = some b)) := by
  intro m os args _ _ ⟨hargs, hctx⟩
  subst args
  obtain ⟨cb, coff, cblk, rfl, hcb, hperm, hin8, hal8⟩ := hctx
  rw [htags, sizeof_hashUnion] at hin8
  rw [htags, alignof_hashUnion] at hal8
  dsimp only [vcStmt, hashTU_fn_lutil_HASH64Init, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length, List.take, List.zip, List.zipWith, List.reverse,
    List.reverseAux, List.map]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk,
      vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
  refine ⟨by rfl, by simp, by simp, ?_⟩
  simp only [htags, CTy.decay, CTy.unqual, fieldLayout_hash64, isAggTy, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_lit_mk]
  unfold vcAssignPlaceFinish assignOpToBin? vcCast Sem.ofIntCast
  have hv : BitVec.ofInt 64 (14695981039346656037 : Int) = 0xcbf29ce484222325#64 := by decide
  simp only [IntKind.bits, hv, vcPureCast_u64_u64, List.not_mem_nil, false_implies,
    implies_true, true_and, int64_ofInt_add_nat_zero]
  obtain ⟨m', hm'⟩ := writeVal_int_some (ty := ullTy) (k := .u64)
    (v := .int .u64 0xcbf29ce484222325#64) (iv := (0xcbf29ce484222325#64 : BitVec 64).toNat)
    rfl rfl hcb hperm hal8 hin8 rfl
  refine ⟨⟨cblk, hcb⟩, ⟨0xcbf29ce484222325#64, rfl⟩, ?_⟩
  rw [hm']
  simp only [CTy.isVoid, SymState.exitBlock, SymState.exitFn, List.length, Nat.sub_self,
    List.drop, List.take, List.map, mem_freeStack_nil]
  have hrd := readVal_writeVal_same_int hashTags hcb (m' := m') hm'
  have hfr := framePreserved_writeVal_int (k := .u64) rfl rfl hm'
  exact ⟨⟨cb, coff, rfl, hrd⟩, by simpa [PtrBlock, eq_comm] using hfr⟩

/-! ## 2. `lutil_HASHFinal` and `lutil_HASH64Final` -/

private theorem digest_u32_write_step {prog : Prog} {baseEnv : Env} {contracts : ContractEnv}
    {r : RegEnv} {m : Mem} {os : OSState} {db : BlockId} {doff : Int64} {dblk : Block}
    {h : BitVec 32} (idx : Nat) (hidx : idx < 4)
    (hdb : m.blocks db = some dblk) (hperm : dblk.perm = .rw)
    (hin : Mem.inBounds dblk doff 4 = true)
    (hr_d : r.lookup "digest" = some (.ptr db doff, uCharPtrTy))
    (hr_h : r.lookup "h" = some (.int .u32 h, berUintTy))
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hK : ∀ m' dblk',
      m'.blocks db = some dblk' →
      dblk'.perm = .rw →
      Mem.inBounds dblk' doff 4 = true →
      dblk'.bytes (doff.toInt.toNat + idx) = .byte (UInt8.ofNat ((h >>> (8 * idx)).toNat % 256)) →
      (∀ j, j ≠ doff.toInt.toNat + idx → dblk'.bytes j = dblk.bytes j) →
      (∀ x, x ≠ db → m'.blocks x = m.blocks x) →
      ∀ w, K { regs := r, stack := [], mem := m', os := os } [] w) :
    vcExprDiscard prog strict contracts baseEnv { regs := r, stack := [], mem := m, os := os } [] []
      (.assign .eq (.index (.var "digest") (.lit (idx : Int)))
        (if idx = 0 then
          .binary .bitAnd (.var "h") (.lit 255 .u32 .U .hex)
         else
          .binary .bitAnd (.paren (.binary .shr (.var "h") (.lit ((8 * idx : Nat) : Int))))
            (.lit 255 .u32 .U .hex))) K := by
  have hin' := inBounds_iff.mp hin
  have hlo : 0 ≤ doff.toInt + (idx : Int) := by omega
  have hhi : doff.toInt + (idx : Int) ≤ (dblk.size : Int) := by omega
  have hptr := evalPtrAdd_u8 (tags := prog.tags) (.int .u8) (sizeof_u8 _) hdb hlo hhi
  have hu := write_u8_byte (UInt8.ofNat ((h >>> (8 * idx)).toNat % 256)) hdb hperm hin hidx
  obtain ⟨m', dblk', hwr, hdb', _, hperm', _, _, hin', hbyte, hother_b, hother_m⟩ := hu
  rw [vcExprDiscard_assign_index_mk, vcExprL_index_mk, vcExprR_var_mk]
  simp only [hr_d, vcVarCont_some]
  refine ⟨by rfl, by simp, by simp, ?_⟩
  rw [vcExprR_lit_mk]
  have hidx_i32 : (BitVec.ofInt 32 (idx : Int)).toInt = (idx : Int) := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  simp only [uCharPtrTy, CTy.decay, CTy.unqual, valAsInt?, Sem.ofIntCast, IntKind.signed,
    IntKind.bits, ↓reduceIte, hidx_i32, hptr, isAggTy, Bool.false_eq_true]
  by_cases hz : idx = 0
  · subst hz
    simp only [↓reduceIte]
    rw [vcExprR_binary_mk, vcExprR_var_mk]
    simp only [hr_h, vcVarCont_some]
    refine ⟨by rfl, by simp, by simp, ?_⟩
    rw [vcExprR_lit_mk]
    unfold vcBinary Sem.ofIntCast
    simp only [CTy.decay, CTy.unqual, CTy.intKind?]
    rw [vcIntBinOp_u32_and_255]
    refine ⟨trivial, ?_⟩
    unfold vcAssignPlaceFinish assignOpToBin? vcCast
    rw [vcPureCast_u8_of_u32_and255]
    simp only [List.not_mem_nil, false_implies, implies_true, true_and]
    have hsh0 : 8 * 0 = 0 := rfl
    have hshift0 : h >>> 0 = h := by simp
    simp only [hsh0, hshift0] at hwr hbyte hother_b hK ⊢
    refine ⟨⟨dblk, hdb⟩, ⟨_, rfl⟩, ?_⟩
    rw [hwr]
    exact hK m' dblk' hdb' hperm' hin' hbyte hother_b hother_m _
  · simp only [hz, ↓reduceIte]
    rw [vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_var_mk]
    simp only [hr_h, vcVarCont_some]
    refine ⟨by rfl, by simp, by simp, ?_⟩
    rw [vcExprR_lit_mk]
    unfold vcBinary Sem.ofIntCast
    simp only [CTy.decay, CTy.unqual, CTy.intKind?]
    rw [vcIntBinOp_u32_shr h (8 * idx) (by omega)]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [vcExprR_lit_mk]
    dsimp only [CTy.decay, CTy.unqual, CTy.intKind?, Sem.ofIntCast]
    rw [vcIntBinOp_u32_and_255]
    refine ⟨trivial, ?_⟩
    unfold vcAssignPlaceFinish assignOpToBin? vcCast
    rw [vcPureCast_u8_of_u32_and255]
    simp only [List.not_mem_nil, false_implies, implies_true, true_and]
    refine ⟨⟨dblk, hdb⟩, ⟨_, rfl⟩, ?_⟩
    rw [hwr]
    exact hK m' dblk' hdb' hperm' hin' hbyte hother_b hother_m _

private theorem digest_u64_write_step {prog : Prog} {baseEnv : Env} {contracts : ContractEnv}
    {r : RegEnv} {m : Mem} {os : OSState} {db : BlockId} {doff : Int64} {dblk : Block}
    {h : BitVec 64} (idx : Nat) (hidx : idx < 8)
    (hdb : m.blocks db = some dblk) (hperm : dblk.perm = .rw)
    (hin : Mem.inBounds dblk doff 8 = true)
    (hr_d : r.lookup "digest" = some (.ptr db doff, uCharPtrTy))
    (hr_h : r.lookup "h" = some (.int .u64 h, ullTy))
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hK : ∀ m' dblk',
      m'.blocks db = some dblk' →
      dblk'.perm = .rw →
      Mem.inBounds dblk' doff 8 = true →
      dblk'.bytes (doff.toInt.toNat + idx) = .byte (UInt8.ofNat ((h >>> (8 * idx)).toNat % 256)) →
      (∀ j, j ≠ doff.toInt.toNat + idx → dblk'.bytes j = dblk.bytes j) →
      (∀ x, x ≠ db → m'.blocks x = m.blocks x) →
      ∀ w, K { regs := r, stack := [], mem := m', os := os } [] w) :
    vcExprDiscard prog strict contracts baseEnv { regs := r, stack := [], mem := m, os := os } [] []
      (.assign .eq (.index (.var "digest") (.lit (idx : Int)))
        (if idx = 0 then
          .binary .bitAnd (.var "h") (.lit 255 .u32 .U .hex)
         else
          .binary .bitAnd (.paren (.binary .shr (.var "h") (.lit ((8 * idx : Nat) : Int))))
            (.lit 255 .u32 .U .hex))) K := by
  have hin' := inBounds_iff.mp hin
  have hlo : 0 ≤ doff.toInt + (idx : Int) := by omega
  have hhi : doff.toInt + (idx : Int) ≤ (dblk.size : Int) := by omega
  have hptr := evalPtrAdd_u8 (tags := prog.tags) (.int .u8) (sizeof_u8 _) hdb hlo hhi
  have hu := write_u8_byte (UInt8.ofNat ((h >>> (8 * idx)).toNat % 256)) hdb hperm hin hidx
  obtain ⟨m', dblk', hwr, hdb', _, hperm', _, _, hin', hbyte, hother_b, hother_m⟩ := hu
  rw [vcExprDiscard_assign_index_mk, vcExprL_index_mk, vcExprR_var_mk]
  simp only [hr_d, vcVarCont_some]
  refine ⟨by rfl, by simp, by simp, ?_⟩
  rw [vcExprR_lit_mk]
  have hidx_i32 : (BitVec.ofInt 32 (idx : Int)).toInt = (idx : Int) := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  simp only [uCharPtrTy, CTy.decay, CTy.unqual, valAsInt?, Sem.ofIntCast, IntKind.signed,
    IntKind.bits, ↓reduceIte, hidx_i32, hptr, isAggTy, Bool.false_eq_true]
  by_cases hz : idx = 0
  · subst hz
    simp only [↓reduceIte]
    rw [vcExprR_binary_mk, vcExprR_var_mk]
    simp only [hr_h, vcVarCont_some]
    refine ⟨by rfl, by simp, by simp, ?_⟩
    rw [vcExprR_lit_mk]
    unfold vcBinary Sem.ofIntCast
    simp only [CTy.decay, CTy.unqual, CTy.intKind?]
    rw [vcIntBinOp_u64_and_255]
    refine ⟨trivial, ?_⟩
    unfold vcAssignPlaceFinish assignOpToBin? vcCast
    rw [vcPureCast_u8_of_u64_and255]
    simp only [List.not_mem_nil, false_implies, implies_true, true_and]
    have hsh0 : 8 * 0 = 0 := rfl
    have hshift0 : h >>> 0 = h := by simp
    simp only [hsh0, hshift0] at hwr hbyte hother_b hK ⊢
    refine ⟨⟨dblk, hdb⟩, ⟨_, rfl⟩, ?_⟩
    rw [hwr]
    exact hK m' dblk' hdb' hperm' hin' hbyte hother_b hother_m _
  · simp only [hz, ↓reduceIte]
    rw [vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_var_mk]
    simp only [hr_h, vcVarCont_some]
    refine ⟨by rfl, by simp, by simp, ?_⟩
    rw [vcExprR_lit_mk]
    unfold vcBinary Sem.ofIntCast
    simp only [CTy.decay, CTy.unqual, CTy.intKind?]
    rw [vcIntBinOp_u64_shr h (8 * idx) (by omega)]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [vcExprR_lit_mk]
    dsimp only [CTy.decay, CTy.unqual, CTy.intKind?, Sem.ofIntCast]
    rw [vcIntBinOp_u64_and_255]
    refine ⟨trivial, ?_⟩
    unfold vcAssignPlaceFinish assignOpToBin? vcCast
    rw [vcPureCast_u8_of_u64_and255]
    simp only [List.not_mem_nil, false_implies, implies_true, true_and]
    refine ⟨⟨dblk, hdb⟩, ⟨_, rfl⟩, ?_⟩
    rw [hwr]
    exact hK m' dblk' hdb' hperm' hin' hbyte hother_b hother_m _

private theorem hashFinal_body (prog : Prog) (htags : prog.tags = hashTags) (digest ctx : Val) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) hashTU_fn_lutil_HASHFinal
      (annotateCStmt {} hashTU_fn_lutil_HASHFinal.body)
      (fun m _ args => args = [digest, ctx] ∧ Writable m digest 4 ∧ Hash32Init prog.tags m ctx)
      (fun m _ _ rv m' _ =>
        rv = .void ∧ Hash32Digest prog.tags m m' digest ctx ∧
        FramePreserved m m' (fun b => PtrBlock digest = some b)) := by
  intro m os args _ _ ⟨hargs, hdig, hinit⟩
  subst args
  obtain ⟨db, doff, dblk, rfl, hdb, hdperm, hdin⟩ := hdig
  obtain ⟨h, cb, coff, rfl, hread⟩ := hinit
  have hread_ber : Sem.readVal hashTags m cb coff berUintTy = some (.int .u32 h) := by
    simpa [htags, Sem.readVal, berUintTy, CTy.unqual] using hread
  dsimp only [vcStmt, hashTU_fn_lutil_HASHFinal, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length, List.take, List.zip, List.zipWith, List.reverse,
    List.reverseAux, List.map, AnnConfig.stkVars]
  simp only [List.contains, List.elem, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  rw [vcExprR_arrow_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
  refine ⟨by rfl, by simp, by simp, ?_⟩
  simp only [htags, CTy.decay, CTy.unqual, fieldLayout_hash, int64_ofInt_add_nat_zero]
  unfold vcReadHeapPlace
  simp only [htags, berUintTy, CTy.unqual, isNonAggRvalTy, List.not_mem_nil,
    false_implies, implies_true, true_and, hread_ber]
  refine ⟨readVal_block_some hread, ?_⟩
  unfold vcCast
  simp only [CTy.stripConst]
  rw [vcPureCast_berUint_u32]
  simp only [vcBindVal, ValScalarTyped]
  refine ⟨by simp [sizeofTy, IntKind.bytes, IntKind.bits, ptrDiffLimit_val],
    Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _), rfl, ⟨h, rfl⟩, ?_⟩
  intro bv hEq; subst bv
  rw [vcDeclList_nil_mk]; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  apply digest_u32_write_step 0 (by decide) hdb hdperm hdin rfl rfl
  intro m1 d1 hd1 hp1 hin1 hb0 ho0 hm1 _; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  apply digest_u32_write_step 1 (by decide) hd1 hp1 hin1 rfl rfl
  intro m2 d2 hd2 hp2 hin2 hb1 ho1 hm2 _; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  apply digest_u32_write_step 2 (by decide) hd2 hp2 hin2 rfl rfl
  intro m3 d3 hd3 hp3 hin3 hb2 ho2 hm3 _; dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  apply digest_u32_write_step 3 (by decide) hd3 hp3 hin3 rfl rfl
  intro m4 d4 hd4 hp4 hin4 hb3 ho3 hm4 _
  simp only [CTy.isVoid, SymState.exitBlock, SymState.exitFn, List.length, Nat.sub_self,
    List.drop, List.take, List.map, mem_freeStack_nil]
  refine ⟨?_, by simpa [PtrBlock, eq_comm] using framePreserved_of_blocks_ne fun x hx =>
    (hm4 x hx).trans ((hm3 x hx).trans ((hm2 x hx).trans (hm1 x hx)))⟩
  intro h' ⟨cb', coff', hptr, hread'⟩
  cases hptr
  have heq : h' = h := by
    have := hread'.symm.trans hread
    cases this; rfl
  subst heq
  refine ⟨db, doff, d4, rfl, hd4, hin4, fun i hi => ?_⟩
  match i with
  | 0 => rw [ho3 _ (by omega), ho2 _ (by omega), ho1 _ (by omega), hb0]
  | 1 => rw [ho3 _ (by omega), ho2 _ (by omega), hb1]
  | 2 => rw [ho3 _ (by omega), hb2]
  | 3 => exact hb3

private theorem hash64Final_body (prog : Prog) (htags : prog.tags = hashTags) (digest ctx : Val) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) hashTU_fn_lutil_HASH64Final
      (annotateCStmt {} hashTU_fn_lutil_HASH64Final.body)
      (fun m _ args => args = [digest, ctx] ∧ Writable m digest 8 ∧ Hash64Init prog.tags m ctx)
      (fun m _ _ rv m' _ =>
        rv = .void ∧ Hash64Digest prog.tags m m' digest ctx ∧
        FramePreserved m m' (fun b => PtrBlock digest = some b)) := by
  intro m os args _ _ ⟨hargs, hdig, hinit⟩
  subst args
  obtain ⟨db, doff, dblk, rfl, hdb, hdperm, hdin⟩ := hdig
  obtain ⟨h, cb, coff, rfl, hread⟩ := hinit
  have hread' : Sem.readVal hashTags m cb coff ullTy = some (.int .u64 h) := by
    simpa [htags, Sem.readVal, ullTy, CTy.unqual] using hread
  dsimp only [vcStmt, hashTU_fn_lutil_HASH64Final, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length, List.take, List.zip, List.zipWith, List.reverse,
    List.reverseAux, List.map, AnnConfig.stkVars]
  simp only [List.contains, List.elem, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  rw [vcExprR_arrow_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
  refine ⟨by rfl, by simp, by simp, ?_⟩
  simp only [htags, CTy.decay, CTy.unqual, fieldLayout_hash64, int64_ofInt_add_nat_zero]
  unfold vcReadHeapPlace
  simp only [htags, ullTy, CTy.unqual, isNonAggRvalTy, List.not_mem_nil,
    false_implies, implies_true, true_and, hread']
  refine ⟨readVal_block_some hread, ?_⟩
  unfold vcCast
  simp only [CTy.stripConst]
  rw [vcPureCast_u64_u64]
  simp only [vcBindVal, ValScalarTyped]
  refine ⟨by simp [sizeofTy, IntKind.bytes, IntKind.bits, ptrDiffLimit_val],
    Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _), rfl, ⟨h, rfl⟩, ?_⟩
  intro bv hEq; subst bv
  rw [vcDeclList_nil_mk]; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  apply digest_u64_write_step 0 (by decide) hdb hdperm hdin rfl rfl
  intro m1 d1 hd1 hp1 hin1 hb0 ho0 hm1 _; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  apply digest_u64_write_step 1 (by decide) hd1 hp1 hin1 rfl rfl
  intro m2 d2 hd2 hp2 hin2 hb1 ho1 hm2 _; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  apply digest_u64_write_step 2 (by decide) hd2 hp2 hin2 rfl rfl
  intro m3 d3 hd3 hp3 hin3 hb2 ho2 hm3 _; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  apply digest_u64_write_step 3 (by decide) hd3 hp3 hin3 rfl rfl
  intro m4 d4 hd4 hp4 hin4 hb3 ho3 hm4 _; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  apply digest_u64_write_step 4 (by decide) hd4 hp4 hin4 rfl rfl
  intro m5 d5 hd5 hp5 hin5 hb4 ho4 hm5 _; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  apply digest_u64_write_step 5 (by decide) hd5 hp5 hin5 rfl rfl
  intro m6 d6 hd6 hp6 hin6 hb5 ho5 hm6 _; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  apply digest_u64_write_step 6 (by decide) hd6 hp6 hin6 rfl rfl
  intro m7 d7 hd7 hp7 hin7 hb6 ho6 hm7 _; dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  apply digest_u64_write_step 7 (by decide) hd7 hp7 hin7 rfl rfl
  intro m8 d8 hd8 hp8 hin8 hb7 ho7 hm8 _
  simp only [CTy.isVoid, SymState.exitBlock, SymState.exitFn, List.length, Nat.sub_self,
    List.drop, List.take, List.map, mem_freeStack_nil]
  refine ⟨?_, by simpa [PtrBlock, eq_comm] using framePreserved_of_blocks_ne fun x hx =>
    (hm8 x hx).trans ((hm7 x hx).trans ((hm6 x hx).trans ((hm5 x hx).trans
      ((hm4 x hx).trans ((hm3 x hx).trans ((hm2 x hx).trans (hm1 x hx)))))))⟩
  intro h' ⟨cb', coff', hptr, hread2⟩
  cases hptr
  have heq : h' = h := by
    have := hread2.symm.trans hread
    cases this; rfl
  subst heq
  refine ⟨db, doff, d8, rfl, hd8, hin8, fun i hi => ?_⟩
  match i with
  | 0 => rw [ho7 _ (by omega), ho6 _ (by omega), ho5 _ (by omega), ho4 _ (by omega),
             ho3 _ (by omega), ho2 _ (by omega), ho1 _ (by omega), hb0]
  | 1 => rw [ho7 _ (by omega), ho6 _ (by omega), ho5 _ (by omega), ho4 _ (by omega),
             ho3 _ (by omega), ho2 _ (by omega), hb1]
  | 2 => rw [ho7 _ (by omega), ho6 _ (by omega), ho5 _ (by omega), ho4 _ (by omega),
             ho3 _ (by omega), hb2]
  | 3 => rw [ho7 _ (by omega), ho6 _ (by omega), ho5 _ (by omega), ho4 _ (by omega), hb3]
  | 4 => rw [ho7 _ (by omega), ho6 _ (by omega), ho5 _ (by omega), hb4]
  | 5 => rw [ho7 _ (by omega), ho6 _ (by omega), hb5]
  | 6 => rw [ho7 _ (by omega), hb6]
  | 7 => exact hb7

/-! ## 3. `lutil_HASHUpdate` (32-bit FNV-1 loop) -/

private def hash32Meas (s : SymState) : Nat :=
  match s.regs.lookup "p", s.regs.lookup "e" with
  | some (.ptr _ o, _), some (.ptr _ e, _) => (e.toInt - o.toInt).toNat
  | _, _ => 0

private def hash32Regs (cb : BlockId) (coff : Int64) (bb : BlockId) (boff : Int64)
    (N : BitVec 64) (k : Nat) (h : BitVec 32) : RegEnv :=
  [("h", .int .u32 h, berUintTy),
   ("e", .ptr bb (Int64.ofInt (boff.toInt + (N.toNat : Int))), constUCharPtrTy),
   ("p", .ptr bb (Int64.ofInt (boff.toInt + (k : Int))), constUCharPtrTy),
   ("len", .int .u64 N, berLenTy),
   ("buf", .ptr bb boff, constUCharPtrTy),
   ("ctx", .ptr cb coff, hashCtxPtrTy)]

private theorem hash32Meas_eq (cb : BlockId) (coff : Int64) (bb : BlockId) (boff : Int64)
    (N : BitVec 64) (k : Nat) (h : BitVec 32) (m : Mem) (os : OSState) :
    hash32Meas { regs := hash32Regs cb coff bb boff N k h, stack := [], mem := m, os := os } =
      ((Int64.ofInt (boff.toInt + (N.toNat : Int))).toInt -
        (Int64.ofInt (boff.toInt + (k : Int))).toInt).toNat := rfl

private def hash32Inv (s0 : SymState) (c : Nat) (s1 : SymState) : Prop :=
  c = hash32Meas s1 ∧ s1.stack = [] ∧ s1.mem = s0.mem ∧ s1.os = s0.os ∧
  ∃ (cb : BlockId) (coff : Int64) (cblk : Block) (bb : BlockId) (boff : Int64) (bblk : Block)
    (N : BitVec 64) (h0 : BitVec 32) (k : Nat),
    s0.regs = hash32Regs cb coff bb boff N 0 h0 ∧
    s1.regs = hash32Regs cb coff bb boff N k (fnv1_32 h0 (byteSlice bblk boff k)) ∧
    s0.mem.blocks cb = some cblk ∧ cblk.perm = .rw ∧
    Mem.inBounds cblk coff 4 = true ∧ Mem.isAligned cblk coff 4 = true ∧
    Sem.readVal hashTags s0.mem cb coff (.int .u32) = some (.int .u32 h0) ∧
    s0.mem.blocks bb = some bblk ∧ Mem.inBounds bblk boff N.toNat = true ∧
    (∀ i < N.toNat, ∃ byte, bblk.bytes (boff.toInt.toNat + i) = .byte byte) ∧
    k ≤ N.toNat

private def hash32Cfg : AnnConfig where
  loops := fun _ => some ⟨hash32Inv, hash32Meas⟩

private theorem ptr_inc_binary {tags : TypeEnv} {m : Mem} {bb : BlockId} {boff : Int64}
    {bblk : Block} {k : Nat} (hbb : m.blocks bb = some bblk)
    (hin : Mem.inBounds bblk boff (k + 1) = true) :
    applyBinary strict tags m .add
      (.ptr bb (Int64.ofInt (boff.toInt + (k : Int)))) constUCharPtrTy
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) =
      some (.ptr bb (Int64.ofInt (boff.toInt + ((k + 1 : Nat) : Int))), constUCharPtrTy) := by
  have hin' := inBounds_iff.mp hin
  have hsz := bblk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have hoffk : (Int64.ofInt (boff.toInt + (k : Int))).toInt = boff.toInt + (k : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  have h1 : (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 := by decide
  have hincPtr : evalPtrAdd strict tags m
      (.ptr bb (Int64.ofInt (boff.toInt + (k : Int)))) constUCharTy 1 =
      some (.ptr bb (Int64.ofInt (boff.toInt + ((k + 1 : Nat) : Int)))) := by
    have hp := evalPtrAdd_u8 (tags := tags) constUCharTy (sizeof_constU8 _) hbb
      (off := Int64.ofInt (boff.toInt + (k : Int))) (idx := 1) (by rw [hoffk]; omega) (by rw [hoffk]; omega)
    have hadd : boff.toInt + (k : Int) + 1 = boff.toInt + ((k + 1 : Nat) : Int) := by omega
    rw [hoffk, hadd] at hp
    exact hp
  unfold applyBinary valAsInt?
  simp only [constUCharPtrTy, CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte, IntKind.signed, h1,
    hincPtr, Option.map_some]

private theorem hash32_loop_step (prog : Prog) (htags : prog.tags = hashTags)
    (baseEnv : Env) (m : Mem) (os : OSState) (cb : BlockId) (coff : Int64)
    (bb : BlockId) (boff : Int64) (bblk : Block) (N : BitVec 64)
    (h : BitVec 32) (k : Nat)
    (hbb : m.blocks bb = some bblk) (hin : Mem.inBounds bblk boff N.toNat = true)
    (hbytes : ∀ i < N.toNat, ∃ byte, bblk.bytes (boff.toInt.toNat + i) = .byte byte)
    (hk : k < N.toNat)
    {kCont : ContPost}
    (hNext : kCont.normal
      { regs := hash32Regs cb coff bb boff N (k + 1)
          ((h * (16777619 : BitVec 32)) ^^^ BitVec.ofNat 32 (byteAt bblk boff k).toNat)
        stack := [], mem := m, os := os }) :
    vcStmtGen true prog strict (SpecEnv.empty prog strict Libc.ExtStep).toContracts baseEnv .void kCont
      { regs := hash32Regs cb coff bb boff N k h, stack := [], mem := m, os := os }
      (.block [
        .expr (.assign .mulEq (.var "h") (.lit 16777619 .i32 .none .dec (some "HASH_PRIME"))),
        .expr (.assign .xorEq (.var "h") (.deref (.incDec .postInc (.var "p"))))]) := by
  have hread := readVal_u8_at (tags := hashTags) hbb hin hbytes hk
  have hin_k1 : Mem.inBounds bblk boff (k + 1) = true := by
    rw [inBounds_iff] at hin ⊢; omega
  have hincBin := ptr_inc_binary (tags := hashTags) hbb hin_k1
  -- Step 1: `h *= HASH_PRIME`
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk,
      vcExprDiscard_assign_var_mk]
  simp only [hash32Regs, RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcDiscardAssignVarCont]
  rw [vcExprR_lit_mk]
  refine ⟨by simp, rfl, ?_⟩
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcDiscardAssignStepCont_some,
    assignOpToBin?, true_and]
  refine ⟨by simp, ?_⟩
  unfold vcBinary Sem.ofIntCast
  simp only [berUintTy, CTy.unqual, CTy.intKind?]
  rw [vcIntBinOp_u32_mul_prime]
  refine ⟨trivial, ?_⟩
  unfold vcCast
  rw [vcPureCast_berUint_u32]
  simp only [vcBindVal, ValScalarTyped, RegEnv.set, beq_self_eq_true, ↓reduceIte]
  refine ⟨⟨_, rfl⟩, ?_⟩
  intro _ hEq; subst hEq
  -- Step 2: `h ^= *p++`
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcDiscardAssignVarCont]
  rw [vcExprR_deref_mk, vcExprR_incDec_var_mk]
  have hhp : ("h" == "p") = false := by decide
  have hep : ("e" == "p") = false := by decide
  simp only [RegEnv.lookup, hhp, hep, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, vcIncDecVarCont_some]
  refine ⟨by simp, by simp, rfl, ?_⟩
  unfold vcBinary
  rw [htags]
  change match applyBinary strict hashTags m .add
      (.ptr bb (Int64.ofInt (boff.toInt + (k : Int)))) constUCharPtrTy
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) with
    | some (rv, rt) => _ | none => False
  rw [hincBin]
  dsimp only
  unfold vcCast
  rw [vcPureCast_ptr_ptr]
  simp only [vcBindVal, ValScalarTyped, RegEnv.set, hhp, hep, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
  refine ⟨Or.inr ⟨bb, _, rfl⟩, ?_⟩
  intro _ hEq; subst hEq
  simp only [constUCharPtrTy, CTy.unqual]
  unfold vcReadDerefPlace
  simp only [htags, constUCharTy, CTy.unqual, isNonAggRvalTy, List.not_mem_nil,
    false_implies, implies_true, true_and, hread]
  refine ⟨⟨bblk, hbb⟩, by decide, rfl, ?_⟩
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcDiscardAssignStepCont_some,
    assignOpToBin?, true_and]
  refine ⟨by simp, ?_⟩
  unfold vcBinary
  simp only [CTy.decay, CTy.unqual, CTy.intKind?]
  rw [vcIntBinOp_u32_xor_u8]
  refine ⟨trivial, ?_⟩
  unfold vcCast
  rw [vcPureCast_berUint_u32]
  simp only [vcBindVal, ValScalarTyped, RegEnv.set, beq_self_eq_true, ↓reduceIte]
  refine ⟨⟨_, rfl⟩, ?_⟩
  intro _ hEq; subst hEq
  simp only [SymState.exitBlock, List.length, Nat.sub_self, List.drop, List.take, List.map,
    mem_freeStack_nil]
  exact hNext

private theorem hashUpdate_body (prog : Prog) (htags : prog.tags = hashTags)
    (ctx buf : Val) (N : BitVec 64) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) hashTU_fn_lutil_HASHUpdate
      (annotateCStmt hash32Cfg hashTU_fn_lutil_HASHUpdate.body)
      (fun m _ args => args = [ctx, buf, .int .u64 N] ∧
        TypedCell prog.tags m ctx hashUnionTy ∧ Hash32Init prog.tags m ctx ∧ Readable m buf N.toNat)
      (fun m _ _ rv m' _ =>
        rv = .void ∧ Hash32Updated prog.tags m m' ctx buf (UInt64.ofBitVec N) ∧
        FramePreserved m m' (fun b => PtrBlock ctx = some b)) := by
  intro m os args _ _ ⟨hargs, hctx, hinit, hbuf⟩
  subst args
  obtain ⟨cb, coff, cblk, rfl, hcb, hcperm, hcin8, hcal8⟩ := hctx
  rw [htags, sizeof_hashUnion] at hcin8
  rw [htags, alignof_hashUnion] at hcal8
  have hcin4 : Mem.inBounds cblk coff 4 = true := inBounds_8_to_4 hcin8
  have hcal4 : Mem.isAligned cblk coff 4 = true := isAligned_8_to_4 hcal8
  obtain ⟨h0, cb', coff', hptr, hread0⟩ := hinit
  cases hptr
  have hread0' : Sem.readVal hashTags m cb coff (.int .u32) = some (.int .u32 h0) := by
    simpa [htags] using hread0
  have hread0_ber : Sem.readVal hashTags m cb coff berUintTy = some (.int .u32 h0) := by
    simpa [Sem.readVal, berUintTy, CTy.unqual] using hread0'
  obtain ⟨bb, boff, bblk, rfl, hbb, hbin, hbbytes⟩ := hbuf
  have hbin' := inBounds_iff.mp hbin
  have hsz := bblk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have hptrEnd := evalPtrAdd_u8 (tags := hashTags) (.const_ (.int .u8)) (sizeof_constU8 _) hbb
    (off := boff) (idx := ((@BitVec.toNat IntKind.u64.bits N : Nat) : Int))
    (by change 0 ≤ boff.toInt + (N.toNat : Int); omega)
    (by change boff.toInt + (N.toNat : Int) ≤ (bblk.size : Int); omega)
  dsimp only [vcStmt, hashTU_fn_lutil_HASHUpdate, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    hash32Cfg, fnEntryState, fnEntryPost, List.length, List.take, List.zip, List.zipWith, List.reverse,
    List.reverseAux, List.map, AnnConfig.stkVars]
  simp only [List.contains, List.elem, Bool.false_eq_true, ↓reduceIte]
  -- Declarations: `p`, `e`, `h`
  rw [vcStmtGen_block_cons_mk,
      vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk]
  refine ⟨by simp [sizeofTy, ptrDiffLimit_val],
    Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _), rfl, ?_⟩
  rw [vcDeclList_nil_mk]; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk]
  refine ⟨by simp [sizeofTy, ptrDiffLimit_val],
    Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _), rfl, ?_⟩
  rw [vcDeclList_nil_mk]; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk]
  refine ⟨by simp [sizeofTy, IntKind.bytes, IntKind.bits, ptrDiffLimit_val],
    Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _), rfl, ?_⟩
  rw [vcDeclList_nil_mk]; dsimp only
  have hhp : ("h" == "p") = false := by decide
  have hep : ("e" == "p") = false := by decide
  have hhe : ("h" == "e") = false := by decide
  have hhb : ("h" == "buf") = false := by decide
  have heb : ("e" == "buf") = false := by decide
  have hpb : ("p" == "buf") = false := by decide
  have hlb : ("len" == "buf") = false := by decide
  have hhl : ("h" == "len") = false := by decide
  have hel : ("e" == "len") = false := by decide
  have hpl : ("p" == "len") = false := by decide
  have hhc : ("h" == "ctx") = false := by decide
  have hec : ("e" == "ctx") = false := by decide
  have hpc : ("p" == "ctx") = false := by decide
  have hlc : ("len" == "ctx") = false := by decide
  have hbc : ("buf" == "ctx") = false := by decide
  -- `p = buf;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [RegEnv.lookup, hhp, hep, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, vcDiscardAssignVarCont]
  rw [vcExprR_var_mk]
  simp only [RegEnv.lookup, hhb, heb, hpb, hlb, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
  refine ⟨by rfl, by simp, by simp, by simp, rfl, ?_⟩
  simp only [hhp, hep, Bool.false_eq_true, ↓reduceIte,
    vcDiscardAssignStepCont_some, assignOpToBin?, true_and]
  unfold vcCast
  rw [vcPureCast_ptr_ptr]
  simp only [vcBindVal, ValScalarTyped, RegEnv.set, hhp, hep, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
  refine ⟨Or.inr ⟨bb, boff, rfl⟩, ?_⟩
  intro offP hEq; subst offP
  -- `e = &buf[len];`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [RegEnv.lookup, hhe, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, vcDiscardAssignVarCont]
  rw [vcExprR_addrOf_mk, vcExprL_index_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, hhb, heb, hpb, hlb, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
  refine ⟨by rfl, by simp, by simp, ?_⟩
  rw [vcExprR_var_mk]
  simp only [RegEnv.lookup, hhl, hel, hpl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
  refine ⟨by rfl, by simp, by simp, ?_⟩
  simp only [htags, CTy.decay, CTy.unqual, valAsInt?, IntKind.signed,
    Bool.false_eq_true, ↓reduceIte]
  rw [hptrEnd]
  dsimp only
  refine ⟨by simp, rfl, ?_⟩
  simp only [hhe, Bool.false_eq_true, ↓reduceIte,
    vcDiscardAssignStepCont_some, assignOpToBin?, true_and]
  unfold vcCast
  rw [vcPureCast_ptr_ptr]
  simp only [vcBindVal, ValScalarTyped, RegEnv.set, hhe, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
  refine ⟨Or.inr ⟨bb, _, rfl⟩, ?_⟩
  intro offE hEq; subst offE
  -- `h = ctx->hash;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcDiscardAssignVarCont]
  rw [vcExprR_arrow_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, hhc, hec, hpc, hlc, hbc, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
  refine ⟨by rfl, by simp, by simp, ?_⟩
  simp only [htags, CTy.decay, CTy.unqual, fieldLayout_hash, int64_ofInt_add_nat_zero]
  unfold vcReadHeapPlace
  simp only [htags, berUintTy, CTy.unqual, isNonAggRvalTy, List.not_mem_nil,
    false_implies, implies_true, true_and, hread0_ber]
  refine ⟨⟨cblk, hcb⟩, by simp, rfl, ?_⟩
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcDiscardAssignStepCont_some,
    assignOpToBin?, true_and]
  unfold vcCast
  rw [vcPureCast_berUint_u32]
  simp only [vcBindVal, ValScalarTyped, RegEnv.set, beq_self_eq_true, ↓reduceIte]
  refine ⟨⟨h0, rfl⟩, ?_⟩
  intro bvH hEq; subst bvH
  -- `while (p < e) { ... }; ctx->hash = h;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_whileLoop_mk]
  refine ⟨?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, cb, coff, cblk, bb, boff, bblk, N, h0, 0, ?_, ?_, hcb, hcperm,
      hcin4, hcal4, hread0', hbb, hbin, hbbytes, Nat.zero_le _⟩
    · simp only [hash32Regs, int64_ofInt_add_nat_zero]; rfl
    · simp only [hash32Regs, int64_ofInt_add_nat_zero, byteSlice_zero, fnv1_32]; rfl
  · intro n s1 hinv
    obtain ⟨rfl, hstk, hmem, hos, cb1, coff1, cblk1, bb1, boff1, bblk1, N1, h01, k,
      hs0r, hs1r, hcb1, hcperm1, hcin41, hcal41, hread01, hbb1, hbin1, hbbytes1, hkN⟩ := hinv
    cases s1 with | mk regs1 stk1 mem1 os1 =>
    dsimp only at hstk hmem hos hs1r hcb1 hbb1
    subst stk1; subst mem1; subst os1; subst hs1r
    have hbin1' := inBounds_iff.mp hbin1
    have hsz1 := bblk1.sizeLt
    rw [ptrDiffLimit_val] at hsz1
    have hoffk : (Int64.ofInt (boff1.toInt + (k : Int))).toInt = boff1.toInt + (k : Int) :=
      int64_ofInt_toInt (by omega) (by omega)
    have hoffN : (Int64.ofInt (boff1.toInt + (N1.toNat : Int))).toInt = boff1.toInt + (N1.toNat : Int) :=
      int64_ofInt_toInt (by omega) (by omega)
    rw [vcExprR_binary_mk, vcExprR_var_mk]
    simp only [hash32Regs, RegEnv.lookup, hhp, hep, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
    refine ⟨by rfl, by simp, by simp, ?_⟩
    rw [vcExprR_var_mk]
    simp only [RegEnv.lookup, hhe, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
    refine ⟨by rfl, by simp, by simp, ?_⟩
    unfold vcBinary
    have hcmp : applyBinary strict prog.tags m .lt
        (.ptr bb1 (Int64.ofInt (boff1.toInt + (k : Int)))) constUCharPtrTy
        (.ptr bb1 (Int64.ofInt (boff1.toInt + (N1.toNat : Int)))) constUCharPtrTy =
        some (.int .i32 (if decide (boff1.toInt + (k : Int) < boff1.toInt + (N1.toNat : Int)) then 1 else 0), .int .i32) := by
      unfold applyBinary evalPtrCmp cmpOrd
      have hcond : (decide (0 ≤ boff1.toInt + (k : Int)) && decide (boff1.toInt + (k : Int) ≤ (bblk1.size : Int)) &&
          decide (0 ≤ boff1.toInt + (N1.toNat : Int)) && decide (boff1.toInt + (N1.toNat : Int) ≤ (bblk1.size : Int))) = true := by
        simp [show 0 ≤ boff1.toInt + (k : Int) by omega,
          show boff1.toInt + (k : Int) ≤ (bblk1.size : Int) by omega,
          show 0 ≤ boff1.toInt + (N1.toNat : Int) by omega,
          show boff1.toInt + (N1.toNat : Int) ≤ (bblk1.size : Int) by omega]
      simp only [constUCharPtrTy, CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte, beq_self_eq_true,
        guard_true, hbb1, hoffk, hoffN, hcond, bind, Option.bind, pure, Pure.pure, Option.map_some]
    change match applyBinary strict prog.tags m .lt
        (.ptr bb1 (Int64.ofInt (boff1.toInt + (k : Int)))) constUCharPtrTy
        (.ptr bb1 (Int64.ofInt (boff1.toInt + (N1.toNat : Int)))) constUCharPtrTy with
      | some (rv, rt) => _ | none => False
    rw [hcmp]
    dsimp only
    unfold vcBranch
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have hk_lt : k < N1.toNat := by
        by_cases hc : k < N1.toNat
        · exact hc
        · exfalso; apply hlt; simp only [decide_eq_true_eq]; rw [ite_eq_right (by omega)]
      have hoffk1 : (Int64.ofInt (boff1.toInt + ((k + 1 : Nat) : Int))).toInt =
          boff1.toInt + ((k + 1 : Nat) : Int) :=
        int64_ofInt_toInt (by omega) (by omega)
      apply hash32_loop_step prog htags _ m os cb1 coff1 bb1 boff1 bblk1 N1
        (fnv1_32 h01 (byteSlice bblk1 boff1 k)) k hbb1 hbin1 hbbytes1 hk_lt
      have hfnv : (fnv1_32 h01 (byteSlice bblk1 boff1 k) * (16777619 : BitVec 32)) ^^^
          BitVec.ofNat 32 (byteAt bblk1 boff1 k).toNat =
          fnv1_32 h01 (byteSlice bblk1 boff1 (k + 1)) := by
        rw [byteSlice_succ, fnv1_32_snoc]
      rw [hfnv]
      refine ⟨?_, rfl, rfl, rfl, rfl, cb1, coff1, cblk1, bb1, boff1, bblk1, N1, h01, k + 1,
        hs0r, rfl, hcb1, hcperm1, hcin41, hcal41, hread01, hbb1, hbin1, hbbytes1, hk_lt⟩
      change _ < hash32Meas { regs := hash32Regs cb1 coff1 bb1 boff1 N1 k _, stack := [], mem := m, os := os }
      rw [hash32Meas_eq, hash32Meas_eq, hoffN, hoffk, hoffk1]
      omega
    · have hk_eq : k = N1.toNat := by
        by_cases hc : k < N1.toNat
        · exfalso; apply hge; simp only [decide_eq_true_eq]; rw [ite_eq_left (by omega)]; decide
        · omega
      have hparams : cb = cb1 ∧ coff = coff1 ∧ bb = bb1 ∧ boff = boff1 ∧ N = N1 ∧ h0 = h01 := by
        simp only [hash32Regs, List.cons.injEq, Prod.mk.injEq, Val.ptr.injEq, true_and, and_true] at hs0r
        obtain ⟨hh, _, _, hN, ⟨hbbE, hboE⟩, hcbE, hcoE⟩ := hs0r
        cases hh; cases hN
        exact ⟨hcbE, hcoE, hbbE, hboE, rfl, rfl⟩
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hparams
      have hbb_eq : bblk = bblk1 := Option.some.inj (hbb.symm.trans hbb1)
      subst bblk1
      subst hk_eq
      rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_arrow_mk,
          vcExprL_arrow_mk, vcExprR_var_mk]
      simp only [RegEnv.lookup, hhc, hec, hpc, hlc, hbc, Bool.false_eq_true,
        beq_self_eq_true, ↓reduceIte, vcVarCont_some]
      refine ⟨by rfl, by simp, by simp, ?_⟩
      simp only [htags, CTy.decay, CTy.unqual, fieldLayout_hash, isAggTy, Bool.false_eq_true, ↓reduceIte]
      rw [vcExprR_var_mk]
      simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
      refine ⟨by rfl, by simp, by simp, ?_⟩
      unfold vcAssignPlaceFinish assignOpToBin? vcCast
      rw [vcPureCast_berUint_u32]
      simp only [List.not_mem_nil, false_implies, implies_true, true_and, int64_ofInt_add_nat_zero]
      obtain ⟨m', hm'⟩ := writeVal_int_some (ty := berUintTy) (k := .u32)
        (v := .int .u32 (fnv1_32 h0 (byteSlice bblk boff N.toNat)))
        (iv := (fnv1_32 h0 (byteSlice bblk boff N.toNat)).toNat) rfl rfl hcb hcperm hcal4 hcin4 rfl
      refine ⟨⟨cblk, hcb⟩, ⟨_, rfl⟩, ?_⟩
      rw [hm']
      simp only [CTy.isVoid, SymState.exitBlock, SymState.exitFn, List.length, Nat.sub_self,
        List.drop, List.take, List.map, mem_freeStack_nil]
      have hrd1 := readVal_writeVal_same_int hashTags hcb (m' := m') hm'
      have hfr1 := framePreserved_writeVal_int (k := .u32) rfl rfl hm'
      refine ⟨?_, by simpa [PtrBlock, eq_comm] using hfr1⟩
      intro h0' bb' boff' bblk' ⟨cb2, coff2, hptr2, hread2⟩ hbufEq hblkEq
      cases hptr2; cases hbufEq
      have hh0eq : h0' = h0 := by have := hread2.symm.trans hread0; cases this; rfl
      have hblkeq : bblk' = bblk := Option.some.inj (hblkEq.symm.trans hbb)
      subst hh0eq; subst hblkeq
      exact ⟨cb, coff, rfl, hrd1⟩

/-! ## 4. `lutil_HASH64Update` (64-bit FNV-1a loop) -/

private def hash64Meas (s : SymState) : Nat :=
  match s.regs.lookup "p", s.regs.lookup "e" with
  | some (.ptr _ o, _), some (.ptr _ e, _) => (e.toInt - o.toInt).toNat
  | _, _ => 0

private def hash64Regs (cb : BlockId) (coff : Int64) (bb : BlockId) (boff : Int64)
    (N : BitVec 64) (k : Nat) (h : BitVec 64) : RegEnv :=
  [("h", .int .u64 h, ullTy),
   ("e", .ptr bb (Int64.ofInt (boff.toInt + (N.toNat : Int))), constUCharPtrTy),
   ("p", .ptr bb (Int64.ofInt (boff.toInt + (k : Int))), constUCharPtrTy),
   ("len", .int .u64 N, berLenTy),
   ("buf", .ptr bb boff, constUCharPtrTy),
   ("ctx", .ptr cb coff, hashCtxPtrTy)]

private theorem hash64Meas_eq (cb : BlockId) (coff : Int64) (bb : BlockId) (boff : Int64)
    (N : BitVec 64) (k : Nat) (h : BitVec 64) (m : Mem) (os : OSState) :
    hash64Meas { regs := hash64Regs cb coff bb boff N k h, stack := [], mem := m, os := os } =
      ((Int64.ofInt (boff.toInt + (N.toNat : Int))).toInt -
        (Int64.ofInt (boff.toInt + (k : Int))).toInt).toNat := rfl

private def hash64Inv (s0 : SymState) (c : Nat) (s1 : SymState) : Prop :=
  c = hash64Meas s1 ∧ s1.stack = [] ∧ s1.mem = s0.mem ∧ s1.os = s0.os ∧
  ∃ (cb : BlockId) (coff : Int64) (cblk : Block) (bb : BlockId) (boff : Int64) (bblk : Block)
    (N : BitVec 64) (h0 : BitVec 64) (k : Nat),
    s0.regs = hash64Regs cb coff bb boff N 0 h0 ∧
    s1.regs = hash64Regs cb coff bb boff N k (fnv1a_64 h0 (byteSlice bblk boff k)) ∧
    s0.mem.blocks cb = some cblk ∧ cblk.perm = .rw ∧
    Mem.inBounds cblk coff 8 = true ∧ Mem.isAligned cblk coff 8 = true ∧
    Sem.readVal hashTags s0.mem cb coff (.int .u64) = some (.int .u64 h0) ∧
    s0.mem.blocks bb = some bblk ∧ Mem.inBounds bblk boff N.toNat = true ∧
    (∀ i < N.toNat, ∃ byte, bblk.bytes (boff.toInt.toNat + i) = .byte byte) ∧
    k ≤ N.toNat

private def hash64Cfg : AnnConfig where
  loops := fun _ => some ⟨hash64Inv, hash64Meas⟩

private theorem u64_shl_step {prog : Prog} {baseEnv : Env} {contracts : ContractEnv}
    {r : RegEnv} {m : Mem} {os : OSState} {h : BitVec 64} (sh : Nat) (hsh : sh < 64)
    (hr_h : r.lookup "h" = some (.int .u64 h, ullTy))
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hK : K (.int .u64 (h <<< sh)) (.int .u64) { regs := r, stack := [], mem := m, os := os } [] []) :
    vcExprR prog strict contracts baseEnv { regs := r, stack := [], mem := m, os := os } [] []
      (.paren (.binary .shl (.var "h") (.lit (sh : Int)))) K := by
  rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_var_mk]
  simp only [hr_h, vcVarCont_some]
  refine ⟨by rfl, by simp, by simp, ?_⟩
  rw [vcExprR_lit_mk]
  unfold vcBinary Sem.ofIntCast
  simp only [CTy.decay, CTy.unqual, CTy.intKind?]
  rw [vcIntBinOp_u64_shl h sh hsh]
  exact ⟨⟨by omega, by omega⟩, hK⟩

private theorem hash64_loop_step (prog : Prog) (htags : prog.tags = hashTags)
    (baseEnv : Env) (m : Mem) (os : OSState) (cb : BlockId) (coff : Int64)
    (bb : BlockId) (boff : Int64) (bblk : Block) (N : BitVec 64)
    (h : BitVec 64) (k : Nat)
    (hbb : m.blocks bb = some bblk) (hin : Mem.inBounds bblk boff N.toNat = true)
    (hbytes : ∀ i < N.toNat, ∃ byte, bblk.bytes (boff.toInt.toNat + i) = .byte byte)
    (hk : k < N.toNat)
    {kCont : ContPost}
    (hNext :
      let h' := h ^^^ BitVec.ofNat 64 (byteAt bblk boff k).toNat
      kCont.normal
        { regs := hash64Regs cb coff bb boff N (k + 1)
            (h' + ((h' <<< 1) + (h' <<< 4) + (h' <<< 5) + (h' <<< 7) + (h' <<< 8) + (h' <<< 40)))
          stack := [], mem := m, os := os }) :
    vcStmtGen true prog strict (SpecEnv.empty prog strict Libc.ExtStep).toContracts baseEnv .void kCont
      { regs := hash64Regs cb coff bb boff N k h, stack := [], mem := m, os := os }
      (.block [
        .expr (.assign .xorEq (.var "h") (.deref (.incDec .postInc (.var "p")))),
        .expr (.assign .addEq (.var "h")
          (.binary .add
            (.binary .add
              (.binary .add
                (.binary .add
                  (.binary .add
                    (.paren (.binary .shl (.var "h") (.lit 1)))
                    (.paren (.binary .shl (.var "h") (.lit 4))))
                  (.paren (.binary .shl (.var "h") (.lit 5))))
                (.paren (.binary .shl (.var "h") (.lit 7))))
              (.paren (.binary .shl (.var "h") (.lit 8))))
            (.paren (.binary .shl (.var "h") (.lit 40)))))]) := by
  have hread := readVal_u8_at (tags := hashTags) hbb hin hbytes hk
  have hin_k1 : Mem.inBounds bblk boff (k + 1) = true := by
    rw [inBounds_iff] at hin ⊢; omega
  have hincBin := ptr_inc_binary (tags := hashTags) hbb hin_k1
  have hhhp : ("h" == "p") = false := by decide
  have hhep : ("e" == "p") = false := by decide
  -- Step 1: `h ^= *p++`
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk,
      vcExprDiscard_assign_var_mk]
  simp only [hash64Regs, RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcDiscardAssignVarCont]
  rw [vcExprR_deref_mk, vcExprR_incDec_var_mk]
  simp only [RegEnv.lookup, hhhp, hhep, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, vcIncDecVarCont_some]
  refine ⟨by simp, by simp, rfl, ?_⟩
  unfold vcBinary
  rw [htags]
  change match applyBinary strict hashTags m .add
      (.ptr bb (Int64.ofInt (boff.toInt + (k : Int)))) constUCharPtrTy
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) with
    | some (rv, rt) => _ | none => False
  rw [hincBin]
  dsimp only
  unfold vcCast
  rw [vcPureCast_ptr_ptr]
  simp only [vcBindVal, ValScalarTyped, RegEnv.set, hhhp, hhep, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
  refine ⟨Or.inr ⟨bb, _, rfl⟩, ?_⟩
  intro _ hEq; subst hEq
  simp only [constUCharPtrTy, CTy.unqual]
  unfold vcReadDerefPlace
  simp only [htags, constUCharTy, CTy.unqual, isNonAggRvalTy, List.not_mem_nil,
    false_implies, implies_true, true_and, hread]
  refine ⟨⟨bblk, hbb⟩, by decide, rfl, ?_⟩
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcDiscardAssignStepCont_some,
    assignOpToBin?, true_and]
  refine ⟨by simp, ?_⟩
  unfold vcBinary
  simp only [CTy.decay, CTy.unqual, CTy.intKind?]
  rw [vcIntBinOp_u64_xor_u8]
  refine ⟨trivial, ?_⟩
  unfold vcCast
  rw [vcPureCast_u64_u64]
  simp only [vcBindVal, ValScalarTyped, RegEnv.set, beq_self_eq_true, ↓reduceIte]
  refine ⟨⟨_, rfl⟩, ?_⟩
  intro _ hEq; subst hEq
  -- Step 2: `h += (h << 1) + (h << 4) + (h << 5) + (h << 7) + (h << 8) + (h << 40);`
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcDiscardAssignVarCont]
  rw [vcExprR_binary_mk, vcExprR_binary_mk, vcExprR_binary_mk, vcExprR_binary_mk, vcExprR_binary_mk]
  apply u64_shl_step 1 (by decide) rfl
  apply u64_shl_step 4 (by decide) rfl
  unfold vcBinary
  simp only [CTy.unqual, CTy.intKind?]
  rw [vcIntBinOp_u64_add]
  refine ⟨trivial, ?_⟩
  apply u64_shl_step 5 (by decide) rfl
  dsimp only [CTy.decay, CTy.unqual, CTy.intKind?]
  rw [vcIntBinOp_u64_add]
  refine ⟨trivial, ?_⟩
  apply u64_shl_step 7 (by decide) rfl
  dsimp only [CTy.decay, CTy.unqual, CTy.intKind?]
  rw [vcIntBinOp_u64_add]
  refine ⟨trivial, ?_⟩
  apply u64_shl_step 8 (by decide) rfl
  dsimp only [CTy.decay, CTy.unqual, CTy.intKind?]
  rw [vcIntBinOp_u64_add]
  refine ⟨trivial, ?_⟩
  apply u64_shl_step 40 (by decide) rfl
  dsimp only [CTy.decay, CTy.unqual, CTy.intKind?]
  rw [vcIntBinOp_u64_add]
  refine ⟨trivial, by simp, rfl, ?_⟩
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcDiscardAssignStepCont_some,
    assignOpToBin?, true_and]
  refine ⟨by simp, ?_⟩
  unfold vcBinary
  simp only [CTy.unqual, CTy.intKind?]
  rw [vcIntBinOp_u64_add]
  refine ⟨trivial, ?_⟩
  unfold vcCast
  rw [vcPureCast_u64_u64]
  simp only [vcBindVal, ValScalarTyped, RegEnv.set, beq_self_eq_true, ↓reduceIte]
  refine ⟨⟨_, rfl⟩, ?_⟩
  intro _ hEq; subst hEq
  simp only [SymState.exitBlock, List.length, Nat.sub_self, List.drop, List.take, List.map,
    mem_freeStack_nil]
  exact hNext

private theorem hash64Update_body (prog : Prog) (htags : prog.tags = hashTags)
    (ctx buf : Val) (N : BitVec 64) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) hashTU_fn_lutil_HASH64Update
      (annotateCStmt hash64Cfg hashTU_fn_lutil_HASH64Update.body)
      (fun m _ args => args = [ctx, buf, .int .u64 N] ∧
        TypedCell prog.tags m ctx hashUnionTy ∧ Hash64Init prog.tags m ctx ∧ Readable m buf N.toNat)
      (fun m _ _ rv m' _ =>
        rv = .void ∧ Hash64Updated prog.tags m m' ctx buf (UInt64.ofBitVec N) ∧
        FramePreserved m m' (fun b => PtrBlock ctx = some b)) := by
  intro m os args _ _ ⟨hargs, hctx, hinit, hbuf⟩
  subst args
  obtain ⟨cb, coff, cblk, rfl, hcb, hcperm, hcin8, hcal8⟩ := hctx
  rw [htags, sizeof_hashUnion] at hcin8
  rw [htags, alignof_hashUnion] at hcal8
  obtain ⟨h0, cb', coff', hptr, hread0⟩ := hinit
  cases hptr
  have hread0' : Sem.readVal hashTags m cb coff (.int .u64) = some (.int .u64 h0) := by
    simpa [htags] using hread0
  have hread0_ull : Sem.readVal hashTags m cb coff ullTy = some (.int .u64 h0) := by
    simpa [htags, Sem.readVal, ullTy, CTy.unqual] using hread0
  obtain ⟨bb, boff, bblk, rfl, hbb, hbin, hbbytes⟩ := hbuf
  have hbin' := inBounds_iff.mp hbin
  have hsz := bblk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have hptrEnd := evalPtrAdd_u8 (tags := hashTags) (.const_ (.int .u8)) (sizeof_constU8 _) hbb
    (off := boff) (idx := ((@BitVec.toNat IntKind.u64.bits N : Nat) : Int))
    (by change 0 ≤ boff.toInt + (N.toNat : Int); omega)
    (by change boff.toInt + (N.toNat : Int) ≤ (bblk.size : Int); omega)
  dsimp only [vcStmt, hashTU_fn_lutil_HASH64Update, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    hash64Cfg, fnEntryState, fnEntryPost, List.length, List.take, List.zip, List.zipWith, List.reverse,
    List.reverseAux, List.map, AnnConfig.stkVars]
  simp only [List.contains, List.elem, Bool.false_eq_true, ↓reduceIte]
  -- Declarations
  rw [vcStmtGen_block_cons_mk,
      vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk]
  refine ⟨by simp [sizeofTy, ptrDiffLimit_val],
    Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _), rfl, ?_⟩
  rw [vcDeclList_nil_mk]; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk]
  refine ⟨by simp [sizeofTy, ptrDiffLimit_val],
    Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _), rfl, ?_⟩
  rw [vcDeclList_nil_mk]; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk]
  refine ⟨by simp [sizeofTy, IntKind.bytes, IntKind.bits, ptrDiffLimit_val],
    Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _), rfl, ?_⟩
  rw [vcDeclList_nil_mk]; dsimp only
  have hhp : ("h" == "p") = false := by decide
  have hep : ("e" == "p") = false := by decide
  have hhe : ("h" == "e") = false := by decide
  have hhb : ("h" == "buf") = false := by decide
  have heb : ("e" == "buf") = false := by decide
  have hpb : ("p" == "buf") = false := by decide
  have hlb : ("len" == "buf") = false := by decide
  have hhl : ("h" == "len") = false := by decide
  have hel : ("e" == "len") = false := by decide
  have hpl : ("p" == "len") = false := by decide
  have hhc : ("h" == "ctx") = false := by decide
  have hec : ("e" == "ctx") = false := by decide
  have hpc : ("p" == "ctx") = false := by decide
  have hlc : ("len" == "ctx") = false := by decide
  have hbc : ("buf" == "ctx") = false := by decide
  -- `p = buf;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [RegEnv.lookup, hhp, hep, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, vcDiscardAssignVarCont]
  rw [vcExprR_var_mk]
  simp only [RegEnv.lookup, hhb, heb, hpb, hlb, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
  refine ⟨by rfl, by simp, by simp, by simp, rfl, ?_⟩
  simp only [hhp, hep, Bool.false_eq_true, ↓reduceIte,
    vcDiscardAssignStepCont_some, assignOpToBin?, true_and]
  unfold vcCast
  rw [vcPureCast_ptr_ptr]
  simp only [vcBindVal, ValScalarTyped, RegEnv.set, hhp, hep, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
  refine ⟨Or.inr ⟨bb, boff, rfl⟩, ?_⟩
  intro offP hEq; subst offP
  -- `e = &buf[len];`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [RegEnv.lookup, hhe, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, vcDiscardAssignVarCont]
  rw [vcExprR_addrOf_mk, vcExprL_index_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, hhb, heb, hpb, hlb, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
  refine ⟨by rfl, by simp, by simp, ?_⟩
  rw [vcExprR_var_mk]
  simp only [RegEnv.lookup, hhl, hel, hpl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
  refine ⟨by rfl, by simp, by simp, ?_⟩
  simp only [htags, CTy.decay, CTy.unqual, valAsInt?, IntKind.signed,
    Bool.false_eq_true, ↓reduceIte]
  rw [hptrEnd]
  dsimp only
  refine ⟨by simp, rfl, ?_⟩
  simp only [hhe, Bool.false_eq_true, ↓reduceIte,
    vcDiscardAssignStepCont_some, assignOpToBin?, true_and]
  unfold vcCast
  rw [vcPureCast_ptr_ptr]
  simp only [vcBindVal, ValScalarTyped, RegEnv.set, hhe, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
  refine ⟨Or.inr ⟨bb, _, rfl⟩, ?_⟩
  intro offE hEq; subst offE
  -- `h = ctx->hash64;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcDiscardAssignVarCont]
  rw [vcExprR_arrow_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, hhc, hec, hpc, hlc, hbc, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
  refine ⟨by rfl, by simp, by simp, ?_⟩
  simp only [htags, CTy.decay, CTy.unqual, fieldLayout_hash64, int64_ofInt_add_nat_zero]
  unfold vcReadHeapPlace
  simp only [htags, ullTy, CTy.unqual, isNonAggRvalTy, List.not_mem_nil,
    false_implies, implies_true, true_and, hread0_ull]
  refine ⟨⟨cblk, hcb⟩, by simp, rfl, ?_⟩
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcDiscardAssignStepCont_some,
    assignOpToBin?, true_and]
  unfold vcCast
  rw [vcPureCast_u64_u64]
  simp only [vcBindVal, ValScalarTyped, RegEnv.set, beq_self_eq_true, ↓reduceIte]
  refine ⟨⟨h0, rfl⟩, ?_⟩
  intro bvH hEq; subst bvH
  -- `while (p < e) { ... }; ctx->hash64 = h;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_whileLoop_mk]
  refine ⟨?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, cb, coff, cblk, bb, boff, bblk, N, h0, 0, ?_, ?_, hcb, hcperm,
      hcin8, hcal8, hread0', hbb, hbin, hbbytes, Nat.zero_le _⟩
    · simp only [hash64Regs, int64_ofInt_add_nat_zero]; rfl
    · simp only [hash64Regs, int64_ofInt_add_nat_zero, byteSlice_zero, fnv1a_64]; rfl
  · intro n s1 hinv
    obtain ⟨rfl, hstk, hmem, hos, cb1, coff1, cblk1, bb1, boff1, bblk1, N1, h01, k,
      hs0r, hs1r, hcb1, hcperm1, hcin81, hcal81, hread01, hbb1, hbin1, hbbytes1, hkN⟩ := hinv
    cases s1 with | mk regs1 stk1 mem1 os1 =>
    dsimp only at hstk hmem hos hs1r hcb1 hbb1
    subst stk1; subst mem1; subst os1; subst hs1r
    have hbin1' := inBounds_iff.mp hbin1
    have hsz1 := bblk1.sizeLt
    rw [ptrDiffLimit_val] at hsz1
    have hoffk : (Int64.ofInt (boff1.toInt + (k : Int))).toInt = boff1.toInt + (k : Int) :=
      int64_ofInt_toInt (by omega) (by omega)
    have hoffN : (Int64.ofInt (boff1.toInt + (N1.toNat : Int))).toInt = boff1.toInt + (N1.toNat : Int) :=
      int64_ofInt_toInt (by omega) (by omega)
    rw [vcExprR_binary_mk, vcExprR_var_mk]
    simp only [hash64Regs, RegEnv.lookup, hhp, hep, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
    refine ⟨by rfl, by simp, by simp, ?_⟩
    rw [vcExprR_var_mk]
    simp only [RegEnv.lookup, hhe, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
    refine ⟨by rfl, by simp, by simp, ?_⟩
    unfold vcBinary
    have hcmp : applyBinary strict prog.tags m .lt
        (.ptr bb1 (Int64.ofInt (boff1.toInt + (k : Int)))) constUCharPtrTy
        (.ptr bb1 (Int64.ofInt (boff1.toInt + (N1.toNat : Int)))) constUCharPtrTy =
        some (.int .i32 (if decide (boff1.toInt + (k : Int) < boff1.toInt + (N1.toNat : Int)) then 1 else 0), .int .i32) := by
      unfold applyBinary evalPtrCmp cmpOrd
      have hcond : (decide (0 ≤ boff1.toInt + (k : Int)) && decide (boff1.toInt + (k : Int) ≤ (bblk1.size : Int)) &&
          decide (0 ≤ boff1.toInt + (N1.toNat : Int)) && decide (boff1.toInt + (N1.toNat : Int) ≤ (bblk1.size : Int))) = true := by
        simp [show 0 ≤ boff1.toInt + (k : Int) by omega,
          show boff1.toInt + (k : Int) ≤ (bblk1.size : Int) by omega,
          show 0 ≤ boff1.toInt + (N1.toNat : Int) by omega,
          show boff1.toInt + (N1.toNat : Int) ≤ (bblk1.size : Int) by omega]
      simp only [constUCharPtrTy, CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte, beq_self_eq_true,
        guard_true, hbb1, hoffk, hoffN, hcond, bind, Option.bind, pure, Pure.pure, Option.map_some]
    change match applyBinary strict prog.tags m .lt
        (.ptr bb1 (Int64.ofInt (boff1.toInt + (k : Int)))) constUCharPtrTy
        (.ptr bb1 (Int64.ofInt (boff1.toInt + (N1.toNat : Int)))) constUCharPtrTy with
      | some (rv, rt) => _ | none => False
    rw [hcmp]
    dsimp only
    unfold vcBranch
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have hk_lt : k < N1.toNat := by
        by_cases hc : k < N1.toNat
        · exact hc
        · exfalso; apply hlt; simp only [decide_eq_true_eq]; rw [ite_eq_right (by omega)]
      have hoffk1 : (Int64.ofInt (boff1.toInt + ((k + 1 : Nat) : Int))).toInt =
          boff1.toInt + ((k + 1 : Nat) : Int) :=
        int64_ofInt_toInt (by omega) (by omega)
      apply hash64_loop_step prog htags _ m os cb1 coff1 bb1 boff1 bblk1 N1
        (fnv1a_64 h01 (byteSlice bblk1 boff1 k)) k hbb1 hbin1 hbbytes1 hk_lt
      have hfnv :
          let h' := fnv1a_64 h01 (byteSlice bblk1 boff1 k) ^^^ BitVec.ofNat 64 (byteAt bblk1 boff1 k).toNat
          h' + ((h' <<< 1) + (h' <<< 4) + (h' <<< 5) + (h' <<< 7) + (h' <<< 8) + (h' <<< 40)) =
          fnv1a_64 h01 (byteSlice bblk1 boff1 (k + 1)) := by
        rw [byteSlice_succ, fnv1a_64_snoc]
      dsimp only
      rw [hfnv]
      refine ⟨?_, rfl, rfl, rfl, rfl, cb1, coff1, cblk1, bb1, boff1, bblk1, N1, h01, k + 1,
        hs0r, rfl, hcb1, hcperm1, hcin81, hcal81, hread01, hbb1, hbin1, hbbytes1, hk_lt⟩
      change _ < hash64Meas { regs := hash64Regs cb1 coff1 bb1 boff1 N1 k _, stack := [], mem := m, os := os }
      rw [hash64Meas_eq, hash64Meas_eq, hoffN, hoffk, hoffk1]
      omega
    · have hk_eq : k = N1.toNat := by
        by_cases hc : k < N1.toNat
        · exfalso; apply hge; simp only [decide_eq_true_eq]; rw [ite_eq_left (by omega)]; decide
        · omega
      have hparams : cb = cb1 ∧ coff = coff1 ∧ bb = bb1 ∧ boff = boff1 ∧ N = N1 ∧ h0 = h01 := by
        simp only [hash64Regs, List.cons.injEq, Prod.mk.injEq, Val.ptr.injEq, true_and, and_true] at hs0r
        obtain ⟨hh, _, _, hN, ⟨hbbE, hboE⟩, hcbE, hcoE⟩ := hs0r
        cases hh; cases hN
        exact ⟨hcbE, hcoE, hbbE, hboE, rfl, rfl⟩
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hparams
      have hbb_eq : bblk = bblk1 := Option.some.inj (hbb.symm.trans hbb1)
      subst bblk1
      subst hk_eq
      rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_arrow_mk,
          vcExprL_arrow_mk, vcExprR_var_mk]
      simp only [RegEnv.lookup, hhc, hec, hpc, hlc, hbc, Bool.false_eq_true,
        beq_self_eq_true, ↓reduceIte, vcVarCont_some]
      refine ⟨by rfl, by simp, by simp, ?_⟩
      simp only [htags, CTy.decay, CTy.unqual, fieldLayout_hash64, isAggTy, Bool.false_eq_true, ↓reduceIte]
      rw [vcExprR_var_mk]
      simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
      refine ⟨by rfl, by simp, by simp, ?_⟩
      unfold vcAssignPlaceFinish assignOpToBin? vcCast
      rw [vcPureCast_u64_u64]
      simp only [List.not_mem_nil, false_implies, implies_true, true_and, int64_ofInt_add_nat_zero]
      obtain ⟨m', hm'⟩ := writeVal_int_some (ty := ullTy) (k := .u64)
        (v := .int .u64 (fnv1a_64 h0 (byteSlice bblk boff N.toNat)))
        (iv := (fnv1a_64 h0 (byteSlice bblk boff N.toNat)).toNat) rfl rfl hcb hcperm hcal8 hcin8 rfl
      refine ⟨⟨cblk, hcb⟩, ⟨_, rfl⟩, ?_⟩
      rw [hm']
      simp only [CTy.isVoid, SymState.exitBlock, SymState.exitFn, List.length, Nat.sub_self,
        List.drop, List.take, List.map, mem_freeStack_nil]
      have hrd1 := readVal_writeVal_same_int hashTags hcb (m' := m') hm'
      have hfr1 := framePreserved_writeVal_int (k := .u64) rfl rfl hm'
      refine ⟨?_, by simpa [PtrBlock, eq_comm] using hfr1⟩
      intro h0' bb' boff' bblk' ⟨cb2, coff2, hptr2, hread2⟩ hbufEq hblkEq
      cases hptr2; cases hbufEq
      have hh0eq : h0' = h0 := by have := hread2.symm.trans hread0; cases this; rfl
      have hblkeq : bblk' = bblk := Option.some.inj (hblkEq.symm.trans hbb)
      subst hh0eq; subst hblkeq
      exact ⟨cb, coff, rfl, hrd1⟩

/-! ## 5. Whole-file safety theorem -/

private theorem readVal_of_blocks_eq {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} (heq : ∀ x, m2.blocks x = m1.blocks x) :
    Sem.readVal tags m2 b off ty = Sem.readVal tags m1 b off ty := by
  unfold Sem.readVal Mem.readBytes
  simp [heq]

theorem safety : Goal.safety := by
  refine ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0, 0, by first | rfl | cbv⟩, ?_⟩
  intro gb sb str eb prog env m0 os0 init c hc
  have link := initProg_progOfTUs init
  have htags : prog.tags = hashTags := link.1
  change c ∈ [lutil_HASHInit_contract, lutil_HASHUpdate_contract, lutil_HASHFinal_contract,
    lutil_HASH64Init_contract, lutil_HASH64Update_contract, lutil_HASH64Final_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · -- lutil_HASHInit
    intro m os args _ len typed pre
    obtain ⟨ctx, rfl⟩ : ∃ a, args = [a] := by
      cases args with | nil => cases len | cons a rest => cases rest with | nil => exact ⟨a, rfl⟩ | cons _ _ => cases len
    have hctx_ty := typed _ _ (List.Mem.head (as := []))
    have hfn : prog.fns "lutil_HASHInit" = some hashTU_fn_lutil_HASHInit := by rw [link.2.1]; rfl
    have hsig : prog.fnProtos "lutil_HASHInit" = some (hashTU_fn_lutil_HASHInit.retTy,
        hashTU_fn_lutil_HASHInit.params.map (·.ty), false) := by rw [link.2.2.1]; rfl
    obtain ⟨s, hs⟩ : ∃ s, callState prog env m os "lutil_HASHInit" [ctx] = some s := by
      unfold callState; rw [hsig]; exact ⟨_, rfl⟩
    have wp := WPTerm.callState_of_vcFn (fn := hashTU_fn_lutil_HASHInit)
      hfn hsig rfl (erase_annotateCStmt {} _)
      (by intro p hp; simp [hashTU_fn_lutil_HASHInit] at hp; subst hp; rfl)
      (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
      (fun _ _ _ _ _ _ _ _ eq h =>
        ⟨h.1, by obtain ⟨b, o, rfl, hr⟩ := h.2.1; exact ⟨b, o, rfl, (readVal_of_blocks_eq eq).trans hr⟩,
         h.2.2.of_blocks_eq eq⟩)
      (hashInit_body prog htags ctx) rfl
      (by intro pv hp; simp [hashTU_fn_lutil_HASHInit] at hp; subst hp; exact hctx_ty)
      ⟨rfl, pre⟩ hs
    refine ⟨s, hs, wp.safe, wp.terminatesSafely, fun rv m' os' hr => ?_⟩
    obtain ⟨rfl, hpost, hfr⟩ := wp.post hr
    exact ⟨rfl, hpost, hfr.mono fun _ h => Or.inl ⟨ctx, List.Mem.head _, h⟩⟩
  · -- lutil_HASHUpdate
    intro m os args _ len typed pre
    obtain ⟨ctx, buf, lenV, rfl⟩ : ∃ a b c, args = [a, b, c] := by
      cases args with
      | nil => cases len
      | cons a r1 => cases r1 with
        | nil => cases len
        | cons b r2 => cases r2 with
          | nil => cases len
          | cons c r3 => cases r3 with | nil => exact ⟨a, b, c, rfl⟩ | cons _ _ => cases len
    have hctx_ty := typed _ _ (List.Mem.head (as := [_, _]))
    have hbuf_ty := typed _ _ (List.Mem.tail _ (List.Mem.head (as := [_])))
    obtain ⟨N, rfl⟩ := typed _ _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head (as := []))))
    have hfn : prog.fns "lutil_HASHUpdate" = some hashTU_fn_lutil_HASHUpdate := by rw [link.2.1]; rfl
    have hsig : prog.fnProtos "lutil_HASHUpdate" = some (hashTU_fn_lutil_HASHUpdate.retTy,
        hashTU_fn_lutil_HASHUpdate.params.map (·.ty), false) := by rw [link.2.2.1]; rfl
    obtain ⟨s, hs⟩ : ∃ s, callState prog env m os "lutil_HASHUpdate" [ctx, buf, .int .u64 N] = some s := by
      unfold callState; rw [hsig]; exact ⟨_, rfl⟩
    have wp := WPTerm.callState_of_vcFn (fn := hashTU_fn_lutil_HASHUpdate)
      hfn hsig rfl (erase_annotateCStmt hash32Cfg _)
      (by intro p hp; simp [hashTU_fn_lutil_HASHUpdate] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
      (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
      (fun _ _ _ _ _ _ _ _ eq h =>
        ⟨h.1, fun h0 b o blk hr hb hblk => by
          obtain ⟨cb, co, hptr, hr'⟩ := h.2.1 h0 b o blk hr hb hblk
          exact ⟨cb, co, hptr, (readVal_of_blocks_eq eq).trans hr'⟩,
         h.2.2.of_blocks_eq eq⟩)
      (hashUpdate_body prog htags ctx buf N) rfl
      (by intro pv hp; simp [hashTU_fn_lutil_HASHUpdate] at hp
          rcases hp with rfl | rfl | rfl
          · exact hctx_ty
          · exact hbuf_ty
          · exact ⟨N, rfl⟩)
      ⟨rfl, pre.1, pre.2.1, pre.2.2⟩ hs
    refine ⟨s, hs, wp.safe, wp.terminatesSafely, fun rv m' os' hr => ?_⟩
    obtain ⟨rfl, hpost, hfr⟩ := wp.post hr
    exact ⟨rfl, hpost, hfr.mono fun _ h => Or.inl ⟨ctx, List.Mem.head _, h⟩⟩
  · -- lutil_HASHFinal
    intro m os args _ len typed pre
    obtain ⟨digest, ctx, rfl⟩ : ∃ a b, args = [a, b] :=
      ⟨_, _, List.eq_getElem_of_length_eq_two args len⟩
    have hdig_ty := typed _ _ (List.Mem.head (as := [_]))
    have hctx_ty := typed _ _ (List.Mem.tail _ (List.Mem.head (as := [])))
    have hfn : prog.fns "lutil_HASHFinal" = some hashTU_fn_lutil_HASHFinal := by rw [link.2.1]; rfl
    have hsig : prog.fnProtos "lutil_HASHFinal" = some (hashTU_fn_lutil_HASHFinal.retTy,
        hashTU_fn_lutil_HASHFinal.params.map (·.ty), false) := by rw [link.2.2.1]; rfl
    obtain ⟨s, hs⟩ : ∃ s, callState prog env m os "lutil_HASHFinal" [digest, ctx] = some s := by
      unfold callState; rw [hsig]; exact ⟨_, rfl⟩
    have wp := WPTerm.callState_of_vcFn (fn := hashTU_fn_lutil_HASHFinal)
      hfn hsig rfl (erase_annotateCStmt {} _)
      (by intro p hp; simp [hashTU_fn_lutil_HASHFinal] at hp; rcases hp with rfl | rfl <;> rfl)
      (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
      (fun _ _ _ _ _ _ _ _ eq h =>
        ⟨h.1, fun hv hr => by
          obtain ⟨b, o, blk, hptr, hb, hin, hbs⟩ := h.2.1 hv hr
          exact ⟨b, o, blk, hptr, (eq b).trans hb, hin, hbs⟩,
         h.2.2.of_blocks_eq eq⟩)
      (hashFinal_body prog htags digest ctx) rfl
      (by intro pv hp; simp [hashTU_fn_lutil_HASHFinal] at hp
          rcases hp with rfl | rfl
          · exact hdig_ty
          · exact hctx_ty)
      ⟨rfl, pre.1, pre.2⟩ hs
    refine ⟨s, hs, wp.safe, wp.terminatesSafely, fun rv m' os' hr => ?_⟩
    obtain ⟨rfl, hpost, hfr⟩ := wp.post hr
    exact ⟨rfl, hpost, hfr.mono fun _ h => Or.inl ⟨digest, List.Mem.head _, h⟩⟩
  · -- lutil_HASH64Init
    intro m os args _ len typed pre
    obtain ⟨ctx, rfl⟩ : ∃ a, args = [a] := by
      cases args with | nil => cases len | cons a rest => cases rest with | nil => exact ⟨a, rfl⟩ | cons _ _ => cases len
    have hctx_ty := typed _ _ (List.Mem.head (as := []))
    have hfn : prog.fns "lutil_HASH64Init" = some hashTU_fn_lutil_HASH64Init := by rw [link.2.1]; rfl
    have hsig : prog.fnProtos "lutil_HASH64Init" = some (hashTU_fn_lutil_HASH64Init.retTy,
        hashTU_fn_lutil_HASH64Init.params.map (·.ty), false) := by rw [link.2.2.1]; rfl
    obtain ⟨s, hs⟩ : ∃ s, callState prog env m os "lutil_HASH64Init" [ctx] = some s := by
      unfold callState; rw [hsig]; exact ⟨_, rfl⟩
    have wp := WPTerm.callState_of_vcFn (fn := hashTU_fn_lutil_HASH64Init)
      hfn hsig rfl (erase_annotateCStmt {} _)
      (by intro p hp; simp [hashTU_fn_lutil_HASH64Init] at hp; subst hp; rfl)
      (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
      (fun _ _ _ _ _ _ _ _ eq h =>
        ⟨h.1, by obtain ⟨b, o, rfl, hr⟩ := h.2.1; exact ⟨b, o, rfl, (readVal_of_blocks_eq eq).trans hr⟩,
         h.2.2.of_blocks_eq eq⟩)
      (hash64Init_body prog htags ctx) rfl
      (by intro pv hp; simp [hashTU_fn_lutil_HASH64Init] at hp; subst hp; exact hctx_ty)
      ⟨rfl, pre⟩ hs
    refine ⟨s, hs, wp.safe, wp.terminatesSafely, fun rv m' os' hr => ?_⟩
    obtain ⟨rfl, hpost, hfr⟩ := wp.post hr
    exact ⟨rfl, hpost, hfr.mono fun _ h => Or.inl ⟨ctx, List.Mem.head _, h⟩⟩
  · -- lutil_HASH64Update
    intro m os args _ len typed pre
    obtain ⟨ctx, buf, lenV, rfl⟩ : ∃ a b c, args = [a, b, c] := by
      cases args with
      | nil => cases len
      | cons a r1 => cases r1 with
        | nil => cases len
        | cons b r2 => cases r2 with
          | nil => cases len
          | cons c r3 => cases r3 with | nil => exact ⟨a, b, c, rfl⟩ | cons _ _ => cases len
    have hctx_ty := typed _ _ (List.Mem.head (as := [_, _]))
    have hbuf_ty := typed _ _ (List.Mem.tail _ (List.Mem.head (as := [_])))
    obtain ⟨N, rfl⟩ := typed _ _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head (as := []))))
    have hfn : prog.fns "lutil_HASH64Update" = some hashTU_fn_lutil_HASH64Update := by rw [link.2.1]; rfl
    have hsig : prog.fnProtos "lutil_HASH64Update" = some (hashTU_fn_lutil_HASH64Update.retTy,
        hashTU_fn_lutil_HASH64Update.params.map (·.ty), false) := by rw [link.2.2.1]; rfl
    obtain ⟨s, hs⟩ : ∃ s, callState prog env m os "lutil_HASH64Update" [ctx, buf, .int .u64 N] = some s := by
      unfold callState; rw [hsig]; exact ⟨_, rfl⟩
    have wp := WPTerm.callState_of_vcFn (fn := hashTU_fn_lutil_HASH64Update)
      hfn hsig rfl (erase_annotateCStmt hash64Cfg _)
      (by intro p hp; simp [hashTU_fn_lutil_HASH64Update] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
      (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
      (fun _ _ _ _ _ _ _ _ eq h =>
        ⟨h.1, fun h0 b o blk hr hb hblk => by
          obtain ⟨cb, co, hptr, hr'⟩ := h.2.1 h0 b o blk hr hb hblk
          exact ⟨cb, co, hptr, (readVal_of_blocks_eq eq).trans hr'⟩,
         h.2.2.of_blocks_eq eq⟩)
      (hash64Update_body prog htags ctx buf N) rfl
      (by intro pv hp; simp [hashTU_fn_lutil_HASH64Update] at hp
          rcases hp with rfl | rfl | rfl
          · exact hctx_ty
          · exact hbuf_ty
          · exact ⟨N, rfl⟩)
      ⟨rfl, pre.1, pre.2.1, pre.2.2⟩ hs
    refine ⟨s, hs, wp.safe, wp.terminatesSafely, fun rv m' os' hr => ?_⟩
    obtain ⟨rfl, hpost, hfr⟩ := wp.post hr
    exact ⟨rfl, hpost, hfr.mono fun _ h => Or.inl ⟨ctx, List.Mem.head _, h⟩⟩
  · -- lutil_HASH64Final
    intro m os args _ len typed pre
    obtain ⟨digest, ctx, rfl⟩ : ∃ a b, args = [a, b] :=
      ⟨_, _, List.eq_getElem_of_length_eq_two args len⟩
    have hdig_ty := typed _ _ (List.Mem.head (as := [_]))
    have hctx_ty := typed _ _ (List.Mem.tail _ (List.Mem.head (as := [])))
    have hfn : prog.fns "lutil_HASH64Final" = some hashTU_fn_lutil_HASH64Final := by rw [link.2.1]; rfl
    have hsig : prog.fnProtos "lutil_HASH64Final" = some (hashTU_fn_lutil_HASH64Final.retTy,
        hashTU_fn_lutil_HASH64Final.params.map (·.ty), false) := by rw [link.2.2.1]; rfl
    obtain ⟨s, hs⟩ : ∃ s, callState prog env m os "lutil_HASH64Final" [digest, ctx] = some s := by
      unfold callState; rw [hsig]; exact ⟨_, rfl⟩
    have wp := WPTerm.callState_of_vcFn (fn := hashTU_fn_lutil_HASH64Final)
      hfn hsig rfl (erase_annotateCStmt {} _)
      (by intro p hp; simp [hashTU_fn_lutil_HASH64Final] at hp; rcases hp with rfl | rfl <;> rfl)
      (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
      (fun _ _ _ _ _ _ _ _ eq h =>
        ⟨h.1, fun hv hr => by
          obtain ⟨b, o, blk, hptr, hb, hin, hbs⟩ := h.2.1 hv hr
          exact ⟨b, o, blk, hptr, (eq b).trans hb, hin, hbs⟩,
         h.2.2.of_blocks_eq eq⟩)
      (hash64Final_body prog htags digest ctx) rfl
      (by intro pv hp; simp [hashTU_fn_lutil_HASH64Final] at hp
          rcases hp with rfl | rfl
          · exact hdig_ty
          · exact hctx_ty)
      ⟨rfl, pre.1, pre.2⟩ hs
    refine ⟨s, hs, wp.safe, wp.terminatesSafely, fun rv m' os' hr => ?_⟩
    obtain ⟨rfl, hpost, hfr⟩ := wp.post hr
    exact ⟨rfl, hpost, hfr.mono fun _ h => Or.inl ⟨digest, List.Mem.head _, h⟩⟩

end OpenLDAP.Proof
