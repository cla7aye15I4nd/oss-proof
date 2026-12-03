import Krb5.Proof.Init
import Krb5.Proof.CcKcmFlags
import Krb5.Proof.NegoexTypestr
import Krb5.Proof.PrivsafeHeimdalSeq
import Krb5.Proof.VertoK5evBackends
import VCGen.AutoCore
import Krb5.Proof.Inferred
import Krb5.Proof.Inferred2

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Krb5.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Krb5.Spec Krb5.ErrorTableName

/-! ## 1. Pure Base-64 Prefix & Character-Set Lemmas -/

private def etPrefix (num : UInt64) (rem : Nat) : List UInt8 :=
  ([3, 2, 1, 0].take (4 - rem)).filterMap fun slot =>
    let ch := etSlot num slot
    if ch = 0 then none else some ((EtCharSet.toUTF8[ch - 1]?).getD 0)

private theorem etPrefix_four (num : UInt64) : etPrefix num 4 = [] := rfl

private theorem etPrefix_zero (num : UInt64) : etPrefix num 0 = etNameBytes num := rfl

private theorem etPrefix_len_le (num : UInt64) (rem : Nat) : (etPrefix num rem).length ≤ 4 - rem := by
  unfold etPrefix
  have h1 := List.length_filterMap_le
    (fun slot => let ch := etSlot num slot; if ch = 0 then none else some ((EtCharSet.toUTF8[ch - 1]?).getD 0))
    ([3, 2, 1, 0].take (4 - rem))
  have h2 : ([3, 2, 1, 0].take (4 - rem)).length ≤ 4 - rem := List.length_take_le _ _
  omega

private theorem etPrefix_step (num : UInt64) (rem : Nat) (h1 : 1 ≤ rem) (h4 : rem ≤ 4) :
    etPrefix num (rem - 1) =
      etPrefix num rem ++
        (let ch := etSlot num (rem - 1)
         if ch = 0 then [] else [(EtCharSet.toUTF8[ch - 1]?).getD 0]) := by
  have htake : [3, 2, 1, 0].take (4 - (rem - 1)) = [3, 2, 1, 0].take (4 - rem) ++ [rem - 1] := by
    have hcases : rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> rfl
  unfold etPrefix
  rw [htake, List.filterMap_append]
  congr 1
  simp only [List.filterMap_cons, List.filterMap_nil]
  by_cases h0 : etSlot num (rem - 1) = 0 <;> simp [h0]

private theorem etSlot_lt_64 (num : UInt64) (i : Nat) : etSlot num i < 64 := by
  unfold etSlot
  have h : (((num >>> 8) >>> UInt64.ofNat (6 * i)) &&& 63).toNat =
      (((num >>> 8) >>> UInt64.ofNat (6 * i)).toNat) &&& 63 := rfl
  rw [h]
  exact Nat.and_lt_two_pow _ (by decide : (63 : Nat) < 2 ^ 6)

private theorem etCharSet_byte_ne_zero : ∀ idx : Fin 63, (EtCharSet.toUTF8[idx.val]?).getD 0 ≠ 0 := by
  decide

private theorem etNameBytes_no_nul (num : UInt64) : (0 : UInt8) ∉ etNameBytes num := by
  intro hmem
  unfold etNameBytes at hmem
  obtain ⟨slot, _, hsome⟩ := List.mem_filterMap.mp hmem
  dsimp only at hsome
  split at hsome
  · cases hsome
  · rename_i hne
    injection hsome with hval
    have hlt := etSlot_lt_64 num slot
    have hsub : etSlot num slot - 1 < 63 := by omega
    exact etCharSet_byte_ne_zero ⟨etSlot num slot - 1, hsub⟩ hval

/-! ## 2. Memory, Character-Set, Byte Access, and `strlenAt` Helpers -/

private def CharSetLive (m : Mem) : Prop :=
  ∃ blk, m.blocks 1 = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧ blk.size = 64 ∧
    (∀ i < 63, blk.bytes i = .byte ((EtCharSet.toUTF8[i]?).getD 0)) ∧
    blk.bytes 63 = .byte 0

private def OutBufMutated (m m' : Mem) (b : BlockId) : Prop :=
  m.nextBlock ≤ m'.nextBlock ∧
  (∀ x, x ≠ b → m'.blocks x = m.blocks x) ∧
  (∀ blk, m.blocks b = some blk →
    ∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk.size ∧ blk'.align = blk.align ∧
      blk'.perm = blk.perm ∧ blk'.kind = blk.kind ∧ blk'.baseAddr = blk.baseAddr)

private theorem outBufMutated_refl (m : Mem) (b : BlockId) : OutBufMutated m m b :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun blk h => ⟨blk, h, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem outBufMutated_trans {m m1 m2 : Mem} {b : BlockId}
    (h1 : OutBufMutated m m1 b) (h2 : OutBufMutated m1 m2 b) :
    OutBufMutated m m2 b := by
  refine ⟨Nat.le_trans h1.1 h2.1, fun x hx => (h2.2.1 x hx).trans (h1.2.1 x hx), fun blk hb => ?_⟩
  obtain ⟨blk1, hb1, hs1, ha1, hp1, hk1, hba1⟩ := h1.2.2 blk hb
  obtain ⟨blk2, hb2, hs2, ha2, hp2, hk2, hba2⟩ := h2.2.2 blk1 hb1
  exact ⟨blk2, hb2, hs2.trans hs1, ha2.trans ha1, hp2.trans hp1, hk2.trans hk1, hba2.trans hba1⟩

private theorem outBufMutated_of_writeBytes {m m' : Mem} {b : BlockId} {off : Int64} {bs : List MemByte}
    (hw : m.writeBytes b off bs = some m') : OutBufMutated m m' b := by
  refine ⟨Nat.le_of_eq (writeBytes_nextBlock hw).symm, fun x hx => writeBytes_blocks_ne hw hx,
    fun blk hb => ?_⟩
  exact ⟨_, writeBytes_blocks_eq hb hw, rfl, rfl, rfl, rfl, rfl⟩

private theorem outBufMutated_frame {m m' : Mem} {b : BlockId}
    (h : OutBufMutated m m' b) : FramePreserved m m' (fun x => x = b) :=
  FramePreserved.of_unchanged (fun x hx => h.2.1 x hx)

private theorem outBufMutated_libGlobals {errno : BlockId} {m0 m m' : Mem} {b : BlockId} {blk : Block}
    (hlg : LibGlobals errno m0 m) (hb : m.blocks b = some blk) (hp : blk.perm = .rw)
    (hmut : OutBufMutated m m' b) : LibGlobals errno m0 m' := by
  intro x blk0 h0 hne hk0
  obtain ⟨hro, hrw⟩ := hlg x blk0 h0 hne hk0
  constructor
  · intro hpro
    have hmx := hro hpro
    have hxb : x ≠ b := by
      rintro rfl
      rw [hb] at hmx
      cases hmx
      rw [hp] at hpro
      cases hpro
    exact (hmut.2.1 x hxb).trans hmx
  · intro hprw
    obtain ⟨blkm, hmx, hkm, hpm, hszm⟩ := hrw hprw
    by_cases hxb : x = b
    · subst hxb
      obtain ⟨blk', hmb', hs', _, hp', hk', _⟩ := hmut.2.2 blkm hmx
      exact ⟨blk', hmb', hk'.trans hkm, hp'.trans hpm, hs'.trans hszm⟩
    · exact ⟨blkm, (hmut.2.1 x hxb).trans hmx, hkm, hpm, hszm⟩

private theorem charSetLive_of_write {m m' : Mem} {b : BlockId} {blk : Block}
    (hcs : CharSetLive m) (hb : m.blocks b = some blk) (hp : blk.perm = .rw)
    (hmut : OutBufMutated m m' b) : CharSetLive m' := by
  obtain ⟨cblk, hc1, hck, hcp, hcsz, hcbytes, hcnul⟩ := hcs
  have hne : (1 : BlockId) ≠ b := by
    rintro rfl
    rw [hb] at hc1
    cases hc1
    rw [hp] at hcp
    cases hcp
  exact ⟨cblk, (hmut.2.1 1 hne).trans hc1, hck, hcp, hcsz, hcbytes, hcnul⟩

private theorem evalPtrAdd_i8 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {blk : Block} {idx : Int} (hb : m.blocks b = some blk)
    (hlo : 0 ≤ off.toInt + idx) (hhi : off.toInt + idx ≤ blk.size) :
    evalPtrAdd strict tags m (.ptr b off) (.int .i8) idx =
      some (.ptr b (Int64.ofInt (off.toInt + idx))) := by
  have hsz : (max 1 (sizeofTy tags (.int .i8)) : Int) = 1 := by rw [sizeofTy_int]; decide
  unfold evalPtrAdd
  simp only [strict, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hb, hsz, Int.mul_one,
    bind, Option.bind, hlo, hhi, decide_true, Bool.and_self, guard_true, pure, Pure.pure]

private theorem evalPtrAdd_const_i8 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {blk : Block} {idx : Int} (hb : m.blocks b = some blk)
    (hlo : 0 ≤ off.toInt + idx) (hhi : off.toInt + idx ≤ blk.size) :
    evalPtrAdd strict tags m (.ptr b off) (.const_ (.int .i8)) idx =
      some (.ptr b (Int64.ofInt (off.toInt + idx))) := by
  have hsz : (max 1 (sizeofTy tags (.const_ (.int .i8))) : Int) = 1 := by
    simp [sizeofTy, IntKind.bytes]; decide
  unfold evalPtrAdd
  simp only [strict, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hb, hsz, Int.mul_one,
    bind, Option.bind, hlo, hhi, decide_true, Bool.and_self, guard_true, pure, Pure.pure]

private def bv8 (u : UInt8) : BitVec IntKind.i8.bits := u.toBitVec

private theorem decodeInt_i8_byte (u : UInt8) :
    Mem.decodeInt .i8 [.byte u] = some (bv8 u) := by
  unfold Mem.decodeInt
  have h1 : IntKind.i8.bytes = 1 := rfl
  simp only [h1, List.length_singleton, beq_self_eq_true, guard_true,
    Mem.decodeInt.go, Nat.shiftLeft_zero, Nat.zero_or, bind, Option.bind, pure, Pure.pure]
  apply congrArg some
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  change u.toBitVec.toNat % 2 ^ 8 = u.toBitVec.toNat
  exact Nat.mod_eq_of_lt u.toBitVec.isLt

private theorem encodeInt_i8 (v : BitVec IntKind.i8.bits) :
    Mem.encodeInt .i8 v = [.byte (UInt8.ofBitVec v)] := by
  have h1 : IntKind.i8.bits / 8 = 1 := rfl
  simp only [Mem.encodeInt, IntKind.bytes, h1, List.range_one, List.map_cons, List.map_nil,
    Nat.mul_zero, Nat.shiftRight_zero, List.cons.injEq, MemByte.byte.injEq, and_true]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  simp only [UInt8.ofNat, UInt8.toBitVec_ofBitVec, BitVec.toNat_ofNat]
  have hv : v.toNat < 256 := v.isLt
  change v.toNat % 256 % 256 = v.toNat
  omega

private theorem readVal_charSet (tags : TypeEnv) {m : Mem} (hcs : CharSetLive m)
    {idx : Nat} (hidx : idx < 63) :
    Sem.readVal tags m 1 (Int64.ofInt (idx : Int)) (.const_ (.int .i8)) =
      some (.int .i8 (bv8 ((EtCharSet.toUTF8[idx]?).getD 0))) := by
  obtain ⟨cblk, hc1, _, _, hcsz, hcbytes, _⟩ := hcs
  have hoff : (Int64.ofInt (idx : Int)).toInt = (idx : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  have halign : Mem.isAligned cblk (Int64.ofInt (idx : Int)) IntKind.i8.align = true :=
    isAligned_one (by omega)
  have hin : Mem.inBounds cblk (Int64.ofInt (idx : Int)) IntKind.i8.bytes = true := by
    rw [inBounds_iff]
    change 0 ≤ (Int64.ofInt (idx : Int)).toInt ∧ (Int64.ofInt (idx : Int)).toInt.toNat + 1 ≤ cblk.size
    rw [hoff, hcsz]
    omega
  have hrd : m.readBytes 1 (Int64.ofInt (idx : Int)) IntKind.i8.bytes =
      some [.byte ((EtCharSet.toUTF8[idx]?).getD 0)] := by
    rw [readBytes_of_bounds hc1 hin]
    have h1 : IntKind.i8.bytes = 1 := rfl
    simp only [h1, List.range_one, List.map_cons, List.map_nil, Nat.add_zero, hoff,
      Int.toNat_natCast, hcbytes idx hidx]
  unfold Sem.readVal
  simp only [CTy.unqual, CTy.intKind?, hc1, halign, guard_true, hrd, bind, Option.bind,
    decodeInt_i8_byte, pure, Pure.pure]

private theorem writeVal_i8 {m : Mem} {b : BlockId} {off : Int64} {blk : Block}
    (hb : m.blocks b = some blk) (ho : 0 ≤ off.toInt) (v : BitVec IntKind.i8.bits) :
    writeVal m b off (.int .i8) (.int .i8 v) = m.writeBytes b off [.byte (UInt8.ofBitVec v)] := by
  have h1 : IntKind.i8.bytes = 1 := rfl
  have hofInt : BitVec.ofInt IntKind.i8.bits v.toInt = v := BitVec.ofInt_toInt
  unfold writeVal
  simp only [CTy.isConst, Bool.not_false, guard_true, hb, CTy.unqual, CTy.intKind?, IntKind.align,
    h1, isAligned_one ho, valAsInt?, IntKind.signed, ↓reduceIte, hofInt,
    encodeInt_i8, bind, Option.bind]

private theorem int64_ofInt_add_zero (off : Int64) :
    Int64.ofInt (off.toInt + ((0 : Nat) : Int)) = off := by
  change Int64.ofInt (off.toInt + 0) = off
  rw [Int.add_zero]
  cases off with
  | ofUInt64 u =>
    cases u with
    | ofBitVec bv =>
      change Int64.ofUInt64 (UInt64.ofBitVec (BitVec.ofInt 64 bv.toInt)) =
        Int64.ofUInt64 (UInt64.ofBitVec bv)
      rw [BitVec.ofInt_toInt]

private theorem strlenAt_go_of_prefix_nul (blk : Block) (start : Nat) (bs : List UInt8)
    (hsz : start + bs.length < blk.size)
    (hbytes : ∀ i < bs.length, blk.bytes (start + i) = .byte (bs[i]?.getD 0))
    (hnul : blk.bytes (start + bs.length) = .byte 0)
    (hnonnul : (0 : UInt8) ∉ bs) :
    ∀ k, k ≤ bs.length → Mem.strlenAt.go blk start (start + (bs.length - k)) = some bs.length := by
  intro k hk
  induction k with
  | zero =>
    rw [Nat.sub_zero, Mem.strlenAt.go]
    simp only [hsz, ↓reduceDIte, hnul, Nat.add_sub_cancel_left]
  | succ k' ih =>
    have hlt : bs.length - (k' + 1) < bs.length := by omega
    have hlt1 : start + (bs.length - (k' + 1)) < blk.size := by omega
    have hnz : bs[bs.length - (k' + 1)]?.getD 0 ≠ 0 := fun hz => by
      have heq : bs[bs.length - (k' + 1)] = 0 := by
        simpa [List.getElem?_eq_getElem hlt, Option.getD] using hz
      exact hnonnul (heq ▸ List.getElem_mem hlt)
    have hsub : start + (bs.length - (k' + 1)) + 1 = start + (bs.length - k') := by omega
    rw [Mem.strlenAt.go]
    simp only [hlt1, ↓reduceDIte, hbytes _ hlt]
    rw [hsub]
    exact ih (by omega)

private theorem strlenAt_of_prefix_nul {m : Mem} {b : BlockId} {off : Int64} {blk : Block}
    {bs : List UInt8} (hb : m.blocks b = some blk)
    (hin : Mem.inBounds blk off (bs.length + 1) = true)
    (hbytes : ∀ i < bs.length, blk.bytes (off.toInt.toNat + i) = .byte (bs[i]?.getD 0))
    (hnul : blk.bytes (off.toInt.toNat + bs.length) = .byte 0)
    (hnonnul : (0 : UInt8) ∉ bs) :
    m.strlenAt b off = some bs.length := by
  obtain ⟨h0, hlen⟩ := inBounds_iff.mp hin
  have hgo := strlenAt_go_of_prefix_nul blk off.toInt.toNat bs (by omega) hbytes hnul hnonnul
    bs.length (Nat.le_refl _)
  rw [Nat.sub_self, Nat.add_zero] at hgo
  unfold Mem.strlenAt
  have hle : off.toInt.toNat ≤ blk.size := by omega
  simp only [hb, h0, hle, decide_true, Bool.and_self, guard_true, bind, Option.bind]
  exact hgo

/-! ## 3. Bit-Manipulation Lemmas for `error_table_name_r` -/

private def bv64 (u : UInt64) : BitVec IntKind.u64.bits := u.toBitVec

private theorem bv64_toNat (u : UInt64) : (bv64 u).toNat = u.toNat := rfl

private theorem bitvec64_shr8 (u : UInt64) :
    BitVec.ofInt IntKind.u64.bits
      (valIntNum IntKind.u64.promote
        (BitVec.ofInt IntKind.u64.promote.bits (valIntNum IntKind.u64 (bv64 u)) >>>
          (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 8)).toNat)) =
      bv64 (u >>> 8) := by
  have h1 : BitVec.ofInt IntKind.u64.bits ((bv64 u).toNat : Int) = bv64 u := by
    apply BitVec.eq_of_toNat_eq
    change ((u.toBitVec.toNat : Int) % (2 ^ 64 : Int)).toNat = u.toBitVec.toNat
    have hlt : u.toBitVec.toNat < 2 ^ 64 := u.toBitVec.isLt
    omega
  change BitVec.ofInt IntKind.u64.bits
    (((BitVec.ofInt IntKind.u64.bits ((bv64 u).toNat : Int) >>> 8).toNat : Int)) = bv64 (u >>> 8)
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  have hlt : ((bv64 u) >>> 8).toNat < 2 ^ 64 := ((bv64 u) >>> 8).isLt
  change ((((bv64 u) >>> 8).toNat : Int) % (2 ^ 64 : Int)).toNat = (bv64 (u >>> 8)).toNat
  have hmod : (((bv64 u) >>> 8).toNat : Int) % (2 ^ 64 : Int) = ((bv64 u) >>> 8).toNat :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)
  rw [hmod, Int.toNat_natCast]
  rfl

private theorem et_slot_eval (num0 : UInt64) (rem : Nat) (h1 : 1 ≤ rem) (h4 : rem ≤ 4) :
    let iBv : BitVec IntKind.i32.bits := BitVec.ofInt IntKind.i32.bits ((rem : Int) - 1)
    let mulBv : BitVec IntKind.i32.bits := BitVec.ofInt IntKind.i32.bits 6 * iBv
    let shifted : BitVec IntKind.u64.bits := bv64 (num0 >>> 8) >>> mulBv.toInt.toNat
    let masked : BitVec IntKind.u64.bits := shifted &&& BitVec.ofInt IntKind.u64.bits 63
    iBv.toInt = (rem : Int) - 1 ∧
    mulBv.toInt = 6 * ((rem : Int) - 1) ∧
    0 ≤ mulBv.toInt ∧
    mulBv.toInt < 64 ∧
    IntKind.i32.minVal ≤ 6 * iBv.toInt ∧
    6 * iBv.toInt ≤ IntKind.i32.maxVal ∧
    masked.toNat = etSlot num0 (rem - 1) := by
  have hi : (BitVec.ofInt IntKind.i32.bits ((rem : Int) - 1)).toInt = (rem : Int) - 1 := by
    change (BitVec.ofInt 32 ((rem : Int) - 1)).toInt = (rem : Int) - 1
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hmul : (BitVec.ofInt IntKind.i32.bits 6 * BitVec.ofInt IntKind.i32.bits ((rem : Int) - 1)).toInt =
      6 * ((rem : Int) - 1) := by
    change (BitVec.ofInt 32 6 * BitVec.ofInt 32 ((rem : Int) - 1)).toInt = 6 * ((rem : Int) - 1)
    rw [BitVec.toInt_mul, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
    have h6 : (6 : Int).bmod (2 ^ 32) = 6 := by decide
    have hr : ((rem : Int) - 1).bmod (2 ^ 32) = (rem : Int) - 1 :=
      Int.bmod_eq_of_le (by omega) (by omega)
    rw [h6, hr]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  refine ⟨hi, hmul, by omega, by omega, by change -2147483648 ≤ _; omega,
    by change _ ≤ 2147483647; omega, ?_⟩
  rw [hmul]
  have hsh : (6 * ((rem : Int) - 1)).toNat = 6 * (rem - 1) := by omega
  rw [hsh]
  unfold etSlot
  have hmask : BitVec.ofInt IntKind.u64.bits 63 = (63 : UInt64).toBitVec := rfl
  rw [hmask]
  change ((num0 >>> 8).toBitVec >>> (6 * (rem - 1)) &&& (63 : UInt64).toBitVec).toNat =
    (((num0 >>> 8) >>> UInt64.ofNat (6 * (rem - 1))) &&& 63).toNat
  have hmod : (6 * (rem - 1)) % 64 = 6 * (rem - 1) := Nat.mod_eq_of_lt (by omega)
  have hshr : ((num0 >>> 8) >>> UInt64.ofNat (6 * (rem - 1))).toBitVec =
      (num0 >>> 8).toBitVec >>> (6 * (rem - 1)) := by
    change (num0 >>> 8).toBitVec >>> ((UInt64.ofNat (6 * (rem - 1))).toBitVec % 64#64) = _
    have hm : ((UInt64.ofNat (6 * (rem - 1))).toBitVec % 64#64).toNat = 6 * (rem - 1) := by
      simp [BitVec.toNat_umod, hmod]
    rw [BitVec.ushiftRight_eq', hm]
  rw [← hshr]
  rfl

/-! ## 4. Loop Invariant and Verification of `error_table_name_r` -/

private def etRegs (num0 : UInt64) (b : BlockId) (off : Int64) (rem : Nat) (chVal : Val) : RegEnv :=
  [("p", .ptr b (Int64.ofInt (off.toInt + (etPrefix num0 rem).length)), charPtrTy),
   ("i", .int .i32 (BitVec.ofInt IntKind.i32.bits ((rem : Int) - 1)), .int .i32),
   ("ch", chVal, .int .i64),
   ("outbuf", .ptr b off, charPtrTy),
   ("num", .int .u64 (bv64 (num0 >>> 8)), .int .u64)]

private def etMeas (s : SymState) : Nat :=
  match s.regs.lookup "i" with
  | some (.int .i32 iv, _) => (iv.toInt + 1).toNat
  | _ => 0

private def etInv (num0 : UInt64) (b : BlockId) (off : Int64) (s0 : SymState) (c : Nat) (s1 : SymState) : Prop :=
  c = etMeas s1 ∧ s1.stack = [] ∧ s1.os = s0.os ∧
  ∃ (rem : Nat) (chVal : Val) (blk : Block),
    rem ≤ 4 ∧
    s1.regs = etRegs num0 b off rem chVal ∧
    CharSetLive s1.mem ∧
    OutBufMutated s0.mem s1.mem b ∧
    s1.mem.blocks b = some blk ∧ blk.perm = .rw ∧ Mem.inBounds blk off 5 = true ∧
    ∀ j < (etPrefix num0 rem).length,
      blk.bytes (off.toInt.toNat + j) = .byte ((etPrefix num0 rem)[j]?.getD 0)

private def etCfg (num0 : UInt64) (b : BlockId) (off : Int64) : AnnConfig where
  loops := fun _ => some ⟨etInv num0 b off, etMeas⟩

private abbrev EtNameRPre (m : Mem) (_ : OSState) (args : List Val) : Prop :=
  CharSetLive m ∧
  ∃ (num : BitVec IntKind.u64.bits) (b : BlockId) (off : Int64),
    args = [.int .u64 num, .ptr b off] ∧ Writable m (.ptr b off) 5

private abbrev EtNameRPost (m : Mem) (os : OSState) (args : List Val)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧
  ∃ (num : BitVec IntKind.u64.bits) (b : BlockId) (off : Int64),
    args = [.int .u64 num, .ptr b off] ∧
    EtNameResult m' (UInt64.ofBitVec num) (.ptr b off) rv ∧
    OutBufMutated m m' b

private theorem etMeas_eq (num0 : UInt64) (b : BlockId) (off : Int64) (rem : Nat) (hrem : rem ≤ 4)
    (chVal : Val) (m : Mem) (os : OSState) :
    etMeas { regs := etRegs num0 b off rem chVal, stack := [], mem := m, os := os } = rem := by
  change ((BitVec.ofInt IntKind.i32.bits ((rem : Int) - 1)).toInt + 1).toNat = rem
  have hi : (BitVec.ofInt IntKind.i32.bits ((rem : Int) - 1)).toInt = (rem : Int) - 1 := by
    change (BitVec.ofInt 32 ((rem : Int) - 1)).toInt = (rem : Int) - 1
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [hi]
  omega

private theorem et_name_r_body (prog : Prog)
    (hcsLu : (prog.fnStatics "error_table_name_r" ++ prog.globalEnv).lookup "char_set" = some (1, charSetTy)) :
    ∀ (num0 : UInt64) (b : BlockId) (off : Int64),
      vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) etNameTU_fn_error_table_name_r
        (annotateCStmt (etCfg num0 b off) etNameTU_fn_error_table_name_r.body)
        (fun m _ args => args = [.int .u64 (bv64 num0), .ptr b off] ∧ CharSetLive m ∧ Writable m (.ptr b off) 5)
        (fun m os _ rv m' os' => os' = os ∧ EtNameResult m' num0 (.ptr b off) rv ∧
          OutBufMutated m m' b) := by
  intro num0 b off m os args _ _ ⟨hargs, hcs, hw⟩
  subst hargs
  obtain ⟨b0, off0, blk0, hptr, hb0, hp0, hin0⟩ := hw
  cases hptr
  dsimp only [etNameTU_fn_error_table_name_r, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    etCfg, fnEntryState, fnEntryPost, List.take_succ_cons, List.take_zero, List.length_cons,
    List.length_nil, List.contains, List.elem, List.any, Bool.false_eq_true, ↓reduceIte]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  refine ⟨(by simp [sizeofTy, ptrDiffLimit]; decide), (by simp [alignofTy]; decide),
    (by simp [sizeofTy, ptrDiffLimit]; decide), (by simp [alignofTy]; decide),
    (by simp [sizeofTy, ptrDiffLimit]), (by simp [alignofTy]),
    Or.inr ⟨b, off, rfl⟩, ?_⟩
  vc_unfold
  vc_unfold
  intro off' hoff'
  rw [hoff']
  refine ⟨⟨by decide, by decide⟩, ⟨_, rfl⟩, ?_⟩
  intro nv hnv
  constructor
  · -- Loop initialization (`i = 3`)
    vc_unfold
    vc_unfold
    refine ⟨⟨_, rfl⟩, ?_⟩
    intro iv hiv
    have hnum_eq : nv = bv64 (num0 >>> 8) := by
      rw [hnv]; rfl
    have hiv_eq : iv = BitVec.ofInt IntKind.i32.bits ((4 : Nat) - 1) := by
      rw [hiv]; decide
    have hp_eq : Int64.ofInt (off.toInt + (etPrefix num0 4).length) = off := by
      rw [etPrefix_four]; exact int64_ofInt_add_zero off
    have hregs : [("p", Val.ptr b off, charPtrTy), ("i", Val.int .i32 iv, .int .i32),
        ("ch", Val.undef, .int .i64), ("outbuf", Val.ptr b off, charPtrTy),
        ("num", Val.int .u64 nv, .int .u64)] =
        etRegs num0 b off 4 Val.undef := by
      simp only [etRegs, hnum_eq, hiv_eq, hp_eq]
    refine ⟨rfl, rfl, rfl, 4, Val.undef, blk0, Nat.le_refl _, hregs, hcs,
      outBufMutated_refl m b, hb0, hp0, hin0, fun j hj => by simp [etPrefix_four] at hj⟩
  · -- Loop step & exit
    intro c s1 hinv
    obtain ⟨hc, hstk, hos, rem, chVal, blk, hrem, hregs, hcs1, hmut1, hb1, hp1, hin1, hbytes1⟩ := hinv
    rcases s1 with ⟨r1, stk1, m1, os1⟩
    dsimp only at hc hstk hos hregs hcs1 hmut1 hb1 hp1 hin1 hbytes1
    rw [hstk, hos, hregs] at hc ⊢
    have hc_eq : c = rem := hc.trans (etMeas_eq num0 b off rem hrem chVal m1 os)
    rw [hc_eq]
    have hi_toInt : (BitVec.ofInt IntKind.i32.bits ((rem : Int) - 1)).toInt = (rem : Int) - 1 := by
      change (BitVec.ofInt 32 ((rem : Int) - 1)).toInt = (rem : Int) - 1
      rw [BitVec.toInt_ofInt]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    have h0_toInt : (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 := rfl
    dsimp only [etRegs]
    vc_unfold
    vc_unfold
    vc_unfold
    constructor
    · -- Loop body: `i >= 0` holds, so `1 ≤ rem ≤ 4`
      intro hge_ne
      have hge : 1 ≤ rem := by
        cases rem with
        | zero => exact False.elim (hge_ne (by decide))
        | succ _ => omega
      have hslot := et_slot_eval num0 rem hge hrem
      obtain ⟨_, _, hslot_lo, hslot_hi, hslot_min, hslot_max, hslot_val⟩ := hslot
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      refine ⟨⟨decide_eq_true (by change IntKind.i32.minVal ≤ 6 * _; exact hslot_min),
          decide_eq_true (by change 6 * _ ≤ IntKind.i32.maxVal; exact hslot_max)⟩,
        ⟨hslot_lo, hslot_hi⟩,
        ⟨by decide, by decide, by decide, by decide, by decide⟩,
        ⟨by decide, by decide⟩, ⟨_, rfl⟩, ?_⟩
      intro chBv hchBv
      have hch_toInt : chBv.toInt = (etSlot num0 (rem - 1) : Int) := by
        have hlt64 := etSlot_lt_64 num0 (rem - 1)
        have hmask63 : (BitVec.ofInt IntKind.i32.bits
            ((BitVec.ofInt IntKind.i32.bits 1).toInt * 2 ^ (BitVec.ofInt IntKind.i32.bits 6).toInt.toNat) -
            BitVec.ofInt IntKind.i32.bits 1).toInt = 63 := by decide
        rw [hchBv, hmask63]
        change (BitVec.ofInt 64 _).toInt = _
        rw [BitVec.toInt_ofInt]
        have hcast : ((bv64 (num0 >>> 8) >>>
            (BitVec.ofInt IntKind.i32.bits 6 * BitVec.ofInt IntKind.i32.bits ((rem : Int) - 1)).toInt.toNat &&&
            BitVec.ofInt IntKind.u64.bits 63).toNat : Int) = (etSlot num0 (rem - 1) : Int) :=
          congrArg Nat.cast hslot_val
        rw [hcast]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      have hdec_bv : BitVec.ofInt IntKind.i32.bits ((rem : Int) - 1) + BitVec.ofInt IntKind.i32.bits (-1) =
          BitVec.ofInt IntKind.i32.bits (((rem - 1 : Nat) : Int) - 1) := by
        rcases (by omega : rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4) with rfl | rfl | rfl | rfl <;> decide
      have hm1_toInt : (BitVec.ofInt IntKind.i32.bits (-1)).toInt = -1 := by decide
      vc_unfold
      vc_unfold
      constructor
      · -- `ch != 0`: emit `char_set[ch - 1]` and advance `p`
        intro hch_ne
        have hch_pos : etSlot num0 (rem - 1) ≠ 0 := by
          intro hz
          have hbv0 : chBv = 0 := by
            apply BitVec.eq_of_toInt_eq
            rw [hch_toInt, hz]; rfl
          exact hch_ne (by simp [hbv0])
        have hch_lt64 := etSlot_lt_64 num0 (rem - 1)
        have hidx_lt63 : etSlot num0 (rem - 1) - 1 < 63 := by omega
        have ⟨cblk, hc1, _, _, hcsz, _, _⟩ := hcs1
        have hlen_le := etPrefix_len_le num0 rem
        obtain ⟨hoff0, hblksz⟩ := inBounds_iff.mp hin1
        have hszLt := blk.sizeLt
        rw [ptrDiffLimit_val] at hszLt
        have hcur_toInt : (Int64.ofInt (off.toInt + (etPrefix num0 rem).length)).toInt =
            off.toInt + (etPrefix num0 rem).length :=
          int64_ofInt_toInt (by omega) (by omega)
        have hptr_p : evalPtrAdd strict prog.tags m1
            (.ptr b (Int64.ofInt (off.toInt + (etPrefix num0 rem).length))) (.int .i8) 1 =
            some (.ptr b (Int64.ofInt (off.toInt + ((etPrefix num0 rem).length + 1 : Nat)))) := by
          have hadd := evalPtrAdd_i8 (tags := prog.tags) hb1 (off := Int64.ofInt (off.toInt + (etPrefix num0 rem).length))
            (idx := 1) (by rw [hcur_toInt]; omega) (by rw [hcur_toInt]; omega)
          rw [hadd, hcur_toInt]
          congr 3
          omega
        have happ_p : applyBinary strict prog.tags m1 .add
            (.ptr b (Int64.ofInt (off.toInt + (etPrefix num0 rem).length))) (CTy.int .i8).ptr
            (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) =
            some (.ptr b (Int64.ofInt (off.toInt + ((etPrefix num0 rem).length + 1 : Nat))), (CTy.int .i8).ptr) := by
          unfold applyBinary
          have h1 : (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 := by decide
          simp only [CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte, valAsInt?, IntKind.signed, h1, hptr_p,
            Option.map]
        have hptr_cs : evalPtrAdd strict prog.tags m1 (.ptr 1 0) (.const_ (.int .i8))
            ((chBv - BitVec.ofInt IntKind.i64.bits (BitVec.ofInt IntKind.i32.bits 1).toInt).toInt) =
            some (.ptr 1 (Int64.ofInt ((etSlot num0 (rem - 1) - 1 : Nat) : Int))) := by
          have hsub_toInt : (chBv - BitVec.ofInt IntKind.i64.bits (BitVec.ofInt IntKind.i32.bits 1).toInt).toInt =
              ((etSlot num0 (rem - 1) - 1 : Nat) : Int) := by
            rw [BitVec.toInt_sub, hch_toInt]
            have h1' : (BitVec.ofInt IntKind.i64.bits (BitVec.ofInt IntKind.i32.bits 1).toInt).toInt = 1 := by decide
            rw [h1']
            have heq : ((etSlot num0 (rem - 1) : Int) - 1) = ((etSlot num0 (rem - 1) - 1 : Nat) : Int) := by omega
            rw [heq]
            change ((etSlot num0 (rem - 1) - 1 : Nat) : Int).bmod (2 ^ 64) = _
            exact Int.bmod_eq_of_le (by omega) (by omega)
          rw [hsub_toInt]
          have hadd := evalPtrAdd_const_i8 (tags := prog.tags) hc1 (off := 0)
            (idx := ((etSlot num0 (rem - 1) - 1 : Nat) : Int))
            (by change 0 ≤ 0 + _; omega) (by change 0 + _ ≤ (cblk.size : Int); rw [hcsz]; omega)
          simpa using hadd
        have hread_cs := readVal_charSet prog.tags hcs1 hidx_lt63
        let outByte := (EtCharSet.toUTF8[etSlot num0 (rem - 1) - 1]?).getD 0
        have hin_w : Mem.inBounds blk (Int64.ofInt (off.toInt + (etPrefix num0 rem).length))
            ([.byte (UInt8.ofBitVec (bv8 outByte))] : List MemByte).length = true := by
          rw [inBounds_iff, hcur_toInt]
          change 0 ≤ off.toInt + (etPrefix num0 rem).length ∧
            (off.toInt + (etPrefix num0 rem).length).toNat + 1 ≤ blk.size
          omega
        obtain ⟨m2, hwr2⟩ := writeBytes_eq_some hb1 hp1 hin_w
        have hwrite_p : writeVal m1 b (Int64.ofInt (off.toInt + (etPrefix num0 rem).length))
            (.int .i8) (.int .i8 (bv8 outByte)) = some m2 := by
          rw [writeVal_i8 hb1 (by rw [hcur_toInt]; omega) (bv8 outByte)]
          exact hwr2
        have hmut12 := outBufMutated_of_writeBytes hwr2
        have hmut2 := outBufMutated_trans hmut1 hmut12
        have hcs2 := charSetLive_of_write hcs1 hb1 hp1 hmut12
        have hstep_pref : etPrefix num0 (rem - 1) = etPrefix num0 rem ++ [outByte] := by
          rw [etPrefix_step num0 rem hge hrem]
          simp [hch_pos, outByte]
        have hstep_len : (etPrefix num0 (rem - 1)).length = (etPrefix num0 rem).length + 1 := by
          rw [hstep_pref]; simp
        dsimp only [charPtrTy]
        vc_unfold
        vc_unfold
        vc_unfold
        rw [happ_p]
        vc_unfold
        refine ⟨Or.inr ⟨b, _, rfl⟩, ?_⟩
        intro off_p hoff_p
        rw [hoff_p, hcsLu]
        dsimp only [charSetTy, CTy.unqual, CTy.decay]
        have h1_64 : (BitVec.ofInt IntKind.i64.bits (BitVec.ofInt IntKind.i32.bits 1).toInt).toInt = 1 := by decide
        refine ⟨by decide,
          ⟨decide_eq_true (by rw [hch_toInt, h1_64]; change -9223372036854775808 ≤ _; omega),
           decide_eq_true (by rw [hch_toInt, h1_64]; change _ ≤ 9223372036854775807; omega)⟩, ?_⟩
        rw [hptr_cs]
        dsimp only
        rw [hread_cs]
        vc_unfold
        refine ⟨⟨cblk, hc1⟩, ⟨blk, hb1⟩, ?_⟩
        vc_unfold
        refine ⟨⟨_, rfl⟩, ?_⟩
        rw [hwrite_p]
        dsimp only
        refine ⟨⟨decide_eq_true (by rw [hi_toInt, hm1_toInt]; change -2147483648 ≤ _; omega),
          decide_eq_true (by rw [hi_toInt, hm1_toInt]; change _ ≤ 2147483647; omega)⟩, ⟨_, rfl⟩, ?_⟩
        intro iv' hiv'
        have hiv_eq : iv' = BitVec.ofInt IntKind.i32.bits (((rem - 1 : Nat) : Int) - 1) := by
          rw [hiv', hdec_bv]
        have hregs2 : [("p", Val.ptr b (Int64.ofInt (off.toInt + ((etPrefix num0 rem).length + 1 : Nat))), (CTy.int .i8).ptr),
            ("i", Val.int .i32 iv', .int .i32),
            ("ch", Val.int .i64 chBv, .int .i64),
            ("outbuf", Val.ptr b off, (CTy.int .i8).ptr),
            ("num", Val.int .u64 (bv64 (num0 >>> 8)), .int .u64)] =
            etRegs num0 b off (rem - 1) (Val.int .i64 chBv) := by
          simp only [etRegs, charPtrTy, hstep_len, hiv_eq]
        rw [hregs2, etMeas_eq num0 b off (rem - 1) (by omega)]
        refine ⟨by omega, (etMeas_eq num0 b off (rem - 1) (by omega) _ _ _).symm, rfl, rfl,
          rem - 1, Val.int .i64 chBv, _, by omega, rfl, hcs2, hmut2,
          writeBytes_blocks_eq hb1 hwr2, hp1, hin1, ?_⟩
        intro j hj
        rw [hstep_len] at hj
        dsimp only
        have hbase : (Int64.ofInt (off.toInt + (etPrefix num0 rem).length)).toInt.toNat =
            off.toInt.toNat + (etPrefix num0 rem).length := by
          rw [hcur_toInt]; omega
        by_cases hj_last : j = (etPrefix num0 rem).length
        · subst hj_last
          have hcond : (Int64.ofInt (off.toInt + (etPrefix num0 rem).length)).toInt.toNat ≤
              off.toInt.toNat + (etPrefix num0 rem).length ∧
              off.toInt.toNat + (etPrefix num0 rem).length <
              (Int64.ofInt (off.toInt + (etPrefix num0 rem).length)).toInt.toNat +
                ([MemByte.byte (UInt8.ofBitVec (bv8 outByte))] : List MemByte).length := by
            rw [hbase]; simp
          split
          · rw [hbase, Nat.sub_self, hstep_pref, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
            rfl
          · rename_i hnc
            exact False.elim (hnc hcond)
        · have hj_lt : j < (etPrefix num0 rem).length := by omega
          have hncond : ¬ ((Int64.ofInt (off.toInt + (etPrefix num0 rem).length)).toInt.toNat ≤
              off.toInt.toNat + j ∧
              off.toInt.toNat + j <
              (Int64.ofInt (off.toInt + (etPrefix num0 rem).length)).toInt.toNat +
                ([MemByte.byte (UInt8.ofBitVec (bv8 outByte))] : List MemByte).length) := by
            rw [hbase]; omega
          split
          · rename_i hc
            exact False.elim (hncond hc)
          · rw [hbytes1 j hj_lt, hstep_pref, List.getElem?_append_left hj_lt]
      · -- `ch == 0`: skip write, just decrement `i`
        intro hch_eq0
        have hch_zero : etSlot num0 (rem - 1) = 0 := by
          cases hslot_eq : etSlot num0 (rem - 1) with
          | zero => rfl
          | succ k =>
            have hne : chBv.toInt ≠ 0 := by
              rw [hch_toInt, hslot_eq]; omega
            exact False.elim (hch_eq0 (by simp [hne]; decide))
        have hstep_pref : etPrefix num0 (rem - 1) = etPrefix num0 rem := by
          rw [etPrefix_step num0 rem hge hrem]
          simp [hch_zero]
        vc_unfold
        vc_unfold
        refine ⟨⟨decide_eq_true (by rw [hi_toInt, hm1_toInt]; change -2147483648 ≤ _; omega),
          decide_eq_true (by rw [hi_toInt, hm1_toInt]; change _ ≤ 2147483647; omega)⟩, ⟨_, rfl⟩, ?_⟩
        intro iv' hiv'
        have hiv_eq : iv' = BitVec.ofInt IntKind.i32.bits (((rem - 1 : Nat) : Int) - 1) := by
          rw [hiv', hdec_bv]
        have hregs2 : [("p", Val.ptr b (Int64.ofInt (off.toInt + (etPrefix num0 rem).length)), charPtrTy),
            ("i", Val.int .i32 iv', .int .i32),
            ("ch", Val.int .i64 chBv, .int .i64),
            ("outbuf", Val.ptr b off, charPtrTy),
            ("num", Val.int .u64 (bv64 (num0 >>> 8)), .int .u64)] =
            etRegs num0 b off (rem - 1) (Val.int .i64 chBv) := by
          simp only [etRegs, hstep_pref, hiv_eq]
        rw [hregs2, etMeas_eq num0 b off (rem - 1) (by omega)]
        refine ⟨by omega, (etMeas_eq num0 b off (rem - 1) (by omega) _ _ _).symm, rfl, rfl,
          rem - 1, Val.int .i64 chBv, blk, by omega, rfl,
          hcs1, hmut1, hb1, hp1, hin1, ?_⟩
        rw [hstep_pref]
        exact hbytes1
    · -- Loop exit: `!(i >= 0)`, so `rem = 0`, write `'\0'` and return `outbuf`
      intro hlt_ge
      have hrem0 : rem = 0 := by
        cases rem with
        | zero => rfl
        | succ k =>
          rw [hi_toInt] at hlt_ge
          exact False.elim (hlt_ge (by simp; decide))
      subst hrem0
      have hpref0 : etPrefix num0 0 = etNameBytes num0 := etPrefix_zero num0
      have hlen_le4 : (etNameBytes num0).length ≤ 4 := by
        rw [← hpref0]; exact etPrefix_len_le num0 0
      obtain ⟨hoff0, hblksz⟩ := inBounds_iff.mp hin1
      have hszLt := blk.sizeLt
      rw [ptrDiffLimit_val] at hszLt
      have hcur_toInt : (Int64.ofInt (off.toInt + (etNameBytes num0).length)).toInt =
          off.toInt + (etNameBytes num0).length :=
        int64_ofInt_toInt (by omega) (by omega)
      have hin_nul : Mem.inBounds blk (Int64.ofInt (off.toInt + (etNameBytes num0).length))
          ([.byte (UInt8.ofBitVec (0 : BitVec IntKind.i8.bits))] : List MemByte).length = true := by
        rw [inBounds_iff, hcur_toInt]
        change 0 ≤ off.toInt + (etNameBytes num0).length ∧
          (off.toInt + (etNameBytes num0).length).toNat + 1 ≤ blk.size
        omega
      obtain ⟨m2, hwr2⟩ := writeBytes_eq_some hb1 hp1 hin_nul
      have hwrite_nul : writeVal m1 b (Int64.ofInt (off.toInt + (etNameBytes num0).length))
          (.int .i8) (.int .i8 0) = some m2 := by
        rw [writeVal_i8 hb1 (by rw [hcur_toInt]; omega) 0]
        exact hwr2
      have hmut2 := outBufMutated_trans hmut1 (outBufMutated_of_writeBytes hwr2)
      vc_unfold
      vc_unfold
      rw [hpref0]
      refine ⟨⟨blk, hb1⟩, ⟨0, rfl⟩, ?_⟩
      rw [hwrite_nul]
      dsimp only [SymState.exitFn, dropBlks]
      refine ⟨⟨rfl, b, off, _, rfl, writeBytes_blocks_eq hb1 hwr2, ?_, ?_, ?_, ?_⟩, hmut2⟩
      · rw [inBounds_iff]
        dsimp only
        exact ⟨hoff0, by omega⟩
      · intro j hj
        dsimp only
        have hbase : (Int64.ofInt (off.toInt + (etNameBytes num0).length)).toInt.toNat =
            off.toInt.toNat + (etNameBytes num0).length := by
          rw [hcur_toInt]; omega
        have hncond : ¬ ((Int64.ofInt (off.toInt + (etNameBytes num0).length)).toInt.toNat ≤
            off.toInt.toNat + j ∧
            off.toInt.toNat + j <
            (Int64.ofInt (off.toInt + (etNameBytes num0).length)).toInt.toNat +
              ([MemByte.byte (UInt8.ofBitVec (0 : BitVec IntKind.i8.bits))] : List MemByte).length) := by
          rw [hbase]; omega
        split
        · contradiction
        · rw [← hpref0] at hj ⊢
          exact hbytes1 j hj
      · dsimp only
        have hbase : (Int64.ofInt (off.toInt + (etNameBytes num0).length)).toInt.toNat =
            off.toInt.toNat + (etNameBytes num0).length := by
          rw [hcur_toInt]; omega
        have hcond : (Int64.ofInt (off.toInt + (etNameBytes num0).length)).toInt.toNat ≤
            off.toInt.toNat + (etNameBytes num0).length ∧
            off.toInt.toNat + (etNameBytes num0).length <
            (Int64.ofInt (off.toInt + (etNameBytes num0).length)).toInt.toNat +
              ([MemByte.byte (UInt8.ofBitVec (0 : BitVec IntKind.i8.bits))] : List MemByte).length := by
          rw [hbase]; simp
        split
        · rw [hbase, Nat.sub_self]; rfl
        · contradiction
      · apply strlenAt_of_prefix_nul (writeBytes_blocks_eq hb1 hwr2)
          (inBounds_iff.mpr (by dsimp only; exact ⟨hoff0, by omega⟩))
        · intro j hj
          dsimp only
          have hbase : (Int64.ofInt (off.toInt + (etNameBytes num0).length)).toInt.toNat =
              off.toInt.toNat + (etNameBytes num0).length := by
            rw [hcur_toInt]; omega
          have hncond : ¬ ((Int64.ofInt (off.toInt + (etNameBytes num0).length)).toInt.toNat ≤
              off.toInt.toNat + j ∧
              off.toInt.toNat + j <
              (Int64.ofInt (off.toInt + (etNameBytes num0).length)).toInt.toNat +
                ([MemByte.byte (UInt8.ofBitVec (0 : BitVec IntKind.i8.bits))] : List MemByte).length) := by
            rw [hbase]; omega
          split
          · contradiction
          · rw [← hpref0] at hj ⊢
            exact hbytes1 j hj
        · dsimp only
          have hbase : (Int64.ofInt (off.toInt + (etNameBytes num0).length)).toInt.toNat =
              off.toInt.toNat + (etNameBytes num0).length := by
            rw [hcur_toInt]; omega
          have hcond : (Int64.ofInt (off.toInt + (etNameBytes num0).length)).toInt.toNat ≤
              off.toInt.toNat + (etNameBytes num0).length ∧
              off.toInt.toNat + (etNameBytes num0).length <
              (Int64.ofInt (off.toInt + (etNameBytes num0).length)).toInt.toNat +
                ([MemByte.byte (UInt8.ofBitVec (0 : BitVec IntKind.i8.bits))] : List MemByte).length := by
            rw [hbase]; simp
          split
          · rw [hbase, Nat.sub_self]; rfl
          · contradiction
        · exact etNameBytes_no_nul num0

/-! ## 5. CallSpec for `error_table_name_r` and Verification of `error_table_name` -/

private theorem et_name_r_call_vc (prog : Prog)
    (hcsLu : (prog.fnStatics "error_table_name_r" ++ prog.globalEnv).lookup "char_set" = some (1, charSetTy))
    (num0 : UInt64) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) etNameTU_fn_error_table_name_r
      (annotateCStmt (etCfg num0 2 0) etNameTU_fn_error_table_name_r.body)
      (fun m _ args => args = [.int .u64 (bv64 num0), .ptr 2 0] ∧ CharSetLive m ∧ Writable m (.ptr 2 0) 5)
      (fun m os _ rv m' os' => os' = os ∧ EtNameResult m' num0 (.ptr 2 0) rv ∧
        OutBufMutated m m' 2) :=
  et_name_r_body prog hcsLu num0 2 0

private def etNameRSpec (prog : Prog)
    (hfn : prog.fns "error_table_name_r" = some etNameTU_fn_error_table_name_r)
    (hcsLu : (prog.fnStatics "error_table_name_r" ++ prog.globalEnv).lookup "char_set" = some (1, charSetTy))
    (num0 : UInt64) :
    CallSpec prog strict Libc.ExtStep :=
  CallSpec.of_vcFn_frame (SpecEnv.empty prog strict Libc.ExtStep) etNameTU_fn_error_table_name_r
    (annotateCStmt (etCfg num0 2 0) etNameTU_fn_error_table_name_r.body)
    (fun m _ args => args = [.int .u64 (bv64 num0), .ptr 2 0] ∧ CharSetLive m ∧ Writable m (.ptr 2 0) 5)
    (fun m os _ rv m' os' => os' = os ∧ EtNameResult m' num0 (.ptr 2 0) rv ∧
      OutBufMutated m m' 2)
    hfn (erase_annotateCStmt _ _)
    (fun p hp => by
      change p ∈ [⟨"num", .int .u64⟩, ⟨"outbuf", charPtrTy⟩] at hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · rfl
      · rw [List.mem_singleton] at hp'; subst p; rfl)
    (Or.inl rfl)
    (fun _ _ _ _ m1 m2 _ hnb heq ⟨hos, hres, hmut⟩ => by
      refine ⟨hos, ?_, ?_⟩
      · obtain ⟨hrv, b, off, blk, hptr, hb, hin, hbytes, hnul, hlen⟩ := hres
        refine ⟨hrv, b, off, blk, hptr, (heq b).trans hb, hin, hbytes, hnul, ?_⟩
        unfold Mem.strlenAt at hlen ⊢
        rw [heq b]
        exact hlen
      · exact ⟨Nat.le_trans hmut.1 hnb, fun x hx => (heq x).trans (hmut.2.1 x hx),
          fun blk hb => by
            obtain ⟨blk', hb', hs, ha, hp, hk, hba⟩ := hmut.2.2 blk hb
            exact ⟨blk', (heq 2).trans hb', hs, ha, hp, hk, hba⟩⟩)
    (fun bs _ habs hagree _ _ ⟨hargs, hcs, hw⟩ => by
      obtain ⟨cblk, hc1, hck, hcp, hcsz, hcbytes, hcnul⟩ := hcs
      have h1not : (1 : BlockId) ∉ bs := fun hm => by have hn := habs 1 hm; rw [hc1] at hn; cases hn
      obtain ⟨_, _, bblk, hptr, hb2, hbp, hin2⟩ := hw
      cases hptr
      have h2not : (2 : BlockId) ∉ bs := fun hm => by have hn := habs 2 hm; rw [hb2] at hn; cases hn
      exact ⟨hargs, ⟨cblk, (hagree 1 h1not).trans hc1, hck, hcp, hcsz, hcbytes, hcnul⟩,
        2, 0, bblk, rfl, (hagree 2 h2not).trans hb2, hbp, hin2⟩)
    (fun {m_clean m m' _ _ _ _} bs _ habs _ _ _ ⟨_, _, hw⟩ ⟨_, _, hmut⟩ => by
      obtain ⟨_, _, bblk, hptr, hb2, _, _⟩ := hw
      cases hptr
      have h2not : (2 : BlockId) ∉ bs := fun hm => by have hn := habs 2 hm; rw [hb2] at hn; cases hn
      refine ⟨hmut.1, ?_, ?_⟩
      · intro b hb blk hbm _
        have hne : b ≠ 2 := fun heq => h2not (heq ▸ hb)
        rw [hmut.2.1 b hne, hbm]
      · intro b blk hbm hstk
        by_cases hb2eq : b = 2
        · subst hb2eq
          obtain ⟨blk', hb', _, _, _, hk', _⟩ := hmut.2.2 blk hbm
          exact ⟨blk', hb', hk'.trans hstk⟩
        · exact ⟨blk, (hmut.2.1 b hb2eq).trans hbm, hstk⟩)
    (fun {m_clean m m_after _ _ _ _} bs hnb habs hagree _ _ ⟨_, _, hw⟩ ⟨hos, hres, hmut⟩ => by
      obtain ⟨_, _, bblk, hptr, hb2, _, _⟩ := hw
      cases hptr
      have h2not : (2 : BlockId) ∉ bs := fun hm => by have hn := habs 2 hm; rw [hb2] at hn; cases hn
      refine ⟨hos, ?_, ?_⟩
      · obtain ⟨hrv, b, off, blk, hptr2, hb, hin, hbytes, hnul, hlen⟩ := hres
        cases hptr2
        have hdrop2 : (dropBlks m_after bs).blocks 2 = m_after.blocks 2 :=
          dropBlks_blocks_not_mem _ _ h2not
        refine ⟨hrv, 2, 0, blk, rfl, hdrop2.trans hb, hin, hbytes, hnul, ?_⟩
        unfold Mem.strlenAt at hlen ⊢
        rw [hdrop2]
        exact hlen
      · refine ⟨by rw [dropBlks_nextBlock]; exact Nat.le_trans hnb hmut.1, ?_, ?_⟩
        · intro x hx
          by_cases hxb : x ∈ bs
          · rw [dropBlks_blocks_mem _ _ hxb, habs x hxb]
          · rw [dropBlks_blocks_not_mem _ _ hxb, hmut.2.1 x hx, hagree x hxb]
        · intro blk hcb
          have hmb : m.blocks 2 = some blk := (hagree 2 h2not).trans hcb
          obtain ⟨blk', hb', hs, ha, hp, hk, hba⟩ := hmut.2.2 blk hmb
          exact ⟨blk', (dropBlks_blocks_not_mem _ _ h2not).trans hb', hs, ha, hp, hk, hba⟩)
    (et_name_r_call_vc prog hcsLu num0)

private def etNameSpecs (prog : Prog)
    (hfn : prog.fns "error_table_name_r" = some etNameTU_fn_error_table_name_r)
    (hcsLu : (prog.fnStatics "error_table_name_r" ++ prog.globalEnv).lookup "char_set" = some (1, charSetTy))
    (num0 : UInt64) :
    SpecEnv prog strict Libc.ExtStep
  | "error_table_name_r" => some (etNameRSpec prog hfn hcsLu num0)
  | _ => none

private theorem et_name_body (prog : Prog)
    (hfnR : prog.fns "error_table_name_r" = some etNameTU_fn_error_table_name_r)
    (hpR : prog.fnProtos "error_table_name_r" =
      some (etNameTU_fn_error_table_name_r.retTy, [.int .u64, charPtrTy], false))
    (hcsLu : (prog.fnStatics "error_table_name_r" ++ prog.globalEnv).lookup "char_set" = some (1, charSetTy))
    (hbufLu : (prog.fnStatics "error_table_name" ++ prog.globalEnv).lookup "buf" = some (2, bufTy))
    (hrLu : (prog.fnStatics "error_table_name" ++ prog.globalEnv).lookup "error_table_name_r" = none)
    (noEnum : enumConst? prog.tags "error_table_name_r" = none)
    (num0 : UInt64) :
    vcFn prog strict (etNameSpecs prog hfnR hcsLu num0) etNameTU_fn_error_table_name
      (annotateCStmt {} etNameTU_fn_error_table_name.body)
      (fun m _ args => args = [.int .u64 (bv64 num0)] ∧ CharSetLive m ∧
        ∃ blk, m.blocks 2 = some blk ∧ blk.kind = .global ∧ blk.perm = .rw ∧ blk.size = 6)
      (fun m os _ rv m' os' => os' = os ∧ EtStaticResult m' num0 rv ∧
        OutBufMutated m m' 2) := by
  intro m os args _ _ ⟨hargs, hcs, bblk, hb2, hbk, hbp, hbsz⟩
  subst hargs
  dsimp only [etNameTU_fn_error_table_name, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.take_succ_cons, List.take_zero, List.length_cons,
    List.length_nil, List.contains, List.elem, List.any, Bool.false_eq_true, ↓reduceIte]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  simp only [hrLu, noEnum, hpR, Option.map_some, etNameSpecs, etNameRSpec,
    CallSpec.of_vcFn_frame]
  vc_unfold
  vc_unfold
  rw [hbufLu]
  vc_unfold
  have hco_eq : [Val.ptr 2 0,
      ofIntCast IntKind.u64 (if IntKind.u64.signed = true then (bv64 num0).toInt else ↑(bv64 num0).toNat)].reverse =
      [Val.int IntKind.u64 (bv64 num0), Val.ptr 2 0] := by
    have hnum : BitVec.ofNat IntKind.u64.bits (bv64 num0).toNat = bv64 num0 := by
      apply BitVec.eq_of_toNat_eq
      change num0.toBitVec.toNat % 2 ^ 64 = num0.toBitVec.toNat
      exact Nat.mod_eq_of_lt num0.toBitVec.isLt
    simp [ofIntCast, IntKind.signed, hnum]
  have hw2 : Writable m (.ptr 2 0) 5 :=
    ⟨2, 0, bblk, rfl, hb2, hbp, inBounds_iff.mpr ⟨by decide, by rw [hbsz]; decide⟩⟩
  refine ⟨rfl, rfl, rfl, ⟨hco_eq, hcs, hw2⟩, ?_⟩
  intro rv m' os' ⟨hos, hres, hmut⟩
  have hrv : rv = .ptr 2 0 := hres.1
  subst hrv
  vc_unfold
  obtain ⟨bblk', hb2', _, _, hbp', hbk', _⟩ := hmut.2.2 bblk hb2
  exact ⟨hos, ⟨2, bblk', rfl, hb2', hbk'.trans hbk, hbp'.trans hbp, hres⟩, hmut⟩

/-! ## 6. Top-Level Safety Theorem -/

theorem safety : Goal.safety := by
  refine ⟨init_exists, ?_⟩
  intro gb sb str eb prog env m0 os0 hi
  obtain ⟨hfnR, hpR, hfnN, hpN, hcsLu, hbufLu, hrLu, noEnum, hlg0, hsb2, hcsOf, hbufOf⟩ := init_facts hi
  refine ⟨hlg0, ?_⟩
  intro c hc m os args hlg hlen htyped hpre
  have contracts : Krb5.allContracts = [error_table_name_r_contract, error_table_name_contract] := rfl
  rw [contracts] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · -- `error_table_name_r`
    have h2 : args.length = 2 := hlen
    obtain ⟨v0, v1, rfl⟩ : ∃ a b, args = [a, b] := by
      cases args with
      | nil => simp at h2
      | cons a tl =>
        cases tl with
        | nil => simp at h2
        | cons b tl2 =>
          cases tl2 with
          | nil => exact ⟨a, b, rfl⟩
          | cons _ _ => simp at h2
    obtain ⟨num, rfl⟩ := htyped _ _ (List.Mem.head _)
    have hw : Writable m v1 5 := hpre
    obtain ⟨b, off, blk, rfl, hb, hp, hin⟩ := hw
    have hw' : Writable m (.ptr b off) 5 := ⟨b, off, blk, rfl, hb, hp, hin⟩
    have hcall : ∃ s, callState prog env m os "error_table_name_r" [.int .u64 num, .ptr b off] = some s := by
      unfold callState; rw [hpR]; exact ⟨_, rfl⟩
    obtain ⟨s, hs⟩ := hcall
    have wp := WPTerm.callState_of_vcFn (fn := etNameTU_fn_error_table_name_r)
      hfnR hpR rfl (erase_annotateCStmt _ _)
      (fun p hp_mem => by
        change p ∈ [⟨"num", .int .u64⟩, ⟨"outbuf", charPtrTy⟩] at hp_mem
        rcases List.mem_cons.mp hp_mem with rfl | hp'
        · rfl
        · rw [List.mem_singleton] at hp'; subst p; rfl)
      (Or.inr ⟨rfl, fun _ _ _ rv _ _ h => by
        obtain ⟨rfl, _⟩ := h.2.1; exact Or.inr ⟨b, off, rfl⟩⟩)
      (fun _ _ _ _ m1 m2 _ hnb eq ⟨hos, hres, hmut⟩ => by
        refine ⟨hos, ?_, ?_⟩
        · obtain ⟨hrv, b', off', blk', hptr', hb', hin', hbytes', hnul', hlen'⟩ := hres
          refine ⟨hrv, b', off', blk', hptr', (eq b').trans hb', hin', hbytes', hnul', ?_⟩
          unfold Mem.strlenAt at hlen' ⊢
          rw [eq b']
          exact hlen'
        · exact ⟨Nat.le_trans hmut.1 hnb, fun x hx => (eq x).trans (hmut.2.1 x hx),
            fun blk' hb' => by
              obtain ⟨blk'', hb'', hs', ha', hp', hk', hba'⟩ := hmut.2.2 blk' hb'
              exact ⟨blk'', (eq b).trans hb'', hs', ha', hp', hk', hba'⟩⟩)
      (et_name_r_body prog hcsLu (UInt64.ofBitVec num) b off) rfl
      (fun pv hpv => by
        change pv ∈ [(⟨"num", .int .u64⟩, .int .u64 num), (⟨"outbuf", charPtrTy⟩, .ptr b off)] at hpv
        rcases List.mem_cons.mp hpv with rfl | hp'
        · exact ⟨num, rfl⟩
        · rw [List.mem_singleton] at hp'; subst pv; exact Or.inr ⟨b, off, rfl⟩)
      ⟨rfl, hcsOf m hlg, hw'⟩ hs
    refine ⟨s, hs, wp.safe, wp.terminatesSafely, ?_⟩
    intro rv m' os' hr
    obtain ⟨_, hres, hmut⟩ := wp.post hr
    have hrv : ValHasCTy constCharPtrTy rv := by
      obtain ⟨rfl, _⟩ := hres; exact Or.inr ⟨b, off, rfl⟩
    refine ⟨hrv, hres, (outBufMutated_frame hmut).mono fun x hx => ?_,
      outBufMutated_libGlobals hlg hb hp hmut⟩
    subst hx
    exact Or.inl ⟨.ptr x off, List.Mem.head _, rfl⟩
  · -- `error_table_name`
    have h1 : args.length = 1 := hlen
    obtain ⟨v0, rfl⟩ : ∃ a, args = [a] := by
      cases args with
      | nil => simp at h1
      | cons a tl =>
        cases tl with
        | nil => exact ⟨a, rfl⟩
        | cons _ _ => simp at h1
    obtain ⟨num, rfl⟩ := htyped _ _ (List.Mem.head _)
    obtain ⟨bblk, hb2, hbk, hbp, hbsz⟩ := hbufOf m hlg
    have hcall : ∃ s, callState prog env m os "error_table_name" [.int .u64 num] = some s := by
      unfold callState; rw [hpN]; exact ⟨_, rfl⟩
    obtain ⟨s, hs⟩ := hcall
    have wp := WPTerm.callState_of_vcFn (fn := etNameTU_fn_error_table_name)
      hfnN hpN rfl (erase_annotateCStmt {} _)
      (fun p hp_mem => by
        change p ∈ [⟨"num", .int .u64⟩] at hp_mem
        rw [List.mem_singleton] at hp_mem; subst p; rfl)
      (Or.inr ⟨rfl, fun _ _ _ rv _ _ h => by
        obtain ⟨b', _, rfl, _⟩ := h.2.1; exact Or.inr ⟨b', 0, rfl⟩⟩)
      (fun _ _ _ _ m1 m2 _ hnb eq ⟨hos, hres, hmut⟩ => by
        refine ⟨hos, ?_, ?_⟩
        · obtain ⟨b', blk', rfl, hb', hk', hp', hrv', b'', off'', blk'', hptr'', hb'', hin'',
            hbytes'', hnul'', hlen''⟩ := hres
          refine ⟨b', blk', rfl, (eq b').trans hb', hk', hp', hrv', b'', off'', blk'', hptr'',
            (eq b'').trans hb'', hin'', hbytes'', hnul'', ?_⟩
          unfold Mem.strlenAt at hlen'' ⊢
          rw [eq b'']
          exact hlen''
        · exact ⟨Nat.le_trans hmut.1 hnb, fun x hx => (eq x).trans (hmut.2.1 x hx),
            fun blk' hb' => by
              obtain ⟨blk'', hb'', hs', ha', hp', hk', hba'⟩ := hmut.2.2 blk' hb'
              exact ⟨blk'', (eq 2).trans hb'', hs', ha', hp', hk', hba'⟩⟩)
      (et_name_body prog hfnR hpR hcsLu hbufLu hrLu noEnum (UInt64.ofBitVec num)) rfl
      (fun pv hpv => by
        change pv ∈ [(⟨"num", .int .u64⟩, .int .u64 num)] at hpv
        rw [List.mem_singleton] at hpv; subst pv; exact ⟨num, rfl⟩)
      ⟨rfl, hcsOf m hlg, bblk, hb2, hbk, hbp, hbsz⟩ hs
    refine ⟨s, hs, wp.safe, wp.terminatesSafely, ?_⟩
    intro rv m' os' hr
    obtain ⟨_, hres, hmut⟩ := wp.post hr
    have hrv : ValHasCTy constCharPtrTy rv := by
      obtain ⟨b', _, rfl, _⟩ := hres; exact Or.inr ⟨b', 0, rfl⟩
    refine ⟨hrv, hres, (outBufMutated_frame hmut).mono fun x hx => ?_,
      outBufMutated_libGlobals hlg hb2 hbp hmut⟩
    subst hx
    exact Or.inr ⟨rfl, hsb2⟩

end Krb5.Proof
