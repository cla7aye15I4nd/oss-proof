import Zlib.Proof.Deflate.Init.Init2Z
import Zlib.Proof.Deflate.WinHelpers

/-!
# `deflateInit2_` segment 6b building blocks (`Zlib.Proof.DeflateInit2Seg7a`): zero reads

Reads of state bytes that `deflateInit2_` never writes after the `memset` (`DZ`).
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

theorem d7_map_zero {bytes : Nat → MemByte} {o n : Nat}
    (hz : ∀ i < n, bytes (o + i) = .byte 0) :
    (List.range n).map (fun i => bytes (o + i)) = List.replicate n (.byte 0) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    exact hz i (by simpa using h1)

theorem d7_decode_zero (k : IntKind) : Mem.decodeInt k (List.replicate k.bytes (.byte 0)) = some 0 := by
  cases k <;> rfl

theorem d7_off (o : Nat) (ho : o < 2 ^ 62) : (Int64.ofInt ((0 : Int64).toInt + (o : Int))).toInt.toNat = o := by
  have h0 : (0 : Int64).toInt = 0 := by decide
  rw [h0, Int.zero_add]
  have : (Int64.ofInt (o : Int)).toInt = o := int64_ofInt_toInt (by omega) (by omega)
  rw [this, Int.toNat_natCast]

theorem d7_off_nonneg (o : Nat) (ho : o < 2 ^ 62) : 0 ≤ (Int64.ofInt ((0 : Int64).toInt + (o : Int))).toInt := by
  have h0 : (0 : Int64).toInt = 0 := by decide
  rw [h0, Int.zero_add]
  rw [int64_ofInt_toInt (by omega) (by omega)]; omega

/-- A never-written integer cell of the state block reads as `0`. -/
theorem d7_rv_at {tags : TypeEnv} {m : Mem} {st : BlockId} {blk : Block} {off : Int64} {o : Nat}
    {k : IntKind} {ty : CTy}
    (hb : m.blocks st = some blk) (hba : blk.baseAddr.toNat % 8 = 0) (hsz : 5968 ≤ blk.size)
    (hzb : ∀ i < 5968, dzIn i = false → blk.bytes i = .byte 0)
    (hoff : off.toInt.toNat = o) (hnn : 0 ≤ off.toInt)
    (hty : ty.unqual = .int k) (hka : 0 < k.align ∧ 8 % k.align = 0 ∧ o % k.align = 0)
    (hr : o + k.bytes ≤ 5968) (hnot : ∀ i < k.bytes, dzIn (o + i) = false) :
    Sem.readVal tags m st off ty = some (.int k 0) := by
  have hin : Mem.inBounds blk off k.bytes = true := by
    simp [Mem.inBounds, hoff, hnn]; omega
  have hal : Mem.isAligned blk off k.align = true := by
    simp only [Mem.isAligned, hoff, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨hnn, hka.1⟩, ?_⟩
    obtain ⟨_, h8, ho⟩ := hka
    have : k.align ∣ blk.baseAddr.toNat := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h8) (Nat.dvd_of_mod_eq_zero hba)
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add this (Nat.dvd_of_mod_eq_zero ho))
  have hrb := readBytes_of_bounds hb hin
  rw [hoff, d7_map_zero (fun i hi => hzb (o + i) (by omega) (hnot i hi))] at hrb
  unfold Sem.readVal
  rw [hty]
  simp [CTy.unqual, CTy.intKind?, hb, hal, hrb, d7_decode_zero]

theorem d7_rv_int {tags : TypeEnv} {m : Mem} {st : BlockId} {blk : Block} {o : Nat} {k : IntKind} {ty : CTy}
    (hb : m.blocks st = some blk) (hba : blk.baseAddr.toNat % 8 = 0) (hsz : 5968 ≤ blk.size)
    (hzb : ∀ i < 5968, dzIn i = false → blk.bytes i = .byte 0)
    (hty : ty.unqual = .int k) (hka : 0 < k.align ∧ 8 % k.align = 0 ∧ o % k.align = 0)
    (hr : o + k.bytes ≤ 5968) (hnot : ∀ i < k.bytes, dzIn (o + i) = false) :
    Sem.readVal tags m st (Int64.ofInt ((0 : Int64).toInt + (o : Int))) ty = some (.int k 0) :=
  d7_rv_at hb hba hsz hzb (d7_off o (by omega)) (d7_off_nonneg o (by omega)) hty hka hr hnot

theorem d7_rv_nat {tags : TypeEnv} {m : Mem} {st : BlockId} {blk : Block} {o : Nat} {k : IntKind}
    (hb : m.blocks st = some blk) (hba : blk.baseAddr.toNat % 8 = 0) (hsz : 5968 ≤ blk.size)
    (hzb : ∀ i < 5968, dzIn i = false → blk.bytes i = .byte 0)
    (hka : 0 < k.align ∧ 8 % k.align = 0 ∧ o % k.align = 0)
    (hr : o + k.bytes ≤ 5968) (hnot : ∀ i < k.bytes, dzIn (o + i) = false) :
    Sem.readVal tags m st (Int64.ofNat o) (.int k) = some (.int k 0) :=
  d7_rv_at hb hba hsz hzb (by rw [int64_ofNat_toInt_dw (by omega)]; simp)
    (by rw [int64_ofNat_toInt_dw (by omega)]; omega) rfl hka hr hnot

/-- A never-written pointer cell of the state block reads as `NULL`. -/
theorem d7_rv_ptr {tags : TypeEnv} {m : Mem} {st : BlockId} {blk : Block} {o : Nat} {ty t : CTy}
    (hb : m.blocks st = some blk) (hba : blk.baseAddr.toNat % 8 = 0) (hsz : 5968 ≤ blk.size)
    (hzb : ∀ i < 5968, dzIn i = false → blk.bytes i = .byte 0)
    (hty : ty.unqual = .ptr t) (ho : o % 8 = 0)
    (hr : o + 8 ≤ 5968) (hnot : ∀ i < 8, dzIn (o + i) = false) :
    Sem.readVal tags m st (Int64.ofInt ((0 : Int64).toInt + (o : Int))) ty = some .null := by
  have hoff := d7_off o (by omega)
  have hnn := d7_off_nonneg o (by omega)
  have hin : Mem.inBounds blk (Int64.ofInt ((0 : Int64).toInt + (o : Int))) 8 = true := by
    simp only [Mem.inBounds, hoff, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hnn, by omega⟩
  have hal : Mem.isAligned blk (Int64.ofInt ((0 : Int64).toInt + (o : Int))) 8 = true := by
    simp only [Mem.isAligned, hoff, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨hnn, by decide⟩, ?_⟩
    omega
  have hrb := readBytes_of_bounds hb hin
  rw [hoff, d7_map_zero (fun i hi => hzb (o + i) (by omega) (hnot i hi))] at hrb
  have e0 : ((0 : Int64).toInt + (o : Int)) = (o : Int) := by simp
  rw [e0] at hal hrb ⊢
  unfold Sem.readVal
  rw [hty]
  rw [show List.replicate 8 (MemByte.byte 0) = Mem.encodeNull from rfl] at hrb
  simp [hb, hal, hrb]

theorem d7_rnf0 {tags : TypeEnv} {m : Mem} {p : Val} {stg fld : String} {k : IntKind}
    (h : readField? tags m p stg fld = some (.int k 0)) : readNatField? tags m p stg fld = some 0 := by
  simp [readNatField?, h]

theorem d7_rif0 {tags : TypeEnv} {m : Mem} {p : Val} {stg fld : String} {k : IntKind}
    (h : readField? tags m p stg fld = some (.int k 0)) : readIntField? tags m p stg fld = some 0 := by
  simp [readIntField?, h]

theorem d7_rif {tags : TypeEnv} {m : Mem} {p : Val} {stg fld : String} {v : BitVec 32}
    (h : readField? tags m p stg fld = some (.int .i32 v)) : readIntField? tags m p stg fld = some v.toInt := by
  simp only [readIntField?, h, bind, Option.bind]; rfl

theorem d7_rnf32 {tags : TypeEnv} {m : Mem} {p : Val} {stg fld : String} {x : Nat}
    (h : readField? tags m p stg fld = some (.int .u32 (BitVec.ofNat 32 x))) (hx : x < 2 ^ 32) :
    readNatField? tags m p stg fld = some x := by
  simp [readNatField?, h, IntKind.signed, Nat.mod_eq_of_lt hx]

theorem d7_rnf64 {tags : TypeEnv} {m : Mem} {p : Val} {stg fld : String} {x : Nat}
    (h : readField? tags m p stg fld = some (.int .u64 (BitVec.ofNat 64 x))) (hx : x < 2 ^ 64) :
    readNatField? tags m p stg fld = some x := by
  simp [readNatField?, h, IntKind.signed, Nat.mod_eq_of_lt hx]

theorem d7_rnf8 {tags : TypeEnv} {m : Mem} {p : Val} {stg fld : String} {x : Nat}
    (h : readField? tags m p stg fld = some (.int .u8 (BitVec.ofNat 8 x))) (hx : x < 2 ^ 8) :
    readNatField? tags m p stg fld = some x := by
  simp [readNatField?, h, IntKind.signed, Nat.mod_eq_of_lt hx]

theorem d7_rf {tags : TypeEnv} {m : Mem} {st : BlockId} {fld : String} {fd : FieldDesc} {v : Val}
    (hok : StructLayoutOK tags internalStateSchema) (hf : internalStateSchema.field? fld = some fd)
    (hrv : Sem.readVal tags m st (Int64.ofInt ((0 : Int64).toInt + (fd.off : Int))) fd.ty = some v) :
    readField? tags m (.ptr st 0) "internal_state" fld = some v := by
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? tags (.structTy "internal_state") fld = some (fd.off, fd.ty) := by
    rw [← hname]; exact hok.fieldLayoutSome fd hmem
  unfold readField?
  simp only [hfl, bind, Option.bind]
  exact hrv

end Zlib.Proof
