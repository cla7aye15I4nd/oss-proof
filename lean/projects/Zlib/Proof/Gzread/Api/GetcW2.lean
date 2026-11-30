import Zlib.Proof.Gzread.Api.GetcW1
import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc12

/-! # `gzgetc`: the fast path `if (state->x.have) { x.have--; x.pos++; return *(x.next)++; }`
(`Zlib.Proof.GzreadApiGetcW2`)

The fast path needs `skip = 0` (then `x.pos + 1 + skip ≤ GZ_OFF_MAX` follows from the tight bound): this is the
invariant clause `skip ≠ 0 → x.have = 0` (`GzraSkipHaveClause`, the one named invariant-gap hypothesis). -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
  Zlib.Proof.GzreadPub
set_option maxRecDepth 200000

/-- The invariant clause "a pending skip implies an empty output buffer" for every `GZ_READ` handle state
(to be discharged by the clause added to `GzStateInv` in the spec pass). -/
def GzraSkipHaveClause (prog : Prog) (gEnv : Env) : Prop :=
  ∀ m (gw : GzWitness), GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 → GzrdSkipHaveOK prog.tags m gw.gzBid

theorem gzra_readVal_u8_of_byte {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {off : Int64}
    {u : UInt8} (hb : m.blocks b = some blk) (h0 : 0 ≤ off.toInt) (hin : Mem.inBounds blk off 1 = true)
    (hby : blk.bytes off.toInt.toNat = .byte u) :
    ∃ bv, Sem.readVal tags m b off (.int .u8) = some (.int .u8 bv) := by
  unfold Sem.readVal
  simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, pure, Pure.pure, hb]
  have hal : Mem.isAligned blk off IntKind.u8.align = true := isAligned_one h0
  simp only [hal, guard_true]
  have hbytes1 : IntKind.u8.bytes = 1 := rfl
  rw [hbytes1]
  have hrb := readBytes_of_bounds hb hin
  change m.readBytes b off 1 = some [blk.bytes (off.toInt.toNat + 0)] at hrb
  rw [hrb, Nat.add_zero, hby]
  simp [Mem.decodeInt, Mem.decodeInt.go, guard, bind, Option.bind, IntKind.bytes, IntKind.bits]
  exact ⟨_, rfl⟩

theorem gzra_vcBinary_ptr_add_1 {tags : TypeEnv} {m : Mem} {b : BlockId} {o : Nat} {blk : Block}
    (hb : m.blocks b = some blk) (hle : o + 1 ≤ blk.size) {K : Val → CTy → Prop}
    (hk : K (.ptr b (Int64.ofNat (o + 1))) (.ptr (.int .u8))) :
    vcBinary zlibPointerConfig tags m .add (.ptr b (Int64.ofNat o)) (.ptr (.int .u8))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) K := by
  change match Option.map (·, CTy.ptr (.int .u8)) (Sem.evalPtrAdd zlibPointerConfig tags m (.ptr b (Int64.ofNat o))
      (.int .u8) (BitVec.ofInt IntKind.i32.bits 1).toInt) with
    | some (rv, rt) => K rv rt | none => False
  have hm1 : (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 := by decide
  rw [hm1]
  unfold Sem.evalPtrAdd
  have hxo : (Int64.ofNat o).toInt = (o : Int) :=
    gzrp_i64_ofNat_toInt (Nat.lt_of_le_of_lt (Nat.le_of_succ_le hle) (gzrp_blk_size_lt blk))
  have hsz1 : (max 1 (sizeofTy tags (.int .u8)) : Int) = 1 := by rw [sizeofTy_int]; rfl
  have hg : (0 ≤ (o : Int) + 1 * 1 && (o : Int) + 1 * 1 ≤ ↑blk.size) = true := by simp; omega
  have hadd : Int64.ofInt ((o : Int) + 1 * 1) = Int64.ofNat (o + 1) := by
    have hc : (o : Int) + 1 * 1 = ↑(o + 1) := by omega
    rw [hc]; exact congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 _)
  simpa only [zlibPointerConfig, hb, hxo, hsz1, bind, Option.bind, guard, hg, pure, Pure.pure, Option.map, hadd,
    show ((1 : Int) == 0 && true) = false from rfl, Bool.false_eq_true, ↓reduceIte] using hk

end Zlib.Proof.GzreadApi
