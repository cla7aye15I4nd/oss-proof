import Zlib.Proof.Deflate.Api.Prime.CopyBody
import Zlib.Proof.Deflate.LongestMatch
import Zlib.Proof.Trees.Build

/-!
# `deflatePrime` segment (b), one copy iteration `*to++ = *from++;`
(`Zlib.Proof.DeflateApiPrimeCopyIter`)

Byte-pointer post-increment with the `int` literal `1` (`applyBinary_bytef_add_one`), byte read
(`readVal_bytef_byte`) and byte write (`writeVal_bytef_byte`) inside `pending_buf`, and
`primeCopyBodySeg_holds`.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.TreesCore

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem applyBinary_bytef_add_one {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {o : Nat} (hb : m.blocks b = some blk) (ho : o + 1 ≤ blk.size) :
    Sem.applyBinary cfg tags m .add (.ptr b (Int64.ofNat o)) (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).ptr
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) =
      some (.ptr b (Int64.ofNat (o + 1)), (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).ptr) := by
  have hadd := lm_evalPtrAdd_u8 (cfg := cfg) (tags := tags) (el := .typedef "Bytef" (.typedef "Byte" (.int .u8)))
    (o := o) (d := 1) hb rfl (by omega) (by omega) (by omega)
  rw [show ((o : Int) + 1).toNat = o + 1 by omega] at hadd
  have h1b : (1#IntKind.i32.bits).toInt = 1 := by decide
  unfold Sem.applyBinary
  simp [CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.signed, hadd, h1b]

theorem readVal_bytef_byte {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {k : Nat} {u : UInt8}
    (hb : m.blocks b = some blk) (hk : k < blk.size) (hu : blk.bytes k = .byte u) :
    Sem.readVal tags m b (Int64.ofNat k) (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))) =
      some (.int .u8 (BitVec.ofNat 8 u.toNat)) := by
  have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hoff := int64_ofNat_toInt_dw (n := k) (by omega)
  have hnat : (Int64.ofNat k).toInt.toNat = k := by rw [hoff, Int.toNat_natCast]
  have hin : Mem.inBounds blk (Int64.ofNat k) 1 = true :=
    inBounds_iff.mpr ⟨by omega, by rw [hnat]; omega⟩
  have hrb : m.readBytes b (Int64.ofNat k) 1 = some [.byte u] := by
    rw [readBytes_of_bounds hb hin, hnat]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, Nat.add_zero, hu]
  have hal : Mem.isAligned blk (Int64.ofNat k) 1 = true := by simp [Mem.isAligned, hoff, Nat.mod_one]
  unfold Sem.readVal
  simp only [CTy.unqual, CTy.intKind?, IntKind.align, IntKind.bytes, hb, hal, guard_true, hrb,
    Mem.decodeInt, IntKind.bits, List.length_cons, List.length_nil, beq_self_eq_true,
    Mem.decodeInt.go, Nat.shiftLeft_zero, Nat.zero_or, Bind.bind, Option.bind, Pure.pure]

theorem writeVal_bytef_byte {m : Mem} {b : BlockId} {blk : Block} {off : Nat} (u : BitVec 8)
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw) (hoff_sz : off + 1 ≤ blk.size) (hoff_lt : off < 2 ^ 63) :
    ∃ m' blk', Sem.writeVal m b (Int64.ofNat off) (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8)))
        (.int .u8 u) = some m' ∧
      m'.nextBlock = m.nextBlock ∧ (∀ x, x ≠ b → m'.blocks x = m.blocks x) ∧ m'.blocks b = some blk' ∧
      BlockMetaEq blk blk' ∧ (∀ i, blk'.bytes i = if i = off then .byte (UInt8.ofNat u.toNat) else blk.bytes i) := by
  have hti : (Int64.ofNat off).toInt = (off : Int) := TreesBuild.int64_ofNat_toInt off hoff_lt
  have hal : Mem.isAligned blk (Int64.ofNat off) 1 = true := by simp [Mem.isAligned, hti, Nat.mod_one]
  have hin : Mem.inBounds blk (Int64.ofNat off) 1 = true := by
    unfold Mem.inBounds; rw [hti, Int.toNat_natCast]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hvi : Sem.valAsInt? (.int .u8 u) = some (.u8, (u.toNat : Int)) := rfl
  have hnc : (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).isConst = false := rfl
  have hk : (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).unqual = .int .u8 := rfl
  obtain ⟨m', hwr⟩ := writeVal_int_some hnc hk hb hrw hal hin hvi
  have hwb : m.writeBytes b (Int64.ofNat off) [.byte (UInt8.ofNat u.toNat)] = some m' := by
    have henc : Mem.encodeInt .u8 u = [.byte (UInt8.ofNat u.toNat)] := by
      unfold Mem.encodeInt; simp [IntKind.bytes, IntKind.bits, Nat.mod_eq_of_lt u.isLt]
    rw [← henc]; unfold Sem.writeVal at hwr; dsimp only [IntKind.align, IntKind.bytes, IntKind.bits] at hwr
    simpa only [hnc, Bool.not_false, guard_true, hb, hk, CTy.unqual, CTy.intKind?, hal, hvi,
      bind, Option.bind, bitVec_ofInt_toNat] using hwr
  have hblk' := writeBytes_blocks_eq hb hwb
  refine ⟨m', _, hwr, writeBytes_nextBlock hwb, fun x hne => writeBytes_blocks_ne hwb hne, hblk',
    BlockMetaEq.refl blk, fun i => ?_⟩
  dsimp only
  rw [hti, Int.toNat_natCast, List.length_singleton]
  by_cases hi : i = off
  · subst hi
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Nat.le_refl _, Nat.lt_succ_self _⟩), Nat.sub_self]
    simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; simp [hi]

set_option maxHeartbeats 12000000 in
theorem primeCopyBodySeg_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : PrimeCopyBodySeg h userExt := by
  intro kb s0 nn pb po pend j blk0 blk1 rest mm hs0 hblk0 hperm hj hpo hbnd hbytes hnext hother hblk1 hmeta
    hbytes1 hnn hk
  have hsz := blk0.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have hsz1 : blk1.size = blk0.size := hmeta.1
  have hperm1 : blk1.perm = .rw := hmeta.2.2.1.trans hperm
  obtain ⟨u, hu⟩ := hbytes j hj
  have hu1 : blk1.bytes (po + j) = .byte u := by
    rw [hbytes1]; split
    · omega
    · exact hu
  rw [show prCopyBodyAnn = AnnStmt.expr (CExpr.assign AssignOp.eq
      (CExpr.incDec IncDecOp.postInc (CExpr.var "to")).deref
      (CExpr.incDec IncDecOp.postInc (CExpr.var "from")).deref) from rfl]
  rw [vcStmtGen_expr_mk]
  dsimp only [prBytefP]
  dapi_steps
  bz_steps
  dapi_steps
  bz_steps
  rw [applyBinary_bytef_add_one hblk1 (by omega), applyBinary_bytef_add_one hblk1 (by omega)]
  bz_steps
  repeat (first
    | (apply And.intro (by decide))
    | (apply And.intro (by exact Or.inr ⟨_, _, rfl⟩)))
  refine ⟨⟨blk1, hblk1⟩, fun p hp => absurd hp List.not_mem_nil, ?_⟩
  dsimp only
  rw [readVal_bytef_byte hblk1 (by omega) hu1]
  dsimp only
  unfold vcAssignPlaceFinish
  refine ⟨⟨blk1, hblk1⟩, fun p hp => absurd hp List.not_mem_nil, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  bz_steps
  refine vcCast_of_pure (rv := .int .u8 (BitVec.ofNat 8 u.toNat))
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, valIntNum, IntKind.signed,
      BitVec.ofInt_natCast]) ?_
  obtain ⟨m', blk', hwr, hnb, hoth, hb', hmeta', hby'⟩ :=
    writeVal_bytef_byte (off := j) (BitVec.ofNat 8 u.toNat) hblk1 hperm1 (by omega) (by omega)
  refine ⟨⟨_, rfl⟩, ?_⟩
  rw [hwr]
  dsimp only
  have hX : BitVec.ofNat IntKind.u64.bits (pend - j) +
      BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt =
      BitVec.ofNat IntKind.u64.bits (pend - (j + 1)) := by
    rw [show (BitVec.ofInt IntKind.i32.bits (-1)).toInt = -1 by decide]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
      show IntKind.u64.bits = 64 from rfl,
      show ((-1 : Int) % ((2 ^ 64 : Nat) : Int)).toNat = 2 ^ 64 - 1 by decide]
    omega
  rw [hX]
  have hU : UInt8.ofNat (BitVec.ofNat 8 u.toNat).toNat = u := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt u.toNat_lt]; exact UInt8.ofNat_toNat
  apply hk
  refine ⟨?_, rfl, rfl, rfl, pb, po, pend, j + 1, blk0, rest, _, _, _, hs0, hblk0, hperm, by omega, hpo, hbnd, hbytes,
    rfl, hnb.trans hnext, fun b hb => (hoth b hb).trans (hother b hb), blk', hb', hmeta.trans hmeta', fun i => ?_⟩
  · show (BitVec.ofNat IntKind.u64.bits (pend - (j + 1))).toNat < nn
    rw [BitVec.toNat_ofNat, show IntKind.u64.bits = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [hby']
    by_cases hi : i = j
    · subst hi
      simp only [↓reduceIte, hU, show i < i + 1 from Nat.lt_succ_self i, hu]
    · simp only [hi, ↓reduceIte, hbytes1]
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte, show i < j + 1 by omega]
      · simp only [hij, ↓reduceIte, show ¬ i < j + 1 by omega]

/-- `ContractSafe` for `deflatePrime`, given the post-copy reset (`PrimeCopyExitSeg`). -/
theorem deflatePrime_safe_of_exit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hexit : PrimeCopyExitSeg h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflatePrime_contract :=
  deflatePrime_safe_of_body_exit h (primeCopyBodySeg_holds h userExt) hexit

end Zlib.Proof.DeflateApi
