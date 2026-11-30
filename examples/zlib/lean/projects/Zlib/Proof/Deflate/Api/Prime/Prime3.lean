import Zlib.Proof.Deflate.Api.Prime.Prime2
import Zlib.Proof.Inflate.Auxiliary

/-!
# `deflatePrime` body VC, the `need` check (`Zlib.Proof.DeflateApiPrime3`)

`primeTailSeg_of` proves `PrimeTailSeg` for `need = (s->bi_valid + bits) >> 3;` and
`if (s->pending_buf_size - s->pending < (ulg)need) return Z_BUF_ERROR;` from the remaining
segment `PrimeLoopSeg` (the `do … while (bits)` loop and `return Z_OK`), which receives the
output budget `pending + (bi_valid + bits) / 8 ≤ pending_buf_size`.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

def prNeedC : CStmt := match prRestC with | _ :: a :: _ => a | _ => .nop
def prIfC : CStmt := match prRestC with | _ :: _ :: a :: _ => a | _ => .nop
def prNeedAnn : AnnStmt := (annotateCStmtAux {} 0 0 prNeedC).1
def prIfAnn : AnnStmt := (annotateCStmtAux {} 0 0 prIfC).1

def prRegsN (stBid : BlockId) (bits value : BitVec IntKind.i32.bits) (needV strmPtr : Val) : RegEnv :=
  [("need", needV, .int .i32),
   ("put", .undef, .int .i32),
   ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
   ("value", .int .i32 value, .int .i32),
   ("bits", .int .i32 bits, .int .i32),
   ("strm", strmPtr, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]

/-- Segments (c)/(d) proper: the `do … while (bits)` loop (with `_tr_flush_bits`) and `return Z_OK`. -/
def PrimeLoopSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (annL : List AnnStmt) : Prop :=
  ∀ (K : ContPost) (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (bits value : BitVec IntKind.i32.bits) (needV : Val) (bv : Int) (pend pbsz : Nat),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw → sb ∉ dw.ownedList →
    readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 →
    readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending" = some pend →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbsz →
    (pend : Int) + (bv + bits.toInt) / 8 ≤ pbsz →
    0 ≤ bits.toInt → bits.toInt ≤ 16 →
    (∀ (r : BitVec IntKind.i32.bits) (m' : Mem), LibGlobalsOk prog gEnv m0 os0 m' os →
      PrimeMutPost prog gEnv mc os (.ptr sb soff) m' → K.onReturn (.int .i32 r) m' os) →
    vcStmtListGen true prog zlibPointerConfig (primeSpecs h userExt).toContracts gEnv (.int .i32) K
      { regs := prRegsN dw.stBid bits value needV (.ptr sb soff), stack := [], mem := mc, os := os } annL

set_option maxHeartbeats 12000000 in
theorem primeTailSeg_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (annL : AnnStmt) (annTl : List AnnStmt) (hl : PrimeLoopSeg h userExt (annL :: annTl)) :
    PrimeTailSeg h userExt (prNeedAnn :: prIfAnn :: annL :: annTl) := by
  intro K mc os sb soff dw bits value hlib hdw hsb hpo hsn hb0 hb16 hret
  have hok_d := internalStateLayoutOK_of_init h
  rcases hdw.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po, pd, sn, se, ol, sl, mt, bb, bvi, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, pb1, pb2, pb3, pb4, pb5, pb6, pb7⟩
  have hbv_f := readField?_i32_of_readIntField?_is hok_d (by deflate_schema_field_tac) rfl r13
  obtain ⟨hpbs_lt, hpbs_f⟩ := Zlib.Proof.InflateAux.readField?_u64_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) rfl r2
  obtain ⟨hpd_lt, hpd_f⟩ := Zlib.Proof.InflateAux.readField?_u64_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) rfl r5
  dsimp only [prNeedAnn, prIfAnn, prNeedC, prIfC, prRestC, prBodyList, deflateTU_fn_deflatePrime,
    annotateCStmtAux, annotateCStmtListAux, prRegs]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  bz_steps
  bz_rd
  bz_steps
  have htoi : (BitVec.ofInt IntKind.i32.bits bvi).toInt = bvi := by
    simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have h3 : (BitVec.ofInt IntKind.i32.bits 3).toInt = 3 := by decide
  have hmin : IntKind.i32.minVal = -2147483648 := by decide
  have hmax : IntKind.i32.maxVal = 2147483647 := by decide
  refine ⟨⟨decide_eq_true (by rw [htoi, hmin]; omega), decide_eq_true (by rw [htoi, hmax]; omega)⟩,
    ⟨by rw [h3]; decide, by rw [h3]; decide⟩, ⟨_, rfl⟩, ?_⟩
  rw [h3]
  generalize hN : (BitVec.ofInt IntKind.i32.bits bvi + bits).sshiftRight (3 : Int).toNat = nbv
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  bz_steps
  bz_rd
  bz_steps
  bz_rd
  bz_steps
  have hadd : (BitVec.ofInt IntKind.i32.bits bvi + bits).toInt = bvi + bits.toInt := by
    rw [BitVec.toInt_add, htoi, show (2:Nat) ^ IntKind.i32.bits = 4294967296 from rfl]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hnbv : nbv.toInt = (bvi + bits.toInt) / 8 := by
    rw [← hN, BitVec.toInt_sshiftRight, hadd, Int.shiftRight_eq_div_pow]
    first | rfl | simp only [Int.reducePow]
  refine ⟨fun _ => ?_, fun hc => ?_⟩
  · dapi_steps
    first
      | exact ⟨⟨by decide, by decide⟩, hret _ mc hlib (Or.inl (MemBlocksUnchanged.refl mc))⟩
      | exact hret _ mc hlib (Or.inl (MemBlocksUnchanged.refl mc))
  · have hge : ¬ (((BitVec.ofNat IntKind.u64.bits pbs - BitVec.ofNat IntKind.u64.bits pd).toNat : Int) <
        ((BitVec.ofInt IntKind.u64.bits nbv.toInt).toNat : Int)) := by
      intro hlt; exact hc (by rw [ite_eq_left_of_eq_true _ _ (by simp only [decide_eq_true hlt])]; decide)
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofInt, hnbv] at hge
    have e64 : (2:Nat) ^ IntKind.u64.bits = 18446744073709551616 := rfl
    rw [e64] at hge
    exact hl K mc os sb soff dw bits value (.int .i32 nbv) bvi pd pbs hlib hdw hsb hpo hsn r13 r5 r2
      (by omega) hb0 hb16 hret

end Zlib.Proof.DeflateApi
