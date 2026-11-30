import Zlib.Proof.Deflate.Api.Prime.Prime5

/-!
# `deflatePrime` loop body, the `put` computation (`Zlib.Proof.DeflateApiPrime6`)

`primeBodySeg_of` proves `PrimeBodySeg` for `put = Buf_size - s->bi_valid;` and
`if (put > bits) put = bits;` from the remaining segment `PrimeBitsSeg` (the `bi_buf` / `bi_valid`
update, `_tr_flush_bits(s)`, `value >>= put`, `bits -= put`), which receives
`put = min (16 - bi_valid) bits`.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

noncomputable def prBitsRest (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : List AnnStmt :=
  match (annotateCStmtAux (prCfg prog gEnv m0 os0) 1 0 prBodyC).1 with
  | .block (_ :: _ :: rest) => rest
  | _ => []

/-- Remaining loop-body segment: statements after the `put` computation. -/
def PrimeBitsSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K' : ContPost) (s0 : SymState) (n : Nat) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (b v p : BitVec IntKind.i32.bits) (needV : Val) (bv : Int) (mm : Mem),
    prInv prog gEnv m0 os0 s0 n
      { regs := prRegsP dw.stBid b v (.int .i32 p) needV (.ptr sb soff), stack := [], mem := mm, os := s0.os } →
    readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv →
    p.toInt = min (16 - bv) b.toInt →
    (∀ s2, PrimeBodyPost prog gEnv m0 os0 s0 n s2 → K'.normal s2) →
    vcStmtListGen true prog zlibPointerConfig (primeSpecs h userExt).toContracts gEnv (.int .i32) K'
      { regs := prRegsP dw.stBid b v (.int .i32 p) needV (.ptr sb soff), stack := [], mem := mm, os := s0.os }
      (prBitsRest prog gEnv m0 os0)

set_option maxHeartbeats 12000000 in
theorem primeBodySeg_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hbits : PrimeBitsSeg h userExt) :
    PrimeBodySeg h userExt := by
  intro k s0 n s1 hinv hk
  have hinv' := hinv
  obtain ⟨hn, hstk, hos, sb, soff, dw, b, v, putV, needV, bv, pend, pbsz, hregs, hstrm, hlib, hdw, hsb, hpo, hsn,
    hbv, hpend, hpbsz, hbud, hb0, hb16, hmp⟩ := hinv'
  rcases s1 with ⟨r, stk, mm, oo⟩
  dsimp only at hn hstk hos hregs hlib hdw hpo hsn hbv hpend hpbsz hmp ⊢
  subst hregs hstk hos
  have hok_d := internalStateLayoutOK_of_init h
  have hbv_f := readField?_i32_of_readIntField?_is hok_d (by deflate_schema_field_tac) rfl hbv
  dsimp only [annotateCStmtAux, prBodyC, prLoopC, prRestC, prBodyList, deflateTU_fn_deflatePrime, prCfg,
    annotateCStmtListAux, prRegsP]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  bz_steps
  bz_rd
  bz_steps
  rcases hdw.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, bvi, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, r13, _,
      _, _, _, _, _, _, k7, k8, _, _, _, _, _, _, _, _, _, _, _⟩
  have ebv : bvi = bv := Option.some.inj (r13.symm.trans hbv)
  subst ebv
  have htoi : (BitVec.ofInt IntKind.i32.bits bvi).toInt = bvi := by
    simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have h16 : (BitVec.ofInt IntKind.i32.bits 16).toInt = 16 := by decide
  have hmin : IntKind.i32.minVal = -2147483648 := by decide
  have hmax : IntKind.i32.maxVal = 2147483647 := by decide
  refine ⟨⟨decide_eq_true (by rw [h16, htoi, hmin]; omega), decide_eq_true (by rw [h16, htoi, hmax]; omega)⟩,
    ⟨_, rfl⟩, ?_⟩
  have hp0 : (BitVec.ofInt IntKind.i32.bits 16 - BitVec.ofInt IntKind.i32.bits bvi).toInt = 16 - bvi := by
    rw [BitVec.toInt_sub, h16, htoi, show (2:Nat) ^ IntKind.i32.bits = 4294967296 from rfl]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  generalize hP : BitVec.ofInt IntKind.i32.bits 16 - BitVec.ofInt IntKind.i32.bits bvi = p0 at hp0 ⊢
  have hK' : ∀ s2, PrimeBodyPost prog gEnv m0 os0 s0 n s2 →
      (fun s' : SymState => k.normal (s'.exitBlock 6 0)) s2 := by
    intro s2 hp2
    have hp2' := hp2
    obtain ⟨⟨_, hst2, _, sb2, soff2, dw2, b2, v2, put2, need2, _, _, _, hregs2, _⟩, _⟩ := hp2'
    rcases s2 with ⟨r2, stk2, mm2, oo2⟩
    dsimp only at hst2 hregs2 ⊢
    subst hst2 hregs2
    have e : ({ regs := prRegsP dw2.stBid b2 v2 put2 need2 (.ptr sb2 soff2), stack := [], mem := mm2, os := oo2 } :
        SymState).exitBlock 6 0 =
        { regs := prRegsP dw2.stBid b2 v2 put2 need2 (.ptr sb2 soff2), stack := [], mem := mm2, os := oo2 } := by
      simp [SymState.exitBlock, prRegsP]
    rw [e]; exact hk _ hp2
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  bz_steps
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hgt : p0.toInt > b.toInt := by
      by_cases hg : p0.toInt > b.toInt
      · exact hg
      · exact False.elim (hc (by simp [hg]))
    rw [vcStmtGen_expr_mk]
    bz_steps
    first
      | exact hbits _ s0 n sb soff dw b v b needV bvi mm
          ⟨by rw [hn]; rfl, rfl, rfl, sb, soff, dw, b, v, .int .i32 b, needV, bvi, pend, pbsz, rfl, hstrm, hlib, hdw,
            hsb, hpo, hsn, hbv, hpend, hpbsz, hbud, hb0, hb16, hmp⟩ hbv (by omega) hK'
      | exact ⟨⟨_, rfl⟩, hbits _ s0 n sb soff dw b v b needV bvi mm
          ⟨by rw [hn]; rfl, rfl, rfl, sb, soff, dw, b, v, .int .i32 b, needV, bvi, pend, pbsz, rfl, hstrm, hlib, hdw,
            hsb, hpo, hsn, hbv, hpend, hpbsz, hbud, hb0, hb16, hmp⟩ hbv (by omega) hK'⟩
  · have hng : ¬ p0.toInt > b.toInt := fun hg =>
      hc (by rw [ite_eq_left_of_eq_true _ _ (by simp only [decide_eq_true hg])]; decide)
    exact hbits _ s0 n sb soff dw b v p0 needV bvi mm
      ⟨by rw [hn]; rfl, rfl, rfl, sb, soff, dw, b, v, .int .i32 p0, needV, bvi, pend, pbsz, rfl, hstrm, hlib, hdw,
        hsb, hpo, hsn, hbv, hpend, hpbsz, hbud, hb0, hb16, hmp⟩ hbv (by omega) hK'

/-- `ContractSafe` for `deflatePrime`, given segment (b) (`PrimeCopySeg`) and the loop-body
statements after the `put` computation (`PrimeBitsSeg`). -/
theorem deflatePrime_safe_of_bits {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hcopy : ∃ annA : AnnStmt, annA.erase = prCopyC ∧ PrimeCopySeg h userExt annA)
    (hbits : PrimeBitsSeg h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflatePrime_contract :=
  deflatePrime_safe_of_segs h hcopy (primeBodySeg_of h userExt hbits)

end Zlib.Proof.DeflateApi
