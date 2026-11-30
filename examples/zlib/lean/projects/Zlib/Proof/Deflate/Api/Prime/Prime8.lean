import Zlib.Proof.Deflate.Api.Prime.Prime7

/-!
# `deflatePrime` loop body, `bi_valid += put` (`Zlib.Proof.DeflateApiPrime8`)

`primeBitsSeg_of` proves `PrimeBitsSeg` (statements after the `put` computation) from the remaining
segment `PrimeOrSeg`: the single statement
`s->bi_buf |= (ush)((value & ((1 << put) - 1)) << s->bi_valid);` stepped against a `BitStreamHeap`.
`s->bi_valid += put` uses `BitStreamHeap.vc_addSubEq_bi_valid`, the state before `_tr_flush_bits`
is lifted by `primeBits_coreTail` (segment (a)), and the rest is `primeFlushSeg_holds` (segment (d)).
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.TreesCore

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

noncomputable def prOrStmt (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match prBitsRest prog gEnv m0 os0 with
  | a :: _ => a
  | _ => .nop

noncomputable def prAddStmt (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match prBitsRest prog gEnv m0 os0 with
  | _ :: a :: _ => a
  | _ => .nop

noncomputable def prFlushHd (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match prFlushRest prog gEnv m0 os0 with
  | a :: _ => a
  | _ => .nop

noncomputable def prFlushTl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : List AnnStmt :=
  match prFlushRest prog gEnv m0 os0 with
  | _ :: r => r
  | _ => []

/-- Remaining segment: `s->bi_buf |= (ush)((value & ((1 << put) - 1)) << s->bi_valid);`
against a `BitStreamHeap` (`0 ≤ put`, `put + bi_valid ≤ 16`). -/
def PrimeOrSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (k : ContPost) (s : SymState) (mInit : Mem) (osInit : OSState) (stBid pbufBid : BlockId)
    (pbsz pend : Nat) (biBuf : BV16) (bvn : Nat) (b v p : BitVec IntKind.i32.bits) (needV strmPtr : Val),
    s.regs = prRegsP stBid b v (.int .i32 p) needV strmPtr →
    BitStreamHeap prog.tags mInit osInit s.mem s.os stBid pbufBid pbsz pend pend biBuf bvn [] →
    0 ≤ p.toInt → p.toInt + bvn ≤ 16 →
    (∀ (m' : Mem) (biBuf' : BV16),
      BitStreamHeap prog.tags mInit osInit m' s.os stBid pbufBid pbsz pend pend biBuf' bvn ["bi_buf"] →
      k.normal { s with mem := m' }) →
    vcStmtGen true prog zlibPointerConfig (primeSpecs h userExt).toContracts gEnv (.int .i32) k s
      (prOrStmt prog gEnv m0 os0)

set_option maxHeartbeats 12000000 in
theorem primeBitsSeg_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hor : PrimeOrSeg h userExt) :
    PrimeBitsSeg h userExt := by
  intro K' s0 n sb0 soff0 dw0 b v p needV bv mm hinv hbvr hpmin hk
  have hinv' := hinv
  obtain ⟨hn, _, _, sb, soff, dw, b', v', putV, needV', bv', pend, pbsz, hregs, hstrm, hlib, hdw, hsb, hpo, hsn,
    hbv, hpend, hpbsz, hbud, hb0, hb16, hmp⟩ := hinv'
  dsimp only at hn hregs hlib hdw hpo hsn hbv hpend hpbsz hmp
  have hstb : dw0.stBid = dw.stBid := by
    simpa [prRegsP, RegEnv.lookup] using congrArg (fun r => RegEnv.lookup r "s") hregs
  have hbb' : b = b' := by
    simpa [prRegsP, RegEnv.lookup] using congrArg (fun r => RegEnv.lookup r "bits") hregs
  have hvv : v = v' := by
    simpa [prRegsP, RegEnv.lookup] using congrArg (fun r => RegEnv.lookup r "value") hregs
  have hpp : Val.int IntKind.i32 p = putV := by
    simpa [prRegsP, RegEnv.lookup] using congrArg (fun r => RegEnv.lookup r "put") hregs
  have hnn : needV = needV' := by
    simpa [prRegsP, RegEnv.lookup] using congrArg (fun r => RegEnv.lookup r "need") hregs
  have hss : sb0 = sb ∧ soff0 = soff := by
    simpa [prRegsP, RegEnv.lookup] using congrArg (fun r => RegEnv.lookup r "strm") hregs
  subst hbb' hvv hpp hnn
  obtain ⟨rfl, rfl⟩ := hss
  rw [hstb]
  have e : bv' = bv := Option.some.inj (hbv.symm.trans (by rw [← hstb]; exact hbvr))
  subst e
  rcases hdw.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, bvi, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, r13, _,
      _, _, _, _, _, _, k7, k8, _, _, _, _, _, _, _, _, _, _, _⟩
  have ebv : bvi = bv' := Option.some.inj (r13.symm.trans hbv)
  subst ebv
  have hbvn := readNatField?_of_readIntField?_nonneg_pr hbv k7
  obtain ⟨biBuf, pblk, hne, hs0, hpb, hpendrv, hbb, hbvrv, hpblk, hprw, hsz, hple, hbvle, hlt63⟩ :=
    deflateCore_bitStream_setup h hdw.1 hpend hbvn hpbsz
  have sh := BitStreamHeap.init (os := s0.os) hne hs0 hpb hpendrv hbb hbvrv
    ⟨pblk, hpblk, hprw, hsz⟩ hple hbvle
  have hp0 : 0 ≤ p.toInt := by omega
  have hbwe : ((bvi + p.toInt).toNat : Int) = bvi + p.toInt := Int.toNat_of_nonneg (by omega)
  have hbvie : ((bvi.toNat : Nat) : Int) = bvi := Int.toNat_of_nonneg k7
  have hn' : n = 2 * b.toNat + (if 8 ≤ bvi then 1 else 0) := hn.trans (prMeas_eq (st := dw0.stBid) rfl (by rw [hstb]; exact hbv))
  have hcomp := internalStateSchemaComplete_of_init h
  obtain ⟨sblk0, hsblk0, _⟩ := hdw.1.2.1
  rw [show prBitsRest prog gEnv m0 os0 =
      prOrStmt prog gEnv m0 os0 :: prAddStmt prog gEnv m0 os0 :: prFlushHd prog gEnv m0 os0 ::
        prFlushTl prog gEnv m0 os0 from rfl]
  rw [vcStmtListGen_cons_mk]
  refine hor _ _ mm s0.os dw.stBid dw.pbufBid pbsz pend biBuf bvi.toNat b v p needV (.ptr sb0 soff0) rfl sh hp0
    (by omega) ?_
  intro m1 biBuf1 sh1
  dsimp only
  rw [vcStmtListGen_cons_mk]
  refine BitStreamHeap.vc_addSubEq_bi_valid (biValid' := (bvi + p.toInt).toNat) (delta := p.toInt) sh1 rfl rfl
    (Or.inl ⟨rfl, by rw [hbwe, hbvie]⟩) (by omega) ⟨by omega, by omega⟩ ?_ ?_
  · dapi_steps
    rw [show (prRegsP dw.stBid b v (Val.int IntKind.i32 p) needV (Val.ptr sb0 soff0)).lookup "put" =
        some (Val.int IntKind.i32 p, CTy.int IntKind.i32) from rfl]
    all_goals first
      | exact ⟨by decide, List.not_mem_nil, Val.noConfusion, rfl, rfl, rfl, rfl⟩
      | exact ⟨rfl, List.not_mem_nil, Val.noConfusion, rfl, rfl, rfl, rfl⟩
      | exact ⟨by decide, List.not_mem_nil, fun hc => by cases hc, rfl, rfl, rfl, rfl⟩
      | exact ⟨rfl, rfl, rfl, rfl⟩
      | exact ⟨rfl, rfl, rfl, by rw [BitVec.ofInt_toInt]⟩
      | (rw [vcVarCont_some]; exact ⟨rfl, rfl, rfl, rfl⟩)
      | (rw [vcVarCont_some]; exact ⟨rfl, rfl, rfl, by rw [BitVec.ofInt_toInt]⟩)
      | (simp only [vcVarCont_some]; exact ⟨rfl, rfl, rfl, rfl⟩)
      | simp [BitVec.ofInt_toInt]
  intro m2 sh2
  dsimp only
  have hct := primeBits_coreTail h hdw.1 hdw.2.toRestTail hsb sh2
    (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with rfl | rfl <;> simp)
    hpbsz hpend (fun hlt => absurd hlt (Nat.lt_irrefl _)) (fun hlt => absurd hlt (Nat.lt_irrefl _))
    (fun _ => hpo) (fun _ => by omega) (fun _ => by omega) (fun hm => by simp at hm)
  have hbv_i : (BitVec.ofInt IntKind.i32.bits (((bvi + p.toInt).toNat : Nat) : Int)).toInt =
      (((bvi + p.toInt).toNat : Nat) : Int) := by
    rw [BitVec.toInt_ofInt, show (2:Nat) ^ IntKind.i32.bits = 4294967296 from rfl]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hbvI : readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "bi_valid" =
      some (((bvi + p.toInt).toNat : Nat) : Int) := by
    unfold readIntField?
    rw [sh2.sAt.readField?_eq rfl fd_bi_valid (by vc_field_vals_tac)]
    simp only [bind, Option.bind, hbv_i]
  have hbvN : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "bi_valid" =
      some (bvi + p.toInt).toNat := by
    have := readNatField?_of_readIntField?_nonneg_pr hbvI (Int.natCast_nonneg _)
    first | rwa [Int.toNat_natCast] at this | rwa [Int.toNat_ofNat] at this
  have hpend_lt64 : pend < 2 ^ 64 := by have := sh2.pendLe; have := sh2.pbszLt; omega
  have hpend2 : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "pending" = some pend := by
    unfold readNatField?
    rw [sh2.sAt.readField?_eq rfl fd_pending (by vc_field_vals_tac)]
    simp [IntKind.signed, IntKind.bits, Nat.mod_eq_of_lt hpend_lt64]
  have hun : ∀ fld, fld ∉ (["bi_valid", "bi_buf"] : List String) →
      readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => sh2.readField?_unchanged hcomp hsblk0 hf
  have hpo2 := (hun "pending_out" (by decide)).trans hpo
  have hsn2 : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
    unfold readNatField?; rw [hun "sym_next" (by decide)]; exact hsn
  have hpbsz2 : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbsz := by
    unfold readNatField?; rw [hun "pending_buf_size" (by decide)]; exact hpbsz
  have heff : LocalEffect mm m2 s0.os s0.os [] (fun b => b ∈ dw.ownedList) (fun _ => False) (fun _ => False) :=
    sh2.eff_blocks.mono (fun _ _ h => h) (fun _ h => h)
      (fun x hx => by
        rcases hx with rfl | ⟨hlt, _⟩
        · simp [DeflateWitness.ownedList]
        · exact absurd hlt (Nat.lt_irrefl _))
      (fun _ h => h)
  exact primeFlushSeg_holds h userExt K' s0 n sb0 soff0 dw b v p needV bvi (bvi + p.toInt).toNat pend pbsz mm m2
    hstrm hmp hdw heff hun (sh2.libGlobalsOk hlib) hct.1 hct.2 hsb hpo2 hsn2 hbvN hpend2 hpbsz2 hbwe (by omega)
    (by rw [hbwe]; omega) hp0 hpmin hb16 hn' hk

/-- `ContractSafe` for `deflatePrime`, given segment (b) (`PrimeCopySeg`) and the
`s->bi_buf |= …` statement (`PrimeOrSeg`). -/
theorem deflatePrime_safe_of_or {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hcopy : ∃ annA : AnnStmt, annA.erase = prCopyC ∧ PrimeCopySeg h userExt annA)
    (hor : PrimeOrSeg h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflatePrime_contract :=
  deflatePrime_safe_of_bits h hcopy (primeBitsSeg_of h userExt hor)

end Zlib.Proof.DeflateApi
