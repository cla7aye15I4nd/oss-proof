import Zlib.Proof.Deflate.Api.Prime.CopyBlock

/-!
# `deflatePrime` segment (b), `while (n--) *to++ = *from++;` (`Zlib.Proof.DeflateApiPrimeCopyLoop`)
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.TreesCore

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem int64_ofNat_toNat_pr (x : Nat) (hx : x < 2 ^ 63) : (Int64.ofNat x).toInt.toNat = x := by
  have h1 : (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  change (BitVec.ofNat 64 x).toInt.toNat = x
  rw [BitVec.toInt_eq_toNat_cond, h1, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; omega

noncomputable def prCopyBodyAnn : AnnStmt := match prWhileAnn with | .whileLoop _ b _ _ => b | _ => .nop

/-- One iteration of `*to++ = *from++;` (after `n--` with `n ≠ 0`). -/
def PrimeCopyBodySeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (kb : ContPost) (s0 : SymState) (nn : Nat) (pb : BlockId) (po pend j : Nat) (blk0 blk1 : Block)
    (rest : RegEnv) (mm : Mem),
    s0.regs = ("n", .int .u64 (BitVec.ofNat IntKind.u64.bits pend), .typedef "ulg" (.int .u64)) ::
      ("from", .ptr pb (Int64.ofNat po), prBytefP) :: ("to", .ptr pb 0, prBytefP) :: rest →
    s0.mem.blocks pb = some blk0 → blk0.perm = .rw → j < pend → 0 < po → po + pend ≤ blk0.size →
    (∀ i < pend, ∃ u : UInt8, blk0.bytes (po + i) = .byte u) →
    mm.nextBlock = s0.mem.nextBlock → (∀ b, b ≠ pb → mm.blocks b = s0.mem.blocks b) →
    mm.blocks pb = some blk1 → BlockMetaEq blk0 blk1 →
    (∀ i, blk1.bytes i = if i < j then blk0.bytes (po + i) else blk0.bytes i) → nn = pend - j →
    (∀ s3, prCopyMeas s3 < nn ∧ prCopyInv s0 (prCopyMeas s3) s3 → kb.normal s3) →
    vcStmtGen true prog zlibPointerConfig (primeSpecs h userExt).toContracts gEnv (.int .i32) kb
      { regs := ("n", .int .u64 (BitVec.ofNat IntKind.u64.bits (pend - j) +
            BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt), .typedef "ulg" (.int .u64)) ::
          ("from", .ptr pb (Int64.ofNat (po + j)), prBytefP) :: ("to", .ptr pb (Int64.ofNat j), prBytefP) :: rest,
        stack := s0.stack, mem := mm, os := s0.os } prCopyBodyAnn

/-- After the copy loop: `s->pending_out = s->pending_buf;` and the end of the block. -/
def PrimeCopyExitSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K' : ContPost) (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (bits value : BitVec IntKind.i32.bits) (po pend : Nat) (pblk blk1 : Block) (mm : Mem) (nv : BitVec IntKind.u64.bits),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw → sb ∉ dw.ownedList →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 →
    readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending_out" =
      some (.ptr dw.pbufBid (Int64.ofNat po)) → po < 2 ^ 63 →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending" = some pend →
    mc.blocks dw.pbufBid = some pblk →
    mm.nextBlock = mc.nextBlock → (∀ b, b ≠ dw.pbufBid → mm.blocks b = mc.blocks b) →
    mm.blocks dw.pbufBid = some blk1 → BlockMetaEq pblk blk1 →
    (∀ i, blk1.bytes i = if i < pend then pblk.bytes (po + i) else pblk.bytes i) →
    (∀ s', s'.regs.drop 3 = prRegs dw.stBid bits value (.ptr sb soff) → s'.regs.length = 9 → s'.stack = [] →
      s'.os = os → LibGlobalsOk prog gEnv m0 os0 s'.mem os → PrimeMid prog gEnv mc os sb soff dw s'.mem →
      K'.normal s') →
    vcStmtListGen true prog zlibPointerConfig (primeSpecs h userExt).toContracts gEnv (.int .i32) K'
      { regs := ("n", .int .u64 nv, .typedef "ulg" (.int .u64)) ::
          ("from", .ptr dw.pbufBid (Int64.ofNat (po + pend)), prBytefP) ::
          ("to", .ptr dw.pbufBid (Int64.ofNat pend), prBytefP) :: prRegs dw.stBid bits value (.ptr sb soff),
        stack := [], mem := mm, os := os } [prWriteAnn]

set_option maxHeartbeats 12000000 in
theorem primeCopyLoopSeg_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hbody : PrimeCopyBodySeg h userExt) (hexit : PrimeCopyExitSeg h userExt) : PrimeCopyLoopSeg h userExt := by
  intro K' mc os sb soff dw bits value po pend hlib hdw hsb hsn hpo hpo0 hpo63 hpend k hkn hK'
  rcases hdw.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po', pd, sn, se, ol, sl, mt, bb, bvi, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, pb1, pb2, pb3, pb4, pb5, pb6, pb7⟩
  have epo : po' = po := by
    have e := r4.symm.trans hpo
    injection e with e; injection e with _ e
    have := congrArg (fun x : Int64 => x.toInt.toNat) e
    simp only [int64_ofNat_toNat_pr po' (by omega), int64_ofNat_toNat_pr po hpo63] at this
    exact this
  subst epo
  have epd : pd = pend := Option.some.inj (r5.symm.trans hpend)
  subst epd
  rw [show prWhileAnn = AnnStmt.whileLoop (CExpr.incDec IncDecOp.postDec (CExpr.var "n")) prCopyBodyAnn
      prCopyInv prCopyMeas from rfl]
  refine vcStmtGen_whileLoop_intro ⟨rfl, rfl, rfl, dw.pbufBid, po', pd, 0, pblk, prRegs dw.stBid bits value (.ptr sb soff),
    _, _, _, rfl, pb1, pb3, Nat.zero_le _, hpo0, by omega, pb6, rfl, rfl, fun _ _ => rfl,
    pblk, pb1, BlockMetaEq.refl _, fun i => by simp⟩ ?_
  intro nn s1 hinv
  obtain ⟨hn, hstk, hos, pb, po2, pend2, j, blk0, rest, tyN, tyF, tyT, hs0, hblk0, hperm, hjle, hpo2, hbnd, hbytes,
    hregs1, hnext, hother, blk1, hblk1, hmeta, hbytes1⟩ := hinv
  have hsz := blk0.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have l_to := congrArg (fun r => RegEnv.lookup r "to") hs0
  have l_from := congrArg (fun r => RegEnv.lookup r "from") hs0
  have l_n := congrArg (fun r => RegEnv.lookup r "n") hs0
  simp [RegEnv.lookup] at l_to l_from
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
    Val.int.injEq, true_and, heq_eq_eq] at l_n
  have hrest : rest = prRegs dw.stBid bits value (.ptr sb soff) := by
    have := congrArg (fun r : RegEnv => r.drop 3) hs0
    simpa using this.symm
  obtain ⟨rfl, rfl⟩ := l_to
  obtain ⟨⟨_, hpo2e⟩, rfl⟩ := l_from
  obtain ⟨hpde, rfl⟩ := l_n
  subst hrest
  dsimp only at hblk0
  have eb : blk0 = pblk := Option.some.inj (hblk0.symm.trans pb1)
  subst eb
  have e2 : po2 = po' := by
    have := congrArg (fun x : Int64 => x.toInt.toNat) hpo2e
    simp only [int64_ofNat_toNat_pr po' (by omega), int64_ofNat_toNat_pr po2 (by omega)] at this
    exact this.symm
  subst e2
  have e3 : pend2 = pd := by
    have := congrArg BitVec.toNat hpde
    simp only [BitVec.toNat_ofNat, show IntKind.u64.bits = 64 from rfl] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this.symm
  subst e3
  rcases s1 with ⟨rr, ss, mm1, oo1⟩
  dsimp only at hregs1 hnext hother hblk1 hstk hos hn ⊢
  subst hregs1 hstk hos
  have hpj : (BitVec.ofNat IntKind.u64.bits (pend2 - j)).toNat = pend2 - j := by
    rw [BitVec.toNat_ofNat, show IntKind.u64.bits = 64 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have hnn : nn = pend2 - j := by rw [hn]; exact hpj
  dapi_steps
  refine ⟨⟨_, rfl⟩, fun hne => ?_, fun hz => ?_⟩
  · have hj : j < pend2 := by
      rcases Nat.lt_or_ge j pend2 with hlt | hge
      · exact hlt
      · exact absurd (by rw [show pend2 - j = 0 by omega]; rfl) hne
    refine hbody _ { regs := _, stack := [], mem := mc, os := oo1 } nn dw.pbufBid _ _ j _ blk1 _ mm1 rfl pb1 hperm hj hpo2 hbnd hbytes hnext hother hblk1
      hmeta hbytes1 hnn ?_
    exact fun _ hh => hh
  · have hj : j = pend2 := by
      have : pend2 - j = 0 := by
        have h0 : BitVec.ofNat IntKind.u64.bits (pend2 - j) = 0 := Classical.byContradiction hz
        have := congrArg BitVec.toNat h0; rw [hpj] at this; exact this
      omega
    subst hj
    exact hkn _ (hexit K' mc oo1 sb soff dw bits value _ _ _ blk1 mm1 _ hlib hdw hsb hsn hpo hpo63 hpend pb1 hnext
      hother hblk1 hmeta hbytes1 hK')

end Zlib.Proof.DeflateApi
