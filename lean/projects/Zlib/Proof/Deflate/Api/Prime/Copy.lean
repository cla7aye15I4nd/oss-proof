import Zlib.Proof.Deflate.Api.Prime.Or

/-!
# `deflatePrime` segment (b): the `pending_out != pending_buf` copy block
(`Zlib.Proof.DeflateApiPrimeCopy`)
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.TreesCore

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- Measure of `while (n--)`: the value of `n`. -/
def prCopyMeas (s : SymState) : Nat :=
  match s.regs.lookup "n" with
  | some (.int _ x, _) => x.toNat
  | _ => 0

/-- Invariant of `while (n--) *to++ = *from++;` after `k` copied bytes (relative to the loop-entry
state `s0`): `to = pending_buf + k`, `from = pending_buf + po + k`, `n = pend - k`, and
`pending_buf[i] = old[po + i]` for `i < k`, `old[i]` otherwise. -/
def prCopyInv : SymState → Nat → SymState → Prop := fun s0 c s1 =>
  c = prCopyMeas s1 ∧ s1.stack = s0.stack ∧ s1.os = s0.os ∧
  ∃ (pb : BlockId) (po pend k : Nat) (blk0 : Block) (rest : RegEnv) (tyN tyF tyT : CTy),
    s0.regs = ("n", .int .u64 (BitVec.ofNat IntKind.u64.bits pend), tyN) ::
      ("from", .ptr pb (Int64.ofNat po), tyF) :: ("to", .ptr pb 0, tyT) :: rest ∧
    s0.mem.blocks pb = some blk0 ∧ blk0.perm = .rw ∧ k ≤ pend ∧ 0 < po ∧ po + pend ≤ blk0.size ∧
    (∀ j < pend, ∃ u : UInt8, blk0.bytes (po + j) = .byte u) ∧
    s1.regs = ("n", .int .u64 (BitVec.ofNat IntKind.u64.bits (pend - k)), tyN) ::
      ("from", .ptr pb (Int64.ofNat (po + k)), tyF) :: ("to", .ptr pb (Int64.ofNat k), tyT) :: rest ∧
    s1.mem.nextBlock = s0.mem.nextBlock ∧ (∀ b, b ≠ pb → s1.mem.blocks b = s0.mem.blocks b) ∧
    ∃ blk1, s1.mem.blocks pb = some blk1 ∧ BlockMetaEq blk0 blk1 ∧
      ∀ i, blk1.bytes i = if i < k then blk0.bytes (po + i) else blk0.bytes i

def prCopyCfg : AnnConfig where
  loops := fun _ => some ⟨prCopyInv, prCopyMeas⟩

def prCopyAnn : AnnStmt := annotateCStmt prCopyCfg prCopyC

theorem prCopyAnn_erase : prCopyAnn.erase = prCopyC := erase_annotateCStmt prCopyCfg prCopyC

def prCopyBlockC : CStmt := match prCopyC with | .ifStmt _ t _ => t | _ => .nop
def prCopyBlockAnn : AnnStmt := (annotateCStmtAux prCopyCfg 0 1 prCopyBlockC).1

/-- Remaining part of segment (b): the inner copy block, entered with `pending_out = pending_buf + po`,
`0 < po`. -/
def PrimeCopyBlockSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (bits value : BitVec IntKind.i32.bits) (po : Nat),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw → sb ∉ dw.ownedList →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 →
    readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending_out" =
      some (.ptr dw.pbufBid (Int64.ofNat po)) → 0 < po → po < 2 ^ 63 →
    (∀ s1 : SymState, s1.regs = prRegs dw.stBid bits value (.ptr sb soff) → s1.stack = [] → s1.os = os →
      LibGlobalsOk prog gEnv m0 os0 s1.mem os → PrimeMid prog gEnv mc os sb soff dw s1.mem → K.normal s1) →
    vcStmtGen true prog zlibPointerConfig (primeSpecs h userExt).toContracts gEnv (.int .i32) K
      { regs := prRegs dw.stBid bits value (.ptr sb soff), stack := [], mem := mc, os := os } prCopyBlockAnn

set_option maxHeartbeats 12000000 in
theorem primeCopySeg_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hb : PrimeCopyBlockSeg h userExt) :
    PrimeCopySeg h userExt prCopyAnn := by
  intro K mc os sb soff dw bits value hlib hdw hsb hsn hk
  have hok_d := internalStateLayoutOK_of_init h
  rcases hdw.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po, pd, sn, se, ol, sl, mt, bb, bvi, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, pb1, pb2, pb3, pb4, pb5, pb6, pb7⟩
  rw [show prCopyAnn = AnnStmt.ifStmt
      (CExpr.binary BinOp.ne ((CExpr.var "s").arrow "pending_out") ((CExpr.var "s").arrow "pending_buf"))
      prCopyBlockAnn none from rfl]
  rw [vcStmtGen_ifStmt_none_mk]
  bz_steps
  try bz_rd
  bz_steps
  try bz_rd
  bz_steps
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hpo0 : 0 < po := by
      rcases Nat.eq_zero_or_pos po with h0 | h0
      · subst h0; exact absurd hc (by decide)
      · exact h0
    exact hb K mc os sb soff dw bits value po hlib hdw hsb hsn r4 hpo0 (by omega) hk
  · have hz : Int64.ofNat po = 0 := by
      by_cases hz : (Int64.ofNat po == 0) = true
      · exact eq_of_beq hz
      · exact absurd (by simp [hz, IntKind.bits]) hc
    rw [hz] at r4
    exact hk _ rfl rfl rfl hlib ⟨hdw, r4, hsn, Or.inl (MemBlocksUnchanged.refl _)⟩

/-- `ContractSafe` for `deflatePrime`, given the inner copy block (`PrimeCopyBlockSeg`). -/
theorem deflatePrime_safe_of_block {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hb : PrimeCopyBlockSeg h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflatePrime_contract :=
  deflatePrime_safe_of_copy h ⟨prCopyAnn, prCopyAnn_erase, primeCopySeg_of h userExt hb⟩

end Zlib.Proof.DeflateApi
