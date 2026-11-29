import Zlib.Proof.DeflateBlocksRleScanPre

/-!
# `deflate_rle` scan guard `prev == *++scan && prev == *++scan && prev == *++scan`
(`Zlib.Proof.DeflateBlocksRleGuard`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem huffMidS_setScratch {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {sc : List String}
    {s0 : SymState} {n : Nat} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {x : String}
    {v v' : Val} {t : CTy}
    (h : HuffMidS sc prog gEnv m0 os0 s0 n { regs := r, stack := stk, mem := m, os := os })
    (hx : x ∈ sc) (hxb : x ≠ "bflush") (hxs : x ≠ "s") (hl : r.lookup x = some (v', t)) :
    HuffMidS sc prog gEnv m0 os0 s0 n { regs := r.set x v t, stack := stk, mem := m, os := os } := by
  obtain ⟨hos, hstk, hregs, ⟨vb, hb⟩, stB, fl, h1, h2, hpre, hcomp, hlk, hmeas, hhw, hty⟩ := h
  refine ⟨hos, hstk, fun y hy => ?_, ⟨vb, (RegEnv.lookup_set_ne r _ _ hxb).trans hb⟩, stB, fl, h1, h2, hpre, hcomp,
    hlk, ?_, hhw, scratchTyped_set hty hl⟩
  · have hne : x ≠ y := fun e => hy (e ▸ hx)
    exact (RegEnv.lookup_set_ne r _ _ hne).trans (hregs y hy)
  · unfold blockLoopMeas at hmeas ⊢
    dsimp only at hmeas ⊢
    rw [RegEnv.lookup_set_ne r _ _ hxs]; exact hmeas

theorem u32_rt_any_rl (x : BitVec 32) :
    valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 x)) = (x.toNat : Int) := by
  show ((BitVec.ofInt 32 (x.toNat : Int)).toNat : Int) = x.toNat
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem u32_of_u8_rl (v : BitVec 8) :
    valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u8 v)) = (v.toNat : Int) := by
  have hv := v.isLt
  show ((BitVec.ofInt 32 (v.toNat : Int)).toNat : Int) = v.toNat
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- `prev == *++scan` with `prev` and `scan` registers. -/
theorem rl_cmp_step {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mv : List String}
    {wb : BlockId} {wblk : Block} {o : Nat} {P : BitVec 32} {v : BitVec 8}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hp : r.lookup "prev" = some (.int .u32 P, .typedef "uInt" (.int .u32)))
    (hs : r.lookup "scan" = some (.ptr wb (Int64.ofNat o), rleBytePtrTyS))
    (hpm : "prev" ∉ mv) (hsm : "scan" ∉ mv)
    (hb : m.blocks wb = some wblk) (ho : o + 1 < wblk.size)
    (hrv : Sem.readVal prog.tags m wb (Int64.ofNat (o + 1)) bytefCTy_rl = some (.int .u8 v))
    (hK : ∀ c : Bool, (c = true ↔ P.toNat = v.toNat) →
      K (.int .i32 (if c = true then 1 else 0)) (.int .i32)
        { regs := r.set "scan" (.ptr wb (Int64.ofNat (o + 1))) rleBytePtrTyS, stack := stk, mem := m, os := os }
        ("scan" :: mv) []) :
    vcExprR prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv []
      (.binary .eq (.var "prev") (.deref (.incDec .preInc (.var "scan")))) K := by
  rw [vcExprR_binary_mk, vcExprR_var_mk, hp, vcVarCont_some]
  refine ⟨by decide, hpm, Val.noConfusion, ?_⟩
  rw [vcExprR_deref_mk, vcExprR_incDec_var_mk, hs, vcIncDecVarCont_some]
  refine ⟨hsm, Val.noConfusion, rfl, ?_⟩
  refine rl_vcBinary_ptrAdd (d := 1) (o' := o + 1) hb (by omega) (by decide) (by omega) (by omega)
    (by omega) ?_
  refine vcCast_of_pure (rv := .ptr wb (Int64.ofNat (o + 1)))
    (by simp [vcPureCast?, rleBytePtrTyS, CTy.unqual, CTy.isVoid, CTy.intKind?]) ?_
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun off' hoff' => ?_⟩
  subst hoff'
  dsimp only
  unfold vcReadDerefPlace
  dsimp only [bytefCTy_rl, CTy.unqual, CTy.decay]
  refine ⟨rfl, ⟨wblk, hb⟩, ?_⟩
  refine ⟨?_, ?_⟩
  · intro p hp; exact absurd hp (List.not_mem_nil)
  dsimp only [bytefCTy_rl] at hrv
  rw [hrv]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay]
  rw [show IntKind.u32.usualArith .u8 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_any_rl, u32_of_u8_rl]
  refine hK _ ?_
  unfold Sem.cmpOrd
  simp only [decide_eq_true_eq, beq_iff_eq]
  exact Int.ofNat_inj

def rleRunThenS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : AnnStmt :=
  match rleGuardIfS prog gEnv m0 os0 scanInv scanMeas with
  | .ifStmt _ t _ => t
  | _ => .nop

def rlCmpE : CExpr := .binary .eq (.var "prev") (.deref (.incDec .preInc (.var "scan")))

theorem rleGuardIf_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) :
    rleGuardIfS prog gEnv m0 os0 scanInv scanMeas =
      .ifStmt (.logAnd (.logAnd rlCmpE rlCmpE) rlCmpE) (rleRunThenS prog gEnv m0 os0 scanInv scanMeas) none := rfl

def rlScanP (wb : BlockId) (k : Nat) : Val := .ptr wb (Int64.ofNat k)

/-- Narrowed: the run after three matching bytes (`strend = ...; do {} while (...); match_length = ...`). -/
def RleRunVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 : SymState) (r : RegEnv) (m ma : Mem) (os : OSState) (n look ss : Nat) (stBid wb : BlockId)
    (flush : BitVec IntKind.i32.bits) (v0 : BitVec 8),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0S stBid flush → s0.stack = [] →
    HuffMidS rleScratch prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os } →
    BlkMut m ma stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
    Sem.readVal prog.tags ma stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 0) →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" = some look → 3 ≤ look →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss → 0 < ss →
    readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr wb 0) →
    (∀ j ≤ 3, Sem.readVal prog.tags ma wb (Int64.ofNat (ss - 1 + j)) bytefCTy_rl = some (.int .u8 v0)) →
    (∀ s2, s2.regs.length = r.length → s2.stack.length = 0 →
      RleScanned prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy K
      { regs := (((((r.set "scan" (rlScanP wb (ss - 1)) rleBytePtrTyS).set "prev"
          (.int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u8 v0))) (.typedef "uInt" (.int .u32))).set "scan"
          (rlScanP wb (ss - 1 + 1)) rleBytePtrTyS).set "scan" (rlScanP wb (ss - 1 + 1 + 1)) rleBytePtrTyS).set "scan"
          (rlScanP wb (ss - 1 + 1 + 1 + 1)) rleBytePtrTyS),
        stack := [], mem := ma, os := os }
      (rleRunThenS prog gEnv m0 os0 scanInv scanMeas)

theorem u8_of_P_rl (v0 v1 : BitVec 8)
    (h : (BitVec.ofInt IntKind.u32.bits (valIntNum .u8 v0)).toNat = v1.toNat) : v1 = v0 := by
  have hv := v0.isLt
  have e : (BitVec.ofInt IntKind.u32.bits (valIntNum .u8 v0)).toNat = v0.toNat := by
    show (BitVec.ofInt 32 (v0.toNat : Int)).toNat = v0.toNat
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact BitVec.eq_of_toNat_eq (by omega)

theorem rleGuardVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (hR : RleRunVC prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas) :
    RleGuardVC prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas := by
  intro K s0 r m ma os n look ss stBid wb flush v0 hl1 hl2 hr0 hs0 hmid hbm hrd hlk h3 hss h0 hwin hv0 hN
  have hmid0 := hmid
  obtain ⟨_, _, hregs, _, stBid', flush', hl1', hl2', hpre, _, _, _, ⟨⟨ssH, hwH, rssH, rhwH, hhw⟩, _⟩, hty⟩ := hmid0
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hpre rssH rhwH hty
  have essH : ssH = ss := Option.some.inj (rssH.symm.trans hss)
  subst essH
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8,
    w9, w10, w11, w12, w13, w14, w15, _hh,
    bsS, mlS, pmS, maS, ssS, msS, lkS, plS, mcS, mlzS, gmS, nmS, insS, slS, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, wbk, wbytes⟩
  obtain ⟨wblk', hwb', _, _, hwsz, _⟩ := w11
  rw [wbk] at hwb'; cases hwb'
  have ewb := hwin.symm.trans w10
  simp only [Option.some.injEq, Val.ptr.injEq, and_true] at ewb
  subst ewb
  have ehw : hwS = hwH := Option.some.inj (q15.symm.trans rhwH)
  have ess : ssS = ssH := Option.some.inj (q5.symm.trans hss)
  subst ehw ess
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hwbA : ma.blocks dw.winBid = some wblk := (hbm.otherEq _ (fun e => hnd.1.1 e.symm)).trans wbk
  obtain ⟨u1, hu1⟩ := wbytes (ssS) (by omega)
  obtain ⟨u2, hu2⟩ := wbytes (ssS + 1) (by omega)
  obtain ⟨u3, hu3⟩ := wbytes (ssS + 2) (by omega)
  obtain ⟨v1, hv1⟩ := hb_readVal_u8 (tags := prog.tags) (ty := bytefCTy_rl) rfl hwbA (by omega) hu1
  obtain ⟨v2, hv2⟩ := hb_readVal_u8 (tags := prog.tags) (ty := bytefCTy_rl) rfl hwbA (by omega) hu2
  obtain ⟨v3, hv3⟩ := hb_readVal_u8 (tags := prog.tags) (ty := bytefCTy_rl) rfl hwbA (by omega) hu3
  -- scratch registers
  have hr0s : (rleRegs0S dw.stBid flush).lookup "scan" = some (.undef, rleBytePtrTyS) := rfl
  have hr0p : (rleRegs0S dw.stBid flush).lookup "prev" = some (.undef, .typedef "uInt" (.int .u32)) := rfl
  obtain ⟨vS, tS, _, hS1, hS2⟩ := hty "scan" (by decide)
  obtain ⟨vP, tP, _, hP1, hP2⟩ := hty "prev" (by decide)
  rw [hr0, hr0s] at hS2; rw [hr0, hr0p] at hP2
  simp only [Option.some.injEq, Prod.mk.injEq] at hS2 hP2
  obtain ⟨_, rfl⟩ := hS2; obtain ⟨_, rfl⟩ := hP2
  dsimp only at hS1 hP1
  have hPr : (r.set "scan" (rlScanP dw.winBid (ssS - 1)) rleBytePtrTyS).lookup "prev" =
      some (vP, .typedef "uInt" (.int .u32)) := (RegEnv.lookup_set_ne r _ _ (by decide)).trans hP1
  have hSr : (r.set "scan" (rlScanP dw.winBid (ssS - 1)) rleBytePtrTyS).lookup "scan" =
      some (rlScanP dw.winBid (ssS - 1), rleBytePtrTyS) := RegEnv.lookup_set_eq _ hS1
  have hR0p := RegEnv.lookup_set_eq (nty := .typedef "uInt" (.int .u32)) (.int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u8 v0))) hPr
  have hR0s := (RegEnv.lookup_set_ne (r.set "scan" (rlScanP dw.winBid (ssS - 1)) rleBytePtrTyS)
    (.int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u8 v0))) (.typedef "uInt" (.int .u32))
    (show "prev" ≠ "scan" by decide)).trans hSr
  have hR1p := (RegEnv.lookup_set_ne _ (rlScanP dw.winBid (ssS - 1 + 1)) rleBytePtrTyS
    (show "scan" ≠ "prev" by decide)).trans hR0p
  have hR1s := RegEnv.lookup_set_eq (nty := rleBytePtrTyS) (rlScanP dw.winBid (ssS - 1 + 1)) hR0s
  have hR2p := (RegEnv.lookup_set_ne _ (rlScanP dw.winBid (ssS - 1 + 1 + 1)) rleBytePtrTyS
    (show "scan" ≠ "prev" by decide)).trans hR1p
  have hR2s := RegEnv.lookup_set_eq (nty := rleBytePtrTyS) (rlScanP dw.winBid (ssS - 1 + 1 + 1)) hR1s
  have hm0 := huffMidS_setScratch (v := rlScanP dw.winBid (ssS - 1)) hmid (by decide) (by decide) (by decide) hS1
  have hm1 := huffMidS_setScratch (v := .int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u8 v0))) hm0
    (by decide) (by decide) (by decide) hPr
  have hm2 := huffMidS_setScratch (v := rlScanP dw.winBid (ssS - 1 + 1)) hm1 (by decide) (by decide) (by decide) hR0s
  have hm3 := huffMidS_setScratch (v := rlScanP dw.winBid (ssS - 1 + 1 + 1)) hm2 (by decide) (by decide) (by decide)
    hR1s
  have hm4 := huffMidS_setScratch (v := rlScanP dw.winBid (ssS - 1 + 1 + 1 + 1)) hm3 (by decide) (by decide)
    (by decide) hR2s
  have hdone : ∀ rr : RegEnv, HuffMidS rleScratch prog gEnv m0 os0 s0 n { regs := rr, stack := [], mem := m, os := os } →
      rr.length = r.length → K.normal { regs := rr, stack := [], mem := ma, os := os } :=
    fun rr hm hl => hN _ hl rfl ⟨rfl, m, 0, dw.stBid, hl1, hm, hbm, hrd, Or.inl rfl⟩
  rw [rleGuardIf_shape, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_logAnd_mk]
  refine rl_cmp_step (o := ssS - 1) hR0p hR0s List.not_mem_nil List.not_mem_nil hwbA (by omega)
    (by rw [show ssS - 1 + 1 = ssS by omega]; exact hv1) (fun c1 hc1 => ?_)
  refine vcBranch_ite_fb (fun e1 => ?_) (fun _ => vcBranch_zero_fb (vcBranch_zero_fb (hdone _ hm2 (by simp))))
  have hv1e : v1 = v0 := u8_of_P_rl v0 v1 (hc1.mp e1)
  subst hv1e
  refine rl_cmp_step (o := ssS - 1 + 1) hR1p hR1s List.not_mem_nil List.not_mem_nil hwbA (by omega)
    (by rw [show ssS - 1 + 1 + 1 = ssS + 1 by omega]; exact hv2) (fun c2 hc2 => ?_)
  refine vcBranch_ite_fb (fun e2 => vcBranch_one_fb ?_)
    (fun _ => vcBranch_zero_fb (vcBranch_zero_fb (hdone _ hm3 (by simp))))
  have hv2e : v2 = v1 := u8_of_P_rl v1 v2 (hc2.mp e2)
  subst hv2e
  refine rl_cmp_step (o := ssS - 1 + 1 + 1) hR2p hR2s List.not_mem_nil List.not_mem_nil hwbA (by omega)
    (by rw [show ssS - 1 + 1 + 1 + 1 = ssS + 2 by omega]; exact hv3) (fun c3 hc3 => ?_)
  refine vcBranch_ite_fb (fun e3 => vcBranch_one_fb ?_) (fun _ => vcBranch_zero_fb (hdone _ hm4 (by simp)))
  have hv3e : v3 = v2 := u8_of_P_rl v2 v3 (hc3.mp e3)
  subst hv3e
  refine hR K s0 r m ma os n look ssS dw.stBid dw.winBid flush v3 hl1 hl2 hr0 hs0 hmid hbm hrd hlk h3 hss h0 hwin
    (fun j hj => ?_) (fun s2 h1 h2 hs => hN s2 h1 h2 hs)
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · simpa using hv0
  · rw [show ssS - 1 + 1 = ssS by omega]; exact hv1
  · rw [show ssS - 1 + 2 = ssS + 1 by omega]; exact hv2
  · rw [show ssS - 1 + 3 = ssS + 2 by omega]; exact hv3

/-- `deflate_rle` with the finished callees; remaining: the run after the three-byte guard
(`strend`, the `do {} while` scan, `match_length` and its clamp) and the match arm. -/
noncomputable def deflateRleSpec_closedAll5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (hR : RleRunVC prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas)
    (hM : RleMatchArmVC prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateRleSpec_closedAll4 h userExt hHdrSmall scanInv scanMeas
    (rleGuardVC_of h userExt _ _ _ _ scanInv scanMeas hR) hM

end Zlib.Proof
