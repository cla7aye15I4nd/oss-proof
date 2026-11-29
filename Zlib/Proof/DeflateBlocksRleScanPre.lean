import Zlib.Proof.DeflateBlocksFastRest

/-!
# `deflate_rle` scan prefix: `scan = window + strstart - 1; prev = *scan;`
(`Zlib.Proof.DeflateBlocksRleScanPre`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

def bytefCTy_rl : CTy := .typedef "Bytef" (.typedef "Byte" (.int .u8))

theorem rl_vcBinary_ptrAdd {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {o o' : Nat}
    {k : IntKind} {bv : BitVec k.bits} {t2 : CTy} {d : Int} {K : Val → CTy → Prop}
    (hb : m.blocks b = some blk) (ho : o ≤ blk.size)
    (hd : (if k.signed then bv.toInt else (bv.toNat : Int)) = d)
    (h0 : 0 ≤ (o : Int) + d) (h1 : (o : Int) + d ≤ (blk.size : Int))
    (ho' : ((o : Int) + d).toNat = o')
    (hk : K (.ptr b (Int64.ofNat o')) (.ptr bytefCTy_rl)) :
    vcBinary zlibPointerConfig tags m .add (.ptr b (Int64.ofNat o)) (.ptr bytefCTy_rl) (.int k bv) t2 K := by
  change match Option.map (·, CTy.ptr bytefCTy_rl) (Sem.evalPtrAdd zlibPointerConfig tags m
      (.ptr b (Int64.ofNat o)) bytefCTy_rl (if k.signed then bv.toInt else (bv.toNat : Int))) with
    | some (rv, rt) => K rv rt | none => False
  rw [hd, hb_evalPtrAdd_u8 hb rfl ho h0 h1, ho']
  exact hk

theorem rl_vcBinary_ptrSub {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {o o' : Nat}
    {k : IntKind} {bv : BitVec k.bits} {t2 : CTy} {d : Int} {K : Val → CTy → Prop}
    (hb : m.blocks b = some blk) (ho : o ≤ blk.size) (ht2 : t2.isPtr = false)
    (hd : (if k.signed then bv.toInt else (bv.toNat : Int)) = d)
    (h0 : 0 ≤ (o : Int) + -d) (h1 : (o : Int) + -d ≤ (blk.size : Int))
    (ho' : ((o : Int) + -d).toNat = o')
    (hk : K (.ptr b (Int64.ofNat o')) (.ptr bytefCTy_rl)) :
    vcBinary zlibPointerConfig tags m .sub (.ptr b (Int64.ofNat o)) (.ptr bytefCTy_rl) (.int k bv) t2 K := by
  change match (if (true && t2.isPtr) = true then (match (CTy.ptr bytefCTy_rl) with
      | .ptr el => (Sem.evalPtrDiff zlibPointerConfig tags m (.ptr b (Int64.ofNat o)) (.int k bv) el).map (·, CTy.int .i64)
      | _ => none)
    else Option.map (·, CTy.ptr bytefCTy_rl) (Sem.evalPtrAdd zlibPointerConfig tags m
      (.ptr b (Int64.ofNat o)) bytefCTy_rl (-(if k.signed then bv.toInt else (bv.toNat : Int))))) with
    | some (rv, rt) => K rv rt | none => False
  rw [ht2]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [hd, hb_evalPtrAdd_u8 hb rfl ho h0 h1, ho']
  exact hk

def rleGuardIfS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : AnnStmt :=
  match rleScanThenS prog gEnv m0 os0 scanInv scanMeas with
  | .block [_, _, g] => g
  | _ => .nop

theorem rleScanThen_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) :
    rleScanThenS prog gEnv m0 os0 scanInv scanMeas =
      .block [.expr (.assign .eq (.var "scan")
          (.binary .sub (.binary .add ((CExpr.var "s").arrow "window") ((CExpr.var "s").arrow "strstart")) (.lit 1))),
        .expr (.assign .eq (.var "prev") (.deref (.var "scan"))),
        rleGuardIfS prog gEnv m0 os0 scanInv scanMeas] := rfl

/-- Narrowed: `if (prev == *++scan && prev == *++scan && prev == *++scan) { ... }` after
`scan = window + strstart - 1; prev = *scan;`. -/
def RleGuardVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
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
    Sem.readVal prog.tags ma wb (Int64.ofNat (ss - 1)) bytefCTy_rl = some (.int .u8 v0) →
    (∀ s2, s2.regs.length = r.length → s2.stack.length = 0 →
      RleScanned prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy K
      { regs := (r.set "scan" (.ptr wb (Int64.ofNat (ss - 1))) rleBytePtrTyS).set "prev"
          (.int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u8 v0))) (.typedef "uInt" (.int .u32)),
        stack := [], mem := ma, os := os }
      (rleGuardIfS prog gEnv m0 os0 scanInv scanMeas)

theorem rleScanThenVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (hG : RleGuardVC prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas) :
    RleScanThenVC prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas := by
  intro K s0 r m ma os n look ss stBid flush hl1 hl2 hr0 hs0 hmid hbm hrd hlk h3 hss h0 hN
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  have hmid0 := hmid
  obtain ⟨hos, hstk, hregs, _, stBid', flush', hl1', hl2', hpre, hcomp, _, hmeas, _, hty⟩ := hmid0
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hregs hpre
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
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
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, wb, wbytes⟩
  obtain ⟨wblk', hwb', _, _, hwsz, _⟩ := w11
  rw [wb] at hwb'; cases hwb'
  have essE : ssS = ss := Option.some.inj (q5.symm.trans hss)
  have elkE : lkS = look := Option.some.inj (q7.symm.trans hlk)
  subst essE elkE
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hwbA : ma.blocks dw.winBid = some wblk := (hbm.otherEq _ (fun e => hnd.1.1 e.symm)).trans wb
  obtain ⟨sblk0, hsb0, _⟩ := hinv.1.2.1
  have hrfA : ∀ fld, fld ≠ "match_length" →
      readField? prog.tags ma (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hfne
    refine hbm.readField?_unchanged hok hcs hsb0 (fun fd hmem hname j hj hP => ?_)
    subst hname
    have := List.all_eq_true.mp ml_untouched_bl fd hmem
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with (h1 | h1) | h1
    · exact hfne h1
    · omega
    · omega
  have hwinA := (hrfA "window" (by decide)).trans w10
  have hssA : readNatField? prog.tags ma (.ptr dw.stBid 0) "internal_state" "strstart" = some ssS := by
    unfold readNatField? at q5 ⊢; rw [hrfA _ (by decide)]; exact q5
  obtain ⟨hss32, hss_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hssA
  -- scratch registers
  have hr0s : (rleRegs0S dw.stBid flush).lookup "scan" = some (.undef, rleBytePtrTyS) := rfl
  have hr0p : (rleRegs0S dw.stBid flush).lookup "prev" = some (.undef, .typedef "uInt" (.int .u32)) := rfl
  obtain ⟨vS, tS, _, hS1, hS2⟩ := hty "scan" (by decide)
  obtain ⟨vP, tP, _, hP1, hP2⟩ := hty "prev" (by decide)
  rw [hr0, hr0s] at hS2; rw [hr0, hr0p] at hP2
  simp only [Option.some.injEq, Prod.mk.injEq] at hS2 hP2
  obtain ⟨_, rfl⟩ := hS2; obtain ⟨_, rfl⟩ := hP2
  dsimp only at hS1 hP1
  -- the byte at `strstart - 1`
  obtain ⟨u0, hu0⟩ := wbytes (ssS - 1) (by omega)
  obtain ⟨v0, hv0⟩ := hb_readVal_u8 (tags := prog.tags) (ty := bytefCTy_rl) rfl hwbA (by omega) hu0
  rw [rleScanThen_shape, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk,
    vcExprDiscard_assign_var_mk, hS1, vcDiscardAssignVarCont_some, vcExprR_binary_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hwinA ?_
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hss_rf ?_
  have hssle : ssS + lkS ≤ wblk.size := by omega
  rw [show (Val.ptr dw.winBid 0) = Val.ptr dw.winBid (Int64.ofNat 0) from rfl]
  refine rl_vcBinary_ptrAdd (o := 0) (d := ssS) (o' := ssS) hwbA (Nat.zero_le _)
    (by show ((BitVec.ofNat 32 ssS).toNat : Int) = ssS; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hss32])
    (by omega) (by omega) (by simp) ?_
  rw [vcExprR_lit_mk]
  refine rl_vcBinary_ptrSub (o := ssS) (d := 1) (o' := ssS - 1) hwbA (by omega) rfl (by decide)
    (by omega) (by omega) (by omega) ?_
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  try dsimp only
  rw [hS1, vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_of_pure (rv := .ptr dw.winBid (Int64.ofNat (ssS - 1)))
    (by simp [vcPureCast?, rleBytePtrTyS, CTy.unqual, CTy.isVoid, CTy.intKind?]) ⟨Or.inr ⟨_, _, rfl⟩, fun off' hoff' => ?_⟩
  subst hoff'
  try dsimp only
  have hP1' : (r.set "scan" (Val.ptr dw.winBid (Int64.ofNat (ssS - 1))) rleBytePtrTyS).lookup "prev" =
      some (vP, .typedef "uInt" (.int .u32)) := (RegEnv.lookup_set_ne r _ _ (by decide)).trans hP1
  have hSL : (r.set "scan" (Val.ptr dw.winBid (Int64.ofNat (ssS - 1))) rleBytePtrTyS).lookup "scan" =
      some (Val.ptr dw.winBid (Int64.ofNat (ssS - 1)), rleBytePtrTyS) := RegEnv.lookup_set_eq _ hS1
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hP1', vcDiscardAssignVarCont_some,
    vcExprR_deref_mk, vcExprR_var_mk, hSL, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [rleBytePtrTyS, CTy.decay, CTy.unqual]
  unfold vcReadDerefPlace
  dsimp only [CTy.unqual]
  refine ⟨rfl, ⟨wblk, hwbA⟩, fun p hp => absurd hp List.not_mem_nil, ?_⟩
  rw [show Sem.readVal prog.tags ma dw.winBid (Int64.ofNat (ssS - 1))
      (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))) = some (.int .u8 v0) from hv0]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  try dsimp only
  rw [show (r.set "scan" (Val.ptr dw.winBid (Int64.ofNat (ssS - 1)))
      (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).ptr).lookup "prev" =
      some (vP, .typedef "uInt" (.int .u32)) from hP1', vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int_pure (k2 := .u32) rfl ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv
  rw [vcStmtListGen_singleton_mk]
  refine hG _ s0 r m ma os n lkS ssS dw.stBid dw.winBid flush v0 hl1 hl2 hr0 hs0 hmid hbm hrd hlk h3 hss h0 w10 hv0
    (fun s2 h1 h2 hs => ?_)
  show K.normal (s2.exitBlock r.length 0)
  rw [SymState.exitBlock_self_bl s2 h1 h2]
  exact hN s2 h1 h2 hs

/-- `deflate_rle` with the finished callees; remaining: the guarded run (after the scan prefix) and the
match arm. -/
noncomputable def deflateRleSpec_closedAll4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (hG : RleGuardVC prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas)
    (hM : RleMatchArmVC prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  deflateRleSpec_closedAll3 h userExt hHdrSmall scanInv scanMeas
    (rleScanThenVC_of h userExt _ _ _ _ scanInv scanMeas hG) hM

end Zlib.Proof
