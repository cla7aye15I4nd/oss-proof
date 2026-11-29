import Zlib.Proof.DeflateBlocksRleArms

/-!
# `deflate_rle`: `match_length = 0` and the scan guard (`Zlib.Proof.DeflateBlocksRleScan`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

def rleScanThenS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : AnnStmt :=
  match rleScanIfS prog gEnv m0 os0 scanInv scanMeas with
  | .ifStmt _ t _ => t
  | _ => .nop

theorem rleS2S_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) :
    rleS2S prog gEnv m0 os0 scanInv scanMeas =
      .expr (.assign .eq (.arrow (.var "s") "match_length") (.lit 0)) := rfl

theorem rleScanIf_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) :
    rleScanIfS prog gEnv m0 os0 scanInv scanMeas =
      .ifStmt (.logAnd (.binary .ge ((CExpr.var "s").arrow "lookahead") (.lit 3))
          (.binary .gt ((CExpr.var "s").arrow "strstart") (.lit 0)))
        (rleScanThenS prog gEnv m0 os0 scanInv scanMeas) none := rfl

/-- Narrowed: the body of `if (lookahead >= MIN_MATCH && strstart > 0) { scan ... }`. -/
def RleScanThenVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 : SymState) (r : RegEnv) (m ma : Mem) (os : OSState) (n look ss : Nat) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0S stBid flush → s0.stack = [] →
    HuffMidS rleScratch prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os } →
    BlkMut m ma stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
    Sem.readVal prog.tags ma stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 0) →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" = some look → 3 ≤ look →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss → 0 < ss →
    (∀ s2, s2.regs.length = r.length → s2.stack.length = 0 →
      RleScanned prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K { regs := r, stack := [], mem := ma, os := os } (rleScanThenS prog gEnv m0 os0 scanInv scanMeas)

theorem rleScanVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (hT : RleScanThenVC prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas) :
    RleScanVC prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas := by
  intro K s0 s1 n stBid flush hl1 hl2 hr0 hs0 hmid hN
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨r, stk, m, os⟩ := s1
  have hmid0 := hmid
  obtain ⟨hos, hstk, hregs, _, stBid', flush', hl1', hl2', hpre, hcomp, ⟨look, hlk, hlk1⟩, hmeas, _⟩ := hmid0
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hstk hregs hpre hlk
  have hstk0 : stk = [] := hstk.trans hs0
  subst hstk0
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, ssS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q5, _⟩
  obtain ⟨sblk0, hsb0, hk0, hrw0, hsz0, hal0⟩ := hinv.1.2.1
  have hba0 : sblk0.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  rw [vcStmtListGen_cons_mk, rleS2S_shape, vcStmtGen_expr_mk]
  refine vc_stField_assign0_u32 (fld := "match_length") (off := 160) hs_r
    (fl_state_bl h (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide)
    (by decide) hsb0 hrw0 hsz0 hba0 (fun ma hbmA hrdA => ?_)
  dsimp only
  have hrfA : ∀ fld, fld ≠ "match_length" →
      readField? prog.tags ma (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hfne
    refine hbmA.readField?_unchanged hok hcs hsb0 (fun fd hmem hname j hj hP => ?_)
    subst hname
    have := List.all_eq_true.mp ml_untouched_bl fd hmem
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with (h1 | h1) | h1
    · exact hfne h1
    · omega
    · omega
  have hlkA : readNatField? prog.tags ma (.ptr dw.stBid 0) "internal_state" "lookahead" = some look := by
    unfold readNatField? at hlk ⊢; rw [hrfA _ (by decide)]; exact hlk
  have hssA : readNatField? prog.tags ma (.ptr dw.stBid 0) "internal_state" "strstart" = some ssS := by
    unfold readNatField? at q5 ⊢; rw [hrfA _ (by decide)]; exact q5
  obtain ⟨hlk32, hlk_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hlkA
  obtain ⟨hss32, hss_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hssA
  have hdone : K.normal { regs := r, stack := [], mem := ma, os := os } :=
    hN _ rfl rfl ⟨rfl, m, 0, dw.stBid, hl1, hmid, hbmA, hrdA, Or.inl rfl⟩
  rw [vcStmtListGen_singleton_mk, rleScanIf_shape, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hlk_rf ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl look hlk32]
  refine vcBranch_ite_fb (fun hc1 => ?_) (fun _ => vcBranch_zero_fb hdone)
  rw [vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hss_rf ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl ssS hss32]
  refine vcBranch_ite_fb (fun hc2 => vcBranch_one_fb ?_) (fun _ => vcBranch_zero_fb hdone)
  have h3 : 3 ≤ look := by unfold Sem.cmpOrd at hc1; simp at hc1; omega
  have h0 : 0 < ssS := by unfold Sem.cmpOrd at hc2; simp at hc2; omega
  exact hT K s0 r m ma os n look ssS dw.stBid flush hl1 hl2 hr0 hs0 hmid hbmA hrdA hlk h3 q5 h0
    (fun s2 h1 h2 hs => hN s2 h1 h2 hs)

/-- `deflate_rle` with the finished callees; remaining: the scan body and the match arm. -/
noncomputable def deflateRleSpec_closedAll3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (hT : RleScanThenVC prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas)
    (hM : RleMatchArmVC prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  deflateRleSpec_closedAll2 h userExt hHdrSmall scanInv scanMeas (rleScanVC_of h userExt _ _ _ _ scanInv scanMeas hT) hM

end Zlib.Proof
