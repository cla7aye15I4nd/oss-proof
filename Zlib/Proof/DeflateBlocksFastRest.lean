import Zlib.Proof.DeflateBlocksRleScan

/-!
# `deflate_fast`: emission / `if (bflush) FLUSH_BLOCK(s, 0)` split (`Zlib.Proof.DeflateBlocksFastRest`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

def fastEmitListS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : List AnnStmt :=
  match fastRest2S prog gEnv m0 os0 insInv insMeas with
  | [a, b, c, _] => [fastS2S prog gEnv m0 os0 insInv insMeas, a, b, c]
  | _ => []

def fastS6S (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match fastRest2S prog gEnv m0 os0 insInv insMeas with
  | [_, _, _, d] => d
  | _ => .nop

theorem fastRest_shapeS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    fastS2S prog gEnv m0 os0 insInv insMeas :: fastRest2S prog gEnv m0 os0 insInv insMeas =
      fastEmitListS prog gEnv m0 os0 insInv insMeas ++ [fastS6S prog gEnv m0 os0 insInv insMeas] := rfl

theorem fastS6_shapeS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    fastS6S prog gEnv m0 os0 insInv insMeas = .ifStmt (.var "bflush") (flushBlockAnn 0) none := rfl

/-- Narrowed obligation: `match_length = 0`, the run-length scan and the match / literal arms. -/
def FastEmitVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0S stBid flush → s0.stack = [] →
    HuffMidS fastScratch prog gEnv m0 os0 s0 n s1 →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      HuffEmittedS fastScratch prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (fastEmitListS prog gEnv m0 os0 insInv insMeas)

/-- Narrowed obligation 1b-ii: the `FLUSH_BLOCK(s, 0)` block when `bflush != 0`. -/
def FastFlushBlockVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (s0 s2 : SymState) (n : Nat) (stBid : BlockId) (flush bfv : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0S stBid flush → s0.stack = [] →
    HuffEmittedS fastScratch prog gEnv m0 os0 s0 n s2 →
    s2.regs.lookup "bflush" = some (.int .i32 bfv, .int .i32) → bfv.toInt ≠ 0 →
    (∀ s3, s3.regs.length = s2.regs.length → s3.stack.length = s2.stack.length →
      blockLoopMeas prog.tags s3 < n →
      blockLoopInvS fastScratch prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s3) s3 → K.normal s3) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s2 (flushBlockAnn 0)

theorem fastRestVC_ofS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {ffw : FillWindowSpec2 prog gEnv m0 os0 userExt} {ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt}
    {ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt} {flm : LongestMatchSpecB prog gEnv m0 os0 userExt}
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hE : FastEmitVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (hF : FastFlushBlockVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm) :
    FastRestVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 s1 n stBid flush hl1 hl2 hr0 hs0 hmid hN hR
  rw [fastRest_shapeS]
  refine vcStmtListGen_append (J := fun s2 => s2.regs.length = s1.regs.length ∧
      s2.stack.length = s1.stack.length ∧ HuffEmittedS fastScratch prog gEnv m0 os0 s0 n s2)
    (fun _ => rfl) (fun _ => rfl) (hE _ s0 s1 n stBid flush hl1 hl2 hr0 hs0 hmid
      (fun s2 hl hs he => ⟨hl, hs, he⟩)) ?_
  rintro s2 ⟨hl, hs, he⟩
  obtain ⟨r, stk, m, os⟩ := s2
  rw [vcStmtListGen_singleton_mk, fastS6_shapeS, vcStmtGen_ifStmt_none_mk]
  obtain ⟨hos, hstk, hregs, stBid', flush', bfv, hl1', hl2', hbf, hpre, hcomp, hmeas, hz, hnz, hty⟩ := id he
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  rw [vcExprR_var_mk, hbf, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  unfold vcBranch vcTruthy
  dsimp only
  have key : bfv.toInt = 0 ↔ bfv = 0 := by
    constructor
    · intro h0; apply BitVec.eq_of_toInt_eq; simpa using h0
    · rintro rfl; rfl
  refine ⟨fun hne => hF K s0 _ n stBid flush bfv hl1 hl2 hr0 hs0 he hbf (fun h0 => hne (key.mp h0))
      (fun s3 h1 h2 hm hi => hN s3 (h1.trans hl) (h2.trans hs) hm hi) hR, fun hz0 => ?_⟩
  have hb0 : bfv = 0 := by simpa using hz0
  exact hN _ hl hs hmeas ⟨hos, hstk, hregs, ⟨_, hbf⟩, stBid, flush, hl1, hl2, hz (key.mpr hb0), hcomp, rfl, hty⟩

/-- Narrowed semantic obligation for the in-loop `FLUSH_BLOCK(s, 0)`: from a post-emission state with
`bflush != 0`, the `FLUSH_BLOCK` obligations `FlushBlockObl` hold for the loop continuation. -/
def FastFlushGlueS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (s0 : SymState) (r : RegEnv) (m : Mem) (os : OSState) (n : Nat) (stBid : BlockId)
    (flush bfv : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0S stBid flush → s0.stack = [] →
    HuffEmittedS fastScratch prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os } →
    r.lookup "bflush" = some (.int .i32 bfv, .int .i32) → bfv.toInt ≠ 0 →
    (∀ s3, s3.regs.length = r.length → s3.stack.length = 0 →
      blockLoopMeas prog.tags s3 < n →
      blockLoopInvS fastScratch prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s3) s3 → K.normal s3) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    FlushBlockObl prog gEnv m0 os0 K r m os stBid 0

theorem fastFlushBlockVC_of_glueS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (hG : FastFlushGlueS prog gEnv m0 os0) :
    FastFlushBlockVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm := by
  intro K s0 s2 n stBid flush bfv hl1 hl2 hr0 hs0 hem hbf hbf0 hN hR
  obtain ⟨r, stk, m, os⟩ := s2
  have hstk : stk = [] := hem.2.1.trans hs0
  subst hstk
  exact flushBlock_vc h (hG K s0 r m os n stBid flush bfv hl1 hl2 hr0 hs0 hem hbf hbf0 hN hR)

/-- `FastFlushGlueS` holds. -/
theorem fastFlushGlue_holdsS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : FastFlushGlueS prog gEnv m0 os0 := by
  intro K s0 r m os n stBid flush bfv hl1 hl2 hr0 hs0 hem hbf hbf0 hN hR
  obtain ⟨hos, _, hregs, stBid', flush', bfv', hl1', hl2', hbf', hFP, hcomp, hmeas, _, hnz, hty⟩ := hem
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  have ebf : bfv' = bfv := by
    rw [hbf] at hbf'
    simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hbf'
    exact hbf'.symm
  subst ebf
  obtain ⟨⟨sn, hsn, hsn0⟩, hlf⟩ := hnz hbf0
  dsimp only at hos hregs hFP hcomp hmeas hsn hlf
  subst hos
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hn : ∀ x, x ∉ fastScratch → x ≠ "flush" → x ≠ "s" → r.lookup x = s0.regs.lookup x :=
    fun x h1 _ _ => hregs x h1
  refine flushBlockObl_of_fastPre h hs_r (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (Or.inl rfl) hFP hsn hsn0 hlf
    (fun m3 hstep hpre2 hlk _ => ?_) (fun m3 hstep hao _ hsl => ?_) (fun _ _ _ hl => absurd hl (by decide))
    (fun _ _ _ hl => absurd hl (by decide))
  · have hle := blockLoopMeas_step_le (stk := []) (stk' := []) (os3 := s0.os) (os' := s0.os) hs_r hstep hlk
    refine hN _ rfl rfl (by omega) ⟨rfl, hs0.symm, hregs, ⟨_, hbf⟩, stBid, flush, hl1, hl2, hpre2,
      fun _ _ _ hh => hcomp _ _ _ (deflateBlockPost_of_step hFP hstep hh), rfl, hty⟩
  · exact hR _ _ _ (hcomp _ _ _ (deflateBlockPost_of_step hFP hstep
      (blockPost_refl_of_step (hslkX := hsl) hstep hao (Or.inl (by decide)) (fun h => absurd h (by decide)))))


/-- `deflate_fast` with the finished callees: prologue and in-loop `FLUSH_BLOCK` proved; remaining are the
insert-loop annotation, the narrowed emission `FastEmitVCS` (`hash_head = NIL`, `INSERT_STRING`,
`longest_match`, match / literal arms) and the narrowed tail `FastTailVCS`. -/
noncomputable def deflateFastSpec_closedAll2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hE : FastEmitVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (h3 : FastTailVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateFastSpec_closedAll h userExt hHdrSmall insInv insMeas
    (fastRestVC_ofS hE (fastFlushBlockVC_of_glueS h userExt _ _ _ _ (fastFlushGlue_holdsS h))) h3

end Zlib.Proof
