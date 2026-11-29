import Zlib.Proof.DeflateBlocksFastRest
import Zlib.Proof.DeflateBlocksFastInv
import Zlib.Proof.DeflateBlocksRleGuard

/-!
# `deflate_fast`: `hash_head = NIL;` (`Zlib.Proof.DeflateBlocksFastNil`)

Reduces `FastEmitVCS` to `FastEmitAfterNilVCS` (the `INSERT_STRING` guard, the `longest_match`
call and the two arms, started from a state with `hash_head = 0`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

def fastEA (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match fastRest2S prog gEnv m0 os0 insInv insMeas with
  | [a, _, _, _] => a
  | _ => .nop

def fastEB (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match fastRest2S prog gEnv m0 os0 insInv insMeas with
  | [_, b, _, _] => b
  | _ => .nop

def fastEC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match fastRest2S prog gEnv m0 os0 insInv insMeas with
  | [_, _, c, _] => c
  | _ => .nop

theorem fastEmitList_shapeN (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    fastEmitListS prog gEnv m0 os0 insInv insMeas =
      [.expr (.assign .eq (.var "hash_head") (.lit 0)), fastEA prog gEnv m0 os0 insInv insMeas,
        fastEB prog gEnv m0 os0 insInv insMeas, fastEC prog gEnv m0 os0 insInv insMeas] := rfl

def ipTy : CTy := .typedef "IPos" (.int .u32)

/-- Narrowed: the emission after `hash_head = NIL`. -/
def FastEmitAfterNilVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 : SymState) (r : RegEnv) (m : Mem) (os : OSState) (n : Nat) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0S stBid flush → s0.stack = [] →
    HuffMidS fastScratch prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os } →
    r.lookup "hash_head" = some (.int .u32 0, ipTy) →
    (∀ s2, s2.regs.length = r.length → s2.stack.length = 0 →
      HuffEmittedS fastScratch prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K { regs := r, stack := [], mem := m, os := os }
      [fastEA prog gEnv m0 os0 insInv insMeas, fastEB prog gEnv m0 os0 insInv insMeas,
        fastEC prog gEnv m0 os0 insInv insMeas]

theorem fastEmitVC_of_afterNil {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {ffw : FillWindowSpec2 prog gEnv m0 os0 userExt} {ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt}
    {ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt} {flm : LongestMatchSpecB prog gEnv m0 os0 userExt}
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hA : FastEmitAfterNilVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    FastEmitVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 s1 n stBid flush hl1 hl2 hr0 hs0 hmid hN
  obtain ⟨r, stk, m, os⟩ := s1
  obtain ⟨_, hstkE, _, _, _, _, _, _, _, _, _, _, _, hty⟩ := id hmid
  dsimp only at hstkE
  rw [hs0] at hstkE
  subst hstkE
  obtain ⟨v, t, v0, hlr, hl0⟩ := hty "hash_head" (by decide)
  rw [hr0] at hl0
  simp only [fastRegs0S, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false,
    Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl0
  obtain ⟨_, rfl⟩ := hl0
  dsimp only at hlr
  rw [fastEmitList_shapeN, vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hlr,
    vcDiscardAssignVarCont_some, vcExprR_lit_mk]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  first | rw [hlr, vcDiscardAssignStepCont_some] | (dsimp only; rw [hlr, vcDiscardAssignStepCont_some])
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?, Sem.ofIntCast]
  refine vcCast_int_pure (k2 := .u32) rfl ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv
  have hlr' : (r.set "hash_head" (.int .u32 (BitVec.ofInt IntKind.u32.bits
      (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)))) ipTy).lookup "hash_head" =
      some (.int .u32 0, ipTy) := by
    rw [RegEnv.lookup_set_eq _ hlr]; rfl
  first
  | exact hA K s0 _ m os n stBid flush hl1 hl2 hr0 hs0
      (huffMidS_setScratch hmid (by decide) (by decide) (by decide) hlr) hlr'
      (fun s2 h1 h2 h3 => hN s2 (by rw [h1]; simp) (by rw [h2]; rfl) h3)
  | (dsimp only
     exact hA K s0 _ m os n stBid flush hl1 hl2 hr0 hs0
      (huffMidS_setScratch hmid (by decide) (by decide) (by decide) hlr) hlr'
      (fun s2 h1 h2 h3 => hN s2 (by rw [h1]; simp) (by rw [h2]; rfl) h3))

/-- `deflate_fast` with the finished callees; remaining: the emission after `hash_head = NIL`
and the tail. -/
noncomputable def deflateFastSpec_closedAll3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hA : FastEmitAfterNilVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (h3 : FastTailVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre2 prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  deflateFastSpec_closedAll2 h userExt hHdrSmall insInv insMeas (fastEmitVC_of_afterNil hA) h3

end Zlib.Proof
