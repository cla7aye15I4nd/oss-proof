import Zlib.Proof.DeflateMainGzStepA

/-!
# `deflate()` HCRC_STATE — `if (s->gzhead->hcrc) { … }` (`Zlib.Proof.DeflateMainGzHcrcIf`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

def dmgHCond : CExpr := match dmgIfI 4 with | .ifStmt c _ _ => c | _ => .lit 0
def dmgHThen : AnnStmt := match dmgIfI 4 with | .ifStmt _ t _ => t | x => x

theorem dmg_hif_eq : dmgIfI 4 = .ifStmt dmgHCond dmgHThen none := rfl

theorem dmg_probe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {mm : Mem} {os : OSState} {sb : BlockId}
    {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId} {lf : Int} :
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      (dmS sb soff flush st lf mm os) (dmgIfI 4) := by
  rw [dmg_hif_eq]
  dsimp only [dmS, dmRegs3]
  rw [vcStmtGen_ifStmt_none_mk]
  dsimp only [dmgHCond, dmgIfI, dmgThen, dmgBlk, dmGzStmts, dmStmts, deflateMainAnn, deflateTU_fn_deflate,
    annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.take, List.headD, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  vc_steps
  done

end Zlib.Proof.DeflateMainGz
