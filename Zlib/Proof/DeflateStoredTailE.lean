import Zlib.Proof.DeflateStoredTailC

/-!
# `deflate_stored` tail segment C2b: `if (last) s->bi_used = 8; return last ? finish_started : need_more;`
(`Zlib.Proof.DeflateStoredTailE`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

def dsTLast : AnnStmt :=
  .ifStmt (.var "last") (.expr (.assign .eq ((CExpr.var "s").arrow "bi_used") (.lit 8))) none

def dsTRet : AnnStmt :=
  .returnStmt (some (.cond (.var "last") (.var "finish_started") (.var "need_more")))

theorem dsTailRestE_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    (dsTailRest prog gEnv m0 os0).drop 9 =
      [(dsTailRest prog gEnv m0 os0).getD 9 .nop, (dsTailRest prog gEnv m0 os0).getD 10 .nop,
       (dsTailRest prog gEnv m0 os0).getD 11 .nop, (dsTailRest prog gEnv m0 os0).getD 12 .nop,
       (dsTailRest prog gEnv m0 os0).getD 13 .nop] ++ [dsTLast, dsTRet] := rfl

end Zlib.Proof
