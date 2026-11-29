import Zlib.Proof.DeflateMainSafeW
import Zlib.Proof.DeflateMainDBRet
import Zlib.Proof.DeflateMainTrlDone
import Zlib.Proof.DeflateMainInitBF

/-!
# `deflate()` — top-level theorems, round 9 (`Zlib.Proof.DeflateMainSafeW2`)

`tail28`: `DMTrailer` discharged by the second agent's `dmTrailer_proved`; `DMDBRet` narrowed to `DMDBRetMeas`
(the emit-tuple clause of the post and the consumer clauses `DeflateXCL` at the `need_more` / `finish_started`
return; everything else of that return is proved by `dmDBRet_of`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof.DeflateMain Zlib.Proof.DeflateMainTrl

noncomputable def deflateSpecW_of_tail28 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hx : DMInitExitsB prog gEnv m0 os0)
    (hgz : DMGzStates h userExt B) (g6 : DMDBGapC6 prog gEnv m0 os0) (g8 : DMDBGapC8 prog gEnv m0 os0)
    (hm : DMDBRetMeas B) (hd : DMDBDone h userExt B) (hf : DMDBFinDone B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0) :=
  deflateSpecW_of_tail27 h userExt B hx hgz g6 g8 (dmDBRet_of h B hm) hd hf (dmTrailer_proved h userExt B)

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail28`, plus `DeflateSafeOblW2`. -/
theorem deflate_safe_of_tail28 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hx : DMInitExitsB prog gEnv m0 os0) (hgz : DMGzStates h userExt B) (g6 : DMDBGapC6 prog gEnv m0 os0)
    (g8 : DMDBGapC8 prog gEnv m0 os0) (hm : DMDBRetMeas B) (hd : DMDBDone h userExt B) (hf : DMDBFinDone B)
    (hobl : DeflateSafeOblW2 prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail27 h B hx hgz g6 g8 (dmDBRet_of h B hm) hd hf (dmTrailer_proved h userExt B) hobl

/-- `tail29`: `DMInitExitsB` proved (`dmInitExitsB_proved`); `DMDBRetMeas` narrowed to `DMDBRetMeas2`. -/
noncomputable def deflateSpecW_of_tail29 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hgz : DMGzStates h userExt B) (g6 : DMDBGapC6 prog gEnv m0 os0) (g8 : DMDBGapC8 prog gEnv m0 os0)
    (hm : DMDBRetMeas2 B) (hd : DMDBDone h userExt B) (hf : DMDBFinDone B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0) :=
  deflateSpecW_of_tail28 h userExt B (dmInitExitsB_proved h) hgz g6 g8 (dmDBRetMeas_of h B hm) hd hf

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail29`, plus `DeflateSafeOblW2`. -/
theorem deflate_safe_of_tail29 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hgz : DMGzStates h userExt B) (g6 : DMDBGapC6 prog gEnv m0 os0)
    (g8 : DMDBGapC8 prog gEnv m0 os0) (hm : DMDBRetMeas2 B) (hd : DMDBDone h userExt B) (hf : DMDBFinDone B)
    (hobl : DeflateSafeOblW2 prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail28 h B (dmInitExitsB_proved h) hgz g6 g8 (dmDBRetMeas_of h B hm) hd hf hobl

end Zlib.Proof
