import Zlib.Proof.DeflateMainPostImp2
import Zlib.Proof.DeflateMainDoneTail

/-!
# `deflate()` — round-10 top theorem (`Zlib.Proof.DeflateMainTop10`)

`deflate_safe_of_tail41`: `deflate_safe_of_tail40` with the `block_done` branch from its parts
(`DMDBDoneParts`: `_tr_align`, `_tr_stored_block`, the tail; `CLEAR_HASH` and the `lookahead == 0` reset proved).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof.DeflateMain

theorem deflate_safe_of_tail41 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hgz : DeflateMainGz.DMGzStatesE h userExt B) (g6 : DMDBGapC6 prog gEnv m0 os0)
    (g8 : DMDBGapC8 prog gEnv m0 os0) (hX : DMBlockPostX prog gEnv m0 os0) (hd : DMDBDoneParts h userExt B)
    (g19 : DMDBGap19 B) (gm11 : DMDBGapM11 B) (hobl : DeflateSafeOblW4 prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail40 h B hgz g6 g8 hX (dmDBDoneH_of h userExt B hd) g19 gm11 hobl

/-- `tail42`: `tail41` with `_tr_align` / `_tr_stored_block` proved (`DMDBDoneParts2`: their frozen
preconditions, the out-relation and the tail remain). -/
theorem deflate_safe_of_tail42 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hgz : DeflateMainGz.DMGzStatesE h userExt B) (g6 : DMDBGapC6 prog gEnv m0 os0)
    (g8 : DMDBGapC8 prog gEnv m0 os0) (hX : DMBlockPostX prog gEnv m0 os0) (hd : DMDBDoneParts2 h userExt B)
    (g19 : DMDBGap19 B) (gm11 : DMDBGapM11 B) (hobl : DeflateSafeOblW4 prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail41 h B hgz g6 g8 hX (dmDBDoneParts_of h userExt B hd) g19 gm11 hobl

/-- `tail43`: `tail42` with every statement of the `block_done` branch proved (`DMDBDoneParts3`: semantic
facts only). -/
theorem deflate_safe_of_tail43 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hgz : DeflateMainGz.DMGzStatesE h userExt B) (g6 : DMDBGapC6 prog gEnv m0 os0)
    (g8 : DMDBGapC8 prog gEnv m0 os0) (hX : DMBlockPostX prog gEnv m0 os0) (hd : DMDBDoneParts3 h userExt B)
    (g19 : DMDBGap19 B) (gm11 : DMDBGapM11 B) (hobl : DeflateSafeOblW4 prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail42 h B hgz g6 g8 hX (dmDBDoneParts2_of h userExt B hd) g19 gm11 hobl

end Zlib.Proof
