import Zlib.Proof.DeflateApiParams26

/-!
# `deflateParams`: the body VC closed (`Zlib.Proof.DeflateApiParams27`)

`deflateParams_safe_of_obl`: the bundle field `FrozenDeflateExportSpecs.deflateParams_safe` from the `deflate` spec
parameter `fd`, `DapExtra` (P1), `DapSymHyp` (P2) and the `ZlibInv` bridge `DapSafeObl`.  All body segments
(S0–S9, both S7a branches) and the framing obligations are proved.
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

/-- `deflateParams` against the frozen `DeflateParamsPre` / `FrozenDeflateParamsPost`. -/
noncomputable def deflateParamsSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (fd : DapDeflateSpec prog gEnv m0 os0 userExt)
    (X : DapExtra prog gEnv m0 os0) (S : DapSymHyp prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateParams
      (DeflateParamsPre prog gEnv m0 os0) (FrozenDeflateParamsPost prog gEnv m0 os0) :=
  deflateParamsSpec_of h userExt fd (dap_frame prog gEnv m0 os0)
    (dapVC_of_tail4 h userExt fd X (dapTail4_of h userExt fd S
      (dapInnerHyp_of h userExt fd (dapSlideHyp_of h userExt fd) (dapClearHyp_of h userExt fd))))

/-- The `deflateParams_safe` field; remaining: `fd`, `DapExtra`, `DapSymHyp`, `DapSafeObl`. -/
theorem deflateParams_safe_of_obl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (fd : DapDeflateSpec prog gEnv m0 os0 userExt)
    (X : DapExtra prog gEnv m0 os0) (S : DapSymHyp prog gEnv m0 os0)
    (hobl : DapSafeObl prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateParams_contract :=
  deflateParams_safe_of_inner h fd X S
    (dapInnerHyp_of h userExt fd (dapSlideHyp_of h userExt fd) (dapClearHyp_of h userExt fd)) hobl

end Zlib.Proof.DeflateApiParams
