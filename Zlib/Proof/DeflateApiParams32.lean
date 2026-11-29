import Zlib.Proof.DeflateApiParams31

/-!
# `deflateParams`: final theorem (`Zlib.Proof.DeflateApiParams32`)

`deflateParams_safe_of_p9`: the bundle field `FrozenDeflateExportSpecs.deflateParams_safe`.  Remaining hypotheses:
the `deflate` spec parameter `fd` (type of `deflateSpecW_of_tail27`), `DapExtra` (P1: `ZErrmsgReady`, `last_flush`
range, M11, as in `DeflateSafeOblW2`), `DapSymHyp` (P2: `sym_next ≠ 0 → block_start < strstart` at the entry and at
`deflate`'s exit) and `DapNextOutHyp` (P9: `next_out` does not alias a live stream's `z_stream_s` cell).
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

theorem deflateParams_safe_of_p9 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (fd : DapDeflateSpec prog gEnv m0 os0 userExt)
    (X : DapExtra prog gEnv m0 os0) (hSym : DapSymHyp prog gEnv m0 os0) (hP9 : DapNextOutHyp prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateParams_contract :=
  deflateParams_safe_closed h fd X hSym (dap_postImp hP9)

end Zlib.Proof.DeflateApiParams
