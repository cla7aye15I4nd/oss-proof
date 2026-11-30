import Zlib.Proof.Inflate.Main.Safe
import Zlib.Proof.Inflate.Core
import Zlib.Proof.Inftrees.Basic
import Zlib.Proof.Inffast.Frozen

/-!
# `Zlib.Proof.InflateMainSafeClosed` — `inflate_safe` with the callee specs plugged in

`inflateStateCheck` (`InflateReset.inflateStateCheckSpec`), `updatewindow`
(`InflateDict.updatewindow_frozenSpec`), `inflate_fixed` / `inflate_table` (`frozenInftreesSpecs`),
`inflate_fast` (`inffastFrozenSpecs`).  No remaining inputs (all gaps discharged)
(G56).
-/

/-! ## Hand-off

`inflate_safe_closed` and `frozenInflateExportSpecs` take only `h : InitLibzAllProps …` (and
`userWrite` / `userExt`): every former gap is discharged (G1 `InflateStateInv.headLastZero`, G29b
`vc_bad_msgS` + `IfMsgC`, G31 `Len.ln_g31`, G32 `ifuw_head`, G33 `ifg33_*`, G56 by the contract's
`st->mode == 16185 ==> …`, G57 by the post's `wsize` clause, `gS` / `HdDictGap` by the loop
invariant `IfLeaveFacts`). -/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof

theorem inflate_safe_closed {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Inflate.inflate_contract :=
  inflate_safe h (Zlib.Proof.InflateReset.inflateStateCheckSpec h userExt)
    (Zlib.Proof.InflateDict.updatewindow_frozenSpec h userExt)
    (frozenInftreesSpecs h userExt).inflate_fixed (frozenInftreesSpecs h userExt).inflate_table
    (inffastFrozenSpecs h userExt).inflate_fast

/-- The `FrozenInflateExportSpecs` bundle, every field closed. -/
noncomputable def frozenInflateExportSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userWrite : BlockSet) (userExt : ExtHandler) :
    FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt where
  inflateReset_safe := Zlib.Proof.InflateReset.inflateReset_safe h
  inflateReset2_safe := Zlib.Proof.InflateInit.inflateReset2_safe h
  inflateInit2__safe := Zlib.Proof.InflateCore.inflateInit2__safe h
  inflateInit__safe := Zlib.Proof.InflateCore.inflateInit__safe h
  inflatePrime_safe := Zlib.Proof.InflateSyncCopy.inflatePrime_safe h
  inflateEnd_safe := Zlib.Proof.InflateCore.inflateEnd_safe h
  inflateGetDictionary_safe := Zlib.Proof.InflateAux.inflateGetDictionary_safe h
  inflateSetDictionary_safe := Zlib.Proof.InflateDict.inflateSetDictionary_safe h
  inflateGetHeader_safe := Zlib.Proof.InflateCopy.inflateGetHeader_safe h
  inflateSync_safe := Zlib.Proof.InflateSyncCopy.inflateSync_safe h
  inflateCopy_safe := Zlib.Proof.InflateCopy.inflateCopy_safe h
  inflateMark_safe := Zlib.Proof.InflateDict.inflateMark_safe h
  inflate_safe := inflate_safe_closed h
  inflateInit_ := Zlib.Proof.InflateCore.inflateInit_frozenSpec h userExt
  inflateInit2_ := Zlib.Proof.InflateCore.inflateInit2_frozenSpec h userExt
  inflateReset := Zlib.Proof.InflateInit.inflateReset_frozenSpec h userExt
  inflateEnd := Zlib.Proof.InflateCore.inflateEnd_frozenSpec h userExt
  inflate := inflateSpecG h (Zlib.Proof.InflateReset.inflateStateCheckSpec h userExt)
    (Zlib.Proof.InflateDict.updatewindow_frozenSpec h userExt)
    (frozenInftreesSpecs h userExt).inflate_fixed (frozenInftreesSpecs h userExt).inflate_table
    (inffastFrozenSpecs h userExt).inflate_fast

end Zlib.Proof.InflateMain
