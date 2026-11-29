import Zlib.Proof.InflateMainSafe
import Zlib.Proof.InflateCore
import Zlib.Proof.Inftrees
import Zlib.Proof.InffastFrozen

/-!
# `Zlib.Proof.InflateMainSafeClosed` — `inflate_safe` with the callee specs plugged in

`inflateStateCheck` (`InflateReset.inflateStateCheckSpec`), `updatewindow`
(`InflateDict.updatewindow_frozenSpec`), `inflate_fixed` / `inflate_table` (`frozenInftreesSpecs`),
`inflate_fast` (`inffastFrozenSpecs`).  Remaining inputs: `IfOpenGaps` (`gS`, `dict`, `arms.g8`), `IfInvGap`
(G1 / G56), `IfPostWsGap` (G57).
-/

/-! ## Hand-off: hypotheses of `inflate_safe_closed` / `frozenInflateExportSpecs`

| hypothesis | content | discharged by |
|---|---|---|
| `hgaps.gS` | `IfMsgStrE`, accumulators, `head`, out block unchanged on the restored loop states | G29b (`IfMsgStr`: literal C strings, see `InflateMainMsgLit.vc_bad_msgS`) and G31 (loop-invariant clause `StreamAccumulatorsInit mIn → StreamAccumulatorsInit m`, out block) — Phase 2 |
| `hgaps.dict` | `HdDictGap`: `IfMsgStr`, accumulators, out block at the `Z_NEED_DICT` return | same as `gS` (G29b / G31) |
| `hgaps.arms.g8` | `LnG8` (`inflate_fast` post facts) | G8 — Phase 2 |
| `IfInvGap` | G56: mode EXTRA ⇒ `flags` non-negative | `InflateStateInv` clause — Phase 2 |
| `IfPostWsGap` | G57: no output space and `wsize = 0` ⇒ `wsize` stays `0` | `FrozenInflatePost` clause — Phase 2 |
| `hterm` (bundle) | `inflate` field (`FrozenCallSpec` vs. old pre/post) | field type change to `FrozenCallSafeSpec` — Phase 2 |
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof

theorem inflate_safe_closed {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hgaps : ∀ (ctx : IfCtx) (strict : Bool), IfOpenGaps ctx strict)
    (hG : IfInvGap prog gEnv) (hWs : IfPostWsGap prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Inflate.inflate_contract :=
  inflate_safe h (Zlib.Proof.InflateReset.inflateStateCheckSpec h userExt)
    (Zlib.Proof.InflateDict.updatewindow_frozenSpec h userExt)
    (frozenInftreesSpecs h userExt).inflate_fixed (frozenInftreesSpecs h userExt).inflate_table
    (inffastFrozenSpecs h userExt).inflate_fast hgaps hG hWs

/-- The `FrozenInflateExportSpecs` bundle: every field is a closed theorem / spec except
`inflate_safe` (the open inputs of `inflate_safe_closed`) and `inflate` (`hterm`: the termination
spec against the old `InflatePre` / `FrozenInflatePost`, not produced by this development). -/
noncomputable def frozenInflateExportSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userWrite : BlockSet) (userExt : ExtHandler)
    (hgaps : ∀ (ctx : IfCtx) (strict : Bool), IfOpenGaps ctx strict)
    (hG : IfInvGap prog gEnv) (hWs : IfPostWsGap prog gEnv m0 os0)
    (hterm : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Inflate.inflateTU_fn_inflate (InflatePre prog gEnv m0 os0) (FrozenInflatePost prog gEnv m0 os0)) :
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
  inflate_safe := inflate_safe_closed h hgaps hG hWs
  inflateInit_ := Zlib.Proof.InflateCore.inflateInit_frozenSpec h userExt
  inflateInit2_ := Zlib.Proof.InflateCore.inflateInit2_frozenSpec h userExt
  inflateReset := Zlib.Proof.InflateInit.inflateReset_frozenSpec h userExt
  inflateEnd := Zlib.Proof.InflateCore.inflateEnd_frozenSpec h userExt
  inflate := hterm

end Zlib.Proof.InflateMain
