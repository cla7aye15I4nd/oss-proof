import Zlib.Proof.Libz.AsmCore
import Zlib.Proof.Libz.AsmDeflate
import Zlib.Proof.Libz.AsmGz

/-!
# `Zlib.Proof.LibzAsm` — top-level assembly with the inflate side closed

* `inflateBundleProducer` (from `InflateMain.frozenInflateExportSpecs`) and `infbackBundleProducer`
  (re-export of `Infback.infbackBundleProducer`) — `LibzAsmCore`.
* `libz_safety_of_rest mkDeflate mkGzread mkGzwrite : Goal.libz_safety` — `LibzAsmCore`.
* `uncompress*_safe_closed` (4 contracts) — `LibzAsmCore`; `gzungetc_safe_closed`,
  `gzclose_r_safe_closed` — `LibzAsmGz`.

## Ledger of the 86 contracts of `Zlib.allContracts`

Each closed contract has a checked `example : ContractSafe … (ZlibInv prog gEnv m0 os0) userWrite c
:= thm h` (or `thm h.base`); `inflateBack` is in the `ContractSafeCb (UserCallbacksCb …)` form at
write set `userWrite ∪ userIn`. Closed today: **64**.

| TU | closed | theorem(s) | file of the `example`s |
|---|---|---|---|
| gzclose.c | 0/1 | `gzclose` pending on gzread + gzwrite bundles | — |
| zutil.c | 2/2 | `zlibVersion_zlibInv_safe`, `zlibCompileFlags_zlibInv_safe` | here |
| adler32.c | 4/4 | `adler32*_zlibInv_safe` | here |
| compress.c | 2/6 | `compressBound{,_z}_zlibInv_safe`; `compress`, `compress_z`, `compress2`, `compress2_z` pending on deflate | here |
| uncompr.c | 4/4 | `uncompress*_safe_closed` | here |
| crc32.c | 7/7 | `crc32*_zlibInv_safe` | here |
| inftrees.c, inffast.c, trees.c | 0/0 | (no public contracts) | — |
| infback.c | 3/3 | `inflateBackInit__safe`, `Infback.inflateBack_safeCb`, `inflateBackEnd_safe` | here |
| inflate.c | 13/13 | fields of `frozenInflateExportSpecs` | here |
| deflate.c | 13/16 | see `LibzAsmDeflate`; `deflateSetDictionary`, `deflateParams`, `deflate` pending on deflate | `LibzAsmDeflate` |
| gzlib.c | 14/14 | `gz*_safe` (`Gzlib`, `GzlibOpen`) | `LibzAsmGz` |
| gzread.c | 2/8 | `gzungetc_safe_closed`, `gzclose_r_safe_closed`; `gzread`, `gzfread`, `gzgetc`, `gzgetc_`, `gzgets`, `gzdirect` pending on gzread | `LibzAsmGz` |
| gzwrite.c | 0/8 | `gzwrite`, `gzfwrite`, `gzputc`, `gzputs`, `gzprintf`, `gzflush`, `gzsetparams`, `gzclose_w` pending on gzwrite | — |

Counts: closed 64 / pending on deflate 7 / pending on gzread 6 / pending on gzwrite 8 /
pending on gzread + gzwrite 1 (`gzclose`) — total 86.
-/

namespace Zlib.Proof.LibzAsm

open C99 Machine C99.Sem Zlib.Spec Zlib.Proof Zlib.Proof.LibzSafety

section Ledger

variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
  {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)

local notation "CS" => Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
  (ZlibInv prog gEnv m0 os0) userWrite

/-! ## zutil.c (2/2) -/

example : CS Zlib.Zutil.zlibVersion_contract := zlibVersion_zlibInv_safe h.base
example : CS Zlib.Zutil.zlibCompileFlags_contract := zlibCompileFlags_zlibInv_safe h.base

/-! ## adler32.c (4/4) -/

example : CS Zlib.Adler32.adler32_z_contract := adler32_z_zlibInv_safe h.base
example : CS Zlib.Adler32.adler32_contract := adler32_zlibInv_safe h.base
example : CS Zlib.Adler32.adler32_combine_contract := adler32_combine_zlibInv_safe h.base
example : CS Zlib.Adler32.adler32_combine64_contract := adler32_combine64_zlibInv_safe h.base

/-! ## compress.c (2/6) -/

example : CS Zlib.Compress.compressBound_z_contract := compressBound_z_zlibInv_safe h.base
example : CS Zlib.Compress.compressBound_contract := compressBound_zlibInv_safe h.base

/-! ## uncompr.c (4/4) -/

example : CS Zlib.Uncompr.uncompress2_z_contract := uncompress2_z_safe_closed h
example : CS Zlib.Uncompr.uncompress2_contract := uncompress2_safe_closed h
example : CS Zlib.Uncompr.uncompress_z_contract := uncompress_z_safe_closed h
example : CS Zlib.Uncompr.uncompress_contract := uncompress_safe_closed h

/-! ## crc32.c (7/7) -/

example : CS Zlib.Crc32.crc32_z_contract := crc32_z_zlibInv_safe h.base
example : CS Zlib.Crc32.crc32_contract := crc32_zlibInv_safe h.base
example : CS Zlib.Crc32.crc32_combine_gen64_contract := crc32_combine_gen64_zlibInv_safe h.base
example : CS Zlib.Crc32.crc32_combine_gen_contract := crc32_combine_gen_zlibInv_safe h.base
example : CS Zlib.Crc32.crc32_combine_op_contract := crc32_combine_op_zlibInv_safe h.base
example : CS Zlib.Crc32.crc32_combine64_contract := crc32_combine64_zlibInv_safe h.base
example : CS Zlib.Crc32.crc32_combine_contract := crc32_combine_zlibInv_safe h.base

/-! ## infback.c (3/3) -/

example : CS Zlib.Infback.inflateBackInit__contract := inflateBackInit__safe h
example {userIn : BlockSet} :
    ContractSafeCb (UserCallbacksCb prog m0 userWrite userIn userExt) prog gEnv (zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) (fun b => userWrite b ∨ userIn b) Zlib.Infback.inflateBack_contract :=
  Zlib.Proof.Infback.inflateBack_safeCb h
example : CS Zlib.Infback.inflateBackEnd_contract := inflateBackEnd_safe h

/-! ## inflate.c (13/13) -/

example : CS Zlib.Inflate.inflateReset_contract := Zlib.Proof.InflateReset.inflateReset_safe h
example : CS Zlib.Inflate.inflateReset2_contract := Zlib.Proof.InflateInit.inflateReset2_safe h
example : CS Zlib.Inflate.inflateInit2__contract := Zlib.Proof.InflateCore.inflateInit2__safe h
example : CS Zlib.Inflate.inflateInit__contract := Zlib.Proof.InflateCore.inflateInit__safe h
example : CS Zlib.Inflate.inflatePrime_contract := Zlib.Proof.InflateSyncCopy.inflatePrime_safe h
example : CS Zlib.Inflate.inflate_contract := Zlib.Proof.InflateMain.inflate_safe_closed h
example : CS Zlib.Inflate.inflateEnd_contract := Zlib.Proof.InflateCore.inflateEnd_safe h
example : CS Zlib.Inflate.inflateGetDictionary_contract :=
  Zlib.Proof.InflateAux.inflateGetDictionary_safe h
example : CS Zlib.Inflate.inflateSetDictionary_contract :=
  Zlib.Proof.InflateDict.inflateSetDictionary_safe h
example : CS Zlib.Inflate.inflateGetHeader_contract := Zlib.Proof.InflateCopy.inflateGetHeader_safe h
example : CS Zlib.Inflate.inflateSync_contract := Zlib.Proof.InflateSyncCopy.inflateSync_safe h
example : CS Zlib.Inflate.inflateCopy_contract := Zlib.Proof.InflateCopy.inflateCopy_safe h
example : CS Zlib.Inflate.inflateMark_contract := Zlib.Proof.InflateDict.inflateMark_safe h

/-- All 13 inflate.c contracts through the closed bundle, as `LibzSafety.inflate_ok` consumes them. -/
example : ∀ c ∈ Zlib.Inflate.inflateTUContracts, CS c :=
  inflate_ok (inflateBundleProducer prog gEnv m0 os0 h userExt userWrite)

/-- All 4 uncompr.c contracts, in the per-TU form of `LibzSafety.uncompr_ok`. -/
example : ∀ c ∈ Zlib.Uncompr.uncomprTUContracts, CS c :=
  uncompr_ok h (inflateBundleProducer prog gEnv m0 os0 h userExt userWrite)

end Ledger

end Zlib.Proof.LibzAsm
