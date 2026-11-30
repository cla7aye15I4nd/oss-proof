import Zlib.Proof.Libz.Final

/-!
# `Zlib.Proof.LibzFinalLedger` — the 15 contracts not covered by the earlier ledgers

Covered by `example`s with only `h : InitLibzAllProps` (71 of 86): `LibzAsm` (35: zutil 2, adler32 4,
`compressBound*` 2, uncompr 4, crc32 7, infback 3, inflate 13), `LibzAsmDeflate` (13), `LibzAsmDeflate2`
(`deflateSetDictionary`), `LibzAsmGz` (gzlib 14, `gzungetc`, `gzclose_r`), `LibzAsmGz2` (`gzgets`),
`LibzAsmGz3` (`gzfread`, `gzgetc`, `gzgetc_`, `gzdirect`, `gzread`).

The remaining 15 all reach `deflate()` (and through it the block functions) or `deflateParams()`, so each
takes `blk` (and `h`): `deflate`, `deflateParams`, the four `compress*`, the eight gzwrite contracts and
`gzclose`.  No other hypothesis remains.
-/

namespace Zlib.Proof.LibzAsm

open C99 Machine C99.Sem Zlib.Spec Zlib.Proof Zlib.Proof.LibzSafety

section Ledger

variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
  {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)

local notation "CS" => Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
  (ZlibInv prog gEnv m0 os0) userWrite

local notation "DB" blk => deflateBundleProducer_of_blocks blk prog gEnv m0 os0 h userExt userWrite
local notation "GW" blk => gzwriteBundleProducer_of_blocks blk prog gEnv m0 os0 h userExt userWrite

/-! ## deflate.c (2 of 16; the other 14 in `LibzAsmDeflate`, `LibzAsmDeflate2`) -/

example (blk : BlockSpecsRest) : CS Zlib.Deflate.deflate_contract := (DB blk).deflate_safe
example (blk : BlockSpecsRest) : CS Zlib.Deflate.deflateParams_contract := (DB blk).deflateParams_safe

/-! ## compress.c (4 of 6; `compressBound*` in `LibzAsm`) -/

example (blk : BlockSpecsRest) : CS Zlib.Compress.compress2_z_contract := compress2_z_safe h (DB blk)
example (blk : BlockSpecsRest) : CS Zlib.Compress.compress2_contract := compress2_safe h (DB blk)
example (blk : BlockSpecsRest) : CS Zlib.Compress.compress_z_contract := compress_z_safe h (DB blk)
example (blk : BlockSpecsRest) : CS Zlib.Compress.compress_contract := compress_safe h (DB blk)

/-! ## gzwrite.c (8 of 8) -/

example (blk : BlockSpecsRest) : CS Zlib.Gzwrite.gzwrite_contract := (GW blk).gzwrite_safe
example (blk : BlockSpecsRest) : CS Zlib.Gzwrite.gzfwrite_contract := (GW blk).gzfwrite_safe
example (blk : BlockSpecsRest) : CS Zlib.Gzwrite.gzputc_contract := (GW blk).gzputc_safe
example (blk : BlockSpecsRest) : CS Zlib.Gzwrite.gzputs_contract := (GW blk).gzputs_safe
example (blk : BlockSpecsRest) : CS Zlib.Gzwrite.gzprintf_contract := (GW blk).gzprintf_safe
example (blk : BlockSpecsRest) : CS Zlib.Gzwrite.gzflush_contract := (GW blk).gzflush_safe
example (blk : BlockSpecsRest) : CS Zlib.Gzwrite.gzsetparams_contract := (GW blk).gzsetparams_safe
example (blk : BlockSpecsRest) : CS Zlib.Gzwrite.gzclose_w_contract := (GW blk).gzclose_w_safe

/-! ## gzclose.c (1 of 1) -/

example (blk : BlockSpecsRest) : CS Zlib.Gzclose.gzclose_contract :=
  gzclose_safe h (GzreadApi.gzreadBundleProducer prog gEnv m0 os0 h userExt userWrite) (GW blk)

/-! ## The whole list -/

example (blk : BlockSpecsRest) : ∀ c ∈ Zlib.Deflate.deflateTUContracts, CS c := deflate_ok (DB blk)
example (blk : BlockSpecsRest) : ∀ c ∈ Zlib.Compress.compressTUContracts, CS c := compress_ok h (DB blk)
example (blk : BlockSpecsRest) : ∀ c ∈ Zlib.Gzwrite.gzwriteTUContracts, CS c := gzwrite_ok (GW blk)

end Ledger

end Zlib.Proof.LibzAsm
