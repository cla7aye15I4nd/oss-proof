import Tests.SemDiff.C_01_bitfields_signed_bool_crossbyte
import Tests.SemDiff.C_10_global_init_and_local_static
import Tests.SemDiff.C_20_cerberus_int128_arith_switch
import Tests.SemDiff.C_30_audit_global_anon_union_narrow_ovf_and_int128

/-!
# Lossless JSON-vs-Lean `Core.TranslationUnit` Roundtrip Fixtures (`Tests.SemDiff`)

Holds 4 compact representative `c2lean --core` translation units covering bitfields,
global/local-static initializers, 128-bit arithmetic + `switch`, and anonymous unions +
compile-time `constAsserts`. These verify lossless `DecidableEq` equality between
`oss-proof c2lean --core` (`.lean`) and `oss-proof c2lean --core-json` (`Tool.CoreJson`).

All 61 standalone C differential tests under `tests/sem-diff/*.c` are compiled and
executed on `Semantics.step` on the fly by `oss-proof diff --only corpus --suites local --strict`
(invoked automatically by `lake test`) without checking generated `.lean` files into git.
-/

namespace Tests.SemDiff

structure ForwardDiffCase where
  name : String
  cFile : String
  tu : Core.TranslationUnit
  expectUB : Bool
  expectedExit? : Option Int := none
  expectedUBSubstr? : Option String := none

def allCases : List ForwardDiffCase :=
  [ { name := "01_bitfields_signed_bool_crossbyte"
      cFile := "tests/sem-diff/01_bitfields_signed_bool_crossbyte.c"
      tu := Tests.SemDiff.C_01_bitfields_signed_bool_crossbyte.tu
      expectUB := false, expectedExit? := some 42 }
  , { name := "10_global_init_and_local_static"
      cFile := "tests/sem-diff/10_global_init_and_local_static.c"
      tu := Tests.SemDiff.C_10_global_init_and_local_static.tu
      expectUB := false, expectedExit? := some 61 }
  , { name := "20_cerberus_int128_arith_switch"
      cFile := "tests/sem-diff/20_cerberus_int128_arith_switch.c"
      tu := Tests.SemDiff.C_20_cerberus_int128_arith_switch.tu
      expectUB := false, expectedExit? := some 0 }
  , { name := "30_audit_global_anon_union_narrow_ovf_and_int128"
      cFile := "tests/sem-diff/30_audit_global_anon_union_narrow_ovf_and_int128.c"
      tu := Tests.SemDiff.C_30_audit_global_anon_union_narrow_ovf_and_int128.tu
      expectUB := false, expectedExit? := some 0 } ]

end Tests.SemDiff
