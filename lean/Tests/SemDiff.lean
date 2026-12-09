import Lean
import Tests.SemDiff.C_01_bitfields_signed_bool_crossbyte
import Tests.SemDiff.C_10_global_init_and_local_static
import Tests.SemDiff.C_20_cerberus_int128_arith_switch
import Tests.SemDiff.C_30_audit_global_anon_union_narrow_ovf_and_int128

/-!
# Kernel `.olean` Single-Source-of-Truth Roundtrip Fixtures (`Tests.SemDiff`)

Holds 4 representative `c2lean --core` translation units compiled into kernel-checked
`.olean` constants via `CoreLoader`'s `core_tu` command. `Tool.Main` extracts each
`Core.TranslationUnit` directly from the compiled `.olean` (`CoreLoader.Macro.loadTuFromEnv`)
and verifies exact `DecidableEq` equality against `CoreLoader.Json.loadTUFile` as well as
forward Lean-vs-Clang differential execution on `Semantics.step`.
-/

namespace Tests.SemDiff

structure ForwardDiffCase where
  name : String
  cFile : String
  tuDecl : Lean.Name
  expectUB : Bool
  expectedExit? : Option Int := none
  expectedUBSubstr? : Option String := none

def allCases : List ForwardDiffCase :=
  [ { name := "01_bitfields_signed_bool_crossbyte"
      cFile := "tests/sem-diff/01_bitfields_signed_bool_crossbyte.c"
      tuDecl := `Tests.SemDiff.C_01_bitfields_signed_bool_crossbyte.tu
      expectUB := false, expectedExit? := some 42 }
  , { name := "10_global_init_and_local_static"
      cFile := "tests/sem-diff/10_global_init_and_local_static.c"
      tuDecl := `Tests.SemDiff.C_10_global_init_and_local_static.tu
      expectUB := false, expectedExit? := some 61 }
  , { name := "20_cerberus_int128_arith_switch"
      cFile := "tests/sem-diff/20_cerberus_int128_arith_switch.c"
      tuDecl := `Tests.SemDiff.C_20_cerberus_int128_arith_switch.tu
      expectUB := false, expectedExit? := some 0 }
  , { name := "30_audit_global_anon_union_narrow_ovf_and_int128"
      cFile := "tests/sem-diff/30_audit_global_anon_union_narrow_ovf_and_int128.c"
      tuDecl := `Tests.SemDiff.C_30_audit_global_anon_union_narrow_ovf_and_int128.tu
      expectUB := false, expectedExit? := some 0 } ]

end Tests.SemDiff
