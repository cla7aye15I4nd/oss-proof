import Tests.SemDiff.C_01_bitfields_signed_bool_crossbyte
import Tests.SemDiff.C_02_switch_fallthrough_nonfinal_default
import Tests.SemDiff.C_03_for_dowhile_continue
import Tests.SemDiff.C_04_goto_clight_while_switch
import Tests.SemDiff.C_05_float_double_arith_casts
import Tests.SemDiff.C_06_curl_unconst_and_ptr_int
import Tests.SemDiff.C_07_union_nested_anon_offsetof
import Tests.SemDiff.C_08_multidim_array_ptr_to_array
import Tests.SemDiff.C_09_local_initlist_compound_lit
import Tests.SemDiff.C_10_global_init_and_local_static
import Tests.SemDiff.C_11_c11_atomics
import Tests.SemDiff.C_12_openssl_curl_builtins
import Tests.SemDiff.C_13_fnptr_eq_null_indirect_call
import Tests.SemDiff.C_14_generic_selection_and_cond
import Tests.SemDiff.C_15_scope_shadowing_and_narrow_ints
import Tests.SemDiff.C_16_libc_mem_str_snprintf
import Tests.SemDiff.C_17_stmt_expr_and_predefined
import Tests.SemDiff.C_18_string_escapes_and_const_folding
import Tests.SemDiff.C_19_cerberus_anon_struct_union_init
import Tests.SemDiff.C_20_cerberus_int128_arith_switch
import Tests.SemDiff.C_21_cerberus_gnu_elvis_and_generic_lval
import Tests.SemDiff.C_22_cerberus_fnptr_deref_void_cast_and_global_clit
import Tests.SemDiff.C_23_deps_builtin_memops_and_ptr_memcmp
import Tests.SemDiff.C_24_gcc_torture_bitfield_cast_param_selfassign
import Tests.SemDiff.C_25_curl_cli_tool1394_cert_parser
import Tests.SemDiff.C_26_curl_cli_tool1623_rate_and_timeout
import Tests.SemDiff.C_27_curl_cli_tool2155_urlglob_and_test1234_1236
import Tests.SemDiff.C_28_curl_cli_tool1720_dirhie_and_url_parse
import Tests.SemDiff.C_29_curl_cli_argv_dispatch_and_exitcodes
import Tests.SemDiff.C_30_audit_global_anon_union_narrow_ovf_and_int128
import Tests.SemDiff.C_31_curl_c2lean_regressions
import Tests.SemDiff.C_ub_01_signed_int_overflow
import Tests.SemDiff.C_ub_02_intmin_mod_neg1
import Tests.SemDiff.C_ub_03_shift_overflow_and_neg
import Tests.SemDiff.C_ub_04_float_div_zero
import Tests.SemDiff.C_ub_05_float_to_int_overflow
import Tests.SemDiff.C_ub_06_builtin_ctzl_zero
import Tests.SemDiff.C_ub_07_bitfield_heap_oob
import Tests.SemDiff.C_ub_08_heap_uaf_read
import Tests.SemDiff.C_ub_09_cerberus_int128_signed_overflow
import Tests.SemDiff.C_ub_10_cerberus_shl_promotion_overflow
import Tests.SemDiff.C_ub_11_cerberus_end_of_lifetime
import Tests.SemDiff.C_ub_12_cerberus_int128_div_min_neg1
import Tests.SemDiff.C_ub_13_curl_cli_realloc_nonheap_ub
import Tests.SemDiff.C_ub_14_const_array_ro_write_ub
import Tests.SemDiff.C_ub_15_realloc_zero_c23_ub
import Tests.SemDiff.C_ub_16_int128_mul_overflow_ub

/-!
# Forward End-to-End C → `c2lean --core` → `Semantics.Exec` Differential Test Registry

Each entry pairs an original standalone C source file under `tests/sem-diff/` with its
mechanically generated `Core.TranslationUnit` produced by `oss-proof c2lean --core`.
`cproof diff-test` executes the ORIGINAL `.c` file via `clang -O0 -fsanitize=address,undefined,float-divide-by-zero`
and `clang -O2`, and verifies exact agreement with `Semantics.Exec.runProgram`.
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
  [
  { name := "01_bitfields_signed_bool_crossbyte", cFile := "tests/sem-diff/01_bitfields_signed_bool_crossbyte.c", tu := Tests.SemDiff.C_01_bitfields_signed_bool_crossbyte.tu, expectUB := false, expectedExit? := some 42 },
  { name := "02_switch_fallthrough_nonfinal_default", cFile := "tests/sem-diff/02_switch_fallthrough_nonfinal_default.c", tu := Tests.SemDiff.C_02_switch_fallthrough_nonfinal_default.tu, expectUB := false, expectedExit? := some 117 },
  { name := "03_for_dowhile_continue", cFile := "tests/sem-diff/03_for_dowhile_continue.c", tu := Tests.SemDiff.C_03_for_dowhile_continue.tu, expectUB := false, expectedExit? := some 37 },
  { name := "04_goto_clight_while_switch", cFile := "tests/sem-diff/04_goto_clight_while_switch.c", tu := Tests.SemDiff.C_04_goto_clight_while_switch.tu, expectUB := false, expectedExit? := some 41 },
  { name := "05_float_double_arith_casts", cFile := "tests/sem-diff/05_float_double_arith_casts.c", tu := Tests.SemDiff.C_05_float_double_arith_casts.tu, expectUB := false, expectedExit? := some 24 },
  { name := "06_curl_unconst_and_ptr_int", cFile := "tests/sem-diff/06_curl_unconst_and_ptr_int.c", tu := Tests.SemDiff.C_06_curl_unconst_and_ptr_int.tu, expectUB := false, expectedExit? := some 28 },
  { name := "07_union_nested_anon_offsetof", cFile := "tests/sem-diff/07_union_nested_anon_offsetof.c", tu := Tests.SemDiff.C_07_union_nested_anon_offsetof.tu, expectUB := false, expectedExit? := some 48 },
  { name := "08_multidim_array_ptr_to_array", cFile := "tests/sem-diff/08_multidim_array_ptr_to_array.c", tu := Tests.SemDiff.C_08_multidim_array_ptr_to_array.tu, expectUB := false, expectedExit? := some 40 },
  { name := "09_local_initlist_compound_lit", cFile := "tests/sem-diff/09_local_initlist_compound_lit.c", tu := Tests.SemDiff.C_09_local_initlist_compound_lit.tu, expectUB := false, expectedExit? := some 35 },
  { name := "10_global_init_and_local_static", cFile := "tests/sem-diff/10_global_init_and_local_static.c", tu := Tests.SemDiff.C_10_global_init_and_local_static.tu, expectUB := false, expectedExit? := some 61 },
  { name := "11_c11_atomics", cFile := "tests/sem-diff/11_c11_atomics.c", tu := Tests.SemDiff.C_11_c11_atomics.tu, expectUB := false, expectedExit? := some 37 },
  { name := "12_openssl_curl_builtins", cFile := "tests/sem-diff/12_openssl_curl_builtins.c", tu := Tests.SemDiff.C_12_openssl_curl_builtins.tu, expectUB := false, expectedExit? := some 38 },
  { name := "13_fnptr_eq_null_indirect_call", cFile := "tests/sem-diff/13_fnptr_eq_null_indirect_call.c", tu := Tests.SemDiff.C_13_fnptr_eq_null_indirect_call.tu, expectUB := false, expectedExit? := some 46 },
  { name := "14_generic_selection_and_cond", cFile := "tests/sem-diff/14_generic_selection_and_cond.c", tu := Tests.SemDiff.C_14_generic_selection_and_cond.tu, expectUB := false, expectedExit? := some 22 },
  { name := "15_scope_shadowing_and_narrow_ints", cFile := "tests/sem-diff/15_scope_shadowing_and_narrow_ints.c", tu := Tests.SemDiff.C_15_scope_shadowing_and_narrow_ints.tu, expectUB := false, expectedExit? := some 128 },
  { name := "16_libc_mem_str_snprintf", cFile := "tests/sem-diff/16_libc_mem_str_snprintf.c", tu := Tests.SemDiff.C_16_libc_mem_str_snprintf.tu, expectUB := false, expectedExit? := some 55 },
  { name := "17_stmt_expr_and_predefined", cFile := "tests/sem-diff/17_stmt_expr_and_predefined.c", tu := Tests.SemDiff.C_17_stmt_expr_and_predefined.tu, expectUB := false, expectedExit? := some 27 },
  { name := "18_string_escapes_and_const_folding", cFile := "tests/sem-diff/18_string_escapes_and_const_folding.c", tu := Tests.SemDiff.C_18_string_escapes_and_const_folding.tu, expectUB := false, expectedExit? := some 45 },
  { name := "19_cerberus_anon_struct_union_init", cFile := "tests/sem-diff/19_cerberus_anon_struct_union_init.c", tu := Tests.SemDiff.C_19_cerberus_anon_struct_union_init.tu, expectUB := false, expectedExit? := some 0 },
  { name := "20_cerberus_int128_arith_switch", cFile := "tests/sem-diff/20_cerberus_int128_arith_switch.c", tu := Tests.SemDiff.C_20_cerberus_int128_arith_switch.tu, expectUB := false, expectedExit? := some 0 },
  { name := "21_cerberus_gnu_elvis_and_generic_lval", cFile := "tests/sem-diff/21_cerberus_gnu_elvis_and_generic_lval.c", tu := Tests.SemDiff.C_21_cerberus_gnu_elvis_and_generic_lval.tu, expectUB := false, expectedExit? := some 0 },
  { name := "22_cerberus_fnptr_deref_void_cast_and_global_clit", cFile := "tests/sem-diff/22_cerberus_fnptr_deref_void_cast_and_global_clit.c", tu := Tests.SemDiff.C_22_cerberus_fnptr_deref_void_cast_and_global_clit.tu, expectUB := false, expectedExit? := some 0 },
  { name := "23_deps_builtin_memops_and_ptr_memcmp", cFile := "tests/sem-diff/23_deps_builtin_memops_and_ptr_memcmp.c", tu := Tests.SemDiff.C_23_deps_builtin_memops_and_ptr_memcmp.tu, expectUB := false, expectedExit? := some 0 },
  { name := "24_gcc_torture_bitfield_cast_param_selfassign", cFile := "tests/sem-diff/24_gcc_torture_bitfield_cast_param_selfassign.c", tu := Tests.SemDiff.C_24_gcc_torture_bitfield_cast_param_selfassign.tu, expectUB := false, expectedExit? := some 0 },
  { name := "25_curl_cli_tool1394_cert_parser", cFile := "tests/sem-diff/25_curl_cli_tool1394_cert_parser.c", tu := Tests.SemDiff.C_25_curl_cli_tool1394_cert_parser.tu, expectUB := false, expectedExit? := some 0 },
  { name := "26_curl_cli_tool1623_rate_and_timeout", cFile := "tests/sem-diff/26_curl_cli_tool1623_rate_and_timeout.c", tu := Tests.SemDiff.C_26_curl_cli_tool1623_rate_and_timeout.tu, expectUB := false, expectedExit? := some 0 },
  { name := "27_curl_cli_tool2155_urlglob_and_test1234_1236", cFile := "tests/sem-diff/27_curl_cli_tool2155_urlglob_and_test1234_1236.c", tu := Tests.SemDiff.C_27_curl_cli_tool2155_urlglob_and_test1234_1236.tu, expectUB := false, expectedExit? := some 0 },
  { name := "28_curl_cli_tool1720_dirhie_and_url_parse", cFile := "tests/sem-diff/28_curl_cli_tool1720_dirhie_and_url_parse.c", tu := Tests.SemDiff.C_28_curl_cli_tool1720_dirhie_and_url_parse.tu, expectUB := false, expectedExit? := some 0 },
  { name := "29_curl_cli_argv_dispatch_and_exitcodes", cFile := "tests/sem-diff/29_curl_cli_argv_dispatch_and_exitcodes.c", tu := Tests.SemDiff.C_29_curl_cli_argv_dispatch_and_exitcodes.tu, expectUB := false, expectedExit? := some 0 },
  { name := "30_audit_global_anon_union_narrow_ovf_and_int128", cFile := "tests/sem-diff/30_audit_global_anon_union_narrow_ovf_and_int128.c", tu := Tests.SemDiff.C_30_audit_global_anon_union_narrow_ovf_and_int128.tu, expectUB := false, expectedExit? := some 0 },
  { name := "31_curl_c2lean_regressions", cFile := "tests/sem-diff/31_curl_c2lean_regressions.c", tu := Tests.SemDiff.C_31_curl_c2lean_regressions.tu, expectUB := false, expectedExit? := some 42 },
  { name := "ub_01_signed_int_overflow", cFile := "tests/sem-diff/ub_01_signed_int_overflow.c", tu := Tests.SemDiff.C_ub_01_signed_int_overflow.tu, expectUB := true, expectedUBSubstr? := some "return value UB" },
  { name := "ub_02_intmin_mod_neg1", cFile := "tests/sem-diff/ub_02_intmin_mod_neg1.c", tu := Tests.SemDiff.C_ub_02_intmin_mod_neg1.tu, expectUB := true, expectedUBSubstr? := some "return value UB" },
  { name := "ub_03_shift_overflow_and_neg", cFile := "tests/sem-diff/ub_03_shift_overflow_and_neg.c", tu := Tests.SemDiff.C_ub_03_shift_overflow_and_neg.tu, expectUB := true, expectedUBSubstr? := some "return value UB" },
  { name := "ub_04_float_div_zero", cFile := "tests/sem-diff/ub_04_float_div_zero.c", tu := Tests.SemDiff.C_ub_04_float_div_zero.tu, expectUB := true, expectedUBSubstr? := some "evalExpr UB" },
  { name := "ub_05_float_to_int_overflow", cFile := "tests/sem-diff/ub_05_float_to_int_overflow.c", tu := Tests.SemDiff.C_ub_05_float_to_int_overflow.tu, expectUB := true, expectedUBSubstr? := some "evalExpr UB" },
  { name := "ub_06_builtin_ctzl_zero", cFile := "tests/sem-diff/ub_06_builtin_ctzl_zero.c", tu := Tests.SemDiff.C_ub_06_builtin_ctzl_zero.tu, expectUB := true, expectedUBSubstr? := some "__builtin_ctzl(0) UB" },
  { name := "ub_07_bitfield_heap_oob", cFile := "tests/sem-diff/ub_07_bitfield_heap_oob.c", tu := Tests.SemDiff.C_ub_07_bitfield_heap_oob.tu, expectUB := true, expectedUBSubstr? := some "storeBitfield memory UB" },
  { name := "ub_08_heap_uaf_read", cFile := "tests/sem-diff/ub_08_heap_uaf_read.c", tu := Tests.SemDiff.C_ub_08_heap_uaf_read.tu, expectUB := true, expectedUBSubstr? := some "load UB" },
  { name := "ub_09_cerberus_int128_signed_overflow", cFile := "tests/sem-diff/ub_09_cerberus_int128_signed_overflow.c", tu := Tests.SemDiff.C_ub_09_cerberus_int128_signed_overflow.tu, expectUB := true, expectedUBSubstr? := some "evalExpr UB" },
  { name := "ub_10_cerberus_shl_promotion_overflow", cFile := "tests/sem-diff/ub_10_cerberus_shl_promotion_overflow.c", tu := Tests.SemDiff.C_ub_10_cerberus_shl_promotion_overflow.tu, expectUB := true, expectedUBSubstr? := some "evalExpr UB" },
  { name := "ub_11_cerberus_end_of_lifetime", cFile := "tests/sem-diff/ub_11_cerberus_end_of_lifetime.c", tu := Tests.SemDiff.C_ub_11_cerberus_end_of_lifetime.tu, expectUB := true, expectedUBSubstr? := some "load UB" },
  { name := "ub_12_cerberus_int128_div_min_neg1", cFile := "tests/sem-diff/ub_12_cerberus_int128_div_min_neg1.c", tu := Tests.SemDiff.C_ub_12_cerberus_int128_div_min_neg1.tu, expectUB := true, expectedUBSubstr? := some "evalExpr UB" },
  { name := "ub_13_curl_cli_realloc_nonheap_ub", cFile := "tests/sem-diff/ub_13_curl_cli_realloc_nonheap_ub.c", tu := Tests.SemDiff.C_ub_13_curl_cli_realloc_nonheap_ub.tu, expectUB := true, expectedUBSubstr? := some "realloc non-heap pointer" },
  { name := "ub_14_const_array_ro_write_ub", cFile := "tests/sem-diff/ub_14_const_array_ro_write_ub.c", tu := Tests.SemDiff.C_ub_14_const_array_ro_write_ub.tu, expectUB := true, expectedUBSubstr? := some "store memory UB" },
  { name := "ub_15_realloc_zero_c23_ub", cFile := "tests/sem-diff/ub_15_realloc_zero_c23_ub.c", tu := Tests.SemDiff.C_ub_15_realloc_zero_c23_ub.tu, expectUB := true, expectedUBSubstr? := some "realloc(non-null, 0) C23 UB" },
  { name := "ub_16_int128_mul_overflow_ub", cFile := "tests/sem-diff/ub_16_int128_mul_overflow_ub.c", tu := Tests.SemDiff.C_ub_16_int128_mul_overflow_ub.tu, expectUB := true, expectedUBSubstr? := some "evalExpr UB" }
  ]

end Tests.SemDiff
