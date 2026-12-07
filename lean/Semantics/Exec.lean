import Semantics.Step

/-!
# Executable Reference Semantics & UB Litmus Test Suite (`Semantics.Exec`)

Engineering Guardrail #1: Before scaling proofs, validate the semantics as an
executable interpreter against standard C UB cases (M1–M14) and real vulnerability
micro-reproducers (F-01, F-02, F-06, F-08, L1-02, etc.).
-/

namespace Semantics.Exec

open Core Semantics

structure LitmusCase where
  name : String
  passed : Bool
  detail : String

/-- Run the built-in semantic regression & vulnerability Litmus suite. -/
def runLitmusSuite : List LitmusCase :=
  let pol : SemPolicy := {}
  -- 1. M4: INT_MIN % -1 must be UB (none)
  let m4 :=
    let res := Eval.evalIntBinary .mod (.int .i32 (BitVec.ofInt 32 (-2147483648))) (.int .i32 (BitVec.ofInt 32 (-1)))
    { name := "M4_int_min_mod_neg1_is_ub"
      passed := res.isNone
      detail := s!"result = {repr res}" }
  -- 2. F-06: float NaN / out-of-range double -> int32 cast must be UB
  let f06_nan :=
    let nanBits : UInt64 := 0x7FF8000000000000
    let res := Eval.evalCast (.int .i32) (.flt ⟨.f64, nanBits⟩)
    { name := "F06_nan_to_i32_is_ub"
      passed := res.isNone
      detail := s!"result = {repr res}" }
  let f06_ovf :=
    let bigBits : UInt64 := 0x41F0000000000000 -- 2^32 = 4294967296.0 > INT32_MAX
    let res := Eval.evalCast (.int .i32) (.flt ⟨.f64, bigBits⟩)
    { name := "F06_overflow_f64_to_i32_is_ub"
      passed := res.isNone
      detail := s!"result = {repr res}" }
  -- 3. F-01: cross-allocator free (customHeap freed via libcHeap) must fail (none)
  let f01 :=
    let m0 := Mem.empty
    let (bid, m1) := m0.alloc 16 16 .rw (.customHeap "curlx") 0x1000 (fun _ => .byte 0)
      (by decide) (by decide) (by decide)
    let res := m1.freeInDomain bid .libcHeap
    { name := "F01_cross_allocator_free_is_ub"
      passed := res.isNone
      detail := s!"freeInDomain = {res.isSome}" }
  -- 4. F-02: unbounded recursion stack depth exhaustion must fail (none)
  let f02 :=
    let m0 := Mem.empty (maxStackDepth := 1)
    let m1 := m0.pushFrame
    let m2 := m1.bind Mem.pushFrame
    { name := "F02_stack_overflow_detected"
      passed := m1.isSome && m2.isNone
      detail := s!"depth1={m1.isSome}, depth2={m2.isSome}" }
  -- 5. F-08: invalid strftime format `%Q` rejected, valid `%Y-%m-%d` accepted
  let f08 :=
    let bad := OS.validStrftimeFmt "%Q".toUTF8.data.toList
    let good := OS.validStrftimeFmt "%Y-%m-%d".toUTF8.data.toList
    { name := "F08_strftime_format_validation"
      passed := (!bad) && good
      detail := s!"bad={bad}, good={good}" }
  -- 6. M9: printf `%1$hhn` count specifier detected
  let m9 :=
    let bad := OS.hasPctN "%1$hhn".toUTF8.data.toList
    let good := OS.hasPctN "%1$lld %%n".toUTF8.data.toList
    { name := "M9_printf_pct_n_variants"
      passed := bad && (!good)
      detail := s!"bad={bad}, good={good}" }
  -- 7. M6: subobject pointer arithmetic beyond field bounds is UB even inside live allocation
  let m6 :=
    let m0 := Mem.empty
    let (bid, m1) := m0.alloc 16 8 .rw .stack 0x1000 (fun _ => .byte 0)
      (by decide) (by decide) (by decide)
    let sub : SubObj := ⟨0, 4, by decide⟩ -- 4-byte subobject inside 16-byte struct
    let oob := Eval.evalPtrAdd pol [] m1 (.ptr bid 0 sub) (.int .i8) 5
    let ok := Eval.evalPtrAdd pol [] m1 (.ptr bid 0 sub) (.int .i8) 4 -- one-past-end of subobject
    { name := "M6_subobject_ptr_bounds"
      passed := oob.isNone && ok.isSome
      detail := s!"oob={oob.isSome}, onePastEnd={ok.isSome}" }
  -- 8. M2: incompatible function pointer cast rejected
  let m2 :=
    let fnVal : Val := .fnPtr ⟨none, "cmp"⟩ (.fnPtr (.int .i32) [.ptr (.int .i32)] false)
    let badCast := Eval.evalCast (.fnPtr (.int .i32) [.ptr .void] false) fnVal
    let okCast := Eval.evalCast (.fnPtr (.int .i32) [.ptr (.int .i32)] false) fnVal
    { name := "M2_fnptr_signature_compatibility"
      passed := badCast.isNone && okCast.isSome
      detail := s!"badCast={badCast.isSome}, okCast={okCast.isSome}" }
  [m4, f06_nan, f06_ovf, f01, f02, f08, m9, m6, m2]

end Semantics.Exec
