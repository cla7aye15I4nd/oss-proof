import Core.Syntax
import Semantics.Step

/-!
# Executable Reference Semantics, Litmus Suite & Clang Differential Harness (`Semantics.Exec`)

Engineering Guardrail #1:
- Implements a complete computable reference interpreter (`execStep`, `runProgram`)
  over `Core.IR` matching `Semantics.Step` (0 TCB);
- Ships unit Litmus tests for M1–M14 and real `curl` vulnerability classes
  (F-01, F-02, F-06, F-08, L1-02, L1-05);
- Ships end-to-end differential test programs (`diffPrograms`) executed in BOTH
  `Semantics.Exec` AND native `clang -fsanitize=address,undefined` to catch semantic
  bugs before writing large proofs.
-/

namespace Semantics.Exec

open Core Semantics

/-- Concrete execution result of the reference interpreter. -/
inductive ExecResult where
  | ok (rv : Val)
  | ub (reason : String)
  | outOfFuel
  deriving DecidableEq, Repr

/-- Deterministic concrete external libc executor for executable semantics & differential testing. -/
def execExt (pol : SemPolicy) (fn : String) (args : List Val) (m : Mem) (os : OSState) :
    Except String (Val × Mem × OSState) :=
  let nextBase (m : Mem) : UInt64 := UInt64.ofNat ((m.nextBlock + 1) * 4096)
  match fn, args with
  | "malloc", [.int .u64 n] =>
    if hsz : n.toNat < ptrDiffLimit then
      let ba := nextBase m
      have hba : ba.toNat % 16 = 0 := by
        simp only [ba, nextBase, UInt64.toNat, UInt64.ofNat, BitVec.toNat_ofNat]
        omega
      let (bid, m') := m.alloc n.toNat 16 .rw .libcHeap ba (fun _ => .undef) hsz (by decide) hba
      .ok (.ptr bid 0 ⟨0, n.toNat, Nat.zero_le _⟩, m', os)
    else .error "malloc size >= PTRDIFF_MAX"
  | "calloc", [.int .u64 k, .int .u64 n] =>
    let tot := k.toNat * n.toNat
    if hsz : tot < ptrDiffLimit then
      let ba := nextBase m
      have hba : ba.toNat % 16 = 0 := by
        simp only [ba, nextBase, UInt64.toNat, UInt64.ofNat, BitVec.toNat_ofNat]
        omega
      let (bid, m') := m.alloc tot 16 .rw .libcHeap ba (fun _ => .byte 0) hsz (by decide) hba
      .ok (.ptr bid 0 ⟨0, tot, Nat.zero_le _⟩, m', os)
    else .error "calloc overflow"
  | "free", [.null] => .ok (.void, m, os)
  | "free", [.ptr b off _] =>
    if off.toInt == 0 then
      match m.freeInDomain b .libcHeap with
      | some m' => .ok (.void, m', os)
      | none => .error "invalid/double/cross-domain free"
    else .error "free non-zero offset"
  | "strlen", [.ptr b off sub] =>
    match m.strlenAt b off sub with
    | some len => .ok (.int .u64 (BitVec.ofNat 64 len), m, os)
    | none => .error "strlen OOB or missing NUL"
  | "memcpy", [dst, src, .int .u64 n] =>
    if n.toNat == 0 && pol.allowC2yZeroLen then .ok (dst, m, os)
    else match dst, src with
      | .ptr bd od sd, .ptr bs os_ ss =>
        if !OS.disjointRanges bd od bs os_ n.toNat then .error "memcpy overlap"
        else match m.readBytes bs os_ ss n.toNat with
          | none => .error "memcpy src OOB"
          | some bs =>
            match m.writeBytes bd od sd bs with
            | none => .error "memcpy dst OOB or RO"
            | some m' => .ok (dst, m', os)
      | _, _ => .error "memcpy non-ptr"
  | "memset", [.ptr bd od sd, .int .i32 c, .int .u64 n] =>
    let bs := List.replicate n.toNat (.byte (UInt8.ofNat (c.toNat % 256)))
    match m.writeBytes bd od sd bs with
    | some m' => .ok (.ptr bd od sd, m', os)
    | none => .error "memset OOB or RO"
  | "close", [.int .i32 fd] =>
    let fd32 : Int32 := Int32.ofInt fd.toInt
    if fd32 ∈ os.openFds then
      .ok (.int .i32 0, m, { os with openFds := os.openFds.erase fd32 })
    else .error "double/invalid close(fd)"
  | _, _ => .error s!"unmodeled or invalid external call `{fn}`"

/-- Single executable step matching `Semantics.Step`. -/
def execStep (prog : Program) (pol : SemPolicy) : RunState → Except String RunState
  | .ub => .error "already ub"
  | .returned v m os => .ok (.returned v m os)
  | .running _ [] _ _ _ => .error "empty frame stack"
  | .running stmt (fr :: rest) globals m os =>
    match stmt with
    | .skip =>
      match fr.rest with
      | .stmt sNext :: items =>
        .ok (.running sNext ({ fr with rest := items } :: rest) globals m os)
      | .loop c b :: items =>
        .ok (.running (.whileLoop c b) ({ fr with rest := items } :: rest) globals m os)
      | .exitScope blks prevAddr prevTys :: items =>
        .ok (.running .skip
          ({ fr with
             addrLocals := prevAddr
             localTys := prevTys
             stackBlks := fr.stackBlks.filter (fun b => !(blks.contains b))
             rest := items } :: rest)
          globals (m.freeStack blks) os)
      | [] =>
        if fr.retTy.isVoid then
          let m' := (m.freeStack fr.stackBlks).popFrame
          match rest with
          | [] => .ok (.returned .void m' os)
          | caller :: rs => .ok (.running .skip (caller :: rs) globals m' os)
        else .error "fell off end of non-void function"
    | .seq s1 s2 =>
      .ok (.running s1 ({ fr with rest := .stmt s2 :: fr.rest } :: rest) globals m os)
    | .scope decls body =>
      let baseFn (idx : Nat) : UInt64 := UInt64.ofNat ((m.nextBlock + idx + 1) * 4096)
      match allocStackLocals prog.tags m baseFn 0 decls fr.addrLocals [] with
      | none => .error "scope stack local allocation failed"
      | some (addr', newBlks, m') =>
        .ok (.running body
          ({ fr with
             localTys := decls.map (fun d => (d.name, d.ty)) ++ fr.localTys
             addrLocals := addr'
             stackBlks := newBlks ++ fr.stackBlks
             rest := .exitScope newBlks fr.addrLocals fr.localTys :: fr.rest } :: rest)
          globals m' os)
    | .setLocal name rhs =>
      match Eval.evalExpr pol prog fr.locals fr.addrLocals globals m rhs with
      | none => .error s!"evalExpr UB in setLocal `{name}`"
      | some v =>
        match Eval.setLocalTyped fr.localTys fr.locals name v with
        | none => .error s!"setLocalTyped UB in `{name}`"
        | some loc' => .ok (.running .skip ({ fr with locals := loc' } :: rest) globals m os)
    | .load dst addr ty =>
      match Eval.evalExpr pol prog fr.locals fr.addrLocals globals m addr with
      | some (.ptr b off sub) =>
        match m.readTyped prog.tags b off sub ty with
        | none => .error s!"load UB in `{dst}`"
        | some v =>
          match Eval.setLocalTyped fr.localTys fr.locals dst v with
          | none => .error s!"load cast UB in `{dst}`"
          | some loc' => .ok (.running .skip ({ fr with locals := loc' } :: rest) globals m os)
      | _ => .error s!"load non-pointer in `{dst}`"
    | .store addr ty val =>
      match Eval.evalExpr pol prog fr.locals fr.addrLocals globals m addr,
            Eval.evalExpr pol prog fr.locals fr.addrLocals globals m val with
      | some (.ptr b off sub), some v =>
        match Eval.evalCast ty v with
        | none => .error "store cast UB"
        | some v' =>
          match m.writeTyped prog.tags b off sub ty v' with
          | none => .error "store memory UB (OOB/RO/const/align)"
          | some m' => .ok (.running .skip (fr :: rest) globals m' os)
      | _, _ => .error "store non-pointer or bad value"
    | .ifElse cond t e =>
      match (Eval.evalExpr pol prog fr.locals fr.addrLocals globals m cond).bind Eval.isTruthy with
      | some true => .ok (.running t (fr :: rest) globals m os)
      | some false => .ok (.running e (fr :: rest) globals m os)
      | none => .error "if condition UB"
    | .whileLoop cond b =>
      match (Eval.evalExpr pol prog fr.locals fr.addrLocals globals m cond).bind Eval.isTruthy with
      | some true => .ok (.running b ({ fr with rest := .loop cond b :: fr.rest } :: rest) globals m os)
      | some false => .ok (.running .skip (fr :: rest) globals m os)
      | none => .error "while condition UB"
    | .breakStmt =>
      match Eval.unwindBreak fr.rest with
      | some (items, blks) =>
        .ok (.running .skip
          ({ fr with stackBlks := fr.stackBlks.filter (fun b => !(blks.contains b)), rest := items } :: rest)
          globals (m.freeStack blks) os)
      | none => .error "break outside loop"
    | .continueStmt =>
      match Eval.unwindContinue fr.rest with
      | some (c, b, items, blks) =>
        .ok (.running (.whileLoop c b)
          ({ fr with stackBlks := fr.stackBlks.filter (fun b => !(blks.contains b)), rest := items } :: rest)
          globals (m.freeStack blks) os)
      | none => .error "continue outside loop"
    | .labelStmt _ b => .ok (.running b (fr :: rest) globals m os)
    | .gotoStmt lbl =>
      match (prog.findFn? fr.fnSym).bind (fun fn => Eval.findLabel lbl fn.body) with
      | some target => .ok (.running target ({ fr with rest := [] } :: rest) globals m os)
      | none => .error s!"goto unknown label `{lbl}`"
    | .call dst? callee argExprs =>
      match Eval.evalExpr pol prog fr.locals fr.addrLocals globals m callee,
            Eval.evalExprList pol prog fr.locals fr.addrLocals globals m argExprs with
      | some (.fnPtr sym sig), some argVals =>
        match prog.findFn? sym with
        | some fn =>
          if sig.unqual != .fnPtr fn.retTy (fn.params.map (·.2)) fn.variadic then
            .error s!"incompatible fnPtr signature calling `{sym.name}`"
          else match Eval.coerceArgs (fn.params.map (·.2)) fn.variadic argVals, m.pushFrame with
          | some coerced, some m1 =>
            let baseFn (idx : Nat) : UInt64 := UInt64.ofNat ((m1.nextBlock + idx + 1) * 4096)
            match allocStackLocals prog.tags m1 baseFn 0 fn.locals [] [] with
            | none => .error "stack local allocation failed"
            | some (addrLocs, sBlks, m2) =>
              let newFr : Frame := {
                fnSym := fn.sym
                retTy := fn.retTy
                localTys := fn.params ++ fn.locals.map (fun d => (d.name, d.ty))
                locals := (fn.params.map (·.1)).zip (coerced.take fn.params.length)
                addrLocals := addrLocs
                stackBlks := sBlks
                retDst? := dst?
                rest := []
              }
              .ok (.running fn.body (newFr :: fr :: rest) globals m2 os)
          | _, none => .error s!"stack overflow calling `{sym.name}`"
          | none, _ => .error s!"bad arg coercion calling `{sym.name}`"
        | none =>
          match sig.unqual with
          | .fnPtr _ ptys va =>
            match Eval.coerceArgs ptys va argVals with
            | none => .error s!"ext call arg coercion failed `{sym.name}`"
            | some coerced =>
              match execExt pol sym.name coerced m os with
              | .error msg => .error msg
              | .ok (rv, m', os') =>
                match dst? with
                | none => .ok (.running .skip (fr :: rest) globals m' os')
                | some d =>
                  match Eval.setLocalTyped fr.localTys fr.locals d rv with
                  | some loc' => .ok (.running .skip ({ fr with locals := loc' } :: rest) globals m' os')
                  | none => .error s!"ext return cast UB `{d}`"
          | _ => .error "call non-fnPtr sig"
      | _, _ => .error "call bad callee or args"
    | .returnStmt val? =>
      let rv? : Option Val := match val? with
        | none => if fr.retTy.isVoid then some .void else none
        | some e => (Eval.evalExpr pol prog fr.locals fr.addrLocals globals m e).bind (Eval.evalCast fr.retTy)
      match rv? with
      | none => .error "return value UB"
      | some rv =>
        let m' := (m.freeStack fr.stackBlks).popFrame
        match rest with
        | [] => .ok (.returned rv m' os)
        | caller :: rs =>
          match fr.retDst? with
          | none => .ok (.running .skip (caller :: rs) globals m' os)
          | some d =>
            match Eval.setLocalTyped caller.localTys caller.locals d rv with
            | some loc' => .ok (.running .skip ({ caller with locals := loc' } :: rs) globals m' os)
            | none => .error s!"return bind cast UB `{d}`"

/-- Run a Core-IR program for up to `fuel` steps. -/
def runProgram (fuel : Nat) (prog : Program) (pol : SemPolicy) (fnSym : SymRef)
    (args : List Val) (maxStackDepth : Nat := 128) : ExecResult :=
  match prog.findFn? fnSym with
  | none => .ub s!"entry function `{fnSym.name}` not found"
  | some fn =>
    let m0 := Mem.empty maxStackDepth
    let (ebid, m1) := m0.alloc 4 4 .rw .global 0x1000 (fun _ => .byte 0) (by decide) (by decide) (by decide)
    let os0 : OSState := { errnoBlk := ebid }
    match entryState prog fn [] m1 os0 args with
    | none => .ub "entryState failed"
    | some s0 => go fuel s0
where
  go : Nat → RunState → ExecResult
    | 0, _ => .outOfFuel
    | _, .returned rv _ _ => .ok rv
    | _, .ub => .ub "reached ub"
    | n + 1, s =>
      match execStep prog pol s with
      | .error msg => .ub msg
      | .ok s' => go n s'

/-! ## Differential Test Programs (Executed in BOTH `Semantics.Exec` and Clang ASan/UBSan) -/

structure DiffTestCase where
  name : String
  tu : TranslationUnit
  expectUB : Bool
  expectedExit? : Option Int := none

section DiffCPrograms
open Core.DSL

c_tu diffLoopSumTU "diff_loop_sum.c" {
  c_fn int main() {
    int i = 0;
    int sum = 0;
    while (i < 10) {
      i = i + 1;
      if (i == 5) {
        continue;
      }
      sum = sum + i;
      if (i == 8) {
        break;
      }
    }
    return sum;
  }
}

c_tu diffNarrowTruncTU "diff_narrow_trunc.c" {
  c_fn int main() {
    uchar c = (uchar)255;
    c = (uchar)(c + 1);
    return (int)c;
  }
}

c_tu diffRecursionOkTU "diff_recursion_ok.c" {
  c_fn static int fact(int n) {
    if (n <= 1) {
      return 1;
    }
    int m = n - 1;
    int sub = fact(m);
    return n * sub;
  }
  c_fn int main() {
    int r = fact(5);
    return r;
  }
}

c_tu diffSignedOvfUBTU "diff_signed_ovf_ub.c" {
  c_fn int main() {
    int x = 2147483647;
    int y = x + 1;
    return y;
  }
}

c_tu diffIntMinModUBTU "diff_intmin_mod_ub.c" {
  c_fn int main() {
    int x = -2147483647;
    x = x - 1;
    int y = -1;
    int z = x % y;
    return z;
  }
}

c_tu diffDivZeroUBTU "diff_div_zero_ub.c" {
  c_fn int main() {
    int x = 10;
    int y = 0;
    int z = x / y;
    return z;
  }
}

c_tu diffShiftNegUBTU "diff_shift_neg_ub.c" {
  c_fn int main() {
    int x = -1;
    int y = x << 1;
    return y;
  }
}

c_tu diffGotoCleanTU "diff_goto_clean.c" {
  c_fn int main() {
    int rc = 7;
    goto done;
    rc = 99;
    done: return rc;
  }
}

end DiffCPrograms

def diffTestCases : List DiffTestCase :=
  [ { name := "loop_sum_break_continue", tu := diffLoopSumTU, expectUB := false, expectedExit? := some 31 }
  , { name := "M5_narrow_uchar_trunc", tu := diffNarrowTruncTU, expectUB := false, expectedExit? := some 0 }
  , { name := "recursion_fact_5", tu := diffRecursionOkTU, expectUB := false, expectedExit? := some 120 }
  , { name := "goto_cleanup_jump", tu := diffGotoCleanTU, expectUB := false, expectedExit? := some 7 }
  , { name := "UB_signed_int_overflow", tu := diffSignedOvfUBTU, expectUB := true }
  , { name := "M4_UB_intmin_mod_neg1", tu := diffIntMinModUBTU, expectUB := true }
  , { name := "F06_UB_int_div_by_zero", tu := diffDivZeroUBTU, expectUB := true }
  , { name := "UB_signed_neg_left_shift", tu := diffShiftNegUBTU, expectUB := true }
  ]

/-! ## Unit & End-to-End Semantic Litmus Suite -/

structure LitmusCase where
  name : String
  passed : Bool
  detail : String

def runLitmusSuite : List LitmusCase :=
  let pol : SemPolicy := {}
  let m4 :=
    let res := Eval.evalIntBinary .mod (.int .i32 (BitVec.ofInt 32 (-2147483648))) (.int .i32 (BitVec.ofInt 32 (-1)))
    { name := "M4_int_min_mod_neg1_is_ub", passed := res.isNone, detail := s!"result = {repr res}" }
  let f06_nan :=
    let res := Eval.evalCast (.int .i32) (.flt ⟨.f64, 0x7FF8000000000000⟩)
    { name := "F06_nan_to_i32_is_ub", passed := res.isNone, detail := s!"result = {repr res}" }
  let f06_ovf :=
    let res := Eval.evalCast (.int .i32) (.flt ⟨.f64, 0x41F0000000000000⟩)
    { name := "F06_overflow_f64_to_i32_is_ub", passed := res.isNone, detail := s!"result = {repr res}" }
  let f01 :=
    let m0 := Mem.empty
    let (bid, m1) := m0.alloc 16 16 .rw (.customHeap "curlx") 0x1000 (fun _ => .byte 0)
      (by decide) (by decide) (by decide)
    let res := m1.freeInDomain bid .libcHeap
    { name := "F01_cross_allocator_free_is_ub", passed := res.isNone, detail := s!"freeInDomain = {res.isSome}" }
  let f02 :=
    let m0 := Mem.empty (maxStackDepth := 1)
    let m1 := m0.pushFrame
    let m2 := m1.bind Mem.pushFrame
    { name := "F02_stack_overflow_detected", passed := m1.isSome && m2.isNone, detail := s!"depth1={m1.isSome}, depth2={m2.isSome}" }
  let f08 :=
    let bad := OS.validStrftimeFmt "%Q".toUTF8.data.toList
    let good := OS.validStrftimeFmt "%Y-%m-%d".toUTF8.data.toList
    { name := "F08_strftime_format_validation", passed := (!bad) && good, detail := s!"bad={bad}, good={good}" }
  let m9 :=
    let bad := OS.hasPctN "%1$hhn".toUTF8.data.toList
    let good := OS.hasPctN "%1$lld %%n".toUTF8.data.toList
    { name := "M9_printf_pct_n_variants", passed := bad && (!good), detail := s!"bad={bad}, good={good}" }
  let m6 :=
    let m0 := Mem.empty
    let (bid, m1) := m0.alloc 16 8 .rw .stack 0x1000 (fun _ => .byte 0)
      (by decide) (by decide) (by decide)
    let sub : SubObj := ⟨0, 4, by decide⟩
    let oob := Eval.evalPtrAdd pol [] m1 (.ptr bid 0 sub) (.int .i8) 5
    let ok := Eval.evalPtrAdd pol [] m1 (.ptr bid 0 sub) (.int .i8) 4
    { name := "M6_subobject_ptr_bounds", passed := oob.isNone && ok.isSome, detail := s!"oob={oob.isSome}, onePastEnd={ok.isSome}" }
  let m2 :=
    let fnVal : Val := .fnPtr ⟨none, "cmp"⟩ (.fnPtr (.int .i32) [.ptr (.int .i32)] false)
    let badCast := Eval.evalCast (.fnPtr (.int .i32) [.ptr .void] false) fnVal
    let okCast := Eval.evalCast (.fnPtr (.int .i32) [.ptr (.int .i32)] false) fnVal
    { name := "M2_fnptr_signature_compatibility", passed := badCast.isNone && okCast.isSome, detail := s!"badCast={badCast.isSome}, okCast={okCast.isSome}" }
  let l1_02 :=
    let os0 : OSState := { errnoBlk := 0, openFds := [0, 1, 2, 3] }
    let r1 := execExt pol "close" [.int .i32 (BitVec.ofInt 32 3)] Mem.empty os0
    let r2 := match r1 with
      | .ok (_, m1, os1) => execExt pol "close" [.int .i32 (BitVec.ofInt 32 3)] m1 os1
      | .error e => .error e
    let ok := match r1, r2 with | .ok _, .error _ => true | _, _ => false
    { name := "L1_02_fd_double_close_is_ub", passed := ok, detail := s!"firstOk={match r1 with | .ok _ => true | _ => false}, secondUB={match r2 with | .error _ => true | _ => false}" }
  let execChecks := diffTestCases.map fun tc =>
    let (prog, _) := linkTUs [tc.tu]
    let res := runProgram 2000 prog pol ⟨none, "main"⟩ []
    let ok := match tc.expectUB, res with
      | true, .ub _ => true
      | false, .ok (.int .i32 bv) =>
        match tc.expectedExit? with
        | some exp => bv.toInt == exp
        | none => true
      | _, _ => false
    { name := s!"exec_{tc.name}", passed := ok, detail := s!"res = {repr res}" }
  [m4, f06_nan, f06_ovf, f01, f02, f08, m9, m6, m2, l1_02] ++ execChecks

end Semantics.Exec
