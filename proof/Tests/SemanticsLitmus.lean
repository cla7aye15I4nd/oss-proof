import Tests.Run
import Libc

/-!
# C11 / POSIX Operational Semantics UB Litmus Suite (`Tests.SemanticsLitmus`)

Unit and end-to-end semantic Litmus tests covering C11 UB and memory-safety
classes (signed overflow, cross-allocator free, unbounded stack recursion,
float-to-int overflow, `strftime` format UB, printf `%n`, FD double-close,
subobject bounds, strict fn-ptr calls, Cerberus PNVI provenance, N3322 zero-length operations, program
termination by `exit`/`abort`, the `argc`/`argv` that `Tests.Run` gives `main`, struct/union values,
and POSIX asynchronous signal delivery with its handler-context restrictions).
-/

namespace Tests.SemanticsLitmus

open Core Semantics Tests.Run

structure LitmusCase where
  name : String
  passed : Bool
  detail : String

private def tAlloc (m : Mem) (sz al : Nat) (perm : Perm) (dom : AllocDomain) (ba : UInt64)
    (init : Nat → MemByte) (hsz : sz < ptrDiffLimit := by decide) (hal : 0 < al := by decide) : BlockId × Mem :=
  let ⟨b, hpos, hba, hdisj⟩ := m.pickBase ba sz al hal
  m.alloc sz al perm dom b init hsz hal hpos hba hdisj

/-- POSIX asynchronous signal delivery: `Semantics.deliverSignal`, `Semantics.sigCtxOk`, `OSState.sealSig`. -/
def signalLitmus : List LitmusCase :=
  let sigTy : CTy := .fnPtr .void [.int .i32] false
  let hRef : Expr := .addrOfFn ⟨none, "h"⟩ .void [.int .i32] false
  let writeH : Stmt := .call none (.addrOfFn ⟨none, "write"⟩ (.int .i64) [.int .i32, .ptr (.const_ .void), .int .u64] false)
    [.intLit .i32 1, .strLit [72], .intLit .u64 1]
  -- `main` optionally installs `h` for signal 10, then counts to 20 and returns the count.
  let sigProg (install : Bool) (hLocals : List LocalDecl) (hBody : Stmt) : Program :=
    linkTUs [{
      tuId := "sig.c", cFile := "sig.c"
      globals := [{ sym := ⟨none, "g"⟩, ty := .int .i32 }]
      fns := [
        { sym := ⟨none, "h"⟩, retTy := .void, params := [("sig", .int .i32)], variadic := false, locals := hLocals, body := hBody },
        { sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false, locals := [⟨"i", .int .i32, false⟩]
          body := .seq
            (if install then .call none (.addrOfFn ⟨none, "signal"⟩ sigTy [.int .i32, sigTy] false) [.intLit .i32 10, hRef] else .skip)
            (.seq (.setLocal "i" (.intLit .i32 0))
              (.seq (.whileLoop (.binary .lt (.var "i" (.int .i32)) (.intLit .i32 20) (.int .i32))
                  (.setLocal "i" (.binary .add (.var "i" (.int .i32)) (.intLit .i32 1) (.int .i32))))
                (.returnStmt (some (.var "i" (.int .i32)))))) }
      ]
    }]
  let sigRun (prog : Program) (sigAt : Nat → Option Int) : ExecTrace :=
    runProgramFull 400 prog ⟨none, "main"⟩ [] (sigAt := sigAt)
  let isOk20 (tr : ExecTrace) (out : List UInt8) : Bool :=
    (match tr.result with | .ok (.int .i32 v) => v.toInt == 20 | _ => false) && tr.stdout == out
  let isUb (tr : ExecTrace) : Bool := match tr.result with | .ub _ => true | _ => false
  let sig_deliver_resume :=
    -- Delivered before step 2 and again before step 40: `h` runs twice and `main` still counts to 20.
    let tr := sigRun (sigProg true [] writeH) fun i => if i == 2 || i == 40 then some 10 else none
    { name := "SIG_01_oracle_delivery_runs_handler_and_resumes_interrupted_stmt", passed := isOk20 tr [72, 72],
      detail := s!"result={repr tr.result}, stdout={tr.stdout}" }
  let sig_no_handler :=
    -- The signal arrives before every step, but no handler is installed (or the handler is for 10, not 12).
    let tr := sigRun (sigProg false [] writeH) fun _ => some 10
    let tr2 := sigRun (sigProg true [] writeH) fun _ => some 12
    { name := "SIG_02_no_delivery_without_installed_handler", passed := isOk20 tr [] && isOk20 tr2 [],
      detail := s!"noHandler={repr tr.result}/{tr.stdout}, otherSignal={repr tr2.result}/{tr2.stdout}" }
  let sig_no_nested :=
    -- Steps 3 and 4 are inside `h` (entered by the delivery before step 2): signal 10 is not delivered again.
    let tr := sigRun (sigProg true [] writeH) fun i => if 2 ≤ i && i ≤ 4 then some 10 else none
    { name := "SIG_03_no_nested_delivery_of_the_signal_being_handled", passed := isOk20 tr [72],
      detail := s!"result={repr tr.result}, stdout={tr.stdout}" }
  let sig_handler_ext_ub :=
    let callMalloc : Stmt := .call none (.addrOfFn ⟨none, "malloc"⟩ (.ptr .void) [.int .u64] false) [.intLit .u64 8]
    let tr := sigRun (sigProg true [] callMalloc) fun i => if i == 2 then some 10 else none
    -- The same call outside a handler is defined.
    let trMain := sigRun (sigProg true [] callMalloc) fun _ => none
    { name := "SIG_04_handler_calling_non_async_signal_safe_external_is_ub",
      passed := isUb tr && isOk20 trMain [], detail := s!"inHandler={repr tr.result}, noDelivery={repr trMain.result}" }
  let sig_handler_global_ub :=
    let gAddr : Expr := .addrOfGlobal ⟨none, "g"⟩ (.int .i32)
    let trStore := sigRun (sigProg true [] (.store gAddr (.int .i32) (.intLit .i32 1))) fun i => if i == 2 then some 10 else none
    let trLoad := sigRun (sigProg true [⟨"t", .int .i32, false⟩] (.load "t" gAddr (.int .i32))) fun i => if i == 2 then some 10 else none
    -- `write` may read a string literal (read-only), not a writable object older than the handler.
    let writeG : Stmt := .call none (.addrOfFn ⟨none, "write"⟩ (.int .i64) [.int .i32, .ptr (.const_ .void), .int .u64] false)
      [.intLit .i32 1, .cast (.ptr (.const_ .void)) gAddr, .intLit .u64 1]
    let trWrite := sigRun (sigProg true [] writeG) fun i => if i == 2 then some 10 else none
    { name := "SIG_05_handler_access_to_storage_older_than_the_handler_is_ub",
      passed := isUb trStore && isUb trLoad && isUb trWrite,
      detail := s!"store={repr trStore.result}, load={repr trLoad.result}, write={repr trWrite.result}" }
  let sig_handler_own_local_ok :=
    let vAddr : Expr := .addrOfLocal "v" (.int .i32)
    let body : Stmt := .seq (.store vAddr (.int .i32) (.var "sig" (.int .i32)))
      (.seq (.load "t" vAddr (.int .i32)) (.ifElse (.binary .eq (.var "t" (.int .i32)) (.intLit .i32 10) (.int .i32)) writeH .skip))
    let tr := sigRun (sigProg true [⟨"v", .int .i32, true⟩, ⟨"t", .int .i32, false⟩] body) fun i => if i == 2 then some 10 else none
    { name := "SIG_06_handler_own_local_and_write_are_defined", passed := isOk20 tr [72],
      detail := s!"result={repr tr.result}, stdout={tr.stdout}" }
  let sig_sigaction_flags :=
    -- `struct sigaction` (152 bytes): `sa_handler` at 0, `sa_flags` at 136. `SA_SIGINFO` = 4, `SA_RESTART` = 0x10000000.
    let os0 : OSState := { errnoBlk := 0 }
    let hVal : Val := .fnPtr ⟨none, "h"⟩ sigTy
    let act (h : Val) (flags : Nat) : BlockId × Mem :=
      let bytes := Libc.encodeValPtr h ++ List.replicate 128 (.byte 0) ++ Libc.leU32 flags ++ List.replicate 12 (.byte 0)
      tAlloc Mem.empty 152 8 .rw .stack 0x1000 (fun i => bytes.getD i .undef)
    let call (h : Val) (flags : Nat) : ExtOutcome :=
      let (b, m) := act h flags
      Libc.call {} "sigaction" [.int .i32 10, .ptr b 0 ⟨0, 152, by decide⟩, .null] m os0
    let installed := match call hVal 0x10000000 with | .ok _ _ os' => os'.sigHandlers == [(10, hVal)] | _ => false
    let siginfoUb := match call hVal 4 with | .ub => true | _ => false
    let nodeferUb := match call hVal 0x40000000 with | .ub => true | _ => false
    let ignWithFlags := match call (.fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sigTy) 4 with
      | .ok _ _ os' => os'.sigHandlers.isEmpty | _ => false
    { name := "SIG_07_sigaction_unmodelled_sa_flags_with_handler_is_ub",
      passed := installed && siginfoUb && nodeferUb && ignWithFlags,
      detail := s!"installed={installed}, siginfoUb={siginfoUb}, nodeferUb={nodeferUb}, ignWithFlags={ignWithFlags}" }
  let sig_table_and_seal :=
    let os0 : OSState := { errnoBlk := 0 }
    let hVal : Val := .fnPtr ⟨none, "h"⟩ sigTy
    -- `signal` installs and returns the old disposition; `SIG_IGN` and `SIG_DFL` clear the entry.
    let os1? := match Libc.call {} "signal" [.int .i32 10, hVal] Mem.empty os0 with | .ok _ _ os' => some os' | _ => none
    let set := os1?.map (·.sigHandlers) == some [((10 : Int), hVal)]
    let clear (d : Val) : Bool := match os1? with
      | some os1 => (match Libc.call {} "signal" [.int .i32 10, d] Mem.empty os1 with
        | .ok _ _ os' => os'.sigHandlers.isEmpty | _ => false)
      | none => false
    -- `alarm` returns the environment's choice and arms nothing; `kill` changes no signal state.
    let alarmOk := match Libc.call { num := 7 } "alarm" [.int .u32 3] Mem.empty os0 with
      | .ok (.int .u32 r) _ os' => r.toNat == 7 && os' == os0 | _ => false
    let killOk := match Libc.call {} "kill" [.int .i32 1000, .int .i32 10] Mem.empty os0 with
      | .ok _ _ os' => os' == os0 | _ => false
    -- Whatever an external model returns, `step` keeps the running handlers, and keeps the handler table
    -- unless the external is `signal`/`sigaction`.
    let evil : ExtFn := fun _ _ _ m os => .ok .void m { os with sigHandlers := [(10, hVal)], sigActive := [(10, 0)] }
    let stepExt (name : String) : Option (List (Int × Val) × List (Int × BlockId)) :=
      let mainFn : FnDef := { sym := ⟨none, "main"⟩, retTy := .void, params := [], variadic := false, locals := [],
                              body := .call none (.addrOfFn ⟨none, name⟩ .void [] false) [] }
      let prog := linkTUs [{ tuId := "e.c", cFile := "e.c", fns := [mainFn] }]
      match prog.findFn? ⟨none, "main"⟩ with
      | some fn => match (entryState prog fn {} Mem.empty os0 []).map (step prog evil {}) with
        | some (.running _ _ _ _ os') => some (os'.sigHandlers, os'.sigActive)
        | _ => none
      | none => none
    let sealed := stepExt "getpid" == some ([], []) && stepExt "sigaction" == some ([(10, hVal)], [])
    -- A handler that is not a program function `void (int)` is UB when its signal is delivered.
    let badHandlerUb :=
      let prog := sigProg false [] .skip
      let bad (h : Val) : Bool := match prog.findFn? ⟨none, "main"⟩ with
        | some fn => (match entryState prog fn {} Mem.empty { os0 with sigHandlers := [(10, h)] } [] with
          | some s0 => (step prog Libc.call { sig := some 10 } s0).isUB
          | none => false)
        | none => false
      bad (.fnPtr ⟨none, "h"⟩ (.fnPtr .void [] false)) && bad (.fnPtr ⟨none, "missing"⟩ sigTy) && bad .null && !bad hVal
    let clearIgn := clear (.fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sigTy)
    let clearDfl := clear .null
    { name := "SIG_08_handler_table_alarm_kill_sealing_and_bad_handler",
      passed := set && clearIgn && clearDfl && alarmOk && killOk && sealed && badHandlerUb,
      detail := s!"set={set}, clearIgn={clearIgn}, clearDfl={clearDfl}, alarm={alarmOk}, kill={killOk}, sealed={sealed}, badHandlerUb={badHandlerUb}" }
  let sig_handler_va_list_ub :=
    -- `f(int n, ...)` starts a `va_list` in the global `ap` and counts to 20 before `va_end`; `main`
    -- installs `h` and calls `f(0, 7)`. `h` reads `va_arg(ap, int)`: defined when `f` calls `h`, UB
    -- when `h` is the handler of a signal delivered while `f` counts (step 40).
    let apAddr : Expr := .addrOfGlobal ⟨none, "ap"⟩ (.array (.int .u64) 3)
    let vaFn (name : String) : Expr := .addrOfFn ⟨none, name⟩ .void [.ptr .void] false
    let count : Stmt := .whileLoop (.binary .lt (.var "r" (.int .i32)) (.intLit .i32 20) (.int .i32))
      (.setLocal "r" (.binary .add (.var "r" (.int .i32)) (.intLit .i32 1) (.int .i32)))
    let prog (hBody fTail : Stmt) : Program := linkTUs [{
      tuId := "va.c", cFile := "va.c"
      globals := [{ sym := ⟨none, "ap"⟩, ty := .array (.int .u64) 3 }]
      fns := [
        { sym := ⟨none, "h"⟩, retTy := .void, params := [("sig", .int .i32)], variadic := false,
          locals := [⟨"t", .int .i32, false⟩], body := hBody },
        { sym := ⟨none, "f"⟩, retTy := .int .i32, params := [("n", .int .i32)], variadic := true,
          locals := [⟨"r", .int .i32, false⟩]
          body := .seq (.call none (vaFn "__builtin_va_start") [.cast (.ptr .void) apAddr])
            (.seq (.setLocal "r" (.intLit .i32 0))
              (.seq count (.seq fTail (.seq (.call none (vaFn "__builtin_va_end") [.cast (.ptr .void) apAddr])
                (.returnStmt (some (.var "r" (.int .i32)))))))) },
        { sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false, locals := [⟨"r", .int .i32, false⟩]
          body := .seq (.call none (.addrOfFn ⟨none, "signal"⟩ sigTy [.int .i32, sigTy] false) [.intLit .i32 10, hRef])
            (.seq (.call (some "r") (.addrOfFn ⟨none, "f"⟩ (.int .i32) [.int .i32] true) [.intLit .i32 0, .intLit .i32 7])
              (.returnStmt (some (.var "r" (.int .i32))))) }
      ]
    }]
    let vaArgT : Stmt := .setLocal "t" (.vaArg apAddr (.int .i32))
    let run (p : Program) (sig? : Option Int) : ExecResult :=
      (runProgramFull 400 p ⟨none, "main"⟩ [] (sigAt := fun i => if i == 40 then sig? else none)).result
    let called := run (prog vaArgT (.call none hRef [.intLit .i32 10])) none
    let delivered := run (prog vaArgT .skip) (some 10)
    let deliveredEmpty := run (prog .skip .skip) (some 10)
    let is20 : ExecResult → Bool | .ok (.int .i32 v) => v.toInt == 20 | _ => false
    let ok := is20 called && (match delivered with | .ub _ => true | _ => false) && is20 deliveredEmpty
    { name := "SIG_09_handler_va_arg_on_older_va_list_is_ub", passed := ok,
      detail := s!"called={repr called}, delivered={repr delivered}, deliveredEmptyHandler={repr deliveredEmpty}" }
  [sig_deliver_resume, sig_no_handler, sig_no_nested, sig_handler_ext_ub, sig_handler_global_ub,
   sig_handler_own_local_ok, sig_sigaction_flags, sig_table_and_seal, sig_handler_va_list_ub]

def runLitmusSuite : List LitmusCase :=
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
    let (bid, m1) := tAlloc m0 16 16 .rw (.customHeap "arena") 0x1000 (fun _ => .byte 0)
    let res := m1.freeInDomain bid .libcHeap
    { name := "F01_cross_allocator_free_is_ub", passed := res.isNone, detail := s!"freeInDomain = {res.isSome}" }
  let f02 :=
    let m0 := Mem.empty (maxStackDepth := 1)
    let m1 := m0.pushFrame
    let m2 := m1.bind Mem.pushFrame
    { name := "F02_stack_overflow_detected", passed := m1.isSome && m2.isNone, detail := s!"depth1={m1.isSome}, depth2={m2.isSome}" }
  let f08 :=
    let bad := Libc.validStrftimeFmt "%Q".toUTF8.data.toList
    let good := Libc.validStrftimeFmt "%Y-%m-%d".toUTF8.data.toList
    { name := "F08_strftime_format_validation", passed := (!bad) && good, detail := s!"bad={bad}, good={good}" }
  let m9 :=
    let bad := Libc.hasPctN "%1$hhn".toUTF8.data.toList
    let good := Libc.hasPctN "%1$lld %%n".toUTF8.data.toList
    { name := "M9_printf_pct_n_variants", passed := bad && (!good), detail := s!"bad={bad}, good={good}" }
  let m6 :=
    let m0 := Mem.empty
    let (bid, m1) := tAlloc m0 16 8 .rw .stack 0x1000 (fun _ => .byte 0)
    let sub : SubObj := ⟨0, 4, by decide⟩
    let oob := Eval.evalPtrAdd {} m1 (.ptr bid 0 sub) (.int .i8) 5
    let ok := Eval.evalPtrAdd {} m1 (.ptr bid 0 sub) (.int .i8) 4
    { name := "M6_subobject_ptr_bounds", passed := oob.isNone && ok.isSome, detail := s!"oob={oob.isSome}, onePastEnd={ok.isSome}" }
  let m2 :=
    -- C11 §6.3.2.3¶8: converting a function pointer to another fnPtr type is defined,
    -- while *calling* a function through an incompatible fnPtr type is UB.
    let realSig : CTy := .fnPtr (.int .i32) [.ptr (.int .i32)] false
    let badSig : CTy := .fnPtr (.int .i32) [.ptr .void] false
    let fnVal : Val := .fnPtr ⟨none, "cmp"⟩ realSig
    let convCast := Eval.evalCast badSig fnVal
    let roundtrip := convCast.bind (Eval.evalCast realSig)
    let cmpFn : FnDef := {
      sym := ⟨none, "cmp"⟩, retTy := .int .i32, params := [("p", .ptr (.int .i32))],
      body := .returnStmt (some (.intLit .i32 7))
    }
    let badCallMain : FnDef := {
      sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], locals := [{ name := "r", ty := .int .i32 }],
      body := .seq
        (.call (some "r") (.cast badSig (.addrOfFn ⟨none, "cmp"⟩ (.int .i32) [.ptr (.int .i32)] false)) [.nullPtr .void])
        (.returnStmt (some (.var "r" (.int .i32))))
    }
    let okCallMain : FnDef := {
      sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], locals := [{ name := "r", ty := .int .i32 }],
      body := .seq
        (.call (some "r") (.cast realSig (.cast badSig (.addrOfFn ⟨none, "cmp"⟩ (.int .i32) [.ptr (.int .i32)] false))) [.nullPtr (.int .i32)])
        (.returnStmt (some (.var "r" (.int .i32))))
    }
    let rBad := runProgram 100 (Core.linkTUs [{ tuId := "m2", cFile := "m2.c", fns := [cmpFn, badCallMain] }]) ⟨none, "main"⟩ []
    let rOk := runProgram 100 (Core.linkTUs [{ tuId := "m2", cFile := "m2.c", fns := [cmpFn, okCallMain] }]) ⟨none, "main"⟩ []
    let badIsUB := match rBad with | .ub _ => true | _ => false
    let okIs7 := match rOk with | .ok (.int .i32 bv) => bv.toInt == 7 | _ => false
    { name := "M2_fnptr_signature_compatibility",
      passed := convCast == some (.fnPtr ⟨none, "cmp"⟩ badSig) && roundtrip == some fnVal && badIsUB && okIs7,
      detail := s!"convOk={convCast.isSome}, roundtrip={roundtrip == some fnVal}, badCall={repr rBad}, okCall={repr rOk}" }
  let l1_02 :=
    let os0 : OSState := { errnoBlk := 0, openFds := [0, 1, 2, 3] }
    let r1 := execExt "close" [.int .i32 (BitVec.ofInt 32 3)] Mem.empty os0
    let r2 := match r1 with
      | .ok (_, m1, os1) => execExt "close" [.int .i32 (BitVec.ofInt 32 3)] m1 os1
      | .error e => .error e
    let ok := match r1, r2 with | .ok _, .error _ => true | _, _ => false
    { name := "L1_02_fd_double_close_is_ub", passed := ok, detail := s!"firstOk={match r1 with | .ok _ => true | _ => false}, secondUB={match r2 with | .error _ => true | _ => false}" }
  let read_oob :=
    let m0 := Mem.empty
    let (bid, m1) := tAlloc m0 10 1 .rw .stack 0x1000 (fun _ => .byte 0)
    let os0 : OSState := { errnoBlk := 0, openFds := [0, 1, 2] }
    let r := execExt "read" [.int .i32 0, .ptr bid 0 ⟨0, 10, by decide⟩, .int .u64 100] m1 os0
    { name := "C2_read_oob_cnt_is_ub", passed := match r with | .error _ => true | .ok _ => false,
      detail := match r with | .error e => e | .ok _ => "unexpected ok" }
  let open_creat_nomode :=
    let m0 := initStrPool Mem.empty ["/tmp/x".toUTF8.data.toList]
    let os0 : OSState := { errnoBlk := 0, openFds := [0, 1, 2] }
    let r := match m0.strPool "/tmp/x".toUTF8.data.toList with
      | some bid => execExt "open" [.ptr bid 0 ⟨0, 7, by decide⟩, .int .i32 (BitVec.ofNat 32 0x40)] m0 os0
      | none => .error "missing strPool"
    { name := "M5_open_creat_missing_mode_is_ub", passed := match r with | .error _ => true | .ok _ => false,
      detail := match r with | .error e => e | .ok _ => "unexpected ok" }
  let posix_checkfds :=
    let m0 := initStrPool Mem.empty ["/dev/null".toUTF8.data.toList]
    let os0 : OSState := { errnoBlk := 0, openFds := [0, 1, 2] }
    let rFcntl := execExt "fcntl" [.int .i32 0, .int .i32 1] m0 os0
    let rOpen := match m0.strPool "/dev/null".toUTF8.data.toList with
      | some bid => execExt "open" [.ptr bid 0 ⟨0, 10, by decide⟩, .int .i32 0] m0 os0
      | none => .error "missing strPool"
    let sigTy : CTy := .fnPtr .void [.int .i32] false
    let rSig := execExt "signal" [.int .i32 13, .fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sigTy] m0 os0
    let ok := match rFcntl, rOpen, rSig with | .ok _, .ok _, .ok _ => true | _, _, _ => false
    { name := "Phase4_posix_fcntl_open_signal_ok", passed := ok, detail := s!"ok={ok}" }
  let strlit_ro_ub :=
    let m0 := initStrPool Mem.empty ["hi".toUTF8.data.toList]
    let ok := match m0.strPool "hi".toUTF8.data.toList with
      | some bid =>
        (m0.strlenAt bid 0 ⟨0, 3, by decide⟩ == some 2) &&
        (m0.writeBytes bid 0 ⟨0, 3, by decide⟩ [.byte 65]).isNone
      | none => false
    { name := "Phase4_strlit_rodata_immutability", passed := ok, detail := s!"ok={ok}" }
  let bitfield_ub :=
    let prog : Program := {
      tags := TypeEnv.ofList [{
        tag := "per_transfer", isUnion := false, size := 8, align := 4
        fields := [⟨"infdopen", 0, .int .u32, some (0, 1)⟩, ⟨"noprogress", 0, .int .u32, some (1, 1)⟩,
                   ⟨"normal", 4, .int .i32, none⟩]
      }]
    }
    let (bid, m1) := tAlloc Mem.empty 8 4 .rw .stack 0x1000 (fun _ => .byte 0)
    let locals : LocalEnv := Eval.localEnvOfList [("p", .ptr bid 0 ⟨0, 8, by decide⟩)]
    let bfRes := Eval.evalExpr prog locals {} {} m1 (.fieldAddr (.var "p" (.ptr (.structTy "per_transfer"))) "per_transfer" "noprogress")
    let okRes := Eval.evalExpr prog locals {} {} m1 (.fieldAddr (.var "p" (.ptr (.structTy "per_transfer"))) "per_transfer" "normal")
    { name := "C11_bitfield_fieldAddr_rejected_ub", passed := bfRes.isNone && okRes.isSome,
      detail := s!"bitfield={bfRes.isSome}, normal={okRes.isSome}" }
  let scope_reentry_uninit_ub :=
    let tu : TranslationUnit := {
      tuId := "scope_reentry_ub.c", cFile := "scope_reentry_ub.c"
      fns := [{
        sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false
        locals := [⟨"i", .int .i32, false⟩, ⟨"acc", .int .i32, false⟩]
        body := .seq (.setLocal "i" (.intLit .i32 0))
          (.seq (.setLocal "acc" (.intLit .i32 0))
            (.seq (.whileLoop (.binary .lt (.var "i" (.int .i32)) (.intLit .i32 2) (.int .i32))
              (.scope [⟨"tmp", .int .i32, false⟩]
                (.seq (.ifElse (.binary .eq (.var "i" (.int .i32)) (.intLit .i32 0) (.int .i32))
                    (.setLocal "tmp" (.intLit .i32 5)) .skip)
                  (.seq (.setLocal "acc" (.binary .add (.var "acc" (.int .i32)) (.var "tmp" (.int .i32)) (.int .i32)))
                    (.setLocal "i" (.binary .add (.var "i" (.int .i32)) (.intLit .i32 1) (.int .i32)))))))
              (.returnStmt (some (.var "acc" (.int .i32))))))
      }]
    }
    let res := runProgram 500 (linkTUs [tu]) ⟨none, "main"⟩ []
    { name := "C11_scope_loop_reentry_uninit_ub", passed := match res with | .ub _ => true | _ => false,
      detail := s!"res = {repr res}" }
  let sig_ign_wrong_ty :=
    let badSig := Eval.evalCast (.fnPtr (.int .i32) [.int .i32] false) (.int .i32 (BitVec.ofInt 32 1))
    let badErr := Eval.evalCast (.fnPtr .void [] false) (.int .i32 (BitVec.ofInt 32 (-1)))
    let okIgn := Eval.evalCast (.fnPtr .void [.int .i32] false) (.int .i32 (BitVec.ofInt 32 1))
    let okErr := Eval.evalCast (.fnPtr .void [.int .i32] false) (.int .i32 (BitVec.ofInt 32 (-1)))
    { name := "Posix_sig_ign_restricted_to_void_int", passed := badSig.isNone && badErr.isNone && okIgn.isSome && okErr.isSome,
      detail := s!"badSig={badSig.isSome}, badErr={badErr.isSome}, okIgn={okIgn.isSome}, okErr={okErr.isSome}" }
  let heap_uninit_read_ub :=
    let tu : TranslationUnit := {
      tuId := "heap_uninit_ub.c", cFile := "heap_uninit_ub.c"
      fns := [{
        sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false
        locals := [⟨"p", .ptr .void, false⟩, ⟨"v", .int .i8, false⟩]
        body := .seq (.call (some "p") (.addrOfFn ⟨none, "malloc"⟩ (.ptr .void) [.int .u64] false) [.intLit .u64 8])
          (.seq (.load "v" (.cast (.ptr (.int .i8)) (.var "p" (.ptr .void))) (.int .i8))
            (.returnStmt (some (.cast (.int .i32) (.var "v" (.int .i8))))))
      }]
    }
    let res := runProgram 500 (linkTUs [tu]) ⟨none, "main"⟩ []
    { name := "C11_heap_uninit_malloc_read_ub", passed := match res with | .ub _ => true | _ => false,
      detail := s!"res = {repr res}" }
  let free_stack_ptr_ub :=
    let tu : TranslationUnit := {
      tuId := "free_stack_ub.c", cFile := "free_stack_ub.c"
      fns := [{
        sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false, locals := []
        body := .scope [⟨"x", .int .i32, true⟩]
          (.seq (.call none (.addrOfFn ⟨none, "free"⟩ .void [.ptr .void] false)
              [.cast (.ptr .void) (.addrOfLocal "x" (.int .i32))])
            (.returnStmt (some (.intLit .i32 0))))
      }]
    }
    let res := runProgram 500 (linkTUs [tu]) ⟨none, "main"⟩ []
    { name := "C11_free_stack_ptr_is_ub", passed := match res with | .ub _ => true | _ => false,
      detail := s!"res = {repr res}" }
  let const_global_write_ub :=
    let tu : TranslationUnit := {
      tuId := "const_glob_ub.c", cFile := "const_glob_ub.c"
      globals := [{ sym := ⟨none, "cg"⟩, ty := .const_ (.int .i32), isConst := true }]
      fns := [{
        sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false, locals := []
        body := .seq (.store (.addrOfGlobal ⟨none, "cg"⟩ (.const_ (.int .i32))) (.int .i32) (.intLit .i32 5))
          (.returnStmt (some (.intLit .i32 0)))
      }]
    }
    let res := runProgram 500 (linkTUs [tu]) ⟨none, "main"⟩ []
    { name := "C11_const_global_store_is_ub", passed := match res with | .ub _ => true | _ => false,
      detail := s!"res = {repr res}" }
  let memcpy_zero_len_null :=
    let os0 : OSState := { errnoBlk := 0, openFds := [0, 1, 2] }
    let rOk := execExt "memcpy" [.null, .null, .int .u64 0] Mem.empty os0
    let dangling : Val := .ptr 99 0 ⟨0, 8, by decide⟩
    let rDang := execExt "memcpy" [dangling, .null, .int .u64 0] Mem.empty os0
    let ok := match rOk, rDang with | .ok (.null, _, _), .error _ => true | _, _ => false
    { name := "M14_c2y_memcpy_zero_and_dangling_ub", passed := ok, detail := s!"ok={ok}" }
  let ptr_diff_cross_block_ub :=
    let (b1, m1) := tAlloc Mem.empty 16 4 .rw .stack 0x1000 (fun _ => .byte 0)
    let (b2, m2) := tAlloc m1 16 4 .rw .stack 0x2000 (fun _ => .byte 0)
    let locals : LocalEnv := Eval.localEnvOfList [("p1", .ptr b1 0 ⟨0, 16, by decide⟩), ("p2", .ptr b2 0 ⟨0, 16, by decide⟩)]
    let cross := Eval.evalExpr {} locals {} {} m2 (.ptrDiff (.var "p2" (.ptr (.int .i32))) (.var "p1" (.ptr (.int .i32))) (.int .i32))
    let same := Eval.evalExpr {} (locals.insert "p3" (.ptr b1 8 ⟨0, 16, by decide⟩)) {} {} m2
      (.ptrDiff (.var "p3" (.ptr (.int .i32))) (.var "p1" (.ptr (.int .i32))) (.int .i32))
    { name := "C11_ptr_diff_cross_block_is_ub", passed := cross.isNone && same == some (.int .i64 2),
      detail := s!"cross={cross.isSome}, same={repr same}" }
  let ptr_eq_dangling_ub :=
    let (b1, m1) := tAlloc Mem.empty 8 4 .rw .libcHeap 0x1000 (fun _ => .byte 0)
    let m2 := m1.dropBlock b1
    let locals : LocalEnv := Eval.localEnvOfList [("p", .ptr b1 0 ⟨0, 8, by decide⟩)]
    let rDead := Eval.evalExpr {} locals {} {} m2
      (.binary .eq (.var "p" (.ptr (.int .i32))) (.nullPtr (.int .i32)) (.int .i32))
    let rSelf := Eval.evalExpr {} locals {} {} m2
      (.binary .eq (.var "p" (.ptr (.int .i32))) (.var "p" (.ptr (.int .i32))) (.int .i32))
    let rNull := Eval.evalExpr {} locals {} {} m2
      (.binary .eq (.nullPtr (.int .i32)) (.nullPtr (.int .i32)) (.int .i32))
    { name := "M7_dangling_ptr_eq_null_is_ub", passed := rDead.isNone && rSelf.isNone && rNull == some (.int .i32 1),
      detail := s!"dangling={rDead.isSome}, self={rSelf.isSome}, nullEq={repr rNull}" }
  let strlen_nonul_ub :=
    let (b1, m1) := tAlloc Mem.empty 4 1 .rw .stack 0x1000 (fun _ => .byte 65)
    let os0 : OSState := { errnoBlk := 0 }
    let r := execExt "strlen" [.ptr b1 0 ⟨0, 4, by decide⟩] m1 os0
    { name := "Libc_strlen_missing_nul_is_ub", passed := match r with | .error _ => true | _ => false,
      detail := match r with | .error e => e | .ok _ => "unexpected ok" }
  let strncmp_bounds :=
    let m0 := initStrPool Mem.empty ["a".toUTF8.data.toList, "b".toUTF8.data.toList]
    let (bno, m1) := tAlloc m0 4 1 .rw .stack 0x4000 (fun _ => .byte 65)
    let os0 : OSState := { errnoBlk := 0 }
    let rEarly := match m1.strPool "a".toUTF8.data.toList, m1.strPool "b".toUTF8.data.toList with
      | some ba, some bb => execExt "strncmp" [.ptr ba 0 ⟨0, 2, by decide⟩, .ptr bb 0 ⟨0, 2, by decide⟩, .int .u64 100] m1 os0
      | _, _ => .error "missing pool"
    let rOob := execExt "strncmp" [.ptr bno 0 ⟨0, 4, by decide⟩, .ptr bno 0 ⟨0, 4, by decide⟩, .int .u64 8] m1 os0
    let ok := match rEarly, rOob with | .ok (.int .i32 rv, _, _), .error _ => rv.toInt < 0 | _, _ => false
    { name := "Libc_strncmp_early_nul_ok_missing_nul_ub", passed := ok, detail := s!"ok={ok}" }
  let strftime_oob_zero :=
    let m0 := initStrPool Mem.empty ["%Y-%m-%d".toUTF8.data.toList]
    let (bd, m1) := tAlloc m0 8 1 .rw .stack 0x3000 (fun _ => .byte 0)
    let (bt, m2) := tAlloc m1 56 8 .rw .stack 0x4000 (fun _ => .byte 0)
    let os0 : OSState := { errnoBlk := 0 }
    -- `strftime` now runs as compiled musl C (`Musl.All`) rather than in `Libc.call` TCB.
    let ok := match m2.strPool "%Y-%m-%d".toUTF8.data.toList with
      | some bf =>
        match execExt "strftime" [.ptr bd 0 ⟨0, 8, by decide⟩, .int .u64 8, .ptr bf 0 ⟨0, 9, by decide⟩, .ptr bt 0 ⟨0, 56, by decide⟩] m2 os0 with
        | .error _ => true
        | .ok _ => false
      | none => false
    { name := "F08_strftime_delegated_to_musl_not_in_libc_tcb", passed := ok, detail := s!"ok={ok}" }
  let open_read_close_lifecycle :=
    let m0 := initStrPool Mem.empty ["/tmp/x".toUTF8.data.toList]
    let (buf, m1) := tAlloc m0 16 1 .rw .stack 0x3000 (fun _ => .byte 0)
    let os0 : OSState := { errnoBlk := 0, openFds := [0, 1, 2] }
    let ok := match m1.strPool "/tmp/x".toUTF8.data.toList with
      | some bp =>
        match execExt "open" [.ptr bp 0 ⟨0, 7, by decide⟩, .int .i32 (BitVec.ofNat 32 0x40), .int .u32 (BitVec.ofNat 32 0o644)] m1 os0 with
        | .ok (.int .i32 fdBv, m2, os2) =>
          match execExt "read" [.int .i32 fdBv, .ptr buf 0 ⟨0, 16, by decide⟩, .int .u64 8] m2 os2 with
          | .ok (_, m3, os3) =>
            match execExt "close" [.int .i32 fdBv] m3 os3 with
            | .ok (_, m4, os4) =>
              match execExt "read" [.int .i32 fdBv, .ptr buf 0 ⟨0, 16, by decide⟩, .int .u64 8] m4 os4 with
              | .error _ => true
              | .ok _ => false
            | .error _ => false
          | .error _ => false
        | _ => false
      | none => false
    { name := "Posix_open_creat_mode_read_close_read_ub", passed := ok, detail := s!"ok={ok}" }
  let rodata_store_exec_ub :=
    let tu : TranslationUnit := {
      tuId := "rodata_store_ub.c", cFile := "rodata_store_ub.c"
      fns := [{
        sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false
        locals := [⟨"s", .ptr (.int .i8), false⟩]
        body := .seq (.setLocal "s" (.strLit "abc".toUTF8.data.toList))
          (.seq (.store (.var "s" (.ptr (.int .i8))) (.int .i8) (.intLit .i8 90))
            (.returnStmt (some (.intLit .i32 0))))
      }]
    }
    let res := runProgram 500 (linkTUs [tu]) ⟨none, "main"⟩ []
    { name := "C11_rodata_strlit_write_exec_ub", passed := match res with | .ub _ => true | _ => false,
      detail := s!"res = {repr res}" }
  -- Harvested from fix/libc-count-conversions: all 15 positive and 11 negative printf %n cases
  let hist_printf_pct_n_full :=
    let pos := ["%n", "%hhn", "%hn", "%ln", "%lln", "%jn", "%zn", "%tn", "%1$hn",
                "%wf32n", "%w16n", "%qn", "%Zn", "%%n%%%hhn", "%2$*1$d%3$n"]
    let neg := ["", "n", "%%n", "%%%%n", "%%hhn", "%lldn",
                "%fn", "%3$*1$.*2$fn", "%wf32dn", "%s%s%s", "<fd:%d>"]
    let okPos := pos.all (fun s => Libc.hasPctN s.toUTF8.data.toList)
    let okNeg := neg.all (fun s => !Libc.hasPctN s.toUTF8.data.toList)
    { name := "Hist_libc_printf_count_conversions_26", passed := okPos && okNeg,
      detail := s!"okPos={okPos}, okNeg={okNeg}" }
  -- Harvested from test/printf-subobject-bounds & fix/libc-subobject-ranges
  let hist_memcmp_subobj_and_uninit :=
    let (b, m1) := tAlloc Mem.empty 8 1 .rw .stack 0x2000 (fun i =>
      if i == 0 then .byte 1 else if i == 1 then .byte 2 else if i == 2 then .byte 3
      else if i == 3 then .byte 4 else if i == 4 then .byte 5 else .undef)
    let os0 : OSState := { errnoBlk := 0 }
    let left : SubObj := ⟨0, 2, by decide⟩
    let right : SubObj := ⟨2, 4, by decide⟩
    let rOk := execExt "memcmp" [.ptr b 0 left, .ptr b 2 right, .int .u64 2] m1 os0
    let rSubOob := execExt "memcmp" [.ptr b 0 left, .ptr b 2 right, .int .u64 3] m1 os0
    let rUninit := execExt "memcmp" [.ptr b 0 left, .ptr b 4 ⟨4, 6, by decide⟩, .int .u64 2] m1 os0
    let rZeroNull := execExt "memcmp" [.null, .null, .int .u64 0] m1 os0
    let rZeroDang := execExt "memcmp" [.ptr 99 0 ⟨0, 4, by decide⟩, .null, .int .u64 0] m1 os0
    let ok := match rOk, rSubOob, rUninit, rZeroNull, rZeroDang with
      | .ok (.int .i32 v, _, _), .error _, .error _, .ok (.int .i32 z, _, _), .error _ => v.toInt < 0 && z.toInt == 0
      | _, _, _, _, _ => false
    { name := "Hist_memcmp_subobject_oob_and_uninit_ub", passed := ok, detail := s!"ok={ok}" }
  let hist_snprintf_subobj_and_pct_n :=
    -- `snprintf` / `printf` / `<stdio.h>` run via compiled `Musl` (0 Libc TCB);
    -- verify they are absent from the trusted `Libc.call` surface.
    let (b, m1) := tAlloc Mem.empty 8 1 .rw .stack 0x2000 (fun i =>
      if i == 0 then .byte 120 else .byte 0)
    let os0 : OSState := { errnoBlk := 0 }
    let rSnprintf := execExt "snprintf" [.ptr b 2 ⟨2, 4, by decide⟩, .int .u64 2, .ptr b 0 ⟨0, 2, by decide⟩] m1 os0
    let rFopen := execExt "fopen" [.ptr b 0 ⟨0, 2, by decide⟩, .ptr b 0 ⟨0, 2, by decide⟩] m1 os0
    let ok := match rSnprintf, rFopen with | .error _, .error _ => true | _, _ => false
    { name := "Hist_snprintf_stdio_delegated_to_musl_not_in_libc_tcb", passed := ok, detail := s!"ok={ok}" }
  let hist_open_path_subobj_ub :=
    let (b, m1) := tAlloc Mem.empty 4 1 .rw .stack 0x2000 (fun i =>
      if i == 0 then .byte 97 else .byte 0)
    let os0 : OSState := { errnoBlk := 0, openFds := [0, 1, 2] }
    let rOk := execExt "open" [.ptr b 0 ⟨0, 2, by decide⟩, .int .i32 0] m1 os0
    let rShort := execExt "open" [.ptr b 0 ⟨0, 1, by decide⟩, .int .i32 0] m1 os0
    let ok := match rOk, rShort with | .ok _, .error _ => true | _, _ => false
    { name := "Hist_open_path_subobject_bounds", passed := ok, detail := s!"ok={ok}" }
  -- Harvested from fix/bitfield-precedence & C99/DSL/Smoke.lean
  let hist_bitfield_crossbyte_and_const_ub :=
    let (b, m1) := tAlloc Mem.empty 4 4 .rw .stack 0x2000 (fun i =>
      if i == 0 then .byte 0x3A else if i == 1 then .byte 0xBC else if i == 2 then .byte 0xDE else .byte 0)
    let sub : SubObj := ⟨0, 4, by decide⟩
    let flMid : FieldLayout := ⟨"mid", 0, .int .u32, some (4, 12)⟩
    let flLo : FieldLayout := ⟨"lo", 0, .int .u32, some (0, 4)⟩
    let flHi : FieldLayout := ⟨"hi", 2, .int .u32, some (0, 8)⟩
    let flConst : FieldLayout := ⟨"c", 0, .const_ (.int .u32), some (0, 1)⟩
    let flNeg : FieldLayout := ⟨"neg", 3, .int .i32, some (0, 2)⟩
    let ok := match m1.writeBitfield b 0 sub flMid (.int .u32 (BitVec.ofNat 32 0x567)) with
      | some m2 =>
        let rMid := m2.readBitfield b 0 sub flMid
        let rLo := m2.readBitfield b 0 sub flLo
        let rHi := m2.readBitfield b 0 sub flHi
        let rConstWr := m2.writeBitfield b 0 sub flConst (.int .u32 1)
        let rNeg := match m2.writeBitfield b 0 sub flNeg (.int .i32 (BitVec.ofInt 32 3)) with
          | some m3 => m3.readBitfield b 0 sub flNeg
          | none => none
        (rMid == some (.int .u32 (BitVec.ofNat 32 0x567))) &&
        (rLo == some (.int .u32 (BitVec.ofNat 32 0xA))) &&
        (rHi == some (.int .u32 (BitVec.ofNat 32 0xDE))) &&
        rConstWr.isNone &&
        (rNeg == some (.int .i32 (BitVec.ofInt 32 (-1))))
      | none => false
    { name := "Hist_bitfield_crossbyte_signed_and_const_ub", passed := ok, detail := s!"ok={ok}" }
  -- Harvested from fix/c99-float-bool-storage & C99/DSL/Smoke.lean
  let hist_float_bool_storage :=
    let (b, m1) := tAlloc Mem.empty 16 8 .rw .stack 0x2000 (fun _ => .byte 2)
    let sub : SubObj := ⟨0, 16, by decide⟩
    let badBoolRd := m1.readTyped {} b 0 sub .bool
    let f64Ok := match m1.writeTyped {} b 0 sub (.flt .f64) (.flt ⟨.f64, 0x3ff0000000000000⟩) with
      | some m2 => m2.readTyped {} b 0 sub (.flt .f64) == some (.flt ⟨.f64, 0x3ff0000000000000⟩)
      | none => false
    let f32Ok := match m1.writeTyped {} b 8 sub (.flt .f32) (.flt ⟨.f32, 0x3f800000⟩) with
      | some m2 => m2.readTyped {} b 8 sub (.flt .f32) == some (.flt ⟨.f32, 0x3f800000⟩)
      | none => false
    let cBoolPos := Eval.evalCast .bool (.int .i32 (BitVec.ofInt 32 42)) == some (.bool true)
    let cBoolZero := Eval.evalCast .bool (.int .i32 0) == some (.bool false)
    let cNegZero := Eval.evalCast .bool (.flt ⟨.f64, 0x8000000000000000⟩) == some (.bool false)
    let cNan := Eval.evalCast .bool (.flt ⟨.f64, 0x7FF8000000000000⟩) == some (.bool true)
    let ok := badBoolRd.isNone && f64Ok && f32Ok && cBoolPos && cBoolZero && cNegZero && cNan
    { name := "Hist_float_bit_roundtrip_and_bool_storage_ub", passed := ok, detail := s!"ok={ok}" }
  -- Int-to-ptr roundtrip provenance preserves .ro trap + dangling ptr-to-int UB + vaArg conservative UB
  let unconst_ro_dangling_and_vaarg_ub :=
    let m0 := initStrPool Mem.empty ["ro".toUTF8.data.toList]
    let (bd, m1) := tAlloc m0 8 4 .rw .libcHeap 0x4000 (fun _ => .byte 0)
    let m2 := m1.dropBlock bd
    let dangP2I := Eval.evalCastMem m2 (.int .u64) (.ptr bd 0 ⟨0, 8, by decide⟩)
    let vaRes := Eval.evalExpr {} {} {} {} m2 (.vaArg (.nullPtr .void) (.int .i32))
    let tuRo : TranslationUnit := {
      tuId := "unconst_ro.c", cFile := "unconst_ro.c"
      fns := [{
        sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false
        locals := [⟨"p", .ptr (.int .i8), false⟩]
        body := .seq (.setLocal "p" (.cast (.ptr (.int .i8)) (.cast (.int .u64) (.strLit "ro".toUTF8.data.toList))))
          (.seq (.store (.var "p" (.ptr (.int .i8))) (.int .i8) (.intLit .i8 65))
            (.returnStmt (some (.intLit .i32 0))))
      }]
    }
    let roRes := runProgram 500 (linkTUs [tuRo]) ⟨none, "main"⟩ []
    let ok := dangP2I.isNone && vaRes.isNone && (match roRes with | .ub _ => true | _ => false)
    { name := "PNVI_ro_trap_dangling_p2i_and_vaarg_ub", passed := ok, detail := s!"ok={ok}" }
  -- Builtins & Atomics UB (ctz(0), clz(0), mul_overflow to RO/NULL, atomic to RO/NULL/unaligned)
  let builtins_and_atomics_ub :=
    let (bro, m1) := tAlloc Mem.empty 8 4 .ro .global 0x2000 (fun _ => .byte 0)
    let (brw, m2) := tAlloc m1 8 4 .rw .stack 0x3000 (fun _ => .byte 0)
    let os0 : OSState := { errnoBlk := 0 }
    let rCtz0 := execExt "__builtin_ctz" [.int .u32 0] m2 os0
    let rClz0 := execExt "__builtin_clz" [.int .u32 0] m2 os0
    let rCtzl0 := execExt "__builtin_ctzl" [.int .u64 0] m2 os0
    let rMulRo := execExt "__builtin_mul_overflow" [.int .i32 2, .int .i32 3, .ptr bro 0 ⟨0, 8, by decide⟩] m2 os0
    let rAtRo := execExt "__c11_atomic_fetch_add" [.ptr bro 0 ⟨0, 8, by decide⟩, .int .u32 1, .int .i32 0] m2 os0
    let rAtUnal := execExt "__c11_atomic_load" [.ptr brw 1 ⟨0, 8, by decide⟩, .int .i32 0] m2 os0
    let ok := [rCtz0, rClz0, rCtzl0, rMulRo, rAtRo, rAtUnal].all fun r => match r with | .error _ => true | .ok _ => false
    { name := "C11_builtins_and_atomics_ub", passed := ok, detail := s!"ok={ok}" }
  -- Harvested from fix/c99-static-object-linkage: multi-TU static globals do not collide
  let hist_static_linkage_isolation :=
    let tu1 : TranslationUnit := {
      tuId := "a.c", cFile := "a.c"
      globals := [{ sym := ⟨some "a.c", "g"⟩, ty := .int .i32, isConst := false, init? := some (.expr (.intLit .i32 10)) }]
      fns := [{
        sym := ⟨none, "get_a"⟩, retTy := .int .i32, params := [], variadic := false, locals := [⟨"r", .int .i32, false⟩]
        body := .seq (.load "r" (.addrOfGlobal ⟨some "a.c", "g"⟩ (.int .i32)) (.int .i32)) (.returnStmt (some (.var "r" (.int .i32))))
      }]
    }
    let tu2 : TranslationUnit := {
      tuId := "b.c", cFile := "b.c"
      globals := [{ sym := ⟨some "b.c", "g"⟩, ty := .int .i32, isConst := false, init? := some (.expr (.intLit .i32 27)) }]
      fns := [{
        sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false
        locals := [⟨"a", .int .i32, false⟩, ⟨"b", .int .i32, false⟩]
        body := .seq (.call (some "a") (.addrOfFn ⟨none, "get_a"⟩ (.int .i32) [] false) [])
          (.seq (.load "b" (.addrOfGlobal ⟨some "b.c", "g"⟩ (.int .i32)) (.int .i32))
            (.returnStmt (some (.binary .add (.var "a" (.int .i32)) (.var "b" (.int .i32)) (.int .i32)))))
      }]
    }
    let res := runProgram 500 (linkTUs [tu1, tu2]) ⟨none, "main"⟩ []
    { name := "Hist_multi_tu_static_global_isolation", passed := res == .ok (.int .i32 (BitVec.ofInt 32 37)),
      detail := s!"res = {repr res}" }
  -- Cerberus CI 0373: unprototyped call passing double to int parameter is UB039
  let cerb_0373_noproto_float_int_ub :=
    let tu : TranslationUnit := {
      tuId := "cerb_0373.c", cFile := "cerb_0373.c"
      fns := [
        { sym := ⟨none, "f"⟩, retTy := .int .i32, params := [("x", .int .i32)], variadic := false, locals := []
          body := .returnStmt (some (.var "x" (.int .i32))) },
        { sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false, locals := [⟨"r", .int .i32, false⟩]
          body := .seq (.call (some "r") (.addrOfFn ⟨none, "f"⟩ (.int .i32) [.int .i32] false) [.fltLit .f64 0x3ff8000000000000])
            (.returnStmt (some (.var "r" (.int .i32)))) }
      ]
    }
    let res := runProgram 500 (linkTUs [tu]) ⟨none, "main"⟩ []
    { name := "Cerberus_0373_noproto_float_to_int_ub", passed := match res with | .ub _ => true | _ => false,
      detail := s!"res = {repr res}" }
  -- Cerberus CI 0120/0121/0366: NULL + 1 is UB; NULL + 0, NULL - NULL and zero-length memcpy/memcmp on
  -- null pointers are defined (N3322); the same operations on a dangling pointer are UB
  let cerb_0120_0121_0366_null_zero_len :=
    let dangling : Val := .ptr 99 0 ⟨0, 8, by decide⟩
    let nullE : Expr := .nullPtr (.int .i32)
    let rNull1 := Eval.evalPtrAdd {} Mem.empty .null (.int .i32) 1
    let rNull0 := Eval.evalPtrAdd {} Mem.empty .null (.int .i32) 0
    let rDang0 := Eval.evalPtrAdd {} Mem.empty dangling (.int .i32) 0
    let rDiff := Eval.evalExpr {} {} {} {} Mem.empty (.ptrDiff nullE nullE (.int .i32))
    let os0 : OSState := { errnoBlk := 0 }
    let rMc := execExt "memcpy" [.null, .null, .int .u64 0] Mem.empty os0
    let rCmp := execExt "memcmp" [.null, .null, .int .u64 0] Mem.empty os0
    let rCmpDang := execExt "memcmp" [.null, dangling, .int .u64 0] Mem.empty os0
    let ok := rNull1.isNone && rNull0 == some .null && rDang0.isNone && rDiff == some (.int .i64 0) &&
      (match rMc with | .ok (.null, _, _) => true | _ => false) &&
      (match rCmp with | .ok (.int .i32 z, _, _) => z.toInt == 0 | _ => false) &&
      (match rCmpDang with | .error _ => true | _ => false)
    { name := "Cerberus_0120_0121_0366_null_arith_and_zero_len_memcpy", passed := ok, detail := s!"ok={ok}" }
  -- Cerberus CI 0001: C99 §5.1.2.2.3p1 reaching end of main() returns 0; non-main int fn falling off is UB
  let cerb_0001_main_implicit_ret0 :=
    let tuMain : TranslationUnit := {
      tuId := "cerb_0001.c", cFile := "cerb_0001.c"
      fns := [{ sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false, locals := [], body := .skip }]
    }
    let tuHelper : TranslationUnit := {
      tuId := "cerb_nonmain.c", cFile := "cerb_nonmain.c"
      fns := [
        { sym := ⟨none, "helper"⟩, retTy := .int .i32, params := [], variadic := false, locals := [], body := .skip },
        { sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false, locals := [⟨"r", .int .i32, false⟩]
          body := .seq (.call (some "r") (.addrOfFn ⟨none, "helper"⟩ (.int .i32) [] false) [])
            (.returnStmt (some (.var "r" (.int .i32)))) }
      ]
    }
    let rMain := runProgram 200 (linkTUs [tuMain]) ⟨none, "main"⟩ []
    let rHelper := runProgram 200 (linkTUs [tuHelper]) ⟨none, "main"⟩ []
    let ok := rMain == .ok (.int .i32 0) && (match rHelper with | .ub _ => true | _ => false)
    { name := "Cerberus_0001_main_implicit_return_zero_vs_helper_ub", passed := ok, detail := s!"ok={ok}" }
  -- Cerberus PNVI: provenance_basic_global_yx (ptr into x cannot access adjacent block y) & ptr_from_int forged UB
  let cerb_pnvi_provenance_and_forged_intptr :=
    let (bx, m1) := tAlloc Mem.empty 4 4 .rw .global 0x2000 (fun _ => .byte 1)
    let (by_, m2) := tAlloc m1 4 4 .rw .global 0x2004 (fun _ => .byte 2)
    let px : Val := .ptr bx 0 ⟨0, 4, by decide⟩
    let pxOnePast := Eval.evalPtrAdd {} m2 px (.int .i32) 1
    let rdOnePast := match pxOnePast with
      | some (.ptr b o s) => m2.readTyped {} b o s (.int .i32)
      | _ => none
    let forgedPtr := Eval.evalCast (.ptr (.int .i32)) (.int .u64 (BitVec.ofNat 64 0x2004))
    let diffCross := Eval.evalExpr {} (Eval.localEnvOfList [("p", px), ("q", .ptr by_ 0 ⟨0, 4, by decide⟩)]) {} {} m2
      (.ptrDiff (.var "q" (.ptr (.int .i32))) (.var "p" (.ptr (.int .i32))) (.int .i32))
    let ok := pxOnePast.isSome && rdOnePast.isNone && forgedPtr.isNone && diffCross.isNone
    { name := "Cerberus_PNVI_provenance_adjacent_block_and_forged_intptr_ub", passed := ok, detail := s!"ok={ok}" }
  -- Cerberus PNVI: memcmp on initialized pointer representation bytes OK; memcmp on undef bytes UB
  let cerb_pnvi_memcmp_ptr_repr_vs_undef :=
    let (bt, m1) := tAlloc Mem.empty 4 4 .rw .stack 0x2000 (fun _ => .byte 7)
    let (bp1, m2) := tAlloc m1 8 8 .rw .stack 0x3000 (fun _ => .undef)
    let (bp2, m3) := tAlloc m2 8 8 .rw .stack 0x4000 (fun _ => .undef)
    let os0 : OSState := { errnoBlk := 0 }
    let rUndef := execExt "memcmp" [.ptr bp1 0 ⟨0, 8, by decide⟩, .ptr bp2 0 ⟨0, 8, by decide⟩, .int .u64 8] m3 os0
    let ptrV : Val := .ptr bt 0 ⟨0, 4, by decide⟩
    let rEq := match m3.writeTyped {} bp1 0 ⟨0, 8, by decide⟩ (.ptr (.int .i32)) ptrV >>= fun m4 =>
                     m4.writeTyped {} bp2 0 ⟨0, 8, by decide⟩ (.ptr (.int .i32)) ptrV with
      | some m5 => execExt "memcmp" [.ptr bp1 0 ⟨0, 8, by decide⟩, .ptr bp2 0 ⟨0, 8, by decide⟩, .int .u64 8] m5 os0
      | none => .error "write failed"
    let ok := (match rUndef with | .error _ => true | _ => false) &&
      (match rEq with | .ok (.int .i32 v, _, _) => v == 0 | _ => false)
    { name := "Cerberus_PNVI_memcmp_ptr_repr_ok_and_undef_ub", passed := ok, detail := s!"ok={ok}" }
  -- Cerberus CI 0128: POSIX void* <-> fnPtr roundtrip preserves target & still traps on data deref
  let cerb_0128_void_fnptr_roundtrip_and_deref_ub :=
    let fSig : CTy := .fnPtr (.int .i32) [.int .i32] false
    let fp : Val := .fnPtr ⟨none, "foo"⟩ fSig
    let toVoid := Eval.evalCast (.ptr .void) fp
    let toIntPtr := Eval.evalCast (.ptr (.int .i32)) fp
    let backFn := toVoid.bind (Eval.evalCast fSig)
    let (b, m1) := tAlloc Mem.empty 8 8 .rw .stack 0x3000 (fun _ => .undef)
    let memRound := (m1.writeTyped {} b 0 ⟨0, 8, by decide⟩ (.ptr .void) fp).bind
      fun m2 => m2.readTyped {} b 0 ⟨0, 8, by decide⟩ (.ptr .void)
    let ok := toVoid == some fp && toIntPtr.isNone && backFn == some fp && memRound == some fp
    { name := "Cerberus_0128_void_fnptr_roundtrip_and_typed_ptr_reject", passed := ok, detail := s!"ok={ok}" }
  -- Cerberus CI 0438/0439/0443 + OpenSSL/krb5 __int128: exact 128-bit bounds, wraparound, and UB
  let cerb_0438_int128_bounds :=
    let imax : Int := (2 ^ 127 : Int) - 1
    let imin : Int := -(2 ^ 127 : Int)
    let vMax := Val.int .i128 (BitVec.ofInt 128 imax)
    let vMin := Val.int .i128 (BitVec.ofInt 128 imin)
    let vOne := Val.int .i128 (BitVec.ofInt 128 1)
    let vNeg1 := Val.int .i128 (BitVec.ofInt 128 (-1))
    let uMax := Val.int .u128 (BitVec.ofNat 128 (2 ^ 128 - 1))
    let uOne := Val.int .u128 (BitVec.ofNat 128 1)
    let addOvf := Eval.evalIntBinary .add vMax vOne
    let divOvf := Eval.evalIntBinary .div vMin vNeg1
    let uWrap := Eval.evalIntBinary .add uMax uOne
    let ok := addOvf.isNone && divOvf.isNone && uWrap == some (Val.int .u128 0)
    { name := "Cerberus_0438_0439_0443_int128_bounds_and_u128_wrap", passed := ok, detail := s!"ok={ok}" }
  -- Full 15-dep stack: __builtin_memcpy / __builtin_memset / __builtin_memmove overlap & RO UB
  let deps_builtin_memops_ub :=
    let (bro, m1) := tAlloc Mem.empty 8 4 .ro .global 0x2000 (fun _ => .byte 5)
    let (brw, m2) := tAlloc m1 8 4 .rw .stack 0x3000 (fun _ => .byte 1)
    let os0 : OSState := { errnoBlk := 0 }
    let rOv := execExt "__builtin_memcpy" [.ptr brw 2 ⟨0, 8, by decide⟩, .ptr brw 0 ⟨0, 8, by decide⟩, .int .u64 4] m2 os0
    let rRo := execExt "__builtin_memset" [.ptr bro 0 ⟨0, 8, by decide⟩, .int .i32 0, .int .u64 4] m2 os0
    let rMv := execExt "__builtin_memmove" [.ptr brw 2 ⟨0, 8, by decide⟩, .ptr brw 0 ⟨0, 8, by decide⟩, .int .u64 4] m2 os0
    let ok := (match rOv with | .error _ => true | _ => false) &&
      (match rRo with | .error _ => true | _ => false) &&
      (match rMv with | .ok _ => true | _ => false)
    { name := "Deps_builtin_memcpy_overlap_memset_ro_memmove_ok", passed := ok, detail := s!"ok={ok}" }
  -- Libc string + realloc domain/offset/dangling UB & valid growth preserving prefix
  let libc_str_and_realloc_ub :=
    let (bNoNul, m1) := tAlloc Mem.empty 4 1 .rw .stack 0x2000 (fun _ => .byte 65)
    let (bStr, m2) := tAlloc m1 4 1 .rw .stack 0x3000 (fun i => if i < 3 then .byte (UInt8.ofNat (97 + i)) else .byte 0)
    let (bHeap, m3) := tAlloc m2 4 16 .rw .libcHeap 0x4000 (fun i => .byte (UInt8.ofNat (10 + i)))
    let os0 : OSState := { errnoBlk := 0 }
    let rCmp := execExt "strcmp" [.ptr bNoNul 0 ⟨0, 4, by decide⟩, .ptr bStr 0 ⟨0, 4, by decide⟩] m3 os0
    let rChr := execExt "strchr" [.ptr bNoNul 0 ⟨0, 4, by decide⟩, .int .i32 65] m3 os0
    let rCspn := execExt "strcspn" [.ptr bStr 0 ⟨0, 4, by decide⟩, .ptr bNoNul 0 ⟨0, 4, by decide⟩] m3 os0
    let rPbrk := execExt "strpbrk" [.ptr bNoNul 0 ⟨0, 4, by decide⟩, .ptr bStr 0 ⟨0, 4, by decide⟩] m3 os0
    let rReStack := execExt "realloc" [.ptr bStr 0 ⟨0, 4, by decide⟩, .int .u64 16] m3 os0
    let rReOff := execExt "realloc" [.ptr bHeap 1 ⟨0, 4, by decide⟩, .int .u64 16] m3 os0
    let rReZero := execExt "realloc" [.ptr bHeap 0 ⟨0, 4, by decide⟩, .int .u64 0] m3 os0
    let rReOom := execExt "realloc" [.ptr bHeap 0 ⟨0, 4, by decide⟩, .int .u64 (BitVec.ofNat 64 (2 ^ 63))] m3 os0
    let rReGrow := execExt "realloc" [.ptr bHeap 0 ⟨0, 4, by decide⟩, .int .u64 8] m3 os0
    let growOk := match rReGrow with
      | .ok (.ptr nb 0 ⟨0, 8, _⟩, m4, _) =>
        (m4.blocks bHeap).isNone &&
        (m4.readBytes nb 0 ⟨0, 8, by decide⟩ 4 == some [.byte 10, .byte 11, .byte 12, .byte 13]) &&
        (m4.readBytes nb 4 ⟨0, 8, by decide⟩ 1 == some [.undef]) &&
        (match execExt "realloc" [.ptr bHeap 0 ⟨0, 4, by decide⟩, .int .u64 8] m4 os0 with | .error _ => true | _ => false)
      | _ => false
    let ok := (match rCmp with | .error _ => true | _ => false) &&
      (match rChr with | .error _ => true | _ => false) &&
      (match rCspn with | .error _ => true | _ => false) &&
      (match rPbrk with | .error _ => true | _ => false) &&
      (match rReStack with | .error _ => true | _ => false) &&
      (match rReOff with | .error _ => true | _ => false) &&
      (match rReZero with | .error _ => true | _ => false) &&
      (match rReOom with | .ok (.null, _, _) => true | _ => false) && growOk
    { name := "Libc_str_nonul_and_realloc_domain_offset_uaf_ub", passed := ok, detail := s!"ok={ok}" }
  -- Const char[] global array init & RO write trap
  let const_char_array_init_and_ro :=
    let g : GlobalDef := {
      sym := ⟨none, "tbl"⟩, ty := .array (.const_ (.int .i8)) 5, isConst := true,
      init? := some (.expr (.strLit [99, 117, 114, 108]))
    }
    let tu : TranslationUnit := {
      tuId := "ro_tbl", cFile := "ro_tbl.c", tags := [], globals := [g], extProtos := [],
      fns := [{
        sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false,
        locals := [{ name := "c", ty := .int .i8, isAddressTaken := false }],
        body := .seq
          (.load "c" (.ptrAdd (.addrOfGlobal ⟨none, "tbl"⟩ (.array (.const_ (.int .i8)) 5)) (.const_ (.int .i8)) (.intLit .i64 0)) (.int .i8))
          (.returnStmt (some (.cast (.int .i32) (.var "c" (.int .i8)))))
      }]
    }
    let prog := linkTUs [tu]
    let res := runProgram 200 prog ⟨none, "main"⟩ []
    let ok := match res with | .ok (.int .i32 bv) => bv.toInt == 99 | _ => false
    { name := "C11_const_char_array_global_init_and_load", passed := ok, detail := s!"res={repr res}" }
  let oracle_malloc :=
    let os0 : OSState := { errnoBlk := 0 }
    let failed := Libc.call { fail := true } "malloc" [.int .u64 8] Mem.empty os0
    let misaligned := Libc.call { base := fun _ => 3 } "malloc" [.int .u64 8] Mem.empty os0
    let ok := (match failed with | .ok .null _ _ => true | _ => false) &&
      (match misaligned with | .ok (.ptr _ _ _) _ _ => true | _ => false)
    { name := "Oracle_malloc_failure_and_misaligned_base", passed := ok,
      detail := "fail := true yields NULL; a misaligned base proposal still allocates" }
  let step_total :=
    let prog := linkTUs []
    let os0 : OSState := { errnoBlk := 0 }
    let s1 := step prog Libc.call {} (.returned .void Mem.empty os0)
    let s2 := step prog Libc.call {} .ub
    let s3 := step prog Libc.call {} (.running .skip [] {} Mem.empty os0)
    { name := "Step_total_on_finished_and_frameless_states", passed := s1.isReturned && s2.isUB && s3.isUB,
      detail := s!"returned={s1.isReturned}, ub={s2.isUB}, frameless={s3.isUB}" }
  -- LIB-11: `exit`/`_exit`/`_Exit`/`abort` end the program; wrong arguments are UB
  let libc_exit_abort :=
    let os0 : OSState := { errnoBlk := 0 }
    let code? (fn : String) (args : List Val) : Option Int :=
      match Libc.call {} fn args Mem.empty os0 with | .exit c _ _ => some c | _ => none
    let isUb (fn : String) (args : List Val) : Bool :=
      match Libc.call {} fn args Mem.empty os0 with | .ub => true | _ => false
    let ok := code? "exit" [.int .i32 3] == some 3 && code? "_exit" [.int .i32 7] == some 7 &&
      code? "_Exit" [.int .i32 (BitVec.ofInt 32 (-1))] == some (-1) && code? "abort" [] == some 134 &&
      isUb "exit" [] && isUb "exit" [.int .i64 3] && isUb "exit" [.int .i32 0, .int .i32 0] &&
      isUb "abort" [.int .i32 0]
    { name := "Libc_exit_abort_terminate_and_bad_args_ub", passed := ok, detail := s!"ok={ok}" }
  -- `exit`/`abort` in a callee with a live caller frame: `.exited`, never `.returned`
  let step_exit_from_callee :=
    let run (callee : String) (ptys : List CTy) (args : List Expr) : ExecResult :=
      let tu : TranslationUnit := {
        tuId := "exit.c", cFile := "exit.c"
        fns := [
          { sym := ⟨none, "die"⟩, retTy := .int .i32, params := [], variadic := false, locals := []
            body := .seq (.call none (.addrOfFn ⟨none, callee⟩ .void ptys false) args)
              (.returnStmt (some (.intLit .i32 1))) },
          { sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false, locals := [⟨"r", .int .i32, false⟩]
            body := .seq (.call (some "r") (.addrOfFn ⟨none, "die"⟩ (.int .i32) [] false) [])
              (.returnStmt (some (.var "r" (.int .i32)))) }
        ]
      }
      runProgram 200 (linkTUs [tu]) ⟨none, "main"⟩ []
    let rExit := run "exit" [.int .i32] [.intLit .i32 42]
    let rAbort := run "abort" [] []
    let rBad := run "exit" [] []
    let ok := rExit == .exited 42 && rAbort == .exited 134 && (match rBad with | .ub _ => true | _ => false)
    { name := "Step_exit_in_callee_is_exited_not_returned", passed := ok,
      detail := s!"exit={repr rExit}, abort={repr rAbort}, bad={repr rBad}" }
  let step_exited_final :=
    let s := step (linkTUs []) Libc.call {} (.exited 9 Mem.empty { errnoBlk := 0 })
    let same := match s with | .exited c _ _ => c == 9 | _ => false
    { name := "Step_exited_state_is_final_not_ub_not_returned", passed := same && !s.isUB && !s.isReturned,
      detail := s!"same={same}, ub={s.isUB}, returned={s.isReturned}" }
  -- `Tests.Run` starts `main(argc, argv)` with `argc = 1`, `argv = {"prog", NULL}`
  let ref_hosted_main_args :=
    let charP : CTy := .ptr (.int .i8)
    let mainFn (params : List (String × CTy)) : TranslationUnit := {
      tuId := "argv.c", cFile := "argv.c"
      fns := [{
        sym := ⟨none, "main"⟩, retTy := .int .i32, params, variadic := false
        locals := [⟨"p", charP, false⟩, ⟨"q", charP, false⟩, ⟨"c", .int .i8, false⟩]
        body := .seq (.load "p" (.var "argv" (.ptr charP)) charP)
          (.seq (.load "q" (.ptrAdd (.var "argv" (.ptr charP)) charP (.intLit .i64 1)) charP)
          (.seq (.load "c" (.var "p" charP) (.int .i8))
          (.ifElse (.binary .eq (.var "q" charP) (.nullPtr (.int .i8)) (.int .i32))
            (.returnStmt (some (.binary .add (.var "argc" (.int .i32)) (.cast (.int .i32) (.var "c" (.int .i8))) (.int .i32))))
            (.returnStmt (some (.intLit .i32 0))))))
      }]
    }
    let r2 := runProgram 200 (linkTUs [mainFn [("argc", .int .i32), ("argv", .ptr charP)]]) ⟨none, "main"⟩ []
    let r3 := runProgram 200 (linkTUs [mainFn [("argc", .int .i32), ("argv", .ptr charP), ("envp", .ptr charP)]]) ⟨none, "main"⟩ []
    let ok := r2 == .ok (.int .i32 113) && r3 == .ub "entryState failed"
    { name := "Run_hosted_main_argc_argv", passed := ok, detail := s!"two={repr r2}, three={repr r3}" }
  -- AGG: a struct or union value is the bytes of the object (`Val.agg`)
  let aggTagsList : List RecordLayout := [{ tag := "S", isUnion := false, size := 16, align := 8, fields := [{ name := "c", offset := 0, ty := .int .i8 }, { name := "p", offset := 8, ty := .ptr (.int .i32) }] }]
  let aggTags : TypeEnv := TypeEnv.ofList aggTagsList
  let aggTy : CTy := .structTy "S"
  let agg_roundtrip :=
    let (tgt, m1) := tAlloc Mem.empty 4 4 .rw .stack 0x1000 (fun _ => .byte 0)
    let tsub : SubObj := ⟨0, 4, by decide⟩
    let bytes : List MemByte := [.byte 7] ++ List.replicate 7 .undef ++ Mem.encodePtr tgt 0 tsub
    let (src, m2) := tAlloc m1 16 8 .rw .stack 0x2000 (fun i => bytes.getD i .undef)
    let (dst, m3) := tAlloc m2 16 8 .rw .stack 0x3000 (fun _ => .byte 0)
    let sub : SubObj := ⟨0, 16, by decide⟩
    let v := m3.readTyped aggTags src 0 sub aggTy
    let m4 := v.bind (m3.writeTyped aggTags dst 0 sub aggTy)
    let ok := v == some (.agg bytes) &&
      (m4.bind fun m => m.readBytes dst 0 sub 16) == some bytes &&
      (m4.bind fun m => m.readTyped aggTags dst 8 sub (.ptr (.int .i32))) == some (.ptr tgt 0 tsub) &&
      (m4.bind fun m => m.readTyped aggTags dst 0 sub (.int .i8)) == some (.int .i8 7) &&
      (m4.bind fun m => m.readTyped aggTags dst 4 sub (.int .i32)).isNone
    { name := "Agg_roundtrip_keeps_provenance_and_uninit_bytes", passed := ok, detail := s!"ok={ok}" }
  let agg_store_size :=
    let (b, m1) := tAlloc Mem.empty 16 8 .rw .stack 0x1000 (fun _ => .byte 0)
    let sub : SubObj := ⟨0, 16, by decide⟩
    let stores (ty : CTy) (v : Val) : Bool := (m1.writeTyped aggTags b 0 sub ty v).isSome
    let full := List.replicate 16 (MemByte.byte 1)
    let ok := stores aggTy (.agg full) && !stores aggTy (.agg (full.take 15)) &&
      !stores aggTy (.agg (.byte 1 :: full)) && !stores aggTy (.int .i32 1) &&
      !stores (.int .i32) (.agg (full.take 4)) && !stores (.const_ aggTy) (.agg full) &&
      (m1.readTyped aggTags b 4 sub aggTy).isNone && (m1.readTyped aggTags b 8 sub aggTy).isNone &&
      (m1.readTyped aggTags b 0 sub (.structTy "Unknown")).isNone
    { name := "Agg_store_wrong_size_misaligned_or_oob_is_ub", passed := ok, detail := s!"ok={ok}" }
  let agg_not_scalar :=
    let bs := List.replicate 16 (MemByte.byte 1)
    let fr : Frame := {
      fnSym := ⟨none, "main"⟩, retTy := .int .i32, localTys := Eval.localTyEnvOfList [("s", aggTy), ("i", .int .i32)]
      locals := Eval.localEnvOfList [("s", .agg bs)], addrLocals := {}, stackBlks := [], retDst? := none, rest := [] }
    let prog := linkTUs [{ tuId := "agg.c", cFile := "agg.c", tags := aggTagsList, fns := [] }]
    let isUb (s : Stmt) : Bool := (step prog Libc.call {} (.running s [fr] {} Mem.empty { errnoBlk := 0 })).isUB
    let sv : Expr := .var "s" aggTy
    let ok := isUb (.ifElse sv .skip .skip) && isUb (.whileLoop sv .skip) && isUb (.switchStmt sv .skip) &&
      isUb (.setLocal "i" (.binary .eq sv sv (.int .i32))) && isUb (.setLocal "i" (.unary .logNot sv (.int .i32))) &&
      isUb (.setLocal "i" sv) && isUb (.setLocal "i" (.cast (.int .i32) sv)) && !isUb (.setLocal "s" sv) &&
      Eval.evalCast aggTy (.agg bs) == some (.agg bs) && (Eval.evalCast (.ptr .void) (.agg bs)).isNone &&
      (Eval.evalCast aggTy (.int .i32 1)).isNone && (Eval.isTruthy (.agg bs)).isNone
    { name := "Agg_as_condition_operand_or_scalar_is_ub", passed := ok, detail := s!"ok={ok}" }
  -- A struct with one member set is loaded, passed, returned and stored (defined); only a scalar
  -- load of the member that was never set is UB
  let agg_copy_then_member :=
    let pTy : CTy := .structTy "P"
    let run (fld : String) : ExecResult :=
      let tu : TranslationUnit := {
        tuId := "agg.c", cFile := "agg.c"
        tags := [{ tag := "P", isUnion := false, size := 8, align := 4, fields := [{ name := "a", offset := 0, ty := .int .i32 }, { name := "b", offset := 4, ty := .int .i32 }] }]
        fns := [
          { sym := ⟨none, "id"⟩, retTy := pTy, params := [("p", pTy)], variadic := false, locals := []
            body := .returnStmt (some (.var "p" pTy)) },
          { sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false
            locals := [⟨"s", pTy, true⟩, ⟨"t", pTy, true⟩, ⟨"v", pTy, false⟩, ⟨"w", pTy, false⟩, ⟨"x", .int .i32, false⟩]
            body := .seq (.store (.fieldAddr (.addrOfLocal "s" pTy) "P" "a") (.int .i32) (.intLit .i32 41))
              (.seq (.load "v" (.addrOfLocal "s" pTy) pTy)
              (.seq (.call (some "w") (.addrOfFn ⟨none, "id"⟩ pTy [pTy] false) [.var "v" pTy])
              (.seq (.store (.addrOfLocal "t" pTy) pTy (.var "w" pTy))
              (.seq (.load "x" (.fieldAddr (.addrOfLocal "t" pTy) "P" fld) (.int .i32))
              (.returnStmt (some (.var "x" (.int .i32)))))))) }
        ]
      }
      runProgram 200 (linkTUs [tu]) ⟨none, "main"⟩ []
    let rSet := run "a"
    let rUnset := run "b"
    let ok := rSet == .ok (.int .i32 41) && rUnset == .ub "undefined behaviour at load into `x`"
    { name := "Agg_copy_of_uninit_member_defined_scalar_read_ub", passed := ok,
      detail := s!"set={repr rSet}, unset={repr rUnset}" }
  -- G1 (LIB-5): `snprintf` format/arg validation runs natively on `Semantics.step` via compiled `Musl`
  let g1_snprintf_arg_validation :=
    let os0 : OSState := { errnoBlk := 0 }
    let r := execExt "vsnprintf" [.null, .int .u64 0, .null] Mem.empty os0
    let ok := match r with | .error _ => true | .ok _ => false
    { name := "G1_snprintf_delegated_to_musl_not_in_libc_tcb", passed := ok, detail := s!"ok={ok}" }
  -- G4 (PTR-22): one-past-end == other block start compares concrete base addresses
  let g4_one_past_end_eq :=
    let (bx, m1) := tAlloc Mem.empty 4 4 .rw .stack 0x2000 (fun _ => .byte 0)
    let (byAdj, m2) := tAlloc m1 4 4 .rw .stack 0x2004 (fun _ => .byte 0)
    let (bySep, m3) := tAlloc m2 4 4 .rw .stack 0x3000 (fun _ => .byte 0)
    let bi (b : BlockId) := (m3.blocks b).map fun blk => (blk.baseAddr, blk.size)
    let pxEnd : Val := .ptr bx 4 ⟨0, 4, by decide⟩
    let pyAdj : Val := .ptr byAdj 0 ⟨0, 4, by decide⟩
    let pySep : Val := .ptr bySep 0 ⟨0, 4, by decide⟩
    let rAdj := Eval.evalPtrCmpWith bi .eq pxEnd pyAdj
    let rSep := Eval.evalPtrCmpWith bi .eq pxEnd pySep
    let ok := rAdj == some (.int .i32 1) && rSep == some (.int .i32 0)
    { name := "G4_one_past_end_eq_reflects_adjacent_vs_separated_layout", passed := ok,
      detail := s!"adj={repr rAdj}, sep={repr rSep}" }
  -- G5 (PTR-15): writing one bit-field leaves adjacent uninitialized bit-field unreadable
  let g5_bitfield_uninit_neighbor :=
    let (b, m1) := tAlloc Mem.empty 4 4 .rw .stack 0x2000 (fun _ => .undef)
    let sub : SubObj := ⟨0, 4, by decide⟩
    let flA : FieldLayout := { name := "a", offset := 0, ty := .int .u32, bitOffset? := some (0, 3) }
    let flB : FieldLayout := { name := "b", offset := 0, ty := .int .u32, bitOffset? := some (3, 5) }
    let m2? := m1.writeBitfield b 0 sub flA (.int .u32 5)
    let rdA := m2?.bind fun m2 => m2.readBitfield b 0 sub flA
    let rdB := m2?.bind fun m2 => m2.readBitfield b 0 sub flB
    let rdFull := m2?.bind fun m2 => m2.readTyped {} b 0 sub (.int .u8)
    let m3? := m2?.bind fun m2 => m2.writeBitfield b 0 sub flB (.int .u32 9)
    let rdB2 := m3?.bind fun m3 => m3.readBitfield b 0 sub flB
    let rdFull2 := m3?.bind fun m3 => m3.readTyped {} b 0 sub (.int .u8)
    let ok := rdA == some (.int .u32 5) && rdB.isNone && rdFull.isNone &&
      rdB2 == some (.int .u32 9) && rdFull2 == some (.int .u8 (BitVec.ofNat 8 (5 + 9 * 8)))
    { name := "G5_bitfield_partial_init_keeps_neighbor_undef", passed := ok, detail := s!"ok={ok}" }
  -- G2 (LIB-4): C2y N3322 zero-length NULL memmove and memset
  let g2_n3322_memmove_memset :=
    let os0 : OSState := { errnoBlk := 0 }
    let r1 := execExt "memmove" [.null, .null, .int .u64 0] Mem.empty os0
    let r2 := execExt "memset" [.null, .int .i32 0, .int .u64 0] Mem.empty os0
    let r3 := execExt "memmove" [.null, .null, .int .u64 1] Mem.empty os0
    let r4 := execExt "memset" [.null, .int .i32 0, .int .u64 1] Mem.empty os0
    let isOk (r : Except String (Val × Mem × OSState)) := match r with | .ok (.null, _, _) => true | _ => false
    let isErr (r : Except String (Val × Mem × OSState)) := match r with | .error _ => true | _ => false
    let ok := isOk r1 && isOk r2 && isErr r3 && isErr r4
    { name := "G2_n3322_memmove_memset_zero_null", passed := ok, detail := s!"ok={ok}" }
  -- G3 (FN-7): va_list UB enforcement (uninit, past-end, wrong-type, post-va_end)
  let g3_va_list_ub :=
    let vaTagTy : CTy := .array (.structTy "__va_list_tag") 1
    let vaPtrTy : CTy := .ptr (.structTy "__va_list_tag")
    let apExpr : Expr := .addrOfLocal "ap" vaTagTy
    let mkProg (body : Stmt) (callArgs : List Expr) : Program :=
      linkTUs [{
        tuId := "va.c", cFile := "va.c"
        fns := [
          { sym := ⟨none, "f"⟩, retTy := .int .i32, params := [("n", .int .i32)], variadic := true
            locals := [⟨"ap", vaTagTy, true⟩, ⟨"x", .int .i32, false⟩, ⟨"y", .int .i64, false⟩]
            body := body },
          { sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false, locals := [⟨"r", .int .i32, false⟩]
            body := .seq (.call (some "r") (.addrOfFn ⟨none, "f"⟩ (.int .i32) [.int .i32] true) callArgs)
              (.returnStmt (some (.var "r" (.int .i32)))) }
        ]
      }]
    let callStart : Stmt := .call none (.addrOfFn ⟨none, "__builtin_va_start"⟩ .void [vaPtrTy] true) [apExpr, .var "n" (.int .i32)]
    let callEnd : Stmt := .call none (.addrOfFn ⟨none, "__builtin_va_end"⟩ .void [vaPtrTy] false) [apExpr]
    let rUninit := runProgram 200 (mkProg (.seq (.setLocal "x" (.vaArg apExpr (.int .i32))) (.returnStmt (some (.var "x" (.int .i32))))) [.intLit .i32 1, .intLit .i32 7]) ⟨none, "main"⟩ []
    let rPastEnd := runProgram 200 (mkProg (.seq callStart (.seq (.setLocal "x" (.vaArg apExpr (.int .i32))) (.seq (.setLocal "x" (.vaArg apExpr (.int .i32))) (.seq callEnd (.returnStmt (some (.var "x" (.int .i32)))))))) [.intLit .i32 1, .intLit .i32 7]) ⟨none, "main"⟩ []
    let rWrongTy := runProgram 200 (mkProg (.seq callStart (.seq (.setLocal "y" (.vaArg apExpr (.int .i64))) (.seq callEnd (.returnStmt (some (.intLit .i32 0)))))) [.intLit .i32 1, .intLit .i32 7]) ⟨none, "main"⟩ []
    let rAfterEnd := runProgram 200 (mkProg (.seq callStart (.seq callEnd (.seq (.setLocal "x" (.vaArg apExpr (.int .i32))) (.returnStmt (some (.var "x" (.int .i32))))))) [.intLit .i32 1, .intLit .i32 7]) ⟨none, "main"⟩ []
    let rOk := runProgram 200 (mkProg (.seq callStart (.seq (.setLocal "x" (.vaArg apExpr (.int .i32))) (.seq callEnd (.returnStmt (some (.var "x" (.int .i32))))))) [.intLit .i32 1, .intLit .i32 42]) ⟨none, "main"⟩ []
    let isUb : ExecResult → Bool | .ub _ => true | _ => false
    let ok := isUb rUninit && isUb rPastEnd && isUb rWrongTy && isUb rAfterEnd && rOk == .ok (.int .i32 42)
    { name := "G3_va_list_defined_and_ub", passed := ok,
      detail := s!"ok={ok}, rOk={repr rOk}" }
  -- G6: heap leak check via `runProgramFull`
  let g6_heap_leak :=
    let vp : CTy := .ptr .void
    let mkTu (doFree : Bool) : Program := linkTUs [{
      tuId := "leak.c", cFile := "leak.c"
      fns := [{
        sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false, locals := [⟨"p", vp, false⟩]
        body := .seq (.call (some "p") (.addrOfFn ⟨none, "malloc"⟩ vp [.int .u64] false) [.intLit .u64 16])
          (if doFree then .seq (.call none (.addrOfFn ⟨none, "free"⟩ .void [vp] false) [.var "p" vp]) (.returnStmt (some (.intLit .i32 0)))
           else .returnStmt (some (.intLit .i32 0)))
      }]
    }]
    let tLeak := runProgramFull 200 (mkTu false) ⟨none, "main"⟩ []
    let tClean := runProgramFull 200 (mkTu true) ⟨none, "main"⟩ []
    let ok := tLeak.result == .ok (.int .i32 0) && tLeak.leakedHeap == 1 &&
      tClean.result == .ok (.int .i32 0) && tClean.leakedHeap == 0
    { name := "G6_heap_leak_check", passed := ok,
      detail := s!"leak={tLeak.leakedHeap}, clean={tClean.leakedHeap}" }
  -- Real C callback execution via `ExtOutcome.callFn` (chaining 2 calls like `qsort`/`pthread_once`)
  let callback_callFn :=
    let cbSig : CTy := .fnPtr (.int .i32) [.int .i32] false
    let prog : Program := linkTUs [{
      tuId := "cb.c", cFile := "cb.c"
      fns := [
        { sym := ⟨none, "inc"⟩, retTy := .int .i32, params := [("x", .int .i32)], variadic := false, locals := []
          body := .returnStmt (some (.binary .add (.var "x" (.int .i32)) (.intLit .i32 10) (.int .i32))) },
        { sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false, locals := [⟨"r", .int .i32, false⟩]
          body := .seq (.call (some "r") (.addrOfFn ⟨none, "apply2"⟩ (.int .i32) [cbSig, .int .i32] false)
              [.addrOfFn ⟨none, "inc"⟩ (.int .i32) [.int .i32] false, .intLit .i32 5])
            (.returnStmt (some (.var "r" (.int .i32)))) }
      ]
    }]
    let extCb : ExtFn := fun _ name args m os =>
      match name, args with
      | "apply2", [fn, x] =>
        .callFn fn [x] m os fun v1 m1 os1 =>
          .callFn fn [v1] m1 os1 fun v2 m2 os2 => .ok v2 m2 os2
      | _, _ => .ub
    let rec go (n : Nat) (s : RunState) : RunState :=
      match n, s with
      | 0, s => s
      | _, .returned .. | _, .exited .. | _, .ub => s
      | k + 1, s => go k (step prog extCb {} s)
    let res := match prog.findFn? ⟨none, "main"⟩ with
      | some fn => match entryState prog fn {} Mem.empty { errnoBlk := 0 } [] with
        | some s0 => match go 100 s0 with | .returned (.int .i32 v) _ _ => v.toInt == 25 | _ => false
        | none => false
      | none => false
    { name := "ExtOutcome_callFn_real_c_callback_chain", passed := res, detail := s!"ok={res}" }
  -- P0-1: Dead-pointer `(T *)(uintptr_t)p` roundtrip must trap as UB
  let p0_dead_ptr_intptr_roundtrip_ub :=
    let (b, m1) := tAlloc Mem.empty 4 4 .rw .libcHeap 0x2000 (fun _ => .byte 0)
    let m2 := m1.dropBlock b
    let liveEnv : LocalEnv := ({} : LocalEnv).insert "p" (.ptr b 0 ⟨0, 4, by decide⟩)
    let e : Expr := .cast (.ptr (.int .i32)) (.cast (.int .u64) (.var "p" (.ptr (.int .i32))))
    let rLive := Eval.evalExpr {} liveEnv {} {} m1 e
    let rDead := Eval.evalExpr {} liveEnv {} {} m2 e
    let ok := rLive.isSome && rDead.isNone
    { name := "P0_1_dead_ptr_intptr_roundtrip_ub", passed := ok, detail := s!"live={rLive.isSome}, dead={rDead.isSome}" }
  -- P0-2: Mid-struct ZLA, trailing scalar over-alloc, union over-alloc widening (C17 §6.7.2.1p16 preserves union size only), and one-past-end `fieldAddr` all rejected
  let p0_strict_flex_and_union_fieldAddr :=
    let tags := TypeEnv.ofList [
      { tag := "MidZla", isUnion := false, size := 8, align := 4
        fields := [⟨"a", 0, .int .i32, none⟩, ⟨"z", 4, .array (.int .i32) 0, none⟩, ⟨"b", 4, .int .i32, none⟩] },
      { tag := "TrailScalar", isUnion := false, size := 8, align := 4
        fields := [⟨"a", 0, .int .i32, none⟩, ⟨"last", 4, .int .i32, none⟩] },
      { tag := "UCharInt", isUnion := true, size := 40, align := 4
        fields := [⟨"c", 0, .int .i8, none⟩, ⟨"arr", 0, .array (.int .i32) 10, none⟩] },
      { tag := "EndZla", isUnion := false, size := 4, align := 4
        fields := [⟨"a", 0, .int .i32, none⟩, ⟨"z", 4, .array (.int .i32) 0, none⟩] }
    ]
    let prog : Program := { tags }
    let (b, m1) := tAlloc Mem.empty 64 8 .rw .libcHeap 0x2000 (fun _ => .byte 0)
    let loc := ({} : LocalEnv)
      |>.insert "pm" (.ptr b 0 ⟨0, 8, by decide⟩)
      |>.insert "pt" (.ptr b 0 ⟨0, 64, by decide⟩)
      |>.insert "pu" (.ptr b 0 ⟨0, 64, by decide⟩)
      |>.insert "pe" (.ptr b 4 ⟨0, 4, by decide⟩)
    let midOk := match Eval.evalExpr prog loc {} {} m1 (.fieldAddr (.var "pm" (.ptr (.structTy "MidZla"))) "MidZla" "z") with
      | some (.ptr _ _ s) => s.lo == 4 && s.hi == 4
      | _ => false
    let scalarOk := match Eval.evalExpr prog loc {} {} m1 (.fieldAddr (.var "pt" (.ptr (.structTy "TrailScalar"))) "TrailScalar" "last") with
      | some (.ptr _ _ s) => s.lo == 4 && s.hi == 8
      | _ => false
    let unionOk := match Eval.evalExpr prog loc {} {} m1 (.fieldAddr (.var "pu" (.ptr (.unionTy "UCharInt"))) "UCharInt" "c") with
      | some (.ptr _ _ s) => s.lo == 0 && s.hi == 40
      | _ => false
    let endPastUb := (Eval.evalExpr prog loc {} {} m1 (.fieldAddr (.var "pe" (.ptr (.structTy "EndZla"))) "EndZla" "z")).isNone
    let ok := midOk && scalarOk && unionOk && endPastUb
    { name := "P0_2_strict_flex_union_and_one_past_end_fieldAddr", passed := ok,
      detail := s!"mid={midOk}, scalar={scalarOk}, union={unionOk}, endPastUb={endPastUb}" }
  -- P0-3: `sealLocal` enforces `.ro` on const stack locals and per-field `roRanges` on const struct members
  let p0_sealLocal_const_local_and_field_ub :=
    let tags := TypeEnv.ofList [
      { tag := "SC", isUnion := false, size := 8, align := 4
        fields := [⟨"c", 0, .const_ (.int .i32), none⟩, ⟨"m", 4, .int .i32, none⟩] }
    ]
    let mkProg (body : Stmt) (decls : List LocalDecl) : Program :=
      { tags, fns := [{ sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], locals := decls, body }],
        fnIndex := buildFnIndex [{ sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], locals := decls, body }] }
    let pConstLocal := mkProg
      (.seq (.store (.addrOfLocal "x" (.const_ (.int .i32))) (.int .i32) (.intLit .i32 1))
        (.seq (.sealLocal "x")
          (.seq (.store (.cast (.ptr (.int .i32)) (.addrOfLocal "x" (.const_ (.int .i32)))) (.int .i32) (.intLit .i32 2))
            (.returnStmt (some (.intLit .i32 0))))))
      [⟨"x", .const_ (.int .i32), true⟩]
    let pConstFieldUb := mkProg
      (.seq (.store (.fieldAddr (.addrOfLocal "s" (.structTy "SC")) "SC" "c") (.int .i32) (.intLit .i32 1))
        (.seq (.store (.fieldAddr (.addrOfLocal "s" (.structTy "SC")) "SC" "m") (.int .i32) (.intLit .i32 2))
          (.seq (.sealLocal "s")
            (.seq (.store (.cast (.ptr (.int .i32)) (.fieldAddr (.addrOfLocal "s" (.structTy "SC")) "SC" "c")) (.int .i32) (.intLit .i32 9))
              (.returnStmt (some (.intLit .i32 0)))))))
      [⟨"s", .structTy "SC", true⟩]
    let pMutFieldOk := mkProg
      (.seq (.store (.fieldAddr (.addrOfLocal "s" (.structTy "SC")) "SC" "c") (.int .i32) (.intLit .i32 1))
        (.seq (.store (.fieldAddr (.addrOfLocal "s" (.structTy "SC")) "SC" "m") (.int .i32) (.intLit .i32 2))
          (.seq (.sealLocal "s")
            (.seq (.store (.fieldAddr (.addrOfLocal "s" (.structTy "SC")) "SC" "m") (.int .i32) (.intLit .i32 7))
              (.returnStmt (some (.intLit .i32 7)))))))
      [⟨"s", .structTy "SC", true⟩]
    let isUb : ExecResult → Bool | .ub _ => true | _ => false
    let ok := isUb (runProgram 100 pConstLocal ⟨none, "main"⟩ []) &&
      isUb (runProgram 100 pConstFieldUb ⟨none, "main"⟩ []) &&
      runProgram 100 pMutFieldOk ⟨none, "main"⟩ [] == .ok (.int .i32 7)
    { name := "P0_3_sealLocal_const_local_and_const_struct_field", passed := ok, detail := s!"ok={ok}" }
  -- P0-4: Disjoint non-zero base addresses under default/zero/colliding oracle (including `malloc(0)`)
  let p0_disjoint_nonzero_bases :=
    let os0 : OSState := { errnoBlk := 0 }
    let ok := match Libc.call { base := fun _ => 0 } "malloc" [.int .u64 0] Mem.empty os0 with
      | .ok (.ptr b1 0 _) m1 _ =>
        match Libc.call { base := fun _ => 0 } "malloc" [.int .u64 0] m1 os0 with
        | .ok (.ptr b2 0 _) m2 _ =>
          match m2.blocks b1, m2.blocks b2 with
          | some blk1, some blk2 =>
            let bi (b : BlockId) := (m2.blocks b).map fun blk => (blk.baseAddr, blk.size)
            let eqRes := Eval.evalPtrCmpWith bi .eq (.ptr b1 0 ⟨0, 0, by decide⟩) (.ptr b2 0 ⟨0, 0, by decide⟩)
            blk1.baseAddr > 0 && blk2.baseAddr > 0 && blk1.baseAddr != blk2.baseAddr &&
              (blk1.baseAddr + max 1 blk1.size ≤ blk2.baseAddr || blk2.baseAddr + max 1 blk2.size ≤ blk1.baseAddr) &&
              eqRes == some (.int .i32 0)
          | _, _ => false
        | _ => false
      | _ => false
    { name := "P0_4_disjoint_nonzero_bases_and_malloc0_distinct", passed := ok, detail := s!"ok={ok}" }
  -- P0-5: Libc Oracle sanity invariants (monotonic clock_gettime, tv_nsec/tv_usec bounds,
  --       poll ready == non-zero revents, invalid FILE* UB, misaligned sscanf int UB)
  let p0_libc_oracle_invariants :=
    let os0 : OSState := { openFds := [0, 1, 2], errnoBlk := 0 }
    let (bTs, m1) := tAlloc Mem.empty 16 8 .rw .stack 0 (fun _ => .undef)
    let tsPtr : Val := .ptr bTs 0 ⟨0, 16, by decide⟩
    let clkOk :=
      match Libc.call { nums := [500, 1500000000] } "clock_gettime" [.int .i32 1, tsPtr] m1 os0 with
      | .ok (.int .i32 r1) m2 os2 =>
        -- nsec clamped to 999999999; second call with regressed sec=100 must stay >= (500, 999999999)
        r1 == 0 &&
        match Libc.readLeI64 m2 bTs 0 ⟨0, 16, by decide⟩, Libc.readLeI64 m2 bTs 8 ⟨0, 16, by decide⟩ with
        | some 500, some 999999999 =>
          match Libc.call { nums := [100, 0] } "clock_gettime" [.int .i32 1, tsPtr] m2 os2 with
          | .ok (.int .i32 r2) m3 _ =>
            r2 == 0 &&
              Libc.readLeI64 m3 bTs 0 ⟨0, 16, by decide⟩ == some 500 &&
              Libc.readLeI64 m3 bTs 8 ⟨0, 16, by decide⟩ == some 999999999 &&
              -- POSIX CLOCK_REALTIME (0) always succeeds on valid writable timespec even if o.fail = true;
              -- optional clocks (e.g. CLOCK_MONOTONIC_RAW = 4) may fail with -1.
              (match Libc.call { fail := true } "clock_gettime" [.int .i32 0, tsPtr] m3 os2,
                     Libc.call { fail := true } "clock_gettime" [.int .i32 4, tsPtr] m3 os2 with
               | .ok (.int .i32 r0) _ _, .ok (.int .i32 r4) _ _ => r0 == 0 && r4 == BitVec.ofInt 32 (-1)
               | _, _ => false)
          | _ => false
        | _, _ => false
      | _ => false
    let (bPoll, mP) := tAlloc m1 8 4 .rw .stack 0 (fun i => if i < 6 then .byte 0 else .undef)
    let pollOk :=
      match Libc.call { num := 99, nums := [0] } "poll" [.ptr bPoll 0 ⟨0, 8, by decide⟩, .int .u64 1, .int .i32 0] mP os0 with
      | .ok (.int .i32 r) _ _ => r == 0
      | _ => false
    let (bFakeFile, mF) := tAlloc m1 8 8 .rw .stack 0 (fun _ => .byte 0)
    let (bFmt, mF2) := tAlloc mF 3 1 .ro .global 0 (fun i => .byte ([37, 100, 0].getD i 0)) -- "%d\0"
    let badFileUb :=
      match Libc.call {} "fprintf" [.ptr bFakeFile 0 ⟨0, 8, by decide⟩, .ptr bFmt 0 ⟨0, 3, by decide⟩, .int .i32 1] mF2 os0 with
      | .ub => true
      | _ => false
    let (bInp, mS1) := tAlloc mF2 2 1 .ro .global 0 (fun i => .byte ([55, 0].getD i 0)) -- "7\0"
    let (bDst, mS2) := tAlloc mS1 8 4 .rw .stack 0 (fun _ => .byte 0)
    let misalignScanUb :=
      match Libc.call {} "sscanf" [.ptr bInp 0 ⟨0, 2, by decide⟩, .ptr bFmt 0 ⟨0, 3, by decide⟩, .ptr bDst 1 ⟨0, 8, by decide⟩] mS2 os0 with
      | .ub => true
      | _ => false
    let ok := clkOk && pollOk && badFileUb && misalignScanUb
    { name := "P0_5_libc_oracle_invariants_and_ub", passed := ok,
      detail := s!"clk={clkOk}, poll={pollOk}, badFile={badFileUb}, scanAlign={misalignScanUb}" }
  [m4, f06_nan, f06_ovf, f01, f02, f08, m9, m6, m2, l1_02,
   read_oob, open_creat_nomode, posix_checkfds, strlit_ro_ub,
   bitfield_ub, scope_reentry_uninit_ub, sig_ign_wrong_ty, heap_uninit_read_ub,
   free_stack_ptr_ub, const_global_write_ub, memcpy_zero_len_null, ptr_diff_cross_block_ub,
   ptr_eq_dangling_ub, strlen_nonul_ub, strncmp_bounds, strftime_oob_zero,
   open_read_close_lifecycle, rodata_store_exec_ub,
   hist_printf_pct_n_full,
   hist_memcmp_subobj_and_uninit, hist_snprintf_subobj_and_pct_n,
   hist_open_path_subobj_ub, hist_bitfield_crossbyte_and_const_ub,
   hist_float_bool_storage, unconst_ro_dangling_and_vaarg_ub,
   builtins_and_atomics_ub, hist_static_linkage_isolation,
   cerb_0373_noproto_float_int_ub, cerb_0120_0121_0366_null_zero_len,
   cerb_0001_main_implicit_ret0, cerb_pnvi_provenance_and_forged_intptr,
   cerb_pnvi_memcmp_ptr_repr_vs_undef, cerb_0128_void_fnptr_roundtrip_and_deref_ub,
   cerb_0438_int128_bounds, deps_builtin_memops_ub,
   libc_str_and_realloc_ub, const_char_array_init_and_ro,
   oracle_malloc, step_total, libc_exit_abort, step_exit_from_callee, step_exited_final,
   ref_hosted_main_args, agg_roundtrip, agg_store_size, agg_not_scalar, agg_copy_then_member,
   g1_snprintf_arg_validation, g4_one_past_end_eq, g5_bitfield_uninit_neighbor,
   g2_n3322_memmove_memset, g3_va_list_ub, g6_heap_leak, callback_callFn,
   p0_dead_ptr_intptr_roundtrip_ub, p0_strict_flex_and_union_fieldAddr,
   p0_sealLocal_const_local_and_field_ub, p0_disjoint_nonzero_bases,
   p0_libc_oracle_invariants] ++ signalLitmus


end Tests.SemanticsLitmus
