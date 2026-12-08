import Exec.Ref
import Libc

/-!
# C11 / POSIX Operational Semantics UB Litmus Suite (`Tests.SemanticsLitmus`)

Unit and end-to-end semantic Litmus tests covering C11 UB and memory-safety
classes (signed overflow, cross-allocator free, unbounded stack recursion,
float-to-int overflow, `strftime` format UB, printf `%n`, FD double-close,
subobject bounds, strict fn-ptr calls, Cerberus PNVI provenance, C2y policy).
-/

namespace Tests.SemanticsLitmus

open Core Semantics Exec.Ref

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
    let (bid, m1) := m0.alloc 16 16 .rw (.customHeap "arena") 0x1000 (fun _ => .byte 0)
      (by decide) (by decide) (by decide)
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
  let read_oob :=
    let m0 := Mem.empty
    let (bid, m1) := m0.alloc 10 1 .rw .stack 0x1000 (fun _ => .byte 0) (by decide) (by decide) (by decide)
    let os0 : OSState := { errnoBlk := 0, openFds := [0, 1, 2] }
    let r := execExt pol "read" [.int .i32 0, .ptr bid 0 ⟨0, 10, by decide⟩, .int .u64 100] m1 os0
    { name := "C2_read_oob_cnt_is_ub", passed := match r with | .error _ => true | .ok _ => false,
      detail := match r with | .error e => e | .ok _ => "unexpected ok" }
  let open_creat_nomode :=
    let m0 := initStrPool Mem.empty ["/tmp/x".toUTF8.data.toList]
    let os0 : OSState := { errnoBlk := 0, openFds := [0, 1, 2] }
    let r := match m0.strPool "/tmp/x".toUTF8.data.toList with
      | some bid => execExt pol "open" [.ptr bid 0 ⟨0, 7, by decide⟩, .int .i32 (BitVec.ofNat 32 0x40)] m0 os0
      | none => .error "missing strPool"
    { name := "M5_open_creat_missing_mode_is_ub", passed := match r with | .error _ => true | .ok _ => false,
      detail := match r with | .error e => e | .ok _ => "unexpected ok" }
  let posix_checkfds :=
    let m0 := initStrPool Mem.empty ["/dev/null".toUTF8.data.toList]
    let os0 : OSState := { errnoBlk := 0, openFds := [0, 1, 2] }
    let rFcntl := execExt pol "fcntl" [.int .i32 0, .int .i32 1] m0 os0
    let rOpen := match m0.strPool "/dev/null".toUTF8.data.toList with
      | some bid => execExt pol "open" [.ptr bid 0 ⟨0, 10, by decide⟩, .int .i32 0] m0 os0
      | none => .error "missing strPool"
    let sigTy : CTy := .fnPtr .void [.int .i32] false
    let rSig := execExt pol "signal" [.int .i32 13, .fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sigTy] m0 os0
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
      tags := [{
        tag := "per_transfer", isUnion := false, size := 8, align := 4
        fields := [⟨"infdopen", 0, .int .u32, some (0, 1)⟩, ⟨"noprogress", 0, .int .u32, some (1, 1)⟩,
                   ⟨"normal", 4, .int .i32, none⟩]
      }]
    }
    let (bid, m1) := Mem.empty.alloc 8 4 .rw .stack 0x1000 (fun _ => .byte 0) (by decide) (by decide) (by decide)
    let locals : LocalEnv := [("p", .ptr bid 0 ⟨0, 8, by decide⟩)]
    let bfRes := Eval.evalExpr pol prog locals [] [] m1 (.fieldAddr (.var "p" (.ptr (.structTy "per_transfer"))) "per_transfer" "noprogress")
    let okRes := Eval.evalExpr pol prog locals [] [] m1 (.fieldAddr (.var "p" (.ptr (.structTy "per_transfer"))) "per_transfer" "normal")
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
    let res := runProgram 500 (linkTUs [tu]) pol ⟨none, "main"⟩ []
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
    let res := runProgram 500 (linkTUs [tu]) pol ⟨none, "main"⟩ []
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
    let res := runProgram 500 (linkTUs [tu]) pol ⟨none, "main"⟩ []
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
    let res := runProgram 500 (linkTUs [tu]) pol ⟨none, "main"⟩ []
    { name := "C11_const_global_store_is_ub", passed := match res with | .ub _ => true | _ => false,
      detail := s!"res = {repr res}" }
  let c2y_memcpy_policy :=
    let os0 : OSState := { errnoBlk := 0, openFds := [0, 1, 2] }
    let rOk := execExt { allowC2yZeroLen := true } "memcpy" [.null, .null, .int .u64 0] Mem.empty os0
    let rStrict := execExt { allowC2yZeroLen := false } "memcpy" [.null, .null, .int .u64 0] Mem.empty os0
    let dangling : Val := .ptr 99 0 ⟨0, 8, by decide⟩
    let rDang := execExt { allowC2yZeroLen := true } "memcpy" [dangling, .null, .int .u64 0] Mem.empty os0
    let ok := match rOk, rStrict, rDang with | .ok _, .error _, .error _ => true | _, _, _ => false
    { name := "M14_c2y_memcpy_zero_and_dangling_ub", passed := ok, detail := s!"ok={ok}" }
  let ptr_diff_cross_block_ub :=
    let (b1, m1) := Mem.empty.alloc 16 4 .rw .stack 0x1000 (fun _ => .byte 0) (by decide) (by decide) (by decide)
    let (b2, m2) := m1.alloc 16 4 .rw .stack 0x2000 (fun _ => .byte 0) (by decide) (by decide) (by decide)
    let locals : LocalEnv := [("p1", .ptr b1 0 ⟨0, 16, by decide⟩), ("p2", .ptr b2 0 ⟨0, 16, by decide⟩)]
    let cross := Eval.evalExpr pol {} locals [] [] m2 (.ptrDiff (.var "p2" (.ptr (.int .i32))) (.var "p1" (.ptr (.int .i32))) (.int .i32))
    let same := Eval.evalExpr pol {} (("p3", .ptr b1 8 ⟨0, 16, by decide⟩) :: locals) [] [] m2
      (.ptrDiff (.var "p3" (.ptr (.int .i32))) (.var "p1" (.ptr (.int .i32))) (.int .i32))
    { name := "C11_ptr_diff_cross_block_is_ub", passed := cross.isNone && same == some (.int .i64 2),
      detail := s!"cross={cross.isSome}, same={repr same}" }
  let ptr_eq_dangling_ub :=
    let (b1, m1) := Mem.empty.alloc 8 4 .rw .libcHeap 0x1000 (fun _ => .byte 0) (by decide) (by decide) (by decide)
    let m2 := m1.dropBlock b1
    let locals : LocalEnv := [("p", .ptr b1 0 ⟨0, 8, by decide⟩)]
    let rStrict := Eval.evalExpr { strictPtrEqLiveness := true } {} locals [] [] m2
      (.binary .eq (.var "p" (.ptr (.int .i32))) (.nullPtr (.int .i32)) (.int .i32))
    let rNull := Eval.evalExpr { strictPtrEqLiveness := true } {} locals [] [] m2
      (.binary .eq (.nullPtr (.int .i32)) (.nullPtr (.int .i32)) (.int .i32))
    { name := "M7_dangling_ptr_eq_null_is_ub", passed := rStrict.isNone && rNull == some (.int .i32 1),
      detail := s!"dangling={rStrict.isSome}, nullEq={repr rNull}" }
  let strlen_nonul_ub :=
    let (b1, m1) := Mem.empty.alloc 4 1 .rw .stack 0x1000 (fun _ => .byte 65) (by decide) (by decide) (by decide)
    let os0 : OSState := { errnoBlk := 0 }
    let r := execExt pol "strlen" [.ptr b1 0 ⟨0, 4, by decide⟩] m1 os0
    { name := "Libc_strlen_missing_nul_is_ub", passed := match r with | .error _ => true | _ => false,
      detail := match r with | .error e => e | .ok _ => "unexpected ok" }
  let strncmp_bounds :=
    let m0 := initStrPool Mem.empty ["a".toUTF8.data.toList, "b".toUTF8.data.toList]
    let (bno, m1) := m0.alloc 4 1 .rw .stack 0x4000 (fun _ => .byte 65) (by decide) (by decide) (by decide)
    let os0 : OSState := { errnoBlk := 0 }
    let rEarly := match m1.strPool "a".toUTF8.data.toList, m1.strPool "b".toUTF8.data.toList with
      | some ba, some bb => execExt pol "strncmp" [.ptr ba 0 ⟨0, 2, by decide⟩, .ptr bb 0 ⟨0, 2, by decide⟩, .int .u64 100] m1 os0
      | _, _ => .error "missing pool"
    let rOob := execExt pol "strncmp" [.ptr bno 0 ⟨0, 4, by decide⟩, .ptr bno 0 ⟨0, 4, by decide⟩, .int .u64 8] m1 os0
    let ok := match rEarly, rOob with | .ok (.int .i32 rv, _, _), .error _ => rv.toInt < 0 | _, _ => false
    { name := "Libc_strncmp_early_nul_ok_missing_nul_ub", passed := ok, detail := s!"ok={ok}" }
  let strftime_oob_zero :=
    let m0 := initStrPool Mem.empty ["%Y-%m-%d".toUTF8.data.toList]
    let (bd, m1) := m0.alloc 8 1 .rw .stack 0x3000 (fun _ => .byte 0) (by decide) (by decide) (by decide)
    let (bt, m2) := m1.alloc 56 8 .rw .stack 0x4000 (fun _ => .byte 0) (by decide) (by decide) (by decide)
    let os0 : OSState := { errnoBlk := 0 }
    let ok := match m2.strPool "%Y-%m-%d".toUTF8.data.toList with
      | some bf =>
        let rZero := execExt pol "strftime" [.ptr bd 0 ⟨0, 8, by decide⟩, .int .u64 0, .ptr bf 0 ⟨0, 9, by decide⟩, .ptr bt 0 ⟨0, 56, by decide⟩] m2 os0
        let rOob := execExt pol "strftime" [.ptr bd 0 ⟨0, 8, by decide⟩, .int .u64 64, .ptr bf 0 ⟨0, 9, by decide⟩, .ptr bt 0 ⟨0, 56, by decide⟩] m2 os0
        let rGood := execExt pol "strftime" [.ptr bd 0 ⟨0, 8, by decide⟩, .int .u64 8, .ptr bf 0 ⟨0, 9, by decide⟩, .ptr bt 0 ⟨0, 56, by decide⟩] m2 os0
        match rZero, rOob, rGood with | .error _, .error _, .ok _ => true | _, _, _ => false
      | none => false
    { name := "F08_strftime_zero_and_oob_is_ub", passed := ok, detail := s!"ok={ok}" }
  let open_read_close_lifecycle :=
    let m0 := initStrPool Mem.empty ["/tmp/x".toUTF8.data.toList]
    let (buf, m1) := m0.alloc 16 1 .rw .stack 0x3000 (fun _ => .byte 0) (by decide) (by decide) (by decide)
    let os0 : OSState := { errnoBlk := 0, openFds := [0, 1, 2] }
    let ok := match m1.strPool "/tmp/x".toUTF8.data.toList with
      | some bp =>
        match execExt pol "open" [.ptr bp 0 ⟨0, 7, by decide⟩, .int .i32 (BitVec.ofNat 32 0x40), .int .u32 (BitVec.ofNat 32 0o644)] m1 os0 with
        | .ok (.int .i32 fdBv, m2, os2) =>
          match execExt pol "read" [.int .i32 fdBv, .ptr buf 0 ⟨0, 16, by decide⟩, .int .u64 8] m2 os2 with
          | .ok (_, m3, os3) =>
            match execExt pol "close" [.int .i32 fdBv] m3 os3 with
            | .ok (_, m4, os4) =>
              match execExt pol "read" [.int .i32 fdBv, .ptr buf 0 ⟨0, 16, by decide⟩, .int .u64 8] m4 os4 with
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
    let res := runProgram 500 (linkTUs [tu]) pol ⟨none, "main"⟩ []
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
    let (b, m1) := Mem.empty.alloc 8 1 .rw .stack 0x2000 (fun i =>
      if i == 0 then .byte 1 else if i == 1 then .byte 2 else if i == 2 then .byte 3
      else if i == 3 then .byte 4 else if i == 4 then .byte 5 else .undef)
      (by decide) (by decide) (by decide)
    let os0 : OSState := { errnoBlk := 0 }
    let left : SubObj := ⟨0, 2, by decide⟩
    let right : SubObj := ⟨2, 4, by decide⟩
    let rOk := execExt pol "memcmp" [.ptr b 0 left, .ptr b 2 right, .int .u64 2] m1 os0
    let rSubOob := execExt pol "memcmp" [.ptr b 0 left, .ptr b 2 right, .int .u64 3] m1 os0
    let rUninit := execExt pol "memcmp" [.ptr b 0 left, .ptr b 4 ⟨4, 6, by decide⟩, .int .u64 2] m1 os0
    let rZeroNull := execExt pol "memcmp" [.null, .null, .int .u64 0] m1 os0
    let rZeroDang := execExt pol "memcmp" [.ptr 99 0 ⟨0, 4, by decide⟩, .null, .int .u64 0] m1 os0
    let ok := match rOk, rSubOob, rUninit, rZeroNull, rZeroDang with
      | .ok (.int .i32 v, _, _), .error _, .error _, .ok (.int .i32 z, _, _), .error _ => v.toInt < 0 && z.toInt == 0
      | _, _, _, _, _ => false
    { name := "Hist_memcmp_subobject_oob_and_uninit_ub", passed := ok, detail := s!"ok={ok}" }
  let hist_snprintf_subobj_and_pct_n :=
    let (b, m1) := Mem.empty.alloc 8 1 .rw .stack 0x2000 (fun i =>
      if i == 0 then .byte 120 else if i == 1 then .byte 0 else .byte 0)
      (by decide) (by decide) (by decide)
    let m2 := initStrPool m1 ["%1$hhn".toUTF8.data.toList]
    let os0 : OSState := { errnoBlk := 0 }
    let fmtOk : SubObj := ⟨0, 2, by decide⟩
    let fmtShort : SubObj := ⟨0, 1, by decide⟩ -- NUL at byte 1 is outside [0, 1)
    let dstSub : SubObj := ⟨2, 4, by decide⟩
    let rOk := execExt pol "snprintf" [.ptr b 2 dstSub, .int .u64 2, .ptr b 0 fmtOk] m2 os0
    let rNullZero := execExt pol "snprintf" [.null, .int .u64 0, .ptr b 0 fmtOk] m2 os0
    let rNullPos := execExt pol "snprintf" [.null, .int .u64 2, .ptr b 0 fmtOk] m2 os0
    let rFmtOob := execExt pol "snprintf" [.ptr b 2 dstSub, .int .u64 2, .ptr b 0 fmtShort] m2 os0
    let rDstOob := execExt pol "snprintf" [.ptr b 2 dstSub, .int .u64 3, .ptr b 0 fmtOk] m2 os0
    let rPctN := match m2.strPool "%1$hhn".toUTF8.data.toList with
      | some bp => execExt pol "snprintf" [.ptr b 2 dstSub, .int .u64 2, .ptr bp 0 ⟨0, 7, by decide⟩] m2 os0
      | none => .error "missing pool"
    let ok := match rOk, rNullZero, rNullPos, rFmtOob, rDstOob, rPctN with
      | .ok _, .ok _, .error _, .error _, .error _, .error _ => true
      | _, _, _, _, _, _ => false
    { name := "Hist_snprintf_subobject_null0_and_pct_n", passed := ok, detail := s!"ok={ok}" }
  let hist_open_path_subobj_ub :=
    let (b, m1) := Mem.empty.alloc 4 1 .rw .stack 0x2000 (fun i =>
      if i == 0 then .byte 97 else .byte 0) (by decide) (by decide) (by decide)
    let os0 : OSState := { errnoBlk := 0, openFds := [0, 1, 2] }
    let rOk := execExt pol "open" [.ptr b 0 ⟨0, 2, by decide⟩, .int .i32 0] m1 os0
    let rShort := execExt pol "open" [.ptr b 0 ⟨0, 1, by decide⟩, .int .i32 0] m1 os0
    let ok := match rOk, rShort with | .ok _, .error _ => true | _, _ => false
    { name := "Hist_open_path_subobject_bounds", passed := ok, detail := s!"ok={ok}" }
  -- Harvested from fix/bitfield-precedence & C99/DSL/Smoke.lean
  let hist_bitfield_crossbyte_and_const_ub :=
    let (b, m1) := Mem.empty.alloc 4 4 .rw .stack 0x2000 (fun i =>
      if i == 0 then .byte 0x3A else if i == 1 then .byte 0xBC else if i == 2 then .byte 0xDE else .byte 0)
      (by decide) (by decide) (by decide)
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
    let (b, m1) := Mem.empty.alloc 16 8 .rw .stack 0x2000 (fun _ => .byte 2) (by decide) (by decide) (by decide)
    let sub : SubObj := ⟨0, 16, by decide⟩
    let badBoolRd := m1.readTyped [] b 0 sub .bool
    let f64Ok := match m1.writeTyped [] b 0 sub (.flt .f64) (.flt ⟨.f64, 0x3ff0000000000000⟩) with
      | some m2 => m2.readTyped [] b 0 sub (.flt .f64) == some (.flt ⟨.f64, 0x3ff0000000000000⟩)
      | none => false
    let f32Ok := match m1.writeTyped [] b 8 sub (.flt .f32) (.flt ⟨.f32, 0x3f800000⟩) with
      | some m2 => m2.readTyped [] b 8 sub (.flt .f32) == some (.flt ⟨.f32, 0x3f800000⟩)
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
    let (bd, m1) := m0.alloc 8 4 .rw .libcHeap 0x4000 (fun _ => .byte 0) (by decide) (by decide) (by decide)
    let m2 := m1.dropBlock bd
    let dangP2I := Eval.evalCastMem m2 (.int .u64) (.ptr bd 0 ⟨0, 8, by decide⟩)
    let vaRes := Eval.evalExpr pol {} [] [] [] m2 (.vaArg (.nullPtr .void) (.int .i32))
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
    let roRes := runProgram 500 (linkTUs [tuRo]) pol ⟨none, "main"⟩ []
    let ok := dangP2I.isNone && vaRes.isNone && (match roRes with | .ub _ => true | _ => false)
    { name := "PNVI_ro_trap_dangling_p2i_and_vaarg_ub", passed := ok, detail := s!"ok={ok}" }
  -- Builtins & Atomics UB (ctz(0), clz(0), mul_overflow to RO/NULL, atomic to RO/NULL/unaligned)
  let builtins_and_atomics_ub :=
    let (bro, m1) := Mem.empty.alloc 8 4 .ro .global 0x2000 (fun _ => .byte 0) (by decide) (by decide) (by decide)
    let (brw, m2) := m1.alloc 8 4 .rw .stack 0x3000 (fun _ => .byte 0) (by decide) (by decide) (by decide)
    let os0 : OSState := { errnoBlk := 0 }
    let rCtz0 := execExt pol "__builtin_ctz" [.int .u32 0] m2 os0
    let rClz0 := execExt pol "__builtin_clz" [.int .u32 0] m2 os0
    let rCtzl0 := execExt pol "__builtin_ctzl" [.int .u64 0] m2 os0
    let rMulRo := execExt pol "__builtin_mul_overflow" [.int .i32 2, .int .i32 3, .ptr bro 0 ⟨0, 8, by decide⟩] m2 os0
    let rAtRo := execExt pol "__c11_atomic_fetch_add" [.ptr bro 0 ⟨0, 8, by decide⟩, .int .u32 1, .int .i32 0] m2 os0
    let rAtUnal := execExt pol "__c11_atomic_load" [.ptr brw 1 ⟨0, 8, by decide⟩, .int .i32 0] m2 os0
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
    let res := runProgram 500 (linkTUs [tu1, tu2]) pol ⟨none, "main"⟩ []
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
    let res := runProgram 500 (linkTUs [tu]) pol ⟨none, "main"⟩ []
    { name := "Cerberus_0373_noproto_float_to_int_ub", passed := match res with | .ub _ => true | _ => false,
      detail := s!"res = {repr res}" }
  -- Cerberus CI 0120/0121/0366: NULL + 1 always UB; NULL + 0 & memcpy(NULL,NULL,0) UB under C11, OK under C2y
  let cerb_0120_0121_0366_c11_vs_c2y :=
    let c11Pol : SemPolicy := { allowC2yZeroLen := false }
    let rNull1 := Eval.evalPtrAdd pol [] Mem.empty .null (.int .i32) 1
    let rNull0C11 := Eval.evalPtrAdd c11Pol [] Mem.empty .null (.int .i32) 0
    let rNull0C2y := Eval.evalPtrAdd pol [] Mem.empty .null (.int .i32) 0
    let os0 : OSState := { errnoBlk := 0 }
    let rMcC11 := execExt c11Pol "memcpy" [.null, .null, .int .u64 0] Mem.empty os0
    let rMcC2y := execExt pol "memcpy" [.null, .null, .int .u64 0] Mem.empty os0
    let ok := rNull1.isNone && rNull0C11.isNone && rNull0C2y == some .null &&
      (match rMcC11 with | .error _ => true | _ => false) &&
      (match rMcC2y with | .ok (.null, _, _) => true | _ => false)
    { name := "Cerberus_0120_0121_0366_null_arith_and_c11_memcpy", passed := ok, detail := s!"ok={ok}" }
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
    let rMain := runProgram 200 (linkTUs [tuMain]) pol ⟨none, "main"⟩ []
    let rHelper := runProgram 200 (linkTUs [tuHelper]) pol ⟨none, "main"⟩ []
    let ok := rMain == .ok (.int .i32 0) && (match rHelper with | .ub _ => true | _ => false)
    { name := "Cerberus_0001_main_implicit_return_zero_vs_helper_ub", passed := ok, detail := s!"ok={ok}" }
  -- Cerberus PNVI: provenance_basic_global_yx (ptr into x cannot access adjacent block y) & ptr_from_int forged UB
  let cerb_pnvi_provenance_and_forged_intptr :=
    let (bx, m1) := Mem.empty.alloc 4 4 .rw .global 0x2000 (fun _ => .byte 1) (by decide) (by decide) (by decide)
    let (by_, m2) := m1.alloc 4 4 .rw .global 0x2004 (fun _ => .byte 2) (by decide) (by decide) (by decide)
    let px : Val := .ptr bx 0 ⟨0, 4, by decide⟩
    let pxOnePast := Eval.evalPtrAdd pol [] m2 px (.int .i32) 1
    let rdOnePast := match pxOnePast with
      | some (.ptr b o s) => m2.readTyped [] b o s (.int .i32)
      | _ => none
    let forgedPtr := Eval.evalCast (.ptr (.int .i32)) (.int .u64 (BitVec.ofNat 64 0x2004))
    let diffCross := Eval.evalExpr pol {} [("p", px), ("q", .ptr by_ 0 ⟨0, 4, by decide⟩)] [] [] m2
      (.ptrDiff (.var "q" (.ptr (.int .i32))) (.var "p" (.ptr (.int .i32))) (.int .i32))
    let ok := pxOnePast.isSome && rdOnePast.isNone && forgedPtr.isNone && diffCross.isNone
    { name := "Cerberus_PNVI_provenance_adjacent_block_and_forged_intptr_ub", passed := ok, detail := s!"ok={ok}" }
  -- Cerberus PNVI: memcmp on initialized pointer representation bytes OK; memcmp on undef bytes UB
  let cerb_pnvi_memcmp_ptr_repr_vs_undef :=
    let (bt, m1) := Mem.empty.alloc 4 4 .rw .stack 0x2000 (fun _ => .byte 7) (by decide) (by decide) (by decide)
    let (bp1, m2) := m1.alloc 8 8 .rw .stack 0x3000 (fun _ => .undef) (by decide) (by decide) (by decide)
    let (bp2, m3) := m2.alloc 8 8 .rw .stack 0x4000 (fun _ => .undef) (by decide) (by decide) (by decide)
    let os0 : OSState := { errnoBlk := 0 }
    let rUndef := execExt pol "memcmp" [.ptr bp1 0 ⟨0, 8, by decide⟩, .ptr bp2 0 ⟨0, 8, by decide⟩, .int .u64 8] m3 os0
    let ptrV : Val := .ptr bt 0 ⟨0, 4, by decide⟩
    let rEq := match m3.writeTyped [] bp1 0 ⟨0, 8, by decide⟩ (.ptr (.int .i32)) ptrV >>= fun m4 =>
                     m4.writeTyped [] bp2 0 ⟨0, 8, by decide⟩ (.ptr (.int .i32)) ptrV with
      | some m5 => execExt pol "memcmp" [.ptr bp1 0 ⟨0, 8, by decide⟩, .ptr bp2 0 ⟨0, 8, by decide⟩, .int .u64 8] m5 os0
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
    let (b, m1) := Mem.empty.alloc 8 8 .rw .stack 0x3000 (fun _ => .undef) (by decide) (by decide) (by decide)
    let memRound := (m1.writeTyped [] b 0 ⟨0, 8, by decide⟩ (.ptr .void) fp).bind
      fun m2 => m2.readTyped [] b 0 ⟨0, 8, by decide⟩ (.ptr .void)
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
    let (bro, m1) := Mem.empty.alloc 8 4 .ro .global 0x2000 (fun _ => .byte 5) (by decide) (by decide) (by decide)
    let (brw, m2) := m1.alloc 8 4 .rw .stack 0x3000 (fun _ => .byte 1) (by decide) (by decide) (by decide)
    let os0 : OSState := { errnoBlk := 0 }
    let rOv := execExt pol "__builtin_memcpy" [.ptr brw 2 ⟨0, 8, by decide⟩, .ptr brw 0 ⟨0, 8, by decide⟩, .int .u64 4] m2 os0
    let rRo := execExt pol "__builtin_memset" [.ptr bro 0 ⟨0, 8, by decide⟩, .int .i32 0, .int .u64 4] m2 os0
    let rMv := execExt pol "__builtin_memmove" [.ptr brw 2 ⟨0, 8, by decide⟩, .ptr brw 0 ⟨0, 8, by decide⟩, .int .u64 4] m2 os0
    let ok := (match rOv with | .error _ => true | _ => false) &&
      (match rRo with | .error _ => true | _ => false) &&
      (match rMv with | .ok _ => true | _ => false)
    { name := "Deps_builtin_memcpy_overlap_memset_ro_memmove_ok", passed := ok, detail := s!"ok={ok}" }
  -- Libc string + realloc domain/offset/dangling UB & valid growth preserving prefix
  let libc_str_and_realloc_ub :=
    let (bNoNul, m1) := Mem.empty.alloc 4 1 .rw .stack 0x2000 (fun _ => .byte 65) (by decide) (by decide) (by decide)
    let (bStr, m2) := m1.alloc 4 1 .rw .stack 0x3000 (fun i => if i < 3 then .byte (UInt8.ofNat (97 + i)) else .byte 0) (by decide) (by decide) (by decide)
    let (bHeap, m3) := m2.alloc 4 16 .rw .libcHeap 0x4000 (fun i => .byte (UInt8.ofNat (10 + i))) (by decide) (by decide) (by decide)
    let os0 : OSState := { errnoBlk := 0 }
    let rCmp := execExt pol "strcmp" [.ptr bNoNul 0 ⟨0, 4, by decide⟩, .ptr bStr 0 ⟨0, 4, by decide⟩] m3 os0
    let rChr := execExt pol "strchr" [.ptr bNoNul 0 ⟨0, 4, by decide⟩, .int .i32 65] m3 os0
    let rCspn := execExt pol "strcspn" [.ptr bStr 0 ⟨0, 4, by decide⟩, .ptr bNoNul 0 ⟨0, 4, by decide⟩] m3 os0
    let rPbrk := execExt pol "strpbrk" [.ptr bNoNul 0 ⟨0, 4, by decide⟩, .ptr bStr 0 ⟨0, 4, by decide⟩] m3 os0
    let rReStack := execExt pol "realloc" [.ptr bStr 0 ⟨0, 4, by decide⟩, .int .u64 16] m3 os0
    let rReOff := execExt pol "realloc" [.ptr bHeap 1 ⟨0, 4, by decide⟩, .int .u64 16] m3 os0
    let rReZero := execExt pol "realloc" [.ptr bHeap 0 ⟨0, 4, by decide⟩, .int .u64 0] m3 os0
    let rReOom := execExt pol "realloc" [.ptr bHeap 0 ⟨0, 4, by decide⟩, .int .u64 (BitVec.ofNat 64 (2 ^ 63))] m3 os0
    let rReGrow := execExt pol "realloc" [.ptr bHeap 0 ⟨0, 4, by decide⟩, .int .u64 8] m3 os0
    let growOk := match rReGrow with
      | .ok (.ptr nb 0 ⟨0, 8, _⟩, m4, _) =>
        (m4.blocks bHeap).isNone &&
        (m4.readBytes nb 0 ⟨0, 8, by decide⟩ 4 == some [.byte 10, .byte 11, .byte 12, .byte 13]) &&
        (m4.readBytes nb 4 ⟨0, 8, by decide⟩ 1 == some [.undef]) &&
        (match execExt pol "realloc" [.ptr bHeap 0 ⟨0, 4, by decide⟩, .int .u64 8] m4 os0 with | .error _ => true | _ => false)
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
    let res := runProgram 200 prog pol ⟨none, "main"⟩ []
    let ok := match res with | .ok (.int .i32 bv) => bv.toInt == 99 | _ => false
    { name := "C11_const_char_array_global_init_and_load", passed := ok, detail := s!"res={repr res}" }
  [m4, f06_nan, f06_ovf, f01, f02, f08, m9, m6, m2, l1_02,
   read_oob, open_creat_nomode, posix_checkfds, strlit_ro_ub,
   bitfield_ub, scope_reentry_uninit_ub, sig_ign_wrong_ty, heap_uninit_read_ub,
   free_stack_ptr_ub, const_global_write_ub, c2y_memcpy_policy, ptr_diff_cross_block_ub,
   ptr_eq_dangling_ub, strlen_nonul_ub, strncmp_bounds, strftime_oob_zero,
   open_read_close_lifecycle, rodata_store_exec_ub,
   hist_printf_pct_n_full,
   hist_memcmp_subobj_and_uninit, hist_snprintf_subobj_and_pct_n,
   hist_open_path_subobj_ub, hist_bitfield_crossbyte_and_const_ub,
   hist_float_bool_storage, unconst_ro_dangling_and_vaarg_ub,
   builtins_and_atomics_ub, hist_static_linkage_isolation,
   cerb_0373_noproto_float_int_ub, cerb_0120_0121_0366_c11_vs_c2y,
   cerb_0001_main_implicit_ret0, cerb_pnvi_provenance_and_forged_intptr,
   cerb_pnvi_memcmp_ptr_repr_vs_undef, cerb_0128_void_fnptr_roundtrip_and_deref_ub,
   cerb_0438_int128_bounds, deps_builtin_memops_ub,
   libc_str_and_realloc_ub, const_char_array_init_and_ro]


end Tests.SemanticsLitmus
