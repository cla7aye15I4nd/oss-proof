import Core.Syntax
import Semantics.Step

/-!
# Executable Reference Semantics, Litmus Suite & Clang Differential Harness (`Semantics.Exec`)

Engineering Guardrail #1:
- Implements a complete computable reference interpreter (`execStep`, `runProgram`)
  over `Core.IR` matching `Semantics.Step` (0 TCB);
- Ships unit Litmus tests for C11 UB and memory-safety classes (signed overflow,
  cross-allocator free, unbounded stack recursion, float-to-int overflow,
  `strftime` format UB, FD double-close, subobject bounds, strict fn-ptr calls);
- Ships synthetic differential test programs (`diffTestCases`) executed in BOTH
  `Semantics.Exec` AND native `clang -fsanitize=address,undefined` alongside the
  forward `tests/sem-diff/*.c` -> `c2lean --core` suite (`Tests.SemDiff`).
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
  let liveOrNull (v : Val) : Bool := match v with
    | .null => true
    | .ptr b o s => match m.blocks b with
      | some blk => decide (0 ≤ o.toInt ∧ s.lo ≤ o.toInt.toNat ∧ o.toInt.toNat ≤ s.hi ∧ s.hi ≤ blk.size)
      | none => false
    | _ => false
  match fn, args with
  | "malloc", [.int .u64 n] =>
    if hsz : n.toNat < ptrDiffLimit then
      let ba := nextBase m
      have hba : ba.toNat % 16 = 0 := by
        simp only [ba, nextBase, UInt64.toNat, UInt64.ofNat, BitVec.toNat_ofNat]
        omega
      let (bid, m') := m.alloc n.toNat 16 .rw .libcHeap ba (fun _ => .undef) hsz (by decide) hba
      .ok (.ptr bid 0 ⟨0, n.toNat, Nat.zero_le _⟩, m', os)
    else .ok (.null, m, os)
  | "calloc", [.int .u64 k, .int .u64 n] =>
    let tot := k.toNat * n.toNat
    if hsz : tot < ptrDiffLimit then
      let ba := nextBase m
      have hba : ba.toNat % 16 = 0 := by
        simp only [ba, nextBase, UInt64.toNat, UInt64.ofNat, BitVec.toNat_ofNat]
        omega
      let (bid, m') := m.alloc tot 16 .rw .libcHeap ba (fun _ => .byte 0) hsz (by decide) hba
      .ok (.ptr bid 0 ⟨0, tot, Nat.zero_le _⟩, m', os)
    else .ok (.null, m, os)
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
  | "strcmp", [.ptr b1 o1 s1, .ptr b2 o2 s2] =>
    match m.strlenAt b1 o1 s1, m.strlenAt b2 o2 s2 with
    | some l1, some l2 =>
      match (m.readBytes b1 o1 s1 (l1 + 1)).bind OS.allConcreteBytes,
            (m.readBytes b2 o2 s2 (l2 + 1)).bind OS.allConcreteBytes with
      | some bs1, some bs2 => .ok (.int .i32 (BitVec.ofInt 32 (OS.cmpBytes bs1 bs2).toInt), m, os)
      | _, _ => .error "strcmp uninit byte UB"
    | _, _ => .error "strcmp OOB or missing NUL"
  | "strchr", [.ptr b off sub, .int .i32 c] =>
    match m.strlenAt b off sub with
    | some len =>
      match (m.readBytes b off sub (len + 1)).bind OS.allConcreteBytes with
      | some bs =>
        let target := UInt8.ofNat (c.toNat % 256)
        match bs.findIdx? (· == target) with
        | some idx => .ok (.ptr b (Int64.ofInt (off.toInt + idx)) sub, m, os)
        | none => .ok (.null, m, os)
      | none => .error "strchr uninit byte UB"
    | none => .error "strchr OOB or missing NUL"
  | "strcspn", [.ptr b1 o1 s1, .ptr b2 o2 s2] =>
    match m.strlenAt b1 o1 s1, m.strlenAt b2 o2 s2 with
    | some l1, some l2 =>
      match (m.readBytes b1 o1 s1 l1).bind OS.allConcreteBytes,
            (m.readBytes b2 o2 s2 l2).bind OS.allConcreteBytes with
      | some bs1, some bs2 =>
        let idx := (bs1.findIdx? (fun c => bs2.contains c)).getD l1
        .ok (.int .u64 (BitVec.ofNat 64 idx), m, os)
      | _, _ => .error "strcspn uninit byte UB"
    | _, _ => .error "strcspn OOB or missing NUL"
  | "strpbrk", [.ptr b1 o1 s1, .ptr b2 o2 s2] =>
    match m.strlenAt b1 o1 s1, m.strlenAt b2 o2 s2 with
    | some l1, some l2 =>
      match (m.readBytes b1 o1 s1 l1).bind OS.allConcreteBytes,
            (m.readBytes b2 o2 s2 l2).bind OS.allConcreteBytes with
      | some bs1, some bs2 =>
        match bs1.findIdx? (fun c => bs2.contains c) with
        | some idx => .ok (.ptr b1 (Int64.ofInt (o1.toInt + idx)) s1, m, os)
        | none => .ok (.null, m, os)
      | _, _ => .error "strpbrk uninit byte UB"
    | _, _ => .error "strpbrk OOB or missing NUL"
  | "realloc", [.null, .int .u64 n] =>
    if hsz : n.toNat < ptrDiffLimit then
      let ba := nextBase m
      have hba : ba.toNat % 16 = 0 := by simp only [ba, nextBase, UInt64.toNat, UInt64.ofNat, BitVec.toNat_ofNat]; omega
      let (bid, m') := m.alloc n.toNat 16 .rw .libcHeap ba (fun _ => .undef) hsz (by decide) hba
      .ok (.ptr bid 0 ⟨0, n.toNat, Nat.zero_le _⟩, m', os)
    else .ok (.null, m, os)
  | "realloc", [.ptr b off _, .int .u64 n] =>
    if off.toInt != 0 then .error "realloc non-zero offset"
    else if n.toNat == 0 then .error "realloc(non-null, 0) C23 UB"
    else match m.blocks b with
      | some blk =>
        if blk.domain != .libcHeap then .error "realloc non-heap pointer"
        else if hsz : n.toNat < ptrDiffLimit then
          match m.freeInDomain b .libcHeap with
          | none => .error "realloc free failed"
          | some m1 =>
            let ba := nextBase m1
            have hba : ba.toNat % 16 = 0 := by simp only [ba, nextBase, UInt64.toNat, UInt64.ofNat, BitVec.toNat_ofNat]; omega
            let (bid, m2) := m1.alloc n.toNat 16 .rw .libcHeap ba (fun i => if i < blk.size then blk.bytes i else .undef) hsz (by decide) hba
            .ok (.ptr bid 0 ⟨0, n.toNat, Nat.zero_le _⟩, m2, os)
        else .ok (.null, m, os)
      | none => .error "realloc dangling pointer"
  | "memcpy", [dst, src, .int .u64 n] | "__builtin_memcpy", [dst, src, .int .u64 n] =>
    if n.toNat == 0 && pol.allowC2yZeroLen then
      if liveOrNull dst && liveOrNull src then .ok (dst, m, os)
      else .error "memcpy zero-len non-live pointer"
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
  | "memmove", [.ptr bd od sd, .ptr bs os_ ss, .int .u64 n]
  | "__builtin_memmove", [.ptr bd od sd, .ptr bs os_ ss, .int .u64 n] =>
    match m.readBytes bs os_ ss n.toNat with
    | none => .error "memmove src OOB"
    | some bs =>
      match m.writeBytes bd od sd bs with
      | none => .error "memmove dst OOB or RO"
      | some m' => .ok (.ptr bd od sd, m', os)
  | "memset", [.ptr bd od sd, .int .i32 c, .int .u64 n]
  | "__builtin_memset", [.ptr bd od sd, .int .i32 c, .int .u64 n] =>
    let bs := List.replicate n.toNat (.byte (UInt8.ofNat (c.toNat % 256)))
    match m.writeBytes bd od sd bs with
    | some m' => .ok (.ptr bd od sd, m', os)
    | none => .error "memset OOB or RO"
  | "strncmp", [.ptr b1 o1 s1, .ptr b2 o2 s2, .int .u64 n] =>
    let scanStr (b : BlockId) (o : Int64) (s : SubObj) (lim : Nat) : Option (List UInt8) :=
      let rec go (i : Nat) (acc : List UInt8) : Option (List UInt8) :=
        if i ≥ lim then some acc.reverse
        else match m.readBytes b (Int64.ofInt (o.toInt + i)) s 1 with
          | some [.byte 0] => some ((0 : UInt8) :: acc).reverse
          | some [.byte c] => go (i + 1) (c :: acc)
          | _ => none
      termination_by lim - i
      go 0 []
    match scanStr b1 o1 s1 n.toNat, scanStr b2 o2 s2 n.toNat with
    | some bs1, some bs2 => .ok (.int .i32 (BitVec.ofInt 32 (OS.cmpBytes bs1 bs2).toInt), m, os)
    | _, _ => .error "strncmp OOB or undef"
  | "close", [.int .i32 fd] =>
    let fd32 : Int32 := Int32.ofInt fd.toInt
    if fd32 ∈ os.openFds then
      .ok (.int .i32 0, m, { os with openFds := os.openFds.erase fd32 })
    else .error "double/invalid close(fd)"
  | "open", .ptr b off sub :: .int .i32 flags :: rest =>
    match m.strlenAt b off sub with
    | none => .error "open path not a valid C string"
    | some _ =>
      let modeOk := !OS.openNeedsMode flags || match rest with
        | .int .i32 _ :: _ | .int .u32 _ :: _ => true
        | _ => false
      if !modeOk then .error "open with O_CREAT/O_TMPFILE missing mode argument"
      else
        let rec pickFd (cand : Nat) (fuel : Nat) : Int32 :=
          match fuel with
          | 0 => -1
          | f + 1 =>
            let fd : Int32 := Int32.ofInt cand
            if fd ∈ os.openFds then pickFd (cand + 1) f else fd
        let newFd := pickFd 3 256
        let os' := if newFd == -1 then os else { os with openFds := newFd :: os.openFds }
        .ok (.int .i32 (BitVec.ofInt 32 newFd.toInt), m, os')
  | "read", [.int .i32 fd, .ptr b off sub, .int .u64 cnt] =>
    let fd32 : Int32 := Int32.ofInt fd.toInt
    if fd32 ∉ os.openFds then .error "read on closed/invalid fd"
    else match m.blocks b with
      | some blk =>
        if blk.perm != .rw || !Mem.inSubBounds blk sub off cnt.toNat then
          .error "read buffer OOB or RO"
        else .ok (.int .i64 0, m, os)
      | none => .error "read on dead block"
  | "strftime", [.ptr bd od sd, .int .u64 maxSz, .ptr bf of_ sf, .ptr bt ot st] =>
    if maxSz.toNat == 0 then .error "strftime maxSz == 0"
    else match m.blocks bd, m.strlenAt bf of_ sf, m.readBytes bt ot st 56 with
      | some blk, some flen, some _ =>
        if blk.perm != .rw || !Mem.inSubBounds blk sd od maxSz.toNat then
          .error "strftime dst buffer OOB or RO"
        else match m.readBytes bf of_ sf flen >>= OS.allConcreteBytes with
          | some fmtBs =>
            if !OS.validStrftimeFmt fmtBs then .error "strftime invalid format specifier"
            else match m.writeBytes bd od sd [.byte 0] with
              | some m' => .ok (.int .u64 0, m', os)
              | none => .error "strftime write failed"
          | none => .error "strftime fmt undef"
      | _, _, _ => .error "strftime invalid arg"
  | "fcntl", [.int .i32 _, .int .i32 cmd] =>
    if cmd == 1 then .ok (.int .i32 0, m, os)
    else .error "unmodeled fcntl cmd"
  | "signal", [.int .i32 _, .fnPtr sym sig] =>
    if sym == ⟨some "__posix__", "SIG_IGN"⟩ && sig.unqual == .fnPtr .void [.int .i32] false then
      .ok (.null, m, os)
    else .error "unmodeled signal handler"
  | "__c11_atomic_init", [.ptr b off sub, .int .u32 v] =>
    match m.writeTyped [] b off sub (.int .u32) (.int .u32 v) with
    | some m' => .ok (.void, m', os)
    | none => .error "__c11_atomic_init UB"
  | "__c11_atomic_load", [.ptr b off sub, .int .i32 _] =>
    match m.readTyped [] b off sub (.int .u32) with
    | some (.int .u32 v) => .ok (.int .u32 v, m, os)
    | _ => .error "__c11_atomic_load UB"
  | "__c11_atomic_fetch_add", [.ptr b off sub, .int .u32 dv, .int .i32 _] =>
    match m.readTyped [] b off sub (.int .u32) with
    | some (.int .u32 old) =>
      match m.writeTyped [] b off sub (.int .u32) (.int .u32 (old + dv)) with
      | some m' => .ok (.int .u32 old, m', os)
      | none => .error "__c11_atomic_fetch_add write UB"
    | _ => .error "__c11_atomic_fetch_add read UB"
  | "__c11_atomic_fetch_sub", [.ptr b off sub, .int .u32 dv, .int .i32 _] =>
    match m.readTyped [] b off sub (.int .u32) with
    | some (.int .u32 old) =>
      match m.writeTyped [] b off sub (.int .u32) (.int .u32 (old - dv)) with
      | some m' => .ok (.int .u32 old, m', os)
      | none => .error "__c11_atomic_fetch_sub write UB"
    | _ => .error "__c11_atomic_fetch_sub read UB"
  | "memcmp", [p1, p2, .int .u64 n] =>
    if n.toNat == 0 && pol.allowC2yZeroLen then
      if liveOrNull p1 && liveOrNull p2 then .ok (.int .i32 0, m, os)
      else .error "memcmp zero-len dangling ptr UB"
    else match p1, p2 with
      | .ptr b1 o1 s1, .ptr b2 o2 s2 =>
        match m.readBytes b1 o1 s1 n.toNat, m.readBytes b2 o2 s2 n.toNat with
        | some r1, some r2 =>
          match OS.memBytesConcrete m r1, OS.memBytesConcrete m r2 with
          | some bs1, some bs2 => .ok (.int .i32 (BitVec.ofInt 32 (OS.cmpBytes bs1 bs2).toInt), m, os)
          | _, _ => .error "memcmp uninitialized byte UB"
        | _, _ => .error "memcmp OOB UB"
      | _, _ => .error "memcmp invalid pointer UB"
  | "snprintf", dst :: .int .u64 maxSz :: .ptr bf of_ sf :: _ =>
    match m.strlenAt bf of_ sf with
    | none => .error "snprintf format missing NUL or OOB UB"
    | some flen =>
      match (m.readBytes bf of_ sf flen).bind OS.allConcreteBytes with
      | none => .error "snprintf format unreadable UB"
      | some fmtBs =>
        if OS.hasPctN fmtBs then .error "snprintf %n format UB"
        else if maxSz.toNat == 0 then
          if liveOrNull dst then .ok (.int .i32 (BitVec.ofNat 32 flen), m, os)
          else .error "snprintf size=0 dangling dst UB"
        else match dst with
          | .ptr bd od sd =>
            match m.blocks bd with
            | some blk =>
              if blk.perm == .rw && Mem.inSubBounds blk sd od maxSz.toNat then
                let outLen := min flen (maxSz.toNat - 1)
                let outBs := (fmtBs.take outLen).map MemByte.byte ++ [.byte 0]
                match m.writeBytes bd od sd outBs with
                | some m' => .ok (.int .i32 (BitVec.ofNat 32 flen), m', os)
                | none => .error "snprintf write UB"
              else .error "snprintf dst OOB/RO UB"
            | none => .error "snprintf dangling dst UB"
          | _ => .error "snprintf NULL dst with size>0 UB"
  | "__builtin_ctz", [.int .u32 x] =>
    if x.toNat == 0 then .error "__builtin_ctz(0) UB"
    else .ok (.int .i32 (BitVec.ofNat 32 (((List.range 32).find? (fun i => ((x.toNat >>> i) &&& 1) == 1)).getD 0)), m, os)
  | "__builtin_ctzl", [.int .u64 x] | "__builtin_ctzll", [.int .u64 x] =>
    if x.toNat == 0 then .error s!"{fn}(0) UB"
    else .ok (.int .i32 (BitVec.ofNat 32 (((List.range 64).find? (fun i => ((x.toNat >>> i) &&& 1) == 1)).getD 0)), m, os)
  | "__builtin_clz", [.int .u32 x] =>
    if x.toNat == 0 then .error "__builtin_clz(0) UB"
    else .ok (.int .i32 (BitVec.ofNat 32 (((List.range 32).find? (fun i => ((x.toNat >>> (31 - i)) &&& 1) == 1)).getD 0)), m, os)
  | "__builtin_clzl", [.int .u64 x] | "__builtin_clzll", [.int .u64 x] =>
    if x.toNat == 0 then .error s!"{fn}(0) UB"
    else .ok (.int .i32 (BitVec.ofNat 32 (((List.range 64).find? (fun i => ((x.toNat >>> (63 - i)) &&& 1) == 1)).getD 0)), m, os)
  | "__builtin_popcountl", [.int .u64 x] =>
    let c := ((List.range 64).filter (fun i => ((x.toNat >>> i) &&& 1) == 1)).length
    .ok (.int .i32 (BitVec.ofNat 32 c), m, os)
  | "__builtin_bswap64", [.int .u64 x] =>
    let swapped := (List.range 8).foldl (fun acc i => acc ||| (((x.toNat >>> (8 * i)) &&& 0xFF) <<< (8 * (7 - i)))) 0
    .ok (.int .u64 (BitVec.ofNat 64 swapped), m, os)
  | "__builtin_add_overflow", [.int k1 a, .int k2 b, .ptr blk off sub]
  | "__builtin_sub_overflow", [.int k1 a, .int k2 b, .ptr blk off sub]
  | "__builtin_mul_overflow", [.int k1 a, .int k2 b, .ptr blk off sub] =>
    if h : k1 = k2 then
      let b' : BitVec k1.bits := h ▸ b
      let av : Int := if k1.signed then a.toInt else (a.toNat : Int)
      let bv : Int := if k1.signed then b'.toInt else (b'.toNat : Int)
      let res : Int := if fn == "__builtin_add_overflow" then av + bv else if fn == "__builtin_sub_overflow" then av - bv else av * bv
      match m.writeTyped [] blk off sub (.int k1) (.int k1 (BitVec.ofInt k1.bits res)) with
      | some m' => .ok (.bool (!k1.inRange res), m', os)
      | none => .error s!"{fn} write UB"
    else .error s!"{fn} mismatched int kinds"
  | "__builtin_expect", [.int .i64 e, .int .i64 _] => .ok (.int .i64 e, m, os)
  | "__builtin_prefetch", _ => .ok (.void, m, os)
  | "__builtin_constant_p", [_] => .ok (.int .i32 0, m, os)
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
      | .switchBreak :: items =>
        .ok (.running .skip ({ fr with rest := items } :: rest) globals m os)
      | .exitScope blks names prevLoc prevAddr prevTys :: items =>
        .ok (.running .skip
          ({ fr with
             locals := Eval.restoreScopeLocals names prevLoc fr.locals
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
          | caller :: rs =>
            if fr.retDst?.isSome then .error "void function fell off end with non-none retDst"
            else .ok (.running .skip (caller :: rs) globals m' os)
        else if rest.isEmpty && fr.fnSym == ⟨none, "main"⟩ && fr.retTy == .int .i32 then
          .ok (.returned (.int .i32 0) (m.freeStack fr.stackBlks).popFrame os)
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
             locals := fr.locals.filter (fun p => !((decls.map (·.name)).contains p.1))
             localTys := decls.map (fun d => (d.name, d.ty)) ++ fr.localTys
             addrLocals := addr'
             stackBlks := newBlks ++ fr.stackBlks
             rest := .exitScope newBlks (decls.map (·.name)) fr.locals fr.addrLocals fr.localTys :: fr.rest } :: rest)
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
    | .loadBitfield dst base tag fld =>
      match Eval.evalExpr pol prog fr.locals fr.addrLocals globals m base, fieldLayout? prog.tags tag fld with
      | some (.ptr b off sub), some fl =>
        match m.readBitfield b off sub fl with
        | none => .error s!"loadBitfield UB in `{dst}` ({tag}.{fld})"
        | some v =>
          match Eval.setLocalTyped fr.localTys fr.locals dst v with
          | none => .error s!"loadBitfield cast UB in `{dst}`"
          | some loc' => .ok (.running .skip ({ fr with locals := loc' } :: rest) globals m os)
      | _, _ => .error s!"loadBitfield bad base or missing field `{tag}.{fld}`"
    | .storeBitfield base tag fld val =>
      match Eval.evalExpr pol prog fr.locals fr.addrLocals globals m base,
            fieldLayout? prog.tags tag fld,
            Eval.evalExpr pol prog fr.locals fr.addrLocals globals m val with
      | some (.ptr b off sub), some fl, some v =>
        match Eval.evalCast fl.ty v with
        | none => .error s!"storeBitfield cast UB ({tag}.{fld})"
        | some v' =>
          match m.writeBitfield b off sub fl v' with
          | none => .error s!"storeBitfield memory UB ({tag}.{fld})"
          | some m' => .ok (.running .skip (fr :: rest) globals m' os)
      | _, _, _ => .error s!"storeBitfield bad base/field/val `{tag}.{fld}`"
    | .switchStmt cond cases =>
      match (Eval.evalExpr pol prog fr.locals fr.addrLocals globals m cond).bind Eval.valAsInt? with
      | some (_, iv) =>
        .ok (.running (Eval.selectSwitchCase iv cases) ({ fr with rest := .switchBreak :: fr.rest } :: rest) globals m os)
      | none => .error "switch condition UB"
    | .switchCase _ _ _ => .error "bare switchCase outside switch"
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
      match Eval.unwindBreak fr.rest fr.locals fr.addrLocals fr.localTys with
      | some (items, blks, loc', addr', tys') =>
        .ok (.running .skip
          ({ fr with
             locals := loc'
             addrLocals := addr'
             localTys := tys'
             stackBlks := fr.stackBlks.filter (fun b => !(blks.contains b))
             rest := items } :: rest)
          globals (m.freeStack blks) os)
      | none => .error "break outside loop"
    | .continueStmt =>
      match Eval.unwindContinue fr.rest fr.locals fr.addrLocals fr.localTys with
      | some (c, b, items, blks, loc', addr', tys') =>
        .ok (.running (.whileLoop c b)
          ({ fr with
             locals := loc'
             addrLocals := addr'
             localTys := tys'
             stackBlks := fr.stackBlks.filter (fun b => !(blks.contains b))
             rest := items } :: rest)
          globals (m.freeStack blks) os)
      | none => .error "continue outside loop"
    | .labelStmt _ b => .ok (.running b (fr :: rest) globals m os)
    | .gotoStmt lbl =>
      match (prog.findFn? fr.fnSym).bind (fun fn => Eval.findLabel lbl fn.body []) with
      | some (target, k') =>
        let (blks, loc', addr', tys') := Eval.unwindAllScopes fr.rest fr.locals fr.addrLocals fr.localTys
        .ok (.running target
          ({ fr with
             locals := loc'
             addrLocals := addr'
             localTys := tys'
             stackBlks := fr.stackBlks.filter (fun b => !(blks.contains b))
             rest := k' } :: rest)
          globals (m.freeStack blks) os)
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

/-- Populate `.rodata` string pool in `m` for every string literal in `prog`. -/
def initStrPool (m : Mem) : List (List UInt8) → Mem
  | [] => m
  | bs :: rest =>
    if (m.strPool bs).isSome then initStrPool m rest
    else if hsz : bs.length + 1 < ptrDiffLimit then
      let ba : UInt64 := UInt64.ofNat ((m.nextBlock + 1) * 4096)
      have hba : ba.toNat % 1 = 0 := Nat.mod_one _
      let bytesFn : Nat → MemByte := fun i =>
        if h : i < bs.length then .byte (bs[i]'h)
        else if i == bs.length then .byte 0 else .undef
      let (bid, m1) := m.alloc (bs.length + 1) 1 .ro .global ba bytesFn hsz (by decide) hba
      let m2 : Mem := { m1 with strPool := fun s => if s == bs then some bid else m1.strPool s }
      initStrPool m2 rest
    else initStrPool m rest

/-- Allocate and zero-initialize program + `<stdio.h>` globals into `(globals, m)`. -/
def initGlobals (tags : TypeEnv) (m : Mem) (env : GlobalAddrEnv) :
    List GlobalDef → GlobalAddrEnv × Mem
  | [] => (env, m)
  | g :: rest =>
    let sz := max 1 (sizeofTy tags g.ty)
    let al := max 1 (alignofTy tags g.ty)
    let ba : UInt64 := UInt64.ofNat ((m.nextBlock + 1) * 4096)
    if hsz : sz < ptrDiffLimit then
      if hal : 0 < al then
        if hba : ba.toNat % al = 0 then
          let perm : Perm := if g.isConst then .ro else .rw
          let initFn : Nat → MemByte := match g.initBytes? with
            | none => fun _ => .byte 0
            | some bs => fun i => .byte (bs.getD i 0)
          let (bid, m1) := m.alloc sz al perm .global ba initFn hsz hal hba
          initGlobals tags m1 ((g.sym, bid, g.ty) :: env) rest
        else initGlobals tags m env rest
      else initGlobals tags m env rest
    else initGlobals tags m env rest

/-- Pass 2 of global initialization: populate structured `GlobalInit` bytes (including const globals). -/
def applyGlobalInits (prog : Program) (globals : GlobalAddrEnv) (m : Mem) : List GlobalDef → Option Mem
  | [] => some m
  | g :: rest =>
    match g.init?, globals.lookup g.sym with
    | some gi, some (bid, _) =>
      match Eval.evalGlobalInit prog globals m g.ty gi, hblk : m.blocks bid with
      | some bs, some blk =>
        let blk' : Block := { blk with bytes := fun i => if i < blk.size then bs.getD i (.byte 0) else blk.bytes i }
        let m' : Mem := {
          blocks := fun x => if x == bid then some blk' else m.blocks x
          nextBlock := m.nextBlock
          fresh := by
            intro x hx
            have hne : (x == bid) = false := beq_false_of_ne (by
              intro hxb; subst hxb; rw [m.fresh x hx] at hblk; cases hblk)
            simp [hne, m.fresh x hx]
          stackDepth := m.stackDepth
          maxStackDepth := m.maxStackDepth
          strPool := m.strPool }
        applyGlobalInits prog globals m' rest
      | _, _ => none
    | _, _ => applyGlobalInits prog globals m rest

/-- Run a Core-IR program for up to `fuel` steps. -/
def runProgram (fuel : Nat) (prog : Program) (pol : SemPolicy) (fnSym : SymRef)
    (args : List Val) (maxStackDepth : Nat := 128) : ExecResult :=
  match prog.findFn? fnSym with
  | none => .ub s!"entry function `{fnSym.name}` not found"
  | some fn =>
    let m0 := Mem.empty maxStackDepth
    let (ebid, m1) := m0.alloc 4 4 .rw .global 0x1000 (fun _ => .byte 0) (by decide) (by decide) (by decide)
    let m2 := initStrPool m1 (Core.collectProgStrs prog)
    let allG := Core.allInitGlobals prog
    let (globals, m3a) := initGlobals prog.tags m2 [] allG
    match applyGlobalInits prog globals m3a allG with
    | none => .ub "global initializer UB"
    | some m3 =>
      let os0 : OSState := { errnoBlk := ebid }
      match entryState prog fn globals m3 os0 args with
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

/-! ### `curl` & Dependency Corner-Case Differential Programs -/

-- Unary negation of `INT32_MIN` (`-INT32_MIN`) is signed overflow UB
c_tu diffNegIntMinUBTU "diff_neg_intmin_ub.c" {
  c_fn int main() {
    int x = -2147483647;
    x = x - 1;
    int y = neg x;
    return y;
  }
}

-- Unsigned `size_t` wraparound (`0ULL - 1ULL == SIZE_MAX`, `SIZE_MAX + 1 == 0`) is defined in C99
c_tu diffU64WrapOkTU "diff_u64_wrap_ok.c" {
  c_fn int main() {
    size_t z = (size_t)0;
    size_t m = z - (size_t)1;
    size_t w = m + (size_t)1;
    int ok1 = m > (size_t)100;
    int ok2 = w == (size_t)0;
    return ok1 + ok2;
  }
}

-- Usual arithmetic conversions: `int (-1) < uint (1)` converts `-1` to `UINT_MAX`, so result is `0`!
c_tu diffUsualArithSignUnsignTU "diff_usual_arith_su.c" {
  c_fn int main() {
    int a = -1;
    uint b = (uint)1;
    int r = a < b;
    return r;
  }
}

-- C99 integer promotion: `(signed char)(-128) / -1` promotes to `int`, yielding `+128` (NOT UB!)
c_tu diffI8PromoOkTU "diff_i8_promo_ok.c" {
  c_fn int main() {
    schar a = (schar)(-128);
    int r = a / -1;
    return r - 100;
  }
}

-- Shift amount >= bit-width (`1 << 32`) is UB
c_tu diffShiftWidthUBTU "diff_shift_width_ub.c" {
  c_fn int main() {
    int x = 1;
    int s = 32;
    int y = x << s;
    return y;
  }
}

-- Negative shift amount (`1 << -1`) is UB
c_tu diffShiftNegAmtUBTU "diff_shift_neg_amt_ub.c" {
  c_fn int main() {
    int x = 1;
    int s = -1;
    int y = x << s;
    return y;
  }
}

-- Signed left-shift overflow (`0x7fffffff << 1`) is UB
c_tu diffShiftSignedOvfUBTU "diff_shift_signed_ovf_ub.c" {
  c_fn int main() {
    int x = 2147483647;
    int y = x << 1;
    return y;
  }
}

-- Arithmetic right shift of negative `int` (`(-8) >> 1 == -4`) on x86-64 LP64
c_tu diffShiftArithRightOkTU "diff_shift_arith_right_ok.c" {
  c_fn int main() {
    int x = -8;
    int y = x >> 1;
    return y + 10;
  }
}

-- `goto` into a `while` loop preserves subsequent loop iterations
c_tu diffGotoLoopPreservesTU "diff_goto_loop_preserves.c" {
  c_fn int main() {
    int i = 0;
    int s = 0;
    goto body;
    while (i < 4) {
      body: i = i + 1;
      s = s + i;
    }
    return s;
  }
}

-- Heap lifecycle: `malloc`, `calloc` zero-init, `free`, `free(NULL)`
c_tu diffHeapOkTU "diff_heap_ok.c"
  include "<stdlib.h>"
  extern void *malloc(size_t);
  extern void *calloc(size_t, size_t);
  extern void free(void *);
{
  c_fn int main() {
    void *raw = malloc((size_t)16);
    char *p = (char *)raw;
    *(char)p = (char)42;
    void *zraw = calloc((size_t)4, (size_t)4);
    int *zp = (int *)zraw;
    int z0 = *(int)zp;
    char c0 = *(char)p;
    free(raw);
    free(zraw);
    free(NULL);
    return (int)c0 + z0;
  }
}

-- Heap buffer overflow (1 byte past `malloc(4)`) is UB
c_tu diffHeapOobUBTU "diff_heap_oob_ub.c"
  include "<stdlib.h>"
  extern void *malloc(size_t);
  extern void free(void *);
{
  c_fn int main() {
    void *raw = malloc((size_t)4);
    char *p = (char *)raw;
    char *oob = ptr_add(p, char, 4);
    *(char)oob = (char)1;
    free(raw);
    return 0;
  }
}

-- Heap use-after-free read is UB
c_tu diffHeapUafUBTU "diff_heap_uaf_ub.c"
  include "<stdlib.h>"
  extern void *malloc(size_t);
  extern void free(void *);
{
  c_fn int main() {
    void *raw = malloc((size_t)4);
    char *p = (char *)raw;
    *(char)p = (char)7;
    free(raw);
    char v = *(char)p;
    return (int)v;
  }
}

-- Heap double-free is UB
c_tu diffHeapDoubleFreeUBTU "diff_heap_double_free_ub.c"
  include "<stdlib.h>"
  extern void *malloc(size_t);
  extern void free(void *);
{
  c_fn int main() {
    void *raw = malloc((size_t)8);
    free(raw);
    free(raw);
    return 0;
  }
}

-- Freeing non-zero interior pointer (`free(p + 1)`) is UB
c_tu diffHeapInteriorFreeUBTU "diff_heap_interior_free_ub.c"
  include "<stdlib.h>"
  extern void *malloc(size_t);
  extern void free(void *);
{
  c_fn int main() {
    void *raw = malloc((size_t)8);
    char *p = (char *)raw;
    char *mid = ptr_add(p, char, 1);
    free((void *)mid);
    return 0;
  }
}

-- `curlx_strcopy` + `memmove` overlap + `strlen` + `strncmp` early-NUL termination
c_tu diffStrBufOpsOkTU "diff_str_buf_ops_ok.c"
  include "<stdlib.h>"
  include "<string.h>"
  extern void *malloc(size_t);
  extern void free(void *);
  extern void *memcpy(void *, const void *, size_t);
  extern void *memmove(void *, const void *, size_t);
  extern void *memset(void *, int, size_t);
  extern size_t strlen(const char *);
  extern int strncmp(const char *, const char *, size_t);
{
  c_fn int main() {
    void *raw = malloc((size_t)16);
    char *buf = (char *)raw;
    memset(raw, 0, (size_t)16);
    memcpy(raw, (const void *)"hello", (size_t)5);
    char *dst1 = ptr_add(buf, char, 1);
    memmove((void *)dst1, (const void *)buf, (size_t)4);
    size_t len = strlen((const char *)buf);
    int cmp = strncmp("ab", "ac", (size_t)100);
    int ok = (len == (size_t)5) + (cmp < 0);
    free(raw);
    return ok;
  }
}

-- Overlapping `memcpy` is UB (caught by BOTH `Semantics.Exec` and Clang ASan!)
c_tu diffMemcpyOverlapUBTU "diff_memcpy_overlap_ub.c"
  include "<stdlib.h>"
  include "<string.h>"
  extern void *malloc(size_t);
  extern void free(void *);
  extern void *memcpy(void *, const void *, size_t);
  extern void *memset(void *, int, size_t);
{
  c_fn int main() {
    void *raw = malloc((size_t)16);
    memset(raw, 65, (size_t)16);
    char *p = (char *)raw;
    char *p1 = ptr_add(p, char, 1);
    memcpy((void *)p1, (const void *)p, (size_t)4);
    free(raw);
    return 0;
  }
}

-- NULL pointer dereference is UB
c_tu diffNullDerefUBTU "diff_null_deref_ub.c" {
  c_fn int main() {
    int *p = (int *)NULL;
    int v = *(int)p;
    return v;
  }
}

-- `ptr_diff` within same heap buffer + one-past-end pointer formation (without deref)
c_tu diffPtrDiffOnePastOkTU "diff_ptr_diff_one_past_ok.c"
  include "<stdlib.h>"
  extern void *malloc(size_t);
  extern void free(void *);
{
  c_fn int main() {
    void *raw = malloc((size_t)16);
    int *base = (int *)raw;
    int *endp = ptr_add(base, int, 4);
    long d = ptr_diff(endp, base, int);
    free(raw);
    return (int)d;
  }
}

end DiffCPrograms

-- Raw Core-IR differential test TUs (testing 64-bit literals, `Stmt.scope`, `struct timeval`, globals)

def diffI64MinDivUBTU : TranslationUnit where
  tuId := "diff_i64_min_div_ub.c"
  cFile := "diff_i64_min_div_ub.c"
  fns := [{
    sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false
    locals := [⟨"x", .int .i64, false⟩, ⟨"y", .int .i64, false⟩, ⟨"z", .int .i64, false⟩]
    body := .seq (.setLocal "x" (.binary .sub (.intLit .i64 (-9223372036854775807)) (.intLit .i64 1) (.int .i64)))
      (.seq (.setLocal "y" (.intLit .i64 (-1)))
        (.seq (.setLocal "z" (.binary .div (.var "x" (.int .i64)) (.var "y" (.int .i64)) (.int .i64)))
          (.returnStmt (some (.cast (.int .i32) (.var "z" (.int .i64)))))))
  }]

def diffI64MinModUBTU : TranslationUnit where
  tuId := "diff_i64_min_mod_ub.c"
  cFile := "diff_i64_min_mod_ub.c"
  fns := [{
    sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false
    locals := [⟨"x", .int .i64, false⟩, ⟨"y", .int .i64, false⟩, ⟨"z", .int .i64, false⟩]
    body := .seq (.setLocal "x" (.binary .sub (.intLit .i64 (-9223372036854775807)) (.intLit .i64 1) (.int .i64)))
      (.seq (.setLocal "y" (.intLit .i64 (-1)))
        (.seq (.setLocal "z" (.binary .mod (.var "x" (.int .i64)) (.var "y" (.int .i64)) (.int .i64)))
          (.returnStmt (some (.cast (.int .i32) (.var "z" (.int .i64)))))))
  }]

def diffScopeShadowTU : TranslationUnit where
  tuId := "diff_scope_shadow.c"
  cFile := "diff_scope_shadow.c"
  fns := [{
    sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false
    locals := [⟨"x", .int .i32, false⟩, ⟨"y", .int .i32, false⟩]
    body := .seq (.setLocal "x" (.intLit .i32 10))
      (.seq (.setLocal "y" (.intLit .i32 0))
        (.seq (.scope [⟨"x", .int .i32, false⟩]
          (.seq (.setLocal "x" (.intLit .i32 99))
            (.setLocal "y" (.var "x" (.int .i32)))))
          (.returnStmt (some (.binary .add (.var "x" (.int .i32)) (.var "y" (.int .i32)) (.int .i32))))))
  }]

def diffGotoOutOfScopeUBTU : TranslationUnit where
  tuId := "diff_goto_out_of_scope_ub.c"
  cFile := "diff_goto_out_of_scope_ub.c"
  fns := [{
    sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false
    locals := [⟨"p", .ptr (.int .i32), false⟩, ⟨"v", .int .i32, false⟩]
    body := .seq (.setLocal "p" (.nullPtr (.int .i32)))
      (.seq (.scope [⟨"x", .int .i32, true⟩]
        (.seq (.store (.addrOfLocal "x" (.int .i32)) (.int .i32) (.intLit .i32 42))
          (.seq (.setLocal "p" (.addrOfLocal "x" (.int .i32)))
            (.gotoStmt "out"))))
        (.labelStmt "out"
          (.seq (.load "v" (.var "p" (.ptr (.int .i32))) (.int .i32))
            (.returnStmt (some (.var "v" (.int .i32)))))))
  }]

def diffCurlTimediffTU : TranslationUnit where
  tuId := "diff_curl_timediff.c"
  cFile := "diff_curl_timediff.c"
  includes := ["<sys/time.h>"]
  tags := [{
    tag := "timeval", isUnion := false, size := 16, align := 8
    fields := [⟨"tv_sec", 0, .int .i64, none⟩, ⟨"tv_usec", 8, .int .i64, none⟩]
  }]
  fns := [
    { sym := ⟨some "diff_curl_timediff.c", "mstotv"⟩
      retTy := .ptr (.structTy "timeval")
      params := [("tv", .ptr (.structTy "timeval")), ("ms", .int .i64)]
      variadic := false, locals := []
      body := .seq (.ifElse (.unary .logNot (.var "tv" (.ptr (.structTy "timeval"))) (.int .i32))
          (.returnStmt (some (.nullPtr (.structTy "timeval")))) .skip)
        (.seq (.ifElse (.binary .lt (.var "ms" (.int .i64)) (.intLit .i64 0) (.int .i32))
            (.returnStmt (some (.nullPtr (.structTy "timeval")))) .skip)
          (.seq (.ifElse (.binary .gt (.var "ms" (.int .i64)) (.intLit .i64 0) (.int .i32))
              (.seq (.store (.fieldAddr (.var "tv" (.ptr (.structTy "timeval"))) "timeval" "tv_sec")
                  (.int .i64) (.binary .div (.var "ms" (.int .i64)) (.intLit .i64 1000) (.int .i64)))
                (.store (.fieldAddr (.var "tv" (.ptr (.structTy "timeval"))) "timeval" "tv_usec")
                  (.int .i64) (.binary .mul (.binary .mod (.var "ms" (.int .i64)) (.intLit .i64 1000) (.int .i64))
                    (.intLit .i64 1000) (.int .i64))))
              (.seq (.store (.fieldAddr (.var "tv" (.ptr (.structTy "timeval"))) "timeval" "tv_sec")
                  (.int .i64) (.intLit .i64 0))
                (.store (.fieldAddr (.var "tv" (.ptr (.structTy "timeval"))) "timeval" "tv_usec")
                  (.int .i64) (.intLit .i64 0))))
            (.returnStmt (some (.var "tv" (.ptr (.structTy "timeval"))))))) }
  , { sym := ⟨some "diff_curl_timediff.c", "tvtoms"⟩
      retTy := .int .i64
      params := [("tv", .ptr (.structTy "timeval"))]
      variadic := false
      locals := [⟨"s", .int .i64, false⟩, ⟨"u", .int .i64, false⟩]
      body := .seq (.load "s" (.fieldAddr (.var "tv" (.ptr (.structTy "timeval"))) "timeval" "tv_sec") (.int .i64))
        (.seq (.load "u" (.fieldAddr (.var "tv" (.ptr (.structTy "timeval"))) "timeval" "tv_usec") (.int .i64))
          (.returnStmt (some (.binary .add
            (.binary .mul (.var "s" (.int .i64)) (.intLit .i64 1000) (.int .i64))
            (.binary .div (.var "u" (.int .i64)) (.intLit .i64 1000) (.int .i64)) (.int .i64))))) }
  , { sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false
      locals := [⟨"p", .ptr (.structTy "timeval"), false⟩, ⟨"r1", .int .i64, false⟩, ⟨"r2", .int .i64, false⟩]
      body := .scope [⟨"tv", .structTy "timeval", true⟩]
        (.seq (.call (some "p") (.addrOfFn ⟨some "diff_curl_timediff.c", "mstotv"⟩
            (.ptr (.structTy "timeval")) [.ptr (.structTy "timeval"), .int .i64] false)
            [.addrOfLocal "tv" (.structTy "timeval"), .intLit .i64 12345])
          (.seq (.call (some "r1") (.addrOfFn ⟨some "diff_curl_timediff.c", "tvtoms"⟩
              (.int .i64) [.ptr (.structTy "timeval")] false) [.var "p" (.ptr (.structTy "timeval"))])
            (.seq (.call (some "p") (.addrOfFn ⟨some "diff_curl_timediff.c", "mstotv"⟩
                (.ptr (.structTy "timeval")) [.ptr (.structTy "timeval"), .int .i64] false)
                [.addrOfLocal "tv" (.structTy "timeval"), .intLit .i64 (-1)])
              (.seq (.ifElse (.binary .ne (.var "p" (.ptr (.structTy "timeval"))) (.nullPtr (.structTy "timeval")) (.int .i32))
                  (.returnStmt (some (.intLit .i32 99))) .skip)
                (.seq (.call (some "p") (.addrOfFn ⟨some "diff_curl_timediff.c", "mstotv"⟩
                    (.ptr (.structTy "timeval")) [.ptr (.structTy "timeval"), .int .i64] false)
                    [.addrOfLocal "tv" (.structTy "timeval"), .intLit .i64 0])
                  (.seq (.call (some "r2") (.addrOfFn ⟨some "diff_curl_timediff.c", "tvtoms"⟩
                      (.int .i64) [.ptr (.structTy "timeval")] false) [.var "p" (.ptr (.structTy "timeval"))])
                    (.returnStmt (some (.cast (.int .i32) (.binary .mod
                      (.binary .add (.var "r1" (.int .i64)) (.var "r2" (.int .i64)) (.int .i64))
                      (.intLit .i64 256) (.int .i64))))))))))) }
  ]

def diffGlobalZeroInitTU : TranslationUnit where
  tuId := "diff_global_zero_init.c"
  cFile := "diff_global_zero_init.c"
  globals := [{ sym := ⟨none, "g_counter"⟩, ty := .int .i32, isConst := false }]
  fns := [{
    sym := ⟨none, "main"⟩, retTy := .int .i32, params := [], variadic := false
    locals := [⟨"a", .int .i32, false⟩, ⟨"b", .int .i32, false⟩]
    body := .seq (.load "a" (.addrOfGlobal ⟨none, "g_counter"⟩ (.int .i32)) (.int .i32))
      (.seq (.store (.addrOfGlobal ⟨none, "g_counter"⟩ (.int .i32)) (.int .i32)
          (.binary .add (.var "a" (.int .i32)) (.intLit .i32 23) (.int .i32)))
        (.seq (.load "b" (.addrOfGlobal ⟨none, "g_counter"⟩ (.int .i32)) (.int .i32))
          (.returnStmt (some (.var "b" (.int .i32))))))
  }]

def diffTestCases : List DiffTestCase :=
  [ { name := "loop_sum_break_continue", tu := diffLoopSumTU, expectUB := false, expectedExit? := some 31 }
  , { name := "M5_narrow_uchar_trunc", tu := diffNarrowTruncTU, expectUB := false, expectedExit? := some 0 }
  , { name := "recursion_fact_5", tu := diffRecursionOkTU, expectUB := false, expectedExit? := some 120 }
  , { name := "goto_cleanup_jump", tu := diffGotoCleanTU, expectUB := false, expectedExit? := some 7 }
  , { name := "UB_signed_int_overflow", tu := diffSignedOvfUBTU, expectUB := true }
  , { name := "M4_UB_intmin_mod_neg1", tu := diffIntMinModUBTU, expectUB := true }
  , { name := "F06_UB_int_div_by_zero", tu := diffDivZeroUBTU, expectUB := true }
  , { name := "UB_signed_neg_left_shift", tu := diffShiftNegUBTU, expectUB := true }
  , { name := "curl_i64_intmin_div_neg1_ub", tu := diffI64MinDivUBTU, expectUB := true }
  , { name := "curl_i64_intmin_mod_neg1_ub", tu := diffI64MinModUBTU, expectUB := true }
  , { name := "curl_i32_neg_intmin_ub", tu := diffNegIntMinUBTU, expectUB := true }
  , { name := "curl_u64_size_t_wraparound", tu := diffU64WrapOkTU, expectUB := false, expectedExit? := some 2 }
  , { name := "curl_usual_arith_signed_unsigned", tu := diffUsualArithSignUnsignTU, expectUB := false, expectedExit? := some 0 }
  , { name := "curl_narrow_i8_promotion_ok", tu := diffI8PromoOkTU, expectUB := false, expectedExit? := some 28 }
  , { name := "curl_shift_width_ub", tu := diffShiftWidthUBTU, expectUB := true }
  , { name := "curl_shift_neg_amt_ub", tu := diffShiftNegAmtUBTU, expectUB := true }
  , { name := "curl_shift_signed_ovf_ub", tu := diffShiftSignedOvfUBTU, expectUB := true }
  , { name := "curl_shift_arith_right_ok", tu := diffShiftArithRightOkTU, expectUB := false, expectedExit? := some 6 }
  , { name := "curl_scope_shadow_restore", tu := diffScopeShadowTU, expectUB := false, expectedExit? := some 109 }
  , { name := "curl_goto_into_loop_preserves", tu := diffGotoLoopPreservesTU, expectUB := false, expectedExit? := some 10 }
  , { name := "curl_goto_out_of_scope_uaf_ub", tu := diffGotoOutOfScopeUBTU, expectUB := true }
  , { name := "curl_timediff_struct_roundtrip", tu := diffCurlTimediffTU, expectUB := false, expectedExit? := some 57 }
  , { name := "curl_heap_malloc_calloc_free_ok", tu := diffHeapOkTU, expectUB := false, expectedExit? := some 42 }
  , { name := "curl_heap_oob_write_ub", tu := diffHeapOobUBTU, expectUB := true }
  , { name := "curl_heap_uaf_read_ub", tu := diffHeapUafUBTU, expectUB := true }
  , { name := "curl_heap_double_free_ub", tu := diffHeapDoubleFreeUBTU, expectUB := true }
  , { name := "curl_heap_interior_free_ub", tu := diffHeapInteriorFreeUBTU, expectUB := true }
  , { name := "curl_str_memcpy_memmove_strncmp_ok", tu := diffStrBufOpsOkTU, expectUB := false, expectedExit? := some 2 }
  , { name := "curl_memcpy_overlap_ub", tu := diffMemcpyOverlapUBTU, expectUB := true }
  , { name := "curl_null_deref_ub", tu := diffNullDerefUBTU, expectUB := true }
  , { name := "curl_global_zero_init_rw", tu := diffGlobalZeroInitTU, expectUB := false, expectedExit? := some 23 }
  , { name := "curl_ptr_diff_one_past_ok", tu := diffPtrDiffOnePastOkTU, expectUB := false, expectedExit? := some 4 }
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
    { name := "Curl_bitfield_fieldAddr_rejected_ub", passed := bfRes.isNone && okRes.isSome,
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
    let res := runProgram 500 (linkTUs [tu]).1 pol ⟨none, "main"⟩ []
    { name := "Curl_scope_loop_reentry_uninit_ub", passed := match res with | .ub _ => true | _ => false,
      detail := s!"res = {repr res}" }
  let sig_ign_wrong_ty :=
    let badSig := Eval.evalCast (.fnPtr (.int .i32) [.int .i32] false) (.int .i32 (BitVec.ofInt 32 1))
    let badErr := Eval.evalCast (.fnPtr .void [] false) (.int .i32 (BitVec.ofInt 32 (-1)))
    let okIgn := Eval.evalCast (.fnPtr .void [.int .i32] false) (.int .i32 (BitVec.ofInt 32 1))
    let okErr := Eval.evalCast (.fnPtr .void [.int .i32] false) (.int .i32 (BitVec.ofInt 32 (-1)))
    { name := "Curl_sig_ign_restricted_to_void_int", passed := badSig.isNone && badErr.isNone && okIgn.isSome && okErr.isSome,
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
    let res := runProgram 500 (linkTUs [tu]).1 pol ⟨none, "main"⟩ []
    { name := "Curl_heap_uninit_malloc_read_ub", passed := match res with | .ub _ => true | _ => false,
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
    let res := runProgram 500 (linkTUs [tu]).1 pol ⟨none, "main"⟩ []
    { name := "Curl_free_stack_ptr_is_ub", passed := match res with | .ub _ => true | _ => false,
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
    let res := runProgram 500 (linkTUs [tu]).1 pol ⟨none, "main"⟩ []
    { name := "Curl_const_global_store_is_ub", passed := match res with | .ub _ => true | _ => false,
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
    { name := "Curl_ptr_diff_cross_block_is_ub", passed := cross.isNone && same == some (.int .i64 2),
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
    { name := "Curl_strlen_missing_nul_is_ub", passed := match r with | .error _ => true | _ => false,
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
    { name := "Curl_strncmp_early_nul_ok_missing_nul_ub", passed := ok, detail := s!"ok={ok}" }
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
    { name := "Curl_open_creat_mode_read_close_read_ub", passed := ok, detail := s!"ok={ok}" }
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
    let res := runProgram 500 (linkTUs [tu]).1 pol ⟨none, "main"⟩ []
    { name := "Curl_rodata_strlit_write_exec_ub", passed := match res with | .ub _ => true | _ => false,
      detail := s!"res = {repr res}" }
  -- Harvested from previous work: fix/c99-string-literal-boundaries & fix/c99-unary-tokens
  let emitc_str_and_unary_boundaries :=
    let s1 := Core.EmitC.emitExpr (.strLit [120, 0, 49, 50]) -- "x\00012"
    let s2 := Core.EmitC.emitExpr (.strLit [63, 63, 47, 97]) -- "??/a"
    let u1 := Core.EmitC.emitExpr (.unary .neg (.unary .neg (.var "x" (.int .i32)) (.int .i32)) (.int .i32))
    let ok := (s1 == "\"x\\00012\"") && (s2 == "\"\\077\\077/a\"") && ((u1.splitOn "--").length == 1)
    { name := "Hist_emitc_str_octal_trigraph_and_unary_tokens", passed := ok,
      detail := s!"s1={s1}, s2={s2}, u1={u1}" }
  -- Harvested from fix/libc-count-conversions: all 15 positive and 11 negative printf %n cases
  let hist_printf_pct_n_full :=
    let pos := ["%n", "%hhn", "%hn", "%ln", "%lln", "%jn", "%zn", "%tn", "%1$hn",
                "%wf32n", "%w16n", "%qn", "%Zn", "%%n%%%hhn", "%2$*1$d%3$n"]
    let neg := ["", "n", "%%n", "%%%%n", "%%hhn", "%lldn",
                "%fn", "%3$*1$.*2$fn", "%wf32dn", "%s%s%s", "<fd:%d>"]
    let okPos := pos.all (fun s => OS.hasPctN s.toUTF8.data.toList)
    let okNeg := neg.all (fun s => !OS.hasPctN s.toUTF8.data.toList)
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
  -- CURL_UNCONST provenance preserves .ro trap + dangling ptr-to-int UB + vaArg conservative UB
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
    let roRes := runProgram 500 (linkTUs [tuRo]).1 pol ⟨none, "main"⟩ []
    let ok := dangP2I.isNone && vaRes.isNone && (match roRes with | .ub _ => true | _ => false)
    { name := "Curl_unconst_ro_trap_dangling_p2i_and_vaarg_ub", passed := ok, detail := s!"ok={ok}" }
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
    { name := "OpenSSL_Curl_builtins_and_atomics_ub", passed := ok, detail := s!"ok={ok}" }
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
    let res := runProgram 500 (linkTUs [tu1, tu2]).1 pol ⟨none, "main"⟩ []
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
    let res := runProgram 500 (linkTUs [tu]).1 pol ⟨none, "main"⟩ []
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
    let rMain := runProgram 200 (linkTUs [tuMain]).1 pol ⟨none, "main"⟩ []
    let rHelper := runProgram 200 (linkTUs [tuHelper]).1 pol ⟨none, "main"⟩ []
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
  -- Curl CLI libc string + realloc domain/offset/dangling UB & valid growth preserving prefix
  let curl_cli_str_and_realloc_ub :=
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
    { name := "Curl_cli_str_nonul_and_realloc_domain_offset_uaf_ub", passed := ok, detail := s!"ok={ok}" }
  -- Const char[] global array init (`curlx_base64encdec`) & RO write trap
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
    let (prog, _) := linkTUs [tu]
    let res := runProgram 200 prog pol ⟨none, "main"⟩ []
    let ok := match res with | .ok (.int .i32 bv) => bv.toInt == 99 | _ => false
    { name := "Curl_const_char_array_global_init_and_load", passed := ok, detail := s!"res={repr res}" }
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
  [m4, f06_nan, f06_ovf, f01, f02, f08, m9, m6, m2, l1_02,
   read_oob, open_creat_nomode, posix_checkfds, strlit_ro_ub,
   bitfield_ub, scope_reentry_uninit_ub, sig_ign_wrong_ty, heap_uninit_read_ub,
   free_stack_ptr_ub, const_global_write_ub, c2y_memcpy_policy, ptr_diff_cross_block_ub,
   ptr_eq_dangling_ub, strlen_nonul_ub, strncmp_bounds, strftime_oob_zero,
   open_read_close_lifecycle, rodata_store_exec_ub,
   emitc_str_and_unary_boundaries, hist_printf_pct_n_full,
   hist_memcmp_subobj_and_uninit, hist_snprintf_subobj_and_pct_n,
   hist_open_path_subobj_ub, hist_bitfield_crossbyte_and_const_ub,
   hist_float_bool_storage, unconst_ro_dangling_and_vaarg_ub,
   builtins_and_atomics_ub, hist_static_linkage_isolation,
   cerb_0373_noproto_float_int_ub, cerb_0120_0121_0366_c11_vs_c2y,
   cerb_0001_main_implicit_ret0, cerb_pnvi_provenance_and_forged_intptr,
   cerb_pnvi_memcmp_ptr_repr_vs_undef, cerb_0128_void_fnptr_roundtrip_and_deref_ub,
   cerb_0438_int128_bounds, deps_builtin_memops_ub,
   curl_cli_str_and_realloc_ub, const_char_array_init_and_ro] ++ execChecks

end Semantics.Exec
