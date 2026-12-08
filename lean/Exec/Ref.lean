import Core.Unit
import Semantics.Step
import Libc

/-!
# Reference Operational Semantics Interpreter (`Exec.Ref`)

Computable reference interpreter (`execStep`, `runProgram`) over `Core.IR`
matching TCB `Semantics.Step` + `Libc.ExtStep` (0 TCB).
-/

namespace Exec.Ref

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
      match (m.readBytes b1 o1 s1 (l1 + 1)).bind Libc.allConcreteBytes,
            (m.readBytes b2 o2 s2 (l2 + 1)).bind Libc.allConcreteBytes with
      | some bs1, some bs2 => .ok (.int .i32 (BitVec.ofInt 32 (Libc.cmpBytes bs1 bs2).toInt), m, os)
      | _, _ => .error "strcmp uninit byte UB"
    | _, _ => .error "strcmp OOB or missing NUL"
  | "strchr", [.ptr b off sub, .int .i32 c] =>
    match m.strlenAt b off sub with
    | some len =>
      match (m.readBytes b off sub (len + 1)).bind Libc.allConcreteBytes with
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
      match (m.readBytes b1 o1 s1 l1).bind Libc.allConcreteBytes,
            (m.readBytes b2 o2 s2 l2).bind Libc.allConcreteBytes with
      | some bs1, some bs2 =>
        let idx := (bs1.findIdx? (fun c => bs2.contains c)).getD l1
        .ok (.int .u64 (BitVec.ofNat 64 idx), m, os)
      | _, _ => .error "strcspn uninit byte UB"
    | _, _ => .error "strcspn OOB or missing NUL"
  | "strpbrk", [.ptr b1 o1 s1, .ptr b2 o2 s2] =>
    match m.strlenAt b1 o1 s1, m.strlenAt b2 o2 s2 with
    | some l1, some l2 =>
      match (m.readBytes b1 o1 s1 l1).bind Libc.allConcreteBytes,
            (m.readBytes b2 o2 s2 l2).bind Libc.allConcreteBytes with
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
        if !Libc.disjointRanges bd od bs os_ n.toNat then .error "memcpy overlap"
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
    | some bs1, some bs2 => .ok (.int .i32 (BitVec.ofInt 32 (Libc.cmpBytes bs1 bs2).toInt), m, os)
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
      let modeOk := !Libc.openNeedsMode flags || match rest with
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
        else match m.readBytes bf of_ sf flen >>= Libc.allConcreteBytes with
          | some fmtBs =>
            if !Libc.validStrftimeFmt fmtBs then .error "strftime invalid format specifier"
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
          match Libc.memBytesConcrete m r1, Libc.memBytesConcrete m r2 with
          | some bs1, some bs2 => .ok (.int .i32 (BitVec.ofInt 32 (Libc.cmpBytes bs1 bs2).toInt), m, os)
          | _, _ => .error "memcmp uninitialized byte UB"
        | _, _ => .error "memcmp OOB UB"
      | _, _ => .error "memcmp invalid pointer UB"
  | "snprintf", dst :: .int .u64 maxSz :: .ptr bf of_ sf :: _ =>
    match m.strlenAt bf of_ sf with
    | none => .error "snprintf format missing NUL or OOB UB"
    | some flen =>
      match (m.readBytes bf of_ sf flen).bind Libc.allConcreteBytes with
      | none => .error "snprintf format unreadable UB"
      | some fmtBs =>
        if Libc.hasPctN fmtBs then .error "snprintf %n format UB"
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


end Exec.Ref
