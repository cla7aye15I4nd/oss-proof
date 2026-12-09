import Libc.Common

/-!
# C11 Memory, String & Formatting Model (`Libc.MemStr`)

Executable model of `memcpy`, `memmove`, `memset`, `memcmp`, `strlen`, `strcmp`, `strncmp`,
`strchr`, `strcspn`, `strpbrk`, `snprintf`, and `strftime`. Output the model does not compute
(formatted text, the magnitude of a comparison) comes from the oracle.
-/

namespace Libc

open Core Semantics

def memcpy (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [dst, src, .int .u64 n] =>
    if n = 0 ∧ liveOrNull m dst = true ∧ liveOrNull m src = true then .ok dst m os
    else
      match dst, src with
      | .ptr bd od sd, .ptr bs os_ ss =>
        if disjointRanges bd od bs os_ n.toNat = true then
          match (m.readBytes bs os_ ss n.toNat).bind (m.writeBytes bd od sd) with
          | some m' => .ok (.ptr bd od sd) m' os
          | none => .ub
        else .ub
      | _, _ => .ub
  | _ => .ub

def memmove (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [dst, src, .int .u64 n] =>
    if n = 0 ∧ liveOrNull m dst = true ∧ liveOrNull m src = true then .ok dst m os
    else
      match dst, src with
      | .ptr bd od sd, .ptr bs os_ ss =>
        match (m.readBytes bs os_ ss n.toNat).bind (m.writeBytes bd od sd) with
        | some m' => .ok (.ptr bd od sd) m' os
        | none => .ub
      | _, _ => .ub
  | _ => .ub

def memset (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [dst, .int .i32 c, .int .u64 n] =>
    if n = 0 ∧ liveOrNull m dst = true then .ok dst m os
    else
      match dst with
      | .ptr bd od sd =>
        match m.writeBytes bd od sd (List.replicate n.toNat (.byte (UInt8.ofNat (c.toNat % 256)))) with
        | some m' => .ok (.ptr bd od sd) m' os
        | none => .ub
      | _ => .ub
  | _ => .ub

def memcmp (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [p1, p2, .int .u64 n] =>
    if n = 0 ∧ liveOrNull m p1 = true ∧ liveOrNull m p2 = true then .ok (.int .i32 0) m os
    else
      match p1, p2 with
      | .ptr b1 o1 s1, .ptr b2 o2 s2 =>
        match (m.readBytes b1 o1 s1 n.toNat).bind (memBytesConcrete m), (m.readBytes b2 o2 s2 n.toNat).bind (memBytesConcrete m) with
        | some bs1, some bs2 => .ok (.int .i32 (cmpResult o (cmpBytes bs1 bs2))) m os
        | _, _ => .ub
      | _, _ => .ub
  | _ => .ub

def strlen (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off sub] =>
    match m.strlenAt b off sub with
    | some len => .ok (.int .u64 (BitVec.ofNat 64 len)) m os
    | none => .ub
  | _ => .ub

def strcmp (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b1 o1 s1, .ptr b2 o2 s2] =>
    match cstrBytes m b1 o1 s1 true, cstrBytes m b2 o2 s2 true with
    | some bs1, some bs2 => .ok (.int .i32 (cmpResult o (cmpBytes bs1 bs2))) m os
    | _, _ => .ub
  | _ => .ub

def strncmp (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b1 o1 s1, .ptr b2 o2 s2, .int .u64 n] =>
    match strnBytes m b1 o1 s1 n.toNat 0, strnBytes m b2 o2 s2 n.toNat 0 with
    | some bs1, some bs2 => .ok (.int .i32 (cmpResult o (cmpBytes bs1 bs2))) m os
    | _, _ => .ub
  | _ => .ub

def strchr (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off sub, .int .i32 c] =>
    match cstrBytes m b off sub true with
    | some bs =>
      .ok (match bs.findIdx? (· == UInt8.ofNat (c.toNat % 256)) with
        | some idx => .ptr b (Int64.ofInt (off.toInt + idx)) sub
        | none => .null) m os
    | none => .ub
  | _ => .ub

/-- Index in the string `s1` of its first byte that occurs in the string `s2`, with the length of `s1`. -/
def firstOf (m : Mem) (b1 : BlockId) (o1 : Int64) (s1 : SubObj) (b2 : BlockId) (o2 : Int64) (s2 : SubObj) :
    Option (Option Nat × Nat) :=
  match m.strlenAt b1 o1 s1, cstrBytes m b1 o1 s1 false, cstrBytes m b2 o2 s2 false with
  | some l1, some bs1, some bs2 => some (bs1.findIdx? (fun c => bs2.contains c), l1)
  | _, _, _ => none

def strcspn (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b1 o1 s1, .ptr b2 o2 s2] =>
    match firstOf m b1 o1 s1 b2 o2 s2 with
    | some (idx?, l1) => .ok (.int .u64 (BitVec.ofNat 64 (idx?.getD l1))) m os
    | none => .ub
  | _ => .ub

def strpbrk (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b1 o1 s1, .ptr b2 o2 s2] =>
    match firstOf m b1 o1 s1 b2 o2 s2 with
    | some (some idx, _) => .ok (.ptr b1 (Int64.ofInt (o1.toInt + idx)) s1) m os
    | some (none, _) => .ok .null m os
    | none => .ub
  | _ => .ub

/-- Write the oracle's output, truncated to fit `maxSz` bytes with its terminating NUL, through `dst`. -/
def writeOutput (o : Oracle) (dst : Val) (maxSz : Nat) (m : Mem) : Option (Nat × Mem) :=
  match dst with
  | .ptr bd od sd =>
    if 0 < maxSz ∧ writableAt m dst maxSz = true then
      (m.writeBytes bd od sd ((o.bytes.take (maxSz - 1) ++ [0]).map MemByte.byte)).map
        fun m' => ((o.bytes.take (maxSz - 1)).length, m')
    else none
  | _ => none

/-- `snprintf` with full C17/C2y format and variadic argument validation (rejecting `%n`,
invalid directives, mismatched types, and out-of-bounds `%s` / `%.*s` reads). -/
def snprintf (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | dst :: .int .u64 maxSz :: .ptr bf of_ sf :: vargs =>
    match cstrBytes m bf of_ sf false with
    | some fmtBs =>
      if !checkPrintfArgs m fmtBs vargs then .ub
      else if maxSz = 0 then
        if liveOrNull m dst then .ok (.int .i32 (BitVec.ofInt 32 o.num)) m os else .ub
      else
        match writeOutput o dst maxSz.toNat m with
        | some (_, m') => .ok (.int .i32 (BitVec.ofInt 32 o.num)) m' os
        | none => .ub
    | none => .ub
  | _ => .ub

def strftime (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [dst, .int .u64 maxSz, .ptr bf of_ sf, .ptr bt ot st] =>
    match cstrBytes m bf of_ sf false, m.readBytes bt ot st lp64SizeofTm with
    | some fmtBs, some _ =>
      if validStrftimeFmt fmtBs then
        match writeOutput o dst maxSz.toNat m with
        | some (outLen, m') => .ok (.int .u64 (BitVec.ofNat 64 outLen)) m' os
        | none => .ub
      else .ub
    | _, _ => .ub
  | _ => .ub

end Libc
