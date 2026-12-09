import Libc.MemStr

/-!
# Extended String, Numeric Parsing, Ctype, Sorting & Pattern Matching Model (`Libc.StringExt`)

Executable C11/POSIX/glibc models for extended memory/string operations (`bcmp`, `bcopy`,
`memchr`, `memrchr`, `memmem`, `strnlen`, `wcslen`, `strcpy`, `strncpy`, `strlcpy`, `strcat`,
`strncat`, `strdup`, `strndup`, `strrchr`, `strchrnul`, `strstr`, `strspn`, `strtok_r`,
`strcasecmp`, `strncasecmp`, `strverscmp`, `__xpg_basename`), numeric parsers (`strtol`,
`strtoll`, `strtoul`, `strtoull`, `atoi`, `atol`, `atoll`, `strtod`, `strtof`), glibc x86-64
`<ctype.h>` tables and functions, C-callback `qsort` and `bsearch`, and pattern matching
(`fnmatch`, `regcomp`/`regexec`/`regfree`/`regerror`, `glob`/`globfree`).
-/

namespace Libc

open Core Semantics

/-! ## Shared Pure Helpers -/

private def asciiLower (b : UInt8) : UInt8 :=
  if 65 ≤ b && b ≤ 90 then b + 32 else b

private def isAsciiSpace (b : UInt8) : Bool :=
  b == 32 || (9 ≤ b && b ≤ 13)

private def isAsciiDigit (b : UInt8) : Bool :=
  48 ≤ b && b ≤ 57

private def disjointRanges2 (b1 : BlockId) (o1 : Int64) (n1 : Nat)
    (b2 : BlockId) (o2 : Int64) (n2 : Nat) : Bool :=
  b1 != b2 || o1.toInt + n1 ≤ o2.toInt || o2.toInt + n2 ≤ o1.toInt

private def findLastIdx (bs : List UInt8) (target : UInt8) : Option Nat :=
  let rec go (idx : Nat) (last : Option Nat) : List UInt8 → Option Nat
    | [] => last
    | x :: xs => go (idx + 1) (if x == target then some idx else last) xs
  go 0 none bs

private def findSubArray (hay ndl : Array UInt8) : Option Nat :=
  if ndl.size == 0 then some 0
  else if hay.size < ndl.size then none
  else
    let limit := hay.size - ndl.size + 1
    let rec matchAt (pos j : Nat) : Bool :=
      if h : j < ndl.size then
        if hay.getD (pos + j) 0 == ndl[j]'h then matchAt pos (j + 1) else false
      else true
    termination_by ndl.size - j
    let rec scan (pos : Nat) : Option Nat :=
      if _ : pos < limit then
        if matchAt pos 0 then some pos else scan (pos + 1)
      else none
    termination_by limit - pos
    scan 0

private def getOrAllocStaticCstr (o : Oracle) (key : String) (bs : List UInt8)
    (m : Mem) (os : OSState) : ExtOutcome :=
  match getExtVals os key with
  | [v@(.ptr b _ _)] =>
    if (m.blocks b).isSome then .ok v m os
    else match allocCstrBlock o 0 .ro .global bs m with
      | some (v', m') => .ok v' m' (setExtVals os key [v'])
      | none => .ub
  | _ =>
    match allocCstrBlock o 0 .ro .global bs m with
    | some (v', m') => .ok v' m' (setExtVals os key [v'])
    | none => .ub

/-! ## 1. Extended Memory & String Functions -/

/-- `int bcmp(const void *s1, const void *s2, size_t n)`. -/
def bcmp (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  memcmp o args m os

/-- `void bcopy(const void *src, void *dest, size_t n)`. -/
def bcopy (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [src, dst, .int .u64 n] =>
    match memmove [dst, src, .int .u64 n] m os with
    | .ok _ m' os' => .ok .void m' os'
    | other => other
  | _ => .ub

private def scanMemchr (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj)
    (target : UInt8) : Nat → Nat → Option (Option Nat)
  | 0, _ => some none
  | fuel + 1, i =>
    match (m.readBytes b (Int64.ofInt (off.toInt + i)) sub 1).bind (memBytesConcrete m) with
    | some [byte] =>
      if byte == target then some (some i)
      else scanMemchr m b off sub target fuel (i + 1)
    | _ => none

/-- `void *memchr(const void *s, int c, size_t n)`. -/
def memchr (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [p, .int .i32 c, .int .u64 n] =>
    if n == 0 then
      if liveOrNull m p then .ok .null m os else .ub
    else match p with
      | .ptr b off sub =>
        let target := UInt8.ofNat (c.toNat % 256)
        match scanMemchr m b off sub target n.toNat 0 with
        | some (some idx) => .ok (.ptr b (Int64.ofInt (off.toInt + idx)) sub) m os
        | some none => .ok .null m os
        | none => .ub
      | _ => .ub
  | _ => .ub

private def scanMemrchr (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj)
    (target : UInt8) : Nat → Option (Option Nat)
  | 0 => some none
  | k + 1 =>
    match (m.readBytes b (Int64.ofInt (off.toInt + k)) sub 1).bind (memBytesConcrete m) with
    | some [byte] =>
      if byte == target then some (some k)
      else scanMemrchr m b off sub target k
    | _ => none

/-- `void *memrchr(const void *s, int c, size_t n)`. -/
def memrchr (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [p, .int .i32 c, .int .u64 n] =>
    if n == 0 then
      if liveOrNull m p then .ok .null m os else .ub
    else match p with
      | .ptr b off sub =>
        let target := UInt8.ofNat (c.toNat % 256)
        match scanMemrchr m b off sub target n.toNat with
        | some (some idx) => .ok (.ptr b (Int64.ofInt (off.toInt + idx)) sub) m os
        | some none => .ok .null m os
        | none => .ub
      | _ => .ub
  | _ => .ub

/-- `void *memmem(const void *haystack, size_t haystacklen, const void *needle, size_t needlelen)`. -/
def memmem (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [hay, .int .u64 hlen, ndl, .int .u64 nlen] =>
    let hayOk := if hlen == 0 then liveOrNull m hay else readableAt m hay hlen.toNat
    let ndlOk := if nlen == 0 then liveOrNull m ndl else readableAt m ndl nlen.toNat
    if !hayOk || !ndlOk then .ub
    else if nlen == 0 then .ok hay m os
    else if hlen.toNat < nlen.toNat then .ok .null m os
    else match hay, ndl with
      | .ptr bh oh sh, .ptr bn on_ sn =>
        match (m.readBytes bh oh sh hlen.toNat).bind (memBytesConcrete m),
              (m.readBytes bn on_ sn nlen.toNat).bind (memBytesConcrete m) with
        | some hbs, some nbs =>
          match findSubArray hbs.toArray nbs.toArray with
          | some idx => .ok (.ptr bh (Int64.ofInt (oh.toInt + idx)) sh) m os
          | none => .ok .null m os
        | _, _ => .ub
      | _, _ => .ub
  | _ => .ub

private def scanStrnlen (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) :
    Nat → Nat → Option Nat
  | 0, acc => some acc
  | fuel + 1, acc =>
    match m.readBytes b (Int64.ofInt (off.toInt + acc)) sub 1 with
    | some [.byte 0] => some acc
    | some [.byte _] => scanStrnlen m b off sub fuel (acc + 1)
    | _ => none

/-- `size_t strnlen(const char *s, size_t maxlen)`. -/
def strnlen (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [s, .int .u64 maxlen] =>
    if maxlen == 0 then
      if liveOrNull m s then .ok (.int .u64 0) m os else .ub
    else match s with
      | .ptr b off sub =>
        match scanStrnlen m b off sub maxlen.toNat 0 with
        | some len => .ok (.int .u64 (BitVec.ofNat 64 len)) m os
        | none => .ub
      | _ => .ub
  | _ => .ub

private def scanWcslen (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) :
    Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, count =>
    match readLeU32 m b (Int64.ofInt (off.toInt + (count * 4 : Int))) sub with
    | some 0 => some count
    | some _ => scanWcslen m b off sub fuel (count + 1)
    | none => none

/-- `size_t wcslen(const wchar_t *s)`. -/
def wcslen (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off sub] =>
    match m.blocks b with
    | some blk =>
      if 0 ≤ off.toInt && decide (sub.lo ≤ off.toInt.toNat ∧ off.toInt.toNat ≤ sub.hi ∧ sub.hi ≤ blk.size) then
        let fuel := (sub.hi - off.toInt.toNat) / 4 + 1
        match scanWcslen m b off sub fuel 0 with
        | some len => .ok (.int .u64 (BitVec.ofNat 64 len)) m os
        | none => .ub
      else .ub
    | none => .ub
  | _ => .ub

/-- `char *strcpy(char *restrict dest, const char *restrict src)`. -/
def strcpy (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bd od sd, .ptr bs os_ ss] =>
    match cstrBytes m bs os_ ss true with
    | some srcBytes =>
      if disjointRanges bd od bs os_ srcBytes.length then
        match m.writeBytes bd od sd (srcBytes.map MemByte.byte) with
        | some m' => .ok (.ptr bd od sd) m' os
        | none => .ub
      else .ub
    | none => .ub
  | _ => .ub

/-- `char *strncpy(char *restrict dest, const char *restrict src, size_t n)`. -/
def strncpy (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [dst, src, .int .u64 n] =>
    if n == 0 then
      if liveOrNull m dst && liveOrNull m src then .ok dst m os else .ub
    else match dst, src with
      | .ptr bd od sd, .ptr bs os_ ss =>
        match strnBytes m bs os_ ss n.toNat 0 with
        | some srcBytes =>
          if disjointRanges2 bd od n.toNat bs os_ srcBytes.length then
            let outBytes := srcBytes ++ List.replicate (n.toNat - srcBytes.length) 0
            match m.writeBytes bd od sd (outBytes.map MemByte.byte) with
            | some m' => .ok (.ptr bd od sd) m' os
            | none => .ub
          else .ub
        | none => .ub
      | _, _ => .ub
  | _ => .ub

/-- `size_t strlcpy(char *dst, const char *src, size_t size)`. -/
def strlcpy (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [dst, .ptr bs os_ ss, .int .u64 sizeBv] =>
    match cstrBytes m bs os_ ss false with
    | some srcBytes =>
      let srcLen := srcBytes.length
      if sizeBv.toNat == 0 then
        if liveOrNull m dst then .ok (.int .u64 (BitVec.ofNat 64 srcLen)) m os else .ub
      else match dst with
        | .ptr bd od sd =>
          let copyLen := min (sizeBv.toNat - 1) srcLen
          if disjointRanges2 bd od (copyLen + 1) bs os_ (srcLen + 1) then
            let outBytes := srcBytes.take copyLen ++ [0]
            match m.writeBytes bd od sd (outBytes.map MemByte.byte) with
            | some m' => .ok (.int .u64 (BitVec.ofNat 64 srcLen)) m' os
            | none => .ub
          else .ub
        | _ => .ub
    | none => .ub
  | _ => .ub

/-- `char *strcat(char *restrict dest, const char *restrict src)`. -/
def strcat (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bd od sd, .ptr bs os_ ss] =>
    match m.strlenAt bd od sd, cstrBytes m bs os_ ss true with
    | some dLen, some srcBytes =>
      if disjointRanges2 bd od (dLen + srcBytes.length) bs os_ srcBytes.length then
        match m.writeBytes bd (Int64.ofInt (od.toInt + dLen)) sd (srcBytes.map MemByte.byte) with
        | some m' => .ok (.ptr bd od sd) m' os
        | none => .ub
      else .ub
    | _, _ => .ub
  | _ => .ub

/-- `char *strncat(char *restrict dest, const char *restrict src, size_t n)`. -/
def strncat (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bd od sd, src, .int .u64 n] =>
    match m.strlenAt bd od sd with
    | some dLen =>
      if n == 0 then
        if liveOrNull m src then
          match m.writeBytes bd (Int64.ofInt (od.toInt + dLen)) sd [.byte 0] with
          | some m' => .ok (.ptr bd od sd) m' os
          | none => .ub
        else .ub
      else match src with
        | .ptr bs os_ ss =>
          match strnBytes m bs os_ ss n.toNat 0 with
          | some rawSrc =>
            let toCopy := rawSrc.takeWhile (· != 0)
            let outBytes := toCopy ++ [0]
            if disjointRanges2 bd od (dLen + outBytes.length) bs os_ rawSrc.length then
              match m.writeBytes bd (Int64.ofInt (od.toInt + dLen)) sd (outBytes.map MemByte.byte) with
              | some m' => .ok (.ptr bd od sd) m' os
              | none => .ub
            else .ub
          | none => .ub
        | _ => .ub
    | none => .ub
  | _ => .ub

/-- `char *strdup(const char *s)`. -/
def strdup (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off sub] =>
    match cstrBytes m b off sub false with
    | some bs =>
      if o.fail then .ok .null (setErrno m os errnoENOMEM) os
      else match allocCstrBlock o 0 .rw .libcHeap bs m with
        | some (ptrVal, m') => .ok ptrVal m' os
        | none => .ok .null (setErrno m os errnoENOMEM) os
    | none => .ub
  | _ => .ub

/-- `char *strndup(const char *s, size_t n)`. -/
def strndup (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [s, .int .u64 n] =>
    if n == 0 then
      if !liveOrNull m s then .ub
      else if o.fail then .ok .null (setErrno m os errnoENOMEM) os
      else match allocCstrBlock o 0 .rw .libcHeap [] m with
        | some (ptrVal, m') => .ok ptrVal m' os
        | none => .ok .null (setErrno m os errnoENOMEM) os
    else match s with
      | .ptr b off sub =>
        match strnBytes m b off sub n.toNat 0 with
        | some raw =>
          let bs := raw.takeWhile (· != 0)
          if o.fail then .ok .null (setErrno m os errnoENOMEM) os
          else match allocCstrBlock o 0 .rw .libcHeap bs m with
            | some (ptrVal, m') => .ok ptrVal m' os
            | none => .ok .null (setErrno m os errnoENOMEM) os
        | none => .ub
      | _ => .ub
  | _ => .ub

/-- `char *strrchr(const char *s, int c)`. -/
def strrchr (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off sub, .int .i32 c] =>
    match cstrBytes m b off sub true with
    | some bs =>
      let target := UInt8.ofNat (c.toNat % 256)
      match findLastIdx bs target with
      | some idx => .ok (.ptr b (Int64.ofInt (off.toInt + idx)) sub) m os
      | none => .ok .null m os
    | none => .ub
  | _ => .ub

/-- `char *strchrnul(const char *s, int c)`. -/
def strchrnul (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off sub, .int .i32 c] =>
    match cstrBytes m b off sub true with
    | some bs =>
      let target := UInt8.ofNat (c.toNat % 256)
      let idx := (bs.findIdx? (· == target)).getD (bs.length - 1)
      .ok (.ptr b (Int64.ofInt (off.toInt + idx)) sub) m os
    | none => .ub
  | _ => .ub

/-- `char *strstr(const char *haystack, const char *needle)`. -/
def strstr (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bh oh sh, .ptr bn on_ sn] =>
    match cstrBytes m bh oh sh false, cstrBytes m bn on_ sn false with
    | some hbs, some nbs =>
      match findSubArray hbs.toArray nbs.toArray with
      | some idx => .ok (.ptr bh (Int64.ofInt (oh.toInt + idx)) sh) m os
      | none => .ok .null m os
    | _, _ => .ub
  | _ => .ub

/-- `size_t strspn(const char *s, const char *accept)`. -/
def strspn (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b1 o1 s1, .ptr b2 o2 s2] =>
    match cstrBytes m b1 o1 s1 false, cstrBytes m b2 o2 s2 false with
    | some bs1, some bs2 =>
      let cnt := (bs1.takeWhile (fun c => bs2.contains c)).length
      .ok (.int .u64 (BitVec.ofNat 64 cnt)) m os
    | _, _ => .ub
  | _ => .ub

/-- `char *strtok_r(char *str, const char *delim, char **saveptr)`. -/
def strtokR (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [strArg, .ptr bd od sd, .ptr bsp osp ssp] =>
    match cstrBytes m bd od sd false with
    | none => .ub
    | some delimBs =>
      let cur? : Option Val :=
        match strArg with
        | .ptr b o s => some (.ptr b o s)
        | .null => readPtrAt m bsp osp ssp
        | _ => none
      match cur? with
      | none => .ub
      | some .null => .ok .null m os
      | some (.ptr b o s) =>
        match cstrBytes m b o s false with
        | none => .ub
        | some strBs =>
          let skip := (strBs.takeWhile (fun c => delimBs.contains c)).length
          if skip == strBs.length then
            let endPtr : Val := .ptr b (Int64.ofInt (o.toInt + skip)) s
            match writePtrAt m bsp osp ssp endPtr with
            | some m' => .ok .null m' os
            | none => .ub
          else
            let tokLen := ((strBs.drop skip).takeWhile (fun c => !delimBs.contains c)).length
            let endIdx := skip + tokLen
            let tokPtr : Val := .ptr b (Int64.ofInt (o.toInt + skip)) s
            if endIdx == strBs.length then
              let saveNext : Val := .ptr b (Int64.ofInt (o.toInt + endIdx)) s
              match writePtrAt m bsp osp ssp saveNext with
              | some m' => .ok tokPtr m' os
              | none => .ub
            else
              match m.writeBytes b (Int64.ofInt (o.toInt + endIdx)) s [.byte 0] with
              | some m1 =>
                let saveNext : Val := .ptr b (Int64.ofInt (o.toInt + endIdx + 1)) s
                match writePtrAt m1 bsp osp ssp saveNext with
                | some m2 => .ok tokPtr m2 os
                | none => .ub
              | none => .ub
      | some _ => .ub
  | _ => .ub

/-- `int strcasecmp(const char *s1, const char *s2)`. -/
def strcasecmp (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b1 o1 s1, .ptr b2 o2 s2] =>
    match cstrBytes m b1 o1 s1 true, cstrBytes m b2 o2 s2 true with
    | some bs1, some bs2 =>
      let c := cmpBytes (bs1.map asciiLower) (bs2.map asciiLower)
      .ok (.int .i32 (cmpResult o c)) m os
    | _, _ => .ub
  | _ => .ub

/-- `int strncasecmp(const char *s1, const char *s2, size_t n)`. -/
def strncasecmp (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [p1, p2, .int .u64 n] =>
    if n == 0 then
      if liveOrNull m p1 && liveOrNull m p2 then .ok (.int .i32 0) m os else .ub
    else match p1, p2 with
      | .ptr b1 o1 s1, .ptr b2 o2 s2 =>
        match strnBytes m b1 o1 s1 n.toNat 0, strnBytes m b2 o2 s2 n.toNat 0 with
        | some bs1, some bs2 =>
          let c := cmpBytes (bs1.map asciiLower) (bs2.map asciiLower)
          .ok (.int .i32 (cmpResult o c)) m os
        | _, _ => .ub
      | _, _ => .ub
  | _ => .ub

private inductive VersState where
  | normal | integral | fractional | zeros
  deriving DecidableEq

private def versNextState (st : VersState) (c : UInt8) : VersState :=
  if c == 48 then
    match st with
    | .normal | .zeros => .zeros
    | .integral => .integral
    | .fractional => .fractional
  else if 49 ≤ c && c ≤ 57 then
    match st with
    | .normal | .integral => .integral
    | .zeros | .fractional => .fractional
  else .normal

private def countLeadingDigits (arr : Array UInt8) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    match arr[i]? with
    | some b => if isAsciiDigit b then countLeadingDigits arr fuel (i + 1) (acc + 1) else acc
    | none => acc

private def strverscmpBytes (a1 a2 : Array UInt8) : Int32 :=
  let maxLen := max a1.size a2.size
  let rec go (st : VersState) : Nat → Nat → Int32
    | 0, _ => 0
    | fuel + 1, i =>
      let c1 := a1.getD i 0
      let c2 := a2.getD i 0
      if c1 == c2 then
        if c1 == 0 then 0 else go (versNextState st c1) fuel (i + 1)
      else
        let d1 := isAsciiDigit c1
        let d2 := isAsciiDigit c2
        let rawCmp : Int32 := if c1 < c2 then -1 else 1
        let lenCmp (_ : Unit) : Int32 :=
          let r1 := countLeadingDigits a1 (a1.size - i + 1) i 0
          let r2 := countLeadingDigits a2 (a2.size - i + 1) i 0
          if r1 < r2 then -1 else if r1 > r2 then 1 else rawCmp
        match st with
        | .normal =>
          if d1 && d2 && c1 != 48 && c2 != 48 then lenCmp () else rawCmp
        | .integral => lenCmp ()
        | .fractional => rawCmp
        | .zeros =>
          if d1 && !d2 then -1
          else if !d1 && d2 then 1
          else rawCmp
  go .normal (maxLen + 1) 0

/-- `int strverscmp(const char *s1, const char *s2)`. -/
def strverscmp (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b1 o1 s1, .ptr b2 o2 s2] =>
    match cstrBytes m b1 o1 s1 false, cstrBytes m b2 o2 s2 false with
    | some bs1, some bs2 =>
      let c := strverscmpBytes bs1.toArray bs2.toArray
      .ok (.int .i32 (cmpResult o c)) m os
    | _, _ => .ub
  | _ => .ub

private def stripTrailingSlashes (arr : Array UInt8) : Nat → Nat
  | 0 => 0
  | k + 1 => if arr.getD k 0 == 47 then stripTrailingSlashes arr k else k + 1

/-- `char *__xpg_basename(char *path)` (POSIX `basename`). -/
def xpgBasename (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.null] => getOrAllocStaticCstr o "__xpg_basename_dot" [46] m os
  | [.ptr b off sub] =>
    match cstrBytes m b off sub false with
    | none => .ub
    | some bs =>
      if bs.isEmpty then getOrAllocStaticCstr o "__xpg_basename_dot" [46] m os
      else
        let arr := bs.toArray
        let endPos := stripTrailingSlashes arr arr.size
        if endPos == 0 then getOrAllocStaticCstr o "__xpg_basename_slash" [47] m os
        else
          let startPos :=
            match findLastIdx (bs.take endPos) 47 with
            | some k => k + 1
            | none => 0
          let retPtr : Val := .ptr b (Int64.ofInt (off.toInt + startPos)) sub
          if endPos < bs.length then
            match m.writeBytes b (Int64.ofInt (off.toInt + endPos)) sub [.byte 0] with
            | some m' => .ok retPtr m' os
            | none => .ub
          else .ok retPtr m os
  | _ => .ub

/-! ## 2. Real Numeric Parsers -/

private def digitVal? (b : UInt8) : Option Nat :=
  if 48 ≤ b && b ≤ 57 then some (b.toNat - 48)
  else if 65 ≤ b && b ≤ 90 then some (b.toNat - 55)
  else if 97 ≤ b && b ≤ 122 then some (b.toNat - 87)
  else none

private def digitInBase? (b : UInt8) (base : Nat) : Option Nat :=
  (digitVal? b).bind fun d => if d < base then some d else none

private def skipSpacesArr (arr : Array UInt8) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    match arr[i]? with
    | some b => if isAsciiSpace b then skipSpacesArr arr fuel (i + 1) else i
    | none => i

private def scanIntDigits (arr : Array UInt8) (base maxMag : Nat) :
    Nat → Nat → Nat → Bool → Bool → Nat × Nat × Bool × Bool
  | 0, i, acc, ovf, any => (i, acc, ovf, any)
  | fuel + 1, i, acc, ovf, any =>
    match (arr[i]?).bind (digitInBase? · base) with
    | some d =>
      if ovf then scanIntDigits arr base maxMag fuel (i + 1) acc true true
      else
        let nextAcc := acc * base + d
        if nextAcc > maxMag then scanIntDigits arr base maxMag fuel (i + 1) maxMag true true
        else scanIntDigits arr base maxMag fuel (i + 1) nextAcc false true
    | none => (i, acc, ovf, any)

/-- Result of parsing an integer string: `(value, endIdx, errNo?)`. -/
private def parseIntCore (bs : List UInt8) (baseArg : Int) (isSigned : Bool) :
    Int × Nat × Option Int :=
  if baseArg != 0 && (baseArg < 2 || baseArg > 36) then
    (0, 0, some errnoEINVAL)
  else
    let arr := bs.toArray
    let i0 := skipSpacesArr arr arr.size 0
    let (neg, i1) :=
      match arr[i0]? with
      | some 45 => (true, i0 + 1)  -- '-'
      | some 43 => (false, i0 + 1) -- '+'
      | _ => (false, i0)
    let hasHexPrefix :=
      (baseArg == 0 || baseArg == 16) &&
      arr[i1]? == some 48 &&
      (arr[i1 + 1]? == some 120 || arr[i1 + 1]? == some 88) &&
      ((arr[i1 + 2]?).bind (digitInBase? · 16)).isSome
    let (effBase, i2) :=
      if hasHexPrefix then (16, i1 + 2)
      else if baseArg == 0 && arr[i1]? == some 48 then (8, i1)
      else if baseArg == 0 then (10, i1)
      else (baseArg.toNat, i1)
    let maxMag : Nat :=
      if isSigned then
        if neg then 2 ^ 63 else 2 ^ 63 - 1
      else 2 ^ 64 - 1
    let (endIdx, acc, ovf, any) := scanIntDigits arr effBase maxMag (arr.size - i2 + 1) i2 0 false false
    if !any then (0, 0, none)
    else if ovf then
      let clamped : Int :=
        if isSigned then
          if neg then -(2 ^ 63 : Int) else (2 ^ 63 - 1 : Int)
        else (2 ^ 64 - 1 : Int)
      (clamped, endIdx, some errnoERANGE)
    else
      let v : Int := if neg then -(acc : Int) else (acc : Int)
      (v, endIdx, none)

private def strtoIntCommon (isSigned : Bool) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off sub, endptrArg, .int .i32 baseBv] =>
    match cstrBytes m b off sub false with
    | none => .ub
    | some bs =>
      let (res, endIdx, err?) := parseIntCore bs baseBv.toInt isSigned
      let m1? : Option Mem :=
        match endptrArg with
        | .null => some m
        | .ptr be oe se => writePtrAt m be oe se (.ptr b (Int64.ofInt (off.toInt + endIdx)) sub)
        | _ => none
      match m1? with
      | none => .ub
      | some m1 =>
        let m2 := match err? with | some e => setErrno m1 os e | none => m1
        if isSigned then .ok (.int .i64 (BitVec.ofInt 64 res)) m2 os
        else .ok (.int .u64 (BitVec.ofInt 64 res)) m2 os
  | _ => .ub

/-- `long strtol(const char *nptr, char **endptr, int base)` (also `__isoc23_strtol`). -/
def strtol (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  strtoIntCommon true args m os

/-- `long long strtoll(const char *nptr, char **endptr, int base)`. -/
def strtoll (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  strtoIntCommon true args m os

/-- `unsigned long strtoul(const char *nptr, char **endptr, int base)` (also `__isoc23_strtoul`). -/
def strtoul (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  strtoIntCommon false args m os

/-- `unsigned long long strtoull(const char *nptr, char **endptr, int base)`. -/
def strtoull (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  strtoIntCommon false args m os

/-- `int atoi(const char *nptr)`. -/
def atoi (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off sub] =>
    match cstrBytes m b off sub false with
    | some bs =>
      let (res, _, _) := parseIntCore bs 10 true
      .ok (.int .i32 (BitVec.ofInt 32 res)) m os
    | none => .ub
  | _ => .ub

/-- `long atol(const char *nptr)`. -/
def atol (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off sub] =>
    match cstrBytes m b off sub false with
    | some bs =>
      let (res, _, _) := parseIntCore bs 10 true
      .ok (.int .i64 (BitVec.ofInt 64 res)) m os
    | none => .ub
  | _ => .ub

/-- `long long atoll(const char *nptr)`. -/
def atoll (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  atol args m os

private def posZeroVal : FloatKind → FloatVal
  | .f64 => ⟨.f64, 0x0000000000000000⟩
  | .f32 => ⟨.f32, 0x00000000⟩

private def negZeroVal : FloatKind → FloatVal
  | .f64 => ⟨.f64, 0x8000000000000000⟩
  | .f32 => ⟨.f32, 0x80000000⟩

private def posInfVal : FloatKind → FloatVal
  | .f64 => ⟨.f64, 0x7FF0000000000000⟩
  | .f32 => ⟨.f32, 0x7F800000⟩

private def negInfVal : FloatKind → FloatVal
  | .f64 => ⟨.f64, 0xFFF0000000000000⟩
  | .f32 => ⟨.f32, 0xFF800000⟩

private def posNanVal : FloatKind → FloatVal
  | .f64 => ⟨.f64, 0x7FF8000000000000⟩
  | .f32 => ⟨.f32, 0x7FC00000⟩

private def negNanVal : FloatKind → FloatVal
  | .f64 => ⟨.f64, 0xFFF8000000000000⟩
  | .f32 => ⟨.f32, 0xFFC00000⟩

private def matchCIArr (arr : Array UInt8) (pos : Nat) (pat : List UInt8) : Bool :=
  let rec go (j : Nat) : List UInt8 → Bool
    | [] => true
    | p :: ps =>
      match arr[pos + j]? with
      | some b => if asciiLower b == p then go (j + 1) ps else false
      | none => false
  go 0 pat

private def scanNanParen (arr : Array UInt8) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    match arr[i]? with
    | some 41 => some (i + 1)
    | some b =>
      if (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || b == 95 then
        scanNanParen arr fuel (i + 1)
      else none
    | none => none

private def scanDecInt (arr : Array UInt8) :
    Nat → Nat → Nat → Nat → Int → Bool → Nat × Nat × Nat × Int × Bool
  | 0, i, mant, sig, extraExp, any => (i, mant, sig, extraExp, any)
  | fuel + 1, i, mant, sig, extraExp, any =>
    match arr[i]? with
    | some b =>
      if isAsciiDigit b then
        let d := b.toNat - 48
        if sig == 0 && d == 0 then
          scanDecInt arr fuel (i + 1) 0 0 extraExp true
        else if sig < 18 then
          scanDecInt arr fuel (i + 1) (mant * 10 + d) (sig + 1) extraExp true
        else
          scanDecInt arr fuel (i + 1) mant sig (extraExp + 1) true
      else (i, mant, sig, extraExp, any)
    | none => (i, mant, sig, extraExp, any)

private def scanDecFrac (arr : Array UInt8) :
    Nat → Nat → Nat → Nat → Int → Bool → Nat × Nat × Nat × Int × Bool
  | 0, i, mant, sig, extraExp, any => (i, mant, sig, extraExp, any)
  | fuel + 1, i, mant, sig, extraExp, any =>
    match arr[i]? with
    | some b =>
      if isAsciiDigit b then
        let d := b.toNat - 48
        if sig == 0 && d == 0 then
          scanDecFrac arr fuel (i + 1) 0 0 (extraExp - 1) true
        else if sig < 18 then
          scanDecFrac arr fuel (i + 1) (mant * 10 + d) (sig + 1) (extraExp - 1) true
        else
          scanDecFrac arr fuel (i + 1) mant sig extraExp true
      else (i, mant, sig, extraExp, any)
    | none => (i, mant, sig, extraExp, any)

private def scanExpDigits (arr : Array UInt8) : Nat → Nat → Nat → Bool → Nat × Nat × Bool
  | 0, i, acc, any => (i, acc, any)
  | fuel + 1, i, acc, any =>
    match arr[i]? with
    | some b =>
      if isAsciiDigit b then
        let d := b.toNat - 48
        let acc' := if acc < 100000 then acc * 10 + d else acc
        scanExpDigits arr fuel (i + 1) acc' true
      else (i, acc, any)
    | none => (i, acc, any)

private def pow10Aux : Nat → Float → Nat → Float
  | 0, _, _ => 1.0
  | fuel + 1, base, exp =>
    if exp == 0 then 1.0
    else if exp % 2 == 1 then base * pow10Aux fuel (base * base) (exp / 2)
    else pow10Aux fuel (base * base) (exp / 2)

private def pow10 (n : Nat) : Float :=
  pow10Aux 12 10.0 n

private def scaleByPow10 (f : Float) (e : Int) : Float :=
  if e == 0 then f
  else if e > 0 then
    let n := e.toNat
    if n ≤ 300 then f * pow10 n
    else (f * pow10 300) * pow10 (n - 300)
  else
    let n := (-e).toNat
    if n ≤ 300 then f / pow10 n
    else (f / pow10 300) / pow10 (n - 300)

private def parseFloatCore (kind : FloatKind) (bs : List UInt8) : FloatVal × Nat × Bool :=
  let arr := bs.toArray
  let i0 := skipSpacesArr arr arr.size 0
  let (neg, i1) :=
    match arr[i0]? with
    | some 45 => (true, i0 + 1)
    | some 43 => (false, i0 + 1)
    | _ => (false, i0)
  if matchCIArr arr i1 (stringToBytes "infinity") then
    (if neg then negInfVal kind else posInfVal kind, i1 + 8, false)
  else if matchCIArr arr i1 (stringToBytes "inf") then
    (if neg then negInfVal kind else posInfVal kind, i1 + 3, false)
  else if matchCIArr arr i1 (stringToBytes "nan") then
    let endIdx :=
      if arr[i1 + 3]? == some 40 then
        (scanNanParen arr (arr.size - (i1 + 4) + 1) (i1 + 4)).getD (i1 + 3)
      else i1 + 3
    (if neg then negNanVal kind else posNanVal kind, endIdx, false)
  else
    let (i2, m1, s1, e1, anyInt) := scanDecInt arr (arr.size - i1 + 1) i1 0 0 0 false
    let (i3, m2, _, e2, anyFrac) :=
      if arr[i2]? == some 46 then
        scanDecFrac arr (arr.size - (i2 + 1) + 1) (i2 + 1) m1 s1 e1 false
      else (i2, m1, s1, e1, false)
    if !anyInt && !anyFrac then (posZeroVal kind, 0, false)
    else
      let (iEnd, totalExp) :=
        if arr[i3]? == some 101 || arr[i3]? == some 69 then
          let (expNeg, iExp0) :=
            match arr[i3 + 1]? with
            | some 45 => (true, i3 + 2)
            | some 43 => (false, i3 + 2)
            | _ => (false, i3 + 1)
          let (iExpEnd, expMag, anyExp) := scanExpDigits arr (arr.size - iExp0 + 1) iExp0 0 false
          if anyExp then
            let expVal : Int := if expNeg then -(expMag : Int) else (expMag : Int)
            (iExpEnd, e2 + expVal)
          else (i3, e2)
        else (i3, e2)
      if m2 == 0 then
        (if neg then negZeroVal kind else posZeroVal kind, iEnd, false)
      else if totalExp > 350 then
        (if neg then negInfVal kind else posInfVal kind, iEnd, true)
      else if totalExp < -350 then
        (if neg then negZeroVal kind else posZeroVal kind, iEnd, true)
      else
        let fMag := scaleByPow10 (Float.ofInt (m2 : Int)) totalExp
        let fSigned := if neg then -fMag else fMag
        let fv := FloatVal.ofFloat kind fSigned
        if fv.isInf then
          (if neg then negInfVal kind else posInfVal kind, iEnd, true)
        else if !fv.isTruthy then
          (if neg then negZeroVal kind else posZeroVal kind, iEnd, true)
        else (fv, iEnd, false)

private def strtoFloatCommon (kind : FloatKind) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off sub, endptrArg] =>
    match cstrBytes m b off sub false with
    | none => .ub
    | some bs =>
      let (fv, endIdx, erange) := parseFloatCore kind bs
      let m1? : Option Mem :=
        match endptrArg with
        | .null => some m
        | .ptr be oe se => writePtrAt m be oe se (.ptr b (Int64.ofInt (off.toInt + endIdx)) sub)
        | _ => none
      match m1? with
      | none => .ub
      | some m1 =>
        let m2 := if erange then setErrno m1 os errnoERANGE else m1
        .ok (.flt fv) m2 os
  | _ => .ub

/-- `double strtod(const char *nptr, char **endptr)`. -/
def strtod (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  strtoFloatCommon .f64 args m os

/-- `float strtof(const char *nptr, char **endptr)`. -/
def strtof (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  strtoFloatCommon .f32 args m os

/-! ## 3. Real glibc x86-64 `<ctype.h>` Tables & Functions -/

private def ctypeMask (c : Nat) : Nat :=
  if c ≥ 128 then 0
  else
    let isUp := 65 ≤ c && c ≤ 90
    let isLo := 97 ≤ c && c ≤ 122
    let isAl := isUp || isLo
    let isDi := 48 ≤ c && c ≤ 57
    let isXd := isDi || (65 ≤ c && c ≤ 70) || (97 ≤ c && c ≤ 102)
    let isSp := c == 32 || (9 ≤ c && c ≤ 13)
    let isPr := 32 ≤ c && c ≤ 126
    let isGr := 33 ≤ c && c ≤ 126
    let isBl := c == 32 || c == 9
    let isCn := c ≤ 31 || c == 127
    let isAn := isAl || isDi
    let isPu := isGr && !isAn
    (if isUp then 0x0100 else 0) |||
    (if isLo then 0x0200 else 0) |||
    (if isAl then 0x0400 else 0) |||
    (if isDi then 0x0800 else 0) |||
    (if isXd then 0x1000 else 0) |||
    (if isSp then 0x2000 else 0) |||
    (if isPr then 0x4000 else 0) |||
    (if isGr then 0x8000 else 0) |||
    (if isBl then 0x0001 else 0) |||
    (if isCn then 0x0002 else 0) |||
    (if isPu then 0x0004 else 0) |||
    (if isAn then 0x0008 else 0)

private def ctypeLowerEntry (slot : Nat) : Int :=
  if slot < 127 then (slot + 128 : Int)
  else if slot == 127 then -1
  else
    let ch := slot - 128
    if 65 ≤ ch && ch ≤ 90 then (ch + 32 : Int) else (ch : Int)

private def ctypeUpperEntry (slot : Nat) : Int :=
  if slot < 127 then (slot + 128 : Int)
  else if slot == 127 then -1
  else
    let ch := slot - 128
    if 97 ≤ ch && ch ≤ 122 then (ch - 32 : Int) else (ch : Int)

/-- `const unsigned short **__ctype_b_loc(void)`. -/
def ctypeBLoc (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [] =>
    let allocFresh (_ : Unit) : ExtOutcome :=
      let tableBytes : List MemByte :=
        (List.range 384).flatMap fun i =>
          leU16 (if i < 128 then 0 else ctypeMask (i - 128))
      match allocRawBlock o 0 8 (by decide) .ro .global tableBytes m with
      | some (.ptr tableBid _ _, m1) =>
        let tblPtr : Val := .ptr tableBid 256 ⟨0, 768, by decide⟩
        match allocRawBlock o 1 8 (by decide) .ro .global (Mem.encodePtr tableBid 256 ⟨0, 768, by decide⟩) m1 with
        | some (ptrVal', m2) => .ok ptrVal' m2 (setExtVals os "__ctype_b_loc" [ptrVal', tblPtr])
        | none => .ub
      | _ => .ub
    match getExtVals os "__ctype_b_loc" with
    | [ptrVal@(.ptr pb _ _), .ptr tb _ _] =>
      if (m.blocks pb).isSome && (m.blocks tb).isSome then .ok ptrVal m os
      else allocFresh ()
    | _ => allocFresh ()
  | _ => .ub

private def ctypeCaseLoc (o : Oracle) (key : String) (entryFn : Nat → Int)
    (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [] =>
    let allocFresh (_ : Unit) : ExtOutcome :=
      let tableBytes : List MemByte :=
        (List.range 384).flatMap fun i => leI32 (entryFn i)
      match allocRawBlock o 0 8 (by decide) .ro .global tableBytes m with
      | some (.ptr tableBid _ _, m1) =>
        let tblPtr : Val := .ptr tableBid 512 ⟨0, 1536, by decide⟩
        match allocRawBlock o 1 8 (by decide) .ro .global (Mem.encodePtr tableBid 512 ⟨0, 1536, by decide⟩) m1 with
        | some (ptrVal', m2) => .ok ptrVal' m2 (setExtVals os key [ptrVal', tblPtr])
        | none => .ub
      | _ => .ub
    match getExtVals os key with
    | [ptrVal@(.ptr pb _ _), .ptr tb _ _] =>
      if (m.blocks pb).isSome && (m.blocks tb).isSome then .ok ptrVal m os
      else allocFresh ()
    | _ => allocFresh ()
  | _ => .ub

/-- `const int32_t **__ctype_tolower_loc(void)`. -/
def ctypeTolowerLoc (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  ctypeCaseLoc o "__ctype_tolower_loc" ctypeLowerEntry args m os

/-- `const int32_t **__ctype_toupper_loc(void)`. -/
def ctypeToupperLoc (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  ctypeCaseLoc o "__ctype_toupper_loc" ctypeUpperEntry args m os

private def ctypePred (mask : Nat) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 c] =>
    let ci := c.toInt
    if -128 ≤ ci && ci ≤ 255 then
      let hit := if 0 ≤ ci then (ctypeMask ci.toNat &&& mask) != 0 else false
      .ok (.int .i32 (if hit then 1 else 0)) m os
    else .ub
  | _ => .ub

/-- `int isalnum(int c)`. -/
def isalnum (args : List Val) (m : Mem) (os : OSState) : ExtOutcome := ctypePred 0x0008 args m os
/-- `int isalpha(int c)`. -/
def isalpha (args : List Val) (m : Mem) (os : OSState) : ExtOutcome := ctypePred 0x0400 args m os
/-- `int isdigit(int c)`. -/
def isdigit (args : List Val) (m : Mem) (os : OSState) : ExtOutcome := ctypePred 0x0800 args m os
/-- `int isxdigit(int c)`. -/
def isxdigit (args : List Val) (m : Mem) (os : OSState) : ExtOutcome := ctypePred 0x1000 args m os
/-- `int isspace(int c)`. -/
def isspace (args : List Val) (m : Mem) (os : OSState) : ExtOutcome := ctypePred 0x2000 args m os
/-- `int isupper(int c)`. -/
def isupper (args : List Val) (m : Mem) (os : OSState) : ExtOutcome := ctypePred 0x0100 args m os
/-- `int islower(int c)`. -/
def islower (args : List Val) (m : Mem) (os : OSState) : ExtOutcome := ctypePred 0x0200 args m os
/-- `int isprint(int c)`. -/
def isprint (args : List Val) (m : Mem) (os : OSState) : ExtOutcome := ctypePred 0x4000 args m os
/-- `int iscntrl(int c)`. -/
def iscntrl (args : List Val) (m : Mem) (os : OSState) : ExtOutcome := ctypePred 0x0002 args m os
/-- `int ispunct(int c)`. -/
def ispunct (args : List Val) (m : Mem) (os : OSState) : ExtOutcome := ctypePred 0x0004 args m os
/-- `int isgraph(int c)`. -/
def isgraph (args : List Val) (m : Mem) (os : OSState) : ExtOutcome := ctypePred 0x8000 args m os
/-- `int isblank(int c)`. -/
def isblank (args : List Val) (m : Mem) (os : OSState) : ExtOutcome := ctypePred 0x0001 args m os

/-- `int tolower(int c)`. -/
def tolower (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 c] =>
    let ci := c.toInt
    if -128 ≤ ci && ci ≤ 255 then
      let res := if 65 ≤ ci && ci ≤ 90 then ci + 32 else ci
      .ok (.int .i32 (BitVec.ofInt 32 res)) m os
    else .ub
  | _ => .ub

/-- `int toupper(int c)`. -/
def toupper (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 c] =>
    let ci := c.toInt
    if -128 ≤ ci && ci ≤ 255 then
      let res := if 97 ≤ ci && ci ≤ 122 then ci - 32 else ci
      .ok (.int .i32 (BitVec.ofInt 32 res)) m os
    else .ub
  | _ => .ub

/-! ## 4. C-Callback `qsort` and `bsearch` -/

private def swapElems (b : BlockId) (off : Int64) (sub : SubObj) (size i j : Nat)
    (m : Mem) : Option Mem := do
  let oi := Int64.ofInt (off.toInt + (i * size : Int))
  let oj := Int64.ofInt (off.toInt + (j * size : Int))
  let bi ← m.readBytes b oi sub size
  let bj ← m.readBytes b oj sub size
  let m1 ← m.writeBytes b oi sub bj
  m1.writeBytes b oj sub bi

private def qsortLoop (b : BlockId) (off : Int64) (sub : SubObj)
    (nmemb size : Nat) (cmpFn : Val) :
    Nat → List Nat → Nat → Nat → Mem → OSState → ExtOutcome
  | 0, _, _, _, _, _ => .ub
  | _ + 1, [], _, _, m, os => .ok .void m os
  | fuel + 1, gap :: restGaps, i, j, m, os =>
    if i ≥ nmemb then
      match restGaps with
      | [] => .ok .void m os
      | g2 :: gs => qsortLoop b off sub nmemb size cmpFn fuel (g2 :: gs) g2 g2 m os
    else if j < gap then
      qsortLoop b off sub nmemb size cmpFn fuel (gap :: restGaps) (i + 1) (i + 1) m os
    else
      let p1 : Val := .ptr b (Int64.ofInt (off.toInt + ((j - gap) * size : Int))) sub
      let p2 : Val := .ptr b (Int64.ofInt (off.toInt + (j * size : Int))) sub
      .callFn cmpFn [p1, p2] m os fun rv mNext osNext =>
        match rv with
        | .int .i32 c =>
          if c.toInt > 0 then
            match swapElems b off sub size (j - gap) j mNext with
            | some mSwapped =>
              let j' := j - gap
              if j' ≥ gap then
                qsortLoop b off sub nmemb size cmpFn fuel (gap :: restGaps) i j' mSwapped osNext
              else
                qsortLoop b off sub nmemb size cmpFn fuel (gap :: restGaps) (i + 1) (i + 1) mSwapped osNext
            | none => .ub
          else
            qsortLoop b off sub nmemb size cmpFn fuel (gap :: restGaps) (i + 1) (i + 1) mNext osNext
        | _ => .ub

/-- `void qsort(void *base, size_t nmemb, size_t size, int (*compar)(const void *, const void *))`. -/
def qsort (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [base, .int .u64 nmembBv, .int .u64 sizeBv, cmpFn@(.fnPtr _ _)] =>
    let nmemb := nmembBv.toNat
    let size := sizeBv.toNat
    if nmemb ≤ 1 || size == 0 then
      if liveOrNull m base then .ok .void m os else .ub
    else match base with
      | .ptr b off sub =>
        let total := nmemb * size
        if total < ptrDiffLimit && writableAt m base total then
          let gaps := [1750, 701, 301, 132, 57, 23, 10, 4, 1].filter (· < nmemb)
          match gaps with
          | g0 :: gs =>
            let fuel := (gaps.length + 1) * (nmemb * (nmemb + 1) + 2)
            qsortLoop b off sub nmemb size cmpFn fuel (g0 :: gs) g0 g0 m os
          | [] => .ok .void m os
        else .ub
      | _ => .ub
  | _ => .ub

private def bsearchLoop (key : Val) (b : BlockId) (off : Int64) (sub : SubObj)
    (size : Nat) (cmpFn : Val) :
    Nat → Nat → Nat → Mem → OSState → ExtOutcome
  | 0, _, _, _, _ => .ub
  | fuel + 1, lo, hi, m, os =>
    if lo ≥ hi then .ok .null m os
    else
      let mid := lo + (hi - lo) / 2
      let elemPtr : Val := .ptr b (Int64.ofInt (off.toInt + (mid * size : Int))) sub
      .callFn cmpFn [key, elemPtr] m os fun rv mNext osNext =>
        match rv with
        | .int .i32 c =>
          if c.toInt == 0 then .ok elemPtr mNext osNext
          else if c.toInt < 0 then bsearchLoop key b off sub size cmpFn fuel lo mid mNext osNext
          else bsearchLoop key b off sub size cmpFn fuel (mid + 1) hi mNext osNext
        | _ => .ub

/-- `void *bsearch(const void *key, const void *base, size_t nmemb, size_t size, int (*compar)(...))`. -/
def bsearch (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [key, base, .int .u64 nmembBv, .int .u64 sizeBv, cmpFn@(.fnPtr _ _)] =>
    if !liveOrNull m key then .ub
    else
      let nmemb := nmembBv.toNat
      let size := sizeBv.toNat
      if nmemb == 0 then
        if liveOrNull m base then .ok .null m os else .ub
      else match base with
        | .ptr b off sub =>
          let total := nmemb * size
          if total < ptrDiffLimit && readableAt m base total then
            bsearchLoop key b off sub size cmpFn 66 0 nmemb m os
          else .ub
        | _ => .ub
  | _ => .ub

/-! ## 5. Pattern Matching (`fnmatch`, `regex`, `glob`) -/

private def fnmatchBracketLoop (pat : Array UInt8) (ch : UInt8) (noescape casefold : Bool) :
    Nat → Nat → Bool → Bool → Option (Bool × Nat)
  | 0, _, _, _ => none
  | fuel + 1, k, first, matched =>
    match pat[k]? with
    | none => none
    | some b =>
      if !first && b == 93 then some (matched, k + 1)
      else
        let atom? : Option (UInt8 × Nat) :=
          if !noescape && b == 92 then
            match pat[k + 1]? with
            | some esc => some (esc, k + 2)
            | none => none
          else some (b, k + 1)
        match atom? with
        | none => none
        | some (c1, k1) =>
          if pat[k1]? == some 45 && pat[k1 + 1]? != some 93 && pat[k1 + 1]?.isSome then
            let endAtom? : Option (UInt8 × Nat) :=
              match pat[k1 + 1]? with
              | some b2 =>
                if !noescape && b2 == 92 then
                  match pat[k1 + 2]? with
                  | some esc2 => some (esc2, k1 + 3)
                  | none => none
                else some (b2, k1 + 2)
              | none => none
            match endAtom? with
            | none => none
            | some (c2, k2) =>
              let inRange :=
                if casefold then
                  let lc := asciiLower ch
                  (c1 ≤ ch && ch ≤ c2) || (asciiLower c1 ≤ lc && lc ≤ asciiLower c2)
                else c1 ≤ ch && ch ≤ c2
              fnmatchBracketLoop pat ch noescape casefold fuel k2 false (matched || inRange)
          else
            let eq1 := if casefold then asciiLower c1 == asciiLower ch else c1 == ch
            fnmatchBracketLoop pat ch noescape casefold fuel k1 false (matched || eq1)

private def fnmatchBracket (pat : Array UInt8) (pi : Nat) (ch : UInt8)
    (noescape casefold : Bool) : Option (Bool × Nat) :=
  let k0 := pi + 1
  let (neg, k1) :=
    match pat[k0]? with
    | some 33 | some 94 => (true, k0 + 1)
    | _ => (false, k0)
  (fnmatchBracketLoop pat ch noescape casefold (pat.size - k1 + 1) k1 true false).map
    fun (matched, nextPi) => (if neg then !matched else matched, nextPi)

private def fnmatchGo (pat str : Array UInt8) (pathname noescape period casefold : Bool) :
    Nat → Nat → Nat → Option Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, pi, si, starPi?, starSi =>
    let isLeadDot (pos : Nat) : Bool :=
      period && str.getD pos 0 == 46 && (pos == 0 || (pathname && str.getD (pos - 1) 0 == 47))
    let charEq (a b : UInt8) : Bool :=
      if casefold then asciiLower a == asciiLower b else a == b
    let backtrack (_ : Unit) : Bool :=
      match starPi? with
      | some sp =>
        if starSi < str.size && !(pathname && str.getD starSi 0 == 47) then
          fnmatchGo pat str pathname noescape period casefold fuel sp (starSi + 1) (some sp) (starSi + 1)
        else false
      | none => false
    if pi < pat.size then
      let p := pat.getD pi 0
      if p == 42 then -- '*'
        if si < str.size && isLeadDot si then backtrack ()
        else fnmatchGo pat str pathname noescape period casefold fuel (pi + 1) si (some (pi + 1)) si
      else if p == 63 then -- '?'
        if si < str.size && !(pathname && str.getD si 0 == 47) && !isLeadDot si then
          fnmatchGo pat str pathname noescape period casefold fuel (pi + 1) (si + 1) starPi? starSi
        else backtrack ()
      else if p == 91 then -- '['
        if si < str.size then
          let ch := str.getD si 0
          match fnmatchBracket pat pi ch noescape casefold with
          | some (matched, nextPi) =>
            if matched && !(pathname && ch == 47) && !isLeadDot si then
              fnmatchGo pat str pathname noescape period casefold fuel nextPi (si + 1) starPi? starSi
            else backtrack ()
          | none =>
            if charEq 91 ch then
              fnmatchGo pat str pathname noescape period casefold fuel (pi + 1) (si + 1) starPi? starSi
            else backtrack ()
        else backtrack ()
      else if p == 92 && !noescape then -- '\'
        match pat[pi + 1]? with
        | some esc =>
          if si < str.size && charEq esc (str.getD si 0) then
            fnmatchGo pat str pathname noescape period casefold fuel (pi + 2) (si + 1) starPi? starSi
          else backtrack ()
        | none => false
      else
        if si < str.size && charEq p (str.getD si 0) then
          fnmatchGo pat str pathname noescape period casefold fuel (pi + 1) (si + 1) starPi? starSi
        else backtrack ()
    else
      if si == str.size then true else backtrack ()

/-- `int fnmatch(const char *pattern, const char *string, int flags)`. -/
def fnmatch (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bp op sp, .ptr bs os_ ss, .int .i32 flagsBv] =>
    match cstrBytes m bp op sp false, cstrBytes m bs os_ ss false with
    | some patBs, some strBs =>
      let fl := flagsBv.toNat
      let pat := patBs.toArray
      let str := strBs.toArray
      let fuel := (pat.size + 1) * (str.size + 2) + 2
      let ok := fnmatchGo pat str ((fl &&& 1) != 0) ((fl &&& 2) != 0) ((fl &&& 4) != 0) ((fl &&& 16) != 0)
        fuel 0 0 none 0
      .ok (.int .i32 (if ok then 0 else 1)) m os
    | _, _ => .ub
  | _ => .ub

/-! ### POSIX Regular Expressions (`regcomp`, `regexec`, `regfree`, `regerror`) -/

private inductive RegexAtom where
  | lit (c : UInt8)
  | dot
  | anchorBol
  | anchorEol
  | charClass (neg : Bool) (ranges : List (UInt8 × UInt8))
  deriving Inhabited

private inductive RegexNode where
  | empty
  | atom (a : RegexAtom)
  | seq (a b : RegexNode)
  | alt (a b : RegexNode)
  | rep (inner : RegexNode) (minC : Nat) (maxC? : Option Nat)
  | group (idx : Nat) (inner : RegexNode)
  deriving Inhabited

private inductive RegInst where
  | atom (a : RegexAtom)
  | assert (a : RegexAtom)
  | jmp (target : Nat)
  | split (l1 l2 : Nat)
  | save (slot : Nat)
  | accept
  deriving Inhabited

private def posixClassRanges (nameBs : List UInt8) : Option (List (UInt8 × UInt8)) :=
  if nameBs == stringToBytes "digit" then some [(48, 57)]
  else if nameBs == stringToBytes "lower" then some [(97, 122)]
  else if nameBs == stringToBytes "upper" then some [(65, 90)]
  else if nameBs == stringToBytes "alpha" then some [(65, 90), (97, 122)]
  else if nameBs == stringToBytes "alnum" then some [(48, 57), (65, 90), (97, 122)]
  else if nameBs == stringToBytes "xdigit" then some [(48, 57), (65, 70), (97, 102)]
  else if nameBs == stringToBytes "space" then some [(9, 13), (32, 32)]
  else if nameBs == stringToBytes "blank" then some [(9, 9), (32, 32)]
  else if nameBs == stringToBytes "cntrl" then some [(0, 31), (127, 127)]
  else if nameBs == stringToBytes "print" then some [(32, 126)]
  else if nameBs == stringToBytes "graph" then some [(33, 126)]
  else if nameBs == stringToBytes "punct" then some [(33, 47), (58, 64), (91, 96), (123, 126)]
  else none

private def scanPosixClassEnd (pat : Array UInt8) : Nat → Nat → List UInt8 → Option (List UInt8 × Nat)
  | 0, _, _ => none
  | fuel + 1, k, acc =>
    match pat[k]?, pat[k + 1]? with
    | some 58, some 93 => some (acc.reverse, k + 2) -- ":]"
    | some b, _ => scanPosixClassEnd pat fuel (k + 1) (b :: acc)
    | none, _ => none

private def parseRegexBracketLoop (pat : Array UInt8) :
    Nat → Nat → Bool → List (UInt8 × UInt8) → Except Int (List (UInt8 × UInt8) × Nat)
  | 0, _, _, _ => .error 2
  | fuel + 1, k, first, acc =>
    match pat[k]? with
    | none => .error 2
    | some b =>
      if !first && b == 93 then .ok (acc.reverse, k + 1)
      else if b == 91 && pat[k + 1]? == some 58 then -- "[:"
        match scanPosixClassEnd pat (pat.size - (k + 2) + 1) (k + 2) [] with
        | some (nameBs, kNext) =>
          match posixClassRanges nameBs with
          | some rs => parseRegexBracketLoop pat fuel kNext false (rs.reverse ++ acc)
          | none => .error 2
        | none => .error 2
      else if pat[k + 1]? == some 45 && pat[k + 2]? != some 93 && pat[k + 2]?.isSome then
        let c2 := pat.getD (k + 2) 0
        if b ≤ c2 then parseRegexBracketLoop pat fuel (k + 3) false ((b, c2) :: acc)
        else .error 2
      else
        parseRegexBracketLoop pat fuel (k + 1) false ((b, b) :: acc)

private def parseRegexBracket (pat : Array UInt8) (pi : Nat) : Except Int (RegexAtom × Nat) :=
  let k0 := pi + 1
  let (neg, k1) :=
    if pat[k0]? == some 94 then (true, k0 + 1) else (false, k0)
  match parseRegexBracketLoop pat (pat.size - k1 + 1) k1 true [] with
  | .ok (rs, nextPos) => .ok (.charClass neg rs, nextPos)
  | .error e => .error e

private def scanBraceNat (pat : Array UInt8) : Nat → Nat → Nat → Bool → Nat × Nat × Bool
  | 0, pos, acc, any => (pos, acc, any)
  | fuel + 1, pos, acc, any =>
    match pat[pos]? with
    | some b =>
      if isAsciiDigit b then
        scanBraceNat pat fuel (pos + 1) (min 256 (acc * 10 + (b.toNat - 48))) true
      else (pos, acc, any)
    | none => (pos, acc, any)

private def parseBraceQuant (pat : Array UInt8) (ext : Bool) (pos : Nat) :
    Option (Nat × Option Nat × Nat) :=
  let start? : Option Nat :=
    if ext && pat[pos]? == some 123 then some (pos + 1)
    else if !ext && pat[pos]? == some 92 && pat[pos + 1]? == some 123 then some (pos + 2)
    else none
  match start? with
  | none => none
  | some p0 =>
    let closeAt (q : Nat) : Option Nat :=
      if ext && pat[q]? == some 125 then some (q + 1)
      else if !ext && pat[q]? == some 92 && pat[q + 1]? == some 125 then some (q + 2)
      else none
    let (p1, mVal, anyM) := scanBraceNat pat (pat.size - p0 + 1) p0 0 false
    if !anyM then none
    else match closeAt p1 with
      | some pEnd => some (mVal, some mVal, pEnd)
      | none =>
        if pat[p1]? == some 44 then -- ','
          match closeAt (p1 + 1) with
          | some pEnd => some (mVal, none, pEnd)
          | none =>
            let (p2, nVal, anyN) := scanBraceNat pat (pat.size - (p1 + 1) + 1) (p1 + 1) 0 false
            if anyN && mVal ≤ nVal then
              (closeAt p2).map fun pEnd => (mVal, some nVal, pEnd)
            else none
        else none

private def applyQuant (pat : Array UInt8) (ext : Bool) (node : RegexNode)
    (pos ng : Nat) : Except Int (RegexNode × Nat × Nat) :=
  match pat[pos]? with
  | some 42 => .ok (.rep node 0 none, pos + 1, ng) -- '*'
  | some 43 => if ext then .ok (.rep node 1 none, pos + 1, ng) else .ok (node, pos, ng)
  | some 63 => if ext then .ok (.rep node 0 (some 1), pos + 1, ng) else .ok (node, pos, ng)
  | some 92 =>
    if !ext && pat[pos + 1]? == some 43 then .ok (.rep node 1 none, pos + 2, ng)
    else if !ext && pat[pos + 1]? == some 63 then .ok (.rep node 0 (some 1), pos + 2, ng)
    else match parseBraceQuant pat ext pos with
      | some (mn, mx?, pEnd) => .ok (.rep node mn mx?, pEnd, ng)
      | none => .ok (node, pos, ng)
  | some 123 =>
    match parseBraceQuant pat ext pos with
    | some (mn, mx?, pEnd) => .ok (.rep node mn mx?, pEnd, ng)
    | none => .ok (node, pos, ng)
  | _ => .ok (node, pos, ng)

mutual
  private def regParseAlt (pat : Array UInt8) (ext : Bool) :
      Nat → Nat → Nat → Bool → Except Int (RegexNode × Nat × Nat)
    | 0, _, _, _ => .error 2
    | fuel + 1, pos, ng, inParen =>
      match regParseSeq pat ext fuel pos ng inParen with
      | .error e => .error e
      | .ok (lhs, p1, ng1) =>
        let isPipe :=
          (ext && pat[p1]? == some 124) ||
          (!ext && pat[p1]? == some 92 && pat[p1 + 1]? == some 124)
        if isPipe then
          let p2 := p1 + (if ext then 1 else 2)
          match regParseAlt pat ext fuel p2 ng1 inParen with
          | .error e => .error e
          | .ok (rhs, p3, ng2) => .ok (.alt lhs rhs, p3, ng2)
        else .ok (lhs, p1, ng1)

  private def regParseSeq (pat : Array UInt8) (ext : Bool) :
      Nat → Nat → Nat → Bool → Except Int (RegexNode × Nat × Nat)
    | 0, _, _, _ => .error 2
    | fuel + 1, pos, ng, inParen =>
      let isPipe :=
        (ext && pat[pos]? == some 124) ||
        (!ext && pat[pos]? == some 92 && pat[pos + 1]? == some 124)
      let isClose :=
        inParen && ((ext && pat[pos]? == some 41) ||
          (!ext && pat[pos]? == some 92 && pat[pos + 1]? == some 41))
      if pos ≥ pat.size || isPipe || isClose then .ok (.empty, pos, ng)
      else match regParsePiece pat ext fuel pos ng with
        | .error e => .error e
        | .ok (piece, p1, ng1) =>
          match regParseSeq pat ext fuel p1 ng1 inParen with
          | .error e => .error e
          | .ok (rest, p2, ng2) =>
            match rest with
            | .empty => .ok (piece, p2, ng2)
            | _ => .ok (.seq piece rest, p2, ng2)

  private def regParsePiece (pat : Array UInt8) (ext : Bool) :
      Nat → Nat → Nat → Except Int (RegexNode × Nat × Nat)
    | 0, _, _ => .error 2
    | fuel + 1, pos, ng =>
      let isOpen :=
        (ext && pat[pos]? == some 40) ||
        (!ext && pat[pos]? == some 92 && pat[pos + 1]? == some 40)
      if isOpen then
        let pOpen := pos + (if ext then 1 else 2)
        match regParseAlt pat ext fuel pOpen (ng + 1) true with
        | .error e => .error e
        | .ok (inner, pAfter, ng1) =>
          let hasClose :=
            (ext && pat[pAfter]? == some 41) ||
            (!ext && pat[pAfter]? == some 92 && pat[pAfter + 1]? == some 41)
          if hasClose then
            applyQuant pat ext (.group ng inner) (pAfter + (if ext then 1 else 2)) ng1
          else .error 2
      else match pat[pos]? with
        | none => .error 2
        | some 91 =>
          match parseRegexBracket pat pos with
          | .error e => .error e
          | .ok (cc, pEnd) => applyQuant pat ext (.atom cc) pEnd ng
        | some 46 => applyQuant pat ext (.atom .dot) (pos + 1) ng
        | some 94 => applyQuant pat ext (.atom .anchorBol) (pos + 1) ng
        | some 36 => applyQuant pat ext (.atom .anchorEol) (pos + 1) ng
        | some 92 =>
          match pat[pos + 1]? with
          | some b => applyQuant pat ext (.atom (.lit b)) (pos + 2) ng
          | none => .error 2
        | some b =>
          if ext && (b == 42 || b == 43 || b == 63) then .error 2
          else applyQuant pat ext (.atom (.lit b)) (pos + 1) ng
end

private def parseRegex (pat : Array UInt8) (ext : Bool) : Except Int (RegexNode × Nat) :=
  let fuel := pat.size * 6 + 32
  match regParseAlt pat ext fuel 0 1 false with
  | .error e => .error e
  | .ok (node, pEnd, ng) => if pEnd == pat.size then .ok (node, ng) else .error 2

private def shiftInst (delta : Nat) : RegInst → RegInst
  | .jmp t => .jmp (t + delta)
  | .split l1 l2 => .split (l1 + delta) (l2 + delta)
  | other => other

private def shiftInsts (delta : Nat) (arr : Array RegInst) : Array RegInst :=
  arr.map (shiftInst delta)

private def appendCopies (ci : Array RegInst) : Nat → Array RegInst → Array RegInst
  | 0, acc => acc
  | k + 1, acc => appendCopies ci k (acc ++ shiftInsts acc.size ci)

private def appendOptCopies (ci : Array RegInst) : Nat → Array RegInst → Array RegInst
  | 0, acc => acc
  | k + 1, acc =>
    let optPc := acc.size
    let nextAcc := (acc.push (.split (optPc + 1) (optPc + 1 + ci.size))) ++ shiftInsts (optPc + 1) ci
    appendOptCopies ci k nextAcc

private def compileRegexNode : RegexNode → Array RegInst
  | .empty => #[]
  | .atom .anchorBol => #[.assert .anchorBol]
  | .atom .anchorEol => #[.assert .anchorEol]
  | .atom a => #[.atom a]
  | .seq a b =>
    let ca := compileRegexNode a
    ca ++ shiftInsts ca.size (compileRegexNode b)
  | .alt a b =>
    let ca := compileRegexNode a
    let cb := compileRegexNode b
    let l1 := 1
    let l2 := 1 + ca.size + 1
    let endPc := l2 + cb.size
    (#[RegInst.split l1 l2] ++ shiftInsts l1 ca).push (.jmp endPc) ++ shiftInsts l2 cb
  | .group idx inner =>
    let ci := compileRegexNode inner
    (#[RegInst.save (2 * idx)] ++ shiftInsts 1 ci).push (.save (2 * idx + 1))
  | .rep inner minC maxC? =>
    let ci := compileRegexNode inner
    let mCap := min minC 128
    let out := appendCopies ci mCap #[]
    match maxC? with
    | none =>
      let loopPc := out.size
      let body := shiftInsts (loopPc + 1) ci
      let exitPc := loopPc + 1 + body.size + 1
      ((out.push (.split (loopPc + 1) exitPc)) ++ body).push (.jmp loopPc)
    | some maxC =>
      let optCount := min (maxC - mCap) 128
      appendOptCopies ci optCount out

private def compileRegex (root : RegexNode) : Array RegInst :=
  let body := compileRegexNode root
  ((#[RegInst.save 0] ++ shiftInsts 1 body).push (.save 1)).push .accept

private def matchAtomChar (a : RegexAtom) (ch : UInt8) (cflags : Nat) : Bool :=
  let icase := (cflags &&& 2) != 0
  let newline := (cflags &&& 4) != 0
  match a with
  | .lit c => if icase then asciiLower c == asciiLower ch else c == ch
  | .dot => if newline then ch != 10 else true
  | .charClass neg ranges =>
    if newline && neg && ch == 10 then false
    else
      let hit := ranges.any fun (lo, hi) =>
        (lo ≤ ch && ch ≤ hi) ||
        (icase &&
          ((65 ≤ ch && ch ≤ 90 && lo ≤ ch + 32 && ch + 32 ≤ hi) ||
           (97 ≤ ch && ch ≤ 122 && lo ≤ ch - 32 && ch - 32 ≤ hi)))
      if neg then !hit else hit
  | .anchorBol | .anchorEol => false

private def matchAssert (a : RegexAtom) (str : Array UInt8) (pos cflags eflags : Nat) : Bool :=
  let newline := (cflags &&& 4) != 0
  match a with
  | .anchorBol =>
    if pos == 0 then (eflags &&& 1) == 0
    else newline && str.getD (pos - 1) 0 == 10
  | .anchorEol =>
    if pos == str.size then (eflags &&& 2) == 0
    else newline && str.getD pos 0 == 10
  | _ => false

private def addThread (prog : Array RegInst) (str : Array UInt8) (pos cflags eflags : Nat) :
    Nat → Nat → Array Int → Array Bool → List (Nat × Array Int) → Option (Array Int) →
    Array Bool × List (Nat × Array Int) × Option (Array Int)
  | 0, _, _, vis, ths, acc => (vis, ths, acc)
  | fuel + 1, pc, caps, vis, ths, acc =>
    if vis.getD pc true then (vis, ths, acc)
    else
      let vis1 := vis.setIfInBounds pc true
      match prog[pc]? with
      | none => (vis1, ths, acc)
      | some .accept =>
        let acc1 := match acc with | some _ => acc | none => some caps
        (vis1, ths, acc1)
      | some (.atom _) => (vis1, (pc, caps) :: ths, acc)
      | some (.assert a) =>
        if matchAssert a str pos cflags eflags then
          addThread prog str pos cflags eflags fuel (pc + 1) caps vis1 ths acc
        else (vis1, ths, acc)
      | some (.jmp target) =>
        addThread prog str pos cflags eflags fuel target caps vis1 ths acc
      | some (.split l1 l2) =>
        let (vis2, ths2, acc2) := addThread prog str pos cflags eflags fuel l1 caps vis1 ths acc
        addThread prog str pos cflags eflags fuel l2 caps vis2 ths2 acc2
      | some (.save slot) =>
        let caps' := caps.setIfInBounds slot (pos : Int)
        addThread prog str pos cflags eflags fuel (pc + 1) caps' vis1 ths acc

private def stepThreads (prog : Array RegInst) (str : Array UInt8)
    (pos cflags eflags : Nat) (ch : UInt8)
    (vis : Array Bool) (nextThs : List (Nat × Array Int)) (nextAcc : Option (Array Int)) :
    List (Nat × Array Int) → Array Bool × List (Nat × Array Int) × Option (Array Int)
  | [] => (vis, nextThs, nextAcc)
  | (pc, caps) :: rest =>
    match prog[pc]? with
    | some (.atom a) =>
      if matchAtomChar a ch cflags then
        let (vis1, ths1, acc1) :=
          addThread prog str (pos + 1) cflags eflags (prog.size + 1) (pc + 1) caps vis nextThs nextAcc
        stepThreads prog str pos cflags eflags ch vis1 ths1 acc1 rest
      else stepThreads prog str pos cflags eflags ch vis nextThs nextAcc rest
    | _ => stepThreads prog str pos cflags eflags ch vis nextThs nextAcc rest

private def runPikeLoop (prog : Array RegInst) (str : Array UInt8) (cflags eflags : Nat) :
    Nat → Nat → List (Nat × Array Int) → Option (Array Int) → Option (Array Int)
  | 0, _, _, best => best
  | _ + 1, _, [], best => best
  | fuel + 1, pos, curThs, best =>
    match str[pos]? with
    | none => best
    | some ch =>
      let vis0 := (List.replicate prog.size false).toArray
      let (_, nextRev, nextAcc) := stepThreads prog str pos cflags eflags ch vis0 [] none curThs
      let best' := match nextAcc with | some c => some c | none => best
      runPikeLoop prog str cflags eflags fuel (pos + 1) nextRev.reverse best'

private def runPikeFrom (prog : Array RegInst) (str : Array UInt8)
    (numSlots cflags eflags startPos : Nat) : Option (Array Int) :=
  let initCaps := (List.replicate numSlots (-1 : Int)).toArray
  let vis0 := (List.replicate prog.size false).toArray
  let (_, thsRev, initAcc) :=
    addThread prog str startPos cflags eflags (prog.size + 1) 0 initCaps vis0 [] none
  runPikeLoop prog str cflags eflags (str.size - startPos + 1) startPos thsRev.reverse initAcc

private def runPikeSearch (prog : Array RegInst) (str : Array UInt8)
    (numSlots cflags eflags : Nat) : Nat → Nat → Option (Array Int)
  | 0, _ => none
  | fuel + 1, startPos =>
    if startPos > str.size then none
    else match runPikeFrom prog str numSlots cflags eflags startPos with
      | some caps => some caps
      | none => runPikeSearch prog str numSlots cflags eflags fuel (startPos + 1)

/-- `int regcomp(regex_t *preg, const char *regex, int cflags)`. -/
def regcomp (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off sub, .ptr bp op sp, .int .i32 cflagsBv] =>
    if !writableAt m (.ptr b off sub) 64 then .ub
    else match cstrBytes m bp op sp false with
      | none => .ub
      | some patBs =>
        let ext := (cflagsBv.toNat &&& 1) != 0
        match parseRegex patBs.toArray ext with
        | .error errCode => .ok (.int .i32 (BitVec.ofInt 32 errCode)) m os
        | .ok _ =>
          match m.writeBytes b off sub (List.replicate 64 (.byte 0)) with
          | some m' =>
            let key := s!"__regex_{b}_{off.toInt}"
            let stored := UInt8.ofNat (cflagsBv.toNat &&& 0xFF) :: patBs
            .ok (.int .i32 0) m' (setExtBytes os key stored)
          | none => .ub
  | _ => .ub

/-- `int regexec(const regex_t *preg, const char *string, size_t nmatch, regmatch_t pmatch[], int eflags)`. -/
def regexec (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off sub, .ptr bs os_ ss, .int .u64 nmatchBv, pmatchArg, .int .i32 eflagsBv] =>
    if !readableAt m (.ptr b off sub) 64 then .ub
    else
      let key := s!"__regex_{b}_{off.toInt}"
      match getExtBytes os key, cstrBytes m bs os_ ss false with
      | some (cfByte :: patBs), some strBs =>
        let cflags := cfByte.toNat
        let eflags := eflagsBv.toNat
        let ext := (cflags &&& 1) != 0
        match parseRegex patBs.toArray ext with
        | .error _ => .ub
        | .ok (root, numGroups) =>
          let prog := compileRegex root
          let strArr := strBs.toArray
          match runPikeSearch prog strArr (2 * numGroups) cflags eflags (strArr.size + 1) 0 with
          | none => .ok (.int .i32 1) m os
          | some caps =>
            let nmatch := nmatchBv.toNat
            if (cflags &&& 8) != 0 || nmatch == 0 || pmatchArg == .null then
              if liveOrNull m pmatchArg then .ok (.int .i32 0) m os else .ub
            else match pmatchArg with
              | .ptr bm om sm =>
                if nmatch < ptrDiffLimit / 8 then
                  let matchBytes : List MemByte :=
                    (List.range nmatch).flatMap fun k =>
                      leI32 (caps.getD (2 * k) (-1)) ++ leI32 (caps.getD (2 * k + 1) (-1))
                  match m.writeBytes bm om sm matchBytes with
                  | some m' => .ok (.int .i32 0) m' os
                  | none => .ub
                else .ub
              | _ => .ub
      | _, _ => .ub
  | _ => .ub

/-- `void regfree(regex_t *preg)`. -/
def regfree (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off sub] =>
    if !writableAt m (.ptr b off sub) 64 then .ub
    else
      let key := s!"__regex_{b}_{off.toInt}"
      .ok .void m (dropExtBytes os key)
  | _ => .ub

private def regErrorText (code : Int) : String :=
  match code with
  | 0 => "Success"
  | 1 => "No match"
  | 2 => "Invalid regular expression"
  | 3 => "Invalid collation character"
  | 4 => "Invalid character class name"
  | 5 => "Trailing backslash"
  | 6 => "Invalid back reference"
  | 7 => "Unmatched [ or [^"
  | 8 => "Unmatched ( or \\("
  | 9 => "Unmatched \\{"
  | 10 => "Invalid content of \\{\\}"
  | 11 => "Invalid range end"
  | 12 => "Memory exhausted"
  | 13 => "Invalid preceding regular expression"
  | _ => "Regular expression error"

/-- `size_t regerror(int errcode, const regex_t *preg, char *errbuf, size_t errbuf_size)`. -/
def regerror (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 errBv, pregArg, errbufArg, .int .u64 bufSzBv] =>
    if !liveOrNull m pregArg then .ub
    else
      let msgBs := stringToBytes (regErrorText errBv.toInt)
      let fullLen := msgBs.length + 1
      let bufSz := bufSzBv.toNat
      if bufSz == 0 then
        if liveOrNull m errbufArg then .ok (.int .u64 (BitVec.ofNat 64 fullLen)) m os else .ub
      else match errbufArg with
        | .ptr be oe se =>
          let outBs := msgBs.take (bufSz - 1) ++ [0]
          match m.writeBytes be oe se (outBs.map MemByte.byte) with
          | some m' => .ok (.int .u64 (BitVec.ofNat 64 fullLen)) m' os
          | none => .ub
        | _ => .ub
  | _ => .ub

/-! ### POSIX `glob` and `globfree` -/

private def allocGlobStrings (o : Oracle) :
    Nat → List (List UInt8) → Mem → Option (List Val × Mem)
  | _, [], m => some ([], m)
  | idx, bs :: rest, m => do
    let (v, m1) ← allocCstrBlock o idx .rw (.customHeap "glob") bs m
    let (vs, m2) ← allocGlobStrings o (idx + 1) rest m1
    return (v :: vs, m2)

private def encodePtrVal : Val → List MemByte
  | .ptr b off sub => Mem.encodePtr b off sub
  | _ => Mem.encodeNull

/-- `int glob(const char *pattern, int flags, int (*errfunc)(const char *, int), glob_t *pglob)`. -/
def glob (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bp op sp, .int .i32 flagsBv, errfuncArg, .ptr bg og sg] =>
    let errOk := match errfuncArg with | .null | .fnPtr _ _ => true | _ => false
    if !errOk || !writableAt m (.ptr bg og sg) 72 then .ub
    else match cstrBytes m bp op sp false with
      | none => .ub
      | some patBs =>
        let fl := flagsBv.toNat
        let offs :=
          if (fl &&& 8) != 0 then (readLeU64 m bg (Int64.ofInt (og.toInt + 16)) sg).getD 0
          else 0
        if o.fail then
          match m.writeBytes bg og sg (List.replicate 72 (.byte 0)) with
          | some m' => .ok (.int .i32 1) m' os -- GLOB_NOSPACE
          | none => .ub
        else
          let matchList : List (List UInt8) :=
            if !o.bytesList.isEmpty then o.bytesList
            else if (fl &&& 16) != 0 then [patBs] -- GLOB_NOCHECK
            else []
          if matchList.isEmpty then
            match m.writeBytes bg og sg (List.replicate 72 (.byte 0)) with
            | some m' => .ok (.int .i32 3) m' os -- GLOB_NOMATCH
            | none => .ub
          else if offs ≥ 65536 then
            match m.writeBytes bg og sg (List.replicate 72 (.byte 0)) with
            | some m' => .ok (.int .i32 1) m' os
            | none => .ub
          else
            match allocGlobStrings o 0 matchList m with
            | none => .ok (.int .i32 1) m os
            | some (strPtrs, m1) =>
              let pathvBytes : List MemByte :=
                (List.range offs).flatMap (fun _ => Mem.encodeNull) ++
                strPtrs.flatMap encodePtrVal ++
                Mem.encodeNull
              match allocRawBlock o (matchList.length + 1) 8 (by decide) .rw (.customHeap "glob") pathvBytes m1 with
              | none => .ok (.int .i32 1) m os
              | some (pathvPtr, m2) =>
                let mFinal? : Option Mem := do
                  let m3 ← m2.writeBytes bg og sg (List.replicate 72 (.byte 0))
                  let m4 ← m3.writeBytes bg og sg (leU64 matchList.length)
                  let m5 ← writePtrAt m4 bg (Int64.ofInt (og.toInt + 8)) sg pathvPtr
                  let m6 ← m5.writeBytes bg (Int64.ofInt (og.toInt + 16)) sg (leU64 offs)
                  m6.writeBytes bg (Int64.ofInt (og.toInt + 24)) sg (leI32 flagsBv.toInt)
                match mFinal? with
                | some mFinal => .ok (.int .i32 0) mFinal os
                | none => .ub
  | _ => .ub

private def freeGlobStrs (bv : BlockId) (ov : Int64) (sv : SubObj) (startIdx : Nat) :
    Nat → Nat → Mem → Option Mem
  | 0, _, m => some m
  | fuel + 1, i, m =>
    match readPtrAt m bv (Int64.ofInt (ov.toInt + ((startIdx + i) * 8 : Int))) sv with
    | some .null => freeGlobStrs bv ov sv startIdx fuel (i + 1) m
    | some (.ptr sb soff _) =>
      if soff == 0 then
        match m.freeInDomain sb (.customHeap "glob") with
        | some m1 => freeGlobStrs bv ov sv startIdx fuel (i + 1) m1
        | none => none
      else none
    | _ => none

/-- `void globfree(glob_t *pglob)`. -/
def globfree (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bg og sg] =>
    if !writableAt m (.ptr bg og sg) 72 then .ub
    else
      match readLeU64 m bg og sg, readPtrAt m bg (Int64.ofInt (og.toInt + 8)) sg with
      | some _, some .null =>
        match m.writeBytes bg og sg (leU64 0 ++ Mem.encodeNull) with
        | some m' => .ok .void m' os
        | none => .ub
      | some pathc, some (.ptr bv ov sv) =>
        if ov != 0 then .ub
        else
          let glOffs := (readLeU64 m bg (Int64.ofInt (og.toInt + 16)) sg).getD 0
          let glFlags := (readLeU32 m bg (Int64.ofInt (og.toInt + 24)) sg).getD 0
          let effOffs := if (glFlags &&& 8) != 0 then glOffs else 0
          match freeGlobStrs bv ov sv effOffs pathc 0 m with
          | none => .ub
          | some m1 =>
            match m1.freeInDomain bv (.customHeap "glob") with
            | none => .ub
            | some m2 =>
              match m2.writeBytes bg og sg (leU64 0 ++ Mem.encodeNull) with
              | some m3 => .ok .void m3 os
              | none => .ub
      | _, _ => .ub
  | _ => .ub

end Libc
