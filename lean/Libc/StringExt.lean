import Libc.MemStr

/-!
# Floating-Point Numeric Parsing & glibc-ABI Regex/Glob Model (`Libc.StringExt`)

Executable C11/POSIX/glibc models for `strtod`/`strtof`, POSIX regex (`regcomp`/`regexec`/
`regfree`/`regerror`), and `glob`/`globfree`. Extended string/memory operations, integer
`strtol`/`atoi`, `<ctype.h>`, `qsort`/`bsearch`, and `fnmatch` run via compiled `Musl`.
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

private def skipSpacesArr (arr : Array UInt8) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    match arr[i]? with
    | some b => if isAsciiSpace b then skipSpacesArr arr fuel (i + 1) else i
    | none => i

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
