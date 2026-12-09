import Libc.Common

/-!
# Real C11 / POSIX Formatting, Scanning & Error-String Model (`Libc.Format`)

Pure-Lean executable model of the C11/POSIX `printf` family (`snprintf`, `vsnprintf`, `sprintf`,
`vsprintf`, `asprintf`, `vasprintf`, `printf`, `vprintf`, `fprintf`, `vfprintf`), `sscanf` /
`vsscanf`, and POSIX error strings (`strerror`, GNU `strerror_r`, XPG `__xpg_strerror_r`,
`gai_strerror`). No oracle bytes are used for formatting or scanning: every conversion is
computed deterministically from C11/IEEE-754 rules and memory contents.
-/

namespace Libc

open Core Semantics

/-! ## Shared Character, Digit & Length-Modifier Helpers -/

private def isAsciiDigit (b : UInt8) : Bool :=
  48 ≤ b && b ≤ 57

private def isAsciiSpace (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 11 || b == 12 || b == 13

private def toLowerAscii (b : UInt8) : UInt8 :=
  if 65 ≤ b && b ≤ 90 then UInt8.ofNat (b.toNat + 32) else b

private def digitByte (upper : Bool) (d : Nat) : UInt8 :=
  if d < 10 then UInt8.ofNat (48 + d)
  else UInt8.ofNat ((if upper then 65 else 97) + (d - 10))

private def digitInBase? (base : Nat) (b : UInt8) : Option Nat :=
  let v? : Option Nat :=
    if 48 ≤ b && b ≤ 57 then some (b.toNat - 48)
    else if 97 ≤ b && b ≤ 122 then some (b.toNat - 87)
    else if 65 ≤ b && b ≤ 90 then some (b.toNat - 55)
    else none
  match v? with
  | some d => if d < base then some d else none
  | none => none

private def natToBaseGo (base : Nat) (upper : Bool) : Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let acc' := digitByte upper (n % base) :: acc
    let q := n / base
    if q == 0 then acc' else natToBaseGo base upper fuel q acc'

private def natToBase (base : Nat) (upper : Bool) (n : Nat) (fuel : Nat := 128) : List UInt8 :=
  if base < 2 then [48] else natToBaseGo base upper fuel n []

private def parseNatDigits (acc : Nat) : List UInt8 → Nat × List UInt8
  | b :: rest =>
    if isAsciiDigit b then parseNatDigits (acc * 10 + (b.toNat - 48)) rest
    else (acc, b :: rest)
  | [] => (acc, [])

private inductive LengthMod where
  | none | hh | h | l | ll | j | z | t | L
  deriving DecidableEq

private def LengthMod.is64 : LengthMod → Bool
  | .l | .ll | .j | .z | .t | .L => true
  | .none | .hh | .h => false

private def LengthMod.intBits (lm : LengthMod) : Nat :=
  if lm.is64 then 64 else 32

private def parseLengthMod : List UInt8 → LengthMod × List UInt8
  | 104 :: 104 :: rest => (.hh, rest)
  | 104 :: rest => (.h, rest)
  | 108 :: 108 :: rest => (.ll, rest)
  | 108 :: rest => (.l, rest)
  | 106 :: rest => (.j, rest)
  | 122 :: rest => (.z, rest)
  | 116 :: rest => (.t, rest)
  | 76 :: rest => (.L, rest)
  | rest => (.none, rest)

/-! ## Pure-Lean C11 / POSIX `printf` Engine -/

private structure PrintfFlags where
  left : Bool := false
  plus : Bool := false
  space : Bool := false
  alt : Bool := false
  zero : Bool := false

/-- Parse a 1-based POSIX positional index `<1..9><0..9>*$` without consuming input on mismatch. -/
private def parsePos? : List UInt8 → Option (Nat × List UInt8)
  | b :: rest =>
    if 49 ≤ b && b ≤ 57 then
      let (n, after) := parseNatDigits (b.toNat - 48) rest
      match after with
      | 36 :: tail => some (n, tail)
      | _ => none
    else none
  | [] => none

private def parsePrintfFlags (fl : PrintfFlags) : List UInt8 → PrintfFlags × List UInt8
  | 45 :: rest => parsePrintfFlags { fl with left := true } rest
  | 43 :: rest => parsePrintfFlags { fl with plus := true } rest
  | 32 :: rest => parsePrintfFlags { fl with space := true } rest
  | 35 :: rest => parsePrintfFlags { fl with alt := true } rest
  | 48 :: rest => parsePrintfFlags { fl with zero := true } rest
  | 39 :: rest => parsePrintfFlags fl rest
  | rest => (fl, rest)

private def fetchPrintfArg (vargs : List Val) (pos? : Option Nat) (seqIdx : Nat) :
    Option (Val × Nat) :=
  match pos? with
  | some p =>
    if p == 0 then none
    else (vargs[p - 1]?).map (·, seqIdx)
  | none =>
    (vargs[seqIdx]?).map (·, seqIdx + 1)

private def padField (fl : PrintfFlags) (width : Nat) (prefixBs bodyBs : List UInt8)
    (allowZeroPad : Bool) : List UInt8 :=
  let total := prefixBs.length + bodyBs.length
  if width ≤ total then prefixBs ++ bodyBs
  else
    let pad := width - total
    if fl.left then prefixBs ++ bodyBs ++ List.replicate pad 32
    else if fl.zero && allowZeroPad then prefixBs ++ List.replicate pad 48 ++ bodyBs
    else List.replicate pad 32 ++ prefixBs ++ bodyBs

private def signPrefix (fl : PrintfFlags) (isNeg : Bool) : List UInt8 :=
  if isNeg then [45]
  else if fl.plus then [43]
  else if fl.space then [32]
  else []

/-! ### Exact IEEE-754 Binary64 Decimal & Hex Formatting -/

private def stripTwos : Nat → Nat → Int → Nat × Int
  | 0, m, e => (m, e)
  | fuel + 1, m, e =>
    if e < 0 && m % 2 == 0 then stripTwos fuel (m / 2) (e + 1)
    else (m, e)

/-- Exact decimal significant digits `d_0, d_1, ...` and base-10 exponent `exp` such that the
nonzero finite binary64 value equals `d_0.d_1... × 10^exp`. -/
private def floatToExactDecimal (expBits fracBits : Nat) : List Nat × Int :=
  let m0 : Nat := if expBits == 0 then fracBits else ((1 : Nat) <<< 52) + fracBits
  let e0 : Int := if expBits == 0 then -1074 else (expBits : Int) - 1075
  let (m, e) := stripTwos 54 m0 e0
  if e ≥ 0 then
    let n : Nat := m <<< e.toNat
    let ds := (stringToBytes (Nat.repr n)).map (fun b => b.toNat - 48)
    (ds, (ds.length : Int) - 1)
  else
    let k : Nat := (-e).toNat
    let n : Nat := m * (5 ^ k)
    let ds := (stringToBytes (Nat.repr n)).map (fun b => b.toNat - 48)
    (ds, (ds.length : Int) - 1 - (k : Int))

private def incDigitsRev : List Nat → Bool × List Nat
  | [] => (true, [])
  | d :: rest =>
    if d + 1 < 10 then (false, (d + 1) :: rest)
    else
      let (carry, rest') := incDigitsRev rest
      (carry, 0 :: rest')

/-- Round positive decimal digits `(ds, exp)` to `numSig ≥ 1` significant digits using
IEEE-754 round-half-to-even. -/
private def roundSig (ds : List Nat) (exp : Int) (numSig : Nat) : List Nat × Int :=
  if numSig == 0 then ([], exp)
  else
    let kept := ds.take numSig
    let rest := ds.drop numSig
    if kept.length < numSig then
      (kept ++ List.replicate (numSig - kept.length) 0, exp)
    else
      match rest with
      | [] => (kept, exp)
      | d :: tail =>
        let revKept := kept.reverse
        let lastKept := revKept.headD 0
        let roundUp : Bool := d > 5 || (d == 5 && (tail.any (· != 0) || lastKept % 2 == 1))
        if !roundUp then (kept, exp)
        else
          let (carry, rev') := incDigitsRev revKept
          if carry then (1 :: List.replicate (numSig - 1) 0, exp + 1)
          else (rev'.reverse, exp)

private def digitsToBytes (ds : List Nat) : List UInt8 :=
  ds.map (fun d => UInt8.ofNat (48 + d))

private def stripTrailingZeroDigits (ds : List Nat) : List Nat :=
  (ds.reverse.dropWhile (· == 0)).reverse

private def formatExpSuffix (upper : Bool) (exp : Int) : List UInt8 :=
  let eChar : UInt8 := if upper then 69 else 101
  let sChar : UInt8 := if exp < 0 then 45 else 43
  let eDigits := natToBase 10 false exp.natAbs
  let ePadded := if eDigits.length < 2 then 48 :: eDigits else eDigits
  eChar :: sChar :: ePadded

private def renderFixed (ds : List Nat) (exp : Int) (prec : Nat) (alt : Bool)
    (stripZeros : Bool) : List UInt8 :=
  let (intDigits, fracRaw) :=
    if exp ≥ 0 then
      let intLen := exp.toNat + 1
      let totalNeeded := intLen + prec
      let full :=
        if ds.length < totalNeeded then ds ++ List.replicate (totalNeeded - ds.length) 0
        else ds.take totalNeeded
      (full.take intLen, full.drop intLen)
    else
      let leadZeros := (-exp - 1).toNat
      let rawFrac := List.replicate leadZeros 0 ++ ds
      let frac :=
        if rawFrac.length < prec then rawFrac ++ List.replicate (prec - rawFrac.length) 0
        else rawFrac.take prec
      ([0], frac)
  let fracDigits := if stripZeros then stripTrailingZeroDigits fracRaw else fracRaw
  if fracDigits.isEmpty then
    digitsToBytes intDigits ++ (if alt then [46] else [])
  else
    digitsToBytes intDigits ++ [46] ++ digitsToBytes fracDigits

private def renderSci (ds : List Nat) (exp : Int) (prec : Nat) (alt upper stripZeros : Bool) :
    List UInt8 :=
  let full :=
    if ds.length < prec + 1 then ds ++ List.replicate (prec + 1 - ds.length) 0
    else ds.take (prec + 1)
  let intDig := full.headD 0
  let fracRaw := full.drop 1
  let fracDigits := if stripZeros then stripTrailingZeroDigits fracRaw else fracRaw
  let mant :=
    if fracDigits.isEmpty then
      [UInt8.ofNat (48 + intDig)] ++ (if alt then [46] else [])
    else
      [UInt8.ofNat (48 + intDig), 46] ++ digitsToBytes fracDigits
  mant ++ formatExpSuffix upper exp

private def formatHexFloat (fl : PrintfFlags) (width : Nat) (prec? : Option Nat)
    (upper isNeg : Bool) (expBits fracBits : Nat) : List UInt8 :=
  let pfx := signPrefix fl isNeg ++ [48, if upper then 88 else 120]
  let pChar : UInt8 := if upper then 80 else 112
  if expBits == 0 && fracBits == 0 then
    let fracBs := match prec? with
      | some p => List.replicate p 48
      | none => []
    let dotBs : List UInt8 := if !fracBs.isEmpty || fl.alt then [46] else []
    let body : List UInt8 := [48] ++ dotBs ++ fracBs ++ [pChar, 43, 48]
    padField fl width pfx body true
  else
    let lead0 : Nat := if expBits == 0 then 0 else 1
    let binExp0 : Int := if expBits == 0 then -1022 else (expBits : Int) - 1023
    let extractNibbles (n : Nat) (val : Nat) : List UInt8 :=
      (List.range n).map fun i => digitByte upper ((val >>> (4 * (n - 1 - i))) &&& 0xF)
    let (lead, fracBs, binExp) : Nat × List UInt8 × Int :=
      match prec? with
      | none =>
        let nibs := extractNibbles 13 fracBits
        let stripped := (nibs.reverse.dropWhile (· == 48)).reverse
        (lead0, stripped, binExp0)
      | some p =>
        if p ≥ 13 then
          (lead0, extractNibbles 13 fracBits ++ List.replicate (p - 13) 48, binExp0)
        else
          let shift : Nat := (13 - p) * 4
          let total : Nat := (lead0 <<< 52) + fracBits
          let q : Nat := total >>> shift
          let mask : Nat := ((1 : Nat) <<< shift) - 1
          let rem : Nat := total &&& mask
          let half : Nat := (1 : Nat) <<< (shift - 1)
          let roundUp : Bool := rem > half || (rem == half && q % 2 == 1)
          let q' : Nat := if roundUp then q + 1 else q
          let lead1 : Nat := q' >>> (4 * p)
          let frac1 : Nat := q' &&& (((1 : Nat) <<< (4 * p)) - 1)
          if lead1 ≥ 2 then
            (1, List.replicate p 48, binExp0 + 1)
          else
            (lead1, extractNibbles p frac1, binExp0)
    let dotBs := if !fracBs.isEmpty || fl.alt then [46] else []
    let expSign : UInt8 := if binExp < 0 then 45 else 43
    let expBs := pChar :: expSign :: natToBase 10 false binExp.natAbs
    let body := [digitByte upper lead] ++ dotBs ++ fracBs ++ expBs
    padField fl width pfx body true

private def formatFloatSpec (fl : PrintfFlags) (width : Nat) (prec? : Option Nat)
    (spec : UInt8) (fv : FloatVal) : List UInt8 :=
  let bits : UInt64 := match fv.kind with
    | .f64 => fv.bits
    | .f32 => fv.toFloat.toBits
  let isNeg : Bool := ((bits.toNat >>> 63) &&& 1) == 1
  let expBits : Nat := (bits.toNat >>> 52) &&& 0x7FF
  let fracBits : Nat := bits.toNat &&& 0xFFFFFFFFFFFFF
  let upper : Bool := spec == 70 || spec == 69 || spec == 71 || spec == 65
  if expBits == 0x7FF then
    let pfx := signPrefix fl isNeg
    let body :=
      if fracBits != 0 then stringToBytes (if upper then "NAN" else "nan")
      else stringToBytes (if upper then "INF" else "inf")
    padField fl width pfx body false
  else if spec == 97 || spec == 65 then
    formatHexFloat fl width prec? upper isNeg expBits fracBits
  else
    let pfx := signPrefix fl isNeg
    let isZero := expBits == 0 && fracBits == 0
    let (ds, exp) := if isZero then ([0], (0 : Int)) else floatToExactDecimal expBits fracBits
    let body : List UInt8 :=
      if spec == 102 || spec == 70 then
        let prec := prec?.getD 6
        if isZero then renderFixed [0] 0 prec fl.alt false
        else
          let keep : Int := exp + (prec : Int) + 1
          if keep > 0 then
            let (rds, rexp) := roundSig ds exp keep.toNat
            renderFixed rds rexp prec fl.alt false
          else if keep == 0 then
            let d0 := ds.headD 0
            let roundUp := d0 > 5 || (d0 == 5 && (ds.drop 1).any (· != 0))
            if roundUp then renderFixed [1] (-(prec : Int)) prec fl.alt false
            else renderFixed [0] 0 prec fl.alt false
          else
            renderFixed [0] 0 prec fl.alt false
      else if spec == 101 || spec == 69 then
        let prec := prec?.getD 6
        if isZero then renderSci [0] 0 prec fl.alt upper false
        else
          let (rds, rexp) := roundSig ds exp (prec + 1)
          renderSci rds rexp prec fl.alt upper false
      else
        let p := match prec? with | none => 6 | some 0 => 1 | some n => n
        let (rds, x) := if isZero then ([0], (0 : Int)) else roundSig ds exp p
        let strip := !fl.alt
        if (-4 : Int) ≤ x && x < (p : Int) then
          let fPrec := ((p : Int) - (x + 1)).toNat
          renderFixed rds x fPrec fl.alt strip
        else
          renderSci rds x (p - 1) fl.alt upper strip
    padField fl width pfx body true

private def formatSignedInt (fl : PrintfFlags) (width : Nat) (prec? : Option Nat)
    (len : LengthMod) (arg : Val) : Option (List UInt8) := do
  guard (printfIntArgOk true len.intBits arg)
  let raw : Int ← match arg with
    | .int k bv => some (if k.signed then bv.toInt else (bv.toNat : Int))
    | _ => none
  let v : Int := match len with
    | .hh => (BitVec.ofInt 8 raw).toInt
    | .h  => (BitVec.ofInt 16 raw).toInt
    | .l | .ll | .j | .z | .t | .L => (BitVec.ofInt 64 raw).toInt
    | .none => (BitVec.ofInt 32 raw).toInt
  let pfx := signPrefix fl (v < 0)
  let mag := v.natAbs
  let rawDigits := if mag == 0 && prec? == some 0 then [] else natToBase 10 false mag
  let prec := prec?.getD 1
  let body :=
    if rawDigits.length < prec then List.replicate (prec - rawDigits.length) 48 ++ rawDigits
    else rawDigits
  return padField fl width pfx body prec?.isNone

private def formatUnsignedInt (fl : PrintfFlags) (width : Nat) (prec? : Option Nat)
    (len : LengthMod) (spec : UInt8) (arg : Val) : Option (List UInt8) := do
  guard (printfIntArgOk false len.intBits arg)
  let raw : Nat ← match arg with
    | .int _ bv => some bv.toNat
    | _ => none
  let mag : Nat := match len with
    | .hh => raw % 256
    | .h  => raw % 65536
    | .l | .ll | .j | .z | .t | .L => raw
    | .none => raw % ((1 : Nat) <<< 32)
  let (base, upper) :=
    if spec == 111 then (8, false)
    else if spec == 120 then (16, false)
    else if spec == 88 then (16, true)
    else (10, false)
  let rawDigits := if mag == 0 && prec? == some 0 then [] else natToBase base upper mag
  let prec := prec?.getD 1
  let body0 :=
    if rawDigits.length < prec then List.replicate (prec - rawDigits.length) 48 ++ rawDigits
    else rawDigits
  let (pfx, body) :=
    if spec == 111 then
      let b :=
        if fl.alt && body0.head? != some 48 then 48 :: body0
        else body0
      ([], b)
    else if spec == 120 || spec == 88 then
      let p := if fl.alt && mag != 0 then [48, if upper then 88 else 120] else []
      (p, body0)
    else
      ([], body0)
  return padField fl width pfx body prec?.isNone

private def formatCharArg (fl : PrintfFlags) (width : Nat) (len : LengthMod) (arg : Val) :
    Option (List UInt8) :=
  match arg with
  | .int .i32 bv =>
    some (padField fl width [] [UInt8.ofNat (bv.toNat % 256)] false)
  | .int .u32 bv =>
    if len.is64 then some (padField fl width [] [UInt8.ofNat (bv.toNat % 256)] false)
    else none
  | _ => none

private def formatStrArg (m : Mem) (fl : PrintfFlags) (width : Nat) (prec? : Option Nat)
    (arg : Val) : Option (List UInt8) := do
  let bs : List UInt8 ← match prec? with
    | some 0 => if liveOrNull m arg then some [] else none
    | some p =>
      match arg with
      | .ptr b o s => (strnBytes m b o s p 0).map (fun raw => raw.takeWhile (· != 0))
      | _ => none
    | none =>
      match arg with
      | .ptr b o s => cstrBytes m b o s false
      | _ => none
  return padField fl width [] bs false

private def formatPtrArg (m : Mem) (fl : PrintfFlags) (width : Nat) (arg : Val) :
    Option (List UInt8) :=
  match arg with
  | .null => some (padField fl width [] (stringToBytes "(nil)") false)
  | .ptr b off sub =>
    if liveOrNull m (.ptr b off sub) then
      match m.blocks b with
      | some blk =>
        let addr : Nat := ((blk.baseAddr : Int) + off.toInt).toNat
        let body := [48, 120] ++ natToBase 16 false addr
        some (padField fl width [] body false)
      | none => none
    else none
  | .fnPtr _ _ => some (padField fl width [] (stringToBytes "0x1") false)
  | _ => none

private def parsePrintfWidth (fl : PrintfFlags) (r : List UInt8) (vargs : List Val)
    (seqIdx : Nat) : Option (PrintfFlags × Nat × List UInt8 × Nat) :=
  match r with
  | 42 :: afterStar => do
    let (wPos?, rAfter) := match parsePos? afterStar with
      | some (p, tail) => (some p, tail)
      | none => (none, afterStar)
    let (wArg, seq') ← fetchPrintfArg vargs wPos? seqIdx
    match wArg with
    | .int .i32 bv =>
      let wi := bv.toInt
      if wi < 0 then some ({ fl with left := true }, wi.natAbs, rAfter, seq')
      else some (fl, wi.toNat, rAfter, seq')
    | _ => none
  | _ =>
    let (w, rAfter) := parseNatDigits 0 r
    some (fl, w, rAfter, seqIdx)

private def parsePrintfPrec (r : List UInt8) (vargs : List Val) (seqIdx : Nat) :
    Option (Option Nat × List UInt8 × Nat) :=
  match r with
  | 46 :: 42 :: afterDotStar => do
    let (pPos?, rAfter) := match parsePos? afterDotStar with
      | some (p, tail) => (some p, tail)
      | none => (none, afterDotStar)
    let (pArg, seq') ← fetchPrintfArg vargs pPos? seqIdx
    match pArg with
    | .int .i32 bv =>
      let pi := bv.toInt
      some (if pi < 0 then none else some pi.toNat, rAfter, seq')
    | _ => none
  | 46 :: afterDot =>
    let (p, rAfter) := parseNatDigits 0 afterDot
    some (some p, rAfter, seqIdx)
  | _ => some (none, r, seqIdx)

private def formatDirective (m : Mem) (rest : List UInt8) (vargs : List Val) (seqIdx : Nat) :
    Option (List UInt8 × List UInt8 × Nat) := do
  let (argPos?, r0) := match parsePos? rest with
    | some (p, tail) => (some p, tail)
    | none => (none, rest)
  let (fl0, r1) := parsePrintfFlags {} r0
  let (fl1, width, r2, seq1) ← parsePrintfWidth fl0 r1 vargs seqIdx
  let (prec?, r3, seq2) ← parsePrintfPrec r2 vargs seq1
  let (len, r4) := parseLengthMod r3
  match r4 with
  | [] => none
  | spec :: r5 =>
    if spec == 110 then none -- Reject `%n` explicitly (UB)
    else do
      let (arg, seq3) ← fetchPrintfArg vargs argPos? seq2
      let out : List UInt8 ←
        if spec == 100 || spec == 105 then
          formatSignedInt fl1 width prec? len arg
        else if spec == 117 || spec == 111 || spec == 120 || spec == 88 then
          formatUnsignedInt fl1 width prec? len spec arg
        else if spec == 99 then
          formatCharArg fl1 width len arg
        else if spec == 115 then
          formatStrArg m fl1 width prec? arg
        else if spec == 112 then
          formatPtrArg m fl1 width arg
        else if spec == 102 || spec == 70 || spec == 101 || spec == 69 ||
                spec == 103 || spec == 71 || spec == 97 || spec == 65 then
          match arg with
          | .flt fv => some (formatFloatSpec fl1 width prec? spec fv)
          | _ => none
        else none
      return (out, r5, seq3)

private def formatPrintfGo (m : Mem) (vargs : List Val) :
    Nat → List UInt8 → Nat → List UInt8 → Option (List UInt8)
  | _, [], _, acc => some acc.reverse
  | 0, _, _, _ => none
  | fuel + 1, b :: rest, seqIdx, acc =>
    if b != 37 then
      formatPrintfGo m vargs fuel rest seqIdx (b :: acc)
    else
      match rest with
      | 37 :: rest' => formatPrintfGo m vargs fuel rest' seqIdx (37 :: acc)
      | _ =>
        match formatDirective m rest vargs seqIdx with
        | some (chunk, rest', seq') =>
          formatPrintfGo m vargs fuel rest' seq' (chunk.reverse ++ acc)
        | none => none

/-- Pure-Lean C11/POSIX `printf` formatter. Validates every conversion directive and variadic
argument against memory `m`, rejects `%n` and invalid directives as `none` (UB), and produces
the exact formatted byte sequence. -/
def formatPrintf (m : Mem) (fmt : List UInt8) (vargs : List Val) : Option (List UInt8) :=
  formatPrintfGo m vargs fmt.length fmt 0 []

/-! ## Real `printf`-Family External Calls -/

private def writeSnprintfOut (dst : Val) (maxSz : Nat) (out : List UInt8) (m : Mem)
    (os : OSState) : ExtOutcome :=
  if maxSz == 0 then
    if liveOrNull m dst then .ok (.int .i32 (BitVec.ofNat 32 out.length)) m os else .ub
  else
    match dst with
    | .ptr bd od sd =>
      if writableAt m dst maxSz then
        match m.writeBytes bd od sd ((out.take (maxSz - 1) ++ [0]).map MemByte.byte) with
        | some m' => .ok (.int .i32 (BitVec.ofNat 32 out.length)) m' os
        | none => .ub
      else .ub
    | _ => .ub

private def writeSprintfOut (bd : BlockId) (od : Int64) (sd : SubObj) (out : List UInt8)
    (m : Mem) (os : OSState) : ExtOutcome :=
  match m.writeBytes bd od sd ((out ++ [0]).map MemByte.byte) with
  | some m' => .ok (.int .i32 (BitVec.ofNat 32 out.length)) m' os
  | none => .ub

private def writeAsprintfOut (o : Oracle) (bStrp : BlockId) (oStrp : Int64) (sStrp : SubObj)
    (out : List UInt8) (m : Mem) (os : OSState) : ExtOutcome :=
  if !writableAt m (.ptr bStrp oStrp sStrp) 8 then .ub
  else if o.fail then
    .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoENOMEM) os
  else
    match allocCstrBlock o 0 .rw .libcHeap out m with
    | some (ptrVal, m1) =>
      match writePtrAt m1 bStrp oStrp sStrp ptrVal with
      | some m2 => .ok (.int .i32 (BitVec.ofNat 32 out.length)) m2 os
      | none => .ub
    | none => .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoENOMEM) os

private def writeStreamOut (bStream : BlockId) (oStream : Int64) (sStream : SubObj)
    (out : List UInt8) (m : Mem) (os : OSState) : ExtOutcome :=
  if !liveOrNull m (.ptr bStream oStream sStream) then .ub
  else
    let retVal : Val := .int .i32 (BitVec.ofNat 32 out.length)
    match lookupFileMeta os bStream with
    | some (fd, fl, pos, eof, err, ung) =>
      if fd == 1 then
        .ok retVal m (appendStdioStdout os out)
      else if fd == 2 then
        .ok retVal m (appendStderr os out)
      else if fd == -2 then
        let key := s!"__fmem_{bStream}"
        let cur := (getExtBytes os key).getD []
        let p := if pos < 0 then 0 else pos.toNat
        let buf' :=
          if p > cur.length then cur ++ List.replicate (p - cur.length) 0 ++ out
          else cur.take p ++ out ++ cur.drop (p + out.length)
        let os1 := setExtBytes os key buf'
        let os2 := storeFileMeta os1 bStream fd fl (Int.ofNat (p + out.length)) eof err ung
        .ok retVal m os2
      else if fd ≥ 3 then
        if Int32.ofInt fd ∈ os.openFds then
          let key := s!"__fd_out_{fd}"
          let cur := (getExtBytes os key).getD []
          let os1 := setExtBytes os key (cur ++ out)
          let os2 := storeFileMeta os1 bStream fd fl (pos + Int.ofNat out.length) eof err ung
          .ok retVal m os2
        else
          .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoEBADF)
            (storeFileMeta os bStream fd fl pos eof 1 ung)
      else
        .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoEBADF)
          (storeFileMeta os bStream fd fl pos eof 1 ung)
    | none => .ub

/-- Real C11 `snprintf(str, size, fmt, ...)`. -/
def snprintfReal (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | dst :: .int .u64 maxSz :: .ptr bf of_ sf :: vargs =>
    match cstrBytes m bf of_ sf false with
    | some fmtBs =>
      match formatPrintf m fmtBs vargs with
      | some out => writeSnprintfOut dst maxSz.toNat out m os
      | none => .ub
    | none => .ub
  | _ => .ub

/-- Real C11 `vsnprintf(str, size, fmt, ap)`. -/
def vsnprintfReal (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [dst, .int .u64 maxSz, .ptr bf of_ sf, ap] =>
    match getVaArgs m os ap, cstrBytes m bf of_ sf false with
    | some (_, _, vargs), some fmtBs =>
      match formatPrintf m fmtBs vargs with
      | some out => writeSnprintfOut dst maxSz.toNat out m os
      | none => .ub
    | _, _ => .ub
  | _ => .ub

/-- Real C11 `sprintf(str, fmt, ...)`. -/
def sprintfReal (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | .ptr bd od sd :: .ptr bf of_ sf :: vargs =>
    match cstrBytes m bf of_ sf false with
    | some fmtBs =>
      match formatPrintf m fmtBs vargs with
      | some out => writeSprintfOut bd od sd out m os
      | none => .ub
    | none => .ub
  | _ => .ub

/-- Real C11 `vsprintf(str, fmt, ap)`. -/
def vsprintfReal (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bd od sd, .ptr bf of_ sf, ap] =>
    match getVaArgs m os ap, cstrBytes m bf of_ sf false with
    | some (_, _, vargs), some fmtBs =>
      match formatPrintf m fmtBs vargs with
      | some out => writeSprintfOut bd od sd out m os
      | none => .ub
    | _, _ => .ub
  | _ => .ub

/-- Real GNU/POSIX `asprintf(strp, fmt, ...)`. -/
def asprintfReal (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | .ptr bStrp oStrp sStrp :: .ptr bf of_ sf :: vargs =>
    match cstrBytes m bf of_ sf false with
    | some fmtBs =>
      match formatPrintf m fmtBs vargs with
      | some out => writeAsprintfOut o bStrp oStrp sStrp out m os
      | none => .ub
    | none => .ub
  | _ => .ub

/-- Real GNU/POSIX `vasprintf(strp, fmt, ap)`. -/
def vasprintfReal (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bStrp oStrp sStrp, .ptr bf of_ sf, ap] =>
    match getVaArgs m os ap, cstrBytes m bf of_ sf false with
    | some (_, _, vargs), some fmtBs =>
      match formatPrintf m fmtBs vargs with
      | some out => writeAsprintfOut o bStrp oStrp sStrp out m os
      | none => .ub
    | _, _ => .ub
  | _ => .ub

/-- Real C11 `printf(fmt, ...)`, appending formatted output to `os.stdoutBuf`. -/
def printfReal (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | .ptr bf of_ sf :: vargs =>
    match cstrBytes m bf of_ sf false with
    | some fmtBs =>
      match formatPrintf m fmtBs vargs with
      | some out => .ok (.int .i32 (BitVec.ofNat 32 out.length)) m (appendStdioStdout os out)
      | none => .ub
    | none => .ub
  | _ => .ub

/-- Real C11 `vprintf(fmt, ap)`, appending formatted output to `os.stdoutBuf`. -/
def vprintfReal (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bf of_ sf, ap] =>
    match getVaArgs m os ap, cstrBytes m bf of_ sf false with
    | some (_, _, vargs), some fmtBs =>
      match formatPrintf m fmtBs vargs with
      | some out => .ok (.int .i32 (BitVec.ofNat 32 out.length)) m (appendStdioStdout os out)
      | none => .ub
    | _, _ => .ub
  | _ => .ub

/-- Real C11 `fprintf(stream, fmt, ...)`. -/
def fprintfReal (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | .ptr bStream oStream sStream :: .ptr bf of_ sf :: vargs =>
    match cstrBytes m bf of_ sf false with
    | some fmtBs =>
      match formatPrintf m fmtBs vargs with
      | some out => writeStreamOut bStream oStream sStream out m os
      | none => .ub
    | none => .ub
  | _ => .ub

/-- Real C11 `vfprintf(stream, fmt, ap)`. -/
def vfprintfReal (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bStream oStream sStream, .ptr bf of_ sf, ap] =>
    match getVaArgs m os ap, cstrBytes m bf of_ sf false with
    | some (_, _, vargs), some fmtBs =>
      match formatPrintf m fmtBs vargs with
      | some out => writeStreamOut bStream oStream sStream out m os
      | none => .ub
    | _, _ => .ub
  | _ => .ub

/-! ## Pure-Lean C11 `sscanf` / `vsscanf` Engine -/

private def floatPow (base : Float) : Nat → Nat → Float → Float
  | 0, _, acc => acc
  | fuel + 1, exp, acc =>
    if exp == 0 then acc
    else if exp == 1 then acc * base
    else
      let acc' := if exp % 2 == 1 then acc * base else acc
      floatPow (base * base) fuel (exp / 2) acc'

private def scaleFloatByPow10 (f : Float) (exp10 : Int) : Float :=
  if f == (0 : UInt64).toFloat then f
  else if exp10 == 0 then f
  else if exp10 > 0 then
    if exp10 > 310 then Float.inf
    else f * floatPow (10 : UInt64).toFloat 16 exp10.toNat (1 : UInt64).toFloat
  else
    let negExp := (-exp10).toNat
    if negExp > 340 then (0 : UInt64).toFloat
    else if negExp > 300 then
      let f1 := f / floatPow (10 : UInt64).toFloat 16 300 (1 : UInt64).toFloat
      f1 / floatPow (10 : UInt64).toFloat 16 (negExp - 300) (1 : UInt64).toFloat
    else
      f / floatPow (10 : UInt64).toFloat 16 negExp (1 : UInt64).toFloat

private def scaleFloatByPow2 (f : Float) (exp2 : Int) : Float :=
  if f == (0 : UInt64).toFloat then f
  else if exp2 == 0 then f
  else if exp2 > 0 then
    if exp2 > 1024 then Float.inf
    else f * floatPow (2 : UInt64).toFloat 16 exp2.toNat (1 : UInt64).toFloat
  else
    let negExp := (-exp2).toNat
    if negExp > 1100 then (0 : UInt64).toFloat
    else if negExp > 1000 then
      let f1 := f / floatPow (2 : UInt64).toFloat 16 1000 (1 : UInt64).toFloat
      f1 / floatPow (2 : UInt64).toFloat 16 (negExp - 1000) (1 : UInt64).toFloat
    else
      f / floatPow (2 : UInt64).toFloat 16 negExp (1 : UInt64).toFloat

private def matchPrefixCi : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, b :: bs => toLowerAscii b == p && matchPrefixCi ps bs

private def parseScanDigits (base : Nat) (acc : Nat) (count : Nat) :
    List UInt8 → Nat × Nat × List UInt8
  | b :: rest =>
    match digitInBase? base b with
    | some d => parseScanDigits base (acc * base + d) (count + 1) rest
    | none => (acc, count, b :: rest)
  | [] => (acc, count, [])

/-- Parse a C11 integer token from `window`. `baseMode = 0` selects `%i` auto-base. -/
private def parseScanInt (baseMode : Nat) (window : List UInt8) : Option (Int × Nat) :=
  let (neg, rest1, c1) := match window with
    | 45 :: rs => (true, rs, 1)
    | 43 :: rs => (false, rs, 1)
    | rs => (false, rs, 0)
  match rest1 with
  | 48 :: x :: after0x =>
    if (baseMode == 16 || baseMode == 0) && (x == 120 || x == 88) then
      match after0x with
      | d :: _ =>
        if (digitInBase? 16 d).isSome then
          let (acc, nDig, _) := parseScanDigits 16 0 0 after0x
          some (if neg then -(acc : Int) else (acc : Int), c1 + 2 + nDig)
        else some (0, c1 + 1)
      | [] => some (0, c1 + 1)
    else
      let base := if baseMode == 0 then 8 else baseMode
      let (acc, nDig, _) := parseScanDigits base 0 0 rest1
      if nDig == 0 then none
      else some (if neg then -(acc : Int) else (acc : Int), c1 + nDig)
  | _ =>
    let base :=
      if baseMode == 0 then
        match rest1 with
        | 48 :: _ => 8
        | _ => 10
      else baseMode
    let (acc, nDig, _) := parseScanDigits base 0 0 rest1
    if nDig == 0 then none
    else some (if neg then -(acc : Int) else (acc : Int), c1 + nDig)

private def isNanSeqChar (b : UInt8) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || b == 95

private def scanNanParens : List UInt8 → Nat → Option Nat
  | 41 :: _, n => some (n + 1)
  | b :: rest, n => if isNanSeqChar b then scanNanParens rest (n + 1) else none
  | [], _ => none

private def collectDecMant (mant : UInt64) (sigCount : Nat) (extraExp : Int) :
    List UInt8 → UInt64 × Nat × Int × Nat × List UInt8
  | b :: rest =>
    if isAsciiDigit b then
      let d := b.toNat - 48
      let (m', sc', ex') :=
        if sigCount == 0 && d == 0 then (mant, 0, extraExp)
        else if sigCount < 18 then
          (UInt64.ofNat (mant.toNat * 10 + d), sigCount + 1, extraExp)
        else
          (mant, sigCount + 1, extraExp + 1)
      let (m2, sc2, ex2, cnt, tail) := collectDecMant m' sc' ex' rest
      (m2, sc2, ex2, cnt + 1, tail)
    else (mant, sigCount, extraExp, 0, b :: rest)
  | [] => (mant, sigCount, extraExp, 0, [])

private def collectHexMant (mant : UInt64) (sigCount : Nat) (extraExp : Int) :
    List UInt8 → UInt64 × Nat × Int × Nat × List UInt8
  | b :: rest =>
    match digitInBase? 16 b with
    | some d =>
      let (m', sc', ex') :=
        if sigCount == 0 && d == 0 then (mant, 0, extraExp)
        else if sigCount < 15 then
          (UInt64.ofNat (mant.toNat * 16 + d), sigCount + 1, extraExp)
        else
          (mant, sigCount + 1, extraExp + 4)
      let (m2, sc2, ex2, cnt, tail) := collectHexMant m' sc' ex' rest
      (m2, sc2, ex2, cnt + 1, tail)
    | none => (mant, sigCount, extraExp, 0, b :: rest)
  | [] => (mant, sigCount, extraExp, 0, [])

/-- Parse a C11 floating-point token (decimal, hex, `inf`/`infinity`, `nan`) from `window`. -/
private def parseScanFloat (window : List UInt8) : Option (Float × Nat) :=
  let (neg, rest1, c1) := match window with
    | 45 :: rs => (true, rs, 1)
    | 43 :: rs => (false, rs, 1)
    | rs => (false, rs, 0)
  let applySign (f : Float) : Float := if neg then -f else f
  if matchPrefixCi (stringToBytes "infinity") rest1 then
    some (applySign Float.inf, c1 + 8)
  else if matchPrefixCi (stringToBytes "inf") rest1 then
    some (applySign Float.inf, c1 + 3)
  else if matchPrefixCi (stringToBytes "nan") rest1 then
    let nanVal := Float.ofBits (if neg then 0xFFF8000000000000 else 0x7FF8000000000000)
    match rest1.drop 3 with
    | 40 :: afterL =>
      match scanNanParens afterL 0 with
      | some n => some (nanVal, c1 + 3 + 1 + n)
      | none => some (nanVal, c1 + 3)
    | _ => some (nanVal, c1 + 3)
  else
    -- Try hexadecimal float `0x...`
    let tryHex : Option (Float × Nat) :=
      match rest1 with
      | 48 :: x :: after0x =>
        if x == 120 || x == 88 then
          let (m1, sc1, ex1, intCnt, afterInt) := collectHexMant 0 0 0 after0x
          let (m2, ex2, fracCnt, dotCnt, afterFrac) :=
            match afterInt with
            | 46 :: rFrac =>
              let (mf, _, exf, fc, rTail) := collectHexMant m1 sc1 ex1 rFrac
              (mf, exf - (4 * (fc : Int)), fc, 1, rTail)
            | _ => (m1, ex1, 0, 0, afterInt)
          if intCnt + fracCnt == 0 then none
          else
            let (exp2, expCons) :=
              match afterFrac with
              | p :: rExp =>
                if p == 112 || p == 80 then
                  let (eNeg, rEd, eSignC) := match rExp with
                    | 45 :: rs => (true, rs, 1)
                    | 43 :: rs => (false, rs, 1)
                    | rs => (false, rs, 0)
                  let (eMag, eCnt, _) := parseScanDigits 10 0 0 rEd
                  if eCnt > 0 then
                    (if eNeg then -(eMag : Int) else (eMag : Int), 1 + eSignC + eCnt)
                  else (0, 0)
                else (0, 0)
              | [] => (0, 0)
            let fVal := scaleFloatByPow2 m2.toFloat (ex2 + exp2)
            some (applySign fVal, c1 + 2 + intCnt + dotCnt + fracCnt + expCons)
        else none
      | _ => none
    match tryHex with
    | some res => some res
    | none =>
      let (m1, sc1, ex1, intCnt, afterInt) := collectDecMant 0 0 0 rest1
      let (m2, ex2, fracCnt, dotCnt, afterFrac) :=
        match afterInt with
        | 46 :: rFrac =>
          let (mf, _, exf, fc, rTail) := collectDecMant m1 sc1 ex1 rFrac
          (mf, exf - (fc : Int), fc, 1, rTail)
        | _ => (m1, ex1, 0, 0, afterInt)
      if intCnt + fracCnt == 0 then none
      else
        let (exp10, expCons) :=
          match afterFrac with
          | e :: rExp =>
            if e == 101 || e == 69 then
              let (eNeg, rEd, eSignC) := match rExp with
                | 45 :: rs => (true, rs, 1)
                | 43 :: rs => (false, rs, 1)
                | rs => (false, rs, 0)
              let (eMag, eCnt, _) := parseScanDigits 10 0 0 rEd
              if eCnt > 0 then
                (if eNeg then -(eMag : Int) else (eMag : Int), 1 + eSignC + eCnt)
              else (0, 0)
            else (0, 0)
          | [] => (0, 0)
        let fVal := scaleFloatByPow10 m2.toFloat (ex2 + exp10)
        some (applySign fVal, c1 + intCnt + dotCnt + fracCnt + expCons)

private def collectScansetBody (acc : List UInt8) : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | 93 :: rest => some (acc.reverse, rest)
  | c :: rest => collectScansetBody (c :: acc) rest

private def expandScansetRanges : Nat → List UInt8 → List UInt8 → List UInt8
  | _, [], acc => acc
  | 0, _, acc => acc
  | fuel + 1, c1 :: 45 :: c2 :: rest, acc =>
    let lo := c1.toNat
    let hi := c2.toNat
    let span :=
      if lo ≤ hi then (List.range (hi - lo + 1)).map (fun d => UInt8.ofNat (lo + d))
      else [c1, 45, c2]
    expandScansetRanges fuel rest (span ++ acc)
  | fuel + 1, c :: rest, acc => expandScansetRanges fuel rest (c :: acc)

private def parseScanset (fmtAfterOpen : List UInt8) : Option (Bool × List UInt8 × List UInt8) := do
  let (negate, r1) := match fmtAfterOpen with
    | 94 :: rest => (true, rest)
    | rest => (false, rest)
  let (rawChars, rAfter) ← match r1 with
    | 93 :: rest => collectScansetBody [93] rest
    | rest => collectScansetBody [] rest
  let expanded := expandScansetRanges rawChars.length rawChars []
  return (negate, expanded, rAfter)

private def writeScanInt (m : Mem) (len : LengthMod) (arg : Val) (v : Int) : Option Mem :=
  match arg with
  | .ptr b off sub =>
    let bs : List MemByte := match len with
      | .hh => leBytesNat 1 (BitVec.ofInt 8 v).toNat
      | .h  => leBytesNat 2 (BitVec.ofInt 16 v).toNat
      | .l | .ll | .j | .z | .t => leI64 v
      | .none | .L => leI32 v
    match m.blocks b with
    | some blk => if Mem.isAligned blk off bs.length then m.writeBytes b off sub bs else none
    | none => none
  | _ => none

private def writeScanFloat (m : Mem) (len : LengthMod) (arg : Val) (f : Float) : Option Mem :=
  match arg with
  | .ptr b off sub =>
    let bs : List MemByte := match len with
      | .l | .L => leU64 f.toBits.toNat
      | _ => leU32 f.toFloat32.toBits.toNat
    match m.blocks b with
    | some blk => if Mem.isAligned blk off bs.length then m.writeBytes b off sub bs else none
    | none => none
  | _ => none

private def writeScanBytes (m : Mem) (arg : Val) (bs : List UInt8) (addNul : Bool) : Option Mem :=
  match arg with
  | .ptr b off sub =>
    let payload := if addNul then bs ++ [0] else bs
    m.writeBytes b off sub (payload.map MemByte.byte)
  | _ => none

private def scanWindow (width? : Option Nat) (inp : List UInt8) : List UInt8 :=
  match width? with
  | none => inp
  | some w => inp.take w

private def skipInputSpace (inp : List UInt8) (pos : Nat) : List UInt8 × Nat :=
  let rest := inp.dropWhile isAsciiSpace
  (rest, pos + (inp.length - rest.length))

private def sscanfLoop (os : OSState) :
    Nat → List UInt8 → List UInt8 → Nat → List Val → Mem → Nat → Bool → ExtOutcome
  | _, [], _, _, _, m, assigned, _ =>
    .ok (.int .i32 (BitVec.ofNat 32 assigned)) m os
  | 0, _, _, _, _, _, _, _ => .ub
  | fuel + 1, fb :: fRest, inp, pos, vargs, m, assigned, anyMatched =>
    let stopInputFail : ExtOutcome :=
      let ret : Int := if anyMatched || assigned > 0 then Int.ofNat assigned else -1
      .ok (.int .i32 (BitVec.ofInt 32 ret)) m os
    let stopMatchFail : ExtOutcome :=
      .ok (.int .i32 (BitVec.ofNat 32 assigned)) m os
    if isAsciiSpace fb then
      let (inp1, pos1) := skipInputSpace inp pos
      sscanfLoop os fuel fRest inp1 pos1 vargs m assigned anyMatched
    else if fb != 37 then
      match inp with
      | [] => stopInputFail
      | ib :: iRest =>
        if ib == fb then
          sscanfLoop os fuel fRest iRest (pos + 1) vargs m assigned anyMatched
        else stopMatchFail
    else
      match fRest with
      | [] => .ub
      | 37 :: fAfter =>
        let (inp1, pos1) := skipInputSpace inp pos
        match inp1 with
        | [] => stopInputFail
        | ib :: iRest =>
          if ib == 37 then
            sscanfLoop os fuel fAfter iRest (pos1 + 1) vargs m assigned anyMatched
          else stopMatchFail
      | _ =>
        let (suppress, r1) := match fRest with
          | 42 :: rs => (true, rs)
          | rs => (false, rs)
        let (width?, r2, badWidth) := match r1 with
          | b :: _ =>
            if isAsciiDigit b then
              let (w, rs) := parseNatDigits 0 r1
              (some w, rs, w == 0)
            else (none, r1, false)
          | [] => (none, [], false)
        if badWidth then .ub
        else
          let (len, r3) := parseLengthMod r2
          match r3 with
          | [] => .ub
          | spec :: fAfter =>
            if spec == 110 then
              -- `%n`: store consumed input count, does not increment `assigned`
              if suppress then
                sscanfLoop os fuel fAfter inp pos vargs m assigned anyMatched
              else
                match vargs with
                | arg :: vRest =>
                  match writeScanInt m len arg (Int.ofNat pos) with
                  | some m' => sscanfLoop os fuel fAfter inp pos vRest m' assigned anyMatched
                  | none => .ub
                | [] => .ub
            else if spec == 99 then
              -- `%c`: does NOT skip whitespace, reads exact `width.getD 1` bytes, no NUL
              let cnt := width?.getD 1
              if inp.length < cnt then stopInputFail
              else
                let matched := inp.take cnt
                let inp' := inp.drop cnt
                let pos' := pos + cnt
                if suppress then
                  sscanfLoop os fuel fAfter inp' pos' vargs m assigned true
                else
                  match vargs with
                  | arg :: vRest =>
                    match writeScanBytes m arg matched false with
                    | some m' =>
                      sscanfLoop os fuel fAfter inp' pos' vRest m' (assigned + 1) true
                    | none => .ub
                  | [] => .ub
            else if spec == 91 then
              -- `%[...]`: scanset, does NOT skip whitespace, adds NUL
              match parseScanset fAfter with
              | none => .ub
              | some (negate, setBytes, fAfterSet) =>
                if inp.isEmpty then stopInputFail
                else
                  let inSet (b : UInt8) : Bool :=
                    if negate then !setBytes.contains b else setBytes.contains b
                  let win := scanWindow width? inp
                  let matched := win.takeWhile inSet
                  if matched.isEmpty then stopMatchFail
                  else
                    let cnt := matched.length
                    let inp' := inp.drop cnt
                    let pos' := pos + cnt
                    if suppress then
                      sscanfLoop os fuel fAfterSet inp' pos' vargs m assigned true
                    else
                      match vargs with
                      | arg :: vRest =>
                        match writeScanBytes m arg matched true with
                        | some m' =>
                          sscanfLoop os fuel fAfterSet inp' pos' vRest m' (assigned + 1) true
                        | none => .ub
                      | [] => .ub
            else if spec == 115 then
              -- `%s`: skip whitespace, read non-whitespace up to width, add NUL
              let (inp1, pos1) := skipInputSpace inp pos
              if inp1.isEmpty then stopInputFail
              else
                let win := scanWindow width? inp1
                let matched := win.takeWhile (fun b => !isAsciiSpace b)
                if matched.isEmpty then stopMatchFail
                else
                  let cnt := matched.length
                  let inp' := inp1.drop cnt
                  let pos' := pos1 + cnt
                  if suppress then
                    sscanfLoop os fuel fAfter inp' pos' vargs m assigned true
                  else
                    match vargs with
                    | arg :: vRest =>
                      match writeScanBytes m arg matched true with
                      | some m' =>
                        sscanfLoop os fuel fAfter inp' pos' vRest m' (assigned + 1) true
                      | none => .ub
                    | [] => .ub
            else if spec == 100 || spec == 105 || spec == 117 || spec == 111 ||
                    spec == 120 || spec == 88 then
              let (inp1, pos1) := skipInputSpace inp pos
              if inp1.isEmpty then stopInputFail
              else
                let baseMode : Nat :=
                  if spec == 105 then 0
                  else if spec == 111 then 8
                  else if spec == 120 || spec == 88 then 16
                  else 10
                let win := scanWindow width? inp1
                match parseScanInt baseMode win with
                | none => stopMatchFail
                | some (iv, cnt) =>
                  let inp' := inp1.drop cnt
                  let pos' := pos1 + cnt
                  if suppress then
                    sscanfLoop os fuel fAfter inp' pos' vargs m assigned true
                  else
                    match vargs with
                    | arg :: vRest =>
                      match writeScanInt m len arg iv with
                      | some m' =>
                        sscanfLoop os fuel fAfter inp' pos' vRest m' (assigned + 1) true
                      | none => .ub
                    | [] => .ub
            else if spec == 102 || spec == 70 || spec == 101 || spec == 69 ||
                    spec == 103 || spec == 71 || spec == 97 || spec == 65 then
              let (inp1, pos1) := skipInputSpace inp pos
              if inp1.isEmpty then stopInputFail
              else
                let win := scanWindow width? inp1
                match parseScanFloat win with
                | none => stopMatchFail
                | some (fv, cnt) =>
                  let inp' := inp1.drop cnt
                  let pos' := pos1 + cnt
                  if suppress then
                    sscanfLoop os fuel fAfter inp' pos' vargs m assigned true
                  else
                    match vargs with
                    | arg :: vRest =>
                      match writeScanFloat m len arg fv with
                      | some m' =>
                        sscanfLoop os fuel fAfter inp' pos' vRest m' (assigned + 1) true
                      | none => .ub
                    | [] => .ub
            else .ub

/-- Real C11 `sscanf(str, fmt, ...)` / `__isoc99_sscanf`. -/
def sscanfReal (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | .ptr bStr oStr sStr :: .ptr bFmt oFmt sFmt :: vargs =>
    match cstrBytes m bStr oStr sStr false, cstrBytes m bFmt oFmt sFmt false with
    | some inBs, some fmtBs =>
      sscanfLoop os fmtBs.length fmtBs inBs 0 vargs m 0 false
    | _, _ => .ub
  | _ => .ub

/-- Real C11 `vsscanf(str, fmt, ap)`. -/
def vsscanfReal (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bStr oStr sStr, .ptr bFmt oFmt sFmt, ap] =>
    match getVaArgs m os ap, cstrBytes m bStr oStr sStr false, cstrBytes m bFmt oFmt sFmt false with
    | some (_, _, vargs), some inBs, some fmtBs =>
      sscanfLoop os fmtBs.length fmtBs inBs 0 vargs m 0 false
    | _, _, _ => .ub
  | _ => .ub

/-! ## Real POSIX Error Strings (`strerror`, `strerror_r`, `gai_strerror`) -/

private def knownErrnoMessage? : Int → Option String
  | .negSucc _ => none
  | .ofNat n =>
    match n with
    | 0   => some "Success"
    | 1   => some "Operation not permitted"
    | 2   => some "No such file or directory"
    | 3   => some "No such process"
    | 4   => some "Interrupted system call"
    | 5   => some "Input/output error"
    | 6   => some "No such device or address"
    | 7   => some "Argument list too long"
    | 8   => some "Exec format error"
    | 9   => some "Bad file descriptor"
    | 10  => some "No child processes"
    | 11  => some "Resource temporarily unavailable"
    | 12  => some "Cannot allocate memory"
    | 13  => some "Permission denied"
    | 14  => some "Bad address"
    | 15  => some "Block device required"
    | 16  => some "Device or resource busy"
    | 17  => some "File exists"
    | 18  => some "Invalid cross-device link"
    | 19  => some "No such device"
    | 20  => some "Not a directory"
    | 21  => some "Is a directory"
    | 22  => some "Invalid argument"
    | 23  => some "Too many open files in system"
    | 24  => some "Too many open files"
    | 25  => some "Inappropriate ioctl for device"
    | 26  => some "Text file busy"
    | 27  => some "File too large"
    | 28  => some "No space left on device"
    | 29  => some "Illegal seek"
    | 30  => some "Read-only file system"
    | 31  => some "Too many links"
    | 32  => some "Broken pipe"
    | 33  => some "Numerical argument out of domain"
    | 34  => some "Numerical result out of range"
    | 35  => some "Resource deadlock avoided"
    | 36  => some "File name too long"
    | 37  => some "No locks available"
    | 38  => some "Function not implemented"
    | 39  => some "Directory not empty"
    | 40  => some "Too many levels of symbolic links"
    | 42  => some "No message of desired type"
    | 43  => some "Identifier removed"
    | 44  => some "Channel number out of range"
    | 45  => some "Level 2 not synchronized"
    | 46  => some "Level 3 halted"
    | 47  => some "Level 3 reset"
    | 48  => some "Link number out of range"
    | 49  => some "Protocol driver not attached"
    | 50  => some "No CSI structure available"
    | 51  => some "Level 2 halted"
    | 52  => some "Invalid exchange"
    | 53  => some "Invalid request descriptor"
    | 54  => some "Exchange full"
    | 55  => some "No anode"
    | 56  => some "Invalid request code"
    | 57  => some "Invalid slot"
    | 59  => some "Bad font file format"
    | 60  => some "Device not a stream"
    | 61  => some "No data available"
    | 62  => some "Timer expired"
    | 63  => some "Out of streams resources"
    | 64  => some "Machine is not on the network"
    | 65  => some "Package not installed"
    | 66  => some "Object is remote"
    | 67  => some "Link has been severed"
    | 68  => some "Advertise error"
    | 69  => some "Srmount error"
    | 70  => some "Communication error on send"
    | 71  => some "Protocol error"
    | 72  => some "Multihop attempted"
    | 73  => some "RFS specific error"
    | 74  => some "Bad message"
    | 75  => some "Value too large for defined data type"
    | 76  => some "Name not unique on network"
    | 77  => some "File descriptor in bad state"
    | 78  => some "Remote address changed"
    | 79  => some "Can not access a needed shared library"
    | 80  => some "Accessing a corrupted shared library"
    | 81  => some ".lib section in a.out corrupted"
    | 82  => some "Attempting to link in too many shared libraries"
    | 83  => some "Cannot exec a shared library directly"
    | 84  => some "Invalid or incomplete multibyte or wide character"
    | 85  => some "Interrupted system call should be restarted"
    | 86  => some "Streams pipe error"
    | 87  => some "Too many users"
    | 88  => some "Socket operation on non-socket"
    | 89  => some "Destination address required"
    | 90  => some "Message too long"
    | 91  => some "Protocol wrong type for socket"
    | 92  => some "Protocol not available"
    | 93  => some "Protocol not supported"
    | 94  => some "Socket type not supported"
    | 95  => some "Operation not supported"
    | 96  => some "Protocol family not supported"
    | 97  => some "Address family not supported by protocol"
    | 98  => some "Address already in use"
    | 99  => some "Cannot assign requested address"
    | 100 => some "Network is down"
    | 101 => some "Network is unreachable"
    | 102 => some "Network dropped connection on reset"
    | 103 => some "Software caused connection abort"
    | 104 => some "Connection reset by peer"
    | 105 => some "No buffer space available"
    | 106 => some "Transport endpoint is already connected"
    | 107 => some "Transport endpoint is not connected"
    | 108 => some "Cannot send after transport endpoint shutdown"
    | 109 => some "Too many references: cannot splice"
    | 110 => some "Connection timed out"
    | 111 => some "Connection refused"
    | 112 => some "Host is down"
    | 113 => some "No route to host"
    | 114 => some "Operation already in progress"
    | 115 => some "Operation now in progress"
    | 116 => some "Stale file handle"
    | 117 => some "Structure needs cleaning"
    | 118 => some "Not a XENIX named type file"
    | 119 => some "No XENIX semaphores available"
    | 120 => some "Is a named type file"
    | 121 => some "Remote I/O error"
    | 122 => some "Disk quota exceeded"
    | 123 => some "No medium found"
    | 124 => some "Wrong medium type"
    | 125 => some "Operation canceled"
    | 126 => some "Required key not available"
    | 127 => some "Key has expired"
    | 128 => some "Key has been revoked"
    | 129 => some "Key was rejected by service"
    | 130 => some "Owner died"
    | 131 => some "State not recoverable"
    | 132 => some "Operation not possible due to RF-kill"
    | 133 => some "Memory page has hardware error"
    | _   => none

/-- Linux x86-64 glibc error message for `errno` code `err`. -/
def errnoMessage (err : Int) : String :=
  (knownErrnoMessage? err).getD s!"Unknown error {err}"

/-- Linux x86-64 glibc `gai_strerror` message for `EAI_*` code `code`. -/
def gaiMessage : Int → String
  | .ofNat 0    => "Success"
  | .negSucc 0  => "Bad value for ai_flags"
  | .negSucc 1  => "Name or service not known"
  | .negSucc 2  => "Temporary failure in name resolution"
  | .negSucc 3  => "Non-recoverable failure in name resolution"
  | .negSucc 4  => "No address associated with hostname"
  | .negSucc 5  => "ai_family not supported"
  | .negSucc 6  => "ai_socktype not supported"
  | .negSucc 7  => "Servname not supported for ai_socktype"
  | .negSucc 8  => "Address family for hostname not supported"
  | .negSucc 9  => "Memory allocation failure"
  | .negSucc 10 => "System error"
  | .negSucc 11 => "Argument buffer overflow"
  | _           => "Unknown error"

private def cachedRoString (o : Oracle) (key : String) (msg : String) (m : Mem)
    (os : OSState) : ExtOutcome :=
  match getExtVals os key with
  | [.ptr b off sub] =>
    if (m.blocks b).isSome then .ok (.ptr b off sub) m os
    else
      match allocCstrBlock o 0 .ro .global (stringToBytes msg) m with
      | some (ptrVal, m') => .ok ptrVal m' (setExtVals os key [ptrVal])
      | none => .ub
  | _ =>
    match allocCstrBlock o 0 .ro .global (stringToBytes msg) m with
    | some (ptrVal, m') => .ok ptrVal m' (setExtVals os key [ptrVal])
    | none => .ub

/-- Real POSIX `strerror(errnum)` with cached read-only global string storage per `errno`. -/
def strerror (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 err] =>
    let e := err.toInt
    cachedRoString o s!"__strerror_{e}" (errnoMessage e) m os
  | _ => .ub

/-- Real GNU `char *strerror_r(int errnum, char *buf, size_t buflen)`. -/
def strerrorR (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 err, dst, .int .u64 buflen] =>
    let msgBs := stringToBytes (errnoMessage err.toInt)
    if buflen.toNat == 0 then
      if liveOrNull m dst then .ok dst m os else .ub
    else
      match dst with
      | .ptr bd od sd =>
        if writableAt m dst buflen.toNat then
          match m.writeBytes bd od sd ((msgBs.take (buflen.toNat - 1) ++ [0]).map MemByte.byte) with
          | some m' => .ok dst m' os
          | none => .ub
        else .ub
      | _ => .ub
  | _ => .ub

/-- Real XPG/POSIX `int __xpg_strerror_r(int errnum, char *buf, size_t buflen)`. -/
def xpgStrerrorR (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 err, dst, .int .u64 buflen] =>
    let e := err.toInt
    let msgBs := stringToBytes (errnoMessage e)
    let isKnown := (knownErrnoMessage? e).isSome
    if buflen.toNat == 0 then
      if liveOrNull m dst then
        .ok (.int .i32 (BitVec.ofInt 32 errnoERANGE)) (setErrno m os errnoERANGE) os
      else .ub
    else
      match dst with
      | .ptr bd od sd =>
        if writableAt m dst buflen.toNat then
          match m.writeBytes bd od sd ((msgBs.take (buflen.toNat - 1) ++ [0]).map MemByte.byte) with
          | some m' =>
            let rc : Int :=
              if msgBs.length + 1 > buflen.toNat then errnoERANGE
              else if !isKnown then errnoEINVAL
              else 0
            .ok (.int .i32 (BitVec.ofInt 32 rc)) m' os
          | none => .ub
        else .ub
      | _ => .ub
  | _ => .ub

/-- Real POSIX `gai_strerror(errcode)` with cached read-only global string storage. -/
def gaiStrerror (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 code] =>
    let c := code.toInt
    cachedRoString o s!"__gaistrerror_{c}" (gaiMessage c) m os
  | _ => .ub

end Libc
