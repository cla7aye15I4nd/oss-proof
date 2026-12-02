import C99.Spec

/-! External libc string/conversion/sscanf contracts and modular `RTMP_Log` boundary for
`librtmp/parseurl.c` (`Rtmpdump.External.Strings`). -/
namespace Rtmpdump.External.Strings

open C99 Machine C99.Sem C99.Spec

def coveredSymbols : List String :=
  ["strchr", "strcpy", "strstr", "strncmp", "strncasecmp", "atoi", "sscanf"]

inductive ExtStringsOk : String → List Val → Mem → OSState → Val → Mem → OSState → Prop where
  | strchr_ok (b : BlockId) (off : Int64) (c : BitVec 32) (len : Nat) (ret : Val)
      (m : Mem) (os : OSState)
      (hs : m.strlenAt b off = some len)
      (hr : Libc.memchrStep m b off (UInt8.ofNat (c.toNat % 256)) (len + 1) = some ret) :
      ExtStringsOk "strchr" [.ptr b off, .int .i32 c] m os ret m os
  | strstr_null (bh bn : BlockId) (oh on_ : Int64) (hlen nlen : Nat) (m : Mem) (os : OSState)
      (hh : m.strlenAt bh oh = some hlen) (hn : m.strlenAt bn on_ = some nlen) :
      ExtStringsOk "strstr" [.ptr bh oh, .ptr bn on_] m os .null m os
  | strstr_hit (bh bn : BlockId) (oh on_ : Int64) (hlen nlen i : Nat) (m : Mem) (os : OSState)
      (hh : m.strlenAt bh oh = some hlen) (hn : m.strlenAt bn on_ = some nlen)
      (hhi : i + nlen ≤ hlen)
      (heq : m.readBytes bh (Int64.ofInt (oh.toInt + i)) nlen = m.readBytes bn on_ nlen) :
      ExtStringsOk "strstr" [.ptr bh oh, .ptr bn on_] m os
        (.ptr bh (Int64.ofInt (oh.toInt + i))) m os
  | strncmp_ok (b1 b2 : BlockId) (o1 o2 : Int64) (n : BitVec 64) (len1 len2 : Nat)
      (r : BitVec 32) (m : Mem) (os : OSState)
      (h1 : m.strlenAt b1 o1 = some len1) (h2 : m.strlenAt b2 o2 = some len2)
      (heq : r = 0 → ∀ j < min n.toNat (min (len1 + 1) (len2 + 1)),
        m.readBytes b1 (Int64.ofInt (o1.toInt + j)) 1 =
        m.readBytes b2 (Int64.ofInt (o2.toInt + j)) 1) :
      ExtStringsOk "strncmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n] m os (.int .i32 r) m os
  | strncasecmp_ok (b1 b2 : BlockId) (o1 o2 : Int64) (n : BitVec 64) (len1 len2 : Nat)
      (r : BitVec 32) (m : Mem) (os : OSState)
      (h1 : m.strlenAt b1 o1 = some len1) (h2 : m.strlenAt b2 o2 = some len2) :
      ExtStringsOk "strncasecmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n] m os (.int .i32 r) m os
  | strcpy_ok (bd bs : BlockId) (od os_ : Int64) (len : Nat) (raw : List MemByte)
      (m m' : Mem) (os : OSState)
      (hs : m.strlenAt bs os_ = some len) (hr : m.readBytes bs os_ (len + 1) = some raw)
      (hdis : Libc.ptrDisjointOrEq bd od bs os_ (len + 1) = true)
      (hw : m.writeBytes bd od raw = some m') :
      ExtStringsOk "strcpy" [.ptr bd od, .ptr bs os_] m os (.ptr bd od) m' os
  | atoi_ok (b : BlockId) (off : Int64) (len : Nat) (r : BitVec 32) (m m' : Mem) (os : OSState)
      (hs : m.strlenAt b off = some len)
      (hm : m' = m ∨ Libc.writeErrno m os 34 = some m') :
      ExtStringsOk "atoi" [.ptr b off] m os (.int .i32 r) m' os
  | sscanf_hex_fail (bs bf bc : BlockId) (os_ of_ oc : Int64) (len : Nat) (r : BitVec 32)
      (m : Mem) (os : OSState)
      (hs : m.strlenAt bs os_ = some len)
      (hf : m.readBytes bf of_ 5 = some (("%02x".toUTF8.data.toList ++ [0]).map MemByte.byte))
      (hc : TypedCell [] m (.ptr bc oc) (.int .u32)) (hne : r.toInt ≠ 1) :
      ExtStringsOk "sscanf" [.ptr bs os_, .ptr bf of_, .ptr bc oc] m os (.int .i32 r) m os
  | sscanf_hex_ok (bs bf bc : BlockId) (os_ of_ oc : Int64) (len : Nat) (v : BitVec 32)
      (m m' : Mem) (os : OSState)
      (hs : m.strlenAt bs os_ = some len)
      (hf : m.readBytes bf of_ 5 = some (("%02x".toUTF8.data.toList ++ [0]).map MemByte.byte))
      (hw : Sem.writeVal m bc oc (.int .u32) (.int .u32 v) = some m') :
      ExtStringsOk "sscanf" [.ptr bs os_, .ptr bf of_, .ptr bc oc] m os (.int .i32 1) m' os

def ExtStringsStep (fn : String) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome → Prop
  | .ok ret m' os' => ExtStringsOk fn args m os ret m' os'
  | .ub => ¬ ∃ ret m' os', ExtStringsOk fn args m os ret m' os'

/-- `Libc.ExtStep` extended with the 7 string/sscanf routines in `coveredSymbols`. -/
def parseurlExt : ExtHandler := fun fn args m os out =>
  if fn ∈ coveredSymbols then ExtStringsStep fn args m os out
  else Libc.ExtStep fn args m os out

/-- External boundary contract for `RTMP_Log` in standalone `parseurlTU` verification. -/
def LogCallOk (args : List Val) (m : Mem) (os : OSState)
    (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ lvl bf of_ rest, args = .int .i32 lvl :: .ptr bf of_ :: rest ∧
    Libc.printfFmtOk m bf of_ ∧ ret = .void ∧ os' = os ∧
    (m' = m ∨ ∃ e, Libc.writeErrno m os e = some m')

def LogCallStep (args : List Val) (m : Mem) (os : OSState) : ExtOutcome → Prop
  | .ok ret m' os' => LogCallOk args m os ret m' os'
  | .ub => ¬ ∃ ret m' os', LogCallOk args m os ret m' os'

/-- `parseurlExt` plus the external `RTMP_Log` contract for modular `parseurlTU` proofs. -/
def parseurlModExt : ExtHandler := fun fn args m os out =>
  if fn == "RTMP_Log" then LogCallStep args m os out
  else parseurlExt fn args m os out

end Rtmpdump.External.Strings
