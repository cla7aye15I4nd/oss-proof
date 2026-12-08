import Libc.Common

/-!
# C11 Memory, String & Formatting Specifications (`Libc.MemStr`)

Adversarial specifications of `memcpy`, `memmove`, `memset`, `memcmp`, `strlen`,
`strcmp`, `strncmp`, `strchr`, `strcspn`, `strpbrk`, `snprintf`, and `strftime`.
-/

namespace Libc

open Core Semantics

inductive MemStrOk (pol : SemPolicy) :
    String → List Val → Mem → OSState → Val → Mem → OSState → Prop where
  | memcpy_zero_c2y (dst src : Val) (m : Mem) (os : OSState)
      (hc2y : pol.allowC2yZeroLen = true) (hdst : isLiveOrNull m dst) (hsrc : isLiveOrNull m src) :
      MemStrOk pol "memcpy" [dst, src, .int .u64 0] m os dst m os
  | memcpy_ok (bd bs : BlockId) (od os_ : Int64) (sd ss : SubObj) (n : Nat) (bytes : List MemByte) (m m' : Mem) (os : OSState)
      (hdis : disjointRanges bd od bs os_ n = true)
      (hrd : m.readBytes bs os_ ss n = some bytes)
      (hwr : m.writeBytes bd od sd bytes = some m') :
      MemStrOk pol "memcpy" [.ptr bd od sd, .ptr bs os_ ss, .int .u64 (BitVec.ofNat 64 n)] m os (.ptr bd od sd) m' os
  | memmove_ok (bd bs : BlockId) (od os_ : Int64) (sd ss : SubObj) (n : Nat) (bytes : List MemByte) (m m' : Mem) (os : OSState)
      (hrd : m.readBytes bs os_ ss n = some bytes)
      (hwr : m.writeBytes bd od sd bytes = some m') :
      MemStrOk pol "memmove" [.ptr bd od sd, .ptr bs os_ ss, .int .u64 (BitVec.ofNat 64 n)] m os (.ptr bd od sd) m' os
  | memset_ok (bd : BlockId) (od : Int64) (sd : SubObj) (c : BitVec 32) (n : Nat) (m m' : Mem) (os : OSState)
      (hwr : m.writeBytes bd od sd (List.replicate n (.byte (UInt8.ofNat (c.toNat % 256)))) = some m') :
      MemStrOk pol "memset" [.ptr bd od sd, .int .i32 c, .int .u64 (BitVec.ofNat 64 n)] m os (.ptr bd od sd) m' os
  | memcmp_zero_c2y (p1 p2 : Val) (m : Mem) (os : OSState)
      (hc2y : pol.allowC2yZeroLen = true) (h1 : isLiveOrNull m p1) (h2 : isLiveOrNull m p2) :
      MemStrOk pol "memcmp" [p1, p2, .int .u64 0] m os (.int .i32 0) m os
  | memcmp_ok (b1 b2 : BlockId) (o1 o2 : Int64) (s1 s2 : SubObj) (n : Nat) (r1 r2 : List MemByte) (bs1 bs2 : List UInt8) (ret : BitVec 32) (m : Mem) (os : OSState)
      (h1 : m.readBytes b1 o1 s1 n = some r1 ∧ memBytesConcrete m r1 = some bs1)
      (h2 : m.readBytes b2 o2 s2 n = some r2 ∧ memBytesConcrete m r2 = some bs2)
      (hret : sameSign (cmpBytes bs1 bs2) ret) :
      MemStrOk pol "memcmp" [.ptr b1 o1 s1, .ptr b2 o2 s2, .int .u64 (BitVec.ofNat 64 n)] m os (.int .i32 ret) m os
  | snprintf_ok (dst : Val) (maxSz flen outLen : Nat) (bf : BlockId) (of_ : Int64) (sf : SubObj) (rawFmt : List MemByte) (fmtBs outBs : List UInt8) (rest : List Val) (ret : Int32) (m m' : Mem) (os : OSState)
      (hfmt : m.strlenAt bf of_ sf = some flen ∧ m.readBytes bf of_ sf flen = some rawFmt ∧ allConcreteBytes rawFmt = some fmtBs ∧ hasPctN fmtBs = false)
      (hwr : (maxSz = 0 ∧ isLiveOrNull m dst ∧ m' = m) ∨ (0 < maxSz ∧ ∃ bd od sd, dst = .ptr bd od sd ∧ outLen < maxSz ∧ outBs.length = outLen + 1 ∧ outBs.getLast? = some 0 ∧ m.writeBytes bd od sd (outBs.map MemByte.byte) = some m')) :
      MemStrOk pol "snprintf" (dst :: .int .u64 (BitVec.ofNat 64 maxSz) :: .ptr bf of_ sf :: rest) m os (.int .i32 (BitVec.ofInt 32 ret.toInt)) m' os
  | strlen_ok (b : BlockId) (off : Int64) (sub : SubObj) (len : Nat) (m : Mem) (os : OSState)
      (hlen : m.strlenAt b off sub = some len) :
      MemStrOk pol "strlen" [.ptr b off sub] m os (.int .u64 (BitVec.ofNat 64 len)) m os
  | strcmp_ok (b1 b2 : BlockId) (o1 o2 : Int64) (s1 s2 : SubObj) (l1 l2 : Nat) (r1 r2 : List MemByte) (bs1 bs2 : List UInt8) (ret : BitVec 32) (m : Mem) (os : OSState)
      (h1 : m.strlenAt b1 o1 s1 = some l1 ∧ m.readBytes b1 o1 s1 (l1 + 1) = some r1 ∧ allConcreteBytes r1 = some bs1)
      (h2 : m.strlenAt b2 o2 s2 = some l2 ∧ m.readBytes b2 o2 s2 (l2 + 1) = some r2 ∧ allConcreteBytes r2 = some bs2)
      (hret : sameSign (cmpBytes bs1 bs2) ret) :
      MemStrOk pol "strcmp" [.ptr b1 o1 s1, .ptr b2 o2 s2] m os (.int .i32 ret) m os
  | strchr_ok (b : BlockId) (off : Int64) (sub : SubObj) (c : BitVec 32) (len : Nat) (raw : List MemByte) (bs : List UInt8) (res : Val) (m : Mem) (os : OSState)
      (hs : m.strlenAt b off sub = some len ∧ m.readBytes b off sub (len + 1) = some raw ∧ allConcreteBytes raw = some bs)
      (hres : res = match bs.findIdx? (· == UInt8.ofNat (c.toNat % 256)) with | some idx => .ptr b (Int64.ofInt (off.toInt + idx)) sub | none => .null) :
      MemStrOk pol "strchr" [.ptr b off sub, .int .i32 c] m os res m os
  | strcspn_ok (b1 b2 : BlockId) (o1 o2 : Int64) (s1 s2 : SubObj) (l1 l2 : Nat) (r1 r2 : List MemByte) (bs1 bs2 : List UInt8) (m : Mem) (os : OSState)
      (h1 : m.strlenAt b1 o1 s1 = some l1 ∧ m.readBytes b1 o1 s1 l1 = some r1 ∧ allConcreteBytes r1 = some bs1)
      (h2 : m.strlenAt b2 o2 s2 = some l2 ∧ m.readBytes b2 o2 s2 l2 = some r2 ∧ allConcreteBytes r2 = some bs2) :
      MemStrOk pol "strcspn" [.ptr b1 o1 s1, .ptr b2 o2 s2] m os (.int .u64 (BitVec.ofNat 64 ((bs1.findIdx? (fun c => bs2.contains c)).getD l1))) m os
  | strpbrk_ok (b1 b2 : BlockId) (o1 o2 : Int64) (s1 s2 : SubObj) (l1 l2 : Nat) (r1 r2 : List MemByte) (bs1 bs2 : List UInt8) (m : Mem) (os : OSState)
      (h1 : m.strlenAt b1 o1 s1 = some l1 ∧ m.readBytes b1 o1 s1 l1 = some r1 ∧ allConcreteBytes r1 = some bs1)
      (h2 : m.strlenAt b2 o2 s2 = some l2 ∧ m.readBytes b2 o2 s2 l2 = some r2 ∧ allConcreteBytes r2 = some bs2) :
      MemStrOk pol "strpbrk" [.ptr b1 o1 s1, .ptr b2 o2 s2] m os (match bs1.findIdx? (fun c => bs2.contains c) with | some idx => .ptr b1 (Int64.ofInt (o1.toInt + idx)) s1 | none => .null) m os
  | strncmp_ok (b1 b2 : BlockId) (o1 o2 : Int64) (s1 s2 : SubObj) (n l1 l2 : Nat) (raw1 raw2 : List MemByte) (bs1 bs2 : List UInt8) (ret : BitVec 32) (m : Mem) (os : OSState)
      (h1 : m.readBytes b1 o1 s1 l1 = some raw1 ∧ allConcreteBytes raw1 = some bs1 ∧ (l1 = n ∨ (l1 < n ∧ bs1.getLast? = some 0)))
      (h2 : m.readBytes b2 o2 s2 l2 = some raw2 ∧ allConcreteBytes raw2 = some bs2 ∧ (l2 = n ∨ (l2 < n ∧ bs2.getLast? = some 0)))
      (hret : sameSign (cmpBytes bs1 bs2) ret) :
      MemStrOk pol "strncmp" [.ptr b1 o1 s1, .ptr b2 o2 s2, .int .u64 (BitVec.ofNat 64 n)] m os (.int .i32 ret) m os
  | strftime_ok (bd bf bt : BlockId) (od of_ ot : Int64) (sd sf st : SubObj) (maxSz flen outLen : Nat) (rawFmt : List MemByte) (fmtBs outBs : List UInt8) (m m' : Mem) (os : OSState)
      (hfmtLen : m.strlenAt bf of_ sf = some flen)
      (hfmtRd : m.readBytes bf of_ sf flen = some rawFmt)
      (hfmtBs : allConcreteBytes rawFmt = some fmtBs)
      (hfmtValid : validStrftimeFmt fmtBs = true)
      (htm : ∃ tmBytes, m.readBytes bt ot st lp64SizeofTm = some tmBytes)
      (hout : outLen < maxSz ∧ outBs.length = outLen + 1 ∧ outBs.getLast? = some 0)
      (hwr : m.writeBytes bd od sd (outBs.map MemByte.byte) = some m') :
      MemStrOk pol "strftime" [.ptr bd od sd, .int .u64 (BitVec.ofNat 64 maxSz), .ptr bf of_ sf, .ptr bt ot st]
        m os (.int .u64 (BitVec.ofNat 64 outLen)) m' os

end Libc
