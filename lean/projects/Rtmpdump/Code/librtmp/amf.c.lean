import C99.DSL
import C99.Spec

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Rtmpdump.Amf

open C99 Machine C99.Spec

/-! Wide, byte-granular specification predicates for `librtmp/amf.c`. -/

abbrev BeBytes (m : Mem) (p : Val) (n : Nat) (v : Nat) : Prop :=
  ∃ (b : BlockId) (off : Int64) (bs : List UInt8),
    p = .ptr b off ∧ m.readBytes b off n = some (bs.map .byte) ∧
    bs.length = n ∧ bs.foldl (fun acc u => acc * 256 + u.toNat) 0 = v

abbrev AmfRd1 (m : Mem) (p : Val) : Prop := Readable m p 1
abbrev AmfRd2 (m : Mem) (p : Val) : Prop := Readable m p 2
abbrev AmfRd3 (m : Mem) (p : Val) : Prop := Readable m p 3
abbrev AmfRd4 (m : Mem) (p : Val) : Prop := Readable m p 4
abbrev AmfRd8 (m : Mem) (p : Val) : Prop := Readable m p 8

abbrev AmfDec16Post (m' : Mem) (p : Val) (r : UInt16) : Prop := BeBytes m' p 2 r.toNat
abbrev AmfDec24Post (m' : Mem) (p : Val) (r : UInt32) : Prop := BeBytes m' p 3 r.toNat
abbrev AmfDec32Post (m' : Mem) (p : Val) (r : UInt32) : Prop := BeBytes m' p 4 r.toNat
abbrev AmfDecNumPost (m' : Mem) (p : Val) (r : Val) : Prop :=
  ∃ bits : BitVec 64, r = .int .u64 bits ∧ BeBytes m' p 8 bits.toNat
abbrev AmfDecBoolPost (m' : Mem) (p : Val) (r : Int32) : Prop :=
  ∃ b off u, p = .ptr b off ∧ m'.readBytes b off 1 = some [.byte u] ∧
    r = (if u == 0 then 0 else 1)

/-- Aligned in-bounds pointer to an object of type `ty` (read-only or writable). -/
abbrev StructPtr (tags : TypeEnv) (m : Mem) (p : Val) (ty : CTy) : Prop :=
  ∃ b off blk, p = .ptr b off ∧ m.blocks b = some blk ∧
    Mem.inBounds blk off (sizeofTy tags ty) = true ∧
    Mem.isAligned blk off (alignofTy tags ty) = true

abbrev AmfDecStrPre (tags : TypeEnv) (owned : BlockSet) (m : Mem) (data bv : Val) : Prop :=
  Readable m data 2 ∧ TypedCell tags m bv (.structTy "AVal") ∧ DisjointFrom bv owned

abbrev AmfDecStrPost (tags : TypeEnv) (m m' : Mem) (data bv : Val) : Prop :=
  ∃ b off len, data = .ptr b off ∧ BeBytes m data 2 len ∧
    readField? tags m' bv "AVal" "av_len" = some (.int .i32 (BitVec.ofNat 32 len)) ∧
    readField? tags m' bv "AVal" "av_val" =
      some (if len > 0 then .ptr b (Int64.ofInt (off.toInt + 2)) else .null)

abbrev AmfDecLongStrPre (tags : TypeEnv) (owned : BlockSet) (m : Mem) (data bv : Val) : Prop :=
  Readable m data 4 ∧ TypedCell tags m bv (.structTy "AVal") ∧ DisjointFrom bv owned

abbrev AmfDecLongStrPost (tags : TypeEnv) (m m' : Mem) (data bv : Val) : Prop :=
  ∃ b off len, data = .ptr b off ∧ BeBytes m data 4 len ∧
    readField? tags m' bv "AVal" "av_len" = some (.int .i32 (BitVec.ofNat 32 len)) ∧
    readField? tags m' bv "AVal" "av_val" =
      some (if (BitVec.ofNat 32 len).toInt > 0 then .ptr b (Int64.ofInt (off.toInt + 4)) else .null)

abbrev AmfOutBuf (owned : BlockSet) (m : Mem) (output outend : Val) : Prop :=
  DisjointFrom output owned ∧
  (output = .null ∨ outend = .null ∨
    ∃ b o1 o2 blk, output = .ptr b o1 ∧ outend = .ptr b o2 ∧
      m.blocks b = some blk ∧ blk.perm = .rw ∧
      0 ≤ o1.toInt ∧ o1.toInt ≤ (blk.size : Int) ∧
      0 ≤ o2.toInt ∧ o2.toInt ≤ (blk.size : Int))

abbrev AmfEncBePost (m' : Mem) (output outend : Val) (k : Nat) (v : Nat) (r : Val) : Prop :=
  (∃ b o1 o2, output = .ptr b o1 ∧ outend = .ptr b o2 ∧ o1.toInt + k ≤ o2.toInt ∧
    r = .ptr b (Int64.ofInt (o1.toInt + k)) ∧ BeBytes m' output k v) ∨
  ((∀ b o1 o2, output = .ptr b o1 → outend = .ptr b o2 → o2.toInt < o1.toInt + k) ∧ r = .null)

abbrev AmfEnc16Post (m' : Mem) (output outend : Val) (nVal : Int16) (r : Val) : Prop :=
  AmfEncBePost m' output outend 2 nVal.toBitVec.toNat r

abbrev AmfEnc24Post (m' : Mem) (output outend : Val) (nVal : Int32) (r : Val) : Prop :=
  AmfEncBePost m' output outend 3 (nVal.toBitVec.toNat % 16777216) r

abbrev AmfEnc32Post (m' : Mem) (output outend : Val) (nVal : Int32) (r : Val) : Prop :=
  AmfEncBePost m' output outend 4 nVal.toBitVec.toNat r

abbrev AmfEncBoolPost (m' : Mem) (output outend : Val) (bVal : Int32) (r : Val) : Prop :=
  (∃ b o1 o2, output = .ptr b o1 ∧ outend = .ptr b o2 ∧ o1.toInt + 2 ≤ o2.toInt ∧
    r = .ptr b (Int64.ofInt (o1.toInt + 2)) ∧
    m'.readBytes b o1 2 = some [.byte 1, .byte (if bVal == 0 then 0 else 1)]) ∨
  ((∀ b o1 o2, output = .ptr b o1 → outend = .ptr b o2 → o2.toInt < o1.toInt + 2) ∧ r = .null)

abbrev AmfEncNumPre (owned : BlockSet) (m : Mem) (output outend dVal : Val) : Prop :=
  AmfOutBuf owned m output outend ∧ ∃ bits : BitVec 64, dVal = .int .u64 bits

abbrev AmfEncNumPost (m' : Mem) (output outend dVal r : Val) : Prop :=
  (∃ b o1 o2 bits, output = .ptr b o1 ∧ outend = .ptr b o2 ∧ dVal = .int .u64 bits ∧
    o1.toInt + 9 ≤ o2.toInt ∧ r = .ptr b (Int64.ofInt (o1.toInt + 9)) ∧
    m'.readBytes b o1 1 = some [.byte 0] ∧
    BeBytes m' (.ptr b (Int64.ofInt (o1.toInt + 1))) 8 bits.toNat) ∨
  ((∀ b o1 o2, output = .ptr b o1 → outend = .ptr b o2 → o2.toInt < o1.toInt + 9) ∧ r = .null)

abbrev AmfPropTypePre (tags : TypeEnv) (m : Mem) (prop : Val) : Prop :=
  StructPtr tags m prop (.structTy "AMFObjectProperty") ∧
  ∃ t, readField? tags m prop "AMFObjectProperty" "p_type" = some (.int .u32 t)

abbrev AmfPropGetTypePost (tags : TypeEnv) (m' : Mem) (prop : Val) (r : UInt32) : Prop :=
  readField? tags m' prop "AMFObjectProperty" "p_type" = some (.int .u32 r.toBitVec)

abbrev AmfPropIsValidPost (tags : TypeEnv) (m' : Mem) (prop : Val) (r : Int32) : Prop :=
  ∃ t, readField? tags m' prop "AMFObjectProperty" "p_type" = some (.int .u32 t) ∧
    r = (if t == 255#32 then 0 else 1)

abbrev ReadPropNumber (tags : TypeEnv) (m : Mem) (prop : Val) (bits : BitVec 64) : Prop :=
  ∃ b off, prop = .ptr b off ∧
    Sem.readVal tags m b (Int64.ofInt (off.toInt + 24)) (.flt .f64) = some (.int .u64 bits)

abbrev AmfPropNumberPre (tags : TypeEnv) (m : Mem) (prop : Val) : Prop :=
  StructPtr tags m prop (.structTy "AMFObjectProperty") ∧
  ∃ bits, ReadPropNumber tags m prop bits

abbrev AmfPropGetNumberPost (tags : TypeEnv) (m' : Mem) (prop : Val) (r : Val) : Prop :=
  ∃ bits, ReadPropNumber tags m' prop bits ∧ r = .int .u64 bits

abbrev AmfPropGetBooleanPost (tags : TypeEnv) (m' : Mem) (prop : Val) (r : Int32) : Prop :=
  ∃ bits, ReadPropNumber tags m' prop bits ∧ r = (if bits == 0 then 0 else 1)

abbrev AmfPropGetNamePre (tags : TypeEnv) (owned : BlockSet) (m : Mem) (prop name : Val) : Prop :=
  StructPtr tags m prop (.structTy "AMFObjectProperty") ∧
  TypedCell tags m name (.structTy "AVal") ∧ DisjointFrom name owned

abbrev AmfPropGetNamePost (m m' : Mem) (prop name : Val) : Prop :=
  ∃ bp op bn on bs, prop = .ptr bp op ∧ name = .ptr bn on ∧
    m.readBytes bp op 16 = some bs ∧ m'.readBytes bn on 16 = some bs

abbrev AmfPropSetNamePre (tags : TypeEnv) (owned : BlockSet) (m : Mem) (prop name : Val) : Prop :=
  TypedCell tags m prop (.structTy "AMFObjectProperty") ∧ DisjointFrom prop owned ∧
  StructPtr tags m name (.structTy "AVal")

abbrev AmfPropSetNamePost (m m' : Mem) (prop name : Val) : Prop :=
  ∃ bp op bn on bs, prop = .ptr bp op ∧ name = .ptr bn on ∧
    m.readBytes bn on 16 = some bs ∧ m'.readBytes bp op 16 = some bs

abbrev AmfPropGetStringPre (tags : TypeEnv) (owned : BlockSet) (m : Mem) (prop str : Val) : Prop :=
  AmfPropTypePre tags m prop ∧ TypedCell tags m str (.structTy "AVal") ∧ DisjointFrom str owned

abbrev AmfPropGetStringPost (tags : TypeEnv) (m m' : Mem) (prop str : Val) : Prop :=
  ∃ bp op bs_ os t bytes, prop = .ptr bp op ∧ str = .ptr bs_ os ∧
    readField? tags m prop "AMFObjectProperty" "p_type" = some (.int .u32 t) ∧
    (if t == 2#32 then m.readBytes bp (Int64.ofInt (op.toInt + 24)) 16 = some bytes
     else bytes = Mem.encodeNull ++ Mem.encodeInt .i32 0 ++ List.replicate 4 (.byte 0)) ∧
    m'.readBytes bs_ os 16 = some bytes

abbrev AmfPropGetObjectPre (tags : TypeEnv) (owned : BlockSet) (m : Mem) (prop obj : Val) : Prop :=
  AmfPropTypePre tags m prop ∧ TypedCell tags m obj (.structTy "AMFObject") ∧ DisjointFrom obj owned

abbrev AmfPropGetObjectPost (tags : TypeEnv) (m m' : Mem) (prop obj : Val) : Prop :=
  ∃ bp op bo oo t bytes, prop = .ptr bp op ∧ obj = .ptr bo oo ∧
    readField? tags m prop "AMFObjectProperty" "p_type" = some (.int .u32 t) ∧
    (if t == 3#32 then m.readBytes bp (Int64.ofInt (op.toInt + 24)) 16 = some bytes
     else bytes = Mem.encodeInt .i32 0 ++ List.replicate 4 (.byte 0) ++ Mem.encodeNull) ∧
    m'.readBytes bo oo 16 = some bytes

abbrev AmfCountPropPre (tags : TypeEnv) (m : Mem) (obj : Val) : Prop :=
  StructPtr tags m obj (.structTy "AMFObject") ∧
  ∃ n, readField? tags m obj "AMFObject" "o_num" = some (.int .i32 n)

abbrev AmfCountPropPost (tags : TypeEnv) (m' : Mem) (obj : Val) (r : Int32) : Prop :=
  readField? tags m' obj "AMFObject" "o_num" = some (.int .i32 r.toBitVec)

abbrev Amf3CDGetPropPre (tags : TypeEnv) (m : Mem) (cd : Val) : Prop :=
  StructPtr tags m cd (.structTy "AMF3ClassDef") ∧
  ∃ num, readField? tags m cd "AMF3ClassDef" "cd_num" = some (.int .i32 num) ∧
    (0 < num.toInt →
      ∃ bp op blk, readField? tags m cd "AMF3ClassDef" "cd_props" = some (.ptr bp op) ∧
        m.blocks bp = some blk ∧
        Mem.inBounds blk op (num.toInt.toNat * 16) = true ∧
        Mem.isAligned blk op 8 = true)

abbrev Amf3CDGetPropPost (tags : TypeEnv) (m' : Mem) (cd : Val) (idx : Int32) (r : Val) : Prop :=
  StructPtr tags m' r (.structTy "AVal") ∧
  ∃ num, readField? tags m' cd "AMF3ClassDef" "cd_num" = some (.int .i32 num) ∧
    if 0 ≤ idx.toInt ∧ idx.toInt < num.toInt then
      ∃ bp op, readField? tags m' cd "AMF3ClassDef" "cd_props" = some (.ptr bp op) ∧
        r = .ptr bp (Int64.ofInt (op.toInt + idx.toInt * 16))
    else
      ∃ br or_, r = .ptr br or_ ∧
        m'.readBytes br or_ 16 = some (Mem.encodeNull ++ Mem.encodeInt .i32 0 ++ List.replicate 4 (.byte 0))

/-- Byte-granular range disjointness (allows non-overlapping slices within the same allocation). -/
abbrev AmfDisjRange (p1 : Val) (n1 : Nat) (p2 : Val) (n2 : Nat) : Prop :=
  ∀ b1 o1 b2 o2, p1 = .ptr b1 o1 → p2 = .ptr b2 o2 →
    b1 ≠ b2 ∨ o1.toInt + n1 ≤ o2.toInt ∨ o2.toInt + n2 ≤ o1.toInt

abbrev AmfAValPtr (tags : TypeEnv) (m : Mem) (av : Val) (len : BitVec 32) : Prop :=
  StructPtr tags m av (.structTy "AVal") ∧
  readField? tags m av "AVal" "av_len" = some (.int .i32 len) ∧
  0 ≤ len.toInt

abbrev AmfEncStrPre (tags : TypeEnv) (owned : BlockSet) (m : Mem) (output outend bv : Val) : Prop :=
  DisjointFrom output owned ∧
  ∃ b o1 o2 blk len, output = .ptr b o1 ∧ outend = .ptr b o2 ∧
    m.blocks b = some blk ∧ blk.perm = .rw ∧
    0 ≤ o1.toInt ∧ o1.toInt ≤ (blk.size : Int) ∧
    0 ≤ o2.toInt ∧ o2.toInt ≤ (blk.size : Int) ∧
    AmfAValPtr tags m bv len ∧
    (o1.toInt + 5 + len.toInt ≤ (blk.size : Int) ∨
      (len.toInt < 65536 ∧ o1.toInt + 3 + len.toInt ≤ (blk.size : Int) ∧ o2.toInt < o1.toInt + 3 + len.toInt)) ∧
    (o1.toInt + 5 + len.toInt ≤ o2.toInt →
      let hdr : Nat := if len.toInt < 65536 then 3 else 5
      AmfDisjRange output (hdr + len.toInt.toNat) bv 16 ∧
      ∃ bs os_ blkS, readField? tags m bv "AVal" "av_val" = some (.ptr bs os_) ∧
        m.blocks bs = some blkS ∧ Mem.inBounds blkS os_ len.toInt.toNat = true ∧
        AmfDisjRange output (hdr + len.toInt.toNat) (.ptr bs os_) len.toInt.toNat)

abbrev AmfEncStrPost (tags : TypeEnv) (m m' : Mem) (output outend bv r : Val) : Prop :=
  ∃ b o1 o2 len, output = .ptr b o1 ∧ outend = .ptr b o2 ∧
    readField? tags m bv "AVal" "av_len" = some (.int .i32 len) ∧
    ((o1.toInt + 5 + len.toInt ≤ o2.toInt ∧
      let hdr : Nat := if len.toInt < 65536 then 3 else 5
      r = .ptr b (Int64.ofInt (o1.toInt + hdr + len.toInt)) ∧
      m'.readBytes b o1 1 = some [.byte (if len.toInt < 65536 then 2 else 12)] ∧
      BeBytes m' (.ptr b (Int64.ofInt (o1.toInt + 1))) (hdr - 1) len.toInt.toNat ∧
      ∃ bs os_ raw, readField? tags m bv "AVal" "av_val" = some (.ptr bs os_) ∧
        m.readBytes bs os_ len.toInt.toNat = some raw ∧
        m'.readBytes b (Int64.ofInt (o1.toInt + hdr)) len.toInt.toNat = some raw) ∨
     (o2.toInt < o1.toInt + 5 + len.toInt ∧ r = .null))

abbrev AmfNamePrefixPre (tags : TypeEnv) (owned : BlockSet) (m : Mem) (output outend strName : Val) : Prop :=
  DisjointFrom output owned ∧
  ∃ b o1 o2 blk nlen, output = .ptr b o1 ∧ outend = .ptr b o2 ∧
    m.blocks b = some blk ∧ blk.perm = .rw ∧
    0 ≤ o1.toInt ∧ o1.toInt ≤ (blk.size : Int) ∧
    0 ≤ o2.toInt ∧ o2.toInt ≤ (blk.size : Int) ∧
    AmfAValPtr tags m strName nlen ∧
    o1.toInt + 2 + nlen.toInt ≤ (blk.size : Int) ∧
    (o1.toInt + 2 + nlen.toInt ≤ o2.toInt →
      AmfDisjRange output (2 + nlen.toInt.toNat) strName 16 ∧
      ∃ bs os_ blkS, readField? tags m strName "AVal" "av_val" = some (.ptr bs os_) ∧
        m.blocks bs = some blkS ∧ Mem.inBounds blkS os_ nlen.toInt.toNat = true ∧
        AmfDisjRange output (2 + nlen.toInt.toNat) (.ptr bs os_) nlen.toInt.toNat)

abbrev AmfEncNamedStrPre (tags : TypeEnv) (owned : BlockSet) (m : Mem)
    (output outend strName strValue : Val) : Prop :=
  AmfNamePrefixPre tags owned m output outend strName ∧
  ∀ b o1 o2 nlen, output = .ptr b o1 → outend = .ptr b o2 →
    readField? tags m strName "AVal" "av_len" = some (.int .i32 nlen) →
    o1.toInt + 2 + nlen.toInt ≤ o2.toInt →
    AmfDisjRange output (2 + nlen.toInt.toNat) strValue 16 ∧
    AmfEncStrPre tags owned m (.ptr b (Int64.ofInt (o1.toInt + 2 + nlen.toInt))) outend strValue

abbrev AmfEncNamedStrPost (tags : TypeEnv) (m m' : Mem)
    (output outend strName strValue r : Val) : Prop :=
  ∃ b o1 o2 nlen, output = .ptr b o1 ∧ outend = .ptr b o2 ∧
    readField? tags m strName "AVal" "av_len" = some (.int .i32 nlen) ∧
    ((o2.toInt < o1.toInt + 2 + nlen.toInt ∧ r = .null) ∨
     (o1.toInt + 2 + nlen.toInt ≤ o2.toInt ∧
      BeBytes m' output 2 (nlen.toInt.toNat % 65536) ∧
      (∃ bns ons rawN, readField? tags m strName "AVal" "av_val" = some (.ptr bns ons) ∧
        m.readBytes bns ons nlen.toInt.toNat = some rawN ∧
        m'.readBytes b (Int64.ofInt (o1.toInt + 2)) nlen.toInt.toNat = some rawN) ∧
      ∃ vlen, readField? tags m strValue "AVal" "av_len" = some (.int .i32 vlen) ∧
        ((o2.toInt < o1.toInt + 2 + nlen.toInt + 5 + vlen.toInt ∧ r = .null) ∨
         (o1.toInt + 2 + nlen.toInt + 5 + vlen.toInt ≤ o2.toInt ∧
          let mid := o1.toInt + 2 + nlen.toInt
          let hdr : Nat := if vlen.toInt < 65536 then 3 else 5
          r = .ptr b (Int64.ofInt (mid + hdr + vlen.toInt)) ∧
          m'.readBytes b (Int64.ofInt mid) 1 = some [.byte (if vlen.toInt < 65536 then 2 else 12)] ∧
          BeBytes m' (.ptr b (Int64.ofInt (mid + 1))) (hdr - 1) vlen.toInt.toNat ∧
          ∃ bvs ovs rawV, readField? tags m strValue "AVal" "av_val" = some (.ptr bvs ovs) ∧
            rawV.length = vlen.toInt.toNat ∧
            m'.readBytes b (Int64.ofInt (mid + hdr)) vlen.toInt.toNat = some rawV ∧
            (AmfDisjRange output (2 + nlen.toInt.toNat) (.ptr bvs ovs) vlen.toInt.toNat →
              m.readBytes bvs ovs vlen.toInt.toNat = some rawV)))))

abbrev AmfEncNamedNumPre (tags : TypeEnv) (owned : BlockSet) (m : Mem)
    (output outend strName dVal : Val) : Prop :=
  AmfNamePrefixPre tags owned m output outend strName ∧
  ∃ bits : BitVec 64, dVal = .int .u64 bits

abbrev AmfEncNamedNumPost (tags : TypeEnv) (m m' : Mem)
    (output outend strName dVal r : Val) : Prop :=
  ∃ b o1 o2 nlen bits, output = .ptr b o1 ∧ outend = .ptr b o2 ∧ dVal = .int .u64 bits ∧
    readField? tags m strName "AVal" "av_len" = some (.int .i32 nlen) ∧
    ((o1.toInt + 2 + nlen.toInt + 9 ≤ o2.toInt ∧
      let mid := o1.toInt + 2 + nlen.toInt
      r = .ptr b (Int64.ofInt (mid + 9)) ∧
      BeBytes m' output 2 (nlen.toInt.toNat % 65536) ∧
      (∃ bns ons rawN, readField? tags m strName "AVal" "av_val" = some (.ptr bns ons) ∧
        m.readBytes bns ons nlen.toInt.toNat = some rawN ∧
        m'.readBytes b (Int64.ofInt (o1.toInt + 2)) nlen.toInt.toNat = some rawN) ∧
      m'.readBytes b (Int64.ofInt mid) 1 = some [.byte 0] ∧
      BeBytes m' (.ptr b (Int64.ofInt (mid + 1))) 8 bits.toNat) ∨
     (o2.toInt < o1.toInt + 2 + nlen.toInt + 9 ∧ r = .null))

abbrev AmfEncNamedBoolPost (tags : TypeEnv) (m m' : Mem)
    (output outend strName : Val) (bVal : Int32) (r : Val) : Prop :=
  ∃ b o1 o2 nlen, output = .ptr b o1 ∧ outend = .ptr b o2 ∧
    readField? tags m strName "AVal" "av_len" = some (.int .i32 nlen) ∧
    ((o1.toInt + 2 + nlen.toInt + 2 ≤ o2.toInt ∧
      let mid := o1.toInt + 2 + nlen.toInt
      r = .ptr b (Int64.ofInt (mid + 2)) ∧
      BeBytes m' output 2 (nlen.toInt.toNat % 65536) ∧
      (∃ bns ons rawN, readField? tags m strName "AVal" "av_val" = some (.ptr bns ons) ∧
        m.readBytes bns ons nlen.toInt.toNat = some rawN ∧
        m'.readBytes b (Int64.ofInt (o1.toInt + 2)) nlen.toInt.toNat = some rawN) ∧
      m'.readBytes b (Int64.ofInt mid) 2 = some [.byte 1, .byte (if bVal == 0 then 0 else 1)]) ∨
     (o2.toInt < o1.toInt + 2 + nlen.toInt + 2 ∧ r = .null))

c_spec_lib C99.Spec
c_spec_pred amf_rd1 [m] := Rtmpdump.Amf.AmfRd1
c_spec_pred amf_rd2 [m] := Rtmpdump.Amf.AmfRd2
c_spec_pred amf_rd3 [m] := Rtmpdump.Amf.AmfRd3
c_spec_pred amf_rd4 [m] := Rtmpdump.Amf.AmfRd4
c_spec_pred amf_rd8 [m] := Rtmpdump.Amf.AmfRd8
c_spec_pred amf_dec16_post [m'] := Rtmpdump.Amf.AmfDec16Post
c_spec_pred amf_dec24_post [m'] := Rtmpdump.Amf.AmfDec24Post
c_spec_pred amf_dec32_post [m'] := Rtmpdump.Amf.AmfDec32Post
c_spec_pred amf_dec_num_post [m'] := Rtmpdump.Amf.AmfDecNumPost
c_spec_pred amf_dec_bool_post [m'] := Rtmpdump.Amf.AmfDecBoolPost
c_spec_pred amf_dec_str_pre [tags, owned, m] := Rtmpdump.Amf.AmfDecStrPre
c_spec_pred amf_dec_str_post [tags, m, m'] := Rtmpdump.Amf.AmfDecStrPost
c_spec_pred amf_dec_long_str_pre [tags, owned, m] := Rtmpdump.Amf.AmfDecLongStrPre
c_spec_pred amf_dec_long_str_post [tags, m, m'] := Rtmpdump.Amf.AmfDecLongStrPost
c_spec_pred amf_out_buf [owned, m] := Rtmpdump.Amf.AmfOutBuf
c_spec_pred amf_enc16_post [m'] := Rtmpdump.Amf.AmfEnc16Post
c_spec_pred amf_enc24_post [m'] := Rtmpdump.Amf.AmfEnc24Post
c_spec_pred amf_enc32_post [m'] := Rtmpdump.Amf.AmfEnc32Post
c_spec_pred amf_enc_bool_post [m'] := Rtmpdump.Amf.AmfEncBoolPost
c_spec_pred amf_enc_num_pre [owned, m] := Rtmpdump.Amf.AmfEncNumPre
c_spec_pred amf_enc_num_post [m'] := Rtmpdump.Amf.AmfEncNumPost
c_spec_pred amf_prop_type_pre [tags, m] := Rtmpdump.Amf.AmfPropTypePre
c_spec_pred amf_prop_get_type_post [tags, m'] := Rtmpdump.Amf.AmfPropGetTypePost
c_spec_pred amf_prop_is_valid_post [tags, m'] := Rtmpdump.Amf.AmfPropIsValidPost
c_spec_pred amf_prop_num_pre [tags, m] := Rtmpdump.Amf.AmfPropNumberPre
c_spec_pred amf_prop_get_num_post [tags, m'] := Rtmpdump.Amf.AmfPropGetNumberPost
c_spec_pred amf_prop_get_bool_post [tags, m'] := Rtmpdump.Amf.AmfPropGetBooleanPost
c_spec_pred amf_prop_get_name_pre [tags, owned, m] := Rtmpdump.Amf.AmfPropGetNamePre
c_spec_pred amf_prop_get_name_post [m, m'] := Rtmpdump.Amf.AmfPropGetNamePost
c_spec_pred amf_prop_set_name_pre [tags, owned, m] := Rtmpdump.Amf.AmfPropSetNamePre
c_spec_pred amf_prop_set_name_post [m, m'] := Rtmpdump.Amf.AmfPropSetNamePost
c_spec_pred amf_prop_get_str_pre [tags, owned, m] := Rtmpdump.Amf.AmfPropGetStringPre
c_spec_pred amf_prop_get_str_post [tags, m, m'] := Rtmpdump.Amf.AmfPropGetStringPost
c_spec_pred amf_prop_get_obj_pre [tags, owned, m] := Rtmpdump.Amf.AmfPropGetObjectPre
c_spec_pred amf_prop_get_obj_post [tags, m, m'] := Rtmpdump.Amf.AmfPropGetObjectPost
c_spec_pred amf_count_prop_pre [tags, m] := Rtmpdump.Amf.AmfCountPropPre
c_spec_pred amf_count_prop_post [tags, m'] := Rtmpdump.Amf.AmfCountPropPost
c_spec_pred amf3cd_get_prop_pre [tags, m] := Rtmpdump.Amf.Amf3CDGetPropPre
c_spec_pred amf3cd_get_prop_post [tags, m'] := Rtmpdump.Amf.Amf3CDGetPropPost
c_spec_pred amf_enc_str_pre [tags, owned, m] := Rtmpdump.Amf.AmfEncStrPre
c_spec_pred amf_enc_str_post [tags, m, m'] := Rtmpdump.Amf.AmfEncStrPost
c_spec_pred amf_enc_named_str_pre [tags, owned, m] := Rtmpdump.Amf.AmfEncNamedStrPre
c_spec_pred amf_enc_named_str_post [tags, m, m'] := Rtmpdump.Amf.AmfEncNamedStrPost
c_spec_pred amf_enc_named_num_pre [tags, owned, m] := Rtmpdump.Amf.AmfEncNamedNumPre
c_spec_pred amf_enc_named_num_post [tags, m, m'] := Rtmpdump.Amf.AmfEncNamedNumPost
c_spec_pred amf_enc_named_bool_pre [tags, owned, m] := Rtmpdump.Amf.AmfNamePrefixPre
c_spec_pred amf_enc_named_bool_post [tags, m, m'] := Rtmpdump.Amf.AmfEncNamedBoolPost

c_tu_begin amfTU "librtmp/amf.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_typedef short __int16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef __int16_t int16_t;

c_typedef __int32_t int32_t;

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_typedef __uint32_t uint32_t;

c_typedef enum { AMF_NUMBER = 0, AMF_BOOLEAN, AMF_STRING, AMF_OBJECT, AMF_MOVIECLIP, AMF_NULL, AMF_UNDEFINED, AMF_REFERENCE, AMF_ECMA_ARRAY, AMF_OBJECT_END, AMF_STRICT_ARRAY, AMF_DATE, AMF_LONG_STRING, AMF_UNSUPPORTED, AMF_RECORDSET, AMF_XML_DOC, AMF_TYPED_OBJECT, AMF_AVMPLUS, AMF_INVALID = 255 } AMFDataType;

c_typedef enum { AMF3_UNDEFINED = 0, AMF3_NULL, AMF3_FALSE, AMF3_TRUE, AMF3_INTEGER, AMF3_DOUBLE, AMF3_STRING, AMF3_XML_DOC, AMF3_DATE, AMF3_ARRAY, AMF3_OBJECT, AMF3_XML, AMF3_BYTE_ARRAY } AMF3DataType;

c_struct AVal {
  char * av_val;
  int av_len;
};

c_typedef struct AVal AVal;

c_fwd struct AMFObjectProperty;

c_struct AMFObject {
  int o_num;
  struct AMFObjectProperty * o_props;
};

c_typedef struct AMFObject AMFObject;

c_struct AMFObjectProperty {
  AVal p_name;
  AMFDataType p_type;
  union {
    double p_number;
    AVal p_aval;
    AMFObject p_object;
  } p_vu;
  int16_t p_UTCoffset;
};

c_typedef struct AMFObjectProperty AMFObjectProperty;

c_proto char * AMF_EncodeString(char * output, char * outend, const AVal * str);

c_proto char * AMF_EncodeNumber(char * output, char * outend, double dVal);

c_proto char * AMF_EncodeInt16(char * output, char * outend, short nVal);

c_proto char * AMF_EncodeInt24(char * output, char * outend, int nVal);

c_proto char * AMF_EncodeInt32(char * output, char * outend, int nVal);

c_proto char * AMF_EncodeBoolean(char * output, char * outend, int bVal);

c_proto char * AMF_EncodeNamedString(char * output, char * outend, const AVal * name, const AVal * value);

c_proto char * AMF_EncodeNamedNumber(char * output, char * outend, const AVal * name, double dVal);

c_proto char * AMF_EncodeNamedBoolean(char * output, char * outend, const AVal * name, int bVal);

c_proto unsigned short AMF_DecodeInt16(const char * data);

c_proto unsigned int AMF_DecodeInt24(const char * data);

c_proto unsigned int AMF_DecodeInt32(const char * data);

c_proto void AMF_DecodeString(const char * data, AVal * str);

c_proto void AMF_DecodeLongString(const char * data, AVal * str);

c_proto int AMF_DecodeBoolean(const char * data);

c_proto double AMF_DecodeNumber(const char * data);

c_proto char * AMF_Encode(AMFObject * obj, char * pBuffer, char * pBufEnd);

c_proto char * AMF_EncodeEcmaArray(AMFObject * obj, char * pBuffer, char * pBufEnd);

c_proto char * AMF_EncodeArray(AMFObject * obj, char * pBuffer, char * pBufEnd);

c_proto int AMF_Decode(AMFObject * obj, const char * pBuffer, int nSize, int bDecodeName);

c_proto int AMF_DecodeArray(AMFObject * obj, const char * pBuffer, int nSize, int nArrayLen, int bDecodeName);

c_proto int AMF3_Decode(AMFObject * obj, const char * pBuffer, int nSize, int bDecodeName);

c_proto void AMF_Dump(AMFObject * obj);

c_proto void AMF_Reset(AMFObject * obj);

c_proto void AMF_AddProp(AMFObject * obj, const AMFObjectProperty * prop);

c_proto int AMF_CountProp(AMFObject * obj);

c_proto AMFObjectProperty * AMF_GetProp(AMFObject * obj, const AVal * name, int nIndex);

c_proto AMFDataType AMFProp_GetType(AMFObjectProperty * prop);

c_proto void AMFProp_GetName(AMFObjectProperty * prop, AVal * name);

c_proto void AMFProp_SetName(AMFObjectProperty * prop, AVal * name);

c_proto double AMFProp_GetNumber(AMFObjectProperty * prop);

c_proto int AMFProp_GetBoolean(AMFObjectProperty * prop);

c_proto void AMFProp_GetString(AMFObjectProperty * prop, AVal * str);

c_proto void AMFProp_GetObject(AMFObjectProperty * prop, AMFObject * obj);

c_proto int AMFProp_IsValid(AMFObjectProperty * prop);

c_proto char * AMFProp_Encode(AMFObjectProperty * prop, char * pBuffer, char * pBufEnd);

c_proto int AMF3Prop_Decode(AMFObjectProperty * prop, const char * pBuffer, int nSize, int bDecodeName);

c_proto int AMFProp_Decode(AMFObjectProperty * prop, const char * pBuffer, int nSize, int bDecodeName);

c_proto void AMFProp_Dump(AMFObjectProperty * prop);

c_proto void AMFProp_Reset(AMFObjectProperty * prop);

c_struct AMF3ClassDef {
  AVal cd_name;
  char cd_externalizable;
  char cd_dynamic;
  int cd_num;
  AVal * cd_props;
};

c_typedef struct AMF3ClassDef AMF3ClassDef;

c_proto void AMF3CD_AddProp(AMF3ClassDef * cd, AVal * prop);

c_proto AVal * AMF3CD_GetProp(AMF3ClassDef * cd, int idx);

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_enum {
  RTMP_LOGCRIT = 0,
  RTMP_LOGERROR,
  RTMP_LOGWARNING,
  RTMP_LOGINFO,
  RTMP_LOGDEBUG,
  RTMP_LOGDEBUG2,
  RTMP_LOGALL
};

c_proto void RTMP_Log(int level, const char * format, ...);

c_global static const AMFObjectProperty AMFProp_Invalid = { { 0, 0 }, AMF_INVALID, { 0 }, 0 };

c_global static const AMFObject AMFObj_Invalid = { 0, 0 };

c_global static const AVal AV_empty = { 0, 0 };

c_fn unsigned short AMF_DecodeInt16(const char * data)
  requires amf_rd2(data);
  ensures amf_dec16_post(data, ret);
{
  unsigned char * c = (unsigned char *)data;
  unsigned short val;
  val = (c[0] << 8) | c[1];
  return val;
}

c_fn unsigned int AMF_DecodeInt24(const char * data)
  requires amf_rd3(data);
  ensures amf_dec24_post(data, ret);
{
  unsigned char * c = (unsigned char *)data;
  unsigned int val;
  val = (c[0] << 16) | (c[1] << 8) | c[2];
  return val;
}

c_fn unsigned int AMF_DecodeInt32(const char * data)
  requires amf_rd4(data);
  ensures amf_dec32_post(data, ret);
{
  unsigned char * c = (unsigned char *)data;
  unsigned int val;
  val = ((unsigned int)c[0] << 24) | ((unsigned int)c[1] << 16) | ((unsigned int)c[2] << 8) | c[3];
  return val;
}

c_fn void AMF_DecodeString(const char * data, AVal * bv)
  requires amf_dec_str_pre(data, bv);
  modifies bv;
  ensures amf_dec_str_post(data, bv);
{
  bv->av_len = AMF_DecodeInt16(data);
  bv->av_val = (bv->av_len > 0) ? (char *)data + 2 : ((void *)0);
}

c_fn void AMF_DecodeLongString(const char * data, AVal * bv)
  requires amf_dec_long_str_pre(data, bv);
  modifies bv;
  ensures amf_dec_long_str_post(data, bv);
{
  bv->av_len = AMF_DecodeInt32(data);
  bv->av_val = (bv->av_len > 0) ? (char *)data + 4 : ((void *)0);
}

c_fn double AMF_DecodeNumber(const char * data)
  requires amf_rd8(data);
  ensures amf_dec_num_post(data, ret);
{
  double dVal;
  unsigned char * ci;
  unsigned char * co;
  ci = (unsigned char *)data;
  co = (unsigned char *)&dVal;
  co[0] = ci[7];
  co[1] = ci[6];
  co[2] = ci[5];
  co[3] = ci[4];
  co[4] = ci[3];
  co[5] = ci[2];
  co[6] = ci[1];
  co[7] = ci[0];
  return dVal;
}

c_fn int AMF_DecodeBoolean(const char * data)
  requires amf_rd1(data);
  ensures amf_dec_bool_post(data, ret);
{
  return *data != 0;
}

c_fn char * AMF_EncodeInt16(char * output, char * outend, short nVal)
  requires amf_out_buf(output, outend);
  modifies output;
  ensures amf_enc16_post(output, outend, nVal, ret);
{
  if (!output || !outend || output > outend || outend - output < 2)
    return ((void *)0);
  output[1] = nVal & 255;
  output[0] = nVal >> 8;
  return output + 2;
}

c_fn char * AMF_EncodeInt24(char * output, char * outend, int nVal)
  requires amf_out_buf(output, outend);
  modifies output;
  ensures amf_enc24_post(output, outend, nVal, ret);
{
  if (!output || !outend || output > outend || outend - output < 3)
    return ((void *)0);
  output[2] = nVal & 255;
  output[1] = nVal >> 8;
  output[0] = nVal >> 16;
  return output + 3;
}

c_fn char * AMF_EncodeInt32(char * output, char * outend, int nVal)
  requires amf_out_buf(output, outend);
  modifies output;
  ensures amf_enc32_post(output, outend, nVal, ret);
{
  if (!output || !outend || output > outend || outend - output < 4)
    return ((void *)0);
  output[3] = nVal & 255;
  output[2] = nVal >> 8;
  output[1] = nVal >> 16;
  output[0] = nVal >> 24;
  return output + 4;
}

c_fn char * AMF_EncodeString(char * output, char * outend, const AVal * bv)
  requires amf_enc_str_pre(output, outend, bv);
  modifies output;
  ensures amf_enc_str_post(output, outend, bv, ret);
{
  if ((bv->av_len < 65536 && output + 1 + 2 + bv->av_len > outend) || output + 1 + 4 + bv->av_len > outend)
    return ((void *)0);
  if (bv->av_len < 65536) {
    *output++ = AMF_STRING;
    output = AMF_EncodeInt16(output, outend, bv->av_len);
  } else {
    *output++ = AMF_LONG_STRING;
    output = AMF_EncodeInt32(output, outend, bv->av_len);
  }
  memcpy(output, bv->av_val, bv->av_len);
  output += bv->av_len;
  return output;
}

c_fn char * AMF_EncodeNumber(char * output, char * outend, double dVal)
  requires amf_enc_num_pre(output, outend, dVal);
  modifies output;
  ensures amf_enc_num_post(output, outend, dVal, ret);
{
  if (!output || !outend || output > outend || outend - output < 1 + 8)
    return ((void *)0);
  *output++ = AMF_NUMBER;
  {
    unsigned char * ci;
    unsigned char * co;
    ci = (unsigned char *)&dVal;
    co = (unsigned char *)output;
    co[0] = ci[7];
    co[1] = ci[6];
    co[2] = ci[5];
    co[3] = ci[4];
    co[4] = ci[3];
    co[5] = ci[2];
    co[6] = ci[1];
    co[7] = ci[0];
  }
  return output + 8;
}

c_fn char * AMF_EncodeBoolean(char * output, char * outend, int bVal)
  requires amf_out_buf(output, outend);
  modifies output;
  ensures amf_enc_bool_post(output, outend, bVal, ret);
{
  if (!output || !outend || output > outend || outend - output < 2)
    return ((void *)0);
  *output++ = AMF_BOOLEAN;
  *output++ = bVal ? 1 : 0;
  return output;
}

c_fn char * AMF_EncodeNamedString(char * output, char * outend, const AVal * strName, const AVal * strValue)
  requires amf_enc_named_str_pre(output, outend, strName, strValue);
  modifies output;
  ensures amf_enc_named_str_post(output, outend, strName, strValue, ret);
{
  if (output + 2 + strName->av_len > outend)
    return ((void *)0);
  output = AMF_EncodeInt16(output, outend, strName->av_len);
  memcpy(output, strName->av_val, strName->av_len);
  output += strName->av_len;
  return AMF_EncodeString(output, outend, strValue);
}

c_fn char * AMF_EncodeNamedNumber(char * output, char * outend, const AVal * strName, double dVal)
  requires amf_enc_named_num_pre(output, outend, strName, dVal);
  modifies output;
  ensures amf_enc_named_num_post(output, outend, strName, dVal, ret);
{
  if (output + 2 + strName->av_len > outend)
    return ((void *)0);
  output = AMF_EncodeInt16(output, outend, strName->av_len);
  memcpy(output, strName->av_val, strName->av_len);
  output += strName->av_len;
  return AMF_EncodeNumber(output, outend, dVal);
}

c_fn char * AMF_EncodeNamedBoolean(char * output, char * outend, const AVal * strName, int bVal)
  requires amf_enc_named_bool_pre(output, outend, strName);
  modifies output;
  ensures amf_enc_named_bool_post(output, outend, strName, bVal, ret);
{
  if (output + 2 + strName->av_len > outend)
    return ((void *)0);
  output = AMF_EncodeInt16(output, outend, strName->av_len);
  memcpy(output, strName->av_val, strName->av_len);
  output += strName->av_len;
  return AMF_EncodeBoolean(output, outend, bVal);
}

c_fn void AMFProp_GetName(AMFObjectProperty * prop, AVal * name)
  requires amf_prop_get_name_pre(prop, name);
  modifies name;
  ensures amf_prop_get_name_post(prop, name);
{
  *name = prop->p_name;
}

c_fn void AMFProp_SetName(AMFObjectProperty * prop, AVal * name)
  requires amf_prop_set_name_pre(prop, name);
  modifies prop;
  ensures amf_prop_set_name_post(prop, name);
{
  prop->p_name = *name;
}

c_fn AMFDataType AMFProp_GetType(AMFObjectProperty * prop)
  requires amf_prop_type_pre(prop);
  ensures amf_prop_get_type_post(prop, ret);
{
  return prop->p_type;
}

c_fn double AMFProp_GetNumber(AMFObjectProperty * prop)
  requires amf_prop_num_pre(prop);
  ensures amf_prop_get_num_post(prop, ret);
{
  return prop->p_vu.p_number;
}

c_fn int AMFProp_GetBoolean(AMFObjectProperty * prop)
  requires amf_prop_num_pre(prop);
  ensures amf_prop_get_bool_post(prop, ret);
{
  return prop->p_vu.p_number != 0;
}

c_fn void AMFProp_GetString(AMFObjectProperty * prop, AVal * str)
  requires amf_prop_get_str_pre(prop, str);
  modifies str;
  ensures amf_prop_get_str_post(prop, str);
{
  if (prop->p_type == AMF_STRING)
    *str = prop->p_vu.p_aval;
  else
    *str = AV_empty;
}

c_fn void AMFProp_GetObject(AMFObjectProperty * prop, AMFObject * obj)
  requires amf_prop_get_obj_pre(prop, obj);
  modifies obj;
  ensures amf_prop_get_obj_post(prop, obj);
{
  if (prop->p_type == AMF_OBJECT)
    *obj = prop->p_vu.p_object;
  else
    *obj = AMFObj_Invalid;
}

c_fn int AMFProp_IsValid(AMFObjectProperty * prop)
  requires amf_prop_type_pre(prop);
  ensures amf_prop_is_valid_post(prop, ret);
{
  return prop->p_type != AMF_INVALID;
}

c_fn char * AMFProp_Encode(AMFObjectProperty * prop, char * pBuffer, char * pBufEnd) {
  if (prop->p_type == AMF_INVALID)
    return ((void *)0);
  if (prop->p_type != AMF_NULL && pBuffer + prop->p_name.av_len + 2 + 1 >= pBufEnd)
    return ((void *)0);
  if (prop->p_type != AMF_NULL && prop->p_name.av_len) {
    *pBuffer++ = prop->p_name.av_len >> 8;
    *pBuffer++ = prop->p_name.av_len & 255;
    memcpy(pBuffer, prop->p_name.av_val, prop->p_name.av_len);
    pBuffer += prop->p_name.av_len;
  }
  switch (prop->p_type) {
  case AMF_NUMBER:
    pBuffer = AMF_EncodeNumber(pBuffer, pBufEnd, prop->p_vu.p_number);
  break;
  case AMF_BOOLEAN:
    pBuffer = AMF_EncodeBoolean(pBuffer, pBufEnd, prop->p_vu.p_number != 0);
  break;
  case AMF_STRING:
    pBuffer = AMF_EncodeString(pBuffer, pBufEnd, &prop->p_vu.p_aval);
  break;
  case AMF_NULL:
    if (pBuffer + 1 >= pBufEnd)
      return ((void *)0);
  *pBuffer++ = AMF_NULL;
  break;
  case AMF_OBJECT:
    pBuffer = AMF_Encode(&prop->p_vu.p_object, pBuffer, pBufEnd);
  break;
  case AMF_ECMA_ARRAY:
    pBuffer = AMF_EncodeEcmaArray(&prop->p_vu.p_object, pBuffer, pBufEnd);
  break;
  case AMF_STRICT_ARRAY:
    pBuffer = AMF_EncodeArray(&prop->p_vu.p_object, pBuffer, pBufEnd);
  break;
  default:
    RTMP_Log(RTMP_LOGERROR, "%s, invalid type. %d", __FUNCTION__, prop->p_type);
  pBuffer = ((void *)0);
  }
  ;
  return pBuffer;
}

c_fn int AMF3ReadInteger(const char * data, int32_t * valp) {
  int i = 0;
  int32_t val = 0;
  while (i <= 2) {
    if (data[i] & 128) {
      val <<= 7;
      val |= (data[i] & 127);
      i++;
    } else {
      break;
    }
  }
  if (i > 2) {
    val <<= 8;
    val |= data[3];
    if (val > 268435455)
      val -= (1 << 29);
  } else {
    val <<= 7;
    val |= data[i];
  }
  *valp = val;
  return i > 2 ? 4 : i + 1;
}

c_fn int AMF3ReadString(const char * data, AVal * str) {
  int32_t ref = 0;
  int len;
  ((void)(sizeof(((str != 0) ? 1 : 0))), __c_stmt_expr({ if (str != 0) { } else __assert_fail("str != 0", __FILE__, 471, __PRETTY_FUNCTION__); }));
  len = AMF3ReadInteger(data, &ref);
  data += len;
  if ((ref & 1) == 0) {
    uint32_t refIndex = (ref >> 1);
    RTMP_Log(RTMP_LOGDEBUG, "%s, string reference, index: %d, not supported, ignoring!", __FUNCTION__, refIndex);
    str->av_val = ((void *)0);
    str->av_len = 0;
    return len;
  } else {
    uint32_t nSize = (ref >> 1);
    str->av_val = (char *)data;
    str->av_len = nSize;
    return len + nSize;
  }
  return len;
}

c_fn static int AMF3ReadInteger_n(const char * data, int nSize, int32_t * valp) {
  int i = 0;
  int32_t val = 0;
  if (nSize <= 0)
    return -1;
  while (i <= 2) {
    if (i >= nSize)
      return -1;
    if (data[i] & 128) {
      val <<= 7;
      val |= (data[i] & 127);
      i++;
    } else
      break;
  }
  if (i > 2) {
    if (nSize < 4)
      return -1;
    val <<= 8;
    val |= (unsigned char)data[3];
    if (val > 268435455)
      val -= (1 << 29);
  } else {
    val <<= 7;
    val |= (unsigned char)data[i];
  }
  *valp = val;
  return i > 2 ? 4 : i + 1;
}

c_fn static int AMF3ReadString_n(const char * data, int nSize, AVal * str) {
  int32_t ref = 0;
  int len;
  len = AMF3ReadInteger_n(data, nSize, &ref);
  if (len < 0)
    return -1;
  data += len;
  nSize -= len;
  if ((ref & 1) == 0) {
    uint32_t refIndex = (uint32_t)ref >> 1;
    RTMP_Log(RTMP_LOGDEBUG, "%s, string reference, index: %u, not supported, ignoring!", __FUNCTION__, refIndex);
    str->av_val = ((void *)0);
    str->av_len = 0;
    return len;
  } else {
    uint32_t strLen = (uint32_t)ref >> 1;
    if (strLen > (uint32_t)nSize || strLen > (uint32_t)(2147483647 - len))
      return -1;
    str->av_val = (char *)data;
    str->av_len = (int)strLen;
    return len + (int)strLen;
  }
}

c_fn int AMF3Prop_Decode(AMFObjectProperty * prop, const char * pBuffer, int nSize, int bDecodeName) {
  int nOriginalSize = nSize;
  AMF3DataType type;
  prop->p_name.av_len = 0;
  prop->p_name.av_val = ((void *)0);
  prop->p_type = AMF_INVALID;
  if (nSize <= 0 || !pBuffer) {
    RTMP_Log(RTMP_LOGDEBUG, "empty buffer/no buffer pointer!");
    return -1;
  }
  if (bDecodeName) {
    AVal name;
    int nRes = AMF3ReadString_n(pBuffer, nSize, &name);
    if (nRes < 0)
      return -1;
    if (name.av_len <= 0)
      return nRes;
    nSize -= nRes;
    if (nSize <= 0)
      return -1;
    prop->p_name = name;
    pBuffer += nRes;
  }
  type = *pBuffer++;
  nSize.-;
  switch (type) {
  case AMF3_UNDEFINED:
  case AMF3_NULL:
    prop->p_type = AMF_NULL;
  break;
  case AMF3_FALSE:
    prop->p_type = AMF_BOOLEAN;
  prop->p_vu.p_number = __c_flt "0.0";
  break;
  case AMF3_TRUE:
    prop->p_type = AMF_BOOLEAN;
  prop->p_vu.p_number = __c_flt "1.0";
  break;
  case AMF3_INTEGER:
    {
      int32_t res = 0;
      int len = AMF3ReadInteger_n(pBuffer, nSize, &res);
      if (len < 0)
        return -1;
      prop->p_vu.p_number = (double)res;
      prop->p_type = AMF_NUMBER;
      nSize -= len;
      break;
    }
  case AMF3_DOUBLE:
    if (nSize < 8)
      return -1;
  prop->p_vu.p_number = AMF_DecodeNumber(pBuffer);
  prop->p_type = AMF_NUMBER;
  nSize -= 8;
  break;
  case AMF3_STRING:
  case AMF3_XML_DOC:
  case AMF3_XML:
    {
      int len = AMF3ReadString_n(pBuffer, nSize, &prop->p_vu.p_aval);
      if (len < 0)
        return -1;
      prop->p_type = AMF_STRING;
      nSize -= len;
      break;
    }
  case AMF3_DATE:
    {
      int32_t res = 0;
      int len = AMF3ReadInteger_n(pBuffer, nSize, &res);
      if (len < 0)
        return -1;
      nSize -= len;
      pBuffer += len;
      if ((res & 1) == 0) {
        uint32_t nIndex = (res >> 1);
        RTMP_Log(RTMP_LOGDEBUG, "AMF3_DATE reference: %d, not supported!", nIndex);
      } else {
        if (nSize < 8)
          return -1;
        prop->p_vu.p_number = AMF_DecodeNumber(pBuffer);
        nSize -= 8;
        prop->p_type = AMF_NUMBER;
      }
      break;
    }
  case AMF3_OBJECT:
    {
      int nRes = AMF3_Decode(&prop->p_vu.p_object, pBuffer, nSize, 1);
      if (nRes == -1)
        return -1;
      nSize -= nRes;
      prop->p_type = AMF_OBJECT;
      break;
    }
  case AMF3_ARRAY:
  case AMF3_BYTE_ARRAY:
  default:
    RTMP_Log(RTMP_LOGDEBUG, "%s - AMF3 unknown/unsupported datatype 0x%02x, @%p", __FUNCTION__, (unsigned char)type, pBuffer - 1);
  return -1;
  }
  if (nSize < 0)
    return -1;
  return nOriginalSize - nSize;
}

c_fn int AMFProp_Decode(AMFObjectProperty * prop, const char * pBuffer, int nSize, int bDecodeName) {
  int nOriginalSize = nSize;
  int nRes;
  prop->p_name.av_len = 0;
  prop->p_name.av_val = ((void *)0);
  prop->p_type = AMF_INVALID;
  if (nSize <= 0 || !pBuffer) {
    RTMP_Log(RTMP_LOGDEBUG, "%s: Empty buffer/no buffer pointer!", __FUNCTION__);
    return -1;
  }
  if (bDecodeName && nSize < 4) {
    RTMP_Log(RTMP_LOGDEBUG, "%s: Not enough data for decoding with name, less than 4 bytes!", __FUNCTION__);
    return -1;
  }
  if (bDecodeName) {
    unsigned short nNameSize = AMF_DecodeInt16(pBuffer);
    if (nNameSize > nSize - 2) {
      RTMP_Log(RTMP_LOGDEBUG, "%s: Name size out of range: namesize (%d) > len (%d) - 2", __FUNCTION__, nNameSize, nSize);
      return -1;
    }
    AMF_DecodeString(pBuffer, &prop->p_name);
    nSize -= 2 + nNameSize;
    pBuffer += 2 + nNameSize;
  }
  if (nSize <= 0) {
    return -1;
  }
  nSize.-;
  prop->p_type = *pBuffer++;
  switch (prop->p_type) {
  case AMF_NUMBER:
    if (nSize < 8)
      return -1;
  prop->p_vu.p_number = AMF_DecodeNumber(pBuffer);
  nSize -= 8;
  break;
  case AMF_BOOLEAN:
    if (nSize < 1)
      return -1;
  prop->p_vu.p_number = (double)AMF_DecodeBoolean(pBuffer);
  nSize.-;
  break;
  case AMF_STRING:
    {
      unsigned short nStringSize;
      if (nSize < 2)
        return -1;
      nStringSize = AMF_DecodeInt16(pBuffer);
      if (nSize < (long)nStringSize + 2)
        return -1;
      AMF_DecodeString(pBuffer, &prop->p_vu.p_aval);
      nSize -= (2 + nStringSize);
      break;
    }
  case AMF_OBJECT:
    {
      int nRes = AMF_Decode(&prop->p_vu.p_object, pBuffer, nSize, 1);
      if (nRes == -1)
        return -1;
      nSize -= nRes;
      break;
    }
  case AMF_MOVIECLIP:
    {
      RTMP_Log(RTMP_LOGERROR, "AMF_MOVIECLIP reserved!");
      return -1;
      break;
    }
  case AMF_NULL:
  case AMF_UNDEFINED:
  case AMF_UNSUPPORTED:
    prop->p_type = AMF_NULL;
  break;
  case AMF_REFERENCE:
    {
      RTMP_Log(RTMP_LOGERROR, "AMF_REFERENCE not supported!");
      return -1;
      break;
    }
  case AMF_ECMA_ARRAY:
    {
      if (nSize < 4)
        return -1;
      nSize -= 4;
      nRes = AMF_Decode(&prop->p_vu.p_object, pBuffer + 4, nSize, 1);
      if (nRes == -1)
        return -1;
      nSize -= nRes;
      break;
    }
  case AMF_OBJECT_END:
    {
      return -1;
      break;
    }
  case AMF_STRICT_ARRAY:
    {
      unsigned int nArrayLen;
      if (nSize < 4)
        return -1;
      nArrayLen = AMF_DecodeInt32(pBuffer);
      if (nArrayLen > (unsigned int)2147483647)
        return -1;
      nSize -= 4;
      nRes = AMF_DecodeArray(&prop->p_vu.p_object, pBuffer + 4, nSize, (int)nArrayLen, 0);
      if (nRes == -1)
        return -1;
      nSize -= nRes;
      break;
    }
  case AMF_DATE:
    {
      RTMP_Log(RTMP_LOGDEBUG, "AMF_DATE");
      if (nSize < 10)
        return -1;
      prop->p_vu.p_number = AMF_DecodeNumber(pBuffer);
      prop->p_UTCoffset = AMF_DecodeInt16(pBuffer + 8);
      nSize -= 10;
      break;
    }
  case AMF_LONG_STRING:
  case AMF_XML_DOC:
    {
      unsigned int nStringSize;
      if (nSize < 4)
        return -1;
      nStringSize = AMF_DecodeInt32(pBuffer);
      if (nSize < (long)nStringSize + 4)
        return -1;
      AMF_DecodeLongString(pBuffer, &prop->p_vu.p_aval);
      nSize -= (4 + nStringSize);
      if (prop->p_type == AMF_LONG_STRING)
        prop->p_type = AMF_STRING;
      break;
    }
  case AMF_RECORDSET:
    {
      RTMP_Log(RTMP_LOGERROR, "AMF_RECORDSET reserved!");
      return -1;
      break;
    }
  case AMF_TYPED_OBJECT:
    {
      RTMP_Log(RTMP_LOGERROR, "AMF_TYPED_OBJECT not supported!");
      return -1;
      break;
    }
  case AMF_AVMPLUS:
    {
      int nRes = AMF3_Decode(&prop->p_vu.p_object, pBuffer, nSize, 1);
      if (nRes == -1)
        return -1;
      nSize -= nRes;
      prop->p_type = AMF_OBJECT;
      break;
    }
  default:
    RTMP_Log(RTMP_LOGDEBUG, "%s - unknown datatype 0x%02x, @%p", __FUNCTION__, prop->p_type, pBuffer - 1);
  return -1;
  }
  return nOriginalSize - nSize;
}

c_fn void AMFProp_Dump(AMFObjectProperty * prop) {
  char strRes[256];
  char str[256];
  AVal name;
  if (prop->p_type == AMF_INVALID) {
    RTMP_Log(RTMP_LOGDEBUG, "Property: INVALID");
    return;
  }
  if (prop->p_type == AMF_NULL) {
    RTMP_Log(RTMP_LOGDEBUG, "Property: NULL");
    return;
  }
  if (prop->p_name.av_len) {
    name = prop->p_name;
  } else {
    name.av_val = "no-name.";
    name.av_len = (sizeof(("no-name."))) - 1;
  }
  if (name.av_len > 18)
    name.av_len = 18;
  snprintf(strRes, 255, "Name: %18.*s, ", name.av_len, name.av_val);
  if (prop->p_type == AMF_OBJECT) {
    RTMP_Log(RTMP_LOGDEBUG, "Property: <%sOBJECT>", strRes);
    AMF_Dump(&prop->p_vu.p_object);
    return;
  } else
    if (prop->p_type == AMF_ECMA_ARRAY) {
      RTMP_Log(RTMP_LOGDEBUG, "Property: <%sECMA_ARRAY>", strRes);
      AMF_Dump(&prop->p_vu.p_object);
      return;
    } else
      if (prop->p_type == AMF_STRICT_ARRAY) {
        RTMP_Log(RTMP_LOGDEBUG, "Property: <%sSTRICT_ARRAY>", strRes);
        AMF_Dump(&prop->p_vu.p_object);
        return;
      }
  switch (prop->p_type) {
  case AMF_NUMBER:
    snprintf(str, 255, "NUMBER:\x09%.2f", prop->p_vu.p_number);
  break;
  case AMF_BOOLEAN:
    snprintf(str, 255, "BOOLEAN:\x09%s", prop->p_vu.p_number != __c_flt "0.0" ? "TRUE" : "FALSE");
  break;
  case AMF_STRING:
    snprintf(str, 255, "STRING:\x09%.*s", prop->p_vu.p_aval.av_len, prop->p_vu.p_aval.av_val);
  break;
  case AMF_DATE:
    snprintf(str, 255, "DATE:\x09timestamp: %.2f, UTC offset: %d", prop->p_vu.p_number, prop->p_UTCoffset);
  break;
  default:
    snprintf(str, 255, "INVALID TYPE 0x%02x", (unsigned char)prop->p_type);
  }
  RTMP_Log(RTMP_LOGDEBUG, "Property: <%s%s>", strRes, str);
}

c_fn void AMFProp_Reset(AMFObjectProperty * prop) {
  if (prop->p_type == AMF_OBJECT || prop->p_type == AMF_ECMA_ARRAY || prop->p_type == AMF_STRICT_ARRAY)
    AMF_Reset(&prop->p_vu.p_object);
  else {
    prop->p_vu.p_aval.av_len = 0;
    prop->p_vu.p_aval.av_val = ((void *)0);
  }
  prop->p_type = AMF_INVALID;
}

c_fn char * AMF_Encode(AMFObject * obj, char * pBuffer, char * pBufEnd) {
  int i;
  if (pBuffer + 4 >= pBufEnd)
    return ((void *)0);
  *pBuffer++ = AMF_OBJECT;
  for (i = 0; i < obj->o_num; i++) {
    char * res = AMFProp_Encode(&obj->o_props[i], pBuffer, pBufEnd);
    if (res == ((void *)0)) {
      RTMP_Log(RTMP_LOGERROR, "AMF_Encode - failed to encode property in index %d", i);
      break;
    } else {
      pBuffer = res;
    }
  }
  if (pBuffer + 3 >= pBufEnd)
    return ((void *)0);
  pBuffer = AMF_EncodeInt24(pBuffer, pBufEnd, AMF_OBJECT_END);
  return pBuffer;
}

c_fn char * AMF_EncodeEcmaArray(AMFObject * obj, char * pBuffer, char * pBufEnd) {
  int i;
  if (pBuffer + 4 >= pBufEnd)
    return ((void *)0);
  *pBuffer++ = AMF_ECMA_ARRAY;
  pBuffer = AMF_EncodeInt32(pBuffer, pBufEnd, obj->o_num);
  for (i = 0; i < obj->o_num; i++) {
    char * res = AMFProp_Encode(&obj->o_props[i], pBuffer, pBufEnd);
    if (res == ((void *)0)) {
      RTMP_Log(RTMP_LOGERROR, "AMF_Encode - failed to encode property in index %d", i);
      break;
    } else {
      pBuffer = res;
    }
  }
  if (pBuffer + 3 >= pBufEnd)
    return ((void *)0);
  pBuffer = AMF_EncodeInt24(pBuffer, pBufEnd, AMF_OBJECT_END);
  return pBuffer;
}

c_fn char * AMF_EncodeArray(AMFObject * obj, char * pBuffer, char * pBufEnd) {
  int i;
  if (pBuffer + 4 >= pBufEnd)
    return ((void *)0);
  *pBuffer++ = AMF_STRICT_ARRAY;
  pBuffer = AMF_EncodeInt32(pBuffer, pBufEnd, obj->o_num);
  for (i = 0; i < obj->o_num; i++) {
    char * res = AMFProp_Encode(&obj->o_props[i], pBuffer, pBufEnd);
    if (res == ((void *)0)) {
      RTMP_Log(RTMP_LOGERROR, "AMF_Encode - failed to encode property in index %d", i);
      break;
    } else {
      pBuffer = res;
    }
  }
  return pBuffer;
}

c_fn int AMF_DecodeArray(AMFObject * obj, const char * pBuffer, int nSize, int nArrayLen, int bDecodeName) {
  int nOriginalSize = nSize;
  int bError = 0;
  obj->o_num = 0;
  obj->o_props = ((void *)0);
  while (nArrayLen > 0) {
    AMFObjectProperty prop;
    int nRes;
    nArrayLen.-;
    if (nSize <= 0) {
      bError = 1;
      break;
    }
    nRes = AMFProp_Decode(&prop, pBuffer, nSize, bDecodeName);
    if (nRes == -1) {
      bError = 1;
      break;
    } else {
      nSize -= nRes;
      pBuffer += nRes;
      AMF_AddProp(obj, &prop);
    }
  }
  if (bError) {
    AMF_Reset(obj);
    return -1;
  }
  return nOriginalSize - nSize;
}

c_fn int AMF3_Decode(AMFObject * obj, const char * pBuffer, int nSize, int bAMFData) {
  int nOriginalSize = nSize;
  int32_t ref;
  int len;
  obj->o_num = 0;
  obj->o_props = ((void *)0);
  if (nSize <= 0 || !pBuffer)
    return -1;
  if (bAMFData) {
    if (*pBuffer != AMF3_OBJECT)
      RTMP_Log(RTMP_LOGERROR, "AMF3 Object encapsulated in AMF stream does not start with AMF3_OBJECT!");
    pBuffer++;
    nSize.-;
  }
  ref = 0;
  len = AMF3ReadInteger_n(pBuffer, nSize, &ref);
  if (len < 0)
    return -1;
  pBuffer += len;
  nSize -= len;
  if ((ref & 1) == 0) {
    uint32_t objectIndex = (ref >> 1);
    RTMP_Log(RTMP_LOGDEBUG, "Object reference, index: %d", objectIndex);
  } else {
    int32_t classRef = (ref >> 1);
    AMF3ClassDef cd = { { 0, 0 }, 0, 0, 0, 0 };
    AMFObjectProperty prop;
    if ((classRef & 1) == 0) {
      uint32_t classIndex = (classRef >> 1);
      RTMP_Log(RTMP_LOGDEBUG, "Class reference: %d", classIndex);
    } else {
      int32_t classExtRef = (classRef >> 1);
      int i;
      int cdnum;
      cd.cd_externalizable = (classExtRef & 1) == 1;
      cd.cd_dynamic = ((classExtRef >> 1) & 1) == 1;
      cdnum = classExtRef >> 2;
      len = AMF3ReadString_n(pBuffer, nSize, &cd.cd_name);
      if (len < 0)
        goto invalid;
      nSize -= len;
      pBuffer += len;
      RTMP_Log(RTMP_LOGDEBUG, "Class name: %.*s, externalizable: %d, dynamic: %d, classMembers: %d", cd.cd_name.av_len, cd.cd_name.av_val ? cd.cd_name.av_val : "", cd.cd_externalizable, cd.cd_dynamic, cd.cd_num);
      for (i = 0; i < cdnum; i++) {
        AVal memberName;
        if (nSize <= 0)
          goto invalid;
        len = AMF3ReadString_n(pBuffer, nSize, &memberName);
        if (len < 0)
          goto invalid;
        RTMP_Log(RTMP_LOGDEBUG, "Member: %.*s", memberName.av_len, memberName.av_val ? memberName.av_val : "");
        AMF3CD_AddProp(&cd, &memberName);
        nSize -= len;
        pBuffer += len;
      }
    }
    if (cd.cd_externalizable) {
      int nRes;
      AVal name = { "DEFAULT_ATTRIBUTE", (sizeof(("DEFAULT_ATTRIBUTE"))) - 1 };
      RTMP_Log(RTMP_LOGDEBUG, "Externalizable, TODO check");
      nRes = AMF3Prop_Decode(&prop, pBuffer, nSize, 0);
      if (nRes == -1) {
        RTMP_Log(RTMP_LOGDEBUG, "%s, failed to decode AMF3 property!", __FUNCTION__);
        goto invalid;
      }
      nSize -= nRes;
      pBuffer += nRes;
      AMFProp_SetName(&prop, &name);
      AMF_AddProp(obj, &prop);
    } else {
      int nRes;
      int i;
      for (i = 0; i < cd.cd_num; i++) {
        if (nSize <= 0)
          goto invalid;
        nRes = AMF3Prop_Decode(&prop, pBuffer, nSize, 0);
        if (nRes == -1) {
          RTMP_Log(RTMP_LOGDEBUG, "%s, failed to decode AMF3 property!", __FUNCTION__);
          goto invalid;
        }
        AMFProp_SetName(&prop, AMF3CD_GetProp(&cd, i));
        AMF_AddProp(obj, &prop);
        pBuffer += nRes;
        nSize -= nRes;
      }
      if (cd.cd_dynamic) {
        int len = 0;
        do {
          if (nSize <= 0)
            goto invalid;
          nRes = AMF3Prop_Decode(&prop, pBuffer, nSize, 1);
          if (nRes == -1)
            goto invalid;
          AMF_AddProp(obj, &prop);
          pBuffer += nRes;
          nSize -= nRes;
          len = prop.p_name.av_len;
        } while (len > 0);
      }
    }
    free(cd.cd_props);
    RTMP_Log(RTMP_LOGDEBUG, "class object!");
    return nOriginalSize - nSize;
    invalid:
    RTMP_Log(RTMP_LOGDEBUG, "%s, invalid class encoding!", __FUNCTION__);
    free(cd.cd_props);
    AMF_Reset(obj);
    return -1;
  }
  return nOriginalSize - nSize;
}

c_fn int AMF_Decode(AMFObject * obj, const char * pBuffer, int nSize, int bDecodeName) {
  int nOriginalSize = nSize;
  int bError = 0;
  obj->o_num = 0;
  obj->o_props = ((void *)0);
  while (nSize > 0) {
    AMFObjectProperty prop;
    int nRes;
    if (nSize >= 3 && AMF_DecodeInt24(pBuffer) == AMF_OBJECT_END) {
      nSize -= 3;
      bError = 0;
      break;
    }
    if (bError) {
      RTMP_Log(RTMP_LOGERROR, "DECODING ERROR, IGNORING BYTES UNTIL NEXT KNOWN PATTERN!");
      nSize.-;
      pBuffer++;
      continue;
    }
    nRes = AMFProp_Decode(&prop, pBuffer, nSize, bDecodeName);
    if (nRes == -1) {
      bError = 1;
      break;
    } else {
      nSize -= nRes;
      if (nSize < 0) {
        bError = 1;
        break;
      }
      pBuffer += nRes;
      AMF_AddProp(obj, &prop);
    }
  }
  if (bError) {
    AMF_Reset(obj);
    return -1;
  }
  return nOriginalSize - nSize;
}

c_fn void AMF_AddProp(AMFObject * obj, const AMFObjectProperty * prop) {
  if (!(obj->o_num & 15))
    obj->o_props = realloc(obj->o_props, (obj->o_num + 16) * (sizeof(AMFObjectProperty)));
  memcpy(&obj->o_props[obj->o_num++], prop, (sizeof(AMFObjectProperty)));
}

c_fn int AMF_CountProp(AMFObject * obj)
  requires amf_count_prop_pre(obj);
  ensures amf_count_prop_post(obj, ret);
{
  return obj->o_num;
}

c_fn AMFObjectProperty * AMF_GetProp(AMFObject * obj, const AVal * name, int nIndex) {
  if (nIndex >= 0) {
    if (nIndex < obj->o_num)
      return &obj->o_props[nIndex];
  } else {
    int n;
    for (n = 0; n < obj->o_num; n++) {
      if (((&obj->o_props[n].p_name)->av_len == (name)->av_len && !memcmp((&obj->o_props[n].p_name)->av_val, (name)->av_val, (&obj->o_props[n].p_name)->av_len)))
        return &obj->o_props[n];
    }
  }
  return (AMFObjectProperty *)&AMFProp_Invalid;
}

c_fn void AMF_Dump(AMFObject * obj) {
  int n;
  RTMP_Log(RTMP_LOGDEBUG, "(object begin)");
  for (n = 0; n < obj->o_num; n++) {
    AMFProp_Dump(&obj->o_props[n]);
  }
  RTMP_Log(RTMP_LOGDEBUG, "(object end)");
}

c_fn void AMF_Reset(AMFObject * obj) {
  int n;
  for (n = 0; n < obj->o_num; n++) {
    AMFProp_Reset(&obj->o_props[n]);
  }
  free(obj->o_props);
  obj->o_props = ((void *)0);
  obj->o_num = 0;
}

c_fn void AMF3CD_AddProp(AMF3ClassDef * cd, AVal * prop) {
  if (!(cd->cd_num & 15))
    cd->cd_props = realloc(cd->cd_props, (cd->cd_num + 16) * (sizeof(AVal)));
  cd->cd_props[cd->cd_num++] = *prop;
}

c_fn AVal * AMF3CD_GetProp(AMF3ClassDef * cd, int nIndex)
  requires amf3cd_get_prop_pre(cd);
  ensures amf3cd_get_prop_post(cd, nIndex, ret);
{
  if (nIndex < 0 || nIndex >= cd->cd_num)
    return (AVal *)&AV_empty;
  return &cd->cd_props[nIndex];
}

c_tu_end amfTU

end Rtmpdump.Amf
