import C99.Spec
namespace Nghttp3.Spec
open C99 Machine C99.Spec

/-- The three fields of the upstream main (1.19.90) public ABI, including all bytes of its C string. -/
def VersionInfo (tags : TypeEnv) (m : Mem) (p : Val) : Prop :=
  readField? tags m p "nghttp3_info" "age" = some (.int .i32 1) ∧ readField? tags m p "nghttp3_info" "version_num" = some (.int .i32 0x01135a) ∧
  ∃ b, readField? tags m p "nghttp3_info" "version_str" = some (.ptr b 0) ∧ m.readBytes b 0 8 = some (("1.19.90".toUTF8.data.toList ++ [0]).map MemByte.byte)
def VersionResult (tags : TypeEnv) (m : Mem) (least : Int32) (ret : Val) : Prop := if least.toInt > 0x01135a then ret = .null else VersionInfo tags m ret
/-- Text and QUIC application error codes for the pinned library errors. -/
def errorResult : Int → String × UInt64
  | 0 => ("(unknown)", 256) | -101 => ("ERR_INVALID_ARGUMENT", 257) | -102 => ("ERR_INVALID_STATE", 257)
  | -103 => ("ERR_WOULDBLOCK", 257) | -104 => ("ERR_STREAM_IN_USE", 257) | -105 => ("ERR_MALFORMED_HTTP_HEADER", 270)
  | -106 => ("ERR_REMOVE_HTTP_HEADER", 257) | -107 => ("ERR_MALFORMED_HTTP_MESSAGING", 270) | -108 => ("ERR_QPACK_FATAL", 258)
  | -109 => ("ERR_QPACK_HEADER_TOO_LARGE", 258) | -110 => ("ERR_STREAM_NOT_FOUND", 257) | -111 => ("ERR_CONN_CLOSING", 257)
  | -112 => ("ERR_STREAM_DATA_OVERFLOW", 258) | -113 => ("ERR_MAX_FIELD_SECTION_SIZE_EXCEEDED", 257)
  | -401 => ("ERR_QPACK_DECOMPRESSION_FAILED", 512) | -402 => ("ERR_QPACK_ENCODER_STREAM_ERROR", 513) | -403 => ("ERR_QPACK_DECODER_STREAM_ERROR", 514)
  | -601 => ("ERR_H3_FRAME_UNEXPECTED", 261) | -602 => ("ERR_H3_FRAME_ERROR", 262) | -603 => ("ERR_H3_MISSING_SETTINGS", 266)
  | -604 => ("ERR_H3_INTERNAL_ERROR", 258) | -605 => ("ERR_CLOSED_CRITICAL_STREAM", 260) | -606 => ("ERR_H3_GENERAL_PROTOCOL_ERROR", 257)
  | -607 => ("ERR_H3_ID_ERROR", 264) | -608 => ("ERR_H3_SETTINGS_ERROR", 265) | -609 => ("ERR_H3_STREAM_CREATION_ERROR", 259)
  | -610 => ("ERR_H3_EXCESSIVE_LOAD", 263) | -901 => ("ERR_NOMEM", 258) | -902 => ("ERR_CALLBACK_FAILURE", 258)
  | _ => ("(unknown)", 257)
/-- The returned read-only global contains every byte of the message and its terminating zero. -/
def ErrorMessage (m : Mem) (msg : String) (p : Val) : Prop :=
  ∃ b blk, p = .ptr b 0 ∧ m.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧
    blk.size = msg.utf8ByteSize + 1 ∧ ∀ i ≤ msg.utf8ByteSize, blk.bytes i = .byte ((msg.toUTF8[i]?).getD 0)
def ErrorText (m : Mem) (code : Int32) (p : Val) : Prop := ErrorMessage m (errorResult code.toInt).1 p
def QuicError (code : Int32) (ret : UInt64) : Prop := ret = (errorResult code.toInt).2
def FatalError (code ret : Int32) : Prop := ret = if code.toInt < -900 then 1 else 0
/-- The length field at byte eight in a 16-byte LP64 iovec. -/
def vecLenAt (m : Mem) (p : Val) (i : Nat) : Option (BitVec 64) := do
  let .ptr b off := p | none
  let .int .u64 v ← Sem.readVal [] m b (Int64.ofInt (off.toInt + (16 * i : Nat) + 8)) (.int .u64) | none
  return v
def ValidVec (m : Mem) (p : Val) (n : UInt64) : Prop :=
  n.toNat = 0 ∨ ∃ b off blk, p = .ptr b off ∧ m.blocks b = some blk ∧ Mem.inBounds blk off (16 * n.toNat) ∧ Mem.isAligned blk off 8 ∧ ∀ i < n.toNat, (vecLenAt m p i).isSome
def vecSum (m : Mem) (p : Val) : Nat → BitVec 64 | 0 => 0 | i + 1 => vecSum m p i + (vecLenAt m p i).getD 0
def VecTotal (m : Mem) (p : Val) (n ret : UInt64) : Prop := ret.toBitVec = vecSum m p n.toNat
/-- The five fields of the static default allocator object. -/
def DefaultMemInfo (tags : TypeEnv) (m : Mem) (p : Val) : Prop :=
  readField? tags m p "nghttp3_mem" "user_data" = some .null ∧
  readField? tags m p "nghttp3_mem" "malloc" = some (.fnPtr "default_malloc") ∧ readField? tags m p "nghttp3_mem" "free" = some (.fnPtr "default_free") ∧
  readField? tags m p "nghttp3_mem" "calloc" = some (.fnPtr "default_calloc") ∧ readField? tags m p "nghttp3_mem" "realloc" = some (.fnPtr "default_realloc")
/-- Writable `nghttp3_buf` struct cell, 1-byte sentinel global `inibuf`, and buffer contracts. -/
def BufCell (tags : TypeEnv) (owned : BlockSet) (m : Mem) (p : Val) : Prop := TypedCell tags m p (.structTy "nghttp3_buf") ∧ DisjointFrom p owned
def BufSentinel (owned : BlockSet) (m : Mem) (p : Val) : Prop := ∃ b blk, p = .ptr b 0 ∧ owned b ∧ m.blocks b = some blk ∧ blk.perm = .ro ∧ blk.size = 1
def BufInitPost (tags : TypeEnv) (owned : BlockSet) (m : Mem) (buf : Val) : Prop :=
  ∃ p, BufSentinel owned m p ∧ readField? tags m buf "nghttp3_buf" "begin" = some p ∧ readField? tags m buf "nghttp3_buf" "end" = some p ∧
    readField? tags m buf "nghttp3_buf" "pos" = some p ∧ readField? tags m buf "nghttp3_buf" "last" = some p
def BufFreePre (tags : TypeEnv) (owned : BlockSet) (m : Mem) (buf mem : Val) : Prop :=
  ∃ p, readField? tags m buf "nghttp3_buf" "begin" = some p ∧ (BufSentinel owned m p ∨ (DefaultMemInfo tags m mem ∧
    (p = .null ∨ ∃ b blk, p = .ptr b 0 ∧ ¬ owned b ∧ m.blocks b = some blk ∧ blk.kind = .heap)))
def bufFreeWrites (tags : TypeEnv) (m : Mem) (buf : Val) : BlockSet := fun b => readField? tags m buf "nghttp3_buf" "begin" = some (.ptr b 0)
def BufFreePost (tags : TypeEnv) (owned : BlockSet) (m m' : Mem) (buf : Val) : Prop :=
  ∀ p, readField? tags m buf "nghttp3_buf" "begin" = some p → ((BufSentinel owned m p ∨ p = .null) → ∀ b, m'.blocks b = m.blocks b) ∧
    (∀ b, p = .ptr b 0 → ¬ BufSentinel owned m p → m'.blocks b = none)
def BufSpan (tags : TypeEnv) (m : Mem) (buf : Val) (hiFld loFld : String) : Prop :=
  ∃ b blk o1 o2, readField? tags m buf "nghttp3_buf" hiFld = some (.ptr b o1) ∧ readField? tags m buf "nghttp3_buf" loFld = some (.ptr b o2) ∧
    m.blocks b = some blk ∧ 0 ≤ o1.toInt ∧ o1.toInt ≤ blk.size ∧ 0 ≤ o2.toInt ∧ o2.toInt ≤ blk.size
def BufSpanVal (tags : TypeEnv) (m : Mem) (buf : Val) (hiFld loFld : String) (ret : UInt64) : Prop :=
  ∃ b o1 o2, readField? tags m buf "nghttp3_buf" hiFld = some (.ptr b o1) ∧ readField? tags m buf "nghttp3_buf" loFld = some (.ptr b o2) ∧ ret.toBitVec = BitVec.ofInt 64 (o1.toInt - o2.toInt)
def BufLeftPre (tags : TypeEnv) (m : Mem) (buf : Val) : Prop := BufSpan tags m buf "end" "last"
def BufLeftPost (tags : TypeEnv) (m : Mem) (buf : Val) (ret : UInt64) : Prop := BufSpanVal tags m buf "end" "last" ret
def BufLenPre (tags : TypeEnv) (m : Mem) (buf : Val) : Prop := BufSpan tags m buf "last" "pos"
def BufLenPost (tags : TypeEnv) (m : Mem) (buf : Val) (ret : UInt64) : Prop := BufSpanVal tags m buf "last" "pos" ret
def BufResetPre (tags : TypeEnv) (owned : BlockSet) (m : Mem) (buf : Val) : Prop := BufCell tags owned m buf ∧ (readField? tags m buf "nghttp3_buf" "begin").isSome
def BufResetPost (tags : TypeEnv) (m m' : Mem) (buf : Val) : Prop :=
  ∃ p, readField? tags m buf "nghttp3_buf" "begin" = some p ∧ readField? tags m' buf "nghttp3_buf" "begin" = some p ∧
    readField? tags m' buf "nghttp3_buf" "end" = readField? tags m buf "nghttp3_buf" "end" ∧ readField? tags m' buf "nghttp3_buf" "pos" = some p ∧ readField? tags m' buf "nghttp3_buf" "last" = some p
/-- RFC 9000 variable-length integer widths, big-endian decoding, and arbitrary-offset byte predicates. -/
def uvarintLen (b0 : UInt8) : Nat := 1 <<< (b0.toNat >>> 6)
def putUvarintLen (n : UInt64) : Nat := if n.toNat < 64 then 1 else if n.toNat < 16384 then 2 else if n.toNat < 1073741824 then 4 else 8
def uvarintVal : List UInt8 → UInt64 | [] => 0 | b0 :: rest => rest.foldl (fun acc b => acc * 256 + UInt64.ofNat b.toNat) (UInt64.ofNat (b0.toNat &&& 0x3f))
def VarintAt (m : Mem) (p : Val) (bs : List UInt8) : Prop := ∃ b off b0, p = .ptr b off ∧ bs.head? = some b0 ∧ bs.length = uvarintLen b0 ∧ m.readBytes b off bs.length = some (bs.map MemByte.byte)
def PtrAddVal (p : Val) (n : Nat) (ret : Val) : Prop := ∃ b off, p = .ptr b off ∧ ret = .ptr b (Int64.ofInt (off.toInt + n))
def GetUvarintLenPre (m : Mem) (p : Val) : Prop := ∃ b off b0, p = .ptr b off ∧ m.readBytes b off 1 = some [.byte b0]
def GetUvarintLenPost (m : Mem) (p : Val) (ret : UInt64) : Prop := ∀ b off b0, p = .ptr b off → m.readBytes b off 1 = some [.byte b0] → ret.toNat = uvarintLen b0
def GetUvarintPre (tags : TypeEnv) (owned : BlockSet) (m : Mem) (dest p : Val) : Prop := TypedCell tags m dest (.int .u64) ∧ DisjointFrom dest owned ∧ ∃ bs, VarintAt m p bs
def GetUvarintPost (m m' : Mem) (dest p ret : Val) : Prop := ∀ bs, VarintAt m p bs → PtrAddVal p bs.length ret ∧ readU64? m' dest = some (uvarintVal bs).toNat
def GetVarintPre (tags : TypeEnv) (owned : BlockSet) (m : Mem) (dest p : Val) : Prop := TypedCell tags m dest (.int .i64) ∧ DisjointFrom dest owned ∧ ∃ bs, VarintAt m p bs
def GetVarintPost (m m' : Mem) (dest p ret : Val) : Prop :=
  ∀ bs, VarintAt m p bs → PtrAddVal p bs.length ret ∧ ∃ b off, dest = .ptr b off ∧ Sem.readVal [] m' b off (.int .i64) = some (.int .i64 (uvarintVal bs).toBitVec)
/-- `nghttp3.h` requires `n <= (1 << 62) - 1` for `nghttp3_put_uvarint` / `nghttp3_put_uvarintlen`. -/
def PutUvarintLenPre (n : UInt64) : Prop := n.toNat < 2 ^ 62
def PutUvarintLenPost (n ret : UInt64) : Prop := ret.toNat = putUvarintLen n
def PutUvarintPre (owned : BlockSet) (m : Mem) (p : Val) (n : UInt64) : Prop := n.toNat < 2 ^ 62 ∧ Writable m p (putUvarintLen n) ∧ DisjointFrom p owned
def PutUvarintPost (m' : Mem) (p : Val) (n : UInt64) (ret : Val) : Prop := PtrAddVal p (putUvarintLen n) ret ∧ ∃ bs, VarintAt m' p bs ∧ bs.length = putUvarintLen n ∧ uvarintVal bs = n
/-- Effective byte length and versioned defaults for `nghttp3_settings` (ABI versions 1..4 per `nghttp3.h`). -/
def settingsLen : Int → Nat | 1 => 34 | 2 => 48 | 3 => 64 | 4 => 72 | _ => 0
def SettingsDefaultPre (owned : BlockSet) (m : Mem) (ver : Int32) (p : Val) : Prop :=
  ver.toInt ∈ ([1, 2, 3, 4] : List Int) ∧ Writable m p (settingsLen ver.toInt) ∧ (∃ b off blk, p = .ptr b off ∧ m.blocks b = some blk ∧ Mem.isAligned blk off 8) ∧ DisjointFrom p owned
def SettingsDefaultPost (tags : TypeEnv) (m' : Mem) (ver : Int32) (p : Val) : Prop :=
  readField? tags m' p "nghttp3_settings" "max_field_section_size" = some (.int .u64 ((1#64 <<< 62) - 1#64)) ∧
  readField? tags m' p "nghttp3_settings" "qpack_encoder_max_dtable_capacity" = some (.int .u64 4096#64) ∧
  readField? tags m' p "nghttp3_settings" "qpack_max_dtable_capacity" = some (.int .u64 0#64) ∧ readField? tags m' p "nghttp3_settings" "qpack_blocked_streams" = some (.int .u64 0#64) ∧
  readField? tags m' p "nghttp3_settings" "enable_connect_protocol" = some (.int .u8 0#8) ∧ readField? tags m' p "nghttp3_settings" "h3_datagram" = some (.int .u8 0#8) ∧
  (ver.toInt ≥ 2 → readField? tags m' p "nghttp3_settings" "origin_list" = some .null) ∧
  (ver.toInt ≥ 3 → readField? tags m' p "nghttp3_settings" "glitch_ratelim_burst" = some (.int .u64 1000#64) ∧ readField? tags m' p "nghttp3_settings" "glitch_ratelim_rate" = some (.int .u64 33#64)) ∧
  (ver.toInt ≥ 4 → readField? tags m' p "nghttp3_settings" "qpack_indexing_strat" = some (.int .u32 0#32))
/-- Reference-counted buffer contracts (`nghttp3_rcbuf_{incref,decref,is_static}` per `nghttp3.h`). -/
def RcbufRefEq (tags : TypeEnv) (m m' : Mem) (p : Val) (v' : BitVec 32) : Prop :=
  readField? tags m' p "nghttp3_rcbuf" "ref" = some (.int .i32 v') ∧ readField? tags m' p "nghttp3_rcbuf" "mem" = readField? tags m p "nghttp3_rcbuf" "mem" ∧
  readField? tags m' p "nghttp3_rcbuf" "base" = readField? tags m p "nghttp3_rcbuf" "base" ∧ readField? tags m' p "nghttp3_rcbuf" "len" = readField? tags m p "nghttp3_rcbuf" "len"
def RcbufIncrefPre (tags : TypeEnv) (owned : BlockSet) (m : Mem) (p : Val) : Prop :=
  ∃ v : BitVec 32, readField? tags m p "nghttp3_rcbuf" "ref" = some (.int .i32 v) ∧
    (v.toInt = -1 ∨ (v.toInt < 2147483647 ∧ TypedCell tags m p (.structTy "nghttp3_rcbuf") ∧ DisjointFrom p owned))
def RcbufIncrefPost (tags : TypeEnv) (m m' : Mem) (p : Val) : Prop :=
  ∀ v : BitVec 32, readField? tags m p "nghttp3_rcbuf" "ref" = some (.int .i32 v) → if v.toInt = -1 then ∀ b, m'.blocks b = m.blocks b else RcbufRefEq tags m m' p (v + 1#32)
def RcbufDecrefPre (tags : TypeEnv) (owned : BlockSet) (m : Mem) (p : Val) : Prop :=
  p = .null ∨ ∃ v : BitVec 32, readField? tags m p "nghttp3_rcbuf" "ref" = some (.int .i32 v) ∧
    (v.toInt = -1 ∨ (0 < v.toInt ∧ TypedCell tags m p (.structTy "nghttp3_rcbuf") ∧ DisjointFrom p owned ∧
      (v.toInt = 1 → ∃ b blk mem, p = .ptr b 0 ∧ m.blocks b = some blk ∧ blk.kind = .heap ∧
        readField? tags m p "nghttp3_rcbuf" "mem" = some mem ∧ DefaultMemInfo tags m mem ∧ DisjointFrom mem (writes [p]))))
def RcbufDecrefPost (tags : TypeEnv) (m m' : Mem) (p : Val) : Prop :=
  (p = .null → ∀ b, m'.blocks b = m.blocks b) ∧ ∀ v : BitVec 32, readField? tags m p "nghttp3_rcbuf" "ref" = some (.int .i32 v) →
    if v.toInt = -1 then ∀ b, m'.blocks b = m.blocks b else if v.toInt = 1 then ∀ b, p = .ptr b 0 → m'.blocks b = none else RcbufRefEq tags m m' p (v - 1#32)
def RcbufIsStaticPre (tags : TypeEnv) (m : Mem) (p : Val) : Prop := ∃ v : BitVec 32, readField? tags m p "nghttp3_rcbuf" "ref" = some (.int .i32 v)
def RcbufIsStaticPost (tags : TypeEnv) (m : Mem) (p : Val) (ret : Int32) : Prop :=
  ∀ v : BitVec 32, readField? tags m p "nghttp3_rcbuf" "ref" = some (.int .i32 v) → ret = if v.toInt = -1 then 1 else 0
def RcbufGetBufPre (tags : TypeEnv) (m : Mem) (p : Val) : Prop := (readField? tags m p "nghttp3_rcbuf" "base").isSome ∧ (readField? tags m p "nghttp3_rcbuf" "len").isSome
/-- HTTP field name / value validation (`nghttp3_check_header_{name,value}` per RFC 7230 §3.2). -/
def isValidHdNameByte (c : UInt8) : Bool :=
  ([33, 35, 36, 37, 38, 39, 42, 43, 45, 46, 94, 95, 96, 124, 126] : List UInt8).contains c ||
  decide (48 ≤ c.toNat ∧ c.toNat ≤ 57) || decide (97 ≤ c.toNat ∧ c.toNat ≤ 122)
def isValidHdValByte (c : UInt8) : Bool := c == 9 || decide (32 ≤ c.toNat ∧ c.toNat ≠ 127)
def ReadableOrEmpty (m : Mem) (p : Val) (len : UInt64) : Prop := len.toNat = 0 ∨ Readable m p len.toNat
def CheckHdNamePost (m : Mem) (p : Val) (len : UInt64) (ret : Int32) : Prop :=
  (len.toNat = 0 → ret = 0) ∧ ∀ b off blk, p = .ptr b off → m.blocks b = some blk → len.toNat > 0 →
    (ret = 0 ∨ ret = 1) ∧ (ret = 1 ↔ ∃ b0, blk.bytes off.toInt.toNat = .byte b0 ∧
      let s := if b0 == 58 then 1 else 0
      s < len.toNat ∧ ∀ i, s ≤ i → i < len.toNat → ∃ c, blk.bytes (off.toInt.toNat + i) = .byte c ∧ isValidHdNameByte c)
def CheckHdValPost (m : Mem) (p : Val) (len : UInt64) (ret : Int32) : Prop :=
  (len.toNat = 0 → ret = 1) ∧ ∀ b off blk, p = .ptr b off → m.blocks b = some blk → len.toNat > 0 →
    (ret = 0 ∨ ret = 1) ∧ (ret = 1 ↔ ∃ b0 bl, blk.bytes off.toInt.toNat = .byte b0 ∧ blk.bytes (off.toInt.toNat + (len.toNat - 1)) = .byte bl ∧
      b0 ≠ 32 ∧ b0 ≠ 9 ∧ bl ≠ 32 ∧ bl ≠ 9 ∧ ∀ i < len.toNat, ∃ c, blk.bytes (off.toInt.toNat + i) = .byte c ∧ isValidHdValByte c)
/-- Byte-granular disjointness, versioned callback size, heap-free, pool-pop, and uvarint vector specs. -/
def SeparatedSlices : Val → Nat → Val → Nat → Prop
  | .ptr b p, n, .ptr c q, k => n = 0 ∨ k = 0 ∨ b ≠ c ∨ p.toInt + n ≤ q.toInt ∨ q.toInt + k ≤ p.toInt
  | _, _, _, _ => True
def callbacksLen : Int → Nat | 1 => 120 | 2 => 144 | 3 => 152 | 4 => 160 | _ => 0
def HeapFreePre (owned : BlockSet) (m : Mem) (p : Val) : Prop :=
  p = .null ∨ ∃ b blk, p = .ptr b 0 ∧ ¬ owned b ∧ m.blocks b = some blk ∧ blk.kind = .heap
def HeapFreePost (m m' : Mem) (p : Val) : Prop :=
  (p = .null → ∀ b, m'.blocks b = m.blocks b) ∧ ∀ b, p = .ptr b 0 → m'.blocks b = none
def RcbufDelPre (tags : TypeEnv) (owned : BlockSet) (m : Mem) (p : Val) : Prop :=
  ∃ b blk mem, p = .ptr b 0 ∧ ¬ owned b ∧ m.blocks b = some blk ∧ blk.kind = .heap ∧ readField? tags m p "nghttp3_rcbuf" "mem" = some mem ∧ DefaultMemInfo tags m mem
def OplPopPre (tags : TypeEnv) (owned : BlockSet) (m : Mem) (p : Val) : Prop :=
  TypedCell tags m p (.structTy "nghttp3_opl") ∧ DisjointFrom p owned ∧ ∃ h, readField? tags m p "nghttp3_opl" "head" = some h ∧ (h = .null ∨ (readField? tags m h "nghttp3_opl_entry" "next").isSome)
def OplPopPost (tags : TypeEnv) (m m' : Mem) (p ret : Val) : Prop :=
  readField? tags m p "nghttp3_opl" "head" = some ret ∧ (ret = .null → ∀ b, m'.blocks b = m.blocks b) ∧ (ret ≠ .null → readField? tags m' p "nghttp3_opl" "head" = readField? tags m ret "nghttp3_opl_entry" "next")
def VecUvarintPost (m m' : Mem) (dest p : Val) (n : UInt64) (ret : Int32) : Prop :=
  (ret = 0 ∧ readU64? m' dest = some (vecSum m p n.toNat).toNat) ∨ (ret = -1 ∧ ∀ b, m'.blocks b = m.blocks b)
end Nghttp3.Spec
