import C99.Spec

namespace Nghttp3.Spec

open C99 Machine C99.Spec

/-- The three fields of the upstream main (1.19.90) public ABI, including all bytes of its C string. -/
def VersionInfo (tags : TypeEnv) (m : Mem) (p : Val) : Prop :=
  readField? tags m p "nghttp3_info" "age" = some (.int .i32 1) ∧
  readField? tags m p "nghttp3_info" "version_num" = some (.int .i32 0x01135a) ∧
  ∃ b, readField? tags m p "nghttp3_info" "version_str" = some (.ptr b 0) ∧
    m.readBytes b 0 8 = some (("1.19.90".toUTF8.data.toList ++ [0]).map MemByte.byte)

def VersionResult (tags : TypeEnv) (m : Mem) (least : Int32) (ret : Val) : Prop :=
  if least.toInt > 0x01135a then ret = .null else VersionInfo tags m ret

/-- Text and QUIC application error codes for the pinned library errors. -/
def errorResult : Int → String × UInt64
  | 0 => ("(unknown)", 256)
  | -101 => ("ERR_INVALID_ARGUMENT", 257)
  | -102 => ("ERR_INVALID_STATE", 257)
  | -103 => ("ERR_WOULDBLOCK", 257)
  | -104 => ("ERR_STREAM_IN_USE", 257)
  | -105 => ("ERR_MALFORMED_HTTP_HEADER", 270)
  | -106 => ("ERR_REMOVE_HTTP_HEADER", 257)
  | -107 => ("ERR_MALFORMED_HTTP_MESSAGING", 270)
  | -108 => ("ERR_QPACK_FATAL", 258)
  | -109 => ("ERR_QPACK_HEADER_TOO_LARGE", 258)
  | -110 => ("ERR_STREAM_NOT_FOUND", 257)
  | -111 => ("ERR_CONN_CLOSING", 257)
  | -112 => ("ERR_STREAM_DATA_OVERFLOW", 258)
  | -113 => ("ERR_MAX_FIELD_SECTION_SIZE_EXCEEDED", 257)
  | -401 => ("ERR_QPACK_DECOMPRESSION_FAILED", 512)
  | -402 => ("ERR_QPACK_ENCODER_STREAM_ERROR", 513)
  | -403 => ("ERR_QPACK_DECODER_STREAM_ERROR", 514)
  | -601 => ("ERR_H3_FRAME_UNEXPECTED", 261)
  | -602 => ("ERR_H3_FRAME_ERROR", 262)
  | -603 => ("ERR_H3_MISSING_SETTINGS", 266)
  | -604 => ("ERR_H3_INTERNAL_ERROR", 258)
  | -605 => ("ERR_CLOSED_CRITICAL_STREAM", 260)
  | -606 => ("ERR_H3_GENERAL_PROTOCOL_ERROR", 257)
  | -607 => ("ERR_H3_ID_ERROR", 264)
  | -608 => ("ERR_H3_SETTINGS_ERROR", 265)
  | -609 => ("ERR_H3_STREAM_CREATION_ERROR", 259)
  | -610 => ("ERR_H3_EXCESSIVE_LOAD", 263)
  | -901 => ("ERR_NOMEM", 258)
  | -902 => ("ERR_CALLBACK_FAILURE", 258)
  | _ => ("(unknown)", 257)

/-- The returned read-only global contains every byte of the message and its terminating zero. -/
def ErrorMessage (m : Mem) (msg : String) (p : Val) : Prop :=
  ∃ b blk, p = .ptr b 0 ∧ m.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧
    blk.size = msg.utf8ByteSize + 1 ∧
    ∀ i ≤ msg.utf8ByteSize, blk.bytes i = .byte ((msg.toUTF8[i]?).getD 0)

def ErrorText (m : Mem) (code : Int32) (p : Val) : Prop :=
  ErrorMessage m (errorResult code.toInt).1 p

def QuicError (code : Int32) (ret : UInt64) : Prop := ret = (errorResult code.toInt).2

def FatalError (code ret : Int32) : Prop := ret = if code.toInt < -900 then 1 else 0

/-- The length field at byte eight in a 16-byte LP64 iovec. -/
def vecLenAt (m : Mem) (p : Val) (i : Nat) : Option (BitVec 64) := do
  let .ptr b off := p | none
  let .int .u64 v ← Sem.readVal [] m b (Int64.ofInt (off.toInt + (16 * i : Nat) + 8)) (.int .u64) | none
  return v

/-- An empty vector imposes no memory obligation. Only lengths need to be initialized. -/
def ValidVec (m : Mem) (p : Val) (n : UInt64) : Prop :=
  n.toNat = 0 ∨ ∃ b off blk, p = .ptr b off ∧ m.blocks b = some blk ∧
    Mem.inBounds blk off (16 * n.toNat) ∧ Mem.isAligned blk off 8 ∧
    ∀ i < n.toNat, (vecLenAt m p i).isSome

def vecSum (m : Mem) (p : Val) : Nat → BitVec 64
  | 0 => 0
  | i + 1 => vecSum m p i + (vecLenAt m p i).getD 0

def VecTotal (m : Mem) (p : Val) (n ret : UInt64) : Prop := ret.toBitVec = vecSum m p n.toNat

/-- The five fields of the static default allocator object. -/
def DefaultMemInfo (tags : TypeEnv) (m : Mem) (p : Val) : Prop :=
  readField? tags m p "nghttp3_mem" "user_data" = some .null ∧
  readField? tags m p "nghttp3_mem" "malloc" = some (.fnPtr "default_malloc") ∧
  readField? tags m p "nghttp3_mem" "free" = some (.fnPtr "default_free") ∧
  readField? tags m p "nghttp3_mem" "calloc" = some (.fnPtr "default_calloc") ∧
  readField? tags m p "nghttp3_mem" "realloc" = some (.fnPtr "default_realloc")

end Nghttp3.Spec
