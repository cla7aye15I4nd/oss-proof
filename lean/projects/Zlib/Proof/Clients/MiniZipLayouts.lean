import Zlib.Code.contrib.minizip.«zip.c»
import Zlib.Code.contrib.minizip.«unzip.c»

open C99
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Zlib.Proof.Clients.MiniZip

/-- Resolve both members in the writer's actual translation unit, including the offset
of the enclosing `ci` field in the object allocated by `zipOpen3`. -/
def zipWriterLayoutAt (tags : TypeEnv) : Option (Nat × Nat × Nat × Nat × Nat) := do
  let writer := CTy.structTy "zip64_internal"
  let (ci, ciTy) ← fieldLayout? tags writer "ci"
  let (stream, streamTy) ← fieldLayout? tags ciTy "stream"
  let (buffer, bufferTy) ← fieldLayout? tags ciTy "buffered_data"
  return (ci + stream, sizeofTy tags streamTy, ci + buffer, sizeofTy tags bufferTy, sizeofTy tags writer)

def zipWriterLayout : Option (Nat × Nat × Nat × Nat × Nat) :=
  zipWriterLayoutAt (collectTagEnv Zlib.MiniZip.zip.sourceTU.items)

theorem zipWriterLayout_eq : zipWriterLayout = some (120, 112, 296, 65536, 66232) := by cbv

end Zlib.Proof.Clients.MiniZip

namespace Zlib.Proof.Clients.MiniZipReader

/-- Layout of the exact translated unzip.c reader allocation. These fields are
    accessed by unzReadCurrentFile around its call to inflate. -/
def readerLayoutAt (tags : TypeEnv) : Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := do
  let ty := CTy.structTy "file_in_zip64_read_info_s"
  let (buffer, _) ← fieldLayout? tags ty "read_buffer"
  let (stream, streamTy) ← fieldLayout? tags ty "stream"
  let (position, _) ← fieldLayout? tags ty "pos_in_zipfile"
  let (total, _) ← fieldLayout? tags ty "total_out_64"
  let (crc, _) ← fieldLayout? tags ty "crc32"
  let (compressed, _) ← fieldLayout? tags ty "rest_read_compressed"
  let (uncompressed, _) ← fieldLayout? tags ty "rest_read_uncompressed"
  return (buffer, stream, sizeofTy tags streamTy, position, total, crc, compressed, uncompressed, sizeofTy tags ty)

def readerLayout : Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  readerLayoutAt (collectTagEnv Zlib.MiniZip.unzip.sourceTU.items)

theorem readerLayout_eq : readerLayout = some (0, 8, 112, 120, 160, 168, 184, 192, 320) := by cbv

end Zlib.Proof.Clients.MiniZipReader
