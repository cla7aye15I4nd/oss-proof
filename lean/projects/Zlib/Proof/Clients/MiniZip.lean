import Zlib.Code.contrib.minizip.«zip.c»

namespace Zlib.Proof.Clients.MiniZip

open C99 Machine
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Resolve both members in the writer's actual translation unit, including the offset
of the enclosing `ci` field in the object allocated by `zipOpen3`. -/
private def zipWriterLayout : Option (Nat × Nat × Nat × Nat × Nat) := do
  let tags := collectTagEnv Zlib.MiniZip.zip.sourceTU.items
  let writer := CTy.structTy "zip64_internal"
  let (ci, ciTy) ← fieldLayout? tags writer "ci"
  let (stream, streamTy) ← fieldLayout? tags ciTy "stream"
  let (buffer, bufferTy) ← fieldLayout? tags ciTy "buffered_data"
  return (ci + stream, sizeofTy tags streamTy, ci + buffer, sizeofTy tags bufferTy, sizeofTy tags writer)

/-- The stream and the complete output buffer fit in disjoint byte ranges of one
`zip64_internal`, exactly as passed to deflate by `zipOpenNewFileInZip4_64`. -/
theorem zipWriterSlices :
    ∃ stream streamBytes output capacity allocation,
      zipWriterLayout = some (stream, streamBytes, output, capacity, allocation) ∧
      0 < stream ∧ streamBytes = 112 ∧ stream + streamBytes ≤ output ∧
      capacity = 65536 ∧ output + capacity ≤ allocation := by
  exact ⟨120, 112, 296, 65536, 66232, by cbv, by decide, rfl, by decide, rfl, by decide⟩

end Zlib.Proof.Clients.MiniZip
