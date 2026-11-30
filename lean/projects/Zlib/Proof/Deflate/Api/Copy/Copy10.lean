import Zlib.Proof.Deflate.Api.Copy.Copy9

/-!
# `deflateCopy` success path: field-read helpers for the `prev` copy (`Zlib.Proof.DeflateApiCopy10`)
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.InflateInit

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem readField?_i32_of_readIntField? {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {z : Int}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag) (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .i32)
    (hri : readIntField? tags m (.ptr b off) stTag fld = some z) :
    readField? tags m (.ptr b off) stTag fld = some (.int .i32 (BitVec.ofInt IntKind.i32.bits z)) := by
  obtain ⟨_, _, hrv⟩ := readVal_i32_of_readIntField?_schema hok hty hf hfty hri
  cases hrf : readField? tags m (.ptr b off) stTag fld with
  | none => unfold readIntField? at hri; rw [hrf] at hri; cases hri
  | some v => rw [readVal_of_readField?_schema hok hty hf hrf] at hrv; rw [hrv]

end Zlib.Proof.DeflateApi
