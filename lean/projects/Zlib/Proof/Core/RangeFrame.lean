import Zlib.Proof.Core.Invariant
import Zlib.Proof.Core.AutoHelpers

namespace Zlib.Proof
open C99 Machine C99.Proof VCGen Zlib.Spec

/-- A typed stream object establishes the permanent arithmetic range of its pointer.
This fact can be carried through later client edits without requiring the idle object
to stay writable in every intermediate memory. -/
theorem streamOffsetValid_of_typedCell {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64}
    (hcell : TypedCell tags m (.ptr b off) (.structTy "z_stream_s"))
    (hlayout : StructLayoutOK tags zStreamSchema) :
    0 ≤ off.toInt ∧ off.toInt + zStreamSchema.size < 2 ^ 63 := by
  rcases hcell with ⟨_, _, blk, heq, _, _, hin, _⟩
  cases heq
  have hsz : sizeofTy tags (.structTy "z_stream_s") = zStreamSchema.size := hlayout.sizeEq
  rw [hsz] at hin
  obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
  have hlim := blk.sizeLt
  rw [ptrDiffLimit_val] at hlim
  constructor
  · exact hlo
  · omega

/-- Preserve a second stream in the same caller allocation when a write changes only a
separate byte range. Internal heap blocks and read-only globals remain stable. -/
theorem StreamStateInvAt.rangeFrame {tags : TypeEnv} {gEnv : Env} {m m' : Mem}
    {b : BlockId} {off writeOff : Int64} {writeLen : Nat}
    {k : StreamKind} {sw : StreamWit}
    (hstate : StreamStateInvAt tags gEnv m (.ptr b off) k sw)
    (hblock : (m.blocks b).isSome = true)
    (hoff : 0 ≤ off.toInt ∧ off.toInt + zStreamSchema.size < 2 ^ 63)
    (hlayout : StructLayoutOK tags zStreamSchema)
    (hpres : PreservesOutsideRange m m' b writeOff writeLen)
    (hapart : writeOff.toInt + writeLen ≤ off.toInt ∨
      off.toInt + zStreamSchema.size ≤ writeOff.toInt)
    (howned : ∀ x ∈ sw.ownedList, m'.blocks x = m.blocks x)
    (hroG : ∀ x blk, m.blocks x = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks x = m.blocks x)
    (hwin : ∀ ibw, sw = .inflateBack ibw →
      Writable m' (.ptr ibw.winBid ibw.winOff) (2 ^ ibw.wbits)) :
    StreamStateInvAt tags gEnv m' (.ptr b off) k sw := by
  have hfield (fld : String) (hfd : ∃ fd, zStreamSchema.field? fld = some fd) :
      readField? tags m' (.ptr b off) "z_stream_s" fld =
        readField? tags m (.ptr b off) "z_stream_s" fld := by
    obtain ⟨fd, hfd⟩ := hfd
    obtain ⟨blk, hb⟩ := Option.isSome_iff_exists.mp hblock
    obtain ⟨hmem, _⟩ := StructSchema.field?_mem hfd
    have hfits := (hlayout.fieldMeta hmem).2.1
    have hfieldSize := (hlayout.fieldSizesAligns fd hmem).1
    exact hpres.readField?_outside tags hb (hlayout.fieldLayout?_some rfl hfd)
      (by omega) (by omega) (by omega)
  have hs := hfield "state" ⟨_, rfl⟩
  have ha := hfield "zalloc" ⟨_, rfl⟩
  have hf := hfield "zfree" ⟨_, rfl⟩
  have ho := hfield "opaque" ⟨_, rfl⟩
  match k, sw with
  | .deflate, .deflate dw =>
    obtain ⟨hinv, hdt, hrest⟩ := hstate
    refine ⟨DeflateStateInv.congr_blocks howned
      ⟨hs, ha, hf, ho, hfield "adler" ⟨_, rfl⟩⟩ hinv, ?_,
      hrest.congr_block (howned dw.stBid (by simp [StreamWit.ownedList, DeflateWitness.ownedList]))⟩
    obtain ⟨dt, hdt⟩ := hdt
    exact ⟨dt, by
      unfold readIntField? at hdt ⊢
      rw [hfield "data_type" ⟨_, rfl⟩]
      exact hdt⟩
  | .inflate, .inflate iw =>
    exact InflateStateInv.congr_blocks rfl howned ⟨hs, ha, hf, ho⟩ hroG hstate
  | .inflateBack, .inflateBack ibw =>
    exact InflateBackInv.congr_blocks
      (howned ibw.stBid (by simp [StreamWit.ownedList, InflateBackWitness.ownedList]))
      (hwin ibw rfl) ⟨hs, ha, hf, ho⟩ hstate

end Zlib.Proof
