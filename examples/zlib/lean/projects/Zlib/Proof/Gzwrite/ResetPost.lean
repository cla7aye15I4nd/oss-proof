import Zlib.Proof.Gzwrite.ResetPre
import Zlib.Proof.Gzwrite.InvTransferS

/-! # `deflateReset(strm); state->reset = 0;` reaches the loop entry (`Zlib.Proof.GzwriteResetPost`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_gzstate_field_reset {fld : String} {fd : FieldDesc} (hf : gzStateSchema.field? fld = some fd)
    (hne : fld ≠ "reset") : fd.off + fd.sz ≤ 104 ∨ 108 ≤ fd.off := by
  obtain ⟨hmem, hnm⟩ := StructSchema.field?_mem hf
  simp only [gzStateSchema, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact Or.inl (by decide) | exact Or.inr (by decide) | exact absurd hnm.symm hne

/-- `gz_state` fields below `strm` across a call that preserves the block outside `[136, 248)`. -/
theorem gzw_gzfield_of_por {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m m' : Mem} {gz : BlockId} {blk : Block} (hpor : PreservesOutsideRange m m' gz 136 112)
    (hb : m.blocks gz = some blk) {fld : String} {fd : FieldDesc} (hf : gzStateSchema.field? fld = some fd)
    (hle : fd.off + fd.sz ≤ 136) :
    readField? prog.tags m' (.ptr gz 0) "gz_state" fld = readField? prog.tags m (.ptr gz 0) "gz_state" fld := by
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨hmem, hnm⟩ := StructSchema.field?_mem hf
  have hfl : C99.fieldLayout? prog.tags (.structTy "gz_state") fld = some (fd.off, fd.ty) := by
    rw [← hnm]; exact hok_g.fieldLayoutSome fd hmem
  have hsz := (hok_g.fieldSizesAligns fd hmem).1
  have h136 : ((136 : Int64)).toInt = 136 := by decide
  exact hpor.readField?_outside prog.tags hb hfl (by simp) (by simp; omega) (Or.inl (by rw [h136, hsz]; simp; omega))

theorem gzw_xfield_of_por {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m m' : Mem} {gz : BlockId} {blk : Block} (hpor : PreservesOutsideRange m m' gz 136 112)
    (hb : m.blocks gz = some blk) (fld : String) (hfld : fld = "have" ∨ fld = "next" ∨ fld = "pos") :
    readField? prog.tags m' (.ptr gz 0) "gzFile_s" fld = readField? prog.tags m (.ptr gz 0) "gzFile_s" fld := by
  have h136 : ((136 : Int64)).toInt = 136 := by decide
  have h8 : sizeofTy prog.tags (.typedef "z_off64_t" (.int .i64)) = 8 := by
    rw [← sizeofTy_unqual]; show sizeofTy prog.tags (.int .i64) = 8; rw [sizeofTy_int]; rfl
  rcases hfld with rfl | rfl | rfl
  · exact hpor.readField?_outside prog.tags hb (by rw [h.base.prog_tags_eq]; exact fieldLayout_gzFile_s_have)
      (by simp) (by simp) (Or.inl (by rw [h136, sizeofTy_int]; decide))
  · exact hpor.readField?_outside prog.tags hb (by rw [h.base.prog_tags_eq]; exact fieldLayout_gzFile_s_next)
      (by simp) (by simp) (Or.inl (by rw [h136, sizeofTy_ptr]; decide))
  · exact hpor.readField?_outside prog.tags hb (by rw [h.base.prog_tags_eq]; exact fieldLayout_gzFile_s_pos)
      (by simp) (by simp) (Or.inl (by rw [h136, h8]; decide))

end Zlib.Proof
