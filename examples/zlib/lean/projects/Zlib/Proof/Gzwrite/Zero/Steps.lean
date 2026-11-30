import Zlib.Proof.Gzwrite.Zero.WitStep

/-! # `gz_zero`: state predicates and the local store steps (`Zlib.Proof.GzwriteZeroSteps`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

/-- Memory facts and the coherent step from the loop entry. -/
def GzwZB (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (gz : BlockId) (mm : Mem) (osm : OSState)
    (sz : Nat) (ib : BlockId) (m : Mem) (os : OSState) : Prop :=
  GzwZeroMem prog gz mm m sz ib ∧ GzwZeroWit prog gEnv m0 os0 gz mm osm m os ib

def GzwInInit (m : Mem) (ib : BlockId) (k : Nat) : Prop :=
  ∀ blk, m.blocks ib = some blk → ∀ j < k, ∃ u : UInt8, blk.bytes j = .byte u

theorem gzw_wit_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {gz : BlockId} {mm : Mem} {osm : OSState} {m : Mem} {os : OSState} {ib : BlockId}
    (W : GzwZeroWit prog gEnv m0 os0 gz mm osm m os ib) :
    ∃ gw, gw.gzBid = gz ∧ gw.in? = some ib ∧ GzWriteStepPreCore false prog gEnv m0 os0 m os gw := by
  obtain ⟨⟨gwM, hgM, hpM⟩, W2⟩ := W
  obtain ⟨gw, hg, hin, F⟩ := W2 gwM hgM hpM
  exact ⟨gw, hg, hin, gzw_pre_of_post F.1⟩

theorem gzw_gzstate_field_skip {fld : String} {fd : FieldDesc} (hf : gzStateSchema.field? fld = some fd)
    (hne : fld ≠ "skip") : fd.off + fd.sz ≤ 112 ∨ 120 ≤ fd.off := by
  obtain ⟨hmem, hnm⟩ := StructSchema.field?_mem hf
  simp only [gzStateSchema, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact Or.inl (by decide) | exact Or.inr (by decide) | exact absurd hnm.symm hne

theorem gzw_gzstate_field_ge24 {fld : String} {fd : FieldDesc} (hf : gzStateSchema.field? fld = some fd)
    (hne : fld ≠ "x") : 24 ≤ fd.off := by
  obtain ⟨hmem, hnm⟩ := StructSchema.field?_mem hf
  simp only [gzStateSchema, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact (by decide) | exact absurd hnm.symm hne

/-- `gzFile_s` fields across an effect on `gz` with ranges starting at `lo₀` or later. -/
theorem gzw_readField_x_of_eff {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m m1 : Mem} {os : OSState} {mr : List (BlockId × Nat × Nat)} {gz : BlockId} {blk : Block}
    (E : OSLocalEffect m m1 os os mr (fun _ => False) (fun _ => False) (fun _ => False))
    (hb : m.blocks gz = some blk) (hne : gz ≠ os.errnoBlk) :
    ((∀ r ∈ mr, r.1 = gz → 16 ≤ r.2.1) → ∀ fld, (fld = "have" ∨ fld = "next") →
      readField? prog.tags m1 (.ptr gz 0) "gzFile_s" fld = readField? prog.tags m (.ptr gz 0) "gzFile_s" fld) ∧
    ((∀ r ∈ mr, r.1 = gz → 24 ≤ r.2.1) →
      readField? prog.tags m1 (.ptr gz 0) "gzFile_s" "pos" = readField? prog.tags m (.ptr gz 0) "gzFile_s" "pos") := by
  have h8 : sizeofTy prog.tags (.typedef "z_off64_t" (.int .i64)) = 8 := by
    rw [← sizeofTy_unqual]; show sizeofTy prog.tags (.int .i64) = 8; rw [sizeofTy_int]; rfl
  have e0 : (Int64.ofInt ((0 : Int64).toInt + ((0 : Nat) : Int))).toInt.toNat = 0 := by decide
  have e8 : (Int64.ofInt ((0 : Int64).toInt + ((8 : Nat) : Int))).toInt.toNat = 8 := by decide
  have e16 : (Int64.ofInt ((0 : Int64).toInt + ((16 : Nat) : Int))).toInt.toNat = 16 := by decide
  refine ⟨fun hd fld hfld => ?_, fun hd => ?_⟩
  · rcases hfld with rfl | rfl
    · exact readField?_eq_of_osLocalEffect_ranges E hb hne id (fun _ => rfl)
        (by rw [h.base.prog_tags_eq]; exact fieldLayout_gzFile_s_have) (by decide)
        (fun r hr hrb => Or.inr (by rw [e0, sizeofTy_int]; have := hd r hr hrb; exact Nat.le_trans (by decide) this))
    · exact readField?_eq_of_osLocalEffect_ranges E hb hne id (fun _ => rfl)
        (by rw [h.base.prog_tags_eq]; exact fieldLayout_gzFile_s_next) (by decide)
        (fun r hr hrb => Or.inr (by rw [e8, sizeofTy_ptr]; exact hd r hr hrb))
  · exact readField?_eq_of_osLocalEffect_ranges E hb hne id (fun _ => rfl)
      (by rw [h.base.prog_tags_eq]; exact fieldLayout_gzFile_s_pos) (by decide)
      (fun r hr hrb => Or.inr (by rw [e16, h8]; exact hd r hr hrb))

end Zlib.Proof
