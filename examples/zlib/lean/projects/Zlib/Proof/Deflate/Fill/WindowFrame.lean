import Zlib.Proof.Deflate.Fill.WindowSlidePre

/-!
# `fill_window`: frame lemmas for the `internal_state` block (`Zlib.Proof.DeflateFillWindowFrame`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- The `internal_state` fields that `fill_window` writes. -/

theorem fw_changed_ranges : ∀ f ∈ internalStateSchema.fields, f.name ∈ fwChanged →
    128 ≤ f.off ∧ (f.off + f.sz ≤ 184 ∨ 5932 ≤ f.off) := by
  decide

theorem fw_fields_disjoint : ∀ g ∈ internalStateSchema.fields, g.name ∉ fwChanged →
    ∀ f ∈ internalStateSchema.fields, f.name ∈ fwChanged → g.off + g.sz ≤ f.off ∨ f.off + f.sz ≤ g.off := by
  decide

theorem fw_fields_off_lt : ∀ f ∈ internalStateSchema.fields, f.off < 6000 := by decide

theorem fw_int64_ofInt_nat (n : Nat) : Int64.ofInt ((0 : Int64).toInt + (n : Int)) = Int64.ofNat n := by
  rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]
  exact congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 n)

/-- Frame for the `internal_state` block: fields outside `fwChanged` and raw bytes in `[184, 5932)` are
unchanged when the struct bytes outside `w ⊆ fwChanged` agree. -/
theorem fw_stFrame {tags : TypeEnv} {m m' : Mem} {st : BlockId} {w : List String} {blk0 blk : Block}
    (hok : StructLayoutOK tags internalStateSchema) (hcomp : StructSchemaComplete tags internalStateSchema)
    (hbo : StBytesOutside m m' st 0 internalStateSchema w) (hw : ∀ x ∈ w, x ∈ fwChanged)
    (hb0 : m.blocks st = some blk0) (hb : m'.blocks st = some blk) :
    (∀ g, g ∉ fwChanged →
      readField? tags m' (.ptr st 0) "internal_state" g = readField? tags m (.ptr st 0) "internal_state" g) ∧
    (∀ (offN : Nat) (ty : CTy), 184 ≤ offN → offN + sizeofTy tags ty ≤ 5932 →
      Sem.readVal tags m' st (Int64.ofNat offN) ty = Sem.readVal tags m st (Int64.ofNat offN) ty) := by
  refine ⟨fun g hg => ?_, fun offN ty h1 h2 => ?_⟩
  · unfold readField?
    rw [show (CTy.structTy "internal_state") = internalStateSchema.ty from rfl]
    cases hfl : fieldLayout? tags internalStateSchema.ty g with
    | none => rfl
    | some p =>
      obtain ⟨foff, fty⟩ := p
      obtain ⟨fd, hmem, hname, hoff, hty⟩ := hcomp g foff fty hfl
      subst hoff hty
      dsimp only [bind, Option.bind]
      rw [fw_int64_ofInt_nat]
      have hsz := (hok.fieldSizesAligns fd hmem).1
      refine StBytesOutside.readVal_disjoint_zero hb0 hb hbo (by have := fw_fields_off_lt fd hmem; omega) ?_
      intro f hf hfw
      rw [hsz]
      exact fw_fields_disjoint fd hmem (hname ▸ hg) f hf (hw _ hfw)
  · refine StBytesOutside.readVal_disjoint_zero hb0 hb hbo (by omega) ?_
    intro f hf hfw
    have := fw_changed_ranges f hf (hw _ hfw)
    omega

end Zlib.Proof
