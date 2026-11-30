import Zlib.Proof.Deflate.Stored.SlideE

/-!
# `deflate_stored` C1 slide end: field and window frames (`Zlib.Proof.DeflateStoredSlideF`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- Every other `internal_state` field read is unchanged across a mutation of one field's byte range. -/
theorem ds_rf_frame {tags : TypeEnv} {m m' : Mem} {b : BlockId} {vals : FieldVals} {f0 : FieldDesc} {fld : String}
    (hs : StructAt tags m b 0 internalStateSchema true vals)
    (hcs : StructSchemaComplete tags internalStateSchema)
    (hf0 : f0 ∈ internalStateSchema.fields) (hne : fld ≠ f0.name)
    (hmut : MemMutRange m m' b f0.off (f0.off + f0.sz)) :
    readField? tags m' (.ptr b 0) "internal_state" fld = readField? tags m (.ptr b 0) "internal_state" fld := by
  unfold readField?
  rw [show (CTy.structTy "internal_state") = internalStateSchema.ty from rfl]
  cases hfl : fieldLayout? tags internalStateSchema.ty fld with
  | none => rfl
  | some p =>
    obtain ⟨foff, fty⟩ := p
    obtain ⟨f, hmem, hname, hoff, hty⟩ := hcs fld foff fty hfl
    subst hoff hty
    dsimp only [bind, Option.bind]
    rcases hs.cell with ⟨blk, hb, _, hin, _⟩
    have hblk_in := inBounds_iff.mp hin
    have h0 : (0 : Int64).toInt = 0 := rfl
    simp only [h0] at hblk_in
    have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
    have hdisj := hs.layoutOK.pairwise_disjoint hf0 hmem (by rw [hname]; exact Ne.symm hne)
    obtain ⟨_, hle_f, _, _⟩ := hs.layoutOK.fieldMeta hmem
    obtain ⟨_, hle_fd, _, _⟩ := hs.layoutOK.fieldMeta hf0
    obtain ⟨hsz_f, _⟩ := hs.layoutOK.fieldSizesAligns f hmem
    rw [ds_i64_zero_add f.off]
    have hto := int64_ofNat_toInt_dw (n := f.off) (by omega)
    exact ds_readVal_memMut hmut hb (by rw [hto]; omega) (by rw [hto, Int.toNat_natCast, hsz_f]; omega)
      (by rw [hto, Int.toNat_natCast, hsz_f]; omega)

/-- The slide copy `zmemcpy(window, window + w_size, strstart)`: footprint and initialized bytes. -/
theorem ds_slide_mc {m m' : Mem} {os os' : OSState} {w : BlockId} {wblk : Block} {wsz ss hw : Nat}
    (hpost : MemcpyPost m os [.ptr w (Int64.ofNat 0), .ptr w (Int64.ofNat wsz),
      .int .u64 (BitVec.ofNat 64 ss)] (.ptr w (Int64.ofNat 0)) m' os')
    (hwb : m.blocks w = some wblk) (hsz : wsz + ss ≤ wblk.size)
    (hbytes : ∀ j < ss, ∃ u, wblk.bytes (wsz + j) = .byte u)
    (hold : ∀ j < hw, ∃ u : UInt8, wblk.bytes j = .byte u) :
    os' = os ∧ MemMutRange m m' w 0 ss ∧
      ∃ wblk2, m'.blocks w = some wblk2 ∧ BlockMetaEq wblk wblk2 ∧
        ∀ j < hw, ∃ u : UInt8, wblk2.bytes j = .byte u := by
  obtain ⟨bd, bs, od, os_, n, hargs, _, hos, hnext, hother, hwr⟩ := hpost
  injection hargs with e0 t1; injection e0 with e_bd e_od
  injection t1 with e1 t2; injection e1 with e_bs e_os
  injection t2 with e2 _; have e_n := eq_of_heq (Val.int.inj e2).2
  subst bd od bs os_ n
  have hszlt := wblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hn : (BitVec.ofNat 64 ss).toNat = ss := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hto := int64_ofNat_toInt_dw (n := wsz) (by omega)
  have hto0 : (Int64.ofNat 0).toInt = 0 := rfl
  have hin : Mem.inBounds wblk (Int64.ofNat wsz) ss = true :=
    inBounds_iff.mpr ⟨by rw [hto]; omega, by rw [hto, Int.toNat_natCast]; omega⟩
  have hrd := readBytes_of_bounds hwb hin
  obtain ⟨wblk2, hwb2, hwa⟩ := hwr wblk _ hwb (by rw [hn]; exact hrd)
  obtain ⟨hmm, _, hkeep⟩ := memcpy_post_facts (lenN := ss) (by simp) (fun j hj => by
      obtain ⟨u, hu⟩ := hbytes j hj
      refine ⟨u, ?_⟩
      simp only [List.getElem?_map, List.getElem?_range, hj, hto, Int.toNat_natCast, Option.map_some, hu]) hwb
    (inBounds_iff.mpr ⟨by rw [hto0]; omega, by rw [hto0]; simp; omega⟩) hnext hother hwb2 hwa
  rw [hto0, show ((0 : Int)).toNat = 0 from rfl, Nat.zero_add] at hmm
  obtain ⟨b', hb', hmeta, _⟩ := hmm.2.2 wblk hwb
  rw [hwb2] at hb'; cases hb'
  exact ⟨hos, hmm, wblk2, hwb2, hmeta, hkeep hw hold⟩

end Zlib.Proof
