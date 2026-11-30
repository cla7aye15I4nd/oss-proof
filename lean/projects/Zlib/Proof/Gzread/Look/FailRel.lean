import Zlib.Proof.Gzread.Look.InvS0A
import Zlib.Proof.Gzread.Look.AfterFree

/-! # `gz_look`, failed `inflateInit2`: the state after both `free`s and `state->size = 0`
(`Zlib.Proof.GzreadLookFailRel`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzrFailRanges (gz : BlockId) : List (BlockId × Nat × Nat) := [(gz, 40, 44), (gz, 48, 64), (gz, 136, 248)]

/-- Relative to the entry memory: only `size`, `in`/`out` and the embedded `z_stream` bytes of the
`gz_state` block changed, `size` reads `0` again and `avail_in` is unchanged. -/
def GzrLookFailRel (tags : TypeEnv) (m : Mem) (os : OSState) (gz : BlockId) (m2 : Mem) (os2 : OSState) : Prop :=
  os2 = os ∧ OSLocalEffect m m2 os os (gzrFailRanges gz) (fun _ => False) (fun _ => False) (fun _ => False) ∧
  readNatField? tags m2 (.ptr gz 0) "gz_state" "size" = some 0 ∧
  readField? tags m2 (.ptr gz 136) "z_stream_s" "avail_in" = readField? tags m (.ptr gz 136) "z_stream_s" "avail_in"

theorem gzr_readField_presR {tags : TypeEnv} {m m' : Mem} {os os' : OSState} {b : BlockId} {blk : Block}
    {mr : List (BlockId × Nat × Nat)} {a f : BlockId → Prop}
    (E : OSLocalEffect m m' os os' mr (fun _ => False) a f) (hb : m.blocks b = some blk)
    (hne : b ≠ os.errnoBlk) (hnf : ¬ f b) (hse : os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk)
    {schema : StructSchema} {st : String} (hty : schema.ty = .structTy st)
    (hcomp : StructSchemaComplete tags schema) (hok : StructLayoutOK tags schema)
    {off : Int64} {base : Nat} (hoff : off.toInt = base) (hsmall : base + schema.size < 2 ^ 62) {fld : String}
    (hdisj : ∀ fd ∈ schema.fields, fd.name = fld → ∀ r ∈ mr, r.1 = b → r.2.2 ≤ base + fd.off ∨ base + fd.off + fd.sz ≤ r.2.1) :
    readField? tags m' (.ptr b off) st fld = readField? tags m (.ptr b off) st fld := by
  unfold readField?
  cases hfl : fieldLayout? tags (.structTy st) fld with
  | none => rfl
  | some p =>
    obtain ⟨foff, fty⟩ := p
    obtain ⟨fd, hmem, hname, rfl, rfl⟩ := hcomp fld foff fty (by rw [hty]; exact hfl)
    have hsz := (hok.fieldSizesAligns fd hmem).1
    have hlt := (hok.fieldMeta hmem).2.1
    have h0 : (Int64.ofInt (off.toInt + fd.off)).toInt = base + fd.off := by
      rw [hoff]; exact int64_ofInt_toInt (by omega) (by omega)
    have h1 : (Int64.ofInt (off.toInt + fd.off)).toInt.toNat = base + fd.off := by rw [h0]; omega
    simp only [bind, Option.bind]
    refine readVal_eq_of_osLocalEffect_ranges E hb hne hnf hse (by rw [h0]; omega) fun r hr hrb => ?_
    rw [h1, hsz]; exact hdisj fd hmem hname r hr hrb

theorem gzr_failRel_fields {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m m2 : Mem} {os : OSState} {gz : BlockId} {gblk : Block}
    (E : OSLocalEffect m m2 os os (gzrFailRanges gz) (fun _ => False) (fun _ => False) (fun _ => False))
    (hgb : m.blocks gz = some gblk) (hne : gz ≠ os.errnoBlk) :
    (∀ fld, fld ≠ "in" → fld ≠ "out" → fld ≠ "strm" → fld ≠ "size" →
      readField? prog.tags m2 (.ptr gz 0) "gz_state" fld = readField? prog.tags m (.ptr gz 0) "gz_state" fld) ∧
    (∀ fld, readField? prog.tags m2 (.ptr gz 0) "gzFile_s" fld = readField? prog.tags m (.ptr gz 0) "gzFile_s" fld) := by
  refine ⟨fun fld h1 h2 h3 h4 => ?_, fun fld => ?_⟩
  · refine gzr_readField_presR E hgb hne id (fun _ => rfl) rfl (gzStateSchemaComplete_of_init h)
      (gzStateLayoutOK_of_init h) (off := 0) (base := 0) rfl (by decide) (fun fd hmem hname r hr _ => ?_)
    have hall : gzStateSchema.fields.all
        (fun f => f.name == "in" || f.name == "out" || f.name == "strm" || f.name == "size" ||
          decide ((44 ≤ f.off ∨ f.off + f.sz ≤ 40) ∧ (64 ≤ f.off ∨ f.off + f.sz ≤ 48) ∧
            (248 ≤ f.off ∨ f.off + f.sz ≤ 136))) = true := by decide
    have := List.all_eq_true.mp hall fd hmem
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rcases this with (((h5 | h5) | h5) | h5) | ⟨c1, c2, c3⟩
    · exact absurd (hname.symm.trans h5) h1
    · exact absurd (hname.symm.trans h5) h2
    · exact absurd (hname.symm.trans h5) h3
    · exact absurd (hname.symm.trans h5) h4
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega
  · refine gzr_readField_presR E hgb hne id (fun _ => rfl) rfl (h.base.prog_tags_eq ▸ gzFileSchemaComplete)
      (h.base.prog_tags_eq ▸ gzFileLayoutOK) (off := 0) (base := 0) rfl (by decide) (fun fd hmem _ r hr _ => ?_)
    have hall : gzFileSchema.fields.all (fun f => decide (f.off + f.sz ≤ 40)) = true := by decide
    have := of_decide_eq_true (List.all_eq_true.mp hall fd hmem)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega

theorem gzr_stepPre_failRel {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {os : OSState} {gw : GzWitness} {m2 : Mem} {os2 : OSState}
    (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    (hs0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0)
    (R : GzrLookFailRel prog.tags m os gw.gzBid m2 os2) :
    GzReadStepPre prog gEnv m0 os0 m2 os2 gw := by
  obtain ⟨hos2, E, hs2, hAI⟩ := R
  subst hos2
  obtain ⟨gblk, hgb, _⟩ := hstep.2.1.2.1
  have hgzmem : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hgz0 := hstep.2.2.2.1 gw.gzBid hgzmem
  have herr : os2.errnoBlk = os0.errnoBlk := hstep.1.2.2.errnoBlkEq
  have hne : gw.gzBid ≠ os2.errnoBlk := by rw [herr]; exact hgz0.2
  obtain ⟨hGS, hGF⟩ := gzr_failRel_fields h E hgb hne
  have hTb : ∀ b, b ≠ gw.gzBid → ¬ TouchesBlock (gzrFailRanges gw.gzBid) b := by
    rintro b hb ⟨r, hr, hrb⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact hb hrb.symm
  have hkeep : ∀ b, b ≠ gw.gzBid → (m.blocks b).isSome = true → b ≠ os2.errnoBlk → m2.blocks b = m.blocks b :=
    fun b hb hs he => E.2.2.2.2.1 b hs (hTb b hb) id id he (fun _ => rfl)
  have hinv := GzStateInvBase.gzr_of_gzMut_size0A
    (fun b hb hbg hs => hkeep b hbg hs (by rw [herr]; exact (hstep.2.2.2.1 b hb).2))
    (fun blk hb => by
      obtain ⟨b', h1, h2, _⟩ := E.2.2.2.2.2.1 gw.gzBid blk hb hne
        (Or.inl ⟨(gw.gzBid, 40, 44), by simp, rfl⟩) id (fun _ => rfl)
      exact ⟨b', h1, h2⟩)
    hGS hGF hAI hs2 hs0 hstep.2.1
  have hnt : ∀ b, (m0.blocks b).isSome = true → ¬ TouchesBlock (gzrFailRanges gw.gzBid) b := by
    intro b hm0 ht
    refine hTb b (fun he => ?_) ht
    subst he; have h1 := hgz0.1; rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm0; cases hm0
  refine ⟨OSLocalEffect.to_libGlobalsOk hstep.1 E (fun b hm0 _ => ⟨hnt b hm0, id, id, fun _ => rfl⟩) (fun _ => rfl),
    hinv, readIntField?_of_field_eq (hGS "mode" (by decide) (by decide) (by decide) (by decide)) hstep.2.2.1,
    hstep.2.2.2.1, fun b hb => ?_, fun size hs hpos => ?_⟩
  · obtain ⟨h1, h2, h3, blk, hblk, hk, hpm⟩ := hstep.2.2.2.2.1 b hb
    exact ⟨h1, h2, h3, blk, (hkeep b (fun he => h1 (he ▸ hgzmem)) (by rw [hblk]; rfl) h3).trans hblk, hk, hpm⟩
  · rw [hs2] at hs; cases hs; exact absurd hpos (Nat.lt_irrefl 0)

end Zlib.Proof.Gzread
