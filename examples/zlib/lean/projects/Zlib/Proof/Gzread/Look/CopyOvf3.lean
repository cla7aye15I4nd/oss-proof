import Zlib.Proof.Gzread.Look.CopyOvf2

/-! # `gz_look` raw copy, overflow branch: `GzrLookCopyOvfObl` discharged
(`Zlib.Proof.GzreadLookCopyOvf3`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_lookCopyOvfObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {c2 : CallContract} {K : ContPost} {m : Mem} {os : OSState} {gw : GzWitness} {ob : BlockId} {sz a : Nat}
    (hc2 : (∀ mm args, GzErrorCorePre prog gEnv m0 os0 mm os args → c2.pre mm os args) ∧
      ∀ mm oo args rv m' os', c2.post mm oo args rv m' os' → GzErrorCorePost prog gEnv m0 os0 mm oo args rv m' os')
    (hk : ∀ rv m6 os6, GzrLookAt prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m6 os6 → K.onReturn rv m6 os6)
    (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    (hszF : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hout : gw.out? = some ob)
    (hhave0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0)
    (hhow0 : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "how" = some 0) (hasz : a ≤ sz) :
    GzrLookCopyOvfObl prog c2 K m os gw ob a := by
  intro m1 m2 m3 m4 r hm1 hnx1 hm2 hbyA hm3 hm4 hhv4 hlt hbnd3 hsz sb hle base
  have hI := hstep.1.1
  have hgzmem : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hnd := hstep.2.1.1
  have hgo : gw.gzBid ≠ ob := gzr_ne_out_pre hnd hout (by simp)
  have hne : gw.gzBid ≠ os.errnoBlk := by rw [hstep.1.2.2.errnoBlkEq]; exact (hstep.2.2.2.1 _ hgzmem).2
  obtain ⟨gzb, hgzb, _⟩ := hstep.2.1.2.1
  have e2 : m2.blocks gw.gzBid = m1.blocks gw.gzBid := hm2.2.1 _ hgo
  obtain ⟨b1, hb1, _⟩ := hm1.2.2 gzb hgzb
  have hb3 : m3.blocks gw.gzBid = some b1 := (hm3.2 _).trans (e2.trans hb1)
  have hFC := hI.base.prog_tags_eq ▸ gzFileSchemaComplete
  have hFL := hI.base.prog_tags_eq ▸ gzFileLayoutOK
  -- reads at `m4` versus `m` (fields avoiding `[0,16)`)
  have hX : ∀ {schema : StructSchema} {st : String} {off : Int64} {base : Nat} {fld : String},
      schema.ty = .structTy st → StructSchemaComplete prog.tags schema → StructLayoutOK prog.tags schema →
      off.toInt = base → base + schema.size < 2 ^ 62 → (∀ fd ∈ schema.fields, fd.name = fld → 16 ≤ base + fd.off) →
      readField? prog.tags m4 (.ptr gw.gzBid off) st fld = readField? prog.tags m (.ptr gw.gzBid off) st fld :=
    fun hty hc hok hoff hsm hd => by
      rw [gzr_rf_mut hm4 hb3 hne hty hc hok hoff hsm (fun fd h1 h2 => Or.inl (by have := hd fd h1 h2; omega)),
        readField?_congr_block prog.tags (hm3.2 _), readField?_congr_block prog.tags e2,
        gzr_rf_mut hm1 hgzb hne hty hc hok hoff hsm (fun fd h1 h2 => Or.inl (hd fd h1 h2))]
  -- the step precondition at `m2` and at `m4`
  have st2 := gzr_stepPre_copyHead hstep hszF hpos hout hhave0 hhow0 hm1 hnx1 hm2
  have hGall : gzStateSchema.fields.all (fun f => f.name == "x" || decide (16 ≤ f.off)) = true := by decide
  have hG2 : ∀ fld, fld ≠ "x" → readField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" fld =
      readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld := fun fld h1 => by
    rw [readField?_congr_block prog.tags e2, gzr_rf_mut hm1 hgzb hne rfl (gzStateSchemaComplete_of_init hI)
      (gzStateLayoutOK_of_init hI) (base := 0) (by decide) (by decide) (fun fd hmem hname => ?_)]
    have := List.all_eq_true.mp hGall fd hmem
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rcases this with e | e
    · exact absurd (hname.symm.trans e) h1
    · exact Or.inl (by omega)
  have hF2 : ∀ fld, fld ≠ "next" → readField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" fld =
      readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" fld := fun fld h1 => by
    have hall : gzFileSchema.fields.all (fun f => f.name == "next" || decide (16 ≤ f.off ∨ f.off + f.sz ≤ 8)) = true := by
      decide
    rw [readField?_congr_block prog.tags e2, gzr_rf_mut hm1 hgzb hne rfl hFC hFL (base := 0) (by decide) (by decide)
      (fun fd hmem hname => ?_)]
    have := List.all_eq_true.mp hall fd hmem
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rcases this with e | e
    · exact absurd (hname.symm.trans e) h1
    · omega
  have hm24 : MemMutRange m2 m4 gw.gzBid 0 4 :=
    ⟨Nat.le_trans hm3.1 hm4.1, fun x hx => (hm4.2.1 x hx).trans (hm3.2 x),
      fun blk hb => hm4.2.2 blk ((hm3.2 _).trans hb)⟩
  obtain ⟨blk2, hblk2, hby2⟩ := hbyA
  have st4 := gzr_stepPre_copyHave st2 (readNatField?_of_field_eq (hG2 "size" (by decide)) hszF) hpos hout
    (readNatField?_of_field_eq (hF2 "have" (by decide)) hhave0)
    (readIntField?_of_field_eq (hG2 "how" (by decide)) hhow0) (by rw [readField?_congr_block prog.tags e2]; exact hnx1)
    (fun blk hb j hj => by rw [hblk2] at hb; cases hb; exact hby2 j (by omega)) hm24 hhv4 (by omega)
    (fun x hx => hbnd3 x (by rw [readIntField?_congr_block prog.tags (hm3.2 _)]; exact hx))
  have hob2 : ∃ blk', m2.blocks ob = some blk' ∧ ∀ j < r.toNat, ∃ u : UInt8, blk'.bytes j = .byte u :=
    ⟨blk2, hblk2, fun j hj => hby2 j (by omega)⟩
  have hposm : ∀ x, readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some x → x + (r.toNat : Int) ≤ 2 ^ 63 - 1 :=
    fun x hx => hbnd3 x (by
      rw [readIntField?_congr_block prog.tags (hm3.2 _)]
      exact readIntField?_of_field_eq (hF2 "pos" (by decide)) hx)
  refine ⟨hc2.1 _ _ (gzr_ovfPre st4 hsz sb hle base), fun rv'' m'' os'' hpost => ?_⟩
  obtain ⟨hos, ⟨hrwE, hpathE⟩, HT⟩ := gzr_lookAt_copy_ovf hstep hszF hpos hout hhave0 hhow0 hm1 hnx1 hm2 hob2 hm3 hm4
    hhv4 (by omega) hposm (hc2.2 _ _ _ _ _ _ hpost)
  subst hos
  have h136 : (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) = (136 : Int64) := by decide
  have hrwM : ∀ {mA mB : Mem} {lo hi : Nat}, HeapRwBlock mA gw.gzBid 248 8 → MemMutRange mA mB gw.gzBid lo hi →
      HeapRwBlock mB gw.gzBid 248 8 := fun ⟨g, hg, hk', hp', hs', ha'⟩ hmut => by
    obtain ⟨g', hg', hmeta, _⟩ := hmut.2.2 g hg
    exact ⟨g', hg', hmeta.2.2.2.1.trans hk', hmeta.2.2.1.trans hp', hmeta.1.symm ▸ hs', hmeta.2.1.symm ▸ ha'⟩
  have hpathM : ∀ {mA mB : Mem} {lo hi : Nat} {g : Block}, MemMutRange mA mB gw.gzBid lo hi →
      mA.blocks gw.gzBid = some g → (40 ≤ lo ∨ hi ≤ 32) →
      readField? prog.tags mA (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw.pathBid 0) →
      readField? prog.tags mB (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw.pathBid 0) :=
    fun hmut hg hlo hp => by
      rw [gzr_rf_mut hmut hg hne rfl (gzStateSchemaComplete_of_init hI) (gzStateLayoutOK_of_init hI) (base := 0)
        (by decide) (by decide) (fun fd hmem hname => ?_)]
      · exact hp
      · have hall : gzStateSchema.fields.all (fun f => f.name != "path" || decide (f.off = 32 ∧ f.sz = 8)) = true := by
          decide
        have := List.all_eq_true.mp hall fd hmem
        rw [hname] at this
        simp at this
        omega
  have hsE := gzState_to_structAt_empty hI hrwE hpathE
  refine ⟨FieldVals.empty, by rw [h136]; exact gzStrm_structAt hI hsE, fun m5 hz5 hmm5 => ?_⟩
  rw [h136] at hz5
  have hai5 : readNatField? prog.tags m5 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 :=
    gzr_readNat_of_structAt_u32 (w := BitVec.ofInt 32 0) hz5 rfl (by gz_schema_field_tac) (by simp [FieldVals.set])
  obtain ⟨gE, hgE, _⟩ := hrwE
  have hrw5 := hrwM ⟨gE, hgE, ‹_›⟩ hmm5
  have hpath5 := hpathM hmm5 hgE (Or.inl (by omega)) hpathE
  refine ⟨FieldVals.empty, gzState_to_structAt_empty hI hrw5 hpath5, fun m6 hs6 hmm6 => ?_⟩
  have hhow6 : readIntField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" "how" = some 1 := by
    unfold readIntField?
    rw [gzL_structAt_readField? (v := .int .i32 (BitVec.ofInt 32 1)) hs6 rfl (by gz_schema_field_tac)
      (by simp [FieldVals.set])]; rfl
  exact hk _ _ _ (HT m5 m6 hmm5 hai5 hmm6 hhow6)

end Zlib.Proof.Gzread
