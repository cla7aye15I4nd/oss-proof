import Zlib.Proof.Gzread.Look.ResetRel
import Zlib.Proof.Gzread.Look.Top.Top11

/-! # `gz_look`: `GzLookDJTailPost` (the `inflateReset` tail) against the pre-tied post `GzrLookAt`
(`Zlib.Proof.GzreadLookResetTail`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_gzState_m1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (hI : InitLibzAllProps prog gEnv m0 os0)
    {m m1 : Mem} {os : OSState} {gz : BlockId} {blk : Block}
    (hpr : PreservesOutsideRange m m1 gz 136 112) (hb : m.blocks gz = some blk) (hne : gz ≠ os.errnoBlk)
    {fld : String} (hfld : fld ≠ "strm") :
    readField? prog.tags m1 (.ptr gz 0) "gz_state" fld = readField? prog.tags m (.ptr gz 0) "gz_state" fld := by
  obtain ⟨mA, hmA, hmAb⟩ := gzr_por_mut hpr (by decide)
  have hdec : (136 : Int64).toInt.toNat = 136 := by decide
  rw [hdec] at hmA
  rw [readField?_congr_block prog.tags hmAb.symm,
    gzr_rf_mut hmA hb hne rfl (gzStateSchemaComplete_of_init hI) (gzStateLayoutOK_of_init hI) (base := 0) (by decide)
      (by decide) (fun fd hmem hname => ?_)]
  have hall : gzStateSchema.fields.all (fun f => f.name == "strm" ||
      decide (248 ≤ f.off ∨ f.off + f.sz ≤ 136)) = true := by decide
  have := List.all_eq_true.mp hall fd hmem
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  rcases this with e | e
  · exact absurd (hname.symm.trans e) hfld
  · omega

theorem gzr_readInt_of_structAt {tags : TypeEnv} {m : Mem} {gz : BlockId} {vals : FieldVals} {fld : String}
    {fd : FieldDesc} {v : BitVec 32}
    (hs : StructAt tags m gz 0 gzStateSchema true vals) (hf : gzStateSchema.field? fld = some fd)
    (hv : vals fld = some (.int .i32 v)) :
    readIntField? tags m (.ptr gz 0) "gz_state" fld = some v.toInt := by
  unfold readIntField?; rw [gzL_structAt_readField? hs rfl hf hv]; rfl

theorem gzr_lookDJTail_of_reset {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {contracts : ContractEnv} {R : Val → Mem → OSState → Prop}
    {m : Mem} {os : OSState} {gw : GzWitness} {sz : Nat}
    (hc : ∀ c, contracts "inflateReset" = some c → ∀ args rv m1 os1, c.post m os args rv m1 os1 →
      FrozenInflateResetPost prog gEnv m0 os0 m os args rv m1 os1)
    (hR : ∀ ret m4 os4, GzrLookAt prog gEnv m0 os0 m os [.ptr gw.gzBid 0] ret m4 os4 → R ret m4 os4)
    (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    (hszF : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz) :
    GzLookDJTailPost prog contracts R m os gw.gzBid := by
  intro c hc0 rv m1 os1 hpost
  have hpo := hc c hc0 _ rv m1 os1 hpost
  have hI := hstep.1.1
  have h136 : (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) = (136 : Int64) := by decide
  have hpo' := hpo
  rw [h136] at hpo'
  obtain ⟨⟨_, _, _, sP, sb, soff, _, _, hargs, hsp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpor, _⟩, _⟩ := hpo'
  simp only [List.cons.injEq, and_true] at hargs
  subst hargs; cases hsp
  have hgzmem : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ := hstep.2.1.2.1
  have hne_err : gw.gzBid ≠ os.errnoBlk := by rw [hstep.1.2.2.errnoBlkEq]; exact (hstep.2.2.2.1 _ hgzmem).2
  obtain ⟨g1, hg1, e1, e2, e3, e4, _⟩ := hpor.1 gzb hgzb
  have hrw1 : HeapRwBlock m1 gw.gzBid 248 8 := ⟨g1, hg1, e4.trans hgzk, e3.trans hgzp, e1 ▸ hgzs, e2 ▸ hgza⟩
  obtain ⟨plen, _, _, hpath⟩ := hstep.2.1.2.2.1
  have hpath1 := (gzr_gzState_m1 hI hpor hgzb hne_err (fld := "path") (by decide)).trans hpath
  obtain ⟨j, hj⟩ := gzr_junk_of_inv hstep.2.1 hstep.2.2.1
  have hj1 : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "junk" = some j := by
    unfold readIntField? at hj ⊢; rw [gzr_gzState_m1 hI hpor hgzb hne_err (by decide)]; exact hj
  obtain ⟨fdj, hfj⟩ : ∃ fd, gzStateSchema.field? "junk" = some fd := ⟨_, by gz_schema_field_tac⟩
  have hfjt : fdj.ty.unqual = .int .i32 := by
    have := hfj; simp [gzStateSchema, StructSchema.field?] at this; subst this; rfl
  obtain ⟨_, _, hrdj⟩ := readVal_i32_of_readIntField?_schema (gzStateLayoutOK_of_init hI) rfl hfj hfjt hj1
  have hs1 := (gzState_to_structAt_empty hI hrw1 hpath1).withField hfj hrdj
  refine ⟨_, BitVec.ofInt IntKind.i32.bits j, hs1, by simp [FieldVals.set], fun m4 vals4 hs4 hv4 hmut => hR _ _ _ ?_⟩
  have HS : readIntField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "direct" = some 0 ∧
      readIntField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "how" = some 2 ∧
      (∃ j, readIntField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "junk" = some j ∧ -1 ≤ j ∧ j ≤ 1) := by
    subst hv4
    refine ⟨gzr_readInt_of_structAt (fld := "direct") (v := BitVec.ofInt 32 0) hs4 (by gz_schema_field_tac)
        (by simp [FieldVals.set]),
      gzr_readInt_of_structAt (fld := "how") (v := BitVec.ofInt 32 2) hs4 (by gz_schema_field_tac)
        (by simp [FieldVals.set]), ?_⟩
    refine ⟨_, gzr_readInt_of_structAt (fld := "junk")
      (v := if decide ((BitVec.ofInt IntKind.i32.bits j).toInt ≠ (BitVec.ofInt 32 (-1)).toInt) = true then 1 else 0)
      hs4 (by gz_schema_field_tac) (by simp only [FieldVals.set, show (("junk" : String) == "direct") = false by decide,
        show (("junk" : String) == "junk") = true by decide, Bool.false_eq_true, ite_false, ite_true]; rfl), ?_⟩
    split <;> decide
  obtain ⟨iw, iw', Rl⟩ := gzr_resetRel_of_post hstep hszF hpos hpo hmut HS
  exact gzr_lookAt_of_reset hstep hszF hpos Rl

end Zlib.Proof.Gzread
