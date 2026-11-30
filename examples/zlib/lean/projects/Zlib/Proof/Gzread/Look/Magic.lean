import Zlib.Proof.Gzread.Look.ResetTail
import Zlib.Proof.Gzread.Look.Top.Top12

/-! # `gz_look`: the gzip-magic branch `inflateReset(strm); how = GZIP; junk = 0; direct = 0; return 0;`
against the pre-tied post (`Zlib.Proof.GzreadLookMagic`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_lookResetPost_of_reset {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {contracts : ContractEnv} {K : ContPost}
    {m : Mem} {os : OSState} {gw : GzWitness} {sz : Nat}
    (hc : ∀ c, contracts "inflateReset" = some c → ∀ args rv m1 os1, c.post m os args rv m1 os1 →
      FrozenInflateResetPost prog gEnv m0 os0 m os args rv m1 os1)
    (hR : ∀ ret m4 os4, GzrLookAt prog gEnv m0 os0 m os [.ptr gw.gzBid 0] ret m4 os4 → K.onReturn ret m4 os4)
    (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    (hszF : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz) :
    GzLookResetPost prog contracts K m os gw.gzBid := by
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
  have hs1 := gzState_to_structAt_empty hI hrw1 hpath1
  refine ⟨_, hs1, fun m4 vals4 hs4 hv4 hmut => hR _ _ _ ?_⟩
  have HS : readIntField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "direct" = some 0 ∧
      readIntField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "how" = some 2 ∧
      (∃ j, readIntField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "junk" = some j ∧ -1 ≤ j ∧ j ≤ 1) := by
    subst hv4
    refine ⟨gzr_readInt_of_structAt (fld := "direct") (v := BitVec.ofInt 32 0) hs4 (by gz_schema_field_tac)
        (by simp [FieldVals.set]),
      gzr_readInt_of_structAt (fld := "how") (v := BitVec.ofInt 32 2) hs4 (by gz_schema_field_tac)
        (by simp [FieldVals.set]), ?_⟩
    exact ⟨_, gzr_readInt_of_structAt (fld := "junk") (v := BitVec.ofInt 32 0) hs4 (by gz_schema_field_tac)
      (by simp only [FieldVals.set, show (("junk" : String) == "direct") = false by decide,
        show (("junk" : String) == "junk") = true by decide, Bool.false_eq_true, ite_false, ite_true]), by decide, by decide⟩
  obtain ⟨iw, iw', Rl⟩ := gzr_resetRel_of_post hstep hszF hpos hpo hmut HS
  exact gzr_lookAt_of_reset hstep hszF hpos Rl

end Zlib.Proof.Gzread
