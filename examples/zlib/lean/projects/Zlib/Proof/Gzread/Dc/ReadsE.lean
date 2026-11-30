import Zlib.Proof.Gzread.Dc.Back

/-! # `gz_decomp`: the reads of `GzdOblE` from the step precondition (`Zlib.Proof.GzreadDcReadsE`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_readsE {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    {sz : Nat} (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz) :
    ∃ vals zvals j msgv, StructAt prog.tags m gw.gzBid 0 gzStateSchema true vals ∧
      vals "junk" = some (.int .i32 (BitVec.ofInt 32 j)) ∧ -2 ^ 31 ≤ j ∧ j < 2 ^ 31 ∧
      StructAt prog.tags m gw.gzBid gzdZ zStreamSchema true zvals ∧
      readField? prog.tags m (.ptr gw.gzBid gzdZ) "z_stream_s" "msg" = some msgv ∧
      (msgv = .null ∨ ∃ mb, msgv = .ptr mb 0) := by
  obtain ⟨_, hinv, hmode, _, _, _⟩ := hstep
  have hinv0 := hinv
  rcases hinv with ⟨_, hgzb, ⟨_, _, _, hpath_f⟩, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    r1, _, r3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c14, _⟩
  rw [hmode] at r1; cases r1
  rw [hsz] at r3; cases r3
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsmsg, _, _⟩ := c14 ⟨hpos, rfl⟩
  obtain ⟨j, hj, _⟩ := gzd_junk_range hinv0 hmode
  obtain ⟨g1, g2, grv⟩ := readVal_i32_of_readIntField?_schema (gzStateLayoutOK_of_init h) rfl
    (by gz_schema_field_tac : gzStateSchema.field? "junk" = some _) rfl hj
  have hs0 := gzState_to_structAt_empty h hgzb hpath_f
  have hsat := hs0.withField (by gz_schema_field_tac : gzStateSchema.field? "junk" = some _) grv
  have hz := gzStrm_structAt h hs0
  obtain ⟨smsg, hsm, hsh⟩ := hsmsg
  refine ⟨_, _, j, smsg, hsat, FieldVals.set_self _ _ _, g1, g2, by rw [gzdZ, gzd_h136]; exact hz,
    by rw [gzdZ, gzd_h136]; exact hsm, ?_⟩
  rcases hsh with h0 | ⟨mb, _, rfl, _⟩
  · exact Or.inl h0
  · exact Or.inr ⟨mb, rfl⟩

end Zlib.Proof.GzreadDc
