import Zlib.Proof.Gzwrite.Wr.Decls
import Zlib.Proof.Gzwrite.Wr.W3
import Zlib.Proof.Gzwrite.Comp.VC2
import Zlib.Proof.Gzwrite.StepLocal
import Zlib.Proof.Gzwrite.StepTrans
import Zlib.Proof.Gzwrite.Api.Rest

/-! # `gz_write` body, segments 3-4 (`Zlib.Proof.GzwriteWrInit`)

Segment 3: `if (state->size == 0 && gz_init(state) == -1) return 0;` against a coherent `gz_init` spec
(`I : … GzInitPre GzInitPostC`, W1).  Segment 4: `if (state->skip && gz_zero(state) == -1) return 0;` against a
coherent `gz_zero` spec (`Zc : … GzZeroPre GzZeroPostC`).  Continuation `GzwwRest5Hyp`: from a coherent write step
`m → m2` with `0 < size` and `skip = 0`. -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Any coherent step from the entry witness, returning `r ≤ len`, meets `GzWritePostC`. -/
theorem gzww_post_of_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m' : Mem} {os os' : OSState}
    {gw gw' : GzWitness} {bufPtr : Val} {len r : BitVec 64}
    (hstep : GzWriteStepPre prog gEnv m0 os0 m os gw)
    (F : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw') (hr : r.toNat ≤ len.toNat)
    (hR : GzWriteRest prog.tags m gw.gzBid → GzWriteRest prog.tags m' gw.gzBid) :
    GzWritePostC prog gEnv m0 os0 m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len] (.int .u64 r) m' os' := by
  refine ⟨⟨⟨gw, bufPtr, len, r, gw', rfl, rfl, hr, F.1⟩, gw, bufPtr, len, gw', rfl, F⟩, fun gw1 b1 l1 hargs hs1 => ?_⟩
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨hg, rfl, hl⟩ := hargs
  have : gw1 = gw := gzww_gw_unique hs1.2.1 hstep.2.1 hg.symm hs1.2.2.1
  subst this
  exact ⟨gw', F.1.2.2.2.1, F, hR⟩

def gzwwRest4 (L : Nat → Option LoopAnn) : List AnnStmt :=
  match annotateCStmt (gzwwCfg L) gzwriteTU_fn_gz_write.body with
  | .block ss => ss.drop 5
  | _ => []

def gzwwRest5 (L : Nat → Option LoopAnn) : List AnnStmt :=
  match annotateCStmt (gzwwCfg L) gzwriteTU_fn_gz_write.body with
  | .block ss => ss.drop 6
  | _ => []

/-- Continuation after segment 3. -/
def GzwwRest4Hyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv)
    (L : Nat → Option LoopAnn) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (bufPtr : Val) (len : BitVec 64) (k : ContPost)
    (m1 : Mem) (os1 : OSState) (gw1 : GzWitness),
    GzWritePreT prog gEnv m0 os0 m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len] → len ≠ 0 →
    GzWriteStepPre prog gEnv m0 os0 m os gw →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m1 os1 gw1 →
    (∃ s, readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some s ∧ 0 < s) →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gz_write (GzWritePostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, bufPtr, .int .u64 len]).onReturn → GzwwTight prog.tags m1 gw.gzBid →
    (GzWriteRest prog.tags m gw.gzBid → GzWriteRest prog.tags m1 gw.gzBid) →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k
      { regs := gzwwRegs gw.gzBid bufPtr len len .undef .undef, stack := [], mem := m1, os := os1 } (gzwwRest4 L)

/-- Continuation after segment 4 (`room = …` onwards). -/
def GzwwRest5Hyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv)
    (L : Nat → Option LoopAnn) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (bufPtr : Val) (len : BitVec 64) (k : ContPost)
    (m2 : Mem) (os2 : OSState) (gw2 : GzWitness),
    GzWritePreT prog gEnv m0 os0 m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len] → len ≠ 0 →
    GzWriteStepPre prog gEnv m0 os0 m os gw →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m2 os2 gw2 →
    (∃ s, readNatField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "size" = some s ∧ 0 < s) →
    readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gz_write (GzWritePostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, bufPtr, .int .u64 len]).onReturn → GzwwTight prog.tags m2 gw.gzBid →
    (GzWriteRest prog.tags m gw.gzBid → GzWriteRest prog.tags m2 gw.gzBid) →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k
      { regs := gzwwRegs gw.gzBid bufPtr len len .undef .undef, stack := [], mem := m2, os := os2 } (gzwwRest5 L)

private theorem gzww_ne_m1 {r : BitVec 32} (hr : r ≠ BitVec.ofInt 32 (-1)) (h : r.toInt = 0 ∨ r.toInt = -1) :
    r.toInt = 0 := by
  rcases h with h | h
  · exact h
  · exact absurd (BitVec.eq_of_toInt_eq (by rw [h]; decide)) hr

/-- Segment 3: `if (state->size == 0 && gz_init(state) == -1) return 0;`. -/
theorem gzww_rest_of4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzInitPostCWrR prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_init" = some I.spec.toCallContract)
    (L : Nat → Option LoopAnn) (H4 : GzwwRest4Hyp prog gEnv m0 os0 contracts L) :
    GzwwRestHyp prog gEnv m0 os0 contracts L := by
  intro m os gw bufPtr len k hpre hlen hstep hk
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hinv0 := hstep.2.1
  rcases hinv0 with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, size, _, _, _, _, _, _, _, _, _, _, _, _, f3, _⟩
  have hok_g := gzStateLayoutOK_of_init h
  have hsat1 := (gzState_to_structAt_empty h hgz_blk hpath_f).withField
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
    (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl f3).2
  have hsz_lt := readNatField?_u32_lt hok_g rfl (by gz_schema_field_tac) rfl f3
  have hsz_nat : (BitVec.ofNat 32 size).toNat = size := Nat.mod_eq_of_lt hsz_lt
  dsimp only [gzwwRest, gzwwCfg, gzwriteTU_fn_gz_write, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
  gz_read h, hsat1, "size"
  rw [vcExprR_lit_mk]
  refine vcBinary_u32_lit0_eq_c hsz_nat rfl (fun hs0 => ?_) (fun hs0 => ?_)
  · subst hs0
    rw [vcExprR_binary_mk, vcExprR_call_mk]
    unfold vcExprR
    dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
    refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_init ?_
    (try dsimp only [CTy.unqual]); rw [hctr]
    refine ⟨I.sym_eq, I.retTy_eq.symm, by rw [I.paramTys_eq], I.variadic_eq.symm, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, CTy.decay]
    have hco : Sem.coerceCallArgs m I.spec.paramTys I.spec.variadic [(.ptr gw.gzBid 0, CTy.ptr gzStateAnonTy)] =
        some [.ptr gw.gzBid 0] := by
      rw [I.paramTys_eq, I.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨gw.gzBid, 0, rfl⟩)
    rw [hco]
    dsimp only
    rw [I.pre_eq]
    refine ⟨⟨gw, rfl, hstep, f3⟩, fun rv m1 os1 hpo => ?_⟩
    rw [I.post_eq] at hpo
    have hR1 : GzWriteRest prog.tags m1 gw.gzBid := hpo.2 gw.gzBid rfl
    replace hpo := hpo.1
    obtain ⟨gw1, _, F1⟩ := hpo.2 gw rfl hstep
    obtain ⟨r, hrv⟩ : ∃ r : BitVec 32, rv = .int .i32 r := by
      obtain ⟨⟨⟨_, r, _, _, hrv, _⟩, _⟩, _⟩ := hpo; exact ⟨r, hrv⟩
    subst hrv
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
    rw [I.retTy_eq]
    refine vcBinary_i32_eq (a := (r : BitVec IntKind.i32.bits)) (b := BitVec.ofInt IntKind.i32.bits (-1)) ?_
    by_cases hr : r = BitVec.ofInt 32 (-1)
    · subst hr
      simp only [decide_true, ↓reduceIte]
      refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_)
      rw [vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
      refine vcReturn_int (k := .u64) rfl ?_
      dsimp only [SymState.exitFn, List.map]; rw [hk, hfs]
      exact gzww_post_of_step (r := 0) hstep F1 (Nat.zero_le _) (fun _ => hR1)
    · have hne : decide (r.toInt = (BitVec.ofInt 32 (-1)).toInt) = false := by
        simp only [decide_eq_false_iff_not]; intro he; exact hr (BitVec.eq_of_toInt_eq he)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_)
      obtain ⟨⟨⟨gwa, ra, gwa', hargsa, hreta, hra, Pa, _, _, _, hok⟩, _⟩, _⟩ := hpo
      cases hreta
      have hga : gwa.gzBid = gw.gzBid := by
        simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsa; exact hargsa.symm
      obtain ⟨hav1, sz, hsz, h8⟩ := hok (gzww_ne_m1 hr hra)
      rw [Pa.2.2.2.1, hga] at hsz hav1
      have hb1 : gw1.gzBid = gw.gzBid := F1.1.2.2.2.1
      have htight1 : GzwwTight prog.tags m1 gw.gzBid := by
        have := gzww_tight_of_avail0 F1.1.2.2.2.2.2.1 F1.1.2.2.2.2.2.2.1 (by rw [hb1]; exact hav1)
        rw [hb1] at this; exact this
      exact H4 m os gw bufPtr len k m1 os1 gw1 hpre hlen hstep F1 ⟨sz, hsz, by omega⟩ hk htight1 (fun _ => hR1)
  · exact vcBranch_int_eq_zero rfl (H4 m os gw bufPtr len k m os gw hpre hlen hstep (gzw_frozenStep_refl hstep)
      ⟨size, f3, by omega⟩ hk (hpre.2 gw.gzBid rfl) id)

/-- Segment 4: `if (state->skip && gz_zero(state) == -1) return 0;`. -/
theorem gzww_rest4_of5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_zero" = some Zc.spec.toCallContract)
    (HZr : GzwriteApi.GzwaZeroRestHyp prog gEnv m0 os0)
    (L : Nat → Option LoopAnn) (H5 : GzwwRest5Hyp prog gEnv m0 os0 contracts L) :
    GzwwRest4Hyp prog gEnv m0 os0 contracts L := by
  intro m os gw bufPtr len k m1 os1 gw1 hpre hlen hstep F1 hsz1 hk htight1 hR1
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have F0 := F1
  obtain ⟨⟨hlib1, _, _, hb1, _, hinv1, hmode1, hfresh1, _, hsv1, _, _, _, _, hms1⟩, _⟩ := F1
  have hpre1 : GzWriteStepPre prog gEnv m0 os0 m1 os1 gw1 := ⟨hlib1, hinv1, hmode1, hfresh1, hsv1, hms1⟩
  have hinv1' := hinv1
  rcases hinv1' with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, _, _, _, _, _, _, _, skip, _, _, _,
    _, _, _, _, _, _, _, _, _, f10, _, _, _, _⟩
  rw [hb1] at hgz_blk hpath_f f10
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨hsk1, hsk2, hsv⟩ := readVal_i64_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f10
  have hsat : StructAt prog.tags m1 gw.gzBid 0 gzStateSchema true
      (FieldVals.empty.set "skip" (.int .i64 (BitVec.ofInt 64 skip))) :=
    (gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac) hsv
  dsimp only [gzwwRest4, gzwwCfg, gzwriteTU_fn_gz_write, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk]
  gz_read h, hsat, "skip"
  by_cases hs0 : BitVec.ofInt 64 skip = 0
  · refine vcBranch_int_eq_zero hs0 (vcBranch_int_eq_zero rfl ?_)
    have hsk0 : skip = 0 := by
      have := congrArg BitVec.toInt hs0
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at this; simpa using this
    subst hsk0
    exact H5 m os gw bufPtr len k m1 os1 gw1 hpre hlen hstep F0 hsz1 f10 hk htight1 hR1
  · refine vcBranch_int_ne_zero hs0 ?_
    rw [vcExprR_binary_mk, vcExprR_call_mk]
    unfold vcExprR
    dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
    refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_zero ?_
    (try dsimp only [CTy.unqual]); rw [hctr]
    refine ⟨Zc.sym_eq, Zc.retTy_eq.symm, by rw [Zc.paramTys_eq], Zc.variadic_eq.symm, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, CTy.decay]
    have hco : Sem.coerceCallArgs m1 Zc.spec.paramTys Zc.spec.variadic [(.ptr gw.gzBid 0, CTy.ptr gzStateAnonTy)] =
        some [.ptr gw.gzBid 0] := by
      rw [Zc.paramTys_eq, Zc.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨gw.gzBid, 0, rfl⟩)
    rw [hco]
    dsimp only
    rw [Zc.pre_eq]
    refine ⟨⟨gw1, by rw [hb1], hpre1⟩, fun rv m2 os2 hpo => ?_⟩
    rw [Zc.post_eq] at hpo
    have hpoR := hpo
    replace hpo := hpo.1
    have hR12 : GzWriteRest prog.tags m gw.gzBid → GzWriteRest prog.tags m2 gw.gzBid := fun hr =>
      HZr m1 os1 gw _ m2 os2 ⟨gw1, by rw [hb1], hpre1⟩ hpoR (hR1 hr)
    obtain ⟨gw2, hb2', F2, hav2⟩ := hpo.2 gw1 (by rw [hb1]) hpre1
    have F12 := gzw_frozenStepPost_trans F0 F2
    obtain ⟨r, hrv⟩ : ∃ r : BitVec 32, rv = .int .i32 r := by
      obtain ⟨⟨⟨_, r, _, _, hrv, _⟩, _⟩, _⟩ := hpo; exact ⟨r, hrv⟩
    subst hrv
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
    rw [Zc.retTy_eq]
    refine vcBinary_i32_eq (a := (r : BitVec IntKind.i32.bits)) (b := BitVec.ofInt IntKind.i32.bits (-1)) ?_
    by_cases hr : r = BitVec.ofInt 32 (-1)
    · subst hr
      simp only [decide_true, ↓reduceIte]
      refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_)
      rw [vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
      refine vcReturn_int (k := .u64) rfl ?_
      dsimp only [SymState.exitFn, List.map]; rw [hk, hfs]
      exact gzww_post_of_step (r := 0) hstep F12 (Nat.zero_le _) hR12
    · have hne : decide (r.toInt = (BitVec.ofInt 32 (-1)).toInt) = false := by
        simp only [decide_eq_false_iff_not]; intro he; exact hr (BitVec.eq_of_toInt_eq he)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_)
      obtain ⟨⟨⟨gwa, ra, gwa', hargsa, hreta, hra, Pa, _, hszp, _, hsk⟩, _⟩, _⟩ := hpo
      cases hreta
      have hga : gwa.gzBid = gw.gzBid := by
        simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsa; exact hargsa.symm
      obtain ⟨s1, hs1, hp1⟩ := hsz1
      have hs2 := hszp s1 (by rw [hga]; exact hs1) hp1
      have hk2 := hsk (gzww_ne_m1 hr hra)
      rw [Pa.2.2.2.1, hga] at hs2 hk2
      have htight2 : GzwwTight prog.tags m2 gw.gzBid := by
        have hb12 : gw2.gzBid = gw.gzBid := hb2'.trans hb1
        have := gzww_tight_of_avail0 F2.1.2.2.2.2.2.1 F2.1.2.2.2.2.2.2.1 (by rw [hb12, ← hb1]; exact hav2 (by congr 1; exact BitVec.eq_of_toInt_eq (by rw [gzww_ne_m1 hr hra]; rfl)))
        rw [hb12] at this; exact this
      exact H5 m os gw bufPtr len k m2 os2 gw2 hpre hlen hstep F12 ⟨s1, hs2, hp1⟩ hk2 hk htight2 hR12

end Zlib.Proof.GzwriteWr
