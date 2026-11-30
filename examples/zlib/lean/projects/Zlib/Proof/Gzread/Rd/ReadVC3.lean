import Zlib.Proof.Gzread.Rd.ReadSem

/-! # `gz_read`: `if (state->skip && gz_skip(state) == -1) return 0;` (`Zlib.Proof.GzreadRdReadVC3`)

Remaining obligation after this segment: `GzrdReadAfterSkipVC` (from `got = 0;` on), at the explicit state
`{ regs := gzrdReadRegs gz bufPtr len .undef .undef, stack := [("n", bid, u32)], mem := m2, os := os2 }` with
`GzrdSkipInv` from the post-slot memory `allocAt m bid …` to `m2` and `skip = 0` at `m2`. -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The VC of `gz_read` from `got = 0;` on. -/
def GzrdReadAfterSkipVC (prog : Prog) (strict : Bool) (contracts : ContractEnv) (gEnv : Env) (m0 : Mem)
    (os0 : OSState) (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) (k : ContPost)
    (m : Mem) (os : OSState) (gw : GzWitness) (bufPtr : Val) (len : BitVec 64) : Prop :=
  len ≠ 0 →
  ∀ (bid : BlockId) (hle : m.nextBlock ≤ bid) (base : UInt64)
    (hba : base.toNat % max 1 (alignofTy prog.tags (.int .u32)) = 0)
    (hsz : max 1 (sizeofTy prog.tags (.int .u32)) < ptrDiffLimit) (hal : 0 < max 1 (alignofTy prog.tags (.int .u32)))
    (m2 : Mem) (os2 : OSState) (gw2 : GzWitness),
    GzrdSkipInv prog gEnv m0 os0
      (allocAt m bid hle (max 1 (sizeofTy prog.tags (.int .u32))) (max 1 (alignofTy prog.tags (.int .u32)))
        .rw .stack base (fun _ => .undef) hsz hal hba) os gw m2 os2 gw2 →
    readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy (gzrdKBlk5 k)
      { regs := gzrdReadRegs gw.gzBid bufPtr len .undef .undef, stack := [("n", bid, .int .u32)], mem := m2, os := os2 }
      ((gzrdReadBodyList inv meas).drop 5)

theorem gzrd_coerceCallArgs_skip {m : Mem} (gz : BlockId) {t1 : CTy} :
    Sem.coerceCallArgs m (gzreadTU_fn_gz_skip.params.map (·.ty)) false [(.ptr gz 0, t1)] = some [.ptr gz 0] := by
  simp [gzreadTU_fn_gz_skip, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid, guard]

theorem gzrd_read_skipCheck {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract}
    {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    {m : Mem} {os : OSState} {gw : GzWitness} {bufPtr : Val} {len : BitVec 64}
    (hc : contracts "gz_skip" = some c) (hsym : c.sym = "gz_skip") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = gzreadTU_fn_gz_skip.params.map (·.ty)) (hva : c.variadic = false)
    (HC : ∀ mA args, GzSkipPre prog gEnv m0 os0 mA os args →
      c.pre mA os args ∧ ∀ rv m2 os2, c.post mA os args rv m2 os2 → FrozenGzSkipPostCohSz prog gEnv m0 os0 mA os args rv m2 os2)
    (hpre : GzReadPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len])
    (hst : GzReadStepPre prog gEnv m0 os0 m os gw)
    (H : GzrdReadAfterSkipVC prog strict contracts gEnv m0 os0 inv meas
      (fnEntryPost gzreadTU_fn_gz_read (FrozenGzReadPostCohSH prog gEnv m0 os0) m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len])
      m os gw bufPtr len) :
    GzrdReadAfterLenVC prog strict contracts gEnv inv meas
      (fnEntryPost gzreadTU_fn_gz_read (FrozenGzReadPostCohSH prog gEnv m0 os0) m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len])
      m os gw.gzBid bufPtr len := by
  intro hne bid hle base hba hsz hal
  have hslot := gzrd_slot (init := fun _ => .undef) hle hsz hal hba
  have hstA := hslot.gzReadStepPreCore hst
  have H' := H hne bid hle base hba hsz hal
  clear H
  unfold gzrdReadBodyList at H' ⊢
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzrdReadCfg, gzreadTU_fn_gz_read] at H' ⊢
  simp only [↓reduceIte, List.drop] at H' ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk]
  obtain ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, _, _, _, _, _, _, _, skip, _, _, _, _, _, _, _, _, _, _, _, _,
    f10, _⟩ := hstA.2.1
  have hnn := gzrd_skip_nonneg hstA.2.1 f10
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨hlo, hhi, hrv⟩ := readVal_i64_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f10
  have hsat := (gzState_to_structAt_empty h hgz_blk hpath_f).withField
    (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _) hrv
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  have hti : (BitVec.ofInt 64 skip).toInt = skip := bv64_ofInt_toInt_of_range hlo hhi
  by_cases h0 : skip = 0
  · subst h0
    refine vcBranch_int_eq_zero (by decide) (vcBranch_int_eq_zero rfl ?_)
    exact H' _ os gw (gzrd_skipInv_init hstA) f10
  · refine vcBranch_int_ne_zero (fun hz => h0 ((hti.symm.trans (congrArg BitVec.toInt hz)).trans (by decide))) ?_
    rw [vcExprR_binary_mk]
    unfold vcExprR
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_skip ?_
    simp only [CTy.unqual]; rw [hc]
    refine ⟨hsym, by rw [hret]; rfl, by rw [hpt], by rw [hva]; rfl, ?_⟩
    rw [vcCallArgs_cons_mk]
    unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    try dsimp only
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, List.cons_append]
    rw [hpt, hva, gzrd_coerceCallArgs_skip]
    dsimp only
    have hsp : GzSkipPre prog gEnv m0 os0 _ os [.ptr gw.gzBid 0] := ⟨gw, rfl, hstA, skip, f10, by omega⟩
    refine ⟨(HC _ _ hsp).1, fun rv m2 os2 hpo => ?_⟩
    have hpoS := (HC _ _ hsp).2 rv m2 os2 hpo
    have hszS := (hpoS.2 gw.gzBid rfl).1
    obtain ⟨r, gw2, rfl, hr, hT, hsk0, hb1, hb2, F⟩ := hpoS.1 gw rfl hstA
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
    rw [hret]
    refine vcBinary_i32_eq (a' := r) (ha := ⟨rfl⟩) ?_
    by_cases hr1 : r.toInt = -1
    · have hr' : r = BitVec.ofInt 32 (-1) := BitVec.eq_of_toInt_eq (by rw [hr1]; decide)
      subst hr'
      refine vcBranch_int_ne_zero (by simp; decide) (vcBranch_int_ne_zero (by decide) ?_)
      rw [vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
      refine vcReturn_int rfl ?_
      dsimp only [SymState.exitFn, List.map]
      refine ⟨gzrd_readPost_afterSkipFail hslot hpre hst hT hb1 hb2 F, fun gz b l ha _ => ?_⟩
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha
      obtain ⟨rfl, -⟩ := ha
      have hh0 := (hpoS.2 gw.gzBid rfl).2 (BitVec.ofInt 32 (-1)) rfl (by decide)
      obtain ⟨gblk, hgb, _⟩ := hst.2.1.2.1
      have hnb : gw.gzBid ∉ [bid] := hslot.not_mem_of_some hgb
      refine GzrdSkipHaveOK.of_have0 ?_
      rw [readNatField?_congr_block prog.tags (freeStack_blocks_not_mem _ _ hnb)]
      exact hh0
    · have hr0 : r.toInt = 0 := hr.resolve_right hr1
      have hm1' : (BitVec.ofInt 32 (-Int.ofNat 1)).toInt = -1 := by decide
      refine vcBranch_int_eq_zero (by
        split
        · rename_i hc'; exact absurd ((of_decide_eq_true hc').trans hm1') hr1
        · rfl) (vcBranch_int_eq_zero rfl ?_)
      have hgz2 : gw2.gzBid = gw.gzBid := F.1.2.2.1
      have hs0 := hsk0 hr0
      rw [hgz2] at hs0
      exact H' m2 os2 gw2 ⟨gzrd_stepPre_of_post F.1, F, hT, hb1, hb2, hszS⟩ hs0

end Zlib.Proof.GzreadRd
