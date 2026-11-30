import Zlib.Proof.Gzwrite.Api.ZeroIf

/-! # `gzwa_zeroIf` with the dropped blocks of the handle (`Zlib.Proof.GzwriteApiZeroIfD`)

`gzwa_zeroIfD`: `gzwa_zeroIf` that also carries "every block of the entry witness not in the current witness is
gone", across the `gz_zero` step by `GzwaZeroDropHyp` (a fact of `gz_zero`'s post the lower layer is asked for). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `gz_zero` frees the blocks of the handle it drops from the witness. -/
def GzwaZeroDropHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (rv : Val) (m' : Mem) (os' : OSState) (gw' : GzWitness),
    Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m' os' →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw' →
    ∀ b ∈ gw.ownedList, b ∉ gw'.ownedList → m'.blocks b = none

/-- `gz_comp` frees the blocks of the handle it drops from the witness. -/
def GzwaCompDropHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (fl : BitVec 32) (rv : Val) (m' : Mem) (os' : OSState)
    (gw' : GzWitness),
    GzwriteWr.GzCompPostC2 prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 fl] rv m' os' →
    FrozenGzWriteStepPostCore false prog gEnv m0 os0 m os gw m' os' gw' →
    ∀ b ∈ gw.ownedList, b ∉ gw'.ownedList → m'.blocks b = none

/-- Dropped blocks across two steps. -/
theorem gzwa_drop_trans {gw gw3 gw4 : GzWitness} {m m3 m4 : Mem} {os3 os4 : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (hlive : ∀ b ∈ gw.ownedList, b < m.nextBlock) (hnb3 : m.nextBlock ≤ m3.nextBlock)
    (heff : OSLocalEffect m3 m4 os3 os4 mr mb a f)
    (hd3 : ∀ b ∈ gw.ownedList, b ∉ gw3.ownedList → m3.blocks b = none)
    (hd34 : ∀ b ∈ gw3.ownedList, b ∉ gw4.ownedList → m4.blocks b = none) :
    ∀ b ∈ gw.ownedList, b ∉ gw4.ownedList → m4.blocks b = none := by
  intro b hb hn
  by_cases h3 : b ∈ gw3.ownedList
  · exact hd34 b h3 hn
  · have hn3 := hd3 b hb h3
    cases h' : m4.blocks b with
    | none => rfl
    | some blk =>
      have := (heff.2.2.2.2.2.2.2.2.2 b blk hn3 h').1
      exact absurd (Nat.lt_of_lt_of_le (hlive b hb) hnb3) (Nat.not_lt.mpr this)

theorem gzwa_zeroIfD {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_zero" = some Zc.spec.toCallContract)
    (HZr : GzwaZeroRestHyp prog gEnv m0 os0) (HZD : GzwaZeroDropHyp prog gEnv m0 os0)
    {retTy : CTy} {k : ContPost} {R : RegEnv} {stk : Env} {t r1 : AnnStmt} {rest : List AnnStmt}
    {m : Mem} {os : OSState} {gw : GzWitness} {m3 : Mem} {os3 : OSState} {gw3 : GzWitness}
    (hR : R.lookup "state" = some (.ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)))
    (hRz : R.lookup "gz_zero" = none)
    (F : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m3 os3 gw3)
    (hlive : ∀ b ∈ gw.ownedList, b < m.nextBlock)
    (hd3 : ∀ b ∈ gw.ownedList, b ∉ gw3.ownedList → m3.blocks b = none)
    (Ht : ∀ (k' : ContPost), k'.onReturn = k.onReturn → ∀ m4 os4 gw4,
      FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m4 os4 gw4 →
      (∀ b ∈ gw.ownedList, b ∉ gw4.ownedList → m4.blocks b = none) →
      (GzwaRest prog.tags m3 gw.gzBid → GzwaRest prog.tags m4 gw.gzBid) →
      (∀ s, vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k s (r1 :: rest) → k'.normal s) →
      vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv retTy k'
        { regs := R, stack := stk, mem := m4, os := os4 } t)
    (Hc : ∀ m4 os4 gw4, FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m4 os4 gw4 →
      (∀ b ∈ gw.ownedList, b ∉ gw4.ownedList → m4.blocks b = none) →
      (∀ fld, fld ∈ (["want", "direct", "level", "strategy"] : List String) →
        readField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld) →
      readIntField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
      (GzwaRest prog.tags m3 gw.gzBid → GzwaRest prog.tags m4 gw.gzBid) →
      (∀ s, readNatField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "size" = some s → 0 < s →
        readNatField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "size" = some s) →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
        { regs := R, stack := stk, mem := m4, os := os4 } (r1 :: rest))
    (hSz : List.lookup "gz_zero" stk = none := by rfl) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := R, stack := stk, mem := m3, os := os3 } (.ifStmt gzwaZeroCond t none :: r1 :: rest) := by
  have F0 := F
  obtain ⟨⟨hlib3, _, _, hb3, _, hinv3, hmode3, hfresh3, _, hsv3, _, _, _, _, hms3⟩, _⟩ := F
  have hpre3 : GzWriteStepPre prog gEnv m0 os0 m3 os3 gw3 := ⟨hlib3, hinv3, hmode3, hfresh3, hsv3, hms3⟩
  have hinv3' := hinv3
  rcases hinv3' with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, _, _, _, _, _, _, _, skip, _, _, _,
    _, _, _, _, _, _, _, _, _, f10, _, _, _, _⟩
  rw [hb3] at hgz_blk hpath_f f10
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨hsk1, hsk2, hsv⟩ := readVal_i64_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f10
  have hsat : StructAt prog.tags m3 gw.gzBid 0 gzStateSchema true
      (FieldVals.empty.set "skip" (.int .i64 (BitVec.ofInt 64 skip))) :=
    (gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac) hsv
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk]
  refine vcExprR_arrow_gzState h hR (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  by_cases hs0 : BitVec.ofInt 64 skip = 0
  · have hsk0 : skip = 0 := by
      have := congrArg BitVec.toInt hs0
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at this; simpa using this
    exact vcBranch_int_eq_zero hs0 (vcBranch_int_eq_zero rfl (Hc m3 os3 gw3 F0 hd3 (fun _ _ => rfl) (by rw [f10, hsk0]) id (fun _ h _ => h)))
  · refine vcBranch_int_ne_zero hs0 ?_
    rw [vcExprR_binary_mk, vcExprR_call_mk]
    unfold vcExprR
    simp only [hRz, hSz]
    dsimp only [List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
    refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_zero ?_
    (try dsimp only [CTy.unqual]); rw [hctr]
    refine ⟨Zc.sym_eq, Zc.retTy_eq.symm, by rw [Zc.paramTys_eq], Zc.variadic_eq.symm, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk, hR, vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, CTy.decay]
    have hco : Sem.coerceCallArgs m3 Zc.spec.paramTys Zc.spec.variadic [(.ptr gw.gzBid 0, CTy.ptr gzStateAnonTy)] =
        some [.ptr gw.gzBid 0] := by
      rw [Zc.paramTys_eq, Zc.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨gw.gzBid, 0, rfl⟩)
    rw [hco]
    dsimp only
    rw [Zc.pre_eq]
    refine ⟨⟨gw3, by rw [hb3], hpre3⟩, fun rv m4 os4 hpo => ?_⟩
    rw [Zc.post_eq] at hpo
    have hpoR := hpo
    replace hpo := hpo.1
    have hR34 : GzwaRest prog.tags m3 gw.gzBid → GzwaRest prog.tags m4 gw.gzBid := fun hr => by
      have := HZr m3 os3 gw3 _ m4 os4 ⟨gw3, by rw [hb3], hpre3⟩ (by rw [hb3]; exact hpoR) (by rw [hb3]; exact hr)
      rw [hb3] at this; exact this
    obtain ⟨gw4, _, F4, _⟩ := hpo.2 gw3 (by rw [hb3]) hpre3
    have F34 := gzw_frozenStepPost_trans F0 F4
    have hd4 : ∀ b ∈ gw.ownedList, b ∉ gw4.ownedList → m4.blocks b = none := by
      have hnb3 : m.nextBlock ≤ m3.nextBlock := by obtain ⟨_, _, heff, _⟩ := F0.2; exact heff.1
      obtain ⟨_, _, heff4, _⟩ := F4.2
      exact gzwa_drop_trans hlive hnb3 heff4 hd3
        (fun b hb hn => HZD m3 os3 gw3 _ m4 os4 gw4 (by rw [hb3]; exact hpoR) F4 b hb hn)
    have hfz : ∀ fld, fld ∈ (["want", "direct", "level", "strategy"] : List String) →
        readField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld := by
      obtain ⟨⟨⟨gwz, _, gwz', hargsz, _, _, hstepz, hfldz, _⟩, _⟩, _⟩ := hpo
      have hz : gwz.gzBid = gw.gzBid := by
        simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsz; exact hargsz.symm
      have hz' : gwz'.gzBid = gw.gzBid := hstepz.2.2.2.1.trans hz
      intro fld hfld; have := hfldz fld hfld; rw [hz, hz'] at this; exact this
    have hszZ : ∀ s, readNatField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "size" = some s → 0 < s →
        readNatField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "size" = some s := by
      obtain ⟨⟨⟨gwz, _, gwz', hargsz, _, _, hstepz, _, hszp, _, _⟩, _⟩, _⟩ := hpo
      have hz : gwz.gzBid = gw.gzBid := by
        simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsz; exact hargsz.symm
      have hz' : gwz'.gzBid = gw.gzBid := hstepz.2.2.2.1.trans hz
      intro s hs hp; have := hszp s (by rw [hz]; exact hs) hp; rw [hz'] at this; exact this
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
      refine Ht _ ?_ m4 os4 gw4 F34 hd4 hR34 (fun _ h => h); rfl
    · have hne : decide (r.toInt = (BitVec.ofInt 32 (-1)).toInt) = false := by
        simp only [decide_eq_false_iff_not]; intro he; exact hr (BitVec.eq_of_toInt_eq he)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hsk4 : readIntField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 := by
        obtain ⟨⟨⟨gwz, r', gwz', hargsz, hrvz, hr01, hstepz, _, _, _, hskz⟩, _⟩, _⟩ := hpo
        have hz : gwz.gzBid = gw.gzBid := by
          simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsz; exact hargsz.symm
        have hz' : gwz'.gzBid = gw.gzBid := hstepz.2.2.2.1.trans hz
        cases hrvz
        have hr0 : r.toInt = 0 := by
          rcases hr01 with h0 | h1
          · exact h0
          · have h1' : r.toInt = (BitVec.ofInt 32 (-1)).toInt := by
              rw [show (BitVec.ofInt 32 (-1)).toInt = -1 by decide]; exact h1
            exact absurd (BitVec.eq_of_toInt_eq h1') hr
        have := hskz hr0; rw [hz'] at this; exact this
      exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (Hc m4 os4 gw4 F34 hd4 hfz hsk4 hR34 hszZ))

end Zlib.Proof.GzwriteApi
