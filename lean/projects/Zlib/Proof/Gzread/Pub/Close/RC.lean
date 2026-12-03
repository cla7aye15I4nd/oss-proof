import Zlib.Proof.Gzread.Pub.Close.R14

/-! # `gzclose_r` against the corrected post `GzrpCloseRPostC` (`Zlib.Proof.GzreadPubCloseRC`) -/

namespace Zlib.Proof.GzreadPub
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi
set_option maxRecDepth 200000

theorem gzrp_closeR_vcC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (HT : GzrpCloseRTailHypC prog gEnv m0 os0 specs.toContracts) :
    vcFn prog zlibPointerConfig specs gzreadTU_fn_gzclose_r (annotateCStmt {} gzreadTU_fn_gzclose_r.body)
      (GzCloseRPre prog gEnv m0 os0) (GzrpCloseRPostC prog gEnv m0 os0) := by
  rw [vcFn_nonVoid (ty := .int .i32) rfl rfl rfl]
  rintro m os args _ _ ⟨v, owned, file, rfl, hInv, hrdy⟩
  change vcStmt prog zlibPointerConfig _ (prog.fnStatics "gzclose_r" ++ prog.globalEnv) _ _ _ _
  rw [h.prog_fnStatics_gzclose_r, List.nil_append]
  dsimp only [gzreadTU_fn_gzclose_r, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost]
  simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hfn_ne : file ≠ .undef := by
    rcases hrdy with rfl | ⟨⟨b, rfl⟩, _⟩ <;> exact Val.noConfusion
  gz_only_decls
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, contPost_normal_mk, vcExprR_binary_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
    decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
    vcVarCont_some, isScalarPlaceTy_typedef, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨hfn_ne, ?_⟩
  rw [vcExprR_lit_mk]
  rcases hrdy with rfl | ⟨⟨gb, rfl⟩, gb', hpb, hhas⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) ?_)
    unfold vcStmtGen
    refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
    dsimp only [SymState.exitFn, List.map]; rw [hfs]
    exact gzrp_closeR_noopC (OSLocalEffect.refl m os) rfl rfl (fun _ _ hs => hs)
  · injection hpb with hgb; subst hgb
    obtain ⟨_, _, gw, _, _, _, _, _, _, _, _, hbid, hgz_inv, _, _⟩ := hInv.lookup_gz hhas
    subst hbid
    refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
    gz_assign_state
    have hinv0 := hgz_inv
    rcases hgz_inv with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, mode, _, _, _, _, _, _, _, _, _, _, _, _,
      f1, _, _, _, _, _, _, _, _, _, _, _, _, b1, _⟩
    have hok_g := gzStateLayoutOK_of_init h
    have hsat : StructAt prog.tags m gw.gzBid 0 gzStateSchema true
        (FieldVals.empty.set "mode" (.int .i32 (BitVec.ofInt 32 mode))) :=
      (gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac)
        (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f1).2.2
    have hlive : ∀ b, PtrBlock (.ptr gw.gzBid 0) = some b → (m.blocks b).isSome = true := fun b hb => by
      simp only [PtrBlock, Option.some.injEq] at hb; subst hb; rw [hgz_blk.choose_spec.1]; rfl
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
    gz_read h, hsat, "mode"
    rw [vcExprR_lit_mk]
    refine vcBinary_i32_ne ?_
    rcases b1 with rfl | rfl
    · refine vcBranch_int_eq_zero rfl ?_
      exact HT m os v owned gw _ hInv hhas hinv0 f1 rfl
    · refine vcBranch_int_ne_zero (by decide) ?_
      unfold vcStmtGen
      refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
      dsimp only [SymState.exitFn, List.map]; rw [hfs]
      exact gzrp_closeR_noopC (OSLocalEffect.refl m os) rfl rfl (fun _ _ hs => hs)


theorem GzrpEff.post_ext {gw : GzWitness} {m m1 m2 : Mem} {os os' : OSState}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b) (E : GzrpEff gw m m1 os os') :
    GzrpEff gw m m2 os os' := by
  obtain ⟨mr, mb, al, fr, heff, a, b, c, d, e⟩ := E
  exact ⟨mr, mb, al, fr, heff.post_ext hle hblks, a, b, c, d, e⟩

theorem gzrp_closeRC_post_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : GzrpCloseRPostC prog gEnv m0 os0 m0' os0' args rv m1 os') :
    GzrpCloseRPostC prog gEnv m0 os0 m0' os0' args rv m2 os' := by
  refine ⟨gzrp_closeR_post_ext hle hblks hpo.1, fun v owned file hargs hInv hrdy => ?_⟩
  rcases hpo.2 v owned file hargs hInv hrdy with ⟨heff, hs, hb⟩ | ⟨gw, hf, hgw, hmd, E, hg⟩
  · exact Or.inl ⟨heff.post_ext hle hblks, hs, hb⟩
  · exact Or.inr ⟨gw, hf, hgw, hmd, E.post_ext hle hblks, fun b hb => (hblks b).trans (hg b hb)⟩

/-- The drop-frame obligation for the corrected post. -/
theorem gzrp_closeRC_post_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzCloseRPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzCloseRPost prog gEnv m0 os0 m os args rv m_after os') :
    GzrpCloseRPostC prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  obtain ⟨v0, owned0, file0, rfl, hInv0, hrdy0⟩ := hp
  -- the return value
  obtain ⟨_, _, hcp0, _⟩ := hpo.1 v0 owned0 file0 rfl (gzrp_zlibInv_slot hInv0 hslot) hrdy0
  have hret : ∃ r : BitVec 32, rv = .int .i32 r := by
    simp only [gzclose_r_contract] at hcp0
    cases rv with
    | «int» k bv => cases k with
      | i32 => exact ⟨bv, rfl⟩
      | i8 | u8 | i16 | u16 | u32 | i64 | u64 => simp at hcp0
    | undef | «void» | ptr _ _ | null | fnPtr _ | vaList _ => simp at hcp0
  obtain ⟨r, rfl⟩ := hret
  -- the effect, transported to `m_clean`
  have key : ∀ v owned file, [file0] = [file] → ZlibInv prog gEnv m0 os0 v owned m_clean os → GzReady v file →
      GzrpCloseRPostC prog gEnv m0 os0 m_clean os [file] (.int .i32 r) (dropBlks m_after bs) os' := by
    intro v owned file hargs hInv hrdy
    rcases hpo.2 v owned file hargs (gzrp_zlibInv_slot hInv hslot) hrdy with ⟨heff, hs, hb⟩ |
      ⟨gw, hf, hgw, hmd, E, hg⟩
    · refine gzrp_closeR_noopC (heff.post_drop hslot (fun _ _ h => h)) hs hb (fun b _ hs' => ?_)
      have hnb := hslot.not_mem_of_isSome hs'
      rw [dropBlks_blocks_not_mem _ _ hnb]
      have hmb : (m.blocks b).isSome = true := by rw [hslot.agree b hnb]; exact hs'
      cases hm' : m_after.blocks b with
      | some _ => rfl
      | none =>
        exfalso
        obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp hmb
        rcases heff.2.2.2.2.2.2.2.2.1 b blk hblk hm' with h1 | ⟨h1, h2⟩
        · exact h1
        · exact h2 hs
    · subst hf
      obtain ⟨_, _, gw0, _, _, _, _, _, _, _, _, hb0, hi0, _, _⟩ := hInv.lookup_gz (by
        rcases hrdy with hc | ⟨_, gb, hpb, hhas⟩
        · cases hc
        simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; exact hhas)
      have hlive0 : ∀ b ∈ gw0.ownedList, (m_clean.blocks b).isSome = true := fun b hb => by
        obtain ⟨blk, h1, _⟩ := hi0.owned_heap b hb; rw [h1]; rfl
      have hgzl : (m_clean.blocks gw0.gzBid).isSome = true := hlive0 _ (by simp [GzWitness.ownedList])
      have hmd0 : readIntField? prog.tags m_clean (.ptr gw0.gzBid 0) "gz_state" "mode" = some 7247 := by
        rw [readIntField?_congr_block prog.tags (hslot.agree _ (hslot.not_mem_of_isSome hgzl)).symm, hb0]
        exact hmd
      have e : gw0 = gw := GzStateInvBase.gzr_witness_unique (hslot.gzStateInv hi0) hgw hb0
        (by rw [readIntField?_congr_block prog.tags (hslot.agree _ (hslot.not_mem_of_isSome hgzl))]; exact hmd0)
      subst e
      obtain ⟨mr, mb, al, fr, heff, hmod, hfr, hal, hbud, hstr⟩ := E
      have hfr_bs : ∀ b ∈ bs, ¬ fr b := fun b hb hf =>
        hslot.not_mem_of_isSome (hlive0 b (hfr b hf)) hb
      have E' : GzrpEff gw0 m_clean (dropBlks m_after bs) os os' :=
        ⟨mr, mb, al, fr, heff.post_drop hslot hfr_bs, hmod, hfr, hal, hbud, hstr⟩
      refine gzrp_closeR_finalC hi0 hmd0 E' (fun b hb => ?_)
      rw [dropBlks_blocks_not_mem _ _ (hslot.not_mem_of_isSome (hlive0 b hb))]
      exact hg b hb
  refine ⟨⟨fun v owned file hargs hInv hrdy => ?_, fun v owned file hargs hInv hrdy => ?_⟩,
    fun v owned file hargs hInv hrdy => ?_⟩
  all_goals
    injection hargs with e
    subst e
  · exact (key v owned file0 rfl hInv hrdy).1.1 v owned file0 rfl hInv hrdy
  · exact (key v owned file0 rfl hInv hrdy).1.2 v owned file0 rfl hInv hrdy
  · exact (key v owned file0 rfl hInv hrdy).2 v owned file0 rfl hInv hrdy

/-- `gzclose_r` against the corrected post, without hypotheses beyond the callee specs. -/
noncomputable def gzrpCloseRSpecC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gzclose_r
      (GzCloseRPre prog gEnv m0 os0) (GzrpCloseRPostC prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local (gzrpCloseRSpecs h userExt hi) gzreadTU_fn_gzclose_r
    (annotateCStmt {} gzreadTU_fn_gzclose_r.body) _ _
    h.prog_fns_gzclose_r (erase_annotateCStmt {} _)
    (fun q hq => by simp only [gzreadTU_fn_gzclose_r, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; rfl)
    (Or.inl rfl) (fun hle hb hpo => gzrp_closeRC_post_ext hle hb hpo) (fun hs hp => gzrp_closeR_pre_mono hs hp)
    (fun hs hp hpo => gzrp_closeR_spec_stack hs hp hpo.1.1) (fun hs hp hpo => gzrp_closeRC_post_drop hs hp (gzrp_closeRPostC_frozen hpo))
    (gzrp_closeR_vcC h userExt (gzrpCloseRSpecs h userExt hi)
      (gzrp_closeR_tail h userExt rfl hi.inflateEnd.sym_eq hi.inflateEnd.retTy_eq hi.inflateEnd.paramTys_eq
        hi.inflateEnd.variadic_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (gzrp_closeR_sem h hi rfl rfl)))

theorem gzrp_gzclose_r_safeC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hCR : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gzclose_r
      (GzCloseRPre prog gEnv m0 os0) (GzrpCloseRPostC prog gEnv m0 os0)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzclose_r_contract := by
  have hwp : CallWPTermSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gzclose_r
      (GzCloseRPre prog gEnv m0 os0) (GzrpCloseRPostC prog gEnv m0 os0) := by
    refine hCR.toCallWPTermSpec h.prog_fns_gzclose_r rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨v, owned, file, rfl, _, hrdy⟩
    simp only [gzreadTU_fn_gzclose_r, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv
    rcases hrdy with rfl | ⟨⟨b, rfl⟩, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, 0, rfl⟩
  have hcs : CallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gzclose_r
      (GzCloseRPre prog gEnv m0 os0) (GzrpCloseRPostC prog gEnv m0 os0) := by
    refine CallWPTermSpec.to_callSafeSpec hwp (by intro hf; simp [gzreadTU_fn_gzclose_r, CTy.isVoid, CTy.unqual] at hf) ?_ ?_
    · intro m os args ret m' os' hpre hpo
      rcases hpre with ⟨v, owned, file, rfl, hInv, hrdy⟩
      obtain ⟨_, _, hcp, _⟩ := hpo.1.1 v owned file rfl hInv hrdy
      obtain ⟨r, rfl⟩ := gzrp_close_r_post_ret hcp
      simpa [gzreadTU_fn_gzclose_r, CTy.isVoid, castVal_unqual, CTy.unqual] using
        C99.Proof.castVal_int_self m' .i32 r
    · intro m os args ret m' os' hpre hbud hpo
      rcases hpre with ⟨v, owned, file, rfl, hInv, hrdy⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hos_b⟩ := hpo.1.1 v owned file rfl hInv hrdy
      rw [hos_b]; exact hbud
  refine CallSafeSpec.to_contractSafe h.prog_fns_gzclose_r rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzclose_r
    (by simp [gzreadTU_fn_gzclose_r, gzclose_r_contract])
    (fun p hp => by
      simp only [gzreadTU_fn_gzclose_r, List.mem_singleton] at hp
      subst hp; simp [IsSimpleParamTy, CTy.unqual])
    hcs
    (fun v owned m os args hInv hpre hawt _ _ => by
      obtain ⟨file, rfl, _⟩ := argsWellTyped_1 hawt
      exact ⟨v, owned, file, rfl, hInv, hpre⟩)
    (fun v owned m os args ret m' os' hInv hpre hawt _ hmodStream hpo => by
      obtain ⟨file, rfl, _⟩ := argsWellTyped_1 hawt
      obtain ⟨owned', v', hcp, hInv', hownf, hoss, hfr, hnhl, hempty, _⟩ := hpo.1.1 v owned file rfl hInv hpre
      obtain ⟨r, rfl⟩ := gzrp_close_r_post_ret hcp
      have hnt : ∀ key k, (key, k) ∈ v.streams →
          ([file][0]? ≠ some (.ptr key.1 key.2) ∨
            (match gzclose_r_contract.paramTys[0]?.map CTy.unqual with
             | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
          m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
          m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) := by
        intro key k hmem _
        have hsome := hInv.stream_blk_some hmem
        have hnot_own : ¬ owned key.1 := by
          rcases hInv with ⟨_, _, _, _, sW, _, hms, _, _, _, _, hst, _⟩
          rw [← hms] at hmem; obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
          have hkey : p.1 = key := congrArg Prod.fst hpe; subst hkey; exact (hst p hp).2.1
        have hnot_own' : ¬ owned' key.1 := fun ho' =>
          (hownf.1 key.1 ho').elim hnot_own (fun hn => by rw [Option.isNone_iff_eq_none.mp hn] at hsome; cases hsome)
        have hnot_mod : ¬ gzclose_r_contract.modSet prog.tags owned v m [file] key.1 := fun hm => by
          have hbad := (hmodStream key k hmem hm).1
          dsimp only [gzclose_r_contract, Option.map, CTy.unqual] at hbad
          injection hbad
        have hne_err : key.1 ≠ os.errnoBlk := hInv.stream_ne_errno hmem
        have hne_str : os.strerrorBlk ≠ some key.1 := hInv.strerrorApart key k hmem
        have hne_str' : os'.strerrorBlk ≠ some key.1 := fun hs' =>
          (hoss.2.2 key.1 hs').elim hne_str (fun hn => by rw [Option.isNone_iff_eq_none.mp hn] at hsome; cases hsome)
        have hbeq : m'.blocks key.1 = m.blocks key.1 := hfr.1 key.1 hsome (by
          rintro (h1 | h2 | h3 | h4 | h5 | h6)
          · exact hnot_own h1
          · exact hnot_own' h2
          · exact hnot_mod h3
          · exact hne_err h4
          · exact hne_str h5
          · exact hne_str' h6)
        unfold Mem.readBytes; rw [hbeq]
      refine ⟨.int .i32 r, ?_, owned', v', hcp, hnt, hInv', hownf, hoss, ?_, hnhl, hempty⟩
      · simpa [gzreadTU_fn_gzclose_r, fnDefSig, CTy.isVoid, castVal_unqual, CTy.unqual] using
          C99.Proof.castVal_int_self m' .i32 r
      · refine ⟨fun b hs hna => hfr.1 b hs (fun hb => hna ?_), fun b blk hn hs hna => hfr.2 b blk hn hs (fun hb => hna ?_)⟩ <;>
        · rcases hb with h1 | h2 | h3 | h4 | h5 | h6
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))))



/-- `H_gzclose_r`. -/
theorem gzrp_gzclose_r_safe_full {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzclose_r_contract :=
  gzrp_gzclose_r_safeC h (gzrpCloseRSpecC h userExt hi)

/-- `CR` in the bundle field's type: `gzclose_r` against `FrozenGzCloseRPost`. -/
noncomputable def gzrpCloseRSpecF {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gzclose_r
      (GzCloseRPre prog gEnv m0 os0) (FrozenGzCloseRPost prog gEnv m0 os0) :=
  (gzrpCloseRSpecC h userExt hi).weakenPost (fun _ _ _ _ _ _ _ hpo => gzrp_closeRPostC_frozen hpo)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzrp_closeR_spec_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo.1)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzrp_closeRPostC_frozen (gzrp_closeRC_post_drop ⟨h1, h2, h3, h4, h5⟩ hp hpo))

end Zlib.Proof.GzreadPub
