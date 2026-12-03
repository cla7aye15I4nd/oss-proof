import Zlib.Proof.Gzwrite.Api.Close.W7


/-! # `gzclose_w` against the corrected post (`Zlib.Proof.GzwriteApiCloseW3`)

Write-mode copies of the `gzclose_r` frame lemmas (`GzreadPubCloseR2` / `RC`, used read-only):
`gzwa_closeW_post_ext`, `gzwa_closeW_spec_stack`, `gzwa_closeWC_post_ext`, `gzwa_closeWC_post_drop`;
`gzwa_closeW_vcC` (the `NULL` / non-write returns against `GzwaCloseWPostC`), `gzwaCloseWSpecC`,
`gzwa_gzclose_w_safeC` and `gzwa_gzclose_w_closed`, modulo the named tail `GzwaCloseWTailHypC`
(`gz_zero` under `skip`, `gz_comp(state, Z_FINISH)`, `deflateEnd`, the frees, `gz_error(state, Z_OK, NULL)`,
`close`). -/

namespace Zlib.Proof.GzwriteApi
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzwa_close_w_post_ret {tags : TypeEnv} {owned : BlockSet}
    {v v' : ClientView} {m m' : Mem} {file ret : Val}
    (hp : gzclose_w_contract.post tags owned v m [file] ret m' v') :
    ∃ r : BitVec IntKind.i32.bits, ret = .int .i32 r := by
  simp only [gzclose_w_contract] at hp
  cases ret with
  | «int» k bv =>
    cases k with
    | i32 => exact ⟨bv, rfl⟩
    | i8 | u8 | i16 | u16 | u32 | i64 | u64 => cases hp
  | undef | «void» | ptr _ _ | null | fnPtr _ | vaList _ => cases hp

theorem gzwa_closeW_post_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenGzCloseWPost prog gEnv m0 os0 m0' os0' args rv m1 os') :
    FrozenGzCloseWPost prog gEnv m0 os0 m0' os0' args rv m2 os' := by
  have hslot0 : StackSlotExt [] m1 m2 :=
    ⟨hle, fun _ h => absurd h (List.not_mem_nil), fun b _ => hblks b, fun _ h => absurd h (List.not_mem_nil),
      fun _ h => absurd h (List.not_mem_nil)⟩
  refine ⟨fun v owned file hargs hInv hrdy => ?_, fun v owned file hargs hInv hrdy => ?_⟩
  · obtain ⟨owned', v', hcp, hInv', hof, hosp, hfr, hnhl, hemp, hspp, hbud⟩ := hpo.1 v owned file hargs hInv hrdy
    refine ⟨owned', v', ?_, gzwa_cw_zlibInv_slot hInv' hslot0,
      ⟨hof.1, fun b hb => (hof.2 b hb).imp_left ((hblks b).trans ·)⟩, hosp,
      ⟨fun b hs hna => (hblks b).trans (hfr.1 b hs hna),
        fun b blk hn hs hna => hfr.2 b blk hn ((hblks b).symm.trans hs) hna⟩,
      fun b blk hs hk => hnhl b blk ((hblks b).symm.trans hs) hk, hemp,
      ⟨Nat.le_trans hspp.1 hle, fun b blk hb hk =>
        let ⟨a, blk', hb', hk'⟩ := hspp.2 b blk hb hk
        ⟨fun hn => (hblks b).trans (a hn), blk', (hblks b).trans hb', hk'⟩⟩, hbud⟩
    simpa only [gzclose_w_contract, gzwa_cw_closeGz_congr hblks, ReleasedOnLastClose, hblks] using hcp
  · rcases hpo.2 v owned file hargs hInv hrdy with ⟨heff, hs, hb⟩ |
      ⟨gw, hf, hgw, hmd, ⟨mr, mb, al, fr, heff, hmod, hfr, hal, hbud⟩, hg⟩
    · exact Or.inl ⟨heff.post_ext hle hblks, hs, hb⟩
    · exact Or.inr ⟨gw, hf, hgw, hmd, ⟨mr, mb, al, fr, heff.post_ext hle hblks, hmod, hfr, hal, hbud⟩,
        fun b hb => (hblks b).trans (hg b hb)⟩

theorem gzwa_closeW_spec_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzCloseWPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzCloseWPost prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack → ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨v, owned, file, hargs, hInv, hrdy⟩ := hp
  obtain ⟨_, _, _, _, _, _, _, _, _, hspp, _⟩ := hpo.1 v owned file hargs (gzwa_cw_zlibInv_slot hInv hslot) hrdy
  exact ⟨hspp.1, fun b _ blk hbm hk => (hspp.2 b blk hbm hk).1 id, fun b blk hbm hk => (hspp.2 b blk hbm hk).2⟩

theorem gzwa_closeWC_post_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : GzwaCloseWPostC prog gEnv m0 os0 m0' os0' args rv m1 os') :
    GzwaCloseWPostC prog gEnv m0 os0 m0' os0' args rv m2 os' :=
  gzwa_closeW_post_ext hle hblks hpo

/-- The drop-frame obligation for the post (rebuilt at `m_clean` from the effect clause). -/
theorem gzwa_closeWC_post_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzCloseWPre prog gEnv m0 os0 m_clean os args)
    (hpo : GzwaCloseWPostC prog gEnv m0 os0 m os args rv m_after os') :
    GzwaCloseWPostC prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  obtain ⟨v0, owned0, file0, rfl, hInv0, hrdy0⟩ := hp
  obtain ⟨_, _, hcp0, _⟩ := hpo.1 v0 owned0 file0 rfl (gzwa_cw_zlibInv_slot hInv0 hslot) hrdy0
  have hret : ∃ r : BitVec 32, rv = .int .i32 r := by
    simp only [gzclose_w_contract] at hcp0
    cases rv with
    | «int» k bv => cases k with
      | i32 => exact ⟨bv, rfl⟩
      | i8 | u8 | i16 | u16 | u32 | i64 | u64 => simp at hcp0
    | undef | «void» | ptr _ _ | null | fnPtr _ | vaList _ => simp at hcp0
  obtain ⟨r, rfl⟩ := hret
  rcases hpo.2 v0 owned0 file0 rfl (gzwa_cw_zlibInv_slot hInv0 hslot) hrdy0 with ⟨heff, hs, hb⟩ |
    ⟨gw, hf, hgw, hmd, E, hg⟩
  · refine gzwa_closeW_noopC (heff.post_drop hslot (fun _ _ h => h)) hs hb (fun b _ hs' => ?_)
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
    obtain ⟨_, _, gw0, _, _, _, _, _, _, _, _, hb0, hi0, _, _⟩ := hInv0.lookup_gz (by
      rcases hrdy0 with hc | ⟨_, gb, hpb, hhas⟩
      · cases hc
      simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; exact hhas)
    have hlive0 : ∀ b ∈ gw0.ownedList, (m_clean.blocks b).isSome = true := fun b hb => by
      obtain ⟨blk, h1, _⟩ := hi0.owned_heap b hb; rw [h1]; rfl
    have hgzl : (m_clean.blocks gw0.gzBid).isSome = true := hlive0 _ (by simp [GzWitness.ownedList])
    have hmd0 : readIntField? prog.tags m_clean (.ptr gw0.gzBid 0) "gz_state" "mode" = some 31153 := by
      rw [readIntField?_congr_block prog.tags (hslot.agree _ (hslot.not_mem_of_isSome hgzl)).symm, hb0]
      exact hmd
    have e : gw0 = gw := gzWitness_eq_of_inv hb0 (hslot.gzStateInv hi0) hgw
    subst e
    obtain ⟨mr, mb, al, fr, heff, hmod, hfr, hal, hbud⟩ := E
    have hnone : ∀ b, (m.blocks b).isNone = true → (m_clean.blocks b).isNone = true := by
      intro b hn
      by_cases hbs : b ∈ bs
      · rw [hslot.abs_clean b hbs]; rfl
      · rw [← hslot.agree b hbs]; exact hn
    have hfr_bs : ∀ b ∈ bs, ¬ fr b := fun b hb hf => by
      rcases hfr b hf with h | h
      · exact hslot.not_mem_of_isSome (hlive0 b h) hb
      · obtain ⟨blk, hbk, _⟩ := hslot.is_stack b hb
        rw [hbk] at h; cases h
    refine gzwa_closeW_finalR hi0 hmd0 ⟨mr, mb, al, fr, heff.post_drop hslot hfr_bs,
      fun b hb => (hmod b hb).imp id (hnone b), fun b hb => (hfr b hb).imp id (hnone b), hal, hbud⟩
      (fun b hb => ?_)
    rw [dropBlks_blocks_not_mem _ _ (hslot.not_mem_of_isSome (hlive0 b hb))]
    exact hg b hb

theorem gzwa_gzclose_w_safeC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hCR : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzclose_w
      (GzCloseWPre prog gEnv m0 os0) (GzwaCloseWPostC prog gEnv m0 os0)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzclose_w_contract := by
  have hwp : CallWPTermSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzclose_w
      (GzCloseWPre prog gEnv m0 os0) (GzwaCloseWPostC prog gEnv m0 os0) := by
    refine hCR.toCallWPTermSpec h.prog_fns_gzclose_w rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨v, owned, file, rfl, _, hrdy⟩
    simp only [gzwriteTU_fn_gzclose_w, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv
    rcases hrdy with rfl | ⟨⟨b, rfl⟩, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, 0, rfl⟩
  have hcs : CallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzclose_w
      (GzCloseWPre prog gEnv m0 os0) (GzwaCloseWPostC prog gEnv m0 os0) := by
    refine CallWPTermSpec.to_callSafeSpec hwp (by intro hf; simp [gzwriteTU_fn_gzclose_w, CTy.isVoid, CTy.unqual] at hf) ?_ ?_
    · intro m os args ret m' os' hpre hpo
      rcases hpre with ⟨v, owned, file, rfl, hInv, hrdy⟩
      obtain ⟨_, _, hcp, _⟩ := hpo.1 v owned file rfl hInv hrdy
      obtain ⟨r, rfl⟩ := gzwa_close_w_post_ret hcp
      simpa [gzwriteTU_fn_gzclose_w, CTy.isVoid, castVal_unqual, CTy.unqual] using
        C99.Proof.castVal_int_self m' .i32 r
    · intro m os args ret m' os' hpre hbud hpo
      rcases hpre with ⟨v, owned, file, rfl, hInv, hrdy⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hos_b⟩ := hpo.1 v owned file rfl hInv hrdy
      rw [hos_b]; exact hbud
  refine CallSafeSpec.to_contractSafe h.prog_fns_gzclose_w rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzclose_w
    (by simp [gzwriteTU_fn_gzclose_w, gzclose_w_contract])
    (fun p hp => by
      simp only [gzwriteTU_fn_gzclose_w, List.mem_singleton] at hp
      subst hp; simp [IsSimpleParamTy, CTy.unqual])
    hcs
    (fun v owned m os args hInv hpre hawt _ _ => by
      obtain ⟨file, rfl, _⟩ := argsWellTyped_1 hawt
      exact ⟨v, owned, file, rfl, hInv, hpre⟩)
    (fun v owned m os args ret m' os' hInv hpre hawt _ hmodStream hpo => by
      obtain ⟨file, rfl, _⟩ := argsWellTyped_1 hawt
      obtain ⟨owned', v', hcp, hInv', hownf, hoss, hfr, hnhl, hempty, _⟩ := hpo.1 v owned file rfl hInv hpre
      obtain ⟨r, rfl⟩ := gzwa_close_w_post_ret hcp
      have hnt : ∀ key k, (key, k) ∈ v.streams →
          ([file][0]? ≠ some (.ptr key.1 key.2) ∨
            (match gzclose_w_contract.paramTys[0]?.map CTy.unqual with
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
        have hnot_mod : ¬ gzclose_w_contract.modSet prog.tags owned v m [file] key.1 := fun hm => by
          have hbad := (hmodStream key k hmem hm).1
          dsimp only [gzclose_w_contract, Option.map, CTy.unqual] at hbad
          injection hbad with hs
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
      · simpa [gzwriteTU_fn_gzclose_w, fnDefSig, CTy.isVoid, castVal_unqual, CTy.unqual] using
          C99.Proof.castVal_int_self m' .i32 r
      · refine ⟨fun b hs hna => hfr.1 b hs (fun hb => hna ?_), fun b blk hn hs hna => hfr.2 b blk hn hs (fun hb => hna ?_)⟩ <;>
        · rcases hb with h1 | h2 | h3 | h4 | h5 | h6
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))))




/-- Named continuation (corrected post): `gzclose_w` after the mode test, for a write-mode handle of `ZlibInv`. -/
def GzwaCloseWTailHypC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (v : ClientView) (owned : BlockSet) (gw : GzWitness) (k : ContPost),
    ZlibInv prog gEnv m0 os0 v owned m os → gw.gzBid ∈ v.gzFiles → GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzclose_w (GzwaCloseWPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaCloseWRegs gw.gzBid, stack := [], mem := m, os := os } gzwaCloseWTail

theorem gzwa_closeW_vcC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (HT : GzwaCloseWTailHypC prog gEnv m0 os0 specs.toContracts) :
    vcFn prog zlibPointerConfig specs gzwriteTU_fn_gzclose_w (annotateCStmt {} gzwriteTU_fn_gzclose_w.body)
      (GzCloseWPre prog gEnv m0 os0) (GzwaCloseWPostC prog gEnv m0 os0) := by
  rw [vcFn_nonVoid (ty := .int .i32) rfl rfl rfl]
  rintro m os args _ _ ⟨v, owned, file, rfl, hInv, hrdy⟩
  change vcStmt prog zlibPointerConfig _ (prog.fnStatics "gzclose_w" ++ prog.globalEnv) _ _ _ _
  rw [h.prog_fnStatics_gzclose_w, List.nil_append]
  dsimp only [gzwriteTU_fn_gzclose_w, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost]
  simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hfn_ne : file ≠ .undef := by
    rcases hrdy with rfl | ⟨⟨b, rfl⟩, _⟩ <;> exact Val.noConfusion
  gz_only_decls
  refine ⟨vst_int _, vcBindVal_i32 fun bv hbv => ?_⟩
  subst hbv
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  try simp only [vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by gz_decls, by gz_decls, rfl, ?_⟩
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
    exact gzwa_closeW_noopC (OSLocalEffect.refl m os) rfl rfl (fun _ _ hs => hs)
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
    · refine vcBranch_int_ne_zero (by decide) ?_
      unfold vcStmtGen
      refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
      dsimp only [SymState.exitFn, List.map]; rw [hfs]
      exact gzwa_closeW_noopC (OSLocalEffect.refl m os) rfl rfl (fun _ _ hs => hs)
    · refine vcBranch_int_eq_zero rfl ?_
      exact HT m os v owned gw _ hInv hhas hinv0 f1 rfl

/-- `gzclose_w` against the corrected post, from the named tail `GzwaCloseWTailHypC`. -/
noncomputable def gzwaCloseWSpecC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (HT : GzwaCloseWTailHypC prog gEnv m0 os0 specs.toContracts) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzclose_w
      (GzCloseWPre prog gEnv m0 os0) (GzwaCloseWPostC prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local specs gzwriteTU_fn_gzclose_w (annotateCStmt {} gzwriteTU_fn_gzclose_w.body) _ _
    h.prog_fns_gzclose_w (erase_annotateCStmt {} _)
    (fun q hq => by simp only [gzwriteTU_fn_gzclose_w, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; rfl)
    (Or.inl rfl) (fun hle hb hpo => gzwa_closeWC_post_ext hle hb hpo) (fun hs hp => gzwa_cw_closeR_pre_mono hs hp)
    (fun hs hp hpo => gzwa_closeW_spec_stack hs hp hpo) (fun hs hp hpo => gzwa_closeWC_post_drop hs hp hpo)
    (gzwa_closeW_vcC h userExt specs HT)

/-- **`gzclose_w_safe`** from the named tail of the corrected spec. -/
theorem gzwa_gzclose_w_closed {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (HT : GzwaCloseWTailHypC prog gEnv m0 os0 specs.toContracts) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzclose_w_contract :=
  gzwa_gzclose_w_safeC h (gzwaCloseWSpecC h userExt specs HT)

end Zlib.Proof.GzwriteApi
