import Zlib.Proof.Gzread.Api.Getc_

/-! # `gzungetc(c, file)`: body pre/post on the shifted arguments and the `ContractSafe` bridge
(`Zlib.Proof.GzreadPubUngetc1`) -/

namespace Zlib.Proof.GzreadPub
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi
set_option maxRecDepth 200000

/-- Body precondition of `gzungetc(c, file)`: `GzraPre` on `[file]`. -/
def GzrpUPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ c file, args = [c, file] ∧ (∃ cb : BitVec 32, c = .int .i32 cb) ∧ GzraPre prog gEnv m0 os0 m os [file]

/-- The pending-skip rest clause `skip ≠ 0 → x.have = 0` at a state. -/
def GzrpRestOK (tags : TypeEnv) (m : Mem) (gz : BlockId) : Prop :=
  ∀ s, readIntField? tags m (.ptr gz 0) "gz_state" "skip" = some s → s ≠ 0 →
    readNatField? tags m (.ptr gz 0) "gzFile_s" "have" = some 0

theorem gzrp_readRest_of_restOK {tags : TypeEnv} {m : Mem} {gz : BlockId} (h : GzrpRestOK tags m gz) :
    GzReadRest tags m gz := fun s x hs hx hne => by
  have e := h s hs hne
  rw [hx] at e; cases e; rfl

theorem gzrp_restOK_of_readRest {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw) (h : GzReadRest tags m gw.gzBid) :
    GzrpRestOK tags m gw.gzBid := fun s hs hne => by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, xHave, _, _, _, _, _, _, _, _, _, _, _, _, f12, _⟩ := hinv
  rw [f12, h s xHave hs f12 hne]

theorem gzrp_rest_congr_block {tags : TypeEnv} {m m' : Mem} {gz : BlockId} (hb : m'.blocks gz = m.blocks gz)
    (h : GzrpRestOK tags m gz) : GzrpRestOK tags m' gz := fun s hs hne => by
  rw [readNatField?_congr_block tags hb]
  exact h s (by rw [← readIntField?_congr_block tags hb]; exact hs) hne

/-- Body postcondition of `gzungetc(c, file)`: `GzraPost` on `[file]`, and the pending-skip rest clause is
re-established at exit (given it at entry). -/
def GzrpUPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (args : List Val)
    (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ c file, args = [c, file] ∧ GzraPost gzraRetI32 prog gEnv m0 os0 m os [file] ret m' os' ∧
    ∀ gb, file = .ptr gb 0 → GzrpRestOK prog.tags m gb → GzrpRestOK prog.tags m' gb

theorem gzrp_gzungetc_safeOfVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → StreamsApartStrerror v os)
    {specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)} {cfgS cfgT : AnnConfig}
    (V : vcFnSafeSplit prog zlibPointerConfig specs gzreadTU_fn_gzungetc
      (annotateCStmt cfgS gzreadTU_fn_gzungetc.body) (annotateCStmt cfgT gzreadTU_fn_gzungetc.body)
      (GzrpUPre prog gEnv m0 os0) (GzrpUPost prog gEnv m0 os0)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzungetc_contract := by
  refine vcFnSafeSplit_to_contractSafe (pre := GzrpUPre prog gEnv m0 os0) (post := GzrpUPost prog gEnv m0 os0)
    h.prog_fns_gzungetc rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzungetc rfl
    (fun q hq => by
      simp only [gzreadTU_fn_gzungetc, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> trivial)
    (erase_annotateCStmt _ _) (erase_annotateCStmt _ _)
    (Or.inr ⟨rfl, fun _ _ _ rv _ _ ⟨_, _, _, hp, _⟩ => by obtain ⟨r, rfl⟩ := hp.1; exact ⟨r, rfl⟩⟩)
    (fun _ _ _ _ _ _ _ hle hblks ⟨c, f, ha, hp, hR⟩ => ⟨c, f, ha, gzra_post_ext hle hblks hp,
      fun gb hf h0 => gzrp_rest_congr_block (hblks gb) (hR gb hf h0)⟩)
    (fun _ _ _ _ _ _ _ hb ⟨_, _, _, hp, _⟩ => hp.2.2.1 hb) V ?_ ?_
  · intro v owned m os args hInv hcp _ _ _
    dsimp only [gzungetc_contract] at hcp
    split at hcp
    · refine ⟨_, _, rfl, ⟨_, rfl⟩, hInv.toLibGlobalsOk, _, [], rfl, ?_⟩
      rcases hcp with rfl | ⟨⟨b0, rfl⟩, gb, hpb, hhas⟩
      · exact Or.inl rfl
      simp only [PtrBlock, Option.some.injEq] at hpb
      subst hpb
      obtain ⟨_, _, gw, _, _, _, _, _, _, _, _, hgb, hgwinv, hgw_own, hfresh⟩ := hInv.lookup_gz hhas
      subst hgb
      exact Or.inr ⟨gw, rfl, hgwinv, hfresh,
        fun b hb => let ⟨h1, h2, h3, h4⟩ := hInv.strerrorValid hb; ⟨fun hm => h1 (hgw_own b hm), h2, h3, h4⟩,
        hInv.gzMsgSafe gw.gzBid hhas⟩
    · exact False.elim hcp
  · intro v owned m os args ret m' os' hInv hcp _ _ _ hpo
    obtain ⟨c0, file, rfl, hpo, hR⟩ := hpo
    dsimp only [gzungetc_contract] at hcp ⊢
    split at hcp
    · rename_i bv file' heq
      simp only [List.cons.injEq, and_true] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨hr, _, _, hcase⟩ := hpo
      obtain ⟨r, rfl⟩ := hr
      refine ⟨.int .i32 r, by
        show Sem.castVal m' (.int .i32) (.int .i32 r) = some (.int .i32 r)
        exact (vst_int (ty := .int .i32) (k := .i32) r).castVal_self m', ?_⟩
      rcases hcase with ⟨heff, hstr⟩ | ⟨gb, hhd, hmode, hstep⟩
      · have hInv' := hInv.os_ro heff hstr
        exact ⟨owned, v, by simp,
          fun key k hmem _ => by
            have hbeq : m'.blocks key.1 = m.blocks key.1 :=
              OSLocalEffect.blocks_eq_of_isSome heff (hInv.stream_blk_some hmem)
                (touchesBlock_nil _) id id (hInv.stream_ne_errno hmem) (fun _ => hstr)
            simp [Mem.readBytes, hbeq],
          hInv', fun b hb => Or.inl hb, OSLocalEffect.to_osStepPreserved heff,
          OSLocalEffect.to_framePreserved heff (fun b _ hna => ⟨touchesBlock_nil b, id, id,
            fun he => hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))), fun _ => hstr⟩) (fun _ _ _ h => h),
          OSLocalEffect.to_noHeapLeak heff (fun _ h => h.elim), hInv'.empty_owned⟩
      · simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        rcases hcp with hc | ⟨_, gb', hpb, hhas⟩
        · cases hc
        simp only [PtrBlock, Option.some.injEq] at hpb
        subst hpb
        obtain ⟨_, _, gw, _, _, _, _, _, _, _, _, hgb, hgwinv, hgw_own, hfresh⟩ := hInv.lookup_gz hhas
        subst hgb
        obtain ⟨gw', F, hT⟩ := hstep gw rfl hgwinv (gzra_stepPre_of_inv hInv hhas hgwinv hgw_own hfresh hmode)
        have hRest : GzReadRest prog.tags m' gw'.gzBid := by
          have hok := hR _ rfl (gzrp_restOK_of_readRest hgwinv (hInv.gzReadRest gw.gzBid hhas))
          rw [F.1.2.2.1]; exact gzrp_readRest_of_restOK hok
        obtain ⟨owned', hfr, hgw'own, hInv'⟩ :=
          gzra_invStep_of_apart hInv hhas hgwinv (hW10 _ _ _ _ hInv) F hT hRest
        obtain ⟨_, mr, mb, heff, hmodF⟩ := F
        have hnt_streams : ∀ key k, (key, k) ∈ v.streams →
            ([Val.int .i32 bv, .ptr gw.gzBid 0][0]? ≠ some (.ptr key.1 key.2) ∨
              (match gzungetc_contract.paramTys[0]?.map CTy.unqual with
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
            (hfr key.1 ho').elim hnot_own (fun hn => by rw [Option.isNone_iff_eq_none.mp hn] at hsome; cases hsome)
          have hbeq : m'.blocks key.1 = m.blocks key.1 :=
            OSLocalEffect.blocks_eq_of_isSome heff hsome
              (fun ht => by
                rcases hmodF key.1 (Or.inl ht) with h | h | h
                · exact hnot_own (hgw_own _ h)
                · exact hnot_own' (hgw'own _ h)
                · exact h.elim)
              (fun hm => by
                rcases hmodF key.1 (Or.inr hm) with h | h | h
                · exact hnot_own (hgw_own _ h)
                · exact hnot_own' (hgw'own _ h)
                · exact h.elim)
              (fun hf => hnot_own (hgw_own _ hf.1))
              (hInv.stream_ne_errno hmem)
              (fun hs => False.elim (hInv.strerrorApart key k hmem hs))
          simp [Mem.readBytes, hbeq]
        refine ⟨owned', v, by simp, hnt_streams, hInv', hfr, OSLocalEffect.to_osStepPreserved heff, ?_,
          OSLocalEffect.to_noHeapLeak heff (fun b ha => hgw'own b ha.1), hInv'.empty_owned⟩
        refine OSLocalEffect.to_framePreserved heff (fun b _ hna => ⟨fun ht => hna ?_, fun hm => hna ?_,
          fun hf => hna (Or.inl (hgw_own b hf.1)), fun he => hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))),
          fun hs => absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs)))))) hna⟩)
          (fun b _ hna ha => hna (Or.inr (Or.inl (hgw'own b ha.1))))
        · rcases hmodF b (Or.inl ht) with h | h | h
          · exact Or.inl (hgw_own b h)
          · exact Or.inr (Or.inl (hgw'own b h))
          · exact h.elim
        · rcases hmodF b (Or.inr hm) with h | h | h
          · exact Or.inl (hgw_own b h)
          · exact Or.inr (Or.inl (hgw'own b h))
          · exact h.elim
    · exact False.elim hcp

end Zlib.Proof.GzreadPub
