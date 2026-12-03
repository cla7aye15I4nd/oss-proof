import Zlib.Proof.Deflate.Api.Copy.Basic
import Zlib.Proof.Deflate.Api.Prime.Prime1

/-!
# `deflateCopy` body VC, segment (a) (`Zlib.Proof.DeflateApiCopy1`)

The NULL check on `dest`, `deflateStateCheck(source)` with `dest->state = Z_NULL` on failure, and
`ss = source->state;`. `deflateCopyVC_of` proves `DeflateCopyVC` from the remaining segment
`DCopyRestSeg` (from `ds = ZALLOC(...)` on).
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof
  Zlib.Proof.InflateInit Zlib.Proof.InflateAux Zlib.Proof.InflateSyncCopy

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

noncomputable def dcSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
      (Zlib.Proof.SpecEnv.insert (chkSpecs h userExt) (zcallocCallSpec h.base))
      (zcfreeCallSpec h.base))
    (memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff userExt))

theorem dcSpecs_chk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (dcSpecs h userExt).toContracts "deflateStateCheck" =
      some (deflateStateCheckSpec h userExt).spec.toCallContract := by
  dsimp only [dcSpecs]
  rw [SpecEnv.toContracts_apply,
    Zlib.Proof.SpecEnv.insert_ne _ _ (by show "deflateStateCheck" ≠ "memcpy"; decide),
    Zlib.Proof.SpecEnv.insert_ne _ _ (by show "deflateStateCheck" ≠ "zcfree"; decide),
    Zlib.Proof.SpecEnv.insert_ne _ _ (by show "deflateStateCheck" ≠ "zcalloc"; decide)]
  have := chkSpecs_ctr h userExt
  rw [SpecEnv.toContracts_apply] at this
  exact this

def dcBodyList : List CStmt :=
  match deflateTU_fn_deflateCopy.body with
  | .block l => l
  | _ => []

def dcPreC : List CStmt :=
  match dcBodyList with
  | a0 :: a1 :: a2 :: a3 :: a4 :: _ => [a0, a1, a2, a3, a4]
  | _ => []

def dcRestC : List CStmt :=
  match dcBodyList with
  | _ :: _ :: _ :: _ :: _ :: rest => rest
  | _ => []

def dcPreAnn : List AnnStmt := (annotateCStmtListAux {} 0 0 dcPreC).1

/-- Post-state shape of `deflateCopy` relative to the state after the source check. -/
def DCopyPostCore (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (mc : Mem) (os : OSState)
    (db : BlockId) (doff : Int64) (r : BitVec IntKind.i32.bits) (m' : Mem) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m' os ∧
  ((r.toInt = 0 ∧ ∃ dw_c,
      DeflateStateInv prog.tags gEnv m' (.ptr db doff) dw_c ∧
      ((∃ dt, readIntField? prog.tags m' (.ptr db doff) "z_stream_s" "data_type" = some dt) ∧
        DeflateRestSlack prog.tags m' dw_c) ∧
      (∀ b ∈ dw_c.ownedList, (mc.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧
        b ≠ os0.errnoBlk ∧ b ≠ db) ∧
      LocalEffect mc m' os os [(db, doff.toInt.toNat, doff.toInt.toNat + 112)]
        (fun _ => False) (fun b => b ∈ dw_c.ownedList) (fun _ => False)) ∨
   (r.toInt ≠ 0 ∧
      LocalEffect mc m' os os [(db, doff.toInt.toNat, doff.toInt.toNat + 112)]
        (fun _ => False) (fun _ => False) (fun _ => False)))

/-- Remaining segment of `deflateCopy`: everything from `ds = ZALLOC(source, 1, sizeof(deflate_state));`. -/
def DCopyRestSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (annRest : List AnnStmt) : Prop :=
  ∀ (K : ContPost) (mc : Mem) (os : OSState) (db : BlockId) (doff : Int64) (sb : BlockId) (soff : Int64)
    (dw : DeflateWitness),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    TypedCell prog.tags mc (.ptr db doff) (.structTy "z_stream_s") →
    (m0.blocks db).isNone = true → db ≠ os0.errnoBlk →
    TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw →
    ((∃ dt, readIntField? prog.tags mc (.ptr sb soff) "z_stream_s" "data_type" = some dt) ∧
      DeflateRestSlack prog.tags mc dw) → sb ∉ dw.ownedList →
    HeapBlocksFreshFromLib m0 os0 dw.ownedList → Zlib.Spec.DisjointByteRanges db doff 112 sb soff 112 → db ∉ dw.ownedList →
    (∀ r m', DCopyPostCore prog gEnv m0 os0 mc os db doff r m' → K.onReturn (.int .i32 r) m' os) →
    vcStmtListGen true prog zlibPointerConfig (dcSpecs h userExt).toContracts gEnv (.int .i32) K
      { regs := [("ss", .ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
          ("ds", .undef, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
          ("source", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))),
          ("dest", .ptr db doff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))],
        stack := [], mem := mc, os := os } annRest

theorem dCopyPostCore_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m mc m' : Mem} {os : OSState}
    {db : BlockId} {doff : Int64} {srcPtr : Val} {r : BitVec IntKind.i32.bits}
    (hmu : MemBlocksUnchanged m mc) (hp : DCopyPostCore prog gEnv m0 os0 mc os db doff r m') :
    DeflateCopyPost prog gEnv m0 os0 m os [.ptr db doff, srcPtr] (.int .i32 r) m' os := by
  obtain ⟨hl, hor⟩ := hp
  refine ⟨rfl, hl, .ptr db doff, srcPtr, r, rfl, rfl, Or.inr ⟨db, doff, rfl, ?_⟩⟩
  rcases hor with ⟨hr0, dw_c, hinv, hdt, hfr, heff⟩ | ⟨hne, heff⟩
  · refine Or.inl ⟨hr0, dw_c, hinv, hdt, fun b hb => ?_, LocalEffect.pre_mu hmu heff⟩
    obtain ⟨h1, h2, h3, h4⟩ := hfr b hb
    exact ⟨by rw [← hmu.2 b]; exact h1, h2, h3, h4⟩
  · exact Or.inr ⟨hne, LocalEffect.pre_mu hmu heff⟩

set_option maxHeartbeats 12000000 in
theorem deflateCopy_vcFn_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (annA : AnnStmt) (annTl : List AnnStmt)
    (hseg : DCopyRestSeg h userExt (annA :: annTl)) :
    vcFn prog zlibPointerConfig (dcSpecs h userExt) deflateTU_fn_deflateCopy
      (.block (dcPreAnn ++ annA :: annTl))
      (DeflateCopyPre prog gEnv m0 os0) (DeflateCopyPost prog gEnv m0 os0) := by
  let fchk := deflateStateCheckSpec h userExt
  have hgz_chk : gEnv.lookup "deflateStateCheck" = none := h.base.gEnv_lookup_none "deflateStateCheck" (by decide)
  have hec_chk : Sem.enumConst? prog.tags "deflateStateCheck" = none := by
    rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, destPtr, srcPtr, rfl, hdest_or, hsrc_or⟩
  dsimp only [deflateTU_fn_deflateCopy, dcPreAnn, dcPreC, dcBodyList,
    annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map, List.cons_append, List.nil_append]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  dapi_steps
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, ?_⟩
  rcases hdest_or with rfl | ⟨db, doff, rfl, htc_d, hm0_db, hdb_ne_err⟩
  · refine ⟨nofun, ?_⟩
    bz_steps
    first
      | exact ⟨fun _ => ⟨⟨by decide, by decide⟩, rfl, hlib, .null, srcPtr, _, rfl, rfl,
          Or.inl ⟨rfl, by decide, MemBlocksUnchanged.refl m⟩⟩, fun hc => False.elim (hc (by decide))⟩
  · refine ⟨nofun, ?_⟩
    bz_steps
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    simp only [hgz_chk, hec_chk, h.prog_fnProtos_deflateStateCheck]
    change match (dcSpecs h userExt).toContracts "deflateStateCheck" with
      | none => False | some spec => _
    rw [dcSpecs_chk h userExt]; dsimp only [CallSpec.toCallContract]
    refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq]; rfl, fchk.variadic_eq.symm, ?_⟩
    dapi_steps
    rcases hsrc_or with rfl | ⟨sb, soff, dw, rfl, htc_s, hdw, hdt_s, hsb_not, hfresh, hdest_disj⟩
    · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
          [(.null, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.null] := by
        rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inl rfl)
      refine ⟨nofun, ?_⟩
      rw [hco]; dsimp only; rw [fchk.pre_eq]
      refine ⟨⟨hlib, .null, rfl, Or.inl rfl⟩, ?_⟩
      intro rv_chk m1 os1 hpo1
      rw [fchk.post_eq] at hpo1
      rcases hpo1 with ⟨hmu1, rfl, hlib1, _, hargs', hdisj⟩
      injection hargs' with hp'; subst hp'
      have hrv1 : rv_chk = .int .i32 1 := by
        rcases hdisj with ⟨_, hr⟩ | ⟨⟨_, hbad⟩, _⟩
        · exact hr
        · simp [DeflateStateCheckReady, readField?] at hbad
      subst hrv1
      bz_steps
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      have sh_d := SymHeap1.init (os := os1)
        (typedCell_to_structAt_zStream h (typedCell_congr_blocks (fun b => hmu1.2 b) htc_d))
      (try vc_step); symheap_write; dapi_steps
      symheap_write_null1 sh_d , "state" , ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩
      rename_i _ sh_d
      dapi_steps
      have heff_err : LocalEffect m sh_d.mem os1 os1 [(db, doff.toInt.toNat, doff.toInt.toNat + 112)]
          (fun _ => False) (fun _ => False) (fun _ => False) :=
        (le_widen (LocalEffect.of_roExt (MemUnchanged.roExt hmu1)) (fun _ h => by cases h)).trans_same sh_d.eff
      first
        | exact ⟨⟨by decide, by decide⟩, rfl, sh_d.libGlobalsOk hlib1, .ptr db doff, .null, _, rfl, rfl,
            Or.inr ⟨db, doff, rfl, Or.inr ⟨by decide, heff_err⟩⟩⟩
    · obtain ⟨hdb_ne_sb, hdb_not_own⟩ := hdest_disj db doff rfl
      have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
          [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
        rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
      refine ⟨nofun, ?_⟩
      rw [hco]; dsimp only; rw [fchk.pre_eq]
      refine ⟨⟨hlib, .ptr sb soff, rfl, Or.inr ⟨sb, soff, rfl, htc_s, Or.inr ⟨dw.stBid, hdw.1.toStateCheckReady⟩⟩⟩, ?_⟩
      intro rv_chk m1 os1 hpo1
      rw [fchk.post_eq] at hpo1
      rcases hpo1 with ⟨hmu1, hos1, hlib1, _, hargs', hdisj⟩
      subst os1; injection hargs' with hp'; subst hp'
      have hrv0 : rv_chk = .int .i32 0 := by
        rcases hdisj with ⟨hbad, _⟩ | ⟨_, hr⟩
        · rcases hbad with hbad | hbad | hbad | hbad
          · cases hbad
          · rw [hdw.1.2.2.2.1] at hbad; cases hbad
          · rw [hdw.1.2.2.2.2.1] at hbad; cases hbad
          · rw [hdw.1.2.2.1] at hbad; cases hbad
        · exact hr
      subst hrv0
      bz_steps
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      have hok_s := zStreamLayoutOK_of_init h
      have hdw_c : DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw := DeflateStateInv.congr_all hmu1.2 hdw
      have hdt_c : (∃ dt, readIntField? prog.tags m1 (.ptr sb soff) "z_stream_s" "data_type" = some dt) ∧
          DeflateRestSlack prog.tags m1 dw := by
        obtain ⟨⟨dt, hdt⟩, hslk⟩ := hdt_s
        exact ⟨⟨dt, (readIntField?_congr_block prog.tags (hmu1.2 sb)).trans hdt⟩,
          DeflateRestSlack.congr_block (hmu1.2 _) hslk⟩
      have hst_f := hdw_c.1.2.2.1
      refine vcExprR_arrow_readField?_schema hok_s
        (pty := .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))
        (sty := .typedef "z_stream" (.structTy "z_stream_s"))
        (fd := (zStreamSchema.field? "state").getD ⟨"", 0, .void, 0, 0⟩)
        rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hst_f ?_
      dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
        vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, beq_self_eq_true, ↓reduceIte, Sem.assignOpToBin?, vcBindVal]
      refine ⟨by decide, rfl, Or.inr ⟨dw.stBid, 0, rfl⟩, ?_⟩; rintro _ rfl
      dapi_steps
      exact hseg _ m1 os db doff sb soff dw hlib1 (typedCell_congr_blocks (fun b => hmu1.2 b) htc_d) hm0_db hdb_ne_err
        (typedCell_congr_blocks (fun b => hmu1.2 b) htc_s) hdw_c hdt_c hsb_not hfresh hdb_ne_sb hdb_not_own
        (fun r m' hp => dCopyPostCore_pre hmu1 hp)

/-- `DeflateCopyVC` from the remaining segment `DCopyRestSeg`. -/
theorem deflateCopyVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hrest : ∃ (annA : AnnStmt) (annTl : List AnnStmt),
      AnnStmt.eraseList (annA :: annTl) = dcRestC ∧ DCopyRestSeg h userExt (annA :: annTl)) :
    DeflateCopyVC h userExt := by
  obtain ⟨annA, annTl, her, hseg⟩ := hrest
  refine ⟨.block (dcPreAnn ++ annA :: annTl), dcSpecs h userExt, ?_, deflateCopy_vcFn_pre h userExt annA annTl hseg⟩
  show CStmt.block (AnnStmt.eraseList (dcPreAnn ++ annA :: annTl)) = _
  rw [eraseList_append_pr, her]
  rfl

/-- `ContractSafe` for `deflateCopy`, given the body after `ss = source->state;`. -/
theorem deflateCopy_safe_of_rest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hrest : ∃ (annA : AnnStmt) (annTl : List AnnStmt),
      AnnStmt.eraseList (annA :: annTl) = dcRestC ∧ DCopyRestSeg h userExt (annA :: annTl)) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateCopy_contract :=
  deflateCopy_safe_of h (deflateCopyVC_of h userExt hrest)

end Zlib.Proof.DeflateApi
