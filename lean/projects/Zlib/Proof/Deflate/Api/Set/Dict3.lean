import Zlib.Proof.Deflate.Api.Set.Dict2
import Zlib.Proof.Deflate.Api.Prime.Prime1
import Zlib.Proof.Deflate.Fill.WindowClosed

/-!
# `deflateSetDictionary` body VC, prologue (`Zlib.Proof.DeflateApiSetDict3`)
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

noncomputable def sdSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
      (Zlib.Proof.SpecEnv.insert (chkSpecs h userExt) (adler32_vcTermSpec (ext := zlibExt userExt) h.base))
      (fillWindowSpecStrong h userExt).spec)
    (memsetSpec h.prog_fns_memset (zlibExt_memset_iff_dw userExt))

theorem sdSpecs_chk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (sdSpecs h userExt).toContracts "deflateStateCheck" =
      some (deflateStateCheckSpec h userExt).spec.toCallContract := by
  have hs : (fillWindowSpecStrong h userExt).spec.sym = "fill_window" := (fillWindowSpecStrong h userExt).sym_eq
  dsimp only [sdSpecs]
  rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by show "deflateStateCheck" ≠ "memset"; decide),
    Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hs]; decide),
    Zlib.Proof.SpecEnv.insert_ne _ _ (by show "deflateStateCheck" ≠ "adler32"; decide)]
  have := chkSpecs_ctr h userExt
  rw [SpecEnv.toContracts_apply] at this
  exact this

theorem sdSpecs_ms {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (sdSpecs h userExt).toContracts "memset" =
      some (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)).toCallContract := by
  dsimp only [sdSpecs]
  rw [SpecEnv.toContracts_apply,
    ← (show (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)).sym = "memset"
      from rfl), Zlib.Proof.SpecEnv.insert_self]
  rfl

def sdBodyList : List CStmt :=
  match deflateTU_fn_deflateSetDictionary.body with
  | .block l => l
  | _ => []

def sdPreC : List CStmt :=
  match sdBodyList with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: _ => [a0, a1, a2, a3, a4, a5, a6]
  | _ => []

def sdRestC : List CStmt :=
  match sdBodyList with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest => rest
  | _ => []

def sdPreAnn : List AnnStmt := (annotateCStmtListAux {} 0 0 sdPreC).1

theorem SetDictMutPost.pre_mu {prog : Prog} {gEnv : Env} {m mc m' : Mem} {os : OSState} {sb : BlockId}
    {soff : Int64} (hmu : MemBlocksUnchanged m mc)
    (h : SetDictMutPost prog gEnv mc os (.ptr sb soff) m') : SetDictMutPost prog gEnv m os (.ptr sb soff) m' := by
  rcases h with hmu' | ⟨sb', so', dw, hp, hdw, hdw', hdt, heff⟩
  · exact Or.inl ⟨Nat.le_trans hmu.1 hmu'.1, fun b => (hmu'.2 b).trans (hmu.2 b)⟩
  · injection hp with h1 h2; subst h1 h2
    exact Or.inr ⟨_, _, dw, rfl, DeflateStateInv.congr_all (fun b => (hmu.2 b).symm) hdw, hdw', hdt,
      LocalEffect.pre_mu hmu heff⟩

def sdRegs (stBid : BlockId) (dictPtr : Val) (dlen : BitVec IntKind.u32.bits) (strmPtr : Val) : RegEnv :=
  [("next", .undef, (CTy.int IntKind.u8).const_.ptr),
   ("avail", .undef, .int .u32), ("wrap", .undef, .int .i32),
   ("n", .undef, .typedef "uInt" (.int .u32)),
   ("str", .undef, .typedef "uInt" (.int .u32)),
   ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
   ("dictLength", .int .u32 dlen, .typedef "uInt" (.int .u32)),
   ("dictionary", dictPtr, (CTy.typedef "Bytef" (.typedef "Byte" (.int .u8))).const_.ptr),
   ("strm", strmPtr, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]

/-- Remaining segment of `deflateSetDictionary` after `s = strm->state;` (the `wrap` / `status` /
`lookahead` guards onward). -/
def SDRestSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (annRest : List AnnStmt) : Prop :=
  ∀ (K : ContPost) (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (dictB : BlockId) (dictOff : Int64) (dlen : BitVec IntKind.u32.bits),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw → SDEnt prog.tags mc (.ptr sb soff) dw → sb ∉ dw.ownedList →
    (∃ v, readField? prog.tags mc (.ptr sb soff) "z_stream_s" "next_in" = some v) →
    (∃ n, readNatField? prog.tags mc (.ptr sb soff) "z_stream_s" "avail_in" = some n) →
    (∃ n, readNatField? prog.tags mc (.ptr sb soff) "z_stream_s" "total_in" = some n) →
    Readable mc (.ptr dictB dictOff) dlen.toNat →
    DisjointFrom (.ptr dictB dictOff) (fun b => b ∈ dw.ownedList ∨ b = sb) →
    (∀ (r : BitVec IntKind.i32.bits) (m' : Mem), LibGlobalsOk prog gEnv m0 os0 m' os →
      SetDictMutPost prog gEnv mc os (.ptr sb soff) m' → K.onReturn (.int .i32 r) m' os) →
    vcStmtListGen true prog zlibPointerConfig (sdSpecs h userExt).toContracts gEnv (.int .i32) K
      { regs := sdRegs dw.stBid (.ptr dictB dictOff) dlen (.ptr sb soff), stack := [], mem := mc, os := os } annRest

theorem typedCell_congr_blocks' {tags : TypeEnv} {m1 m2 : Mem} {sb : BlockId} {soff : Int64} {ty : CTy}
    (hblks : ∀ b, m2.blocks b = m1.blocks b) (htc : TypedCell tags m1 (.ptr sb soff) ty) :
    TypedCell tags m2 (.ptr sb soff) ty := by
  rcases htc with ⟨_, _, blk, hpt, hb, hp, hin, hal⟩
  cases hpt
  exact ⟨sb, soff, blk, rfl, (hblks sb).trans hb, hp, hin, hal⟩

theorem readable_congr_sd {m1 m2 : Mem} {p : Val} {len : Nat}
    (hblks : ∀ b, m2.blocks b = m1.blocks b) (h : Readable m1 p len) : Readable m2 p len := by
  rcases h with ⟨b, off, blk, rfl, hb, hin, hbytes⟩
  exact ⟨b, off, blk, rfl, (hblks b).trans hb, hin, hbytes⟩

set_option maxHeartbeats 12000000 in
theorem deflateSetDict_vcFn_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (annA : AnnStmt) (annTl : List AnnStmt)
    (hseg : SDRestSeg h userExt (annA :: annTl)) :
    vcFn prog zlibPointerConfig (sdSpecs h userExt) deflateTU_fn_deflateSetDictionary
      (.block (sdPreAnn ++ annA :: annTl))
      (DeflateSetDictPre prog gEnv m0 os0) (DeflateSetDictPost prog gEnv m0 os0) := by
  let fchk := deflateStateCheckSpec h userExt
  have hgz_chk : gEnv.lookup "deflateStateCheck" = none := h.base.gEnv_lookup_none "deflateStateCheck" (by decide)
  have hec_chk : Sem.enumConst? prog.tags "deflateStateCheck" = none := by
    rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, dictPtr, dlen, rfl, hst_or⟩
  dsimp only [deflateTU_fn_deflateSetDictionary, sdPreAnn, sdPreC, sdBodyList,
    annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map, List.cons_append, List.nil_append]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  dapi_steps
  have hs4 : sizeofTy prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int]; rfl
  have ha4 : alignofTy prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← alignofTy_unqual]; simp only [CTy.unqual, alignofTy_int]; rfl
  simp only [hs4, ha4, sizeofTy_int, alignofTy_int, sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, ?_⟩
  simp only [hgz_chk, hec_chk, h.prog_fnProtos_deflateStateCheck]
  change match (sdSpecs h userExt).toContracts "deflateStateCheck" with
    | none => False | some spec => _
  rw [sdSpecs_chk h userExt]; dsimp only [CallSpec.toCallContract]
  refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq]; rfl, fchk.variadic_eq.symm, ?_⟩
  dapi_steps
  rcases hst_or with rfl | ⟨sb, soff, dw, rfl, htc, hdw, hent, hsb_not, hni, hai, hti, hdict⟩
  · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.null, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.null] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inl rfl)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨by decide, ⟨hlib, .null, rfl, Or.inl rfl⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, rfl, hlib', _, hargs', hdisj⟩
    injection hargs' with hp'; subst hp'
    have hrv1 : rv_chk = .int .i32 1 := by
      rcases hdisj with ⟨_, hr⟩ | ⟨⟨_, hbad⟩, _⟩
      · exact hr
      · simp [DeflateStateCheckReady, readField?] at hbad
    subst hrv1
    bz_steps
    exact ⟨fun _ => ⟨fun _ => ⟨⟨by decide, by decide⟩, rfl, hlib', _, _, _, _, rfl, rfl, Or.inl hmu⟩,
      fun hc => False.elim (hc (by decide))⟩, fun hc => False.elim (hc (by decide))⟩
  · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨(fun hbad => by cases hbad), ⟨hlib, .ptr sb soff, rfl, Or.inr ⟨sb, soff, rfl, htc, Or.inr ⟨dw.stBid, hdw.1.toStateCheckReady⟩⟩⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, hos_chk, hlib', _, hargs', hdisj⟩
    subst os_chk; injection hargs' with hp'; subst hp'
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
    have hpost_mu : ∀ (r : BitVec IntKind.i32.bits),
        DeflateSetDictPost prog gEnv m0 os0 m os [Val.ptr sb soff, dictPtr, Val.int IntKind.u32 dlen]
          (Val.int IntKind.i32 r) m_chk os := fun r => ⟨rfl, hlib', _, _, _, r, rfl, rfl, Or.inl hmu⟩
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    rcases hdict with rfl | ⟨hrd, hdj⟩
    · bz_steps
      first
        | exact ⟨fun _ => ⟨fun _ => ⟨⟨by decide, by decide⟩, hpost_mu _⟩, fun hc => False.elim (hc (by decide))⟩,
            fun hc => False.elim (hc (by decide))⟩
        | exact ⟨fun _ => ⟨⟨by decide, by decide⟩, hpost_mu _⟩, fun hc => False.elim (hc (by decide))⟩
    · obtain ⟨dB, dOff, dblk, rfl, _⟩ := id hrd
      bz_steps
      refine ⟨fun hc => absurd rfl hc, fun _ => ?_⟩
      have hok_s := zStreamLayoutOK_of_init h
      have hdw_c : DeflateStateInv prog.tags gEnv m_chk (.ptr sb soff) dw := DeflateStateInv.congr_all hmu.2 hdw
      have hst_f := hdw_c.1.2.2.1
      refine ⟨fun hc => absurd rfl hc, fun _ => ?_⟩
      refine vcExprR_arrow_readField?_schema hok_s (x := "strm") (fld := "state") (mv := [])
        (pty := .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))
        (sty := .typedef "z_stream" (.structTy "z_stream_s"))
        (fd := (zStreamSchema.field? "state").getD ⟨"", 0, .void, 0, 0⟩)
        rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hst_f ?_
      dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
        vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, beq_self_eq_true, ↓reduceIte, Sem.assignOpToBin?, vcBindVal]
      refine ⟨by decide, rfl, Or.inr ⟨dw.stBid, 0, rfl⟩, ?_⟩; rintro _ rfl
      dapi_steps
      have hag := fun b => hmu.2 b
      exact hseg _ m_chk os sb soff dw dB dOff dlen hlib' (typedCell_congr_blocks' hag htc) hdw_c (sdEnt_congr hag hent) hsb_not
        (let ⟨v, hv⟩ := hni; ⟨v, (readField?_congr_block prog.tags (hag sb)).trans hv⟩)
        (let ⟨v, hv⟩ := hai; ⟨v, (readNatField?_congr_block prog.tags (hag sb)).trans hv⟩)
        (let ⟨v, hv⟩ := hti; ⟨v, (readNatField?_congr_block prog.tags (hag sb)).trans hv⟩)
        (readable_congr_sd hag hrd) hdj
        (fun r m' hl hp => ⟨rfl, hl, _, _, _, r, rfl, rfl, SetDictMutPost.pre_mu hmu hp⟩)

/-- `DeflateSetDictVC` from the remaining segment `SDRestSeg`. -/
theorem deflateSetDictVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hrest : ∃ (annA : AnnStmt) (annTl : List AnnStmt),
      AnnStmt.eraseList (annA :: annTl) = sdRestC ∧ SDRestSeg h userExt (annA :: annTl)) :
    DeflateSetDictVC h userExt := by
  obtain ⟨annA, annTl, her, hseg⟩ := hrest
  refine ⟨.block (sdPreAnn ++ annA :: annTl), sdSpecs h userExt, ?_, deflateSetDict_vcFn_pre h userExt annA annTl hseg⟩
  show CStmt.block (AnnStmt.eraseList (sdPreAnn ++ annA :: annTl)) = _
  rw [eraseList_append_pr, her]
  rfl

/-- `ContractSafe` for `deflateSetDictionary`, given the body after `s = strm->state;`. -/
theorem deflateSetDictionary_safe_of_rest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hrest : ∃ (annA : AnnStmt) (annTl : List AnnStmt),
      AnnStmt.eraseList (annA :: annTl) = sdRestC ∧ SDRestSeg h userExt (annA :: annTl)) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateSetDictionary_contract :=
  deflateSetDictionary_safe_of h (deflateSetDictVC_of h userExt hrest)

end Zlib.Proof.DeflateApi
