import Zlib.Proof.GzreadApiGetc_
import Zlib.Proof.GzwriteApiCloseW

/-! # `gzclose_r` body, segment 1 (`Zlib.Proof.GzreadApiCloseR`)

`gzra_closeR_vc`: the `vcFn` of `gzclose_r` against `GzCloseRPre` / `FrozenGzCloseRPost` for `file == NULL` and
`state->mode != GZ_READ` (both `return Z_STREAM_ERROR` without effect), from the named continuation
`GzraCloseRTailHyp` (`inflateEnd` and the buffer frees under `size`, `gz_error(state, Z_OK, NULL)`, `free(path)`,
`close(fd)`, `free(state)`, the return).  Same structure as `GzwriteApi.gzwa_closeW_vc`. -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- An effect-free return of `gzclose_r` meets its frozen post when the handle block (if any) is live. -/
theorem gzra_closeR_noop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {file : Val} {r : BitVec 32}
    (hlive : ∀ b, PtrBlock file = some b → (m.blocks b).isSome = true) :
    FrozenGzCloseRPost prog gEnv m0 os0 m os [file] (.int .i32 r) m os := by
  refine ⟨fun v owned file' hargs hInv _ => ?_, fun v owned file' hargs hInv _ => ?_⟩
  · simp only [List.cons.injEq, and_true] at hargs; subst hargs
    have hc : v.closeGz file m = v := by
      unfold ClientView.closeGz
      split
      · rename_i b hb
        have hs := hlive b hb
        cases hmb : m.blocks b with
        | none => rw [hmb] at hs; cases hs
        | some _ => simp
      · rfl
    refine ⟨owned, v, ?_, hInv, fun b hb => Or.inl hb, OSLocalEffect.to_osStepPreserved (OSLocalEffect.refl m os),
      ⟨fun _ _ _ => rfl, fun b blk h1 h2 _ => by rw [h1] at h2; cases h2⟩, fun b blk hb _ => Or.inl (by simp [hb]),
      hInv.empty_owned, StackPostPreserved.refl m _, rfl⟩
    simp only [gzclose_r_contract]; exact hc.symm
  · exact ⟨[], fun _ => False, fun _ => False, fun _ => False, OSLocalEffect.refl m os, rfl,
      fun b hb => hb.elim (fun ht => absurd ht (touchesBlock_nil b)) (fun h => h.elim False.elim False.elim),
      fun _ h => h⟩

def gzraCloseRTail : List AnnStmt :=
  match annotateCStmt {} gzreadTU_fn_gzclose_r.body with
  | .block ss => ss.drop 5
  | _ => []

abbrev gzraCloseRRegs (gz : BlockId) : RegEnv :=
  [("state", .ptr gz 0, .typedef "gz_statep" (.ptr gzStateAnonTy)), ("err", .undef, .int .i32), ("ret", .undef, .int .i32),
    ("file", .ptr gz 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))]

/-- Named continuation: `gzclose_r` after the mode test, for a write-mode handle of `ZlibInv`. -/
def GzraCloseRTailHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (v : ClientView) (owned : BlockSet) (gw : GzWitness) (k : ContPost),
    ZlibInv prog gEnv m0 os0 v owned m os → gw.gzBid ∈ v.gzFiles → GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    k.onReturn = (fnEntryPost gzreadTU_fn_gzclose_r (FrozenGzCloseRPost prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzraCloseRRegs gw.gzBid, stack := [], mem := m, os := os } gzraCloseRTail

theorem gzra_closeR_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (HT : GzraCloseRTailHyp prog gEnv m0 os0 specs.toContracts) :
    vcFn prog zlibPointerConfig specs gzreadTU_fn_gzclose_r (annotateCStmt {} gzreadTU_fn_gzclose_r.body)
      (GzCloseRPre prog gEnv m0 os0) (FrozenGzCloseRPost prog gEnv m0 os0) := by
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
    exact gzra_closeR_noop (fun b hb => by simp [PtrBlock] at hb)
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
      exact gzra_closeR_noop hlive

/-- `gzclose_r` as the frozen `FrozenCallSpec`, from the tail continuation. -/
noncomputable def gzraCloseRSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (hspec : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → GzCloseRPre prog gEnv m0 os0 m_clean os args →
      FrozenGzCloseRPost prog gEnv m0 os0 m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧
      (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack → ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack))
    (hdrop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → GzCloseRPre prog gEnv m0 os0 m_clean os args →
      FrozenGzCloseRPost prog gEnv m0 os0 m os args rv m_after os' →
      FrozenGzCloseRPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os')
    (hext : ∀ {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val},
      m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      FrozenGzCloseRPost prog gEnv m0 os0 m0' os0' args rv m1 os' → FrozenGzCloseRPost prog gEnv m0 os0 m0' os0' args rv m2 os')
    (hmono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → GzCloseRPre prog gEnv m0 os0 m_clean os args → GzCloseRPre prog gEnv m0 os0 m os args)
    (HT : GzraCloseRTailHyp prog gEnv m0 os0 specs.toContracts) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gzclose_r
      (GzCloseRPre prog gEnv m0 os0) (FrozenGzCloseRPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local specs gzreadTU_fn_gzclose_r (annotateCStmt {} gzreadTU_fn_gzclose_r.body) _ _
    h.prog_fns_gzclose_r (erase_annotateCStmt {} _)
    (fun q hq => by simp only [gzreadTU_fn_gzclose_r, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; rfl)
    (Or.inl rfl) hext hmono hspec hdrop (gzra_closeR_vc h userExt specs HT)

end Zlib.Proof.GzreadApi
