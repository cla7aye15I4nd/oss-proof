import Zlib.Proof.Gzwrite.Api.Write

/-! # `gzfwrite` / `gzputs` bodies, segments 1-2 (`Zlib.Proof.GzwriteApiFwrite`)

`file == NULL`, `state = (gz_statep)file`, the mode / error test (`gzwa_modeTest`), `gz_error(state, Z_OK, NULL)`
(`gzwa_errOk`); continuation `GzwaWriteTailHyp`: `if ((int)len < 0) { gz_error(…, "requested length does not fit
in int"); return 0; } return (int)gz_write(state, buf, len);`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzwaFwriteTail : List AnnStmt :=
  match annotateCStmt {} gzwriteTU_fn_gzfwrite.body with
  | .block ss => ss.drop 6
  | _ => []

abbrev gzwaFwriteRegs (gz : BlockId) (bufPtr : Val) (size nitems : BitVec 64) : RegEnv :=
  [("state", .ptr gz 0, .typedef "gz_statep" (.ptr gzStateAnonTy)), ("len", .undef, .typedef "z_size_t" (.int .u64)),
    ("file", .ptr gz 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s"))),
    ("nitems", .int .u64 nitems, .typedef "z_size_t" (.int .u64)), ("size", .int .u64 size, .typedef "z_size_t" (.int .u64)),
    ("buf", bufPtr, .typedef "voidpc" CTy.void.const_.ptr)]

/-- Named continuation: the `gzwrite` tail after `gz_error(state, Z_OK, NULL)`. -/
def GzwaFwriteTailHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (bufPtr : Val) (size nitems : BitVec 64) (k : ContPost) (m3 : Mem),
    GzwaPre prog gEnv m0 os0 3 GzwaExtraFwrite m os [bufPtr, .int .u64 size, .int .u64 nitems, .ptr gw.gzBid 0] →
    ValScalarTyped (.typedef "voidpc" CTy.void.const_.ptr) bufPtr →
    GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 →
    LibGlobalsOk prog gEnv m0 os0 m3 os →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m3 os { gw with msg? := none } →
    readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "err" = some 0 →
    GzwaRest prog.tags m3 gw.gzBid →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzfwrite (GzwaPost prog gEnv m0 os0 3 GzwaRetU64) m os
      [bufPtr, .int .u64 size, .int .u64 nitems, .ptr gw.gzBid 0]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k
      { regs := gzwaFwriteRegs gw.gzBid bufPtr size nitems, stack := [], mem := m3, os := os } gzwaFwriteTail

theorem gzwa_fwrite_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (hlu_e : specs.toContracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    (HT : GzwaFwriteTailHyp prog gEnv m0 os0 specs.toContracts) :
    vcFn prog zlibPointerConfig specs gzwriteTU_fn_gzfwrite (annotateCStmt {} gzwriteTU_fn_gzfwrite.body)
      (GzwaPre prog gEnv m0 os0 3 GzwaExtraFwrite) (GzwaPost prog gEnv m0 os0 3 GzwaRetU64) := by
  rw [vcFn_nonVoid (ty := .typedef "z_size_t" (.int .u64)) rfl rfl rfl]
  rintro m os args hvt _ hpre
  have hpre0 := hpre
  obtain ⟨hlib, file, hfile, hcase⟩ := hpre
  obtain ⟨bufPtr, size, nitems, rfl⟩ : ∃ (bufPtr : Val) (size nitems : BitVec 64),
      args = [bufPtr, .int .u64 size, .int .u64 nitems, file] := by
    rcases hcase with ⟨_, b, s1, n1, hx, _⟩ | ⟨_, _, _, _, _, _, ⟨b, s1, n1, hx, _⟩, _⟩ <;> exact ⟨b, s1, n1, hx⟩
  change vcStmt prog zlibPointerConfig _ (prog.fnStatics "gzfwrite" ++ prog.globalEnv) _ _ _ _
  rw [h.prog_fnStatics_gzfwrite, List.nil_append]
  dsimp only [gzwriteTU_fn_gzfwrite, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost]
  simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hfn_ne : file ≠ .undef := by
    rcases hcase with ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact Val.noConfusion
  gz_file_entry hfn_ne
  rcases hcase with ⟨rfl, _⟩ | ⟨gw, rfl, hgz_inv, hfresh, hstrv, _, _, hrest⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) ?_)
    unfold vcStmtGen; rw [vcExprR_lit_mk]
    refine vcReturn_int (k := .u64) rfl ?_
    dsimp only [SymState.exitFn, List.map]; rw [hfs]
    exact ⟨⟨_, rfl⟩, Or.inl ⟨OSLocalEffect.refl m os, rfl⟩⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
    gz_assign_state
    gz_cons
    refine gzwa_modeTest h rfl hgz_inv ?_ (fun hmode _ => ?_)
    · unfold vcStmtGen; rw [vcExprR_lit_mk]
      refine vcReturn_int (k := .u64) rfl ?_
      dsimp only [SymState.exitFn, List.map]; rw [hfs]
      exact ⟨⟨_, rfl⟩, Or.inl ⟨OSLocalEffect.refl m os, rfl⟩⟩
    · exact gzwa_errOk h userExt hlu_e rfl rfl hlib hgz_inv hfresh hstrv hmode
        (fun m3 hlib3 F he _ hR3 => HT m os gw bufPtr size nitems _ m3 hpre0
          (hvt ⟨⟨"buf", .typedef "voidpc" CTy.void.const_.ptr⟩, bufPtr⟩ (by simp [gzwriteTU_fn_gzfwrite]))
          hgz_inv hmode hlib3 F he (hR3 hrest) rfl)

def gzwaPutsTail : List AnnStmt :=
  match annotateCStmt {} gzwriteTU_fn_gzputs.body with
  | .block ss => ss.drop 6
  | _ => []

abbrev gzwaPutsRegs (gz : BlockId) (s : Val) : RegEnv :=
  [("state", .ptr gz 0, .typedef "gz_statep" (.ptr gzStateAnonTy)), ("put", .undef, .typedef "z_size_t" (.int .u64)),
    ("len", .undef, .typedef "z_size_t" (.int .u64)), ("s", s, (CTy.const_ (.int .i8)).ptr),
    ("file", .ptr gz 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))]

/-- Named continuation: the `gzwrite` tail after `gz_error(state, Z_OK, NULL)`. -/
def GzwaPutsTailHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (sPtr : Val) (k : ContPost) (m3 : Mem),
    GzwaPre prog gEnv m0 os0 0 GzwaExtraPuts m os [.ptr gw.gzBid 0, sPtr] →
    GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 →
    LibGlobalsOk prog gEnv m0 os0 m3 os →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m3 os { gw with msg? := none } →
    readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "err" = some 0 →
    GzwaRest prog.tags m3 gw.gzBid →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzputs (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) m os
      [.ptr gw.gzBid 0, sPtr]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaPutsRegs gw.gzBid sPtr, stack := [], mem := m3, os := os } gzwaPutsTail

theorem gzwa_puts_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (hlu_e : specs.toContracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    (HT : GzwaPutsTailHyp prog gEnv m0 os0 specs.toContracts) :
    vcFn prog zlibPointerConfig specs gzwriteTU_fn_gzputs (annotateCStmt {} gzwriteTU_fn_gzputs.body)
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraPuts) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) := by
  rw [vcFn_nonVoid (ty := .int .i32) rfl rfl rfl]
  rintro m os args _ _ hpre
  have hpre0 := hpre
  obtain ⟨hlib, file, hfile, hcase⟩ := hpre
  obtain ⟨sPtr, rfl⟩ : ∃ sPtr : Val, args = [file, sPtr] := by
    rcases hcase with ⟨_, b, hx, _⟩ | ⟨_, _, _, _, _, _, ⟨b, hx, _⟩, _⟩ <;> exact ⟨b, hx⟩
  change vcStmt prog zlibPointerConfig _ (prog.fnStatics "gzputs" ++ prog.globalEnv) _ _ _ _
  rw [h.prog_fnStatics_gzputs, List.nil_append]
  dsimp only [gzwriteTU_fn_gzputs, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost]
  simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hfn_ne : file ≠ .undef := by
    rcases hcase with ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact Val.noConfusion
  gz_file_entry hfn_ne
  rcases hcase with ⟨rfl, _⟩ | ⟨gw, rfl, hgz_inv, hfresh, hstrv, _, _, hrest⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) ?_)
    unfold vcStmtGen
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
    dsimp only [SymState.exitFn, List.map]; rw [hfs]
    exact ⟨⟨_, rfl⟩, Or.inl ⟨OSLocalEffect.refl m os, rfl⟩⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
    gz_assign_state
    gz_cons
    refine gzwa_modeTest h rfl hgz_inv ?_ (fun hmode _ => ?_)
    · unfold vcStmtGen
      refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
      dsimp only [SymState.exitFn, List.map]; rw [hfs]
      exact ⟨⟨_, rfl⟩, Or.inl ⟨OSLocalEffect.refl m os, rfl⟩⟩
    · exact gzwa_errOk h userExt hlu_e rfl rfl hlib hgz_inv hfresh hstrv hmode
        (fun m3 hlib3 F he _ hR3 => HT m os gw sPtr _ m3 hpre0 hgz_inv hmode hlib3 F he (hR3 hrest) rfl)

end Zlib.Proof.GzwriteApi
