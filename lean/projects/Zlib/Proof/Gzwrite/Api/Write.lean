import Zlib.Proof.Gzwrite.Api.ErrOk
import Zlib.Proof.Gzwrite.Api.Mode

/-! # `gzwrite` body, segments 1-2 (`Zlib.Proof.GzwriteApiWrite`)

`file == NULL`, `state = (gz_statep)file`, the mode / error test (`gzwa_modeTest`), `gz_error(state, Z_OK, NULL)`
(`gzwa_errOk`); continuation `GzwaWriteTailHyp`: `if ((int)len < 0) { gz_error(…, "requested length does not fit
in int"); return 0; } return (int)gz_write(state, buf, len);`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzwaWriteTail : List AnnStmt :=
  match annotateCStmt {} gzwriteTU_fn_gzwrite.body with
  | .block ss => ss.drop 5
  | _ => []

abbrev gzwaWriteRegs (gz : BlockId) (bufPtr : Val) (len : BitVec 32) : RegEnv :=
  [("state", .ptr gz 0, .typedef "gz_statep" (.ptr gzStateAnonTy)), ("len", .int .u32 len, .int .u32),
    ("buf", bufPtr, .typedef "voidpc" CTy.void.const_.ptr), ("file", .ptr gz 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))]

/-- Named continuation: the `gzwrite` tail after `gz_error(state, Z_OK, NULL)`. -/
def GzwaWriteTailHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (bufPtr : Val) (len : BitVec 32) (k : ContPost) (m3 : Mem),
    GzwaPre prog gEnv m0 os0 0 GzwaExtraWrite m os [.ptr gw.gzBid 0, bufPtr, .int .u32 len] →
    ValScalarTyped (.typedef "voidpc" CTy.void.const_.ptr) bufPtr →
    GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 →
    LibGlobalsOk prog gEnv m0 os0 m3 os →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m3 os { gw with msg? := none } →
    readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "err" = some 0 →
    GzwaRest prog.tags m3 gw.gzBid →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzwrite (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) m os
      [.ptr gw.gzBid 0, bufPtr, .int .u32 len]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaWriteRegs gw.gzBid bufPtr len, stack := [], mem := m3, os := os } gzwaWriteTail

theorem gzwa_write_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (hlu_e : specs.toContracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    (HT : GzwaWriteTailHyp prog gEnv m0 os0 specs.toContracts) :
    vcFn prog zlibPointerConfig specs gzwriteTU_fn_gzwrite (annotateCStmt {} gzwriteTU_fn_gzwrite.body)
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraWrite) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) := by
  rw [vcFn_nonVoid (ty := .int .i32) rfl rfl rfl]
  rintro m os args hvt _ hpre
  have hpre0 := hpre
  obtain ⟨hlib, file, hfile, hcase⟩ := hpre
  obtain ⟨bufPtr, len, rfl⟩ : ∃ (bufPtr : Val) (len : BitVec 32), args = [file, bufPtr, .int .u32 len] := by
    rcases hcase with ⟨_, b, l, hx, _⟩ | ⟨_, _, _, _, _, _, ⟨b, l, hx, _⟩, _⟩ <;> exact ⟨b, l, hx⟩
  change vcStmt prog zlibPointerConfig _ (prog.fnStatics "gzwrite" ++ prog.globalEnv) _ _ _ _
  rw [h.prog_fnStatics_gzwrite, List.nil_append]
  dsimp only [gzwriteTU_fn_gzwrite, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost]
  simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hfn_ne : file ≠ .undef := by
    rcases hcase with ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact Val.noConfusion
  gz_file_entry hfn_ne
  rcases hcase with ⟨rfl, _⟩ | ⟨gw, rfl, hgz_inv, hfresh, hstrv, _, _, hrest⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) ?_)
    unfold vcStmtGen; rw [vcExprR_lit_mk]
    refine vcReturn_int (k := .i32) rfl ?_
    dsimp only [SymState.exitFn, List.map]; rw [hfs]
    exact ⟨⟨_, rfl⟩, Or.inl ⟨OSLocalEffect.refl m os, rfl⟩⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
    gz_assign_state
    gz_cons
    refine gzwa_modeTest h rfl hgz_inv ?_ (fun hmode _ => ?_)
    · unfold vcStmtGen; rw [vcExprR_lit_mk]
      refine vcReturn_int (k := .i32) rfl ?_
      dsimp only [SymState.exitFn, List.map]; rw [hfs]
      exact ⟨⟨_, rfl⟩, Or.inl ⟨OSLocalEffect.refl m os, rfl⟩⟩
    · exact gzwa_errOk h userExt hlu_e rfl rfl hlib hgz_inv hfresh hstrv hmode
        (fun m3 hlib3 F he _ hR3 => HT m os gw bufPtr len _ m3 hpre0
          (hvt ⟨⟨"buf", .typedef "voidpc" CTy.void.const_.ptr⟩, bufPtr⟩ (by simp [gzwriteTU_fn_gzwrite]))
          hgz_inv hmode hlib3 F he (hR3 hrest) rfl)

end Zlib.Proof.GzwriteApi
