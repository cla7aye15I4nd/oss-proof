import Zlib.Proof.GzwriteApiFwrite3

/-! # `gzputs` body, tail (`Zlib.Proof.GzwriteApiPuts2`)

`gzwa_puts_tail`: `len = strlen(s); if ((int)len < 0 || (unsigned)len != len) { gz_error(state, Z_STREAM_ERROR,
"string length does not fit in int"); return -1; }  put = gz_write(state, s, len);
return len && put == 0 ? -1 : (int)put;` (closes `GzwaPutsTailHyp`); `gzwaPutsSpecC`: the `gzputs` body spec. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

theorem gzwa_puts_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hW3 : GzwwW3 prog gEnv)
    (Wc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (GzWritePreT prog gEnv m0 os0) (GzWritePostC prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_write" = some Wc.spec.toCallContract)
    (hlu_e : contracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    (hlu_s : contracts "strlen" = some (strlenSpec (cfg := zlibPointerConfig) h.prog_fns_strlen
      (fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])).toCallContract) :
    GzwaPutsTailHyp prog gEnv m0 os0 contracts := by
  intro m os gw sPtr k m3 hpre hinv0 hmode hlib3 F he hk
  dsimp only [gzwaPutsTail, gzwriteTU_fn_gzputs, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.drop]
  rw [vcStmtListGen_cons_mk]
  done

end Zlib.Proof.GzwriteApi
