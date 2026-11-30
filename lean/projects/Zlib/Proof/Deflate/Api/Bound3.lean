import Zlib.Proof.Deflate.Api.Bound2

/-!
# `deflateBound_z`, tail segment (`Zlib.Proof.DeflateApiBound3`)
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

set_option maxHeartbeats 6000000 in
theorem bzTailSeg_proof {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : BzTailSeg h userExt := by
  intro K mc os sb soff dw fl stl sl W hdw hret
  have hok_d := internalStateLayoutOK_of_init h
  rcases hdw.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, lvl, strat, _, _, _, _, r_lvl, _, _, r_strat, _, _⟩,
    ⟨wbits, _, _, _, r_wb, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, hbits, _, _, _, _, _, r_hb, _⟩, _⟩, _⟩
  have hwb_rf := (InflateAux.readField?_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) rfl r_wb).2
  have hhb_rf := (InflateAux.readField?_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) rfl r_hb).2
  have hst_rf := readField?_i32_of_readIntField?_is hok_d (by deflate_schema_field_tac) rfl r_strat
  have hlv_rf := readField?_i32_of_readIntField?_is hok_d (by deflate_schema_field_tac) rfl r_lvl
  dsimp only [bzTailHd, bzTailRest, bzTailHdC, bzTailRestC, bzBodyList, deflateTU_fn_deflateBound_z, bzCfg,
    annotateCStmtAux, annotateCStmtListAux, bzRegsW]
  dapi_steps
  iterate 12 (all_goals (try bz_rd); all_goals (try vc_conj); all_goals (try dapi_steps); all_goals (try vc_br))
  all_goals (try exact hret _)
  all_goals done

end Zlib.Proof.DeflateApi
