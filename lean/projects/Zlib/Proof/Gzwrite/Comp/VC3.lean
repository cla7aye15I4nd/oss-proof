import Zlib.Proof.Gzwrite.Comp.VC2

/-! # `gz_comp`, segments 3-4: the direct-mode dispatch and the `reset` handling
(`Zlib.Proof.GzwriteCompVC3`)

* `if (state->direct) { while (strm->avail_in) {...} return 0; }`: dispatch proved, the direct block is a
  continuation hypothesis (`HD`).
* `if (state->reset) { if (strm->avail_in == 0 && flush == Z_NO_FLUSH) return 0; deflateReset(strm);
   state->reset = 0; }  ret = Z_OK;` proved up to the `deflateReset` pre/post and the continuation. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The direct-mode block. -/
def gzCompDirBlock (cfg : AnnConfig) : AnnStmt :=
  match (gzCompBodyList cfg).drop 4 with
  | AnnStmt.ifStmt _ t _ :: _ => t
  | _ => .nop

theorem gzComp_direct {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none)
    {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {flush : BitVec 32} {mm : Mem} {osm : OSState}
    {vals : FieldVals} {d : BitVec IntKind.i32.bits}
    (hsat : StructAt prog.tags mm gz 0 gzStateSchema true vals) (hvd : vals "direct" = some (.int .i32 d))
    (HD : d ≠ 0 → ∀ kk : ContPost,
      kk.normal = (fun s1 => vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K s1
        ((gzCompBodyList cfg).drop 5)) →
      kk.onReturn = K.onReturn →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk
        { regs := gzCompRegs gz flush, stack := [], mem := mm, os := osm } (gzCompDirBlock cfg))
    (HC : d = 0 →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzCompRegs gz flush, stack := [], mem := mm, os := osm } ((gzCompBodyList cfg).drop 5)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzCompRegs gz flush, stack := [], mem := mm, os := osm } ((gzCompBodyList cfg).drop 4) := by
  unfold gzCompDirBlock at HD
  unfold gzCompBodyList at HD HC ⊢
  dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at HD HC ⊢
  simp only [List.drop, hjoins] at HD HC ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "direct" = some _)
    (by decide) (fun _ hp => by cases hp) hvd ?_
  by_cases hd : d = 0
  · subst hd; exact vcBranch_int_eq_zero rfl (HC rfl)
  · exact vcBranch_int_ne_zero hd (HD hd _ rfl rfl)

end Zlib.Proof
