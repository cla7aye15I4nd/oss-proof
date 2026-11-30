import Zlib.Proof.Gzwrite.Comp.FlushIf
import Zlib.Proof.Gzwrite.Init.Tail

/-! # `gz_comp`, segment 5d: the output-buffer reset
`if (strm->avail_out == 0) { strm->avail_out = state->size; strm->next_out = state->out; state->x.next = strm->next_out; }`
(`Zlib.Proof.GzwriteCompReset`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The reset statement (second statement of the pending-output block). -/
def gzCompResetStmt (cfg : AnnConfig) : AnnStmt :=
  match gzCompFlushBlock cfg with
  | .block [_, s] => s
  | _ => .nop

theorem gzComp_resetIf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none)
    (hgl : ∀ i, cfg.gotoLoops i = none) {A : LoopAnn} (hl1 : cfg.loops 1 = some A)
    {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {flush r : BitVec 32} {m : Mem} {os : OSState}
    {put hv writ : Val} {vals vn : FieldVals} {w : BitVec IntKind.u32.bits} {ob : BlockId} {ao : Nat}
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals)
    (hvs : vals "size" = some (.int .u32 w)) (hvo : vals "out" = some (.ptr ob 0))
    (hst : StructAt prog.tags m gz 136 zStreamSchema true vn)
    (hvao : vn "avail_out" = some (.int .u32 (BitVec.ofNat 32 ao))) (hao : ao < 2 ^ 32)
    (H0 : ao ≠ 0 →
      K.normal { regs := (gzCompRegsV gz flush put hv writ (.int .i32 r)), stack := [], mem := m, os := os })
    (H1 : ao = 0 → ∀ m3 m4 m5, MemMutRange m m3 gz 168 172 →
        readField? prog.tags m3 (.ptr gz 136) "z_stream_s" "avail_out" = some (.int .u32 w) →
        MemMutRange m3 m4 gz 160 168 →
        readField? prog.tags m4 (.ptr gz 136) "z_stream_s" "next_out" = some (.ptr ob 0) →
        MemMutRange m4 m5 gz 8 16 →
        readField? prog.tags m5 (.ptr gz 0) "gzFile_s" "next" = some (.ptr ob 0) →
      K.normal { regs := (gzCompRegsV gz flush put hv writ (.int .i32 r)), stack := [], mem := m5, os := os }) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := (gzCompRegsV gz flush put hv writ (.int .i32 r)), stack := [], mem := m, os := os }
      (gzCompResetStmt cfg) := by
  have hok_x := gzFileLayoutOK_of_init h
  have hna : (BitVec.ofNat 32 ao).toNat = ao := Nat.mod_eq_of_lt hao
  unfold gzCompResetStmt gzCompFlushBlock gzCompFlushStmt gzCompIterList gzCompIterBody gzCompBodyList
  dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux]
  simp only [List.drop, hjoins, hgl, hl1]
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine sh_vcExprR_arrow hst rfl rfl List.not_mem_nil rfl rfl (by gz_schema_field_tac) rfl
    (fun _ hp => by cases hp) hvao ?_
  rw [vcExprR_lit_mk]
  refine vcBinary_u32_eq0_val hna rfl ?_
  refine vcBranch_ite_i32 (fun h0 => ?_) (fun h0 => H0 (fun he => h0 (decide_eq_true he)))
  have ha0 : ao = 0 := of_decide_eq_true h0
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt rfl rfl List.not_mem_nil rfl rfl hst
    (by gz_schema_field_tac : zStreamSchema.field? "avail_out" = some _) rfl ?_
  gz_read h, hsat, "size"
  refine StructAt.vc_write_match_at hst (by gz_schema_field_tac : zStreamSchema.field? "avail_out" = some _) rfl rfl
    (fun _ hp => by cases hp) ?_
  refine vcCast_int rfl ⟨vst_int _, fun m3 _ hst3 hmut3 => ?_⟩
  have hao3 := structAt_readField?_eq_i hst3 rfl (by gz_schema_field_tac : zStreamSchema.field? "avail_out" = some _)
    (by vc_field_vals_tac)
  have hsat3 := hsat.of_memMut_field hmut3 (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)
    (by decide) (by decide)
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt rfl rfl List.not_mem_nil rfl rfl hst3
    (by gz_schema_field_tac : zStreamSchema.field? "next_out" = some _) rfl ?_
  gz_read h, hsat3, "out"
  refine StructAt.vc_write_match_at hst3 (by gz_schema_field_tac : zStreamSchema.field? "next_out" = some _) rfl rfl
    (fun _ hp => by cases hp) ?_
  refine vcCast_ptr_ptr ⟨vst_ptr _ _, fun m4 _ hst4 hmut4 => ?_⟩
  have hno4 := structAt_readField?_eq_i hst4 rfl (by gz_schema_field_tac : zStreamSchema.field? "next_out" = some _)
    (by vc_field_vals_tac)
  have hsat4 := hsat3.of_memMut_field hmut4 (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)
    (by decide) (by decide)
  have hsx4 : StructAt prog.tags m4 gz 0 gzFileSchema true FieldVals.empty := by
    simpa using gzState_x_member hsat4 hok_x
  try dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_gzFile h rfl (by decide)
    (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) (by decide) ?_
  gz_read h, hsat4, "out"
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m4, os := os }) hsx4
    (StructSchema.field?_mem (by gz_schema_field_tac : gzFileSchema.field? "next" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine vcCast_ptr_ptr ⟨vst_ptr _ _, fun m5 _ hsx5 hmut5 => ?_⟩
  have hxn5 := structAt_readField?_eq_i hsx5 rfl (by gz_schema_field_tac : gzFileSchema.field? "next" = some _)
    (by vc_field_vals_tac)
  try dsimp only
  simp only [symState_exitBlock_mk, List.length, Nat.sub_self, List.drop, List.take, List.map, freeStack_nil]
  exact H1 ha0 m3 m4 m5 hmut3 (by rw [hao3, ofIntCast_u32_val]) hmut4 hno4 hmut5 hxn5

end Zlib.Proof
