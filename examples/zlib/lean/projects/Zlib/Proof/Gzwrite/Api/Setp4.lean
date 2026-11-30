import Zlib.Proof.Gzwrite.Api.Setp2
import Zlib.Proof.Gzwrite.Api.Lvst

/-! # `gzsetparams`: the two stores and `return Z_OK` (`Zlib.Proof.GzwriteApiSetp4`)

`state->level = level; state->strategy = strategy; return Z_OK;` from a coherent write step: the stores touch
bytes `[96, 104)` of the `gz_state` block only (`gzwa_inv_lvst`), one more local step. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

/-- Statements 10.. of the annotated `gzsetparams` body. -/
def gzwaSetpTail4 : List AnnStmt :=
  match annotateCStmt {} gzwriteTU_fn_gzsetparams.body with
  | .block ss => ss.drop 10
  | _ => []

theorem gzwa_setp_tail4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {m : Mem} {os : OSState} {gw : GzWitness} {lv st : BitVec 32} {k : ContPost} {m4 : Mem} {os4 : OSState}
    {gw4 : GzWitness} (hinv0 : GzStateInv prog.tags gEnv m gw)
    (F : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m4 os4 gw4) (hR4 : GzwaRest prog.tags m4 gw.gzBid)
    (hk : k.onReturn = (fnEntryPost gzwriteTU_fn_gzsetparams (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) m os
      [.ptr gw.gzBid 0, .int .i32 lv, .int .i32 st]).onReturn) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaSetpRegs gw.gzBid lv st, stack := [], mem := m4, os := os4 } gzwaSetpTail4 := by
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hbid : gw4.gzBid = gw.gzBid := F.1.2.2.2.1
  have hpre4 := gzww_pre_of_post F.1
  obtain ⟨hlib4, hinv4, hmode4, hfresh4, hsv4, hms4⟩ := hpre4
  have hinv4' := hinv4
  obtain ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _⟩ := hinv4'
  obtain ⟨gzBlk, hgz_m, hgz_k, hgz_p, hgz_sz, hgz_al⟩ := hgz_blk
  have hgz_ne_err : gw4.gzBid ≠ os4.errnoBlk := by
    rw [hlib4.2.2.errnoBlkEq]; exact (hfresh4 _ (by simp [GzWitness.ownedList])).2
  rw [← hbid]
  have hsat4 : StructAt prog.tags m4 gw4.gzBid 0 gzStateSchema true FieldVals.empty :=
    gzState_to_structAt_empty h ⟨gzBlk, hgz_m, hgz_k, hgz_p, hgz_sz, hgz_al⟩ hpath_f
  dsimp only [gzwaSetpTail4, gzwriteTU_fn_gzsetparams, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  gz_write_discard h, hsat4, "level"
  apply vcCast_i32; refine ⟨vst_int _, fun m5 _ hsat5 hmut5 => ?_⟩
  obtain ⟨b5, hb5, hmeta5, _⟩ := hmut5.2.2 gzBlk hgz_m
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  gz_write_discard h, hsat5, "strategy"
  apply vcCast_i32; refine ⟨vst_int _, fun m6 _ hsat6 hmut6 => ?_⟩
  obtain ⟨b6, hb6, hmeta6, _⟩ := hmut6.2.2 b5 hb5
  have E : OSLocalEffect m4 m6 os4 os4 [(gw4.gzBid, 96, 104)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    ((OSLocalEffect.refl_mr m4 os4 [(gw4.gzBid, 96, 104)]).step_range_in hmut5 (by simp [hgz_m]) (by decide)
      (by decide)).step_range_in hmut6 (by simp [hb5]) (by decide) (by decide)
  have hgz6 : HeapRwBlock m6 gw4.gzBid 248 8 :=
    ⟨b6, hb6, hmeta6.2.2.2.1.trans (hmeta5.2.2.2.1.trans hgz_k), hmeta6.2.2.1.trans (hmeta5.2.2.1.trans hgz_p),
      by rw [hmeta6.1, hmeta5.1]; exact hgz_sz, by rw [hmeta6.2.1, hmeta5.2.1]; exact hgz_al⟩
  have hG : ∀ fld fd, gzStateSchema.field? fld = some fd → (fd.off + fd.sz ≤ 96 ∨ 104 ≤ fd.off) →
      readField? prog.tags m6 (.ptr gw4.gzBid 0) "gz_state" fld = readField? prog.tags m4 (.ptr gw4.gzBid 0) "gz_state" fld :=
    fun fld fd hf hd => readField?_gz_of_osLocalEffect h E hgz_m hgz_ne_err id (fun _ => rfl) hf
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
  have hXn := gzww_readField_x_hn h E hgz_m hgz_ne_err
    (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
  have hXp : readField? prog.tags m6 (.ptr gw4.gzBid 0) "gzFile_s" "pos" =
      readField? prog.tags m4 (.ptr gw4.gzBid 0) "gzFile_s" "pos" :=
    readField?_eq_of_osLocalEffect_ranges E hgz_m hgz_ne_err id (fun _ => rfl)
      (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_pos) (by decide)
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; rw [sizeofTy_typedef, sizeofTy_int]; dsimp only; decide)
  have hX : ∀ fld, (fld = "have" ∨ fld = "next" ∨ fld = "pos") → readField? prog.tags m6 (.ptr gw4.gzBid 0) "gzFile_s" fld =
      readField? prog.tags m4 (.ptr gw4.gzBid 0) "gzFile_s" fld := fun fld hfld => by
    rcases hfld with rfl | rfl | rfl
    · exact hXn _ (Or.inl rfl)
    · exact hXn _ (Or.inr rfl)
    · exact hXp
  have hS : ∀ fld fd, zStreamSchema.field? fld = some fd →
      readField? prog.tags m6 (.ptr gw4.gzBid 136) "z_stream_s" fld = readField? prog.tags m4 (.ptr gw4.gzBid 136) "z_stream_s" fld :=
    fun fld fd hf => readField?_strm_of_osLocalEffect h E hgz_m hgz_ne_err id (fun _ => rfl) hf
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
  have hinv6 : GzStateInv prog.tags gEnv m6 gw4 :=
    gzwa_inv_lvst hinv4 hmode4 hG hX hS hgz6 (fun b _ hne => (hmut6.2.1 b hne).trans (hmut5.2.1 b hne))
      ⟨_, hsat6.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) rfl⟩
      ⟨_, hsat6.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) rfl⟩
  have hmode6 : readIntField? prog.tags m6 (.ptr gw4.gzBid 0) "gz_state" "mode" = some 31153 := by
    unfold readIntField? at *; rw [hG "mode" _ (by gz_schema_field_tac) (by decide)]; exact hmode4
  have F6 := gzw_frozenStep_local ⟨hlib4, hinv4, hmode4, hfresh4, hsv4, hms4⟩ E
    (fun b ⟨r, hr, hrx⟩ => by simp only [List.mem_singleton] at hr; subst hr; rw [← hrx]; simp [GzWitness.ownedList])
    hinv6 hmode6 (gzStrmMsgSafe_of_write hmode6)
  have F46 := gzw_frozenStepPost_trans F F6
  rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; rw [vcExprR_lit_mk]
  refine vcReturn_int (k := .i32) rfl ?_
  dsimp only [SymState.exitFn, List.map]; rw [hk, hfs]
  exact ⟨⟨_, rfl⟩, Or.inr ⟨gw.gzBid, rfl, fun gw0 hb0 hi0 => by
    cases gzWitness_eq_of_inv hb0 hi0 hinv0
    refine ⟨_, F46, ?_⟩
    rw [← hbid]; rw [← hbid] at hR4
    exact GzwaRest.of_fields
      (fun fld hfld => by
        rcases hfld with rfl | rfl | rfl
        · exact hG "size" _ (by gz_schema_field_tac) (by decide)
        · exact hG "mode" _ (by gz_schema_field_tac) (by decide)
        · exact hG "in" _ (by gz_schema_field_tac) (by decide))
      (fun fld hfld => by
        rcases hfld with rfl | rfl
        · exact hS "next_in" _ (by gz_schema_field_tac)
        · exact hS "avail_in" _ (by gz_schema_field_tac)) hR4⟩⟩

end Zlib.Proof.GzwriteApi
