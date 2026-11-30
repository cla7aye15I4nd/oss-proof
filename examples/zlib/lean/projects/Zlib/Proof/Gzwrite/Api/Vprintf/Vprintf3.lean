import Zlib.Proof.Gzwrite.Api.Vprintf.Vprintf2
import Zlib.Proof.Gzwrite.Api.ZeroIf
import Zlib.Proof.Gzwrite.Wr.Init
import Zlib.Proof.Gzwrite.Wr.Store

/-! # `gzvprintf`, segments 3-4 (`Zlib.Proof.GzwriteApiVprintf3`)

`if (state->size == 0 && gz_init(state) == -1) return state->err;` and
`if (state->skip && gz_zero(state) == -1) return state->err;` (`gzwa_vp_seg2`), against the lower R specs of
`gz_init` / `gz_zero`; continuation `GzwaVprintfTail4HypC` (from `ret = gz_vacate(state);` on). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `return state->err;` after a coherent step. -/
theorem gzwa_vp_ret_err {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {m : Mem} {os : OSState} {gw : GzWitness} {fmtPtr : Val} {k : ContPost} {m4 : Mem} {os4 : OSState}
    {gw4 : GzWitness} (hinv0 : GzStateInv prog.tags gEnv m gw)
    (F : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m4 os4 gw4)
    (hR : GzwaRest prog.tags m gw.gzBid → GzwaRest prog.tags m4 gw.gzBid)
    (hk : k.onReturn = (fnEntryPost gzwriteTU_fn_gzvprintf (GzwaVprintfPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, fmtPtr, .vaList true]).onReturn) :
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegs gw.gzBid fmtPtr, stack := [], mem := m4, os := os4 }
      (.returnStmt (some (.arrow (.var "state") "err"))) := by
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hbid4 : gw4.gzBid = gw.gzBid := F.1.2.2.2.1
  have hinv4 := F.1.2.2.2.2.2.1
  rcases hinv4 with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, _, _, _, _, _, _, _, _, err, _, _,
    _, _, _, _, _, _, _, _, _, _, f11, _, _, _⟩
  rw [hbid4] at hgz_blk hpath_f f11
  have hok_g := gzStateLayoutOK_of_init h
  have hsat : StructAt prog.tags m4 gw.gzBid 0 gzStateSchema true
      (FieldVals.empty.set "err" (.int .i32 (BitVec.ofInt 32 err))) :=
    (gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac)
      (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f11).2.2
  rw [vcStmtGen_returnStmt_some_mk]
  gz_read h, hsat, "err"
  refine vcReturn_int rfl ?_
  dsimp only [SymState.exitFn, List.map]; rw [hk, hfs]
  exact gzwa_vprintfPost_of_step hinv0 F hR

/-- Named continuation: `gzvprintf` from `ret = gz_vacate(state);` on. -/
def GzwaVprintfTail4HypC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (fmtPtr : Val) (k : ContPost) (m2 : Mem) (os2 : OSState)
    (gw2 : GzWitness),
    GzStateInv prog.tags gEnv m gw → SafeFmtString m fmtPtr →
    DisjointFrom fmtPtr (fun b => b ∈ gw.ownedList ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b) →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m2 os2 gw2 →
    (∃ s, readNatField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "size" = some s ∧ 0 < s) →
    readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    (GzwaRest prog.tags m gw.gzBid → GzwaRest prog.tags m2 gw.gzBid) → GzwaRest prog.tags m gw.gzBid →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzvprintf (GzwaVprintfPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, fmtPtr, .vaList true]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegs gw.gzBid fmtPtr, stack := [], mem := m2, os := os2 } (gzwaVprintfTail.drop 4)

private theorem gzwa_vp_ne_m1 {r : BitVec 32} (hr : r ≠ BitVec.ofInt 32 (-1)) (h : r.toInt = 0 ∨ r.toInt = -1) :
    r.toInt = 0 := by
  rcases h with h | h
  · exact h
  · exact absurd (BitVec.eq_of_toInt_eq (by rw [h]; decide)) hr

theorem gzwa_vp_seg2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzInitPostCWrR prog gEnv m0 os0))
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_init" = some I.spec.toCallContract)
    (hctrZ : contracts "gz_zero" = some Zc.spec.toCallContract)
    (H4 : GzwaVprintfTail4HypC prog gEnv m0 os0 contracts) :
    GzwaVprintfTail2HypC prog gEnv m0 os0 contracts := by
  intro m os gw fmtPtr k m3 hinv hfmt hdj hlib3 F he hR3 hrest hk
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hstep3 : GzWriteStepPre prog gEnv m0 os0 m3 os { gw with msg? := none } := GzwriteWr.gzww_pre_of_post F.1
  have hinv3 := hstep3.2.1
  rcases hinv3 with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, size, _, _, _, _, _, _, _, _, _, _, _, _, f3, _⟩
  have hok_g := gzStateLayoutOK_of_init h
  have hsat1 := (gzState_to_structAt_empty h hgz_blk hpath_f).withField
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
    (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl f3).2
  have hsz_lt := readNatField?_u32_lt hok_g rfl (by gz_schema_field_tac) rfl f3
  have hsz_nat : (BitVec.ofNat 32 size).toNat = size := Nat.mod_eq_of_lt hsz_lt
  dsimp only [gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
  gz_read h, hsat1, "size"
  rw [vcExprR_lit_mk]
  refine vcBinary_u32_lit0_eq_c hsz_nat rfl (fun hs0 => ?_) (fun hs0 => ?_)
  · subst hs0
    rw [vcExprR_binary_mk, vcExprR_call_mk]
    unfold vcExprR
    dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
    refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_init ?_
    (try dsimp only [CTy.unqual]); rw [hctr]
    refine ⟨I.sym_eq, I.retTy_eq.symm, by rw [I.paramTys_eq], I.variadic_eq.symm, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, CTy.decay]
    have hco : Sem.coerceCallArgs m3 I.spec.paramTys I.spec.variadic [(.ptr gw.gzBid 0, CTy.ptr gzStateAnonTy)] =
        some [.ptr gw.gzBid 0] := by
      rw [I.paramTys_eq, I.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨gw.gzBid, 0, rfl⟩)
    rw [hco]
    dsimp only
    rw [I.pre_eq]
    refine ⟨⟨{ gw with msg? := none }, rfl, hstep3, f3⟩, fun rv m1 os1 hpo => ?_⟩
    rw [I.post_eq] at hpo
    have hR1 : GzwaRest prog.tags m1 gw.gzBid := hpo.2 gw.gzBid rfl
    replace hpo := hpo.1
    obtain ⟨gw1, _, F1⟩ := hpo.2 { gw with msg? := none } rfl hstep3
    have F01 := gzw_frozenStepPost_trans F F1
    obtain ⟨r, hrv⟩ : ∃ r : BitVec 32, rv = .int .i32 r := by
      obtain ⟨⟨⟨_, r, _, _, hrv, _⟩, _⟩, _⟩ := hpo; exact ⟨r, hrv⟩
    subst hrv
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
    rw [I.retTy_eq]
    refine vcBinary_i32_eq (a := (r : BitVec IntKind.i32.bits)) (b := BitVec.ofInt IntKind.i32.bits (-1)) ?_
    by_cases hr : r = BitVec.ofInt 32 (-1)
    · subst hr
      simp only [decide_true, ↓reduceIte]
      refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_)
      exact gzwa_vp_ret_err h hinv F01 (fun _ => hR1) hk
    · have hne : decide (r.toInt = (BitVec.ofInt 32 (-1)).toInt) = false := by
        simp only [decide_eq_false_iff_not]; intro he; exact hr (BitVec.eq_of_toInt_eq he)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_)
      obtain ⟨⟨⟨gwa, ra, gwa', hargsa, hreta, hra, Pa, _, _, _, hok⟩, _⟩, _⟩ := hpo
      cases hreta
      have hga : gwa.gzBid = gw.gzBid := by
        simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsa; exact hargsa.symm
      obtain ⟨_, sz, hsz, h8⟩ := hok (gzwa_vp_ne_m1 hr hra)
      rw [Pa.2.2.2.1, hga] at hsz
      refine gzwa_zeroIf h Zc hctrZ gzwa_zeroRest rfl rfl F01
        (fun k' hk' m4 os4 gw4 F4 hR4 _ => gzwa_vp_ret_err h hinv F4 (fun _ => hR4 hR1) (hk'.trans hk))
        (fun m4 os4 gw4 F4 _ hsk4 hR4 hsz4 => H4 m os gw fmtPtr k m4 os4 gw4 hinv hfmt hdj F4
          ⟨sz, hsz4 sz hsz (by omega), by omega⟩ hsk4 (fun _ => hR4 hR1) hrest hk)
  · refine vcBranch_int_eq_zero rfl ?_
    refine gzwa_zeroIf h Zc hctrZ gzwa_zeroRest rfl rfl F
      (fun k' hk' m4 os4 gw4 F4 hR4 _ => gzwa_vp_ret_err h hinv F4 (fun hr => hR4 (hR3 hr)) (hk'.trans hk))
      (fun m4 os4 gw4 F4 _ hsk4 hR4 hsz4 => H4 m os gw fmtPtr k m4 os4 gw4 hinv hfmt hdj F4
        ⟨size, hsz4 size f3 (by omega), by omega⟩ hsk4 (fun hr => hR4 (hR3 hr)) hrest hk)

end Zlib.Proof.GzwriteApi
