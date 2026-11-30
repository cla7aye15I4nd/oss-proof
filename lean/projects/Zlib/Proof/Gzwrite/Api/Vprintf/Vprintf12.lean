import Zlib.Proof.Gzwrite.Api.Vprintf.Vprintf11

/-! # `gzvprintf`, segment 14 (`Zlib.Proof.GzwriteApiVprintf12`)

`ret = gz_vacate(state);` (`gzwa_vp_seg14`) against `GzwVacatePostR` (lower layer): the coherent step, and the
two exits of `gz_vacate`: `0` leaves a rest point (`gzw_vacatePost_rest0`); `1` leaves `next_in = in`,
`size < avail_in'` and `avail_in' ≤ avail_in` (`gzw_vacate_r1_avail`), here `≤ size + len`.
Continuation `GzwaVprintfTail15HypC`: `if (ret) { … } if (state->err && !state->again) …; return len;`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

theorem gzwa_vp_split15 : gzwaVprintfTail.drop 15 = gzwaVpStmt 15 :: gzwaVprintfTail.drop 16 := by
  dsimp only [gzwaVpStmt, gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.drop]

abbrev gzwaVprintfRegsV (gz : BlockId) (fmtPtr nx : Val) (rv r : BitVec 32) : RegEnv :=
  [("strm", .ptr gz 136, gzwStrmTy), ("state", .ptr gz 0, .typedef "gz_statep" (.ptr gzStateAnonTy)),
    ("next", nx, (CTy.int .i8).ptr), ("ret", .int .i32 rv, .int .i32), ("len", .int .i32 r, .int .i32),
    ("va", .vaList true, CTy.vaList), ("format", fmtPtr, (CTy.int .i8).const_.ptr),
    ("file", .ptr gz 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))]

/-- Named continuation: `gzvprintf` from `if (ret) { … }` on, after the second `gz_vacate`. -/
def GzwaVprintfTail15HypC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (fmtPtr : Val) (k : ContPost) (m5 : Mem) (os5 : OSState)
    (gw5 : GzWitness) (sz : Nat) (r : BitVec 32) (xPos : Int) (rv : BitVec 32) (nx : Val),
    GzStateInv prog.tags gEnv m gw →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m5 os5 gw5 →
    readNatField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" "size" = some sz → 0 < sz →
    readIntField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    0 < r.toInt → r.toInt < sz →
    readIntField? prog.tags m5 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some (xPos + r.toInt) → 0 ≤ xPos →
    (rv.toInt = 0 ∨ rv.toInt = 1) →
    (rv.toInt = 0 → GzwaRest prog.tags m5 gw.gzBid) →
    (rv.toInt = 1 → ∃ ib a',
      readField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) ∧
      readField? prog.tags m5 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib 0) ∧
      readNatField? prog.tags m5 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a' ∧
      sz < a' ∧ a' ≤ sz + r.toNat) →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzvprintf (GzwaVprintfPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, fmtPtr, .vaList true]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsV gw.gzBid fmtPtr nx rv r, stack := [], mem := m5, os := os5 }
      (gzwaVprintfTail.drop 15)

/-- Statement 14, `ret = gz_vacate(state);`, over an abstract continuation. -/
theorem gzwa_vp_s14 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (V : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_vacate
      (GzVacatePre prog gEnv m0 os0) (Zlib.Proof.GzwVacatePostR prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_vacate" = some V.spec.toCallContract)
    {m : Mem} {os : OSState} {gw : GzWitness} {fmtPtr nx : Val} {r : BitVec 32} {k : ContPost}
    {m4 : Mem} {os2 : OSState} {gw2 : GzWitness} {sz : Nat} {t : AnnStmt} {T : List AnnStmt}
    (F4 : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m4 os2 gw2) (hb2 : gw2.gzBid = gw.gzBid)
    (hsz : readNatField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (H : ∀ (rv : BitVec 32) m5 os5 gw5, FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m5 os5 gw5 →
      Zlib.Proof.GzwVacatePostR prog gEnv m0 os0 m4 os2 [.ptr gw.gzBid 0] (.int .i32 rv) m5 os5 →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
        { regs := gzwaVprintfRegsV gw.gzBid fmtPtr nx rv r, stack := [], mem := m5, os := os5 } (t :: T)) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsL gw.gzBid fmtPtr nx r, stack := [], mem := m4, os := os2 } (gzwaVpStmt 14 :: t :: T) := by
  have hstep2 : GzWriteStepPre prog gEnv m0 os0 m4 os2 gw2 := GzwriteWr.gzww_pre_of_post F4.1
  rw [vcStmtListGen_cons_mk]
  dsimp only [gzwaVpStmt, gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.drop]
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_call_mk]
  unfold vcExprR
  dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
  refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_vacate ?_
  (try dsimp only [CTy.unqual]); rw [hctr]
  refine ⟨V.sym_eq, V.retTy_eq.symm, by rw [V.paramTys_eq], V.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, CTy.decay]
  have hco : Sem.coerceCallArgs m4 V.spec.paramTys V.spec.variadic [(.ptr gw.gzBid 0, CTy.ptr gzStateAnonTy)] =
      some [.ptr gw.gzBid 0] := by
    rw [V.paramTys_eq, V.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨gw.gzBid, 0, rfl⟩)
  rw [hco]
  dsimp only
  rw [V.pre_eq]
  refine ⟨⟨gw2, sz, by rw [hb2], hstep2, by rw [hb2]; exact hsz, hpos⟩, fun rv m5 os5 hpo => ?_⟩
  rw [V.post_eq] at hpo
  obtain ⟨gw5, _, F45⟩ := hpo.2.1 gw2 (by rw [hb2]) hstep2
  have F5 := gzw_frozenStepPost_trans F4 F45
  obtain ⟨⟨_, r', _, _, hrv, _⟩, _⟩ := hpo.1
  subst hrv
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte, Sem.assignOpToBin?]
  refine ⟨rfl, ?_⟩
  refine vcCast_int rfl ⟨vst_int _, vcBindVal_int_intro ?_⟩
  dsimp only [RegEnv.set, List.map, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [show BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 r') = r' from BitVec.ofInt_toInt]
  exact H r' m5 os5 gw5 F5 hpo

theorem gzwa_vp_seg14 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (V : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_vacate
      (GzVacatePre prog gEnv m0 os0) (Zlib.Proof.GzwVacatePostR prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_vacate" = some V.spec.toCallContract)
    (H15 : GzwaVprintfTail15HypC prog gEnv m0 os0 contracts) :
    GzwaVprintfTail14HypC prog gEnv m0 os0 contracts := by
  intro m os gw fmtPtr k m4 os2 gw2 ib sz o a r xPos hinv F4 _ hsz hpos _ hav _ hoa hsk hr0 hrs hp hx0 hk
  have hb2 : gw2.gzBid = gw.gzBid := F4.1.2.2.2.1
  have H := H15 m os gw fmtPtr k
  clear H15
  rw [gzwa_vp_split14, gzwa_vp_split15]
  refine gzwa_vp_s14 h V hctr F4 hb2 hsz hpos (fun rv m5 os5 gw5 F5 hpo => ?_)
  rw [← gzwa_vp_split15]
  obtain ⟨⟨gwv, rr, gwv', hargs, hrv, h01, hstepv, hszv, hskv, hposv, _, _, h1c⟩, _⟩ := hpo.1
  have hgv : gwv.gzBid = gw.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.symm
  have hgv' : gwv'.gzBid = gw.gzBid := hstepv.2.2.2.1.trans hgv
  cases hrv
  rw [hgv', hgv] at hszv hskv hposv
  have hsz5 : readNatField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" "size" = some sz := by rw [hszv]; exact hsz
  have hsk5 : readIntField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 := by rw [hskv]; exact hsk
  have hp5 : readIntField? prog.tags m5 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some (xPos + r.toInt) := by
    rw [hposv]; exact hp
  refine H m5 os5 gw5 sz r xPos rv _ hinv F5 hsz5 hpos hsk5 hr0 hrs hp5 hx0 h01 (fun h0 => ?_) (fun h1 => ?_) hk
  · have e0 : rv = 0 := BitVec.eq_of_toInt_eq (by rw [h0]; rfl)
    subst e0
    exact Zlib.Proof.Gzwrite.gzw_vacatePost_rest0 hpo.1
  · obtain ⟨_, sz', ib', a', _, _, hsz', hinw', hni', hav', hlt⟩ := h1c h1
    have e1 : rv = 1 := BitVec.eq_of_toInt_eq (by rw [h1]; rfl)
    subst e1
    rw [hgv'] at hsz' hni' hav'
    rw [hsz5] at hsz'; cases hsz'
    obtain ⟨ib5, _, hinw5, _, _, hin5⟩ := gzww_in_field hstepv.2.2.2.2.2.1 hstepv.2.2.2.2.2.2.1
      (by rw [hgv']; exact hsz5) hpos
    rw [hinw'] at hinw5; cases hinw5
    rw [hgv'] at hin5
    have ha := Zlib.Proof.Gzwrite.gzw_vacate_r1_avail hpo hav hav'
    exact ⟨ib', a', hin5, hni', hav', hlt, by omega⟩

end Zlib.Proof.GzwriteApi
