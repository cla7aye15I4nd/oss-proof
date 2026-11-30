import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc3

/-! # `gzungetc` tail, segment 1 discharged; the continuation `GzrpUngetcTail2Hyp` (`Zlib.Proof.GzreadPubUngetc4`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

/-- Narrowed `gz_look` fact (absent from the frozen `GzLookPostW`): a failed `gz_look` that leaves the buffers
unallocated (`size == 0`) has set an error other than `Z_OK` / `Z_BUF_ERROR` (its failures are `Z_MEM_ERROR`). -/
def GzrpLookFailHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m os (gw : GzWitness) r (gw' : GzWitness) m' os', GzReadStepPre prog gEnv m0 os0 m os gw →
    GzLookPostW prog gEnv m0 os0 m os gw r gw' m' os' → r.toInt = -1 →
    readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" = some 0 →
    ∃ e, readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "err" = some e ∧ e ≠ 0 ∧ e ≠ -5

theorem gzrp_lookFail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} : GzrpLookFailHyp prog gEnv m0 os0 :=
  fun _ _ _ _ _ _ _ _ W hr hs => W.2.2.2.2.2.2.2.2.2.2.1 hr hs

/-- Unallocated read handle: `how == LOOK`, `x.have == 0`, `again == 0`. -/
theorem gzrp_inv_size0 {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmode : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hsz : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0) :
    readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "how" = some 0 ∧
    readNatField? tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 ∧
    readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "again" = some 0 := by
  rcases hinv with ⟨_, _, _, _, mode, _, size, _, _, again, _, _, _, _, _, xHave, _,
    f1, _, f3, _, _, f6, _, _, _, _, _, f12, _, _, _, _, _, _, _, _, _, _, _, hmr, _, hsz0, _⟩
  rw [hmode] at f1; cases f1
  rw [hsz] at f3; cases f3
  obtain ⟨_, how, _, _, _, hh, _, _, _, _, j0, _⟩ := hmr rfl
  obtain ⟨_, _, _, hx0, ha0, _⟩ := hsz0 rfl
  rw [j0 rfl] at hh; subst hx0; subst ha0
  exact ⟨hh, f12, f6⟩

/-- Named continuation (segment 2 on): `gzungetc` after the `LOOK` look-ahead, from any reached state. -/
def GzrpUngetcTail2Hyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (cv : Val) (gw : GzWitness) (k : ContPost) (m1 : Mem) (os1 : OSState) (gw1 : GzWitness),
    (∃ cb : BitVec 32, cv = .int .i32 cb) → GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1 →
    (readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      ∃ e, readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "err" = some e ∧ e ≠ 0 ∧ e ≠ -5) →
    (strict = true → os1.readBudget.isSome = true) →
    k.onReturn = (fnEntryPost gzreadTU_fn_gzungetc (GzrpUPost prog gEnv m0 os0) m os [cv, .ptr gw.gzBid 0]).onReturn →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzrpURegs gw.gzBid cv, stack := [], mem := m1, os := os1 } ((gzrpUngetcTail strict).drop 1)

theorem gzrp_ungetc_tail1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cL : CallContract}
    (hcL : contracts "gz_look" = some cL) (hsymL : cL.sym = "gz_look") (hretL : cL.retTy = .int .i32)
    (hptL : cL.paramTys = gzreadTU_fn_gz_look.params.map (·.ty)) (hvaL : cL.variadic = false)
    (HL : ∀ m1 os1 args, (strict = true → os1.readBudget.isSome = true) → GzLookPre prog gEnv m0 os0 m1 os1 args →
      cL.pre m1 os1 args ∧ ∀ rv m2 os2, cL.post m1 os1 args rv m2 os2 →
        Zlib.Proof.FrozenGzLookPostCoh prog gEnv m0 os0 m1 os1 args rv m2 os2)
    (H2 : GzrpUngetcTail2Hyp prog gEnv m0 os0 strict contracts) :
    GzrpUngetcTailHyp prog gEnv m0 os0 strict contracts := by
  intro m os cv gw k hcv hlib hgw hfresh hsv hsafe hmode hbud hk
  have hst : GzReadStepPre prog gEnv m0 os0 m os gw :=
    ⟨hlib, GzStateInvBase.weaken (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hgw, hmode, hfresh, hsv, hsafe⟩
  have St0 : GzrpUSt prog gEnv m0 os0 m os gw m os gw :=
    ⟨hst, Zlib.Proof.Gzread.gzr_frozenStepPost_refl hst, hgw, rfl, fun rb h => ⟨rb, h, Nat.le_refl _⟩, id⟩
  obtain ⟨hblk, hpath, ⟨mode, hmode', hhow⟩, ⟨xHave, hhv⟩, _⟩ := gzra_direct_fields hgw
  rw [hmode] at hmode'; cases hmode'
  obtain ⟨how, hhw⟩ := hhow rfl
  have H2' := H2 m os cv gw k
  unfold gzrpUngetcTail at H2' ⊢
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzungetc, gzrpUCfg] at H2' ⊢
  simp only [List.drop] at H2' ⊢
  rw [vcStmtListGen_cons_mk]
  refine gzrp_ungetc_if1 h hblk hpath hhw hhv (fun hw0 hx0 => ?_) (fun hn => H2' m os gw hcv hgw hmode St0
    (fun hs0 => absurd ⟨by have := (gzrp_inv_size0 hgw hmode hs0).1; rw [hhw] at this; cases this; rfl,
      by have := (gzrp_inv_size0 hgw hmode hs0).2.1; rw [hhv] at this; cases this; rfl⟩ hn) hbud hk)
  have hlp : GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] := ⟨gw, rfl, hst, by rw [hhw, hw0], by rw [hhv, hx0]⟩
  refine gzrp_ungetc_look_stmt h hcL hsymL hretL hptL hvaL (HL _ _ _ hbud hlp).1 (fun rv m2 os2 hpo => ?_)
  obtain ⟨r, gw2, _, W⟩ := (HL _ _ _ hbud hlp).2 rv m2 os2 hpo gw rfl hst
  obtain ⟨a1, a2, _, _, _, _, a7, a8, a9, a10, a11, _⟩ := W
  have hg2 : gw2.gzBid = gw.gzBid := a9.1.2.2.1
  refine H2' m2 os2 gw2 hcv hgw hmode ⟨gzrd_stepPre_of_post a9.1, a9, a2 hgw, hg2, a7, a8⟩ (fun hs0 => ?_)
    (fun hs => a8 (hbud hs)) hk
  rcases a1 with hr | hr
  · obtain ⟨sz, _, hsz, hsz8, _⟩ := a10 hr
    rw [hg2, hs0] at hsz; cases hsz; omega
  · rw [← hg2] at hs0 ⊢
    exact a11 hr hs0

end Zlib.Proof.GzreadPub
