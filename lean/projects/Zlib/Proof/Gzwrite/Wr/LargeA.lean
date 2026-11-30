import Zlib.Proof.Gzwrite.Wr.Large
import Zlib.Proof.Gzwrite.Api.Flush4

/-! # `gz_write`, large-write branch, statement 1 (`Zlib.Proof.GzwriteWrLargeA`)

`if (state->strm.avail_in && gz_comp(state, Z_NO_FLUSH) == -1) return 0;`: the pending input is compressed
first (coherent `gz_comp` step, `checkWriteIn` restored by `gzwa_comp_inv5`); on success `avail_in = 0`
(`GzCompPost`, `flush ≠ Z_FINISH`).  Continuation `GzwwLargeS2Hyp`: the rest of the `else` block from a coherent
step `m → m5` with `avail_in = 0`, `size`, `skip`, `x.pos` as before. -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteApi
set_option maxRecDepth 200000

/-- Statements 2.. of the `else` block. -/
def gzwwLargeTail (L : Nat → Option LoopAnn) : List AnnStmt := (gzwwLargeList L).drop 1

def GzwwLargeS2Hyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv)
    (L : Nat → Option LoopAnn) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (bufPtr : Val) (len : BitVec 64) (roomV : Val)
    (m5 : Mem) (os5 : OSState) (gw5 : GzWitness) (sz : Nat) (xPos : Int),
    GzWritePreT prog gEnv m0 os0 m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len] → len ≠ 0 →
    GzWriteStepPre prog gEnv m0 os0 m os gw →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m5 os5 gw5 →
    readNatField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" "size" = some sz → 0 < sz → sz ≤ len.toNat →
    readIntField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    readIntField? prog.tags m5 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos →
    0 ≤ xPos → (len.toNat : Int) ≤ 2 ^ 63 - 1 - xPos →
    readNatField? prog.tags m5 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 →
    ∀ kk : ContPost, kk.onReturn = (fnEntryPost gzwriteTU_fn_gz_write (GzWritePostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, bufPtr, .int .u64 len]).onReturn →
    (∀ s, GzwwJoin prog gEnv m0 os0 m os gw len s → kk.normal s) →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) kk
      { regs := gzwwRegs gw.gzBid bufPtr len len roomV .undef, stack := [], mem := m5, os := os5 } (gzwwLargeTail L)

private theorem gzww_ne_m1' {r : BitVec 32} (hr : r ≠ BitVec.ofInt 32 (-1)) (h : r.toInt = 0 ∨ r.toInt = -1) :
    r.toInt = 0 := by
  rcases h with h | h
  · exact h
  · exact absurd (BitVec.eq_of_toInt_eq (by rw [h]; decide)) hr

theorem gzww_large_s1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC2 prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_comp" = some Cc.spec.toCallContract)
    (L : Nat → Option LoopAnn) (HS2 : GzwwLargeS2Hyp prog gEnv m0 os0 contracts L) :
    GzwwBranchHyp false prog gEnv m0 os0 contracts L := by
  intro m os gw bufPtr len m2 os2 gw2 xPos roomV sz hpre hlen hstep F2 hsz hpos hle hsk hp hx0 hroom k hk hJ _ hR2
  simp only [Bool.false_eq_true, ↓reduceIte] at hle ⊢
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have F0 := F2
  obtain ⟨⟨hlib2, _, _, hb2, _, hinv2, hmode2, hfresh2, _, hsv2, _, _, _, _, hms2⟩, _⟩ := F0
  have hstep2 : GzWriteStepPre prog gEnv m0 os0 m2 os2 gw2 := ⟨hlib2, hinv2, hmode2, hfresh2, hsv2, hms2⟩
  have hsz2 : readNatField? prog.tags m2 (.ptr gw2.gzBid 0) "gz_state" "size" = some sz := by rw [hb2]; exact hsz
  obtain ⟨inBid, inBlk, hinw, hinb, _, nI, aI, hni, hav, _⟩ := gzww_inClause_of_inv hinv2 hmode2 hsz2 hpos
  rw [hb2] at hni hav
  have hkk : ∀ s, GzwwJoin prog gEnv m0 os0 m os gw len s → k.normal (s.exitBlock 6 0) := fun s hs => by
    rw [gzww_join_exit hs]; exact hJ s hs
  have HS2' := fun m5 os5 gw5 F5 hsz5 hsk5 hp5 hav5 kk hkr hkn =>
    HS2 m os gw bufPtr len roomV m5 os5 gw5 sz xPos hpre hlen hstep F5 hsz5 hpos hle hsk5 hp5 hx0 hroom hav5 kk hkr hkn
  unfold gzwwLargeTail gzwwLargeList gzwwLarge at HS2'
  unfold gzwwLarge
  dsimp only [gzwwRest6, gzwwCfg, gzwriteTU_fn_gz_write, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop] at HS2' ⊢
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk]
  have hok_s := zStreamLayoutOK_of_init h
  have hstrm : StructAt prog.tags m2 gw.gzBid 136 zStreamSchema true
      (FieldVals.empty.set "avail_in" (.int .u32 (BitVec.ofNat IntKind.u32.bits aI))) := by
    obtain ⟨_, _, _, hpath⟩ := hinv2.2.2.1
    have hS := gzState_to_structAt_empty h hinv2.2.1 hpath
    have h136 : Int64.ofInt ((0 : Int64).toInt + 136) = 136 := by decide
    have := gzState_strm_member hS hok_s; rw [h136, hb2] at this
    exact this.withField (by gz_schema_field_tac)
      (readVal_u32_of_readNatField?_schema hok_s rfl (by gz_schema_field_tac) rfl hav).2
  have haI_lt := (readVal_u32_of_readNatField?_schema hok_s rfl (by gz_schema_field_tac) rfl hav).1
  refine vcExprR_member_arrow_strm_avail_in h rfl (by decide) hstrm (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  by_cases ha0 : aI = 0
  · subst ha0
    refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_)
    exact HS2' m2 os2 gw2 F2 hsz hsk hp hav _ hk hkk
  have hne0 : BitVec.ofNat IntKind.u32.bits aI ≠ 0 := fun he => ha0 (by
    have := congrArg BitVec.toNat he; simp at this; omega)
  refine vcBranch_int_ne_zero hne0 ?_
  rw [vcExprR_binary_mk, vcExprR_call_mk]
  unfold vcExprR
  dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
  refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_comp ?_
  (try dsimp only [CTy.unqual]); rw [hctr]
  refine ⟨Cc.sym_eq, Cc.retTy_eq.symm, by rw [Cc.paramTys_eq], Cc.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk, show Sem.ofIntCast IntKind.i32 0 = Val.int IntKind.i32 (BitVec.ofInt 32 0)
    from rfl]
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [gzwa_coerce_comp Cc gw.gzBid (BitVec.ofInt 32 0)]
  dsimp only
  rw [Cc.pre_eq]
  have hargs2 : ([.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 0)] : List Val) =
      [.ptr gw2.gzBid 0, .int .i32 (BitVec.ofInt 32 0)] := by rw [hb2]
  refine ⟨by rw [hargs2]; exact gzwa_compPre hstep2 (by decide) (by decide), fun rv m5 os5 hpo => ?_⟩
  rw [Cc.post_eq, hargs2] at hpo
  have hpreF : GzWriteStepPreCore false prog gEnv m0 os0 m2 os2 gw2 :=
    ⟨hlib2, GzStateInvBase.weaken id id (fun _ => rfl) hinv2, hmode2, hfresh2, hsv2, hms2⟩
  obtain ⟨gw5, _, hin5, hblk5, S⟩ := hpo.1.2 gw2 _ rfl hpreF sz hsz2 hpos
  have hinv5 := gzwa_comp_inv5 hinv2 hmode2 hpo.1.1.1.1 S (Or.inr ⟨sz, hsz2, hpos, hin5, hblk5⟩)
  have F5 : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m5 os5 gw5 :=
    gzww_step_setInv (gzw_frozenStepPost_trans F2 S) hinv5
  obtain ⟨r, hr'⟩ : ∃ r : BitVec 32, rv = .int .i32 r := by
    obtain ⟨_, _, r, _, _, hrv, _⟩ := hpo.1.1.1.1; exact ⟨r, hrv⟩
  subst hr'
  obtain ⟨gwE, flE, r0, gwE', hargsE, hrv, hr, hposE, hfldE, _, _, hcaseE, PE⟩ := hpo.1.1.1.1
  cases hrv
  have hbE : gwE.gzBid = gw2.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsE; exact hargsE.1.symm
  have hflE : flE = BitVec.ofInt 32 0 := by
    simp only [List.cons.injEq, and_true] at hargsE
    obtain ⟨_, hf⟩ := hargsE; cases hf; rfl
  have hbE' : gwE'.gzBid = gwE.gzBid := PE.2.2.2.1
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  rw [Cc.retTy_eq]
  refine vcBinary_i32_eq (a := (r : BitVec IntKind.i32.bits)) (b := BitVec.ofInt IntKind.i32.bits (-1)) ?_
  by_cases hr1 : r = BitVec.ofInt 32 (-1)
  · subst hr1
    simp only [decide_true, ↓reduceIte]
    refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_)
    rw [vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
    refine vcReturn_int (k := .u64) rfl ?_
    dsimp only [SymState.exitFn, List.map]; rw [hk, hfs]
    exact gzww_post_of_step (r := 0) hstep F5 (Nat.zero_le _) (fun hr => by
      have := gzwa_rest_comp h hinv2 hmode2 hpo.1.1.1.1 S hin5 hsz2 hpos (by rw [hb2]; exact hR2 hr)
      rw [hb2] at this; exact this)
  have hne : decide (r.toInt = (BitVec.ofInt 32 (-1)).toInt) = false := by
    simp only [decide_eq_false_iff_not]; intro he; exact hr1 (BitVec.eq_of_toInt_eq he)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_)
  have hr0 := gzww_ne_m1' hr1 hr
  obtain ⟨_, hsz5, _, nI', aI', _, hav', _, _, _, hz⟩ :=
    hcaseE sz nI aI (by rw [hbE]; exact hsz2) hpos (by rw [hbE, hb2]; exact hni) (by rw [hbE, hb2]; exact hav)
  have ha0' : aI' = 0 := hz (by rw [hflE]; decide) hr0
  subst ha0'
  have hb5 : gw5.gzBid = gw.gzBid := by rw [S.1.2.2.2.1, hb2]
  have hbE'' : gwE'.gzBid = gw.gzBid := by rw [hbE', hbE, hb2]
  refine HS2' m5 os5 gw5 F5 (by rw [← hbE'']; exact hsz5) ?_ ?_ (by rw [← hbE'']; exact hav') _ hk hkk
  · have := hfldE "skip" (by simp)
    unfold readIntField? at hsk ⊢; rw [← hbE'', this, hbE, hb2]; exact hsk
  · rw [← hbE'', hposE, hbE, hb2]; exact hp

end Zlib.Proof.GzwriteWr
