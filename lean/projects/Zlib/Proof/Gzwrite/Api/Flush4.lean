import Zlib.Proof.Gzwrite.Api.Flush3
import Zlib.Proof.Gzwrite.Api.Rest
import Zlib.Proof.Gzwrite.Wr.W3
import Zlib.Proof.Gzwrite.Vacate.Call
import Zlib.Proof.Gzwrite.Vacate.VC2

/-! # `gzflush` body, segment 5: `(void)gz_comp(state, flush); return state->err;` (`Zlib.Proof.GzwriteApiFlush4`)

Against a `gz_comp` spec with the corrected post `GzwriteWr.GzCompPostC2` (W2: coherent also for `size = 0`).
After the call the `checkWriteIn` clause is restored from `GzCompPost`'s `next_in` progress clause
(`gzwa_comp_inv5`). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

/-- `GzCompPre` at a `gz_comp(state, flush)` call from a write-step pre. -/
theorem gzwa_compPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} (hstep : GzWriteStepPre prog gEnv m0 os0 m os gw)
    {fl : BitVec 32} (h0 : 0 ≤ fl.toInt) (h5 : fl.toInt ≤ 5) :
    GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 fl] := by
  obtain ⟨hlib, hinv, hmode, hfresh, hstr, hsafe⟩ := hstep
  have hinvF : GzStateInvBase true true false prog.tags gEnv m gw :=
    GzStateInvBase.weaken id id (fun _ => rfl) hinv
  refine ⟨gw, fl, rfl, ⟨hlib, hinvF, hmode, hfresh, hstr, hsafe⟩, h0, h5, ?_⟩
  have hinv' := hinv
  rcases hinv' with ⟨hnd, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    _, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  by_cases hs0 : size = 0
  · subst hs0; exact Or.inl f3
  right
  obtain ⟨inBid, inBlk, hinw, hin_m, hin_sz, nextIn, availIn, hni, havi, hc⟩ :=
    gzww_inClause_of_inv hinv hmode f3 (by omega)
  obtain ⟨hne_gz, hne_p, hne_msg, hne_out, hne_st⟩ := gw_in_disjoint hnd hinw
  have hin_own : inBid ∈ gw.ownedList := by simp [GzWitness.ownedList, hinw]
  have hdisj : DisjointFrom (.ptr inBid 0) (fun b =>
      b = gw.gzBid ∨ b = gw.pathBid ∨ gw.msg? = some b ∨ b = os.errnoBlk ∨
      os.strerrorBlk = some b ∨ gw.out? = some b ∨ b ∈ GzWitness.streamOwnedList gw.stream?) := by
    intro b hb hbad
    simp only [PtrBlock, Option.some.injEq] at hb; subst hb
    rcases hbad with h1 | h1 | h1 | h1 | h1 | h1 | h1
    · exact hne_gz h1
    · exact hne_p h1
    · exact hne_msg h1
    · exact (hfresh inBid hin_own).2 (h1.trans hlib.2.2.errnoBlkEq)
    · exact (hstr inBid h1).1 hin_own
    · exact hne_out h1
    · exact hne_st h1
  refine ⟨size, nextIn, availIn, f3, by omega, hni, havi, ?_⟩
  rcases hc with ⟨rfl, hn⟩ | ⟨o, rfl, hole, hbytes⟩
  · refine ⟨Or.inl rfl, ?_⟩
    rcases hn with rfl | ⟨o, _, rfl⟩
    · intro b hb; simp [PtrBlock] at hb
    · intro b hb hbad; simp only [PtrBlock, Option.some.injEq] at hb; subst hb; exact hdisj _ rfl hbad
  · have hoT := int64_ofNat_toInt_of_lt (Nat.lt_of_le_of_lt (by omega : o ≤ inBlk.size) (block_size_lt_2_63 inBlk))
    refine ⟨Or.inr ⟨inBid, Int64.ofNat o, inBlk, rfl, hin_m, ?_, fun i hi => ?_⟩, ?_⟩
    · simp only [Mem.inBounds, hoT, Bool.and_eq_true, decide_eq_true_eq]; omega
    · rw [hoT]; exact hbytes i hi
    · intro b hb hbad; simp only [PtrBlock, Option.some.injEq] at hb; subst hb; exact hdisj _ rfl hbad

theorem gzwa_coerce_comp {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {m : Mem}
    {Pre : Mem → OSState → List Val → Prop} {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (C : FrozenCallSpec prog cfg ext gzwriteTU_fn_gz_comp Pre Post) (gzBid : BlockId) (fl : BitVec 32) {stateTy : CTy} :
    Sem.coerceCallArgs m C.spec.paramTys C.spec.variadic
      [(.ptr gzBid 0, stateTy), (.int .i32 fl, .int .i32)] = some [.ptr gzBid 0, .int .i32 fl] := by
  have hcast : Sem.castVal m (.int .i32) (.int .i32 fl) = some (.int .i32 fl) := (vst_int (k := .i32) fl).castVal_self m
  rw [C.paramTys_eq, C.variadic_eq]
  dsimp only [gzwriteTU_fn_gz_comp, Sem.coerceCallArgs, CTy.isVoid, Bool.false_eq_true, ↓reduceIte, guard,
    Nat.reduceAdd, beq_self_eq_true, List.length, List.zip, List.zipWith, List.map, List.mapM, List.mapM.loop,
    List.reverse, List.reverseAux, bind, Option.bind, pure, Pure.pure]
  rw [hcast]; rfl

/-- The invariant after `gz_comp`, from its post and the coherent step. -/
theorem gzwa_comp_inv5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m4 m5 : Mem} {os4 os5 : OSState} {gw4 gw5 : GzWitness} {fl : BitVec 32} {rv : Val}
    (hinv4 : GzStateInvBase true true true prog.tags gEnv m4 gw4)
    (hmode4 : readIntField? prog.tags m4 (.ptr gw4.gzBid 0) "gz_state" "mode" = some 31153)
    (hP : GzCompPost prog gEnv m0 os0 m4 os4 [.ptr gw4.gzBid 0, .int .i32 fl] rv m5 os5)
    (S : FrozenGzWriteStepPostCore false prog gEnv m0 os0 m4 os4 gw4 m5 os5 gw5)
    (hcase : readNatField? prog.tags m4 (.ptr gw4.gzBid 0) "gz_state" "size" = some 0 ∨
      ∃ sz, readNatField? prog.tags m4 (.ptr gw4.gzBid 0) "gz_state" "size" = some sz ∧ 0 < sz ∧
        gw5.in? = gw4.in? ∧ ∀ ib, gw4.in? = some ib → m5.blocks ib = m4.blocks ib) :
    GzStateInvBase true true true prog.tags gEnv m5 gw5 := by
  obtain ⟨gwE, flE, r, gwE', hargsE, _, _, _, _, _, hsz0E, hszE, PE⟩ := hP
  have hbE : gwE.gzBid = gw4.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsE; exact hargsE.1.symm
  have hbE' : gwE'.gzBid = gwE.gzBid := PE.2.2.2.1
  have hb5 : gw5.gzBid = gw4.gzBid := S.1.2.2.2.1
  have hinv5F := S.1.2.2.2.2.2.1
  have hmode5 := S.1.2.2.2.2.2.2.1
  rcases hcase with h0 | ⟨sz, hsz, hpos, hin5, hblk5⟩
  · have hI := hsz0E (by rw [hbE]; exact h0)
    have heq : gw5 = gwE' := gzww_gw_unique hinv5F hI (by rw [hb5, hbE', hbE]) hmode5
    subst heq; exact hI
  · apply gzww_setCI hinv5F
    intro sz' hsz' _ inBid inBlk hinw5 hb5blk
    obtain ⟨inBid4, inBlk4, hinw4, hb4, hle4, nextIn, availIn, hni, hav, hc⟩ :=
      gzww_inClause_of_inv hinv4 hmode4 hsz hpos
    have hiq : inBid = inBid4 := by
      rw [hin5, hinw4] at hinw5; exact (Option.some.inj hinw5).symm
    subst hiq
    have hblkeq : inBlk = inBlk4 := by
      rw [hblk5 inBid hinw4, hb4] at hb5blk; exact (Option.some.inj hb5blk).symm
    subst hblkeq
    obtain ⟨_, hsz5, _, nextIn', availIn', hni', hav', hle, heqc, hltc, _⟩ :=
      hszE sz nextIn availIn (by rw [hbE]; exact hsz) hpos (by rw [hbE]; exact hni) (by rw [hbE]; exact hav)
    rw [hbE', hbE] at hsz5 hni' hav'
    rw [hb5] at hsz'
    rw [hsz5] at hsz'; cases hsz'
    rw [hb5]
    refine ⟨nextIn', availIn', hni', hav', ?_⟩
    by_cases hlt : availIn' < availIn
    · obtain ⟨ib, ioff, hnI, hnI', hrd⟩ := hltc hlt
      rcases hc with ⟨h0, _⟩ | ⟨o, rfl, hoa, _⟩
      · omega
      · simp only [Val.ptr.injEq] at hnI; obtain ⟨rfl, rfl⟩ := hnI
        have hoT := int64_ofNat_toInt_of_lt (Nat.lt_of_le_of_lt (by omega : o ≤ inBlk.size) (block_size_lt_2_63 inBlk))
        have hcast : (Int64.ofNat o).toInt + ((availIn : Int) - (availIn' : Int)) =
            ((o + (availIn - availIn') : Nat) : Int) := by rw [hoT]; omega
        have hni2 : nextIn' = .ptr inBid (Int64.ofNat (o + (availIn - availIn'))) := by
          rw [hnI']; first | (rw [hcast]; rfl) | (simp only [hcast]; rfl)
        have hoT' := int64_ofNat_toInt_of_lt (x := o + (availIn - availIn'))
          (Nat.lt_of_le_of_lt (by omega : o + (availIn - availIn') ≤ inBlk.size) (block_size_lt_2_63 inBlk))
        by_cases ha0 : availIn' = 0
        · exact Or.inl ⟨ha0, Or.inr ⟨o + (availIn - availIn'), by omega, hni2⟩⟩
        · refine Or.inr ⟨o + (availIn - availIn'), hni2, by omega, fun j hj => ?_⟩
          rcases hrd with h | ⟨b, off, blk, hp, hb, _, hbytes⟩
          · exact absurd h ha0
          · rw [hni2] at hp; simp only [Val.ptr.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
            rw [hb5blk] at hb; cases hb
            have := hbytes j hj; rw [hoT'] at this
            have e : ((o : Int) + ((availIn - availIn' : Nat) : Int)).toNat = o + (availIn - availIn') := by omega
            first | (rw [e] at this; exact this) | (simp only [Int.toNat_natCast] at this; exact this) | simpa using this
    · have heq : availIn' = availIn := by omega
      subst heq
      rw [heqc rfl]
      exact hc

/-- Segment 5 of `gzflush`. -/
theorem gzwa_flush_tail4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzCompPostC2R prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_comp" = some Cc.spec.toCallContract) :
    GzwaFlushTail4Hyp prog gEnv m0 os0 contracts := by
  intro m os gw fl k m4 os4 gw4 hinv0 F4 h0 h4 hrest4 hk
  have F4c := F4
  obtain ⟨⟨hlib4, _, _, hb4, _, hinv4, hmode4, hfresh4, _, hsv4, _, _, _, _, hms4⟩, _⟩ := F4c
  have hpre4 : GzWriteStepPre prog gEnv m0 os0 m4 os4 gw4 := ⟨hlib4, hinv4, hmode4, hfresh4, hsv4, hms4⟩
  have hargs4 : ([.ptr gw.gzBid 0, .int .i32 fl] : List Val) = [.ptr gw4.gzBid 0, .int .i32 fl] := by rw [hb4]
  dsimp only [gzwaFlushTail4, gzwriteTU_fn_gzflush, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_cast_mk, vcExprR_cast_mk, vcExprR_call_mk]
  unfold vcExprR
  dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
  refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_comp ?_
  (try dsimp only [CTy.unqual]); rw [hctr]
  refine ⟨Cc.sym_eq, Cc.retTy_eq.symm, by rw [Cc.paramTys_eq], Cc.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [gzwa_coerce_comp Cc gw.gzBid fl]
  dsimp only
  rw [Cc.pre_eq]
  refine ⟨by rw [hargs4]; exact gzwa_compPre hpre4 h0 (by omega), fun rv m5 os5 hpo => ?_⟩
  rw [Cc.post_eq, hargs4] at hpo
  have hrest5 : GzwaRest prog.tags m5 gw.gzBid := by
    have := gzwa_rest_compC h hpre4 (gzwa_compPre hpre4 h0 (by omega)) hpo (by rw [hb4]; exact hrest4)
    rw [hb4] at this; exact this
  replace hpo := hpo.1
  unfold vcCast
  simp only [vcPureCast?, CTy.unqual, CTy.isVoid, ↓reduceIte]
  have hpreF : GzWriteStepPreCore false prog gEnv m0 os0 m4 os4 gw4 :=
    ⟨hlib4, GzStateInvBase.weaken id id (fun _ => rfl) hinv4, hmode4, hfresh4, hsv4, hms4⟩
  obtain ⟨s, hs⟩ : ∃ s, readNatField? prog.tags m4 (.ptr gw4.gzBid 0) "gz_state" "size" = some s := by
    have hi := hinv4
    rcases hi with ⟨_, _, _, _, _, _, size, _, _, _, _, _, _, _, _, _, _, _, _, f3, _⟩
    exact ⟨size, f3⟩
  have key : ∃ gw5, FrozenGzWriteStepPostCore false prog gEnv m0 os0 m4 os4 gw4 m5 os5 gw5 ∧
      GzStateInvBase true true true prog.tags gEnv m5 gw5 := by
    by_cases hs0 : s = 0
    · subst hs0
      obtain ⟨gw5, _, S⟩ := hpo.2 gw4 fl rfl hpreF hs
      exact ⟨gw5, S, gzwa_comp_inv5 hinv4 hmode4 hpo.1.1.1.1 S (Or.inl hs)⟩
    · obtain ⟨gw5, _, hin5, hblk5, S⟩ := hpo.1.2 gw4 fl rfl hpreF s hs (by omega)
      exact ⟨gw5, S, gzwa_comp_inv5 hinv4 hmode4 hpo.1.1.1.1 S (Or.inr ⟨s, hs, by omega, hin5, hblk5⟩)⟩
  obtain ⟨gw5, S, hinv5⟩ := key
  have Ff : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m5 os5 gw5 :=
    gzww_step_setInv (gzw_frozenStepPost_trans F4 S) hinv5
  rw [vcStmtListGen_singleton_mk]
  exact gzwa_flush_ret_err h hinv0 Ff hrest5 hk

end Zlib.Proof.GzwriteApi
