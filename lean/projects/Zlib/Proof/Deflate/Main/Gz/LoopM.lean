import Zlib.Proof.Deflate.Main.Gz.TopE2

/-!
# `deflate()` NAME / COMMENT full-buffer branch (`Zlib.Proof.DeflateMainGzLoopM`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

theorem dmg_flush_retV {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {mA : Mem} {os : OSState} {sb : BlockId}
    {soff : Int64} {flush : BitVec IntKind.i32.bits} {lf : Int} {dw : DeflateWitness} {vv : Val} {bg : Nat}
    (hfpre : FlushPendingPre prog gEnv m0 os0 mA os [.ptr sb soff])
    (hinvA : DeflateStateInv prog.tags gEnv mA (.ptr sb soff) dw)
    (hret : ∀ mB, FrozenFlushPendingPost prog gEnv m0 os0 mA os [.ptr sb soff] .void mB os →
      ∀ p, readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some p → p ≠ 0 →
      ∀ mC, MemMutRange mB mC dw.stBid 76 80 →
      readField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
      K.onReturn (.int .i32 0) mC os)
    (hnorm : ∀ mB, FrozenFlushPendingPost prog gEnv m0 os0 mA os [.ptr sb soff] .void mB os →
      readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some 0 →
      K.normal (dmSV vv bg sb soff flush dw.stBid lf mB os)) :
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      (dmSV vv bg sb soff flush dw.stBid lf mA os) [dmgFpCall, dmgIfPend] := by
  have hok_d := internalStateLayoutOK_of_init h
  let fp := flushPendingSpec h userExt
  dsimp only [dmSV, dmRegs3, dmgFpCall, dmgIfPend]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  vc_steps
  rw [h.base.gEnv_lookup_none "flush_pending" (by decide)]
  try rw [(show Sem.enumConst? prog.tags "flush_pending" = none by
    rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide))]
  try rw [h.prog_fnProtos_flush_pending]
  try dsimp only
  try dsimp only [CTy.unqual]
  try change match (deflateMainSpecs h userExt B).toContracts "flush_pending" with
    | none => False | some spec => _
  rw [dm_ctr_fp h userExt B]; dsimp only [CallSpec.toCallContract]
  refine ⟨fp.sym_eq, fp.retTy_eq.symm, by rw [fp.paramTys_eq]; rfl, fp.variadic_eq.symm, ?_⟩
  vc_steps
  have hco : coerceCallArgs mA fp.spec.paramTys fp.spec.variadic
      [(.ptr sb soff, (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)] = some [.ptr sb soff] := by
    rw [fp.paramTys_eq, fp.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
  rw [hco]; dsimp only; rw [fp.pre_eq]
  refine ⟨hfpre, fun rv mB osB hpo => ?_⟩
  rw [fp.post_eq] at hpo
  have hpo0 := hpo
  obtain ⟨⟨hrv, hosB, _, sp2, sb2, soff2, dw2, _, _, _, _, _, pend', _, _, hargs2, hpt2, hinvA', hinvB, _, _, _, _,
    _, _, _, _, hpdB, _⟩, _⟩ := hpo
  subst hrv; subst osB
  injection hargs2 with e3 _; subst e3; injection hpt2 with e4 e5; subst e4 e5
  have e6 := deflateStateInv_unique_de hinvA hinvA'; subst e6
  vc_steps
  obtain ⟨hltB, _⟩ := readVal_u64_of_readNatField?_dw hok_d rfl (by deflate_schema_field_tac) rfl hpdB
  have rPB : readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" =
      some (.int .u64 (BitVec.ofNat 64 pend')) := dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl hpdB
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "pending")
    (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rPB
  rw [vcExprR_lit_mk]
  refine dm_ne0_64 hltB ?_
  by_cases hz : pend' = 0
  · subst hz
    simp only [↓reduceIte, vcBranch, vcTruthy, dm_zero', not_true_eq_false, false_implies, true_and,
      not_false_eq_true, true_implies]
    first
      | exact hnorm mB hpo0 hpdB
      | (vc_steps; exact hnorm mB hpo0 hpdB)
      | (simp only [SymState.exitBlock, freeStack_nil]; exact hnorm mB hpo0 hpdB)
  · simp only [hz, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
      not_false_eq_true, true_implies]
    have hsa := dmg_structAt h hinvB
    vc_steps
    apply sh1_vcExprDiscard_assign_arrow hsa
    focus reg_lookup_tac
    focus decide
    focus str_not_mem_tac
    focus rfl
    focus rfl
    focus deflate_schema_field_tac
    focus decide
    vc_steps
    have em1 : BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 1).toInt) = -1 := by decide
    rw [em1]
    refine ⟨⟨by decide, by decide⟩, ?_⟩
    refine StructAt.vc_write_match_at (fd := ⟨"last_flush", 76, .int .i32, 4, 4⟩) (fld := "last_flush") hsa
      (by deflate_schema_field_tac) rfl (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_of_pure (rv := .int .i32 (-1))
      (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]) ?_
    refine ⟨⟨_, rfl⟩, fun mC _ hsC hmutC => ?_⟩
    have hmC : MemMutRange mB mC dw.stBid 76 80 := by
      have h0 : (0 : Int64).toInt.toNat = 0 := by decide
      simpa only [h0, Nat.zero_add] using hmutC
    have hrdC : readField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "last_flush" = some (.int .i32 (-1)) :=
      structAt_readField?_eq hsC rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
    vc_steps
    exact hret mB hpo0 pend' hpdB hz mC hmC hrdC

theorem dmg_eq_u64 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    {t1 t2 : CTy} (ht1 : t1.intKind? = some .u64) (ht2 : t2.intKind? = some .u64)
    {K : Val → CTy → Prop} (hk : K (.int .i32 (if a = b then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .eq (.int .u64 (BitVec.ofNat 64 a)) t1 (.int .u64 (BitVec.ofNat 64 b)) t2 K := by
  unfold vcBinary vcIntBinOp
  rw [ht1, ht2]
  refine ⟨trivial, ?_⟩
  have e : IntKind.usualArith .u64 .u64 = .u64 := rfl
  have ha' : (BitVec.ofNat 64 a).toNat = a := by simp [Nat.mod_eq_of_lt ha]
  have hb' : (BitVec.ofNat 64 b).toNat = b := by simp [Nat.mod_eq_of_lt hb]
  by_cases hab : a = b
  · simp only [hab, ↓reduceIte] at hk
    simpa [e, valIntNum, IntKind.signed, Sem.cmpOrd, ha', hb', hab, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hk
  · simp only [hab, ↓reduceIte] at hk
    have hab' : (a : Int) ≠ b := fun h' => hab (by exact_mod_cast h')
    simpa [e, valIntNum, IntKind.signed, Sem.cmpOrd, ha', hb', hab, hab', Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb] using hk

/-- Named hypothesis (pure): the `flush_pending` step of the full-buffer branch. -/
def DMGzFlushPure (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (i : Nat) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ bg m6, DMGzQ prog gEnv m0 os0 m3 os sb soff flush dw lf i m6 bg →
    (∃ p, readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "pending" = some p ∧
      readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some p) →
    FlushPendingPre prog gEnv m0 os0 m6 os [.ptr sb soff] ∧ DeflateStateInv prog.tags gEnv m6 (.ptr sb soff) dw ∧
    ∀ mB, FrozenFlushPendingPost prog gEnv m0 os0 m6 os [.ptr sb soff] .void mB os →
      (∀ p, readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some p → p ≠ 0 →
        ∀ mC, MemMutRange mB mC dw.stBid 76 80 →
        readField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
        (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf).onReturn (.int .i32 0) mC os) ∧
      (readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some 0 →
        DMGzQ prog gEnv m0 os0 m3 os sb soff flush dw lf i mB 0 ∧
        (∃ ps, readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some ps ∧ 0 < ps) ∧
        dmgLen prog.tags i mB dw.stBid = dmgLen prog.tags i m6 dw.stBid ∧
        readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "gzindex" =
          readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "gzindex")

theorem dmGzFullStep_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) (hi1 : 2 ≤ i) (hi3 : i ≤ 3)
    (hfp : DMGzFlushPure prog gEnv m0 os0 i) : DMGzFullStep h userExt B i := by
  intro m mc m3 os sb soff flush st lf dw hc vv bg mA hq
  have hc0 := hc
  have hfp' := hfp m mc m3 os sb soff flush st lf dw hc
  have hdw : dw.stBid = st := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hdw
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨hoN, ⟨hb, ho, fb, fo, len, hgz, hfpA, hlen⟩, ⟨g, hg, hgl⟩, ⟨p, hp, hbgp⟩⟩ := id hq
  have hinvA := hoN.1.2.2.1
  rcases hinvA.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po1, pd1, _, _, _, _, _, _, _, _, pblk,
      r1, r2, r3, r4, r5, _, _, _, _, _, _, _, _, _,
      k1, k2, k3, k4, k5, _⟩
  have ep : pd1 = p := Option.some.inj (r5.symm.trans hp)
  subst ep
  have rP := dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl hp
  have rS := dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl r2
  have hlen' : dmgLen prog.tags i mA dw.stBid = len := by simp [dmgLen, hgz, hfpA, hlen]
  unfold dmgFullIf
  dsimp only [dmSV, dmRegs3]
  rw [vcStmtGen_ifStmt_none_mk]
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "pending") (b := dw.stBid)
    (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rP
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "pending_buf_size")
    (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rS
  refine dmg_eq_u64 (by omega) (by omega) rfl rfl ?_
  by_cases hfull : pd1 = pbs
  · simp only [hfull, ↓reduceIte]
    refine dmg_vcbr (k := .i32) (fun _ => ?_) (fun h0 => absurd (by decide) h0)
    vc_steps
    obtain ⟨hpre, _, _, _, hmu, hlibc, _, _, hao, _, hmut, _, _, hinv, hinv3⟩ := id hc0
    obtain ⟨_, _, _, _, _, _, _, Fsbo, _, _⟩ := dmt_ctx hpre hao hmu hlibc hmut hinv hinv3 hoN.1
    have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
    have hsbst : sb ≠ dw.stBid := fun e => Fsbo (e ▸ hstO)
    obtain ⟨owned, hd, _, _, _, hgzm, hready, _, _, hcase⟩ := id hoN.2.2.1
    rw [hgz] at hgzm; injection hgzm with e; subst e
    rcases hcase with h0 | ⟨hdS, _⟩
    · cases h0
    have hbsb : hb ≠ sb := fun e => hdS.1 hb rfl (by rw [e]; rfl)
    have hfsb : fb ≠ sb := by
      rcases (show i = 2 ∨ i = 3 by omega) with rfl | rfl
      · exact fun e => hdS.2.2.1 _ hfpA fb rfl (by rw [e]; rfl)
      · exact fun e => hdS.2.2.2 _ hfpA fb rfl (by rw [e]; rfl)
    obtain ⟨st0, hst0, _⟩ := hinvA.owned_heap _ hstO
    obtain ⟨blkF, hbF, _⟩ := strlenAt_spec hlen
    have hbk : (mA.blocks hb).isSome = true := (dmg_hf_of_ready (gzHeaderLayoutOK_of_init h) hready).blk
    refine dmg_hcrcU_step (vv := vv) (bg := bg) (mm := mA) h userExt B i hi1 hi3 hc0 hoN ⟨pd1, hp, hbgp⟩
      (fun m6 hoN6 hgi6 hblk6 => ?_)
    have hS6 : m6.blocks dw.stBid = mA.blocks dw.stBid := hblk6 _ (Ne.symm hsbst) (by simp [hst0])
    have hH6 : m6.blocks hb = mA.blocks hb := hblk6 _ hbsb hbk
    have hF6 : m6.blocks fb = mA.blocks fb := hblk6 _ hfsb (by simp [hbF])
    have rT : ∀ fld, readField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" fld := fun _ => readField?_congr_block _ hS6
    have rTN : ∀ fld, readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" fld := fun _ => readNatField?_congr_block _ hS6
    have hgz6 := (rT _).trans hgz
    have hfp6 : readField? prog.tags m6 (.ptr hb ho) "gz_header_s" (dmgFld i) = some (.ptr fb fo) :=
      (readField?_congr_block _ hH6).trans hfpA
    have hlen6 : m6.strlenAt fb fo = some len := strlenAt_congr_block hF6 hlen
    have hlen6' : dmgLen prog.tags i m6 dw.stBid = len := by simp [dmgLen, hgz6, hfp6, hlen6]
    have hg6 := (rTN _).trans hg
    have hQ6 : DMGzQ prog gEnv m0 os0 m3 os sb soff flush dw lf i m6 bg :=
      ⟨hoN6, ⟨hb, ho, fb, fo, len, hgz6, hfp6, hlen6⟩, ⟨g, hg6, by rw [hlen6']; rw [hlen'] at hgl; exact hgl⟩,
        ⟨pd1, (rTN _).trans hp, hbgp⟩⟩
    obtain ⟨hfpre, hinv6, hpost⟩ := hfp' bg m6 hQ6 ⟨pd1, (rTN _).trans hp, by rw [rTN, r2, hfull]⟩
    rw [show ∀ a b c : AnnStmt, [a, b, c] = [a, b] ++ [c] from fun _ _ _ => rfl]
    refine vcStmtListGen_append (J := fun s => ∃ mB, s = dmSV vv bg sb soff flush dw.stBid lf mB os ∧
        FrozenFlushPendingPost prog gEnv m0 os0 m6 os [.ptr sb soff] .void mB os ∧
        readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some 0)
      (fun _ => rfl) (fun _ => rfl)
      (dmg_flush_retV h userExt B hfpre hinv6 (fun mB hpo p hp' hp0 mC hmC hrdC => (hpost mB hpo).1 p hp' hp0 mC hmC hrdC)
        (fun mB hpo hp0 => ⟨mB, rfl, hpo, hp0⟩)) ?_
    rintro s' ⟨mB, rfl, hpo, hp0⟩
    obtain ⟨hQB, ⟨psB, hpsB, hpsB0⟩, hlenB, hgiB⟩ := (hpost mB hpo).2 hp0
    dsimp only [dmSV, dmRegs3]
    vc_steps
    simp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, Sem.assignOpToBin?]
    first | refine ⟨rfl, ?_⟩ | refine ⟨trivial, ?_⟩ | skip
    refine vcCast_of_pure (rv := .int .u64 (BitVec.ofNat 64 0))
      (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]) ?_
    refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, ?_⟩
    simp only [vcBindVal]
    intro _ hbv; subst hbv
    refine ⟨0, mB, by simp [RegEnv.set, SymState.exitBlock], hQB, ⟨0, psB, hp0, hpsB, hpsB0⟩, ?_⟩
    have hgB : readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "gzindex" = some g := hgiB.trans hg6
    have hlB : dmgLen prog.tags i mB dw.stBid = len := hlenB.trans hlen6'
    simp only [dmgMeasV, SymState.exitBlock, List.length_nil, Nat.sub_zero, List.take_nil, List.map_nil,
      freeStack_nil]
    simp only [hlB, hgB, hp0, hpsB, hlen', hg, hp, r2, Option.getD_some, hfull]
    split <;> omega
  · simp only [hfull, ↓reduceIte]
    refine dmg_vcbr (k := .i32) (fun h0 => absurd h0 (by decide)) (fun _ => ?_)
    refine ⟨bg, mA, rfl, hq, ⟨pd1, pbs, hp, r2, by omega⟩, Nat.le_refl _⟩

/-- Best theorem of round 3: `DMGzStatesE` with the remaining named hypotheses. -/
theorem dmGzStatesE_proved4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hz : DMGzSymZero prog gEnv m0 os0)
    (hz1 : DMGzIdx0 prog gEnv m0 os0 1) (hz2 : DMGzIdx0 prog gEnv m0 os0 2)
    (xb : DMGzXBody h userExt B) (xf : DMGzXFin h userExt B)
    (fp2 : DMGzFlushPure prog gEnv m0 os0 2) (fp3 : DMGzFlushPure prog gEnv m0 os0 3) :
    DMGzStatesE h userExt B :=
  dmGzStatesE_proved3 h userExt B hz hz1 hz2 xb xf (dmGzFullStep_of h userExt B 2 (by decide) (by decide) fp2)
    (dmGzFullStep_of h userExt B 3 (by decide) (by decide) fp3)

end Zlib.Proof.DeflateMainGz
