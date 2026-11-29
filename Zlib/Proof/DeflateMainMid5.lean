import Zlib.Proof.DeflateMainBoundary
import Zlib.Proof.DeflateMainPsmPre

/-!
# `deflate()` — `DMMidOf5` (`Zlib.Proof.DeflateMainMid5`): the gzip-states entry predicate when the INIT_STATE
block is skipped, for the case where nothing was pending at entry; the `flush_pending` case is the narrower
named obligation `DMMidOf5Fl`. `dmC_stw`: the corrected post for a pure `status` write.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- A `status` write (bytes 8..12 of the state block) seen as a `Z_STREAM_ERROR`-shaped partial call. -/
theorem dmC_stw {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m1 : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (hpre : DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush])
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hinv1 : DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw)
    (hmut : MemMutRange m m1 dw.stBid 8 12) (hlib1 : LibGlobalsOk prog gEnv m0 os0 m1 os)
    (hT : ∀ fld, fld ≠ "status" → readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) :
    FrozenDeflatePostC prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] (.int .i32 (-2)) m1 os := by
  obtain ⟨_, sp, fl, hargs, hst⟩ := hpre
  injection hargs with e1 _
  rcases hst with hbad | ⟨sb', soff', dw0, nextIn, nextOut, availIn, availOut, owned, hd, hpt, htc, hinv0, _, _, _,
    _, hhd, _, _, hsbo, _, _, _, hni, hai, hno, hao, _, _, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have e := deflateStateInv_unique_de hinv0 hinv; subst e
  have hstO : dw0.stBid ∈ dw0.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨stblk, hstb, hstk, _⟩ := hinv.owned_heap dw0.stBid hstO
  have hob : ∀ x, x ≠ dw0.stBid → m1.blocks x = m.blocks x := hmut.2.1
  have hsbne : sb ≠ dw0.stBid := fun e => hsbo (by rw [e]; exact hstO)
  have hS : ∀ fld, readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ (hob sb hsbne)
  have hSN : ∀ fld, readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readNatField?_congr_block _ (hob sb hsbne)
  have hSI : ∀ fld, readIntField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld =
      readIntField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readIntField?_congr_block _ (hob sb hsbne)
  have hTI : ∀ fld, fld ≠ "status" → readIntField? prog.tags m1 (.ptr dw0.stBid 0) "internal_state" fld =
      readIntField? prog.tags m (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hT fld hf]
  obtain ⟨wrap0, hwrap, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.1
  have hle := LocalEffect.of_memMutRange (os := os) hmut (by simp [hstb])
  refine ⟨⟨rfl, hlib1, .ptr sb soff, flush, -2, rfl, rfl, Or.inr ⟨sb, soff, dw0, nextIn, nextIn, nextOut, nextOut,
    availIn, availIn, availOut, availOut, wrap0, hd, rfl, hinv, hinv1, fun h0 => ?_, hwrap, hhd,
    (hT _ (by decide)).trans hhd, fun hw => ⟨wrap0, (hTI _ (by decide)).trans hwrap, hw⟩,
    hni, hai, hno, hao, (hS _).trans hni, (hSN _).trans hai, (hS _).trans hno, (hSN _).trans hao,
    Nat.le_refl _, Nat.le_refl _, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _), fun _ => rfl,
    fun h => absurd h (Nat.lt_irrefl _), fun _ => ⟨by decide, by decide⟩, fun _ _ _ _ _ _ h0 => absurd h0 (by decide),
    fun _ _ _ h => absurd h (Nat.lt_irrefl _), fun _ _ _ _ hne _ _ => absurd (by decide) hne,
    fun msg0 hm hok => ⟨msg0, (hS _).trans hm, ?_⟩,
    PreservesOutsideRange.of_blocks_eq (hob sb hsbne), ⟨fun b _ hnS => ?_, fun b blk hb1 hb2 hnS => ?_⟩,
    ⟨hmut.1, fun b blk hb hk => ?_⟩, fun b blk hb hk => ?_⟩⟩,
    .ptr sb soff, [(dw0.stBid, 8, 12)], fun _ => False, rfl, hle,
    ⟨fun h0 => Val.noConfusion h0, fun sb2 soff2 dw2 nextOut2 aO aO' hp2 hi2 _ _ _ b hb => ?_⟩⟩
  · rcases h0 with ⟨⟨a, ha⟩, ⟨b', hb'⟩, ⟨c, hc⟩, ⟨d, hd'⟩⟩
    exact ⟨⟨a, (hSN _).trans ha⟩, ⟨b', (hSN _).trans hb'⟩, ⟨c, (hSN _).trans hc⟩, ⟨d, (hSI _).trans hd'⟩⟩
  · rcases hok with h0 | ⟨mb0, mblk0, rfl, hmb0, hk0, hp0, hcs⟩
    · exact Or.inl h0
    have hne0 : mb0 ≠ dw0.stBid := fun e => by subst e; rw [hstb] at hmb0; cases hmb0; rw [hstk] at hk0; cases hk0
    refine Or.inr ⟨mb0, mblk0, rfl, (hob _ hne0).trans hmb0, hk0, hp0, ?_⟩
    obtain ⟨b2, off2, len2, e7, hs⟩ := hcs
    injection e7 with e7 e8; subst e7 e8
    exact ⟨_, _, len2, rfl, by unfold Mem.strlenAt at hs ⊢; rw [hob _ hne0]; exact hs⟩
  · exact hob b (fun e => hnS (Or.inr (Or.inl (e ▸ hstO))))
  · exfalso
    have hbne : b ≠ dw0.stBid := fun e => by subst e; rw [hstb] at hb1; cases hb1
    rw [hob b hbne, hb1] at hb2; cases hb2
  · have hbne : b ≠ dw0.stBid := fun e => by subst e; rw [hstb] at hb; cases hb; rw [hstk] at hk; cases hk
    exact ⟨fun _ => (hob b hbne).trans hb, blk, (hob b hbne).trans hb, hk⟩
  · by_cases hbe : b = dw0.stBid
    · exact Or.inr (hbe ▸ hstO)
    · exact Or.inl (by rw [← hob b hbe, hb]; rfl)
  · injection hp2 with e1 e2; subst e1 e2
    have e3 := deflateStateInv_unique_de hinv hi2; subst e3
    rcases hb with ⟨rr, hr, h1⟩ | hmb
    · simp only [List.mem_singleton] at hr; subst hr
      exact Or.inr (Or.inl (h1 ▸ hstO))
    · exact hmb.elim

/-- Named hypothesis (pure assembly): `DMMidOf5` when the leading `flush_pending` produced output. -/
def DMMidOf5Fl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int),
    DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] →
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr st 0) →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" ≠ some .null →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 →
    readIntField? prog.tags m (.ptr st 0) "internal_state" "last_flush" = some lf →
    MemMutRange mc m3 st 76 80 →
    readField? prog.tags m3 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 flush) →
    ∀ dw, dw.stBid = st → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw →
    ∀ m4 p, readNatField? prog.tags m3 (.ptr st 0) "internal_state" "pending" = some p → p ≠ 0 →
    FrozenFlushPendingPost prog gEnv m0 os0 m3 os [.ptr sb soff] .void m4 os →
    readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 →
    (readField? prog.tags m4 (.ptr st 0) "internal_state" "status" ≠ some (.int .i32 (BitVec.ofInt IntKind.i32.bits 666)) ∨
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_in" = some 0) →
    ∀ m5, DM6St prog m4 m5 st → DeflateStateInv prog.tags gEnv m5 (.ptr sb soff) dw →
    readIntField? prog.tags m5 (.ptr st 0) "internal_state" "status" ≠ some 42 →
    DMGzPre prog gEnv m0 os0 m3 m5 os sb soff flush dw lf

theorem dmMidOf5_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hfl : DMMidOf5Fl prog gEnv m0 os0) : DMMidOf5 prog gEnv m0 os0 := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 m4 h4 hfc
    m5 h6 hinv5 hne42
  rcases h4 with ⟨e43, hp0, hidle⟩ | ⟨p, hp, hp0', hfp, hao4⟩
  rotate_left
  · exact hfl m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 m4 p
      hp hp0' hfp hao4 hfc m5 h6 hinv5 hne42
  subst m4
  subst hdw
  have hpre0 := hpre
  obtain ⟨hlib, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, hinv0, _, _, _, _, _, _, _, hsbo, hfr, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst hdw0
  have hstO : dw0.stBid ∈ dw0.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨stblk, hstb, _⟩ := hinv.owned_heap dw0.stBid hstO
  have hstc : mc.blocks dw0.stBid = some stblk := (hmu.2 _).trans hstb
  have hne : dw0.stBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfr dw0.stBid hstO).2
  have hob : ∀ x, x ≠ dw0.stBid → m3.blocks x = m.blocks x := fun x hxn => (hmut.2.1 x hxn).trans (hmu.2 x)
  have hsbne : sb ≠ dw0.stBid := fun e => hsbo (by rw [e]; exact hstO)
  have hle3 := LocalEffect.of_memMutRange (os := os) hmut (by simp [hstc])
  have hlib3 := LocalEffect.to_libGlobalsOk hlibc hle3 (fun b hb _ => ⟨fun ht => (by
      rcases ht with ⟨r, hr, h1⟩
      simp only [List.mem_singleton] at hr; subst hr; dsimp only at h1; subst h1
      rw [Option.isNone_iff_eq_none.mp (hfr dw0.stBid hstO).1] at hb; simp at hb),
    id, id⟩)
  have hTm : ∀ fld, fld ≠ "last_flush" → readField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld hf => (dm_lf_rf h hmut hstc hne fld hf).trans (readField?_congr_block _ (hmu.2 _))
  have hpre3 : DeflatePre prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] :=
    dm_pre_congr hpre0 hinv hinv3 (fun x hx' => hob x (fun e => hx' (e ▸ hstO))) hlib3
      (hTm _ (by decide)) (by unfold readIntField?; rw [hTm _ (by decide)])
      (by unfold readNatField?; rw [hTm _ (by decide)])
  obtain ⟨st3blk, hst3, _⟩ := hinv3.owned_heap dw0.stBid hstO
  -- `m3 → m5`
  have key : FrozenDeflatePostC prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 (-2)) m5 os ∧
      (∀ x, x ≠ dw0.stBid → m5.blocks x = m3.blocks x) ∧
      (∀ fld, fld ≠ "status" → readField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" fld =
        readField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" fld) ∧
      (readIntField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" "status" = some 666 →
        readIntField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "status" = some 666) := by
    rcases h6 with e53 | ⟨_, _, hm35, hs113⟩
    · subst e53
      exact ⟨(frozenDeflatePost_noop' hpre3 (by decide) (MemBlocksUnchanged.refl _) hlib3).toC, fun _ _ => rfl,
        fun _ _ => rfl, id⟩
    · have hT := dm_st_rf h hm35 hst3 hne
      have hle5 := LocalEffect.of_memMutRange (os := os) hm35 (by simp [hst3])
      have hlib5 := LocalEffect.to_libGlobalsOk hlib3 hle5 (fun b hb _ => ⟨fun ht => (by
          rcases ht with ⟨r, hr, h1⟩
          simp only [List.mem_singleton] at hr; subst hr; dsimp only at h1; subst h1
          rw [Option.isNone_iff_eq_none.mp (hfr dw0.stBid hstO).1] at hb; simp at hb), id, id⟩)
      exact ⟨dmC_stw hpre3 hinv3 hinv5 hm35 hlib5 hT, hm35.2.1, hT, fun h6 => by rw [hs113] at h6; cases h6⟩
  obtain ⟨hC, hob5, hT5, h666⟩ := key
  have hS5 : m5.blocks sb = m3.blocks sb := hob5 sb hsbne
  have hTN : ∀ fld, fld ≠ "status" → fld ≠ "last_flush" →
      readNatField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld h1 h2 => by unfold readNatField?; rw [hT5 fld h1, hTm fld h2]
  have hTI : ∀ fld, fld ≠ "status" → fld ≠ "last_flush" →
      readIntField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld h1 h2 => by unfold readIntField?; rw [hT5 fld h1, hTm fld h2]
  have hlf5 : readIntField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    unfold readIntField?; rw [hT5 _ (by decide), hrd]; simp
  -- head block untouched
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨_, _, n3, _⟩, _⟩ := hnd
  have hH5 : m5.blocks dw0.headBid = m.blocks dw0.headBid := (hob5 _ (Ne.symm n3)).trans (hob _ (Ne.symm n3))
  have hextra : DMExtra prog gEnv m0 m5 [.ptr sb soff, .int .i32 flush] := by
    refine ⟨hx.zerr, fun sb' soff' fl' dw' ha hi sn se ss bs lvl bv r1 r2 r3 r4 r5 r6 => ?_,
      fun sb' soff' fl' dw' ha hi lf' hlf' => ?_, fun sb' soff' fl' dw' ha hi hp => ?_,
      fun sb' soff' fl' dw' ha hi lvl mt hl hm hc => ?_⟩
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv5 hi; subst e
      exact hx.st _ _ _ dw0 rfl hinv sn se ss bs lvl bv ((hTN _ (by decide) (by decide)).symm.trans r1)
        ((hTN _ (by decide) (by decide)).symm.trans r2) ((hTN _ (by decide) (by decide)).symm.trans r3)
        ((hTI _ (by decide) (by decide)).symm.trans r4) ((hTI _ (by decide) (by decide)).symm.trans r5)
        ((hTI _ (by decide) (by decide)).symm.trans r6)
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv5 hi; subst e
      rw [hlf5] at hlf'; injection hlf' with e; subst e; omega
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv5 hi; subst e
      rw [hT5 _ (by decide), hTm _ (by decide)]
      exact hx.pendOut _ _ _ dw0 rfl hinv ((hTN _ (by decide) (by decide)).symm.trans hp)
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv5 hi; subst e
      have hm11 := hx.m11 _ _ _ dw0 rfl hinv lvl mt ((hTI _ (by decide) (by decide)).symm.trans hl)
        ((hTN _ (by decide) (by decide)).symm.trans hm) hc
      intro ss look hs q1 q2 q3 i hi'
      obtain ⟨hv, e, hb⟩ := hm11 ss look hs ((hTN _ (by decide) (by decide)).symm.trans q1)
        ((hTN _ (by decide) (by decide)).symm.trans q2) ((hTN _ (by decide) (by decide)).symm.trans q3) i hi'
      exact ⟨hv, by rw [readVal_eq_of_blocks_eq _ hH5]; exact e, hb⟩
  refine ⟨⟨hC, fun sb' soff' dw' fl' aI aI' aO aO' ha _ _ _ _ _ _ h3 h4 hlt _ => ?_, hinv5, hextra, hlf5,
    fun a b c _ => hidle a b c, h666⟩, hne42⟩
  obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
  rw [readNatField?_congr_block _ hS5, h3] at h4; injection h4 with e; omega

end Zlib.Proof
