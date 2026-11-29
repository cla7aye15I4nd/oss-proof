import Zlib.Proof.DeflateApiParams18

/-!
# `deflateParams` segment 4, the state after S6 and the unchanged-level path (`Zlib.Proof.DeflateApiParams19`)

* `dap_mid_basics`: from `DapMid`'s memory facts: the post up to `m1`, `DeflateStateInv`, slack and library globals
  at `m1`.
* `dap_R8_same`: when `s->level == level` (S7 skipped) the state is `DapR8 … m1 m1`.
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

theorem dap_mid_basics {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m mc m1 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {lv st lv' : BitVec IntKind.i32.bits}
    {dw : DeflateWitness} {k : Nat}
    (hpre : DeflateParamsPre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st])
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hmu : MemBlocksUnchanged m mc) (hlibc : LibGlobalsOk prog gEnv m0 os0 mc os)
    (hmid : (m1 = mc ∧ DapNoFlush prog m dw st k lv') ∨ DapAfterFlush prog gEnv m0 os0 mc m1 os sb soff dw) :
    (∃ r0 : BitVec 32,
      FrozenDeflateParamsPost prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st] (.int .i32 r0) m1 os) ∧
    DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw ∧ DeflateRestSlack prog.tags m1 dw ∧
    LibGlobalsOk prog gEnv m0 os0 m1 os := by
  have hinvc : DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw := DeflateApi.DeflateStateInv.congr_all hmu.2 hinv
  rcases hmid with ⟨rfl, _⟩ | ⟨r, _, hpoW, _⟩
  · have hslk : DeflateRestSlack prog.tags m dw := dm_pre_slack ((dap_pre_iff (fl := lv)).1 hpre) hinv
    exact ⟨⟨BitVec.ofInt 32 (-2), dap_post_noop hpre (by decide) hmu hlibc⟩, hinvc, hslk.congr_block (hmu.2 _), hlibc⟩
  · refine ⟨⟨r, dap_post_pre_mu hmu (dap_post_ofC hpoW.1)⟩, ?_⟩
    obtain ⟨⟨_, hlib1, _, _, _, hargs, _, hor⟩, _⟩ := hpoW.1
    injection hargs with eh _; subst eh
    rcases hor with ⟨hbad, _⟩ | ⟨_, _, dw', _, _, _, _, _, _, _, _, _, _, e, hinv0, hinv', _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslk'⟩
    · cases hbad
    injection e with e1 e2; subst e1 e2
    have e3 := deflateStateInv_unique_de hinv0 hinvc; subst e3
    exact ⟨hinv', hslk', hlib1⟩

/-- The pieces of `DapR8` that hold for `m2 = m1` except the level-dependent ones. -/
theorem dap_inv_pieces {tags : TypeEnv} {gEnv : Env} {m1 : Mem} {strm : Val} {dw : DeflateWitness}
    (hinv1 : DeflateStateInv tags gEnv m1 strm dw) :
    (∃ x, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "max_chain_length" = some x) ∧
    (∃ x, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "max_lazy_match" = some x) ∧
    (∃ x, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "good_match" = some x) ∧
    (∃ x, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "nice_match" = some x) ∧
    (∃ sl, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "slid" = some sl ∧ (sl = 0 ∨ sl = 1)) ∧
    (∃ x, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "matches" = some x) ∧
    (∀ wsize, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
      HeapRwBlock m1 dw.prevBid (2 * wsize) 2 ∧
      (∀ pblk, m1.blocks dw.prevBid = some pblk → pblk.baseAddr.toNat % 2 = 0) ∧
      NonPtrBytes m1 dw.prevBid (2 * wsize)) ∧
    (∀ wsize hsize, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
      readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
      ∃ hblk, m1.blocks dw.headBid = some hblk ∧ hblk.kind = .heap ∧ hblk.perm = .rw ∧
        2 * hsize ≤ hblk.size ∧ 2 ≤ hblk.align ∧ hblk.baseAddr.toNat % 2 = 0 ∧
        (∀ i < hsize, ∃ hv : BitVec 16,
          Sem.readVal tags m1 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
          hv.toNat < 2 * wsize)) := by
  rcases hinv1.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hw, hpbuf, _⟩
  rcases hw with ⟨wb, ws, wm, wz, r1, r2, r3, r4, b1, b2, b3, b4, b5, r5, hwh, r6, hpb, hpba, hpnp, hhash, hpos⟩
  rcases hhash with ⟨ih, hb, hs, hm, hsh, hblk, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7,
    f6, hmb, k1, k2, k3, k4, k5, hrd⟩
  rcases hpos with ⟨_, _, _, _, _, _, _, _, mc', ml', gm', nm', _, sl', _, _,
    _, _, _, _, _, _, _, _, q9, q10, q11, q12, _, q14, _, _, _, _, _, _, _, _, _, _, _, c11, _⟩
  rcases hpbuf with ⟨_, _, _, _, _, _, _, _, mt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r11, _⟩
  refine ⟨⟨_, q9⟩, ⟨_, q10⟩, ⟨_, q11⟩, ⟨_, q12⟩, ⟨_, q14, c11⟩, ⟨_, r11⟩, fun ws' hws => ?_, fun ws' hs' hws hhs => ?_⟩
  · rw [r2] at hws; injection hws with e; subst e; exact ⟨hpb, hpba, hpnp⟩
  · rw [r2] at hws; injection hws with e; subst e
    rw [f3] at hhs; injection hhs with e; subst e
    exact ⟨hblk, hmb, k1, k2, k3, k4, k5, hrd⟩

theorem dap_R8_same {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m mc m1 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {lv st lv' : BitVec IntKind.i32.bits}
    {dw : DeflateWitness} {k : Nat}
    (hpre : DeflateParamsPre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st])
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hmu : MemBlocksUnchanged m mc) (hlibc : LibGlobalsOk prog gEnv m0 os0 mc os)
    (a1 : 0 ≤ lv'.toInt) (a2 : lv'.toInt ≤ 9) (a3 : 0 ≤ st.toInt) (a4 : st.toInt ≤ 4)
    (hlv : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some (k : Int)) (hk9 : k ≤ 9)
    (hmid : (m1 = mc ∧ DapNoFlush prog m dw st k lv') ∨ DapAfterFlush prog gEnv m0 os0 mc m1 os sb soff dw)
    (hl1 : readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lv'.toInt) :
    DapR8 prog gEnv m0 os0 m m1 m1 os sb soff lv st lv' dw := by
  obtain ⟨hpo1, hinv1, hslk1, hlib1⟩ := dap_mid_basics hpre hinv hmu hlibc hmid
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := dap_inv_pieces hinv1
  have hmA := dap_matchAvail hk9 a1 a2 hmu hinv hinv1 hlv hmid
  rcases hinv1 with ⟨hcore, hbase, hstrict, hidle⟩
  have hinv1' : DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw := ⟨hcore, hbase, hstrict, hidle⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsc, _, _, _, _, _, _, _, _, _, hchain, _⟩ := hcore
  obtain ⟨_, _, _, _, sg1, _, _, _, _, _, _, _, rsg1, _, _⟩ := hsc
  refine ⟨hpre, hpo1, hinv1', hslk1, hlib1, ?_, fun _ _ => rfl, fun blk hb => ⟨blk, hb, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    fun _ _ _ => rfl⟩, dm_stCell h hinv1', hl1, ⟨a1, a2, a3, a4⟩, p1, p2, p3, p4, p5, p6, p7, p8, hchain, ?_,
    hstrict, hidle, ?_⟩
  · exact LocalEffect.mono (fun _ _ h => h) (fun _ h => h) (fun _ h => h.elim) (fun _ h => h)
      (LocalEffect.refl m1 os)
  · intro ml ma lk lvl lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8
    obtain ⟨c1, c2, c3⟩ := hbase.2.2 ml ma lk lvl sg1 lf bs ss ins f1 f2 f3 f4 rsg1 f5 f6 f7 f8
    refine ⟨c1, fun hma => ?_, c3⟩
    obtain ⟨_, _, _, hlf, hbs⟩ := c2 hma
    obtain ⟨h4, hs2, hs3⟩ := hmA ma f2 hma
    rw [hl1] at f4; injection f4 with e; subst e
    exact ⟨h4, hs2, hs3, hlf, hbs⟩
  · intro h0 sn hsn
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bs, _, _, _, ss, _, _, _, _, _, _, _,
      _, _, _, _, rbs, _, _, _, rss, _⟩ := hinv1'.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rse, _, _, _, _, rbi, _⟩ :=
      hinv1'.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact (hslk1 sn _ ss bs _ _ hsn rse rss rbs hl1 rbi).2.2.1 h0

end Zlib.Proof.DeflateApiParams
