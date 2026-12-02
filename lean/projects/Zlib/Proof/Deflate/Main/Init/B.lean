import Zlib.Proof.Deflate.Main.Init.Ret
import Zlib.Proof.Deflate.Main.Trl.Step
import Zlib.Proof.Deflate.Main.Trl.Local
import Zlib.Proof.Deflate.Main.LocalMut
import Zlib.Proof.Deflate.Main.Gz.StepA
import Zlib.Proof.Deflate.Main.DBStep

/-!
# `deflate()` — INIT_STATE exits when the leading block flushed (`Zlib.Proof.DeflateMainInitB`)

The memory chain `m3 →(flush_pending) m4 = m5 →(putShortMSB …) m7 →(adler) m8 →(status) m9 →(flush_pending) m10`
is composed with the second agent's `DMStep` toolkit (`dmt_step_lfl`, `dmg_step_adl`, `dmg_step_trans`,
`dmt_compose`).
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof.DeflateMainTrl Zlib.Proof.DeflateMainGz

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- The composed step `m3 → m7` of the INIT_STATE path after a leading `flush_pending` (the leading
`flush_pending` and the `putShortMSB` header writes). -/
theorem dmIStepB {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId}
    {lf : Int} {dw : DeflateWitness} {m4 m5 : Mem} {hv : BitVec IntKind.u32.bits} {m6 m7 m7' m8 m9 : Mem}
    (E : DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6)
    (C : DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st)
    (h4b : ∃ p, readNatField? prog.tags m3 (.ptr st 0) "internal_state" "pending" = some p ∧ p ≠ 0 ∧
      FrozenFlushPendingPost prog gEnv m0 os0 m3 os [.ptr sb soff] .void m4 os ∧
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0) :
    DMStep prog gEnv m0 os0 m3 m7 os sb soff dw := by
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨hpre, hx, f1, f2, hmu, hlibc, hst, hno, hao, hlf, hmut, hrd, hdw, hinv, hinv3, h4, hfc, h6, hinv5, hs42,
    hpo⟩ := E
  obtain ⟨hd, hro, ⟨bv, hs8⟩, hm8, hm9, hst9⟩ := C
  obtain ⟨p, hp, hp0, hfp1, hao4⟩ := h4b
  subst hdw
  have e54 : m5 = m4 := by
    rcases h6 with e | ⟨_, _, _, hs113⟩
    · exact e
    · rw [hs113] at hs42; cases hs42
  subst e54
  have hpre0 := hpre
  obtain ⟨hlib, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hdd, hpt, htc, hinv0, ⟨ti, hti⟩, ⟨to_, hto⟩,
    ⟨dt, hdt⟩, hown, hgz, _, hsbo, hfr, hm0, hsbe, hni, hai, hno0, hao0, hrdi, hwro, hpb⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst dw0
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨stblk, hstb, _, _⟩ := hinv.owned_heap dw.stBid hstO
  have hstc : mc.blocks dw.stBid = some stblk := (hmu.2 _).trans hstb
  have hne : dw.stBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfr dw.stBid hstO).2
  have hsbne : sb ≠ dw.stBid := fun e => hsbo (by rw [e]; exact hstO)
  have hsbnp : sb ≠ dw.pbufBid := fun e => hsbo (by rw [e]; exact hpbO)
  have hob : ∀ x, x ≠ dw.stBid → m3.blocks x = m.blocks x := fun x hxn => (hmut.2.1 x hxn).trans (hmu.2 x)
  have hS3 : m3.blocks sb = m.blocks sb := hob sb hsbne
  have hAO : aO ≠ 0 := fun h0 => hao (by rw [hao0, h0])
  have hlib3 : LibGlobalsOk prog gEnv m0 os0 m3 os := dm_lib_mut hlibc hmut (by simp [hstc]) (hfr _ hstO).1
  have hT3 : ∀ fld, fld ≠ "last_flush" → readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => (dm_lf_rf h hmut hstc hne fld hf).trans (readField?_congr_block _ (hmu.2 _))
  have hsl3 : DeflateRestSlack prog.tags m3 dw :=
    dm_slack_lf hinv hT3 (dm_lf_new hrd f1 f2) (dm_pre_slack hpre0 hinv)
  -- `bi_valid < 8` at `m3`
  have hbv8 : ∀ bv, readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv →
      bv < 8 := by
    intro bv hbv
    obtain ⟨_, _, _, _, _, _, _, _, _, r4, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _⟩ := hpos
    obtain ⟨_, _, _, _, sn, se, _, _, _, _, bvI, _, _, _, _, _, _, _, _, r7, r8, _, _, _, _, r13, _⟩ :=
      hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hlt := hx.biValid rfl hinv r7 r8 q5 q1 r4 r13
    have hrf := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl r13
    have hnat : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bvI.toNat := by
      unfold readNatField?; rw [hT3 _ (by decide), hrf]
      obtain ⟨k, rfl⟩ : ∃ k : Nat, bvI = k := ⟨bvI.toNat, by omega⟩
      simp [IntKind.signed, dm_toInt_small' k (by omega)]
    rw [hnat] at hbv; injection hbv with hbv; omega
  -- stream block facts at `m3`
  obtain ⟨sblk3, hsb3, hsbp3⟩ : ∃ blk, m3.blocks sb = some blk ∧ blk.perm = .rw := by
    rcases htc with ⟨b, o, blk, hp', hb, hperm, _⟩; cases hp'; exact ⟨blk, hS3.trans hb, hperm⟩
  have hno3 : readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_out" = some nO :=
    (readField?_congr_block _ hS3).trans hno0
  have hao3 : readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO :=
    (readNatField?_congr_block _ hS3).trans hao0
  obtain ⟨hwr3, hdj⟩ : Writable m3 nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) := by
    rcases hwro with h0 | ⟨⟨b, o, blk, rfl, hb, hpm, hin⟩, hdj⟩
    · exact absurd h0 hAO
    · have hbne : b ≠ dw.stBid := fun e => hdj b rfl (Or.inl (by rw [e]; exact hstO))
      exact ⟨⟨b, o, blk, rfl, (hob b hbne).trans hb, hpm, hin⟩, hdj⟩
  -- the first `flush_pending`
  have hfp1c := hfp1
  obtain ⟨⟨_, _, hlib4, sp4, sb4, soff4, dw4, nO3', nO4, aO3', aO4, pend, pend', bv, bv', hargs4, hpt4, hinvA,
    hinv4, _, _, hstf, _, _, hno4, hao4', _, _, hbv3, hbv4, hbvE, _, _, _, _, _, _, _, _, _, _⟩, _⟩ := hfp1
  injection hargs4 with e3 _; subst e3; injection hpt4 with e3 e4; subst e3 e4
  have e5 := deflateStateInv_unique_de hinv3 hinvA; subst e5
  have hb3 := hbv8 _ hbv3
  have hb48 : bv' < 8 := by
    have h16 : ¬ bv = 16 := by omega
    have h8 : ¬ 8 ≤ bv := by omega
    simp only [h16, h8, ↓reduceIte] at hbvE; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r13bv, _⟩ :=
    hinv3.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsl5 : DeflateRestSlack prog.tags m5 dw :=
    dm_slack_ffp hsl3 (fun fld h1 h2 => hstf fld (by
      simp only [restSlackFields, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact absurd rfl h2)) ⟨_, r13bv⟩ hbv4 hb48
  -- `m5 → m7`: the `putShortMSB` calls
  obtain ⟨L56, T56⟩ := dmt_local_psm hinv5 hsl5 hpo
  have L57 : DMLocal prog gEnv m0 os0 m5 m7 os sb soff dw ∧
      (∀ fld, fld ≠ "pending" → readField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld) := by
    rcases hd with ⟨_, rfl⟩ | ⟨_, _, _, a, b, m6', p1, p2⟩
    · exact ⟨L56, T56⟩
    · obtain ⟨L1, T1⟩ := dmt_local_psm L56.2.1 L56.2.2.1 p1
      obtain ⟨L2, T2⟩ := dmt_local_psm L1.2.1 L1.2.2.1 p2
      exact ⟨dmt_local_trans L56 (dmt_local_trans L1 L2),
        fun fld hf => (T2 fld hf).trans ((T1 fld hf).trans (T56 fld hf))⟩
  obtain ⟨L57, T57⟩ := L57
  have S1 := dmt_step_lfl hinv3 hsbo ⟨sblk3, hsb3, hsbp3⟩
    (fun nO' h1 => by rw [hno3] at h1; injection h1 with h1; subst h1; exact hdj)
    (fun nO' aO' ob h1 h2 _ h3 => by
      rw [hno3] at h1; injection h1 with h1; subst h1
      obtain ⟨b, o, blk, hp', hb, hpm, _⟩ := hwr3; subst hp'; cases h3; exact ⟨blk, hb, hpm⟩)
    (dmt_local_refl hlib3 hinv3 hsl3) hbv8 hfp1c L57
  exact S1

/-- The composed step `m3 → m11` of the INIT_STATE return after a leading `flush_pending`. -/
theorem dmIStepB11 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId}
    {lf : Int} {dw : DeflateWitness} {m4 m5 : Mem} {hv : BitVec IntKind.u32.bits} {m6 m7 m7' m8 m9 m10 m11 : Mem}
    (E : DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6)
    (C : DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st)
    (hfp : FrozenFlushPendingPost prog gEnv m0 os0 m9 os [.ptr sb soff] .void m10 os)
    (hm11 : MemMutRange m10 m11 st 76 80)
    (hrd11 : readField? prog.tags m11 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1)))
    (h4b : ∃ p, readNatField? prog.tags m3 (.ptr st 0) "internal_state" "pending" = some p ∧ p ≠ 0 ∧
      FrozenFlushPendingPost prog gEnv m0 os0 m3 os [.ptr sb soff] .void m4 os ∧
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0) :
    DMStep prog gEnv m0 os0 m3 m11 os sb soff dw := by
  have E0 := E
  have C0 := C
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨hpre, hx, f1, f2, hmu, hlibc, hst, hno, hao, hlf, hmut, hrd, hdw, hinv, hinv3, h4, hfc, h6, hinv5, hs42,
    hpo⟩ := E
  obtain ⟨hd, hro, ⟨bvA, hs8⟩, hm8, hm9, hst9⟩ := C
  obtain ⟨p, hp, hp0, hfp1, hao4⟩ := h4b
  subst hdw
  have e54 : m5 = m4 := by
    rcases h6 with e | ⟨_, _, _, hs113⟩
    · exact e
    · rw [hs113] at hs42; cases hs42
  subst e54
  have hpre0 := hpre
  obtain ⟨hlib, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hdd, hpt, htc, hinv0, ⟨ti, hti⟩, ⟨to_, hto⟩,
    ⟨dt, hdt⟩, hown, hgz, _, hsbo, hfr, hm0, hsbe, hni, hai, hno0, hao0, hrdi, hwro, hpb⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst dw0
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨stblk, hstb, _, _⟩ := hinv.owned_heap dw.stBid hstO
  have hstc : mc.blocks dw.stBid = some stblk := (hmu.2 _).trans hstb
  have hne : dw.stBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfr dw.stBid hstO).2
  have hsbne : sb ≠ dw.stBid := fun e => hsbo (by rw [e]; exact hstO)
  have hsbnp : sb ≠ dw.pbufBid := fun e => hsbo (by rw [e]; exact hpbO)
  have hob : ∀ x, x ≠ dw.stBid → m3.blocks x = m.blocks x := fun x hxn => (hmut.2.1 x hxn).trans (hmu.2 x)
  have hS3 : m3.blocks sb = m.blocks sb := hob sb hsbne
  have hAO : aO ≠ 0 := fun h0 => hao (by rw [hao0, h0])
  have hlib3 : LibGlobalsOk prog gEnv m0 os0 m3 os := dm_lib_mut hlibc hmut (by simp [hstc]) (hfr _ hstO).1
  have hT3 : ∀ fld, fld ≠ "last_flush" → readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => (dm_lf_rf h hmut hstc hne fld hf).trans (readField?_congr_block _ (hmu.2 _))
  have hsl3 : DeflateRestSlack prog.tags m3 dw :=
    dm_slack_lf hinv hT3 (dm_lf_new hrd f1 f2) (dm_pre_slack hpre0 hinv)
  -- `bi_valid < 8` at `m3`
  have hbv8 : ∀ bv, readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv →
      bv < 8 := by
    intro bv hbv
    obtain ⟨_, _, _, _, _, _, _, _, _, r4, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _⟩ := hpos
    obtain ⟨_, _, _, _, sn, se, _, _, _, _, bvI, _, _, _, _, _, _, _, _, r7, r8, _, _, _, _, r13, _⟩ :=
      hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hlt := hx.biValid rfl hinv r7 r8 q5 q1 r4 r13
    have hrf := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl r13
    have hnat : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bvI.toNat := by
      unfold readNatField?; rw [hT3 _ (by decide), hrf]
      obtain ⟨k, rfl⟩ : ∃ k : Nat, bvI = k := ⟨bvI.toNat, by omega⟩
      simp [IntKind.signed, dm_toInt_small' k (by omega)]
    rw [hnat] at hbv; injection hbv with hbv; omega
  -- stream block facts at `m3`
  obtain ⟨sblk3, hsb3, hsbp3⟩ : ∃ blk, m3.blocks sb = some blk ∧ blk.perm = .rw := by
    rcases htc with ⟨b, o, blk, hp', hb, hperm, _⟩; cases hp'; exact ⟨blk, hS3.trans hb, hperm⟩
  have hno3 : readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_out" = some nO :=
    (readField?_congr_block _ hS3).trans hno0
  have hao3 : readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO :=
    (readNatField?_congr_block _ hS3).trans hao0
  obtain ⟨hwr3, hdj⟩ : Writable m3 nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) := by
    rcases hwro with h0 | ⟨⟨b, o, blk, rfl, hb, hpm, hin⟩, hdj⟩
    · exact absurd h0 hAO
    · have hbne : b ≠ dw.stBid := fun e => hdj b rfl (Or.inl (by rw [e]; exact hstO))
      exact ⟨⟨b, o, blk, rfl, (hob b hbne).trans hb, hpm, hin⟩, hdj⟩
  -- the first `flush_pending`
  have hfp1c := hfp1
  obtain ⟨⟨_, _, hlib4, sp4, sb4, soff4, dw4, nO3', nO4, aO3', aO4, pend, pend', bv, bv', hargs4, hpt4, hinvA,
    hinv4, _, _, hstf, _, _, hno4, hao4', _, _, hbv3, hbv4, hbvE, _, _, _, _, _, _, _, _, _, _⟩, _⟩ := hfp1
  injection hargs4 with e3 _; subst e3; injection hpt4 with e3 e4; subst e3 e4
  have e5 := deflateStateInv_unique_de hinv3 hinvA; subst e5
  have hb3 := hbv8 _ hbv3
  have hb48 : bv' < 8 := by
    have h16 : ¬ bv = 16 := by omega
    have h8 : ¬ 8 ≤ bv := by omega
    simp only [h16, h8, ↓reduceIte] at hbvE; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r13bv, _⟩ :=
    hinv3.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsl5 : DeflateRestSlack prog.tags m5 dw :=
    dm_slack_ffp hsl3 (fun fld h1 h2 => hstf fld (by
      simp only [restSlackFields, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact absurd rfl h2)) ⟨_, r13bv⟩ hbv4 hb48
  -- `m5 → m7`: the `putShortMSB` calls
  obtain ⟨L56, T56⟩ := dmt_local_psm hinv5 hsl5 hpo
  have L57 : DMLocal prog gEnv m0 os0 m5 m7 os sb soff dw ∧
      (∀ fld, fld ≠ "pending" → readField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld) := by
    rcases hd with ⟨_, rfl⟩ | ⟨_, _, _, a, b, m6', p1, p2⟩
    · exact ⟨L56, T56⟩
    · obtain ⟨L1, T1⟩ := dmt_local_psm L56.2.1 L56.2.2.1 p1
      obtain ⟨L2, T2⟩ := dmt_local_psm L1.2.1 L1.2.2.1 p2
      exact ⟨dmt_local_trans L56 (dmt_local_trans L1 L2),
        fun fld hf => (T2 fld hf).trans ((T1 fld hf).trans (T56 fld hf))⟩
  obtain ⟨L57, T57⟩ := L57
  have S1 := dmt_step_lfl hinv3 hsbo ⟨sblk3, hsb3, hsbp3⟩
    (fun nO' h1 => by rw [hno3] at h1; injection h1 with h1; subst h1; exact hdj)
    (fun nO' aO' ob h1 h2 _ h3 => by
      rw [hno3] at h1; injection h1 with h1; subst h1
      obtain ⟨b, o, blk, hp', hb, hpm, _⟩ := hwr3; subst hp'; cases h3; exact ⟨blk, hb, hpm⟩)
    (dmt_local_refl hlib3 hinv3 hsl3) hbv8 hfp1c L57
  -- `m7 → m8`: the `adler` write
  obtain ⟨hinv8, _, _, hinv7⟩ := dmI_inv8 E0 C0.1 C0.2.1 C0.2.2.1 C0.2.2.2.1
  have hinv9 := dmI_inv9 h E0 C0
  obtain ⟨_, _, F3, _, _⟩ := dmI_frame h E0 C0
  have S1c := S1
  obtain ⟨hlib7, _, _, _, _, _, _, _, _, nO3', nO7, aO3', aO7, _, _, s_no7, s_ao7, _, _, _, _, _, hle37, hsl7, _⟩ := S1c
  obtain ⟨sblk7, hsb7, hsbp7⟩ : ∃ blk, m7.blocks sb = some blk ∧ blk.perm = .rw := by
    obtain ⟨b', hb', hp'⟩ := DeflateMain.dm_le_perm hle37 hsb3; exact ⟨b', hb', hp'.trans hsbp3⟩
  have hs0 : 0 ≤ soff.toInt := by
    rcases htc with ⟨_, _, blk, hp, _, _, hin, _⟩; cases hp; exact (inBounds_iff.mp hin).1
  have hs1 : soff.toInt + 112 < 2 ^ 63 := by
    obtain ⟨blk, _, _, hin, _⟩ := (Zlib.Proof.typedCell_to_structAt_zStream h htc).cell
    have := (inBounds_iff.mp hin).2
    have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
    rw [show zStreamSchema.size = 112 from rfl] at this; omega
  have hsbe' : sb ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact hsbe
  have hlib7' := LocalEffect.to_libGlobalsOk hlib7 (LocalEffect.of_roExt (os := os) hro)
    (fun b _ _ => ⟨touchesBlock_nil b, id, id⟩)
  have hsb7' : m7'.blocks sb = some sblk7 := (hro.2.1 sb (lt_nextBlock_of_some hsb7)).trans hsb7
  have hlib8 := dm_lib_mut hlib7' hm8 (by simp [hsb7']) hm0
  have hadl8 : ∃ c, readNatField? prog.tags m8 (.ptr sb soff) "z_stream_s" "adler" = some c :=
    ⟨bvA.toNat, by
      unfold readNatField?
      rw [structAt_readField?_eq hs8 rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)]
      simp [IntKind.signed]⟩
  have Sadl := dmg_step_adl h hinv7 hsbo hsb7 hsbp7 hsbe' hs0 hs1 hro hm8 hlib8 hinv8 hadl8 hsl7 s_no7 s_ao7
  -- `m8 → m9`: the status write
  have Sc := Sadl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hle78, hsl8, _⟩ := Sc
  obtain ⟨stblk8, hstb8, _, _⟩ := hinv8.owned_heap dw.stBid hstO
  have hTs := dm_st_rf h hm9 hstb8 hne
  have L89 := DeflateMain.dm_local_mut' "status" hlib8 hinv8 (hfr _ hstO).1 hm9 hinv9 hTs
    (dm_slack_st (fun f _ h => hTs f h) (fun v hv hlt => by rw [hst9] at hv; injection hv with hv; omega)
      (by obtain ⟨_, _, _, _, _, _, _, _, ⟨v, hv, _⟩, _⟩ := hinv8.1; exact ⟨v, hv⟩)
      (fun v hv _ => by rw [hst9] at hv; injection hv with hv; omega)
      (fun hv => by rw [hst9] at hv; injection hv with hv; omega) hsl8)
    (by decide) (fun w hw hw0 => ⟨w, by unfold readIntField? at hw ⊢; rw [hTs _ (by decide)]; exact hw, hw0⟩)
  have hbv9 : ∀ b, readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some b → b < 8 := by
    intro b hb
    have e1 : readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "bi_valid" =
        readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "bi_valid" := by
      unfold readNatField?; rw [F3 _ (by decide) (by decide)]
    rw [e1, hbv4] at hb; injection hb with hb; omega
  -- `m9 → m10`: `flush_pending`
  have hfpc := hfp
  obtain ⟨⟨_, _, hlib10, sp9, sb9, soff9, dw9, nO9', nO10, aO9', aO10, pd9, pd10, bv9, bv10, hargs9, hpt9, hinvA9,
    hinv10, _, _, hstf9, _, _, _, _, _, _, hbv9r, hbv10r, hbvE9, _, _, _, _, _, _, _, _, _, _⟩, _⟩ := hfpc
  injection hargs9 with e3 _; subst e3; injection hpt9 with e3 e4; subst e3 e4
  have e5 := deflateStateInv_unique_de hinv9 hinvA9; subst e5
  have hb98 := hbv9 _ hbv9r
  have hb108 : bv10 < 8 := by
    have h16 : ¬ bv9 = 16 := by omega
    have h8 : ¬ 8 ≤ bv9 := by omega
    simp only [h16, h8, ↓reduceIte] at hbvE9; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r13bv9, _⟩ :=
    hinv9.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsl10 : DeflateRestSlack prog.tags m10 dw :=
    dm_slack_ffp L89.2.2.1 (fun fld h1 h2 => hstf9 fld (by
      simp only [restSlackFields, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact absurd rfl h2)) ⟨_, r13bv9⟩ hbv10r
      hb108
  -- `m10 → m11`: `last_flush = -1`
  have hrd11I : readIntField? prog.tags m11 (.ptr dw.stBid 0) "internal_state" "last_flush" = some (-1) := by
    unfold readIntField?; rw [hrd11]; rfl
  have hinv11 := dm_inv_after_lastFlush h hinv10 hsbo hne hm11 hrd11I (by decide)
  obtain ⟨stblk10, hstb10, _, _⟩ := hinv10.owned_heap dw.stBid hstO
  have hTl := dm_lf_rf h hm11 hstb10 hne
  have L1011 := DeflateMain.dm_local_mut' "last_flush" hlib10 hinv10 (hfr _ hstO).1 hm11 hinv11 hTl
    (dm_slack_lf hinv10 hTl (dm_lf_new1 hrd11) hsl10) (by decide)
    (fun w hw hw0 => ⟨w, by unfold readIntField? at hw ⊢; rw [hTl _ (by decide)]; exact hw, hw0⟩)
  -- compose
  have hwrA3 : ∀ nO' aO', readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_out" = some nO' →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO' → aO' ≠ 0 →
      Writable m3 nO' aO' ∧ DisjointFrom nO' (fun b => b ∈ dw.ownedList ∨ b = sb) := by
    intro nO' aO' h1 h2 _
    rw [hno3] at h1; injection h1 with h1; subst h1
    rw [hao3] at h2; injection h2 with h2; subst h2
    exact ⟨hwr3, hdj⟩
  have S38 := dmg_step_trans hwrA3 S1 Sadl
  have S38c := S38
  obtain ⟨_, _, _, _, _, _, _, _, _, nOa, nO8, aOa, aO8, s_noa, s_aoa, s_no8, s_ao8, _, hnoEq8, hnoLt8, _, _, hle38,
    _⟩ := S38c
  have eNa : nOa = nO := by rw [hno3] at s_noa; exact (Option.some.inj s_noa).symm
  have eAa : aOa = aO := by rw [hao3] at s_aoa; exact (Option.some.inj s_aoa).symm
  subst eNa eAa
  have hsame : ∀ b, PtrBlock nO8 = some b → PtrBlock nOa = some b := by
    intro b hb
    by_cases h10 : aO8 = aOa
    · rw [hnoEq8 h10] at hb; exact hb
    · obtain ⟨ob, ooff, g1, g2, _⟩ := hnoLt8 (by omega)
      rw [g2] at hb; rw [g1]; exact hb
  obtain ⟨sblk8, hsb8, hsbp8⟩ : ∃ blk, m8.blocks sb = some blk ∧ blk.perm = .rw := by
    obtain ⟨b', hb', hp'⟩ := DeflateMain.dm_le_perm hle38 hsb3; exact ⟨b', hb', hp'.trans hsbp3⟩
  have S811 := dmt_step_lfl hinv8 hsbo ⟨sblk8, hsb8, hsbp8⟩
    (fun nO' h1 => by
      rw [s_no8] at h1; injection h1 with h1; subst h1
      intro b hb; exact hdj b (hsame b hb))
    (fun nO' aO' ob h1 _ _ h3 => by
      rw [s_no8] at h1; injection h1 with h1; subst h1
      have h4 := hsame ob h3
      obtain ⟨b, o, blk, hp', hb, hpm, _⟩ := hwr3
      subst hp'; simp only [PtrBlock, Option.some.injEq] at h4; subst h4
      obtain ⟨blk', hb', hp''⟩ := DeflateMain.dm_le_perm hle38 hb
      exact ⟨blk', hb', hp''.trans hpm⟩)
    L89 hbv9 hfp L1011
  exact dmg_step_trans hwrA3 S38 S811

/-- The composed step `m3 → m10` of the INIT_STATE fall-through after a leading `flush_pending`. -/
theorem dmIStepB10 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId}
    {lf : Int} {dw : DeflateWitness} {m4 m5 : Mem} {hv : BitVec IntKind.u32.bits} {m6 m7 m7' m8 m9 m10 : Mem}
    (E : DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6)
    (C : DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st)
    (hfp : FrozenFlushPendingPost prog gEnv m0 os0 m9 os [.ptr sb soff] .void m10 os)
    (h4b : ∃ p, readNatField? prog.tags m3 (.ptr st 0) "internal_state" "pending" = some p ∧ p ≠ 0 ∧
      FrozenFlushPendingPost prog gEnv m0 os0 m3 os [.ptr sb soff] .void m4 os ∧
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0) :
    DMStep prog gEnv m0 os0 m3 m10 os sb soff dw := by
  have E0 := E
  have C0 := C
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨hpre, hx, f1, f2, hmu, hlibc, hst, hno, hao, hlf, hmut, hrd, hdw, hinv, hinv3, h4, hfc, h6, hinv5, hs42,
    hpo⟩ := E
  obtain ⟨hd, hro, ⟨bvA, hs8⟩, hm8, hm9, hst9⟩ := C
  obtain ⟨p, hp, hp0, hfp1, hao4⟩ := h4b
  subst hdw
  have e54 : m5 = m4 := by
    rcases h6 with e | ⟨_, _, _, hs113⟩
    · exact e
    · rw [hs113] at hs42; cases hs42
  subst e54
  have hpre0 := hpre
  obtain ⟨hlib, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hdd, hpt, htc, hinv0, ⟨ti, hti⟩, ⟨to_, hto⟩,
    ⟨dt, hdt⟩, hown, hgz, _, hsbo, hfr, hm0, hsbe, hni, hai, hno0, hao0, hrdi, hwro, hpb⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst dw0
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨stblk, hstb, _, _⟩ := hinv.owned_heap dw.stBid hstO
  have hstc : mc.blocks dw.stBid = some stblk := (hmu.2 _).trans hstb
  have hne : dw.stBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfr dw.stBid hstO).2
  have hsbne : sb ≠ dw.stBid := fun e => hsbo (by rw [e]; exact hstO)
  have hsbnp : sb ≠ dw.pbufBid := fun e => hsbo (by rw [e]; exact hpbO)
  have hob : ∀ x, x ≠ dw.stBid → m3.blocks x = m.blocks x := fun x hxn => (hmut.2.1 x hxn).trans (hmu.2 x)
  have hS3 : m3.blocks sb = m.blocks sb := hob sb hsbne
  have hAO : aO ≠ 0 := fun h0 => hao (by rw [hao0, h0])
  have hlib3 : LibGlobalsOk prog gEnv m0 os0 m3 os := dm_lib_mut hlibc hmut (by simp [hstc]) (hfr _ hstO).1
  have hT3 : ∀ fld, fld ≠ "last_flush" → readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => (dm_lf_rf h hmut hstc hne fld hf).trans (readField?_congr_block _ (hmu.2 _))
  have hsl3 : DeflateRestSlack prog.tags m3 dw :=
    dm_slack_lf hinv hT3 (dm_lf_new hrd f1 f2) (dm_pre_slack hpre0 hinv)
  -- `bi_valid < 8` at `m3`
  have hbv8 : ∀ bv, readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv →
      bv < 8 := by
    intro bv hbv
    obtain ⟨_, _, _, _, _, _, _, _, _, r4, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _⟩ := hpos
    obtain ⟨_, _, _, _, sn, se, _, _, _, _, bvI, _, _, _, _, _, _, _, _, r7, r8, _, _, _, _, r13, _⟩ :=
      hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hlt := hx.biValid rfl hinv r7 r8 q5 q1 r4 r13
    have hrf := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl r13
    have hnat : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bvI.toNat := by
      unfold readNatField?; rw [hT3 _ (by decide), hrf]
      obtain ⟨k, rfl⟩ : ∃ k : Nat, bvI = k := ⟨bvI.toNat, by omega⟩
      simp [IntKind.signed, dm_toInt_small' k (by omega)]
    rw [hnat] at hbv; injection hbv with hbv; omega
  -- stream block facts at `m3`
  obtain ⟨sblk3, hsb3, hsbp3⟩ : ∃ blk, m3.blocks sb = some blk ∧ blk.perm = .rw := by
    rcases htc with ⟨b, o, blk, hp', hb, hperm, _⟩; cases hp'; exact ⟨blk, hS3.trans hb, hperm⟩
  have hno3 : readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_out" = some nO :=
    (readField?_congr_block _ hS3).trans hno0
  have hao3 : readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO :=
    (readNatField?_congr_block _ hS3).trans hao0
  obtain ⟨hwr3, hdj⟩ : Writable m3 nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) := by
    rcases hwro with h0 | ⟨⟨b, o, blk, rfl, hb, hpm, hin⟩, hdj⟩
    · exact absurd h0 hAO
    · have hbne : b ≠ dw.stBid := fun e => hdj b rfl (Or.inl (by rw [e]; exact hstO))
      exact ⟨⟨b, o, blk, rfl, (hob b hbne).trans hb, hpm, hin⟩, hdj⟩
  -- the first `flush_pending`
  have hfp1c := hfp1
  obtain ⟨⟨_, _, hlib4, sp4, sb4, soff4, dw4, nO3', nO4, aO3', aO4, pend, pend', bv, bv', hargs4, hpt4, hinvA,
    hinv4, _, _, hstf, _, _, hno4, hao4', _, _, hbv3, hbv4, hbvE, _, _, _, _, _, _, _, _, _, _⟩, _⟩ := hfp1
  injection hargs4 with e3 _; subst e3; injection hpt4 with e3 e4; subst e3 e4
  have e5 := deflateStateInv_unique_de hinv3 hinvA; subst e5
  have hb3 := hbv8 _ hbv3
  have hb48 : bv' < 8 := by
    have h16 : ¬ bv = 16 := by omega
    have h8 : ¬ 8 ≤ bv := by omega
    simp only [h16, h8, ↓reduceIte] at hbvE; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r13bv, _⟩ :=
    hinv3.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsl5 : DeflateRestSlack prog.tags m5 dw :=
    dm_slack_ffp hsl3 (fun fld h1 h2 => hstf fld (by
      simp only [restSlackFields, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact absurd rfl h2)) ⟨_, r13bv⟩ hbv4 hb48
  -- `m5 → m7`: the `putShortMSB` calls
  obtain ⟨L56, T56⟩ := dmt_local_psm hinv5 hsl5 hpo
  have L57 : DMLocal prog gEnv m0 os0 m5 m7 os sb soff dw ∧
      (∀ fld, fld ≠ "pending" → readField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld) := by
    rcases hd with ⟨_, rfl⟩ | ⟨_, _, _, a, b, m6', p1, p2⟩
    · exact ⟨L56, T56⟩
    · obtain ⟨L1, T1⟩ := dmt_local_psm L56.2.1 L56.2.2.1 p1
      obtain ⟨L2, T2⟩ := dmt_local_psm L1.2.1 L1.2.2.1 p2
      exact ⟨dmt_local_trans L56 (dmt_local_trans L1 L2),
        fun fld hf => (T2 fld hf).trans ((T1 fld hf).trans (T56 fld hf))⟩
  obtain ⟨L57, T57⟩ := L57
  have S1 := dmt_step_lfl hinv3 hsbo ⟨sblk3, hsb3, hsbp3⟩
    (fun nO' h1 => by rw [hno3] at h1; injection h1 with h1; subst h1; exact hdj)
    (fun nO' aO' ob h1 h2 _ h3 => by
      rw [hno3] at h1; injection h1 with h1; subst h1
      obtain ⟨b, o, blk, hp', hb, hpm, _⟩ := hwr3; subst hp'; cases h3; exact ⟨blk, hb, hpm⟩)
    (dmt_local_refl hlib3 hinv3 hsl3) hbv8 hfp1c L57
  -- `m7 → m8`: the `adler` write
  obtain ⟨hinv8, _, _, hinv7⟩ := dmI_inv8 E0 C0.1 C0.2.1 C0.2.2.1 C0.2.2.2.1
  have hinv9 := dmI_inv9 h E0 C0
  obtain ⟨_, _, F3, _, _⟩ := dmI_frame h E0 C0
  have S1c := S1
  obtain ⟨hlib7, _, _, _, _, _, _, _, _, nO3', nO7, aO3', aO7, _, _, s_no7, s_ao7, _, _, _, _, _, hle37, hsl7, _⟩ := S1c
  obtain ⟨sblk7, hsb7, hsbp7⟩ : ∃ blk, m7.blocks sb = some blk ∧ blk.perm = .rw := by
    obtain ⟨b', hb', hp'⟩ := DeflateMain.dm_le_perm hle37 hsb3; exact ⟨b', hb', hp'.trans hsbp3⟩
  have hs0 : 0 ≤ soff.toInt := by
    rcases htc with ⟨_, _, blk, hp, _, _, hin, _⟩; cases hp; exact (inBounds_iff.mp hin).1
  have hs1 : soff.toInt + 112 < 2 ^ 63 := by
    obtain ⟨blk, _, _, hin, _⟩ := (Zlib.Proof.typedCell_to_structAt_zStream h htc).cell
    have := (inBounds_iff.mp hin).2
    have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
    rw [show zStreamSchema.size = 112 from rfl] at this; omega
  have hsbe' : sb ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact hsbe
  have hlib7' := LocalEffect.to_libGlobalsOk hlib7 (LocalEffect.of_roExt (os := os) hro)
    (fun b _ _ => ⟨touchesBlock_nil b, id, id⟩)
  have hsb7' : m7'.blocks sb = some sblk7 := (hro.2.1 sb (lt_nextBlock_of_some hsb7)).trans hsb7
  have hlib8 := dm_lib_mut hlib7' hm8 (by simp [hsb7']) hm0
  have hadl8 : ∃ c, readNatField? prog.tags m8 (.ptr sb soff) "z_stream_s" "adler" = some c :=
    ⟨bvA.toNat, by
      unfold readNatField?
      rw [structAt_readField?_eq hs8 rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)]
      simp [IntKind.signed]⟩
  have Sadl := dmg_step_adl h hinv7 hsbo hsb7 hsbp7 hsbe' hs0 hs1 hro hm8 hlib8 hinv8 hadl8 hsl7 s_no7 s_ao7
  -- `m8 → m9`: the status write
  have Sc := Sadl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hle78, hsl8, _⟩ := Sc
  obtain ⟨stblk8, hstb8, _, _⟩ := hinv8.owned_heap dw.stBid hstO
  have hTs := dm_st_rf h hm9 hstb8 hne
  have L89 := DeflateMain.dm_local_mut' "status" hlib8 hinv8 (hfr _ hstO).1 hm9 hinv9 hTs
    (dm_slack_st (fun f _ h => hTs f h) (fun v hv hlt => by rw [hst9] at hv; injection hv with hv; omega)
      (by obtain ⟨_, _, _, _, _, _, _, _, ⟨v, hv, _⟩, _⟩ := hinv8.1; exact ⟨v, hv⟩)
      (fun v hv _ => by rw [hst9] at hv; injection hv with hv; omega)
      (fun hv => by rw [hst9] at hv; injection hv with hv; omega) hsl8)
    (by decide) (fun w hw hw0 => ⟨w, by unfold readIntField? at hw ⊢; rw [hTs _ (by decide)]; exact hw, hw0⟩)
  have hbv9 : ∀ b, readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some b → b < 8 := by
    intro b hb
    have e1 : readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "bi_valid" =
        readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "bi_valid" := by
      unfold readNatField?; rw [F3 _ (by decide) (by decide)]
    rw [e1, hbv4] at hb; injection hb with hb; omega
  -- `m9 → m10`: `flush_pending`
  have hfpc := hfp
  obtain ⟨⟨_, _, hlib10, sp9, sb9, soff9, dw9, nO9', nO10, aO9', aO10, pd9, pd10, bv9, bv10, hargs9, hpt9, hinvA9,
    hinv10, _, _, hstf9, _, _, _, _, _, _, hbv9r, hbv10r, hbvE9, _, _, _, _, _, _, _, _, _, _⟩, _⟩ := hfpc
  injection hargs9 with e3 _; subst e3; injection hpt9 with e3 e4; subst e3 e4
  have e5 := deflateStateInv_unique_de hinv9 hinvA9; subst e5
  have hb98 := hbv9 _ hbv9r
  have hb108 : bv10 < 8 := by
    have h16 : ¬ bv9 = 16 := by omega
    have h8 : ¬ 8 ≤ bv9 := by omega
    simp only [h16, h8, ↓reduceIte] at hbvE9; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r13bv9, _⟩ :=
    hinv9.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsl10 : DeflateRestSlack prog.tags m10 dw :=
    dm_slack_ffp L89.2.2.1 (fun fld h1 h2 => hstf9 fld (by
      simp only [restSlackFields, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact absurd rfl h2)) ⟨_, r13bv9⟩ hbv10r
      hb108
  have L1011 := dmt_local_refl hlib10 hinv10 hsl10
  -- compose
  have hwrA3 : ∀ nO' aO', readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_out" = some nO' →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO' → aO' ≠ 0 →
      Writable m3 nO' aO' ∧ DisjointFrom nO' (fun b => b ∈ dw.ownedList ∨ b = sb) := by
    intro nO' aO' h1 h2 _
    rw [hno3] at h1; injection h1 with h1; subst h1
    rw [hao3] at h2; injection h2 with h2; subst h2
    exact ⟨hwr3, hdj⟩
  have S38 := dmg_step_trans hwrA3 S1 Sadl
  have S38c := S38
  obtain ⟨_, _, _, _, _, _, _, _, _, nOa, nO8, aOa, aO8, s_noa, s_aoa, s_no8, s_ao8, _, hnoEq8, hnoLt8, _, _, hle38,
    _⟩ := S38c
  have eNa : nOa = nO := by rw [hno3] at s_noa; exact (Option.some.inj s_noa).symm
  have eAa : aOa = aO := by rw [hao3] at s_aoa; exact (Option.some.inj s_aoa).symm
  subst eNa eAa
  have hsame : ∀ b, PtrBlock nO8 = some b → PtrBlock nOa = some b := by
    intro b hb
    by_cases h10 : aO8 = aOa
    · rw [hnoEq8 h10] at hb; exact hb
    · obtain ⟨ob, ooff, g1, g2, _⟩ := hnoLt8 (by omega)
      rw [g2] at hb; rw [g1]; exact hb
  obtain ⟨sblk8, hsb8, hsbp8⟩ : ∃ blk, m8.blocks sb = some blk ∧ blk.perm = .rw := by
    obtain ⟨b', hb', hp'⟩ := DeflateMain.dm_le_perm hle38 hsb3; exact ⟨b', hb', hp'.trans hsbp3⟩
  have S811 := dmt_step_lfl hinv8 hsbo ⟨sblk8, hsb8, hsbp8⟩
    (fun nO' h1 => by
      rw [s_no8] at h1; injection h1 with h1; subst h1
      intro b hb; exact hdj b (hsame b hb))
    (fun nO' aO' ob h1 _ _ h3 => by
      rw [s_no8] at h1; injection h1 with h1; subst h1
      have h4 := hsame ob h3
      obtain ⟨b, o, blk, hp', hb, hpm, _⟩ := hwr3
      subst hp'; simp only [PtrBlock, Option.some.injEq] at h4; subst h4
      obtain ⟨blk', hb', hp''⟩ := DeflateMain.dm_le_perm hle38 hb
      exact ⟨blk', hb', hp''.trans hpm⟩)
    L89 hbv9 hfp L1011
  exact dmg_step_trans hwrA3 S38 S811

theorem dm_ffp_out0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m' : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hfp : FrozenFlushPendingPost prog gEnv m0 os0 m os [.ptr sb soff] .void m' os) {p : Nat}
    (hp : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending" = some p) (hp0 : p ≠ 0) :
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some 0 := by
  obtain ⟨⟨_, _, _, sp, sb4, soff4, dw4, nO, nO', aO, aO', pd, pd', bv, bv', hargs, hpt, hinvA, _, _, _, _, _, _, _,
    hao', _, hpd', _, _, _, _, hlenA, hlenB, _⟩, _⟩ := hfp
  injection hargs with e3 _; subst e3; injection hpt with e3 e4; subst e3 e4
  have e5 := deflateStateInv_unique_de hinv hinvA; subst e5
  rw [hpd'] at hp; injection hp with hp; subst hp
  rw [hao']
  generalize (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0) = k at hlenA hlenB
  congr 1; omega

/-- Named hypothesis (narrowed `DMInitExitsB.retB`): the emit tuple and the flush measure decrease strictly from
`m3` to `m11` (the status moves from `INIT_STATE` to `BUSY_STATE`; the other components are untouched). -/
def DMInitRetBMeas (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10 m11 p,
    DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6 →
    DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st →
    FrozenFlushPendingPost prog gEnv m0 os0 m9 os [.ptr sb soff] .void m10 os →
    readNatField? prog.tags m10 (.ptr st 0) "internal_state" "pending" = some p → p ≠ 0 →
    MemMutRange m10 m11 st 76 80 →
    readField? prog.tags m11 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
    (∃ p, readNatField? prog.tags m3 (.ptr st 0) "internal_state" "pending" = some p ∧ p ≠ 0 ∧
      FrozenFlushPendingPost prog gEnv m0 os0 m3 os [.ptr sb soff] .void m4 os ∧
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0) →
    ∀ aI aI', readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      readNatField? prog.tags m11 (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
      0 ≤ flush.toInt → flush.toInt ≤ 5 →
      Tuple5Lt (deflateEmitTuple prog.tags m11 dw aI' flush.toInt) (deflateEmitTuple prog.tags m3 dw aI flush.toInt) ∧
      Tuple5Lt (deflateFlushMeasure prog.tags m11 dw aI' flush.toInt)
        (deflateFlushMeasure prog.tags m3 dw aI flush.toInt)

theorem dmInitRetB_flds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
  ∀ m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10 m11 p,
    DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6 →
    DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st →
    FrozenFlushPendingPost prog gEnv m0 os0 m9 os [.ptr sb soff] .void m10 os →
    readNatField? prog.tags m10 (.ptr st 0) "internal_state" "pending" = some p → p ≠ 0 →
    MemMutRange m10 m11 st 76 80 →
    readField? prog.tags m11 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
    (∃ p, readNatField? prog.tags m3 (.ptr st 0) "internal_state" "pending" = some p ∧ p ≠ 0 ∧
      FrozenFlushPendingPost prog gEnv m0 os0 m3 os [.ptr sb soff] .void m4 os ∧
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0) →
    readIntField? prog.tags m11 (.ptr dw.stBid 0) "internal_state" "status" = some 113 ∧
      ∀ fld ∈ (["sym_next", "block_start", "strstart"] : List String),
        readField? prog.tags m11 (.ptr dw.stBid 0) "internal_state" fld =
          readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld := by
  intro m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10 m11 p E C hfp hpd10 hp0 hm11 hrd11 h4b
  have S := dmIStepB11 h E C hfp hm11 hrd11 h4b
  have hinv9 := dmI_inv9 h E C
  obtain ⟨_, _, F3, _, _⟩ := dmI_frame h E C
  obtain ⟨_, _, hne, _⟩ := dmI_inv8 E C.1 C.2.1 C.2.2.1 C.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hdw, _, hinv3, _, _, h6, _, hs42, _⟩ := E
  obtain ⟨_, _, _, _, _, hst9⟩ := C
  obtain ⟨_, _, _, hfp1, _⟩ := h4b
  subst hdw
  have e54 : m5 = m4 := by
    rcases h6 with e | ⟨_, _, _, hs113⟩
    · exact e
    · rw [hs113] at hs42; cases hs42
  subst e54
  obtain ⟨⟨_, _, _, sp4, sb4, soff4, dw4, _, _, _, _, _, _, _, _, hargs4, hpt4, hinvA, _, _, _, hstf1, _⟩, _⟩ := hfp1
  injection hargs4 with e3 _; subst e3; injection hpt4 with e3 e4; subst e3 e4
  have e5 := deflateStateInv_unique_de hinv3 hinvA; subst e5
  obtain ⟨⟨_, _, _, sp9, sb9, soff9, dw9, _, _, _, _, _, _, _, _, hargs9, hpt9, hinvA9, hinv10, _, _, hstf2, _⟩, _⟩ :=
    hfp
  injection hargs9 with e3 _; subst e3; injection hpt9 with e3 e4; subst e3 e4
  have e5 := deflateStateInv_unique_de hinv9 hinvA9; subst e5
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨stblk10, hstb10, _, _⟩ := hinv10.owned_heap dw.stBid hstO
  have hTl := dm_lf_rf h hm11 hstb10 hne
  have hT : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) → fld ≠ "status" →
      fld ≠ "last_flush" → readField? prog.tags m11 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld := fun fld g1 g2 g3 =>
    (hTl fld g3).trans ((hstf2 fld g1).trans ((F3 fld (fun e => g1 (by simp [e])) g2).trans (hstf1 fld g1)))
  have hTN : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) → fld ≠ "status" →
      fld ≠ "last_flush" → readNatField? prog.tags m11 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld := fun fld g1 g2 g3 => by
    unfold readNatField?; rw [hT fld g1 g2 g3]
  have hTI : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) → fld ≠ "status" →
      fld ≠ "last_flush" → readIntField? prog.tags m11 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld := fun fld g1 g2 g3 => by
    unfold readIntField?; rw [hT fld g1 g2 g3]
  have hst11 : readIntField? prog.tags m11 (.ptr dw.stBid 0) "internal_state" "status" = some 113 := by
    have := hst9; unfold readIntField? at this ⊢; rw [hTl _ (by decide), hstf2 _ (by decide)]; exact this
  refine ⟨hst11, fun fld hf => hT fld ?_ ?_ ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf <;> rcases hf with rfl | rfl | rfl <;> decide

theorem dmInitRetB_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (hM : DMInitRetBMeas prog gEnv m0 os0) :
    ∀ m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10 m11 p,
    DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6 →
    DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st →
    FrozenFlushPendingPost prog gEnv m0 os0 m9 os [.ptr sb soff] .void m10 os →
    readNatField? prog.tags m10 (.ptr st 0) "internal_state" "pending" = some p → p ≠ 0 →
    MemMutRange m10 m11 st 76 80 →
    readField? prog.tags m11 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
    (∃ p, readNatField? prog.tags m3 (.ptr st 0) "internal_state" "pending" = some p ∧ p ≠ 0 ∧
      FrozenFlushPendingPost prog gEnv m0 os0 m3 os [.ptr sb soff] .void m4 os ∧
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0) →
    (dmIK prog gEnv m0 os0 m3 os sb soff flush st lf dw).onReturn (.int .i32 0) m11 os := by
  intro m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10 m11 p E C hfp hpd10 hp0 hm11 hrd11 h4b
  have hMe := hM m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10 m11 p E C hfp hpd10 hp0 hm11 hrd11 h4b
  have hFl := dmInitRetB_flds h m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10 m11 p E C hfp hpd10 hp0
    hm11 hrd11 h4b
  have S := dmIStepB11 h E C hfp hm11 hrd11 h4b
  have hinv9 := dmI_inv9 h E C
  obtain ⟨hpre, _, f0, f5, hmu, hlibc, _, _, hao, _, hmut, hrd, hdw, hinv, hinv3, _⟩ := E
  obtain ⟨p3, hp3, hp30, _⟩ := h4b
  subst hdw
  have hpre0 := hpre
  obtain ⟨hlib, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hdd, hpt, htc, hinv0, _, _, _, _, _, _, hsbo,
    hfr, _, _, hni, hai, hno0, hao0, hrdi, hwro, hpb⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst dw0
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨stblk, hstb, _, _⟩ := hinv.owned_heap dw.stBid hstO
  have hstc : mc.blocks dw.stBid = some stblk := (hmu.2 _).trans hstb
  have hne : dw.stBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfr dw.stBid hstO).2
  have hsbne : sb ≠ dw.stBid := fun e => hsbo (by rw [e]; exact hstO)
  have hob : ∀ x, x ≠ dw.stBid → m3.blocks x = m.blocks x := fun x hxn => (hmut.2.1 x hxn).trans (hmu.2 x)
  have hS3 := hob sb hsbne
  have hlib3 : LibGlobalsOk prog gEnv m0 os0 m3 os := dm_lib_mut hlibc hmut (by simp [hstc]) (hfr _ hstO).1
  have hT3 : ∀ fld, fld ≠ "last_flush" → readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => (dm_lf_rf h hmut hstc hne fld hf).trans (readField?_congr_block _ (hmu.2 _))
  have hsl3 : DeflateRestSlack prog.tags m3 dw :=
    dm_slack_lf hinv hT3 (dm_lf_new hrd f0 f5) (dm_pre_slack hpre0 hinv)
  have hpre3 := dm_pre_congr hpre0 hinv hinv3
    (fun x hx => hob x (fun e => hx (by rw [e]; exact hstO))) hlib3 (hT3 _ (by decide))
    (by unfold readIntField?; rw [hT3 _ (by decide)]) (by unfold readNatField?; rw [hT3 _ (by decide)]) hsl3
  have hpoR : FrozenDeflatePostC prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 (-2)) m3 os :=
    (frozenDeflatePost_noop' hpre3 (by decide) (MemBlocksUnchanged.refl m3) hlib3).toC
  have hno3 : readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_out" = some nO :=
    (readField?_congr_block _ hS3).trans hno0
  have hao3 : readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO :=
    (readNatField?_congr_block _ hS3).trans hao0
  have hni3 : readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_in" = some nI :=
    (readField?_congr_block _ hS3).trans hni
  have hai3 : readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI :=
    (readNatField?_congr_block _ hS3).trans hai
  have hAO : aO ≠ 0 := fun h0 => hao (by rw [hao0, h0])
  obtain ⟨hwr3, hdj⟩ : Writable m3 nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) := by
    rcases hwro with h0 | ⟨⟨b, o, blk, rfl, hb, hp, hin⟩, hdj⟩
    · exact absurd h0 hAO
    · have hbne : b ≠ dw.stBid := fun e => hdj b rfl (Or.inl (by rw [e]; exact hstO))
      exact ⟨⟨b, o, blk, rfl, (hob b hbne).trans hb, hp, hin⟩, hdj⟩
  have hlf3 : ∀ dw', DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw' →
      readIntField? prog.tags m3 (.ptr dw'.stBid 0) "internal_state" "last_flush" = some flush.toInt :=
    fun dw' hi => by
      have e := deflateStateInv_unique_de hinv3 hi; subst e; unfold readIntField?; rw [hrd]; simp
  -- `avail_out = 0` at `m11`
  have hao10 := dm_ffp_out0 hinv9 hfp hpd10 hp0
  have hao11 : readNatField? prog.tags m11 (.ptr sb soff) "z_stream_s" "avail_out" = some 0 :=
    (readNatField?_congr_block _ (hm11.2.1 sb hsbne)).trans hao10
  refine ⟨⟨dmt_compose 0 hpoR hinv3 (fun nO' aO' h1 h2 => ?_) (fun nI' aI' nO' aO' h1 h2 h3 h4 => ?_) S ?_, DeflateXCL0.toL f0 hlf3 ?_⟩, ?_,
    S.errno⟩
  · rw [hno3] at h1; injection h1 with h1; subst h1
    rw [hao3] at h2; injection h2 with h2; subst h2
    exact ⟨hAO, hwr3, hdj⟩
  · rw [hni3] at h1; injection h1 with h1; subst h1
    rw [hai3] at h2; injection h2 with h2; subst h2
    rw [hno3] at h3; injection h3 with h3; subst h3
    rw [hao3] at h4; injection h4 with h4; subst h4
    rcases hrdi with h0 | ⟨hr, hdjI⟩
    · exact Or.inl h0
    · exact Or.inr ⟨readable_congr_dr (fun b hb => hob b (fun e => hdjI b hb (Or.inl (by rw [e]; exact hstO)))) hr,
        hdjI, hpb.1⟩
  · intro aI0 aI' aO0 aO' wrap0 hd0 s_ai s_ao t_ai t_ao _ _
    rw [hao11] at t_ao; injection t_ao with t_ao; subst t_ao
    rw [hao3] at s_ao; injection s_ao with s_ao; subst s_ao
    refine ⟨fun h0 => absurd h0 hAO, fun _ _ _ _ _ _ => Or.inr (by omega), fun _ f0' f5' _ => ⟨fun h => by omega,
      fun _ _ => (hMe aI0 aI' s_ai t_ai f0' f5').1⟩, fun _ _ _ _ _ heq _ => by omega⟩
  · refine ⟨fun sb' soff' fl r aI' aO' ha _ _ _ _ _ h2 h3 => ?_,
      fun sb' soff' dw' fl aI0 aI' aO0 aO' ha hi _ f0' f5' h1 h2 _ _ _ _ => ?_,
      fun sb' soff' fl dw' aO0 ha hi _ _ _ _ _ hpd _ _ => ?_,
      fun sb' soff' fl r dw' aO' p' ha _ _ _ h1 h2 _ => ?_⟩
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      rw [hao11] at h2; injection h2 with e; exact absurd e.symm h3
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv3 hi; subst e
      exact (hMe aI0 aI' h1 h2 f0' f5').2
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv3 hi; subst e
      rw [hp3] at hpd; injection hpd with hpd; exact absurd hpd hp30
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      rw [hao11] at h1; injection h1 with e; exact absurd e.symm h2

  · refine ⟨fun sb' soff' fl r dw' aO' ha _ _ _ h1 h2 => ?_, fun _ sb' soff' fl r dw' ha _ _ _ hi => ?_,
      fun hs r _ _ sb' soff' fl dw' sn ha hi g1 g2 => ?_⟩
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      rw [hao11] at h1; injection h1 with e; exact absurd e.symm h2
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv3 hi; subst e
      rw [hFl.1]; simp
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv3 hi; subst e
      have eN : ∀ f ∈ (["sym_next", "strstart"] : List String),
          readNatField? prog.tags m11 (.ptr dw.stBid 0) "internal_state" f =
            readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" f := fun f hf => by
        unfold readNatField?; rw [hFl.2 f (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)]
      have eB : readIntField? prog.tags m11 (.ptr dw.stBid 0) "internal_state" "block_start" =
          readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "block_start" := by
        unfold readIntField?; rw [hFl.2 "block_start" (by decide)]
      rw [eN _ (by decide)] at g1
      obtain ⟨bs, ss, b1, b2, b3⟩ := hs sb soff flush dw sn rfl hinv3 g1 g2
      exact ⟨bs, ss, eB.trans b1, (eN _ (by decide)).trans b2, b3⟩
theorem dmInitRetBMeas_proved {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DMInitRetBMeas prog gEnv m0 os0 := by
  intro m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10 m11 p E C hfp hpd10 hp0 hm11 hrd11 h4b aI aI'
    h1 h2 _ _
  have S := dmIStepB11 h E C hfp hm11 hrd11 h4b
  have hinv9 := dmI_inv9 h E C
  obtain ⟨_, _, F3, _, _⟩ := dmI_frame h E C
  obtain ⟨_, _, hne, _⟩ := dmI_inv8 E C.1 C.2.1 C.2.2.1 C.2.2.2.1
  have eI : aI' = aI := by
    have := S.2.2.2.2.2.1
    unfold readNatField? at h1 h2; rw [this, h1] at h2; injection h2 with h2; exact h2.symm
  subst eI
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hdw, _, hinv3, _, _, h6, _, hs42, _⟩ := E
  obtain ⟨_, _, _, _, _, hst9⟩ := C
  obtain ⟨_, _, _, hfp1, _⟩ := h4b
  subst hdw
  have e54 : m5 = m4 := by
    rcases h6 with e | ⟨_, _, _, hs113⟩
    · exact e
    · rw [hs113] at hs42; cases hs42
  subst e54
  obtain ⟨⟨_, _, _, sp4, sb4, soff4, dw4, _, _, _, _, _, _, _, _, hargs4, hpt4, hinvA, _, _, _, hstf1, _⟩, _⟩ := hfp1
  injection hargs4 with e3 _; subst e3; injection hpt4 with e3 e4; subst e3 e4
  have e5 := deflateStateInv_unique_de hinv3 hinvA; subst e5
  obtain ⟨⟨_, _, _, sp9, sb9, soff9, dw9, _, _, _, _, _, _, _, _, hargs9, hpt9, hinvA9, hinv10, _, _, hstf2, _⟩, _⟩ :=
    hfp
  injection hargs9 with e3 _; subst e3; injection hpt9 with e3 e4; subst e3 e4
  have e5 := deflateStateInv_unique_de hinv9 hinvA9; subst e5
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨stblk10, hstb10, _, _⟩ := hinv10.owned_heap dw.stBid hstO
  have hTl := dm_lf_rf h hm11 hstb10 hne
  have hT : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) → fld ≠ "status" →
      fld ≠ "last_flush" → readField? prog.tags m11 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld := fun fld g1 g2 g3 =>
    (hTl fld g3).trans ((hstf2 fld g1).trans ((F3 fld (fun e => g1 (by simp [e])) g2).trans (hstf1 fld g1)))
  have hTN : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) → fld ≠ "status" →
      fld ≠ "last_flush" → readNatField? prog.tags m11 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld := fun fld g1 g2 g3 => by
    unfold readNatField?; rw [hT fld g1 g2 g3]
  have hTI : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) → fld ≠ "status" →
      fld ≠ "last_flush" → readIntField? prog.tags m11 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld := fun fld g1 g2 g3 => by
    unfold readIntField?; rw [hT fld g1 g2 g3]
  have hst11 : readIntField? prog.tags m11 (.ptr dw.stBid 0) "internal_state" "status" = some 113 := by
    have := hst9; unfold readIntField? at this ⊢; rw [hTl _ (by decide), hstf2 _ (by decide)]; exact this
  have hs3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "status" = some 42 := by
    have := hs42; unfold readIntField? at this ⊢; rw [← hstf1 _ (by decide)]; exact this
  refine ⟨dm_t5_lt3 _ _ ?_ ?_ ?_, dm_t5_lt3 _ _ ?_ ?_ ?_⟩ <;> (try unfold deflateFlushMeasure) <;> unfold deflateEmitTuple <;>
    simp only [hTN "lookahead" (by decide) (by decide) (by decide),
      hTN "match_available" (by decide) (by decide) (by decide),
      hTI "level" (by decide) (by decide) (by decide),
      hTN "strstart" (by decide) (by decide) (by decide),
      hTI "block_start" (by decide) (by decide) (by decide),
      hTN "sym_next" (by decide) (by decide) (by decide),
      hTI "wrap" (by decide) (by decide) (by decide), hst11, hs3, Option.getD_some] <;>
    simp [deflatePhaseRank]

end Zlib.Proof
