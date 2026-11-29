import Zlib.Proof.DeflateMainInitRet
import Zlib.Proof.DeflateMainTrlStep
import Zlib.Proof.DeflateMainTrlLocal
import Zlib.Proof.DeflateMainGzStepA

/-!
# `deflate()` — INIT_STATE exits when the leading block flushed (`Zlib.Proof.DeflateMainInitB`)

The memory chain `m3 →(flush_pending) m4 = m5 →(putShortMSB …) m7 →(adler) m8 →(status) m9 →(flush_pending) m10`
is composed with the second agent's `DMStep` toolkit (`dmt_step_lfl`, `dmg_step_adl`, `dmg_step_trans`,
`dmt_compose`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof.DeflateMainTrl Zlib.Proof.DeflateMainGz

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- The composed step `m3 → m10` of the INIT_STATE path after a leading `flush_pending`. -/
theorem dmIStepB {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId}
    {lf : Int} {dw : DeflateWitness} {m4 m5 : Mem} {hv : BitVec IntKind.u32.bits} {m6 m7 m7' m8 m9 m10 : Mem}
    (E : DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6)
    (C : DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st)
    (hfp : FrozenFlushPendingPost prog gEnv m0 os0 m9 os [.ptr sb soff] .void m10 os)
    (h4b : ∃ p, readNatField? prog.tags m3 (.ptr st 0) "internal_state" "pending" = some p ∧ p ≠ 0 ∧
      FrozenFlushPendingPost prog gEnv m0 os0 m3 os [.ptr sb soff] .void m4 os ∧
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0) :
    DMStep prog gEnv m0 os0 m3 m10 os sb soff dw := by
  have hok_d := internalStateLayoutOK_of_init h
  have tc7 := dmITc_of h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E C.1
  obtain ⟨_, hsbo', hne', hinv7⟩ := dmI_inv8 E C.1 C.2.1 C.2.2.1 C.2.2.2.1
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
    ⟨dt, hdt⟩, hown, hgz, _, _, hsbo, hfr, hm0, hsbe, hni, hai, hno0, hao0, hrdi, hwro, hpb⟩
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
    dm_slack_of_ne "last_flush" hT3 (by simp [restSlackFields]) (dm_pre_slack hpre0 hinv)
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
  have hwrA3 : ∀ nO' aO', readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_out" = some nO' →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO' → aO' ≠ 0 →
      Writable m3 nO' aO' ∧ DisjointFrom nO' (fun b => b ∈ dw.ownedList ∨ b = sb) := by
    intro nO' aO' h1 h2 _
    rw [hno3] at h1; injection h1 with h1; subst h1
    rw [hao3] at h2; injection h2 with h2; subst h2
    exact ⟨hwr3, hdj⟩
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
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact absurd rfl h2)) ⟨_, r13bv⟩ hbv4 hb48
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
  have hbv7 : ∀ b, readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some b → b < 8 := by
    intro b hb
    have : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "bi_valid" =
        readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "bi_valid" := by
      unfold readNatField?; rw [T57 _ (by decide)]
    rw [this, hbv4] at hb; injection hb with hb; omega
  have S1 := dmt_step_lfl hinv3 hsbo ⟨sblk3, hsb3, hsbp3⟩
    (fun nO' h1 => by rw [hno3] at h1; injection h1 with h1; subst h1; exact hdj)
    (fun nO' aO' ob h1 h2 _ h3 => by
      rw [hno3] at h1; injection h1 with h1; subst h1
      obtain ⟨b, o, blk, hp', hb, hpm, _⟩ := hwr3; subst hp'; cases h3; exact ⟨blk, hb, hpm⟩)
    (dmt_local_refl hlib3 hinv3 hsl3) hbv8 hfp1c L57
  done

end Zlib.Proof
