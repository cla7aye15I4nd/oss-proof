import Zlib.Proof.Deflate.Main.Init.Psm
import Zlib.Proof.Deflate.Main.RankErr
import Zlib.Proof.Deflate.Main.LeadThen

/-!
# `deflate()` — `PutShortMSBPre2` for the zlib header (`Zlib.Proof.DeflateMainPsmPre`): `DMPsmPre` is proved.

`pending = 0` at the INIT_STATE entry (nothing pending, or `flush_pending` drained it since `avail_out ≠ 0`);
`pending_out = pending_buf` then follows from the invariant (`pending = 0 → pOutOff = 0`), so correction 13
(`DMExtra.pendOut`) is redundant; `bi_valid < 8` from `DMExtra.biValid`; room: `pending_buf_size = 4·lit_bufsize`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

theorem dm_st_rf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {mc m3 : Mem} {os : OSState} {st : BlockId} {stblk : Block}
    (hmut : MemMutRange mc m3 st 8 12) (hstc : mc.blocks st = some stblk) (hne : st ≠ os.errnoBlk) :
    ∀ fld, fld ≠ "status" → readField? prog.tags m3 (.ptr st 0) "internal_state" fld =
      readField? prog.tags mc (.ptr st 0) "internal_state" fld := by
  have hok := internalStateLayoutOK_of_init h
  have hcomp := internalStateSchemaComplete_of_init h
  intro fld hfld
  unfold readField?
  cases hfl : fieldLayout? prog.tags (.structTy "internal_state") fld with
  | none => rfl
  | some p =>
    obtain ⟨foff, fty⟩ := p
    simp only [bind, Option.bind]
    obtain ⟨fd, hmem, hname, hoff, hty⟩ := hcomp fld foff fty hfl
    have hlf_mem := (StructSchema.field?_mem (fld := "status") (s := internalStateSchema)
      (fd := ⟨"status", 8, .int .i32, 4, 4⟩) (by deflate_schema_field_tac)).1
    have hdisj := hok.pairwise_disjoint hmem hlf_mem (by rw [hname]; exact hfld)
    have hsz := (hok.fieldSizesAligns fd hmem).1
    have hlt := (hok.fieldMeta hmem).2.1
    have hsize : internalStateSchema.size = 5968 := rfl
    subst hoff hty
    refine GzlibCore.readVal_eq_of_memMutRange hmut hstc hne (d7_off_nonneg _ (by omega)) ?_
    rw [d7_off _ (by omega), hsz]
    dsimp only at hdisj
    omega

theorem dmPsmPre_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DMPsmPre prog gEnv m0 os0 := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 m4 h4 hfc
    m5 h6 hinv5 hs42 hv
  subst hdw
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨hlib, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, hinv0, _, _, _, _, _, _, _, hsbo, hfr, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst hdw0
  have hstO : dw0.stBid ∈ dw0.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨stblk, hstb, _, _⟩ := hinv.owned_heap dw0.stBid hstO
  have hstc : mc.blocks dw0.stBid = some stblk := (hmu.2 _).trans hstb
  have hne : dw0.stBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfr dw0.stBid hstO).2
  have hle3 := LocalEffect.of_memMutRange (os := os) hmut (by simp [hstc])
  have hlib3 := LocalEffect.to_libGlobalsOk hlibc hle3 (fun b hb _ => ⟨fun ht => (by
      rcases ht with ⟨r, hr, h1⟩
      simp only [List.mem_singleton] at hr; subst hr; dsimp only at h1; subst h1
      rw [Option.isNone_iff_eq_none.mp (hfr dw0.stBid hstO).1] at hb; simp at hb),
    id, id⟩)
  have hbv8 : ∀ bv, readNatField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "bi_valid" = some bv →
      bv < 8 := by
    intro bv hbv
    obtain ⟨_, _, _, _, _, _, _, _, _, r4, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _⟩ := hpos
    obtain ⟨_, _, _, _, sn, se, _, _, _, _, bvI, _, _, _, _, _, _, _, _, r7, r8, _, _, _, _, r13, _⟩ :=
      hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hlt := hx.biValid rfl hinv r7 r8 q5 q1 r4 r13
    have heq : readField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "bi_valid" =
        readField? prog.tags m (.ptr dw0.stBid 0) "internal_state" "bi_valid" :=
      (dm_lf_rf h hmut hstc hne _ (by decide)).trans (readField?_congr_block _ (hmu.2 _))
    have hrf := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl r13
    have hnat : readNatField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "bi_valid" = some bvI.toNat := by
      unfold readNatField?; rw [heq, hrf]
      obtain ⟨k, rfl⟩ : ∃ k : Nat, bvI = k := ⟨bvI.toNat, by omega⟩
      simp [IntKind.signed, dm_toInt_small' k (by omega)]
    rw [hnat] at hbv; injection hbv with hbv; omega
  -- facts at `m4`
  have key4 : LibGlobalsOk prog gEnv m0 os0 m4 os ∧
      readNatField? prog.tags m4 (.ptr dw0.stBid 0) "internal_state" "pending" = some 0 ∧
      ∃ b, readNatField? prog.tags m4 (.ptr dw0.stBid 0) "internal_state" "bi_valid" = some b ∧ b < 8 := by
    rcases h4 with ⟨rfl, hp0, _⟩ | ⟨p, _, _, hfpp, hao4⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, bvI, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r13, _, _, _, _, _, _,
        _, k7, k8, _⟩ := hinv3.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hrf := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl r13
      have hnat : readNatField? prog.tags m4 (.ptr dw0.stBid 0) "internal_state" "bi_valid" = some bvI.toNat := by
        unfold readNatField?; rw [hrf]
        obtain ⟨k, rfl⟩ : ∃ k : Nat, bvI = k := ⟨bvI.toNat, by omega⟩
        simp [IntKind.signed, dm_toInt_small' k (by omega)]
      exact ⟨hlib3, hp0, _, hnat, hbv8 _ hnat⟩
    · obtain ⟨⟨_, _, hlib4, sp4, sb4, soff4, dw4, nO3, nO4, aO3, aO4, pend, pend', bv, bv', hargs4, hpt4, hinvA, _,
        _, _, _, _, hao3, _, hao4', hpd3, hpd4, hbv3, hbv4, hbvE, _, hlenA, hlenB, _⟩, _⟩ := hfpp
      injection hargs4 with e3 _; subst e3; injection hpt4 with e3 e4; subst e3 e4
      have e5 := deflateStateInv_unique_de hinv3 hinvA; subst e5
      have hA4 : aO4 ≠ 0 := fun h0 => hao4 (by rw [hao4', h0])
      have hb3 := hbv8 _ hbv3
      refine ⟨hlib4, by rw [hpd4]; congr 1; omega, bv', hbv4, ?_⟩
      have h16 : ¬ bv = 16 := by omega
      have h8 : ¬ 8 ≤ bv := by omega
      simp only [h16, h8, ↓reduceIte] at hbvE; omega
  obtain ⟨hlib4, hpd4, b4, hbv4, hb48⟩ := key4
  -- transport to `m5`
  have hinv4 := dm4St_inv h4 hinv3
  obtain ⟨st4blk, hst4, _, _⟩ := hinv4.owned_heap dw0.stBid hstO
  have key5 : LibGlobalsOk prog gEnv m0 os0 m5 os ∧
      readNatField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" "pending" = some 0 ∧
      readNatField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" "bi_valid" = some b4 := by
    rcases h6 with rfl | ⟨_, _, hm56, _⟩
    · exact ⟨hlib4, hpd4, hbv4⟩
    · have hT := dm_st_rf h hm56 hst4 hne
      have hle5 := LocalEffect.of_memMutRange (os := os) hm56 (by simp [hst4])
      refine ⟨LocalEffect.to_libGlobalsOk hlib4 hle5 (fun b hb _ => ⟨fun ht => (by
          rcases ht with ⟨r, hr, h1⟩
          simp only [List.mem_singleton] at hr; subst hr; dsimp only at h1; subst h1
          rw [Option.isNone_iff_eq_none.mp (hfr dw0.stBid hstO).1] at hb; simp at hb), id, id⟩), ?_, ?_⟩
      · unfold readNatField? at hpd4 ⊢; rw [hT _ (by decide)]; exact hpd4
      · unfold readNatField? at hbv4 ⊢; rw [hT _ (by decide)]; exact hbv4
  obtain ⟨hlib5, hpd5, hbv5⟩ := key5
  obtain ⟨lb, pbs, pOut, pd, _, _, _, _, _, _, _, _, _, r1, r2, _, r4, r5, _, _, _, _, _, _, _, _, _, k1, _, k3, _,
    _, _, _, _, k9, _⟩ := hinv5.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have epd : pd = 0 := by rw [hpd5] at r5; exact (Option.some.inj r5).symm
  have epo : pOut = 0 := k9 epd
  subst epd epo
  exact ⟨⟨hlib5, .ptr dw0.stBid 0, hv, .ptr sb soff, sb, soff, dw0, 0, pbs, b4, rfl, rfl, rfl, hinv5, hsbo,
    by simpa using r4, hpd5, r2, by omega, hbv5, hb48, Or.inr ⟨lb, r1, by omega⟩⟩, hpd5⟩

end Zlib.Proof
