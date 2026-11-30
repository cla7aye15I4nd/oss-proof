import Zlib.Proof.Deflate.Main.Trl.W

/-!
# `deflate()` trailer — `DMTrlWrite` from the gzip-branch and the rest hypotheses (`Zlib.Proof.DeflateMainTrlW2`)

Room for the trailer: `pending = 0` at the trailer entry with `Z_FINISH` (Z1, `dmtPend0`) and
`pending_buf_size = 4 · lit_bufsize` (invariant), so the two `putShortMSB` calls fit (`dmPsmPre_step`).
-/

namespace Zlib.Proof.DeflateMainTrl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- Named hypothesis: the gzip trailer branch (`wrap == 2`: 8 `put_byte`s of `adler` / `total_in`). -/
def DMTrlGz8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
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
    ∀ mm, DMTrlPreC prog gEnv m0 os0 m3 mm os sb soff flush dw lf → flush.toInt = 4 →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "wrap" = some 2 →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
        normal := fun s' => ∃ m7, DMTrlEmit prog gEnv m0 os0 mm m7 os sb soff dw 2 ∧
          s' = dmS sb soff flush st lf m7 os }
      (dmS sb soff flush st lf mm os) dmtThenW

/-- Named hypothesis: `flush_pending(strm); if (s->wrap > 0) s->wrap = -s->wrap; return s->pending != 0 ? … ;`
after the trailer bytes. -/
def DMTrlRest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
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
    ∀ mm, DMTrlPreC prog gEnv m0 os0 m3 mm os sb soff flush dw lf → flush.toInt = 4 →
    ∀ w, readIntField? prog.tags mm (.ptr st 0) "internal_state" "wrap" = some w → 0 < w →
    ∀ m7, DMTrlEmit prog gEnv m0 os0 mm m7 os sb soff dw w →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf)
      (dmS sb soff flush st lf m7 os) (dmTrlStmts.drop 3)

theorem dmTrlWrite_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (h8 : DMTrlGz8 h userExt B) (hr : DMTrlRest h userExt B) :
    DMTrlWrite h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm hd hf4
    w hwm hwp
  have h8' := h8 m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm
    hd hf4
  have hr' := hr m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm
    hd hf4 w hwm hwp
  subst hdw
  have hok_d := internalStateLayoutOK_of_init h
  have hok_s := zStreamLayoutOK_of_init h
  -- `sb ∉ ownedList`
  have hsbo : sb ∉ dw.ownedList := by
    obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
    injection hargs with e1 _
    rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, hinv0, _, _, _, _, _, _, _, hsbo, _⟩
    · subst hbad; cases e1
    subst hpt; injection e1 with e1 e2; subst e1 e2
    have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst hdw0
    exact hsbo
  have hlibm : LibGlobalsOk prog gEnv m0 os0 mm os := hd.1.1.1.1.2.1
  have hinvm := hd.1.1.2.2.1
  have hxm := hd.1.1.2.2.2.1
  have hpdm : readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "pending" = some 0 := hd.2.2.1 hf4
  -- `bi_valid < 8` at `mm`
  obtain ⟨_, _, _, _, _, _, _, _, _, r4, _⟩ := hinvm.1.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩ := hinvm.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _⟩ := hpos
  obtain ⟨_, _, _, _, sn, se, _, _, _, _, bvI, _, _, _, _, _, _, _, _, r7, r8, _, _, _, _, r13, _⟩ :=
    hinvm.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlt := hxm.biValid rfl hinvm r7 r8 q5 q1 r4 r13
  have hrf := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl r13
  have hbvN : readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bvI.toNat := by
    unfold readNatField?; rw [hrf]
    obtain ⟨k, rfl⟩ : ∃ k : Nat, bvI = k := ⟨bvI.toNat, by omega⟩
    simp [IntKind.signed, dm_toInt_small' k (by omega)]
  have hb8 : bvI.toNat < 8 := by omega
  obtain ⟨lb, pbs, pOut, pd, _, _, _, _, _, _, _, _, _, r1, r2, _, r4', r5, _, _, _, _, _, _, _, _, _, k1, _, k3, _,
    _, _, _, _, k9, _⟩ := hinvm.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have epd : pd = 0 := by rw [hpdm] at r5; exact (Option.some.inj r5).symm
  have epo : pOut = 0 := k9 epd
  subst epd epo
  have hpre1 : ∀ v, PutShortMSBPre prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .u32 v] := fun v =>
    ⟨hlibm, .ptr dw.stBid 0, v, .ptr sb soff, sb, soff, dw, 0, pbs, bvI.toNat, rfl, rfl, rfl, hinvm, hsbo,
      by simpa using r4', hpdm, r2, by omega, hbvN, hb8, Or.inr ⟨lb, r1, by omega⟩⟩
  obtain ⟨ad, had⟩ := hinvm.1.2.2.2.2.2.2.1
  have hstrm := dm_inv_strm hinvm
  have hmid : ∀ v m6', FrozenPutShortMSBPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .u32 v] .void m6' os →
      (∀ v', PutShortMSBPre prog gEnv m0 os0 m6' os [.ptr dw.stBid 0, .int .u32 v']) ∧
      readNatField? prog.tags m6' (.ptr sb soff) "z_stream_s" "adler" = some ad := by
    intro v m6' hpo
    have S1 := dmPsmPre_step (hpre1 v) hpo
      (fun p q hp hq => by rw [hpdm] at hp; rw [r2] at hq; injection hp with hp; injection hq with hq; omega)
      (fun p hp => by rw [hpdm] at hp; injection hp with hp; exact Or.inr ⟨lb, r1, by omega⟩)
    exact ⟨fun v' => (S1 v').1, dm_psm_adler hok_s (hpre1 v) hpo hstrm had⟩
  obtain ⟨w', hw', hwr1, hwr2⟩ := hinvm.1.2.2.2.2.2.2.2.2.2.1
  have ew : w' = w := by rw [hwm] at hw'; exact (Option.some.inj hw').symm
  subst ew
  rw [dmt_split3]
  refine vcStmtListGen_append (J := fun s' => ∃ m7, DMTrlEmit prog gEnv m0 os0 mm m7 os sb soff dw w' ∧
      s' = dmS sb soff flush dw.stBid lf m7 os) (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · refine dmt_ifw h userExt B hwm ⟨hwr1, hwr2.1⟩ had (fun e => ?_) hpre1 hmid
      (fun hw2 a b m6' m7 p1 p2 => ⟨m7, Or.inl ⟨hw2, a, b, m6', p1, p2⟩, rfl⟩)
    subst e
    exact h8' hwm
  rintro s' ⟨m7, he, rfl⟩
  exact hr' m7 he

end Zlib.Proof.DeflateMainTrl
