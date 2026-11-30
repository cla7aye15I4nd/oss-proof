import Zlib.Proof.Deflate.Main.DoneFP

/-!
# `deflate()` — the out-relation of the `block_done` branch (`Zlib.Proof.DeflateMainDoneOut`)

`dmDoneOut`: after the first `if` the state is a state-local step (`DMLocal`) from the block-step state `m2`
(`_tr_align`, `_tr_stored_block`, or nothing), or the `CLEAR_HASH` + reset step after `_tr_stored_block`;
it carries the `flush_pending` facts.  `dmDBDoneParts4_of`: `DMDBDoneParts4` from `DMDBDoneParts5`, which
keeps only the `_tr_align` `bi_valid` clause, the `CLEAR_HASH` step, and the return / fall-through obligations.
-/

namespace Zlib.Proof.DeflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

/-- The state after the first `if` of the `block_done` branch. -/
def dmDoneOut (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m2 : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (dw : DeflateWitness) (flush : BitVec IntKind.i32.bits) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os ∧ DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw ∧
  DMFpCtx prog m' sb soff dw ∧
  readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 ∧
  ((DMLocal prog gEnv m0 os0 m2 m' os sb soff dw ∧
      ∀ fld, fld ∉ (["bi_buf", "bi_valid", "bi_used", "pending"] : List String) →
        readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
          readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld) ∨
    ∃ m'', DMLocal prog gEnv m0 os0 m2 m'' os sb soff dw ∧
      (∀ fld, fld ∉ (["bi_buf", "bi_valid", "bi_used", "pending"] : List String) →
        readField? prog.tags m'' (.ptr dw.stBid 0) "internal_state" fld =
          readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld) ∧ DMCHOut prog.tags m'' m' os dw ∧
      DMFpCtx prog m'' sb soff dw ∧
      readNatField? prog.tags m'' (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 ∧
      readNatField? prog.tags m'' (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 ∧
      (∀ bv, readIntField? prog.tags m'' (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv → bv < 8)) ∧
  (∀ fld, fld ∉ dmDoneW → readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
    readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld) ∧
  (∀ bv, readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv → bv < 8) ∧
  (flush.toInt ≠ 5 → ∀ p, readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending" = some p → 1 ≤ p) ∧
  (∀ p p', readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "pending" = some p →
    readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending" = some p' → p' ≤ p + 6)

/-- Named hypothesis: the `block_done` branch after the proved steps; left: `_tr_align` leaves `bi_valid < 8`
(frozen `TrAlignPost` clause), the state invariant after `CLEAR_HASH` + the `lookahead == 0` reset, and the
return / fall-through obligations from `dmDoneOut`. -/
def DMDBDoneParts5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2,
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs → DMDBSt2 prog m1 m2 st bs → bs.toNat = 1 →
    (∀ m'' m4, DMLocal prog gEnv m0 os0 m2 m'' os sb soff dw → flush.toInt = 3 →
      readNatField? prog.tags m'' (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 →
      readNatField? prog.tags m'' (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 →
      DMCHOut prog.tags m'' m4 os dw →
      LibGlobalsOk prog gEnv m0 os0 m4 os ∧ DeflateStateInv prog.tags gEnv m4 (.ptr sb soff) dw ∧
        DMFpCtx prog m4 sb soff dw ∧
        readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 ∧
        (∀ g, g ∉ (["insert", "block_start", "strstart", "slid"] : List String) →
          readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" g =
            readField? prog.tags m'' (.ptr dw.stBid 0) "internal_state" g)) ∧
    (∀ m' os', dmDoneOut prog gEnv m0 os0 m2 os sb soff dw flush m' os' →
      (∀ m4, FrozenFlushPendingPost prog gEnv m0 os0 m' os' [.ptr sb soff] .void m4 os' →
        readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" = some 0 →
        ∀ m5, MemMutRange m4 m5 st 76 80 →
        readField? prog.tags m5 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
        (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf).onReturn (.int .i32 0) m5 os') ∧
      (∀ m4 a, FrozenFlushPendingPost prog gEnv m0 os0 m' os' [.ptr sb soff] .void m4 os' →
        readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" = some a → a ≠ 0 →
        DMTrlPre prog gEnv m0 os0 m3 m4 os sb soff flush dw lf))

theorem dmDBDoneParts4_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hp : DMDBDoneParts5 h userExt B) :
    DMDBDoneParts4 h userExt B := by
  intro m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2 h1
  obtain ⟨pCH, pTail⟩ := hp m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2 h1
  have hdw : dw.stBid = st := E.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hos, S, C2, hsbo, hlib2, hinv2, hsn2, _, hmv2⟩ := dm_done_m2 h B E hco h2 h1
  subst os1; subst hdw
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsl2, _⟩ := S
  refine ⟨dmDoneOut prog gEnv m0 os0 m2 os sb soff dw flush, fun hf m' os' hpo => ?_, fun m' os' hpo hf1 hf5 => ?_,
    fun hf5 => ⟨rfl, hlib2, hinv2, C2, hsn2, Or.inl ⟨dmt_local_refl hlib2 hinv2 hsl2, fun _ _ => rfl⟩, fun _ _ => rfl,
      dm_slack_bv hinv2 hsl2, fun h5 => absurd hf5 h5,
      fun p p' h1 h2 => by rw [h1] at h2; injection h2 with h2; omega⟩, fun m' os' ho => ?_⟩
  · obtain ⟨rfl, hl, hsn, hk, hbv, hpe⟩ := dm_tra_local hinv2 hsl2 hpo
    obtain ⟨_, _, _, pd2, _, _, _, _, _, _, _, _, _, _, _, _, _, rpd2, _⟩ := hinv2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨rfl, hl.1, hl.2.1, dm_local_ctx hsbo C2 hl, hsn.trans hsn2, Or.inl ⟨hl, hk⟩,
      fun fld hf => hk fld (dm_notin_sub (by decide) hf), hbv, fun _ p hp => by have := hpe pd2 p rpd2 hp; omega,
      fun p p' h1 h2 => by have := hpe p p' h1 h2; omega⟩
  · obtain ⟨rfl, hl, hsn, hmv, hk, hbv0, hp4, hp6⟩ := dm_tsb_local hinv2 hsl2 hpo
    obtain ⟨b2, rb2, hb2⟩ := dm_bv_nat hinv2 hsl2
    have hbv : ∀ bv, readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv → bv < 8 :=
      fun bv h => by rw [hbv0] at h; injection h with h; omega
    have hinv' := hl.2.1
    refine ⟨fun _ => ?_, fun _ => ⟨rfl, hl.1, hinv', dm_local_ctx hsbo C2 hl, hsn.trans hsn2, Or.inl ⟨hl, hk⟩,
      fun fld hf => hk fld (dm_notin_sub (by decide) hf), hbv, fun _ p hp => by have := hp4 p hp; omega,
      fun p p' h1 h2 => hp6 p b2 p' h1 rb2 hb2 h2⟩,
      fun m4 hf3 hch => ?_⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩ :=
        hinv'.1.2.2.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlk, _⟩ := hpos
      exact ⟨_, hinv', hlk⟩
    · obtain ⟨l4, i4, c4, s4, k4⟩ := pCH m' m4 hl hf3 (hsn.trans hsn2) (hmv.trans hmv2) hch
      exact ⟨rfl, l4, i4, c4, s4, Or.inr ⟨m', hl, hk, hch, dm_local_ctx hsbo C2 hl, hsn.trans hsn2, hmv.trans hmv2, hbv⟩,
        fun fld hf => (k4 fld (dm_notin_sub (by decide) hf)).trans (hk fld (dm_notin_sub (by decide) hf)),
        fun bv h => hbv bv (by unfold readIntField? at h ⊢; rw [← k4 _ (by decide)]; exact h),
        fun _ p hp => by
          have := hp4 p (by unfold readNatField? at hp ⊢; rw [← k4 _ (by decide)]; exact hp); omega,
        fun p p' h1 h2 => hp6 p b2 p' h1 rb2 hb2
          (by unfold readNatField? at h2 ⊢; rw [← k4 _ (by decide)]; exact h2)⟩
  · obtain ⟨hret, hfall⟩ := pTail m' os' ho
    obtain ⟨rfl, hlib', hinv', C', hsn', _⟩ := ho
    refine ⟨dm_fpPre_of_ctx hsbo hlib' hinv' C' (fun _ _ _ => hsn'), fun m4 hpo => ?_, hret, fun m4 a hpo ha hz =>
      ⟨rfl, hfall m4 a hpo ha hz⟩⟩
    obtain ⟨⟨_, _, _, sp2, sb2, soff2, dw2, _, _, _, _, _, _, _, _, hargs2, hpt2, hinvA, hinvB, _⟩, _⟩ := hpo
    injection hargs2 with e3 _; subst e3; injection hpt2 with e4 e5; subst e4 e5
    have e := deflateStateInv_unique_de hinv' hinvA; subst e
    exact dm_stCell h hinvB

end Zlib.Proof.DeflateMain
