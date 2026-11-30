import Zlib.Proof.Deflate.Main.DoneTail

/-!
# `deflate()` — the `block_done` callee preconditions (`Zlib.Proof.DeflateMainDonePre`)

`dm_done_pres`: after a block function returned `block_done`, `TrAlignPre` and `TrStoredBlockPre` (for
`_tr_stored_block(s, (char *)0, 0L, 0)`) hold: the block post's `block_done` clause gives `pending = 0`,
`pending_out = pending_buf`, `sym_next = 0`; the invariant gives the `pending_buf_size` / `bi_valid` reads and
bounds (as `ds_trStoredPre`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem dm_done_pres {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userExt : ExtHandler} (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId}
    {lf : Int} {dw : DeflateWitness} {mm m1 : Mem} {os1 : OSState} {bs : BitVec IntKind.u32.bits} {m2 : Mem}
    (E : DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm)
    (hco : DMDBCallOut B mm os st flush m1 os1 bs) (h2 : DMDBSt2 prog m1 m2 st bs) (h1 : bs.toNat = 1) :
    TrAlignPre prog gEnv m0 os0 m2 os1 [.ptr st 0] ∧
    TrStoredBlockPre prog gEnv m0 os0 m2 os1 (dmTsbArgs st) := by
  have hdw : dw.stBid = st := E.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hinvm : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.1
  have hsbo : sb ∉ dw.ownedList := by
    obtain ⟨_, sp, fl, hargs, hstx⟩ := E.1
    injection hargs with e1 _
    rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, hinv0, _, _, _, _, _, _, _, hsbo, _⟩
    · subst hbad; cases e1
    subst hpt; injection e1 with e1 e2; subst e1 e2
    have e' := deflateStateInv_unique_de hinv0 E.2.2.2.2.2.2.2.2.2.2.2.2.2.1; subst e'
    exact hsbo
  have em : m2 = m1 := by
    rcases h2 with ⟨hb, _⟩ | ⟨_, e⟩
    · omega
    · exact e
  subst em hdw
  obtain ⟨c, hc, hpo⟩ := hco
  have hbp : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 bs) m2 os1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · rw [B.stored.post_eq] at hpo; exact hpo
    · rw [B.huff.post_eq] at hpo; exact hpo
    · rw [B.rle.post_eq] at hpo; exact hpo
    · rw [B.fast.post_eq] at hpo; exact hpo
    · rw [B.slow.post_eq] at hpo; exact hpo
  obtain ⟨⟨_, hlib, sP, fl, sp, sb', soff', dw', nI, nI', nO, nO', aI, aI', aO, aO', lk, mv, pd, r, hargs, hsP,
    hsp, hret, _, hinvA, hinvB, _, _, _, _, _, _, _, _, _, _, _, _, hpd, _, _, _, _, _, _, hr13, _, _⟩, _⟩ := hbp
  subst hsp hsP
  injection hargs with e1 e2
  injection e2 with e2 _
  injection e2 with _ e2
  subst e2
  injection hret with _ e3
  subst e3
  have hs1 := dm_inv_strm hinvm
  have hs2 := dm_inv_strm hinvA
  rw [← e1, hs1] at hs2
  simp only [Option.some.injEq, Val.ptr.injEq] at hs2
  obtain ⟨rfl, rfl⟩ := hs2
  have e := deflateStateInv_unique_de hinvm hinvA
  subst e
  have hb1 : bs.toInt = 1 := DeflateMain.dm_u32_toInt h1 (by decide)
  obtain ⟨hpd0, hpo, hsn, _⟩ := hr13 (Or.inl hb1)
  subst hpd0
  have core := hinvB.1
  rcases core.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, _, _, _, _, _, _, _, _, biValid, _, _,
      _, r2, _, _, _, _, _, _, _, _, _, _, r13, _, k1, _, k3, _, _, _, k7, k8, _⟩
  have hbvN := readNatField?_of_readIntField?_nonneg r13 k7
  have h0 : (BitVec.ofInt IntKind.u64.bits 0).toNat = 0 := by decide
  refine ⟨⟨hlib, .ptr dw.stBid 0, .ptr sb soff, sb, soff, dw, 0, pbs, rfl, rfl, rfl, hinvB, hsbo, hpo, hsn, hpd,
    r2, by omega⟩, ⟨hlib, .ptr dw.stBid 0, .null, BitVec.ofInt IntKind.u64.bits 0, BitVec.ofInt IntKind.i32.bits 0,
    .ptr sb soff, sb, soff, dw, 0, biValid.toNat, pbs, rfl, Or.inl (by decide), rfl, rfl, hinvB, hsbo, hpo, hsn,
    hpd, hbvN, r2, by rw [h0]; omega, Or.inl (by decide)⟩⟩


/-- Named hypothesis: `DMDBDoneParts3` without the two `_tr_*` preconditions (proved: `dm_done_pres`). -/
def DMDBDoneParts4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2,
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs → DMDBSt2 prog m1 m2 st bs → bs.toNat = 1 →
    ∃ Out : Mem → OSState → Prop,
      (flush.toInt = 1 →
        ∀ m' os', FrozenTrAlignLocalPost prog gEnv m0 os0 m2 os1 [.ptr st 0] .void m' os' → Out m' os') ∧
      (∀ m' os', FrozenTrStoredBlockPost prog gEnv m0 os0 m2 os1 (dmTsbArgs st) .void m' os' →
        flush.toInt ≠ 1 → flush.toInt ≠ 5 →
        (flush.toInt = 3 → ∃ la, DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw ∧
          readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "lookahead" = some la) ∧
        (flush.toInt ≠ 3 → Out m' os') ∧
        (∀ m4, flush.toInt = 3 → DMCHOut prog.tags m' m4 os' dw → Out m4 os')) ∧
      (flush.toInt = 5 → Out m2 os1) ∧
      (∀ m' os', Out m' os' →
        FlushPendingPre prog gEnv m0 os0 m' os' [.ptr sb soff] ∧
        (∀ m4, FrozenFlushPendingPost prog gEnv m0 os0 m' os' [.ptr sb soff] .void m4 os' →
          StructAt prog.tags m4 st 0 internalStateSchema true FieldVals.empty) ∧
        (∀ m4, FrozenFlushPendingPost prog gEnv m0 os0 m' os' [.ptr sb soff] .void m4 os' →
          readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" = some 0 →
          ∀ m5, MemMutRange m4 m5 st 76 80 →
          readField? prog.tags m5 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
          (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf).onReturn (.int .i32 0) m5 os') ∧
        (∀ m4 a, FrozenFlushPendingPost prog gEnv m0 os0 m' os' [.ptr sb soff] .void m4 os' →
          readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" = some a → a ≠ 0 →
          os' = os ∧ DMTrlPre prog gEnv m0 os0 m3 m4 os sb soff flush dw lf))

theorem dmDBDoneParts3_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hp : DMDBDoneParts4 h userExt B) :
    DMDBDoneParts3 h userExt B := by
  intro m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2 h1
  obtain ⟨Out, pTA, pTS, p5, pTail⟩ := hp m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2 h1
  have hpres := dm_done_pres B E hco h2 h1
  exact ⟨Out, fun hf => ⟨hpres.1, pTA hf⟩, fun _ _ => hpres.2, pTS, p5, pTail⟩

end Zlib.Proof
