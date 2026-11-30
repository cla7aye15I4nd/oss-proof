import Zlib.Proof.Gzread.Base

/-! # Shared `gzwrite.c` Proof Infrastructure (`Zlib.Proof.GzwriteBase`)

## Audit of the frozen `gzwrite.c` predicates (`FrozenGzwriteSpecs`, `FrozenSpecs.lean` §3.7)

Format: `predicate: clause to add/change: reason`.  Proof-mode check first: libc `write`
(`C99/Proof/VCGen/LibcSpecs.lean`, `writeSpec`) is an unconditional `CallSpec` (it never touches
`readBudget`; `write_ok` returns `k ≥ 1` whenever `cnt > 0`), `deflate*` are `FrozenCallSpec`s, and
no gzwrite path reaches `read`.  So `FrozenCallSpec` (always terminating) is the right mode for every
gzwrite field, PROVIDED the deflate loop of `gz_comp` has a termination measure (item 1).

1. `DeflatePost` (consumed by `gz_comp`, hence `GzCompPre/Post`, `gz_zero`, `gz_write`, `gzflush`,
   `gzclose_w`, `gzsetparams`): add `availOut' < availOut → availOut' = 0 → availOut < 8 →
   Tuple5Le (deflateEmitTuple m' …) (deflateEmitTuple m …)` (or drop the `availOut ≥ 8` guard on the
   `Tuple5Lt` clause): the `do { … deflate … } while (have)` loop in `gz_comp` (Gzwrite.lean:92-123)
   can start an iteration with `0 < avail_out < 8` (left by the previous iteration, which produced
   partial output), drive it to 0, and the frozen post then says nothing about the tuple; after the
   reset `avail_out = size` the lexicographic measure `(tuple, avail_out)` is not known to decrease,
   so termination (required by `FrozenCallSpec` for `gz_comp`) is not derivable.
2. `GzStateInvBase` (mode 31153, `checkWriteIn`, Invariant.lean:3094-3096): change
   `o + availIn ≤ 2 * size` (and `o ≤ 2 * size` in the empty case) to `o + availIn ≤ size`:
   `gz_write`'s small-copy path computes `copy = state->size - have` (unsigned) with
   `have = next_in + avail_in - in`; with `size < have ≤ 2*size` this wraps, `copy` becomes `len`,
   and `memcpy(state->in + have, buf, len)` writes up to `3*size - 1` bytes into a `2*size` block.
   The real code maintains `have ≤ size` at every public boundary (gzputc checks `have < size`;
   gzvprintf undoes `avail_in += len` when the second `gz_vacate` fails, giving `≤ size`).
3. `GzVacatePre` (consequence of 2): must NOT be `GzWriteStepPre` once 2 is applied: the second
   `gz_vacate` call in `gzvprintf` (Gzwrite.lean:408) runs with `o + avail_in ≤ size + len < 2*size`.
   Use `GzWriteStepPreCore false` + explicit `next_in = in + o`, `o + avail_in ≤ 2*size`,
   initialised bytes.  (With the frozen 2*size invariant the alias is consistent, but then item 2 bites.)
4. `GzVacatePost` r = 1 (consequence of 2): needs `availIn' ≤ o + availIn` (entry values) so that
   `gzvprintf`'s `strm->avail_in -= len` restores `≤ size`; and its `GzWriteStepPost` must be the
   relaxed core (the r = 1 state has `availIn' > size`).
5. `GzVprintfPre`: no gzwrite-side gap.  The libc model of `vsnprintf` (`PrintfPre true`) takes an
   abstract `.vaList true` token and never dereferences the variadic arguments, so the
   `forall(a in vaArgs, disjoint_owned(a))` requirement of the `gzprintf` contract is not needed by
   the proof; note in the safety register that `%s` argument safety is a libc-model (TCB) assumption.
6. `vsnprintf` post (`PrintfPost`): it writes all `size` bytes at `next` as `.byte _`, which gives the
   initialised-bytes clause after `strm->avail_in += len` as long as `o' + availIn' ≤ sz'`
   (provided by `GzVacatePost` r = 0).  No change.
7. `GzInitPost`: add `r = 0 → readField next_in = .null` and `r = 0 → sz = want` (both true);
   not needed for safety by the current callers (the invariant gives `size = want`, `avail_in = 0`
   suffices), listed for completeness.  Also `DeflateInit2Post` success lacks `total_in = total_out = 0`
   (known) — not needed here since `StreamAccumulatorsInit` is given.
8. `GzCompPost` size = 0 branch: only `GzStateInv m' gw'` is returned; this is enough for every
   caller (gzflush / gzclose_w / gz_zero-after-init never rely on more), but note the
   `size > 0` clauses (`in?` unchanged, `next_in` progress) are unavailable when `gz_comp` itself
   ran `gz_init`; `gz_zero`/`gz_write` must therefore call `gz_init` themselves first (they do).
9. `GzCompPre`: no change needed (`GzWriteStepPreCore false` with `size = 0` implies `GzInitPre`
   because the `checkWriteIn` clause is guarded by `0 < size`).  `DisjointFrom nextIn` omits the
   `in` block on purpose (next_in may point into it).
10. `DeflateEndPost`: `r.toInt = 0 ∨ r.toInt = 1` should be `0 ∨ -3` (known); harmless for
   `gzclose_w` which discards the value.
11. `GzCloseWPre := GzCloseRPre`: fine (generic `ZlibInv ∧ GzReady`), mode is tested in code.
12. `GzZeroPost`: fine for safety; `skip = 0` on success and `size` preservation are what callers use.

13. `GzCompPost` (size > 0 branch): add `readField? m' "gz_state" "in" = readField? m "gz_state" "in"`
   (or tie the existential witness `gw` to the pre-state, e.g. `GzStateInvBase … m gw`): `gw` is only
   constrained by `args`, so `gw'.in? = gw.in?` and "`gw.in?` block unchanged" say nothing about the
   actual `in` buffer; `gz_vacate` (and `gz_zero`/`gz_write` after the call) cannot relate the
   post-call `next_in` (still in the pre-state `in` block) to `state->in` in the post state, which
   `memmove(state->in, strm->next_in, …)` and the re-established `checkWriteIn` clause need.  This
   blocks `GzVacatePostHyp` (see `GzwriteVacateWire.lean`).  The same weakness affects every
   `∃ gw …` post whose only link to the pre-state is `args`; the gzwrite ones that carry facts
   *about `gw`* are `GzCompPost` and `GzVacatePost` (`gw'.in? = gw.in?`).
14. `GzStrmMsgSafe` (new last conjunct of `GzWriteStepPreCore`/`PostCore`): vacuous for gzwrite since
   both predicates fix `mode = 31153` (`gzStrmMsgSafe_of_write`); no change needed.

15. `DeflateInit2Post` (success): `total_in = total_out = 0` is NOT needed by `gz_init`; the write-mode
   invariant only asks for `StreamAccumulatorsInit` (fields readable), which the frozen post provides.
16. Corrected predicates used locally (see `GzwritePreds.lean`): `GzCompPostW` (item 13) and
   `GzwDeflatePostW` (item 1: `availOut' < availOut → Tuple5Le …` and `availOut' = 0 → Tuple5Lt …`, no
   `availOut ≥ 8` guard).  `gz_vacate` is proved against the frozen `GzVacatePre`/`Post` with the
   relaxed internal invariant handled by `gzwInv_restore` (so items 2-4 only bite `gz_write`/`gzvprintf`).

All gzwrite helpers keep `os'.readBudget = os.readBudget` (`GzWriteStepPostCore`), which is
correct since neither `write` nor `close` nor `deflate` touches the budget.

## Contents
`StackSlotExt` framing for `GzWriteStepPreCore`, `dropBlks` / block-extension stability of
`GzWriteStepPostCore` / `FrozenGzWriteStepPostCore`. -/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

set_option maxRecDepth 200000

/-! ## 1. `StackSlotExt` framing -/

/-- `GzStrmMsgSafe` only constrains read-mode handles; a write-mode handle satisfies it vacuously. -/
theorem gzStrmMsgSafe_of_write {tags : TypeEnv} {m : Mem} {os : OSState} {gz : BlockId}
    (hmode : readIntField? tags m (.ptr gz 0) "gz_state" "mode" = some 31153) : GzStrmMsgSafe tags m os gz := by
  intro _ _ _ hmd; rw [hmode] at hmd; cases hmd

theorem _root_.C99.Proof.VCGen.StackSlotExt.gzWriteStepPreCore {cI : Bool} {prog : Prog} {gEnv : Env}
    {m0 m_clean m : Mem} {os0 os : OSState} {gw : GzWitness} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzWriteStepPreCore cI prog gEnv m0 os0 m_clean os gw) :
    GzWriteStepPreCore cI prog gEnv m0 os0 m os gw := by
  obtain ⟨hlib, hinv, hmode, hfresh, hstr, _⟩ := hp
  obtain ⟨gblk, hgb, _⟩ := hinv.2.1
  have hmode' : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 := by
    rw [readIntField?_congr_block prog.tags (hslot.agree gw.gzBid (hslot.not_mem_of_some hgb))]; exact hmode
  exact ⟨hslot.libGlobalsOk hlib, hslot.gzStateInvBase hinv, hmode', hfresh, hslot.osStrerrorValid hstr,
    gzStrmMsgSafe_of_write hmode'⟩

/-! ## 2. `GzWriteStepPostCore` / `FrozenGzWriteStepPostCore` drop & extension stability -/

theorem GzWriteStepPostCore.drop {cI : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {gw gw' : GzWitness} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hlib0 : LibGlobalsOk prog gEnv m0 os0 m_clean os)
    (hp : GzWriteStepPostCore cI prog gEnv m0 os0 m os gw m_after os' gw') :
    GzWriteStepPostCore cI prog gEnv m0 os0 m_clean os gw (dropBlks m_after bs) os' gw' := by
  obtain ⟨hlib, herr, hbud, hbid, hpid, hinv, hmode, hfresh, hnew, hstr, hstr2, hfp, hspp, hnhl, _⟩ := hp
  obtain ⟨gblk, hgb, hgk, _⟩ := hinv.owned_heap gw'.gzBid (by simp [GzWitness.ownedList])
  have hgz_not : gw'.gzBid ∉ bs := (hslot.drop_blocks_eq_of_nonStack hstk hgb (by rw [hgk]; decide)).1
  have hmode' : readIntField? prog.tags (dropBlks m_after bs) (.ptr gw'.gzBid 0) "gz_state" "mode" = some 31153 := by
    rw [readIntField?_congr_block prog.tags (dropBlks_blocks_not_mem _ _ hgz_not)]; exact hmode
  exact ⟨hslot.drop_libGlobalsOk hlib0 hlib, herr, hbud, hbid, hpid, hslot.drop_gzStateInvBase hstk hinv, hmode', hfresh,
    fun b hb hnb => hslot.isNone_clean (hnew b hb hnb), hslot.drop_osStrerrorValid hstk hstr,
    fun b hb => (hstr2 b hb).imp id hslot.isNone_clean, hslot.drop_framePreserved hfp,
    hslot.drop_stackPostPreserved' hspp, hslot.drop_noHeapLeak hnhl, gzStrmMsgSafe_of_write hmode'⟩

theorem GzWriteStepPostCore.post_ext {cI : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {gw gw' : GzWitness}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hp : GzWriteStepPostCore cI prog gEnv m0 os0 m os gw m1 os' gw') :
    GzWriteStepPostCore cI prog gEnv m0 os0 m os gw m2 os' gw' := by
  obtain ⟨hlib, herr, hbud, hbid, hpid, hinv, hmode, hfresh, hnew, hstr, hstr2, hfp, hspp, hnhl, _⟩ := hp
  have hmode' : readIntField? prog.tags m2 (.ptr gw'.gzBid 0) "gz_state" "mode" = some 31153 := by
    rw [readIntField?_congr_block prog.tags (hblks _)]; exact hmode
  exact ⟨LibGlobalsOk.congr_blocks hblks hlib, herr, hbud, hbid, hpid,
    GzStateInvBase.congr_blocks (fun b _ => hblks b) (fun b _ _ _ _ => hblks b) hinv, hmode', hfresh, hnew,
    fun b hb => let ⟨a1, a2, a3, blk, hblk, hk, hpm⟩ := hstr b hb; ⟨a1, a2, a3, blk, (hblks b).trans hblk, hk, hpm⟩,
    hstr2, FramePreserved.congr_blocks_right hblks hfp,
    ⟨Nat.le_trans hspp.1 hle, fun b blk hb hk => let hh := hspp.2 b blk hb hk
      ⟨fun hn => (hblks b).trans (hh.1 hn), let ⟨blk', h1, h2⟩ := hh.2; ⟨blk', (hblks b).trans h1, h2⟩⟩⟩,
    NoHeapLeak.congr_blocks_right hblks hnhl, gzStrmMsgSafe_of_write hmode'⟩

theorem FrozenGzWriteStepPostCore.drop {cI : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {gw gw' : GzWitness} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hlib0 : LibGlobalsOk prog gEnv m0 os0 m_clean os)
    (hp : FrozenGzWriteStepPostCore cI prog gEnv m0 os0 m os gw m_after os' gw') :
    FrozenGzWriteStepPostCore cI prog gEnv m0 os0 m_clean os gw (dropBlks m_after bs) os' gw' :=
  let ⟨hc, mr, mb, heff, hmod⟩ := hp
  ⟨hc.drop hslot hstk hlib0, mr, mb, heff.post_drop_no_stack_freed hslot, hmod⟩

theorem FrozenGzWriteStepPostCore.post_ext {cI : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {gw gw' : GzWitness}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hp : FrozenGzWriteStepPostCore cI prog gEnv m0 os0 m os gw m1 os' gw') :
    FrozenGzWriteStepPostCore cI prog gEnv m0 os0 m os gw m2 os' gw' :=
  let ⟨hc, mr, mb, heff, hmod⟩ := hp
  ⟨hc.post_ext hle hblks, mr, mb, heff.post_ext hle hblks, hmod⟩

/-! ## 3. In-place `gz_state` updates -/

/-- Any in-place `gz_state` update confined to `gw.gzBid` (no allocation, no frees, no `errno` /
`strerror` change) that re-establishes `GzStateInv` and `mode == GZ_WRITE` yields the frozen
`GZ_WRITE` step postcondition with the same witness. -/
theorem frozenGzWriteStepPost_of_gzOnly {cI : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os : OSState} {gw : GzWitness} {mr : List (BlockId × Nat × Nat)}
    (hpre : GzWriteStepPreCore cI prog gEnv m0 os0 m os gw)
    (heff : OSLocalEffect m m' os os mr (fun _ => False) (fun _ => False) (fun _ => False))
    (honly : ∀ r ∈ mr, r.1 = gw.gzBid)
    (hinv' : GzStateInv prog.tags gEnv m' gw)
    (hmode' : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153) :
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m' os gw := by
  obtain ⟨hlib, hinv, _, hfresh, hstr, _⟩ := hpre
  obtain ⟨gblk, hgb, hgk, _⟩ := hinv.owned_heap gw.gzBid (by simp [GzWitness.ownedList])
  have hgz_mem : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hnt : ∀ b, b ≠ gw.gzBid → ¬ TouchesBlock mr b := fun b hne ⟨r, hr, hrb⟩ => hne (hrb.symm.trans (honly r hr))
  have hfp_gen : ∀ A : BlockSet, (∀ b, ¬ A b → b ≠ gw.gzBid ∧ b ≠ os.errnoBlk) → FramePreserved m m' A := fun A hA =>
    OSLocalEffect.to_framePreserved heff (fun b _ hna => let ⟨h1, h2⟩ := hA b hna; ⟨hnt b h1, id, id, h2, fun _ => rfl⟩) (fun _ _ _ hf => hf)
  obtain ⟨eblk, heblk, hesz, heal, heperm, hekind⟩ := hlib.2.2.errnoValid
  obtain ⟨eblk', heblk', hmeta, _⟩ := heff.2.2.2.2.2.2.1 eblk heblk id (fun _ => rfl)
  have hlib' : LibGlobalsOk prog gEnv m0 os0 m' os :=
    LibGlobalsOk.of_framePreserved hlib (hfp_gen (fun b => b = gw.gzBid ∨ b = os.errnoBlk) (fun b hb => not_or.mp hb))
      (fun b hm0 hne hc => hc.elim
        (fun heq => by
          subst heq
          have h1 := (hfresh gw.gzBid hgz_mem).1
          rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm0; cases hm0)
        (fun heq => hne (heq.trans hlib.2.2.errnoBlkEq)))
      rfl ⟨eblk', heblk', by have := hmeta.1; omega, by have := hmeta.2.1; omega,
        hmeta.2.2.1.trans heperm, hmeta.2.2.2.1.trans hekind⟩
  have hstr' : OsStrerrorValid m0 m' os (fun b => b ∈ gw.ownedList) := fun b hb => by
    obtain ⟨h1, h2, h3, blk, hblk, hk, hp⟩ := hstr b hb
    have hne : b ≠ gw.gzBid := fun heq => h1 (by rw [heq]; exact hgz_mem)
    exact ⟨h1, h2, h3, blk, (heff.2.2.2.2.1 b (by simp [hblk]) (hnt b hne) id id h3 (fun _ => rfl)).trans hblk, hk, hp⟩
  have hspp : StackPostPreserved m m' (fun _ => False) := heff.to_stackPostPreserved_lib hlib rfl
    (fun b blk hb hk => ⟨hnt b (fun heq => by subst heq; rw [hgb] at hb; cases hb; rw [hgk] at hk; cases hk), id⟩)
  refine ⟨⟨hlib', rfl, rfl, rfl, rfl, hinv', hmode', hfresh, fun b hb hnb => absurd hb hnb, hstr', fun b hb => Or.inl hb,
    hfp_gen _ (fun b hb => ⟨fun heq => hb (Or.inl (by rw [heq]; exact hgz_mem)),
      fun heq => hb (Or.inr (Or.inr (Or.inl heq)))⟩), hspp, OSLocalEffect.to_noHeapLeak heff (fun _ hf => hf.elim), gzStrmMsgSafe_of_write hmode'⟩,
    mr, fun _ => False,
    (heff.mono (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun _ hf => hf.elim)).congr_freed
      (fun _ => ⟨False.elim, fun ⟨h1, h2⟩ => h2 h1⟩), ?_⟩
  intro b hb
  rcases hb with ⟨r, hr, hrb⟩ | hf
  · exact Or.inl (by rw [← hrb, honly r hr]; exact hgz_mem)
  · exact hf.elim

end Zlib.Proof
