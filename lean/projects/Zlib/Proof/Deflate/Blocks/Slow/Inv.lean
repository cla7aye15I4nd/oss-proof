import Zlib.Proof.Deflate.Blocks.Fast.Inv

/-!
# `deflate_slow`: the lazy-match loop invariant (statement only) (`Zlib.Proof.DeflateBlocksSlowInv`)

`deflate_slow` (`Zlib/Code/deflate.c.lean:1345-1423`) keeps one byte of lazy state across iterations:
`match_available = 1` means `window[strstart - 1]` is a pending literal, and `match_length` /
`match_start` is the best match found *at* `strstart - 1` (it becomes `prev_length` / `prev_match` at
the top of the next iteration). Hence the fast loop invariant (`blockLoopInvS` over
`DeflateFastPre2`, which demands `match_available = 0`) is wrong for `deflate_slow`; its head is

* `DeflateSlowPre2`: `dbA1_LevelPosPreO` (the frozen entry pre, no `match_available` clause) plus
  `DeflateBlockLoopExtra`. `DeflateStateInv` already carries the lazy coupling
  `3 ≤ match_length → match_available = 1 ∧ match_length ≤ lookahead + 1` and
  `match_available = 1 → 4 ≤ level ∧ … ∧ block_start < strstart`;
* `SlowLazyExtra`: what the next iteration's `_tr_tally_dist(s, strstart - 1 - prev_match, …)` and the
  lazy literal `window[strstart - 1]` additionally need: `match_available ∈ {0, 1}`,
  `match_available = 1 → 1 ≤ strstart`, and for a pending match (`3 ≤ match_length`)
  `match_available = 1` and the `uInt` distance `strstart - 1 - match_start ∈ [1, MAX_DIST]`,
  `MAX_DIST = w_size - 262` (exactly the window clause of `DeflateStateInv`, see `slowLazyExtra_of_inv`);
* `FastHeadBound` (the M9 bound; the slow insert loop inserts only up to
  `max_insert = strstart + lookahead - MIN_MATCH`, so it is preserved the same way).

M7 still applies inside the body: the lazy-literal branch's `FLUSH_BLOCK_ONLY(s, 0)` runs while
`match_available = 1` and momentarily breaks `block_start < strstart` (restored by `strstart++`),
so that call needs a `flush_pending` pre weaker than the full `DeflateStateInv`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- M22 (frozen in `DeflateSlowPre`): `deflate_slow` runs only with `4 ≤ level` and `strategy ∉ {2, 3}`;
neither field is written by the block functions, so it is part of the slow loop invariant. -/
def dbTF_M22 (tags : TypeEnv) (m : Mem) (stBid : BlockId) : Prop :=
  ∃ lvl stg, readIntField? tags m (.ptr stBid 0) "internal_state" "level" = some lvl ∧ 4 ≤ lvl ∧
    readIntField? tags m (.ptr stBid 0) "internal_state" "strategy" = some stg ∧ stg ≠ 2 ∧ stg ≠ 3

theorem dbTF_M22.congr_block {tags : TypeEnv} {m1 m2 : Mem} {stBid : BlockId}
    (h : m2.blocks stBid = m1.blocks stBid) (hx : dbTF_M22 tags m1 stBid) : dbTF_M22 tags m2 stBid := by
  simp only [dbTF_M22, readIntField?_congr_block tags h]
  exact hx

theorem dbTF_M22.of_fields {tags : TypeEnv} {m1 m2 : Mem} {stBid : BlockId}
    (hl : readIntField? tags m2 (.ptr stBid 0) "internal_state" "level" =
      readIntField? tags m1 (.ptr stBid 0) "internal_state" "level")
    (hs : readIntField? tags m2 (.ptr stBid 0) "internal_state" "strategy" =
      readIntField? tags m1 (.ptr stBid 0) "internal_state" "strategy")
    (hx : dbTF_M22 tags m1 stBid) : dbTF_M22 tags m2 stBid := by
  simp only [dbTF_M22, hl, hs]
  exact hx

def DeflateSlowPre2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  dbA1_LevelPosPreO prog gEnv m0 os0 m os args ∧
  ∃ stBid flush, args = [.ptr stBid 0, .int .i32 flush] ∧ DeflateBlockLoopExtra prog.tags m stBid ∧
    dbTF_M22 prog.tags m stBid

/-- The slow chain's entry pre: `dbN1_LevelPosPreOld` plus M22 (`dbN1_BlockPreOld ∧ W`-shaped for `dbN1_conv`). -/
def dbTF_SlowPreOld (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  dbN1_BlockPreOld prog gEnv m0 os0 m os args ∧
  ((∃ sPtr flush lvl, args = [sPtr, .int .i32 flush] ∧
    readIntField? prog.tags m sPtr "internal_state" "level" = some lvl ∧ 0 < lvl) ∧
   ∀ stBid flush, args = [.ptr stBid 0, .int .i32 flush] → dbTF_M22 prog.tags m stBid)

theorem dbD1_slack_of_spre2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hp : DeflateSlowPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush]) :
    ∀ dw : DeflateWitness, dw.stBid = stBid → dbN1_RestSlackO prog.tags m dw := by
  intro dw hst
  rcases hp with ⟨⟨_, sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩, stB3, fl3, hargs3, hx, -⟩
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  exact dbD1_slack_of_extra hx hst hlvl hlvl0

def SlowLazyExtra (tags : TypeEnv) (m : Mem) (dw : DeflateWitness) : Prop :=
  ∀ ma ml ms ss look wsize,
    readIntField? tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some ma →
    readNatField? tags m (.ptr dw.stBid 0) "internal_state" "match_length" = some ml →
    readNatField? tags m (.ptr dw.stBid 0) "internal_state" "match_start" = some ms →
    readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss →
    readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look →
    readNatField? tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    (ma = 0 ∨ ma = 1) ∧ (ma = 1 → 1 ≤ ss) ∧
    (3 ≤ ml → ma = 1 ∧ 1 ≤ (BitVec.ofNat 32 ss - 1#32 - BitVec.ofNat 32 ms).toNat ∧
      (BitVec.ofNat 32 ss - 1#32 - BitVec.ofNat 32 ms).toNat ≤ wsize - 262)

/-- The `deflate_slow` loop-head invariant (scratch registers `bflush`, `hash_head`). -/
def slowLoopInvS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    SymState → Nat → SymState → Prop := fun s0 k s1 =>
  s1.os = s0.os ∧ s1.stack = s0.stack ∧
  (∀ x, x ∉ fastScratch → s1.regs.lookup x = s0.regs.lookup x) ∧
  (∃ v, s1.regs.lookup "bflush" = some (v, .int .i32)) ∧
  ∃ stBid flush,
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) ∧
    DeflateSlowPre2 prog gEnv m0 os0 s1.mem s1.os [.ptr stBid 0, .int .i32 flush] ∧
    BlockPostComposes prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush] s1.mem ∧
    k = blockLoopMeas prog.tags s1 ∧ ScratchTyped fastScratch s0 s1 ∧
    ∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv s1.mem (.ptr sb soff) dw →
      SlowLazyExtra prog.tags s1.mem dw ∧ FastHeadBound prog.tags s1.mem dw

end Zlib.Proof
