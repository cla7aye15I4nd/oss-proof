import Zlib.Proof.DeflateBlocksSlowBflush

/-!
# `deflate_slow` else arm: `dbG3_ElseFacts` split into its genuine gaps (`Zlib.Proof.DeflateBlocksSlowElseFacts`)

G3's premise `dbG3_ElseFacts` bundles five facts about the else-arm pre-state. None of them is derivable
from the premises it is stated over (`dbG2_SlowElsePre2W` + the abstract memory chain), for three
different reasons; each group becomes one named premise here.

* `dbG6_ElseLmFacts` (items 1–3: `prev_length ≤ 258`, `match_length ≤ 258`, and for `3 ≤ match_length`
  the distance `1 ≤ strstart − 1 − match_start ≤ w_size − 262` after `strstart++`). These facts exist
  upstream but are dropped by the chain: `pl` is the value of `match_length` at the pre-insert memory
  (≤ 258 by the window clause), and `ml6 ≤ 258` is recorded in `dbP6_SlowPostLm`; the distance comes from
  `FrozenLongestMatchPost`'s `prev_length < r → 1 ≤ strstart − match_start ≤ w_size − 262` (the slow
  guard has `prev_length < max_lazy_match`, and with `3 ≤ r` the call returned a match longer than
  `prev_length`; when the call is skipped `ml6 = 2`, so the clause is vacuous). `dbG2_SlowElseChainW`
  records only the reads of `pl`, `ml6`, `ms6`, not these relations. Fix (chain-local): add
  `pl ≤ 258 ∧ ml6 ≤ 258 ∧ (3 ≤ ml6 → distance)` to `dbG2_SlowElseChainW` and supply it where the chain is
  built (`dbG2_slowArms_of` from `dbP6_SlowPostLm` plus the call post). Purely local; no spec change.
* `dbG6_SlowLevelClause` (item 4: `4 ≤ level ∧ strategy ≠ Z_HUFFMAN_ONLY ∧ strategy ≠ Z_RLE`). The frozen
  `dbN1_LevelPosPreOld` gives only `0 < level`; the invariant's `match_available = 1 → 4 ≤ level ∧ …`
  clause does not help because the else arm runs with `match_available = 0`. `deflate()` dispatches to
  `deflate_slow` only through `configuration_table[level].func` for levels 4..9, after the
  `Z_HUFFMAN_ONLY` / `Z_RLE` cases. Frozen-pre gap: `dbN1_LevelPosPreOld` for `deflate_slow` should carry
  `4 ≤ level ∧ strategy ≠ 2 ∧ strategy ≠ 3`.
* `dbG6_ElseI2Slack` (item 5: one unit of slack in I2, `(strstart + 1) − block_start + 86·(sym_end − sym_next)
  ≤ 2^30`). The else arm advances `strstart` without emitting a symbol, so I2 (`≤ 2^30`) is not
  preserved on its own. Real states are far from the bound (`strstart − block_start ≤ 258·(sym_next / 3) + 1`
  and `sym_end ≤ 3·lit_bufsize ≤ 98301`), but the local loop invariant carries only I2 itself and the
  window clause's `strstart − block_start ≤ 2^30`, neither of which gives `+1`. Fix (local): carry a
  stronger loop-local bound, e.g. `strstart − block_start + 86·(sym_end − sym_next) + match_available ≤ 2^30`
  or `strstart − block_start ≤ 2·w_size`, through `slowLoopInvS`. The frozen I2 at the slow need_more
  exits is unaffected in practice for the same reason.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

/-- Items 1–3 of `dbG3_ElseFacts` (dropped by the chain, see the module doc). -/
def dbG6_ElseLmFacts (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (n : Nat) (r r' : RegEnv) (m m6 : Mem) (os : OSState) (stBid : BlockId) (look ss : Nat)
    (hv : Nat) (m3 m5 : Mem) (pl pm ml6 ms6 : Nat),
    dbG2_SlowElsePre2W prog gEnv m0 os0 s0 n r r' m m6 os stBid look ss →
    SlowInsRel prog m stBid look ss hv m3 →
    BlkMut m3 m5 stBid (fun i => (160 ≤ i ∧ i < 168) ∨ (184 ≤ i ∧ i < 188)) →
    Sem.readVal prog.tags m5 stBid (Int64.ofNat 184) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 pl)) →
    Sem.readVal prog.tags m5 stBid (Int64.ofNat 164) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 pm)) →
    BlkMut m5 m6 stBid (fun i => (160 ≤ i ∧ i < 164) ∨ (176 ≤ i ∧ i < 180)) →
    Sem.readVal prog.tags m6 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ml6)) →
    Sem.readVal prog.tags m6 stBid (Int64.ofNat 176) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ms6)) →
    pl ≤ 258 ∧ ml6 ≤ 258 ∧
    (3 ≤ ml6 → ∀ ws, readNatField? prog.tags m (.ptr stBid 0) "internal_state" "w_size" = some ws →
      1 ≤ (BitVec.ofNat 32 (ss + 1) - 1#32 - BitVec.ofNat 32 ms6).toNat ∧
      (BitVec.ofNat 32 (ss + 1) - 1#32 - BitVec.ofNat 32 ms6).toNat ≤ ws - 262)

/-- Item 4: `deflate_slow` runs only for levels 4..9 with strategy not `Z_HUFFMAN_ONLY` / `Z_RLE`
(frozen-pre gap, see the module doc). -/
def dbG6_SlowLevelClause (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (n : Nat) (r r' : RegEnv) (m m6 : Mem) (os : OSState) (stBid : BlockId) (look ss : Nat),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    dbG2_SlowElsePre2W prog gEnv m0 os0 s0 n r r' m m6 os stBid look ss →
    ∀ lvl stg, readIntField? prog.tags m (.ptr stBid 0) "internal_state" "level" = some lvl →
      readIntField? prog.tags m (.ptr stBid 0) "internal_state" "strategy" = some stg →
      4 ≤ lvl ∧ stg ≠ 2 ∧ stg ≠ 3

/-- Item 4 holds: M22 is part of `DeflateSlowPre2` (the slow loop invariant, `dbTF_M22`). -/
theorem dbTF_slowLevel_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    dbG6_SlowLevelClause prog gEnv m0 os0 := by
  intro s0 n r r' m m6 os stBid look ss hs hpre lvl stg h1 h2
  obtain ⟨⟨hmid, _⟩, _⟩ := hpre
  obtain ⟨_, _, _, _, stB, flB, hl1', _, hspre, _⟩ := hmid
  rw [hs] at hl1'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hl1'
  subst hl1'
  dsimp only at hspre
  obtain ⟨_, stB3, fl3, hargs3, _, lv, sg, q1, q2, q3, q4, q5⟩ := hspre
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  obtain rfl := Option.some.inj (q1.symm.trans h1)
  obtain rfl := Option.some.inj (q3.symm.trans h2)
  exact ⟨q2, q4, q5⟩

/-- Item 5 (M23), now in the merged form: at the else arm's pre-state the I2' bound
`strstart − block_start − match_available + 86·(sym_end − sym_next) ≤ 2^30` (the loop extra's I2 clause).
The else arm runs only when `match_available = 0` (recorded in `dbG2_SlowElseChainW`), so its symbol-free
`strstart++` with `match_available := 1` leaves the left side unchanged. Holds: `dbM1_elseI2Slack_holds`. -/
def dbG6_ElseI2Slack (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (n : Nat) (r r' : RegEnv) (m m6 : Mem) (os : OSState) (stBid : BlockId) (look ss : Nat),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    dbG2_SlowElsePre2W prog gEnv m0 os0 s0 n r r' m m6 os stBid look ss →
    ∀ bs sn se, readIntField? prog.tags m (.ptr stBid 0) "internal_state" "block_start" = some bs →
      readNatField? prog.tags m (.ptr stBid 0) "internal_state" "sym_next" = some sn →
      readNatField? prog.tags m (.ptr stBid 0) "internal_state" "sym_end" = some se →
      ∀ ma, readIntField? prog.tags m (.ptr stBid 0) "internal_state" "match_available" = some ma →
      (ss : Int) - bs - ma + 86 * ((se : Int) - sn) ≤ 1073741824

/-- M1: the merged I2' at the else arm's pre-state is the loop extra's (now merged) I2 clause. -/
theorem dbM1_elseI2Slack_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    dbG6_ElseI2Slack prog gEnv m0 os0 := by
  intro s0 n r r' m m6 os stBid look ss hs hpre bs sn se h1 h2 h3 ma h4
  obtain ⟨⟨hmid, _, hss, _⟩, _⟩ := hpre
  obtain ⟨_, _, _, _, stB, flB, hl1', _, hspre, _⟩ := hmid
  rw [hs] at hl1'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hl1'
  subst hl1'
  dsimp only at hspre
  obtain ⟨_, stB3, fl3, hargs3, hx, hM22⟩ := hspre
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  obtain ⟨ma', hma', _, _, hI⟩ := hx.2.2.1 ss bs sn se hss h1 h2 h3
  obtain rfl := Option.some.inj (hma'.symm.trans h4)
  exact hI

theorem dbG6_elseFacts_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hLv : dbG6_SlowLevelClause prog gEnv m0 os0)
    (hI2 : dbG6_ElseI2Slack prog gEnv m0 os0) : dbG3_ElseFacts prog gEnv m0 os0 := by
  intro s0 n r r' m m6 os stBid look ss _ _ _ _ _ _ _ hs hpre _ _ _ _ _ _ _
  exact ⟨hLv s0 n r r' m m6 os stBid look ss hs hpre, hI2 s0 n r r' m m6 os stBid look ss hs hpre⟩

/-- `deflate_slow` against the frozen types with the else-arm facts split into their three gaps. -/
noncomputable def dbG6_deflateSlowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hPrev : dbP6_SlowPrevArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hLv : dbG6_SlowLevelClause prog gEnv m0 os0)
    (hI2 : dbG6_ElseI2Slack prog gEnv m0 os0)
    (hA2 : dbA2_SlowNarrow prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (dbTF_SlowPreOld prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  dbG5_deflateSlowSpec h userExt insInv insMeas hH hfw hLmEff hPrev hMa (dbG6_elseFacts_of hLv hI2) hA2

/-- G7: `deflate_slow` with G6's `hLm` (`dbG6_ElseLmFacts`) discharged: the three facts are now carried
by `dbG2_SlowElseChainW` (from `dbP6_SlowPostLm` and the `longest_match` post's `prevLen < r` distance
clause, `dbG7_LmDist`; the arm split gives `prev_length < match_length` whenever `3 ≤ match_length`). -/
noncomputable def dbG7_deflateSlowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hPrev : dbP6_SlowPrevArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hLv : dbG6_SlowLevelClause prog gEnv m0 os0)
    (hI2 : dbG6_ElseI2Slack prog gEnv m0 os0)
    (hA2 : dbA2_SlowNarrow prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (dbTF_SlowPreOld prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  dbG6_deflateSlowSpec h userExt insInv insMeas hH hfw hLmEff hPrev hMa hLv hI2 hA2

end Zlib.Proof
