import Zlib.Proof.Inflate.Main.PostMem

/-!
# `Zlib.Proof.InflateMainPostRest` — `hrest` (statements 31..34) from `hmidQ`

`ifp_hrest` discharges the `hrest` input of `if_leave_tail_ofG` / `if_main_tail_epi` for an
`IfRetKG` continuation from `hmidQ`: statements 31..32 (`UPDATE_CHECK`, `strm->data_type = …`)
end in a memory satisfying `IfPostQ` (the facts `ifp_post_of` consumes, witness `ctx.iw`) or
`IfPostDirect` (the post itself, for paths where `updatewindow` allocated the window).  The
final post is then `ifp_post_of` + `ifp_ret_clauses`.

## FROZEN-SPEC CORRECTIONS REQUESTED

Line numbers: `Zlib/Code/inflate.c.lean`, `Zlib/Code/inffast.c.lean`, `Zlib/Code/inftrees.c.lean` (patched DSL sources).
Each item gives the predicate, the clause (Lean), why it holds of the C code, and what it discharges.

* **G1** — `InflateStateInv` (Invariant.lean), new conjunct (or in `InflatePre`, as `InflatePreL` does):
  `readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "mode" = some 16180 →
     readIntField? tags m (.ptr iw.stBid 0) "inflate_state" "last" = some 0`
  Why: only `inflateResetKeep` stores `HEAD` and it stores `last = 0` with it; `inflate` leaves
  HEAD only by consuming input or with `last` untouched; no other entry point writes `last` while
  in HEAD (`inflateSync` moves to TYPE, `inflatePrime` writes `hold`/`bits`).
  Discharges: `IfCtx.hheadLast` (prologue), i.e. `InflatePreL`'s extra conjunct.
* **G3** — none (precision only; handled in the CODELENS case split).
* **G5** — `InflatePre` (FrozenSpecs.lean ~2852): replace the last conjunct
  `∀ hd, readField? … "head" = some hd → hd = .null` by the contract's header facts
  `∀ hd, readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "head" = some hd →
     IfHeadContract prog.tags iw strmPtr nextIn nextOut availIn availOut m hd`
  (`InflatePreG`), and `InflatePost` / `FrozenInflatePost` by `InflatePostG` / `FrozenInflatePostG`
  (InflateMainPost.lean: `head` read at exit = at entry; header blocks `IfHeadBlk` in
  `FramePreserved`, `StackPostPreserved` and the touched-block clause).  Why: `inflate` never stores
  `state->head` and writes only into `*head` and its `extra`/`name`/`comment` buffers
  (Inflate.lean HEAD…HCRC arms).  Discharges: the header arms (header agent), `IfCtx.hheadC`.
* **G7** — `FrozenInflatePost`: conjoin `InflateMsgFresh prog m args m'` (InflateMainEnv.lean),
  i.e. use `FrozenInflatePostLG`.  Why: every `strm->msg = "…"` in `inflate` assigns a string
  literal, whose evaluation allocates a fresh read-only global block.  Discharged by `ifp_msgFresh`.
* **G8** — `FrozenInflateFastPost` (FrozenSpecs.lean ~761), BAD clause: add freshness
  `(mode' = 16209 → ∃ mb blk, readField? … m' (.ptr sb soff) "z_stream_s" "msg" = some (.ptr mb 0) ∧
     m'.blocks mb = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧ (m.blocks mb).isNone = true)`.
  Why: Inffast.lean 182/219/233/306 assign string literals only.  Discharges `IfMsgOk` after the
  `inflate_fast` call (LEN arm).
* **G26–G28** — none (internal; closed: `IfLeaveFacts`, `IfFrame.head_meta`).
* **G29b** — no frozen change beyond G8.  The `CString` fact for `inflate_fast`'s message is already
  in `InflateFastPost` (`mode' = 16209 → … msg = .null ∨ CString m' msg`); for `inflate`'s own
  literals it comes from the allocation (`strlenAt_alloc_strLit` / the byte function of the
  `strLit` block, `getD 0` past the end).  `InitLibzAllProps` / `ZErrmsgReady` only cover the
  `z_errmsg` table, not these literals.  Remaining work is internal: `IfMsgOk`'s fresh disjunct must
  carry the block-level NUL byte (touches `InflateMainHeadRest` / `HeadSet` / `HeadDone` / `Head`).
* **G30** — withdrawn (my earlier report was wrong: `InflateFastPost` does state `CString`).
* **G31** — `FrozenInflateFastPost`: add
  `readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some availOut →
     m'.blocks ob = m.blocks ob`
  (the `availOut` bound in the existential being the entry `avail_out`).  NOT "only
  `[next_out, next_out')` is written": in this patched build `copy_back` (Inffast.lean 31–70) writes
  in 8/16-byte chunks and can overrun the final `out` by up to 15 bytes (still inside
  `[next_out, next_out + avail_out)`, which the current `LocalEffect` range already states).  What
  is true: a write happens only when at least one output byte is produced (`*out++` lines 130–328,
  `copy_back` only for a match of length ≥ 3), so `avail_out' = avail_out` implies the output block
  is unchanged.  Internally the loop must also carry `left = avail_out₀ → output block unchanged`
  (stored copy and `*put++` always decrement `left`).  Discharges the `out` part of `hgS` (`if_main_tail_epi`).
* **G32** — `FrozenUpdatewindowPost` (FrozenSpecs.lean ~2811): replace
  `LocalEffect m m' os os' [] mb alloced (fun _ => False) ∧ (∀ b, mb b → b ∈ iw.ownedList)` by
  `LocalEffect m m' os os' [(iw.stBid, 72, 84), (iw.stBid, 88, 96)] mb alloced (fun _ => False) ∧
     (∀ b, mb b → iw.win? = some b)`.
  Why: `updatewindow` (Inflate.lean 180–215) writes only `state->window` (offset 88, when NULL),
  `state->wsize` (72), `state->whave` (76), `state->wnext` (80), and bytes of the window block
  (`zmemcpy` into `state->window`); everything else in `inflate_state` (`head` at 56, `mode`,
  `check`, `flags`, …) is preserved, also on the `return 1` path.  Discharges `hgU` and `hgUf` (`if_main_tail_epi`).
* **G33** — none in the frozen posts: the window-allocation footprint is already the `alloced`
  clause (fresh heap rw block, `iw'.win? = some b`, absent from `m0`, `≠ errno`, `∉ ownedList`)
  and `InflatePostG`'s `win?` disjunct.  Internal: an `IfFrame` variant whose `new_ok` admits that
  block (`hdir` of `if_main_tail_epi`).
* **G40** (third agent) — `FrozenInflateTablePost` for `type = CODES` with `*bits = 7` and all 19
  `lens ≤ 7`, `ret = 0`: `*bits' = L ≤ 7`, `*table' = *table + used` with `used ≤ 128`, and
  `CodeTableValid prog.tags m' (old *table) L used false` (statement as `TlG40`,
  InflateMainTblPost.lean 98–115).  Why: inftrees.c clamps `root` to `max ≤ 7`, so no sub-tables
  are built and `used = 1 << root ≤ 128`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

/-- The tail state of the epilogue (after the totals) with memory `m`. -/
def ifTailSt (ctx : IfCtx) (rv : IfRegs) (m : Mem) (os : OSState) : SymState :=
  { regs := mkIfRegs ctx (tailRegs rv), stack := ctx.stkEnv, mem := m, os := os }

/-- Facts at the end of statement 32 that `ifp_post_of` needs (window unchanged). -/
structure IfPostQ (ctx : IfCtx) (rv : IfRegs) (m : Mem) (os : OSState) : Prop where
  frame : IfFrame ctx m os
  inv : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw
  msg : IfMsgOk ctx m
  str : IfMsgStrE ctx m
  rni : readField? ctx.prog.tags m ctx.strm "z_stream_s" "next_in" = some rv.next
  rai : readNatField? ctx.prog.tags m ctx.strm "z_stream_s" "avail_in" = some rv.have_
  rno : readField? ctx.prog.tags m ctx.strm "z_stream_s" "next_out" = some rv.put
  rao : readNatField? ctx.prog.tags m ctx.strm "z_stream_s" "avail_out" = some rv.left
  ib : IfInBuf ctx m rv.have_ rv.next
  ob : IfOutBuf ctx m rv.left rv.put
  ti : ∃ ti, readNatField? ctx.prog.tags m ctx.strm "z_stream_s" "total_in" = some ti
  to_ : ∃ to_, readNatField? ctx.prog.tags m ctx.strm "z_stream_s" "total_out" = some to_
  acc : StreamAccumulatorsInit ctx.prog.tags ctx.mIn ctx.strm →
    StreamAccumulatorsInit ctx.prog.tags m ctx.strm
  head : readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
    readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head"
  win : ∀ wb, ctx.iw.win? = some wb → PreservesBlockMeta ctx.mIn m wb
  out : ∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ rv.left < ctx.availOut0 →
    m.blocks b = ctx.mIn.blocks b
  stm : StBlockMeta m ctx.iw.stBid
  sbal : ∃ sblk, m.blocks ctx.sb = some sblk ∧ Mem.isAligned sblk ctx.soff 8 = true
  /-- B3: no output and an empty entry window keep `wsize = 0`. -/
  ws : rv.left = ctx.availOut0 →
    readNatField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "wsize" = some 0 →
    readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "wsize" = some 0

/-- B3 at the loop exit: `wsize` is the entry `wsize` (`IfLeaveFacts`). -/
theorem ifq_ws_of {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hc : IfCore ctx rv sf sv s) (hlf : IfLeaveFacts ctx rv sf s.mem) :
    rv.left = ctx.availOut0 →
    readNatField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "wsize" = some 0 →
    readNatField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "wsize" = some 0 := by
  intro _ h0
  have e : ctx.wsize0 = 0 := by
    have h := ctx.hwsize0; rw [h0] at h; injection h with h; exact h.symm
  have hrd := hc.state_at (72, 4, .int .u32, fun sf => .int .u32 sf.wsize) (by simp [ifFieldTable])
  have hn : readNatField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "wsize" =
      some sf.wsize.toNat := by
    unfold readNatField?
    rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl, readField?_state_eq (ctx := ctx) (fld := "wsize")]
    dsimp only at hrd ⊢
    rw [hrd]; rfl
  rw [hn, hlf.2.1, e]

/-- The post itself at `return ret;` (used for paths outside `IfPostQ`). -/
def IfPostDirect (ctx : IfCtx) (kp : ContPost) (rv : IfRegs) (m : Mem) (os : OSState) : Prop :=
  ∀ r r' : BitVec 32, rv.ret = .int .i32 r →
    (IfBufErr ctx (tailRegs rv) r → r'.toInt = -5) → (¬ IfBufErr ctx (tailRegs rv) r → r' = r) →
    kp.onReturn (.int .i32 r') (ifTailSt ctx rv m os).exitFn os

theorem ifp_hrest {ctx : IfCtx} {strict : Bool} {kp : ContPost} (hR : IfRetKG ctx kp)
    (hmidQ : ∀ s rv sf sv m' os' mF, IfCore ctx rv (restoreFields rv sf) sv s → IfRetOk ctx rv →
      InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw → IfMsgOk ctx s.mem →
      IfRestored ctx rv s.mem → IfLeaveFacts ctx rv (restoreFields rv sf) s.mem →
      (∀ r : BitVec 32, rv.ret = .int .i32 r → r.toInt = 1 → ctx.mode0 = M_HEAD → ctx.bits0 = 0 →
        rv.have_ < ctx.availIn0) →
      ((m' = s.mem ∧ os' = s.os ∧ ¬ IfWinCond ctx rv (restoreFields rv sf)) ∨
        (IfWinCond ctx rv (restoreFields rv sf) ∧
          FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 0) m' os')) →
      (∃ m1 m2, MemMutRange m' m1 ctx.sb (ctx.soff.toInt.toNat + 16) (ctx.soff.toInt.toNat + 16 + 8) ∧
        MemMutRange m1 m2 ctx.sb (ctx.soff.toInt.toNat + 40) (ctx.soff.toInt.toNat + 40 + 8) ∧
        MemMutRange m2 mF ctx.iw.stBid 48 (48 + 8)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 a)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 a)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.iw.stBid (Int64.ofNat 48) (.int .u64) = some (.int .u64 a)) →
      ∀ J : SymState → Prop,
        (∀ m'', IfPostQ ctx rv m'' os' ∨ IfPostDirect ctx kp rv m'' os' → J (ifTailSt ctx rv m'' os')) →
        vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32)
          { ifLeaveK kp.onReturn with normal := J } (ifTailSt ctx rv mF os') ((ifLeaveAnn.drop 7).take 2)) :
    ∀ s rv sf sv m' os' mF, IfCore ctx rv (restoreFields rv sf) sv s → IfRetOk ctx rv →
      InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw → IfMsgOk ctx s.mem →
      IfRestored ctx rv s.mem → IfLeaveFacts ctx rv (restoreFields rv sf) s.mem →
      (∀ r : BitVec 32, rv.ret = .int .i32 r → r.toInt = 1 → ctx.mode0 = M_HEAD → ctx.bits0 = 0 →
        rv.have_ < ctx.availIn0) →
      ((m' = s.mem ∧ os' = s.os ∧ ¬ IfWinCond ctx rv (restoreFields rv sf)) ∨
        (IfWinCond ctx rv (restoreFields rv sf) ∧
          FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 0) m' os')) →
      (∃ m1 m2, MemMutRange m' m1 ctx.sb (ctx.soff.toInt.toNat + 16) (ctx.soff.toInt.toNat + 16 + 8) ∧
        MemMutRange m1 m2 ctx.sb (ctx.soff.toInt.toNat + 40) (ctx.soff.toInt.toNat + 40 + 8) ∧
        MemMutRange m2 mF ctx.iw.stBid 48 (48 + 8)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 a)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 a)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.iw.stBid (Int64.ofNat 48) (.int .u64) = some (.int .u64 a)) →
      vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32)
        (ifLeaveK kp.onReturn) { regs := mkIfRegs ctx (tailRegs rv), stack := ctx.stkEnv, mem := mF, os := os' }
        ifLeaveRest := by
  intro s rv sf sv m' os' mF hc hok hinv hmsg hres hlf hhd hupd hch hrd1 hrd2 hrd3
  have hok' := hok
  obtain ⟨r, hr, _, _⟩ := hok'
  have hin32 : (tailRegs rv).in_ < 2 ^ 32 := by
    have h1 := hc.in_eq; have h2 := hc.in_lt; show rv.in_ - rv.have_ < _; omega
  have hout32 : (tailRegs rv).out < 2 ^ 32 := by
    have h1 := hc.out_le; have h2 := hc.out_lt; show rv.out - rv.left < _; omega
  refine if_leave_rest_of (s := ifTailSt ctx rv mF os') (rv := tailRegs rv) (r := r)
    (Q := fun m'' => IfPostQ ctx rv m'' os' ∨ IfPostDirect ctx kp rv m'' os') rfl hr hin32 hout32
    (fun J hJ => hmidQ s rv sf sv m' os' mF hc hok hinv hmsg hres hlf hhd hupd hch hrd1 hrd2 hrd3 J hJ) ?_
  intro m'' r' hq h1 h2
  rcases hq with hq | hd
  · obtain ⟨hR1, hR2, hR3, _⟩ := ifp_ret_clauses hok hr hc.in_eq hc.left_le hc.out_le
      (fun h1 hm hb => hhd r hr h1 hm hb) h1 h2
    exact hR _ _ _ (ifp_post_of (s := ifTailSt ctx rv m'' os') rfl hq.frame hq.inv hq.msg hq.str.toStr
      hq.rni hq.rai hq.rno hq.rao hq.ib hq.ob hq.ti hq.to_ hq.acc hq.head hq.win hq.out
      hR1 hR2 (fun hm hb h => hR3 hm hb h) hq.ws)
  · exact hd r r' hr h1 h2

end Zlib.Proof.InflateMain
