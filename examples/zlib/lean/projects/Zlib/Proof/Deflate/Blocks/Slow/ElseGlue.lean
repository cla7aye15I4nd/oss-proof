import Zlib.Proof.Deflate.Blocks.Slow.Else
import Zlib.Proof.Deflate.Blocks.EmitIns
import Zlib.Proof.Deflate.Blocks.Slow.S1

/-!
# `deflate_slow` else arm: loop-invariant plumbing (`Zlib.Proof.DeflateBlocksSlowElseGlue`)

`SlowElseGlue` (X5) is NOT provable as stated: `SlowElsePre` relates the pre-insert memory `m` and the
arm's start memory `m6` only through the `SlowInsRel` existential (to some `m3`, unrelated to `m6`) and
two reads at `m6`, so nothing is known about the invariant at `m6`/`m7`; it also lacks the `hash_head`
register type needed for `ScratchTyped`. This file

* states the precise pre-state `SlowElsePre2` (= `SlowElsePre` + the `hash_head` register type + the
  explicit memory chain `m →(INSERT_STRING)→ m3 →(prev_length, prev_match, match_length := 2)→ m5
  →(longest_match effect on match_start / match_length)→ m6`, recorded in `SlowElseChain`);
* isolates the memory-level content as `SlowElseMemObl` (the invariant lemma "one insert at the old
  `strstart` + advance by 1 + no symbol + `match_available := 1`", its `DeflateBlockStep`, the lazy-state
  facts (`SlowLazyExtra`, which for the new `match_start` needs the `longest_match` distance bound — M13)
  and the head bound `FastHeadBound` (M11, horizon `strstart + lookahead` unchanged));
* proves all the remaining register / measure / `BlockPostComposes` / `ScratchTyped` plumbing:
  `slowElseGlue2_of` and `slowElseArmVCS2_of` (the arm's VC from `SlowElsePre2`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- The explicit memory chain from the pre-insert memory `m` to the arm's start memory `m6`. -/
def SlowElseChain (prog : Prog) (m m6 : Mem) (stBid : BlockId) (look ss : Nat) : Prop :=
  ∃ (hv : Nat) (m3 m5 : Mem) (pl pm ml6 ms6 : Nat),
    SlowInsRel prog m stBid look ss hv m3 ∧
    BlkMut m3 m5 stBid (fun i => (160 ≤ i ∧ i < 168) ∨ (184 ≤ i ∧ i < 188)) ∧
    Sem.readVal prog.tags m5 stBid (Int64.ofNat 184) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 pl)) ∧
    Sem.readVal prog.tags m5 stBid (Int64.ofNat 164) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 pm)) ∧
    BlkMut m5 m6 stBid (fun i => (160 ≤ i ∧ i < 164) ∨ (176 ≤ i ∧ i < 180)) ∧
    Sem.readVal prog.tags m6 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ml6)) ∧
    Sem.readVal prog.tags m6 stBid (Int64.ofNat 176) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ms6)) ∧
    ml6 ≤ look

/-- The precise pre-state of the else arm. -/
def SlowElsePre2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat)
    (r r' : RegEnv) (m m6 : Mem) (os : OSState) (stBid : BlockId) (look ss : Nat) : Prop :=
  SlowElsePre prog gEnv m0 os0 s0 n r r' m m6 os stBid look ss ∧
  (∃ v, r'.lookup "hash_head" = some (v, ipTy)) ∧ (∃ v0, s0.regs.lookup "hash_head" = some (v0, ipTy)) ∧
  SlowElseChain prog m m6 stBid look ss

/-- The memory-level effect needed after the arm (relative to the pre-insert memory `m`). -/
def SlowElseStep (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m m7 : Mem) (os : OSState)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look : Nat) : Prop :=
  DeflateSlowPre2 prog gEnv m0 os0 m7 os [.ptr stBid 0, .int .i32 flush] ∧
  DeflateBlockStep prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m7 ∧
  readNatField? prog.tags m7 (.ptr stBid 0) "internal_state" "lookahead" = some (look - 1) ∧
  (∀ sb soff, readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
    readField? prog.tags m7 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    readNatField? prog.tags m7 (.ptr sb soff) "z_stream_s" "avail_in" =
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in") ∧
  ∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv m7 (.ptr sb soff) dw →
    SlowLazyExtra prog.tags m7 dw ∧ FastHeadBound prog.tags m7 dw

/-- Narrowed: the memory-level invariant re-establishment after the else arm. -/
def SlowElseMemObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (n : Nat) (r r' : RegEnv) (m m6 m7 : Mem) (os : OSState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (look ss : Nat),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    SlowElsePre2 prog gEnv m0 os0 s0 n r r' m m6 os stBid look ss →
    BlkMut m6 m7 stBid (fun i => (168 ≤ i ∧ i < 172) ∨ (172 ≤ i ∧ i < 176) ∨ (180 ≤ i ∧ i < 184)) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat 168) (.int .i32) = some (.int .i32 1) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (ss + 1))) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat 180) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (look - 1))) →
    SlowElseStep prog gEnv m0 os0 m m7 os stBid flush look

/-- `SlowElseGlue` with the precise pre-state. -/
def SlowElseGlue2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (n : Nat) (r r' : RegEnv) (m m6 m7 : Mem) (os : OSState) (stBid : BlockId) (look ss : Nat),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    SlowElsePre2 prog gEnv m0 os0 s0 n r r' m m6 os stBid look ss →
    BlkMut m6 m7 stBid (fun i => (168 ≤ i ∧ i < 172) ∨ (172 ≤ i ∧ i < 176) ∨ (180 ≤ i ∧ i < 184)) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat 168) (.int .i32) = some (.int .i32 1) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (ss + 1))) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat 180) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (look - 1))) →
    blockLoopMeas prog.tags { regs := r', stack := [], mem := m7, os := os } < n ∧
    slowLoopInvS prog gEnv m0 os0 s0 (blockLoopMeas prog.tags { regs := r', stack := [], mem := m7, os := os })
      { regs := r', stack := [], mem := m7, os := os }

theorem slowElseGlue2_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hM : SlowElseMemObl prog gEnv m0 os0) : SlowElseGlue2 prog gEnv m0 os0 := by
  intro s0 n r r' m m6 m7 os stBid look ss hl1 hpre2 hbm hrd1 hrd2 hrd3
  obtain ⟨hpre, ⟨vh, hhr'⟩, ⟨vh0, hh0⟩, _⟩ := id hpre2
  obtain ⟨hmid, hlk, _, hlen, hr', _, _, _, _, hlk1, _⟩ := hpre
  obtain ⟨hos, hstk, hregs, ⟨vbf, hbf⟩, stBid', flush, hl1', hl2, hpreM, hcomp, _, hmeas, _, hty, _⟩ := hmid
  rw [hl1] at hl1'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hl1'
  subst hl1'
  dsimp only at hos hstk hregs hbf hpreM hcomp hmeas hty
  obtain ⟨hpre7, hstep, hlk7, hstrm7, hext7⟩ := hM s0 n r r' m m6 m7 os stBid flush look ss hl1 hl2 hpre2 hbm hrd1 hrd2 hrd3
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hs_r' : r'.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hr' "s" (by decide)).trans hs_r
  -- the measure
  have hpreM0 := hpreM
  rcases hpreM with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _, _, _, _, _, _, _, _, _, _, _, r_ai, _, _, _, _, _, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  have hstrm := hinv.1.2.2.2.2.2.2.2.1
  obtain ⟨hstrm7', hai7⟩ := hstrm7 sb soff hstrm
  have hmeasE : blockLoopMeas prog.tags { regs := r, stack := [], mem := m, os := os } = look + aI :=
    blockLoopMeas_eq hs_r hlk hstrm r_ai
  have hmeas7 : blockLoopMeas prog.tags { regs := r', stack := [], mem := m7, os := os } = (look - 1) + aI :=
    blockLoopMeas_eq hs_r' hlk7 hstrm7' (hai7.trans r_ai)
  refine ⟨by omega, hos, hstk, fun x hx => ?_, ⟨vbf, ?_⟩, dw.stBid, flush, hl1, hl2, hpre7,
    slowBlockPostComposes_step hcomp (hos ▸ hpreM0) (hos ▸ hstep), rfl, fun x hx => ?_, hext7⟩
  · by_cases hxh : x = "hash_head"
    · subst hxh; exact absurd (by decide) hx
    · exact (hr' x hxh).trans (hregs x hx)
  · exact (hr' "bflush" (by decide)).trans hbf
  · simp only [fastScratch, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · obtain ⟨v, t, v0, h1, h2⟩ := hty "bflush" (by decide)
      exact ⟨v, t, v0, (hr' _ (by decide)).trans h1, h2⟩
    · exact ⟨vh, ipTy, vh0, hhr', hh0⟩

/-- The else-arm obligation over the precise pre-state. -/
def SlowElseArmVCS2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (s0 : SymState) (n : Nat) (r r' : RegEnv) (m m6 : Mem) (os : OSState)
    (stBid : BlockId) (look ss : Nat),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    SlowElsePre2 prog gEnv m0 os0 s0 n r r' m m6 os stBid look ss →
    (∀ s2, blockLoopMeas prog.tags s2 < n →
      slowLoopInvS prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.normal s2) →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy K
      { regs := r', stack := [], mem := m6, os := os } slowElseBlk

theorem slowElseArmVCS2_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (hM : SlowElseMemObl prog gEnv m0 os0) :
    SlowElseArmVCS2 prog gEnv m0 os0 userExt ffw ftfb ffp flm := by
  intro K s0 n r r' m m6 os stBid look ss hl1 hpre2 hN
  have hpre20 := hpre2
  obtain ⟨⟨hmid, _, _, _, hr', _, ⟨sblk, hsb, hrw, hsz, hba⟩, hss, hlk, hlk1, hlk32⟩, _⟩ := hpre2
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hmid.2.2.1 "s" (by decide)).trans hl1
  have hs_r' : r'.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hr' "s" (by decide)).trans hs_r
  refine slow_else_vc h hs_r' hsb hrw hsz hba hss hlk hlk1 hlk32 (fun m7 hbm hrd1 hrd2 hrd3 => ?_)
  obtain ⟨hlt, hinv⟩ := slowElseGlue2_of hM s0 n r r' m m6 m7 os stBid look ss hl1 hpre20 hbm hrd1 hrd2 hrd3
  exact hN _ hlt hinv

end Zlib.Proof
