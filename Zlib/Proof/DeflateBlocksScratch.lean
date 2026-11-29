import Zlib.Proof.DeflateBlocksFastS1
import Zlib.Proof.DeflateBlocksRleRest

/-!
# Loop invariants with scratch registers (`Zlib.Proof.DeflateBlocksScratch`)

`blockLoopInv` freezes every register but `bflush`. `deflate_rle` assigns `prev`, `scan`, `strend` and
`deflate_fast` assigns `hash_head` in the loop body, so their loop invariants must leave these free.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- Every scratch register exists, with its declared (loop-entry) type. -/
def ScratchTyped (sc : List String) (s0 s : SymState) : Prop :=
  ∀ x, x ∈ sc → ∃ v t v0, s.regs.lookup x = some (v, t) ∧ s0.regs.lookup x = some (v0, t)

theorem scratchTyped_set {sc : List String} {s0 : SymState} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {stk' : Env} {m' : Mem} {os' : OSState} {x0 : String} {v v' : Val} {t : CTy}
    (hty : ScratchTyped sc s0 { regs := r, stack := stk, mem := m, os := os })
    (hx0 : r.lookup x0 = some (v', t)) :
    ScratchTyped sc s0 { regs := r.set x0 v t, stack := stk', mem := m', os := os' } := by
  intro x hx
  obtain ⟨v1, t1, v0, h1, h2⟩ := hty x hx
  by_cases hxe : x = x0
  · subst hxe
    rw [hx0] at h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨_, rfl⟩ := h1
    exact ⟨v, t, v0, RegEnv.lookup_set_eq _ hx0, h2⟩
  · exact ⟨v1, t1, v0, (RegEnv.lookup_set_ne r _ _ (Ne.symm hxe)).trans h1, h2⟩

/-- (M19) The extra margins `deflate_fast` needs at its mid-loop state: `strstart + 260 ≤ high_water`
once `2 ≤ lookahead`, and `strstart + 262 ≤ window_size`. -/
def HWOkExtra (tags : TypeEnv) (m : Mem) (stBid : BlockId) : Prop :=
  ∃ ss hw, readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
    readNatField? tags m (.ptr stBid 0) "internal_state" "high_water" = some hw ∧
    (∀ look, readNatField? tags m (.ptr stBid 0) "internal_state" "lookahead" = some look →
      2 ≤ look → ss + 260 ≤ hw) ∧
    (∀ ws, readNatField? tags m (.ptr stBid 0) "internal_state" "window_size" = some ws → ss + 262 ≤ ws)

/-- The window is initialized up to `strstart + MAX_MATCH` (what the run-length scan and
`longest_match` read): `strstart + 259 ≤ high_water`. -/
def HWOk (tags : TypeEnv) (m : Mem) (stBid : BlockId) : Prop :=
  ∃ ss hw, readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
    readNatField? tags m (.ptr stBid 0) "internal_state" "high_water" = some hw ∧ ss + 259 ≤ hw

/-- `HWOk`, plus (for `deflate_fast` only) `HWOkExtra`. -/
def HWOkS (sc : List String) (tags : TypeEnv) (m : Mem) (stBid : BlockId) : Prop :=
  HWOk tags m stBid ∧ (sc = ["bflush", "hash_head"] → HWOkExtra tags m stBid)

theorem hwOk_of_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {look : Nat}
    (hp : DeflateFastPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush])
    (hlk : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" = some look)
    (h259 : 259 ≤ look) : HWOk prog.tags m stBid := by
  rcases hp with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8,
    w9, w10, w11, w12, w13, w14, w15, _hh,
    bsS, mlS, pmS, maS, ssS, msS, lkS, plS, mcS, mlzS, gmS, nmS, insS, slS, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, wb, wbytes⟩
  have el := Option.some.inj (q7.symm.trans hlk)
  exact ⟨ssS, hwS, q5, q15, by omega⟩

theorem hwOk_of_fill {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m1 : Mem} {os os1 : OSState}
    {stBid : BlockId} {look : Nat}
    (hpo : FillWindowPost2 prog gEnv m0 os0 m os [.ptr stBid 0] .void m1 os1)
    (hlk : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "lookahead" = some look)
    (h1 : 1 ≤ look) : HWOk prog.tags m1 stBid := by
  rcases hpo with ⟨⟨⟨_, _, _, sP, strmP, sb, soff, dw, nI, nI', aI, aI', lk, lk', hargs, hsp, hstrm,
    _, _, _, _, _, _, _, _, _, r_lk', _, _, _, _, _, _, _, ⟨str1, hw1, ws, k1, k2, _, _, _, k6⟩, _⟩, _⟩, _⟩
  subst hsp hstrm
  have hst : dw.stBid = stBid := by
    have := (List.cons.inj hargs).1; injection this with e; exact e.symm
  subst hst
  have el := Option.some.inj (r_lk'.symm.trans hlk)
  exact ⟨str1, hw1, k1, k2, k6 (by omega)⟩

theorem hwOkExtra_of_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {look : Nat}
    (hp : DeflateFastPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush])
    (hlk : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" = some look)
    (h262 : 262 ≤ look) : HWOkExtra prog.tags m stBid := by
  rcases hp with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8,
    w9, w10, w11, w12, w13, w14, w15, _hh,
    bsS, mlS, pmS, maS, ssS, msS, lkS, plS, mcS, mlzS, gmS, nmS, insS, slS, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, wb, wbytes⟩
  have el := Option.some.inj (q7.symm.trans hlk)
  refine ⟨ssS, hwS, q5, q15, fun look' hlk' _ => ?_, fun ws hws => ?_⟩
  · have := Option.some.inj (hlk.symm.trans hlk'); omega
  · have := Option.some.inj (w4.symm.trans hws); omega

theorem hwOkExtra_of_fill {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m1 : Mem} {os os1 : OSState}
    {stBid : BlockId}
    (hpo : FillWindowPost2 prog gEnv m0 os0 m os [.ptr stBid 0] .void m1 os1) :
    HWOkExtra prog.tags m1 stBid := by
  rcases hpo with ⟨⟨⟨_, _, _, sP, strmP, sb, soff, dw, nI, nI', aI, aI', lk, lk', hargs, hsp, hstrm,
    _, _, _, _, _, _, _, _, _, r_lk', _, _, _, _, _, _, _, ⟨str1, hw1, ws, k1, k2, k3, k4, k5, k6⟩, _⟩, _⟩, _⟩
  subst hsp hstrm
  have hst : dw.stBid = stBid := by
    have := (List.cons.inj hargs).1; injection this with e; exact e.symm
  subst hst
  refine ⟨str1, hw1, k1, k2, fun look' hlk' h2 => ?_, fun ws' hws => ?_⟩
  · have := Option.some.inj (r_lk'.symm.trans hlk')
    subst this
    omega
  · have := Option.some.inj (k3.symm.trans hws)
    omega

def rleScratch : List String := ["bflush", "prev", "scan", "strend"]
def fastScratch : List String := ["bflush", "hash_head"]

def blockLoopInvS (sc : List String) (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    SymState → Nat → SymState → Prop := fun s0 k s1 =>
  s1.os = s0.os ∧ s1.stack = s0.stack ∧
  (∀ x, x ∉ sc → s1.regs.lookup x = s0.regs.lookup x) ∧
  (∃ v, s1.regs.lookup "bflush" = some (v, .int .i32)) ∧
  ∃ stBid flush,
    s0.regs.lookup "s" = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))) ∧
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) ∧
    DeflateFastPre2 prog gEnv m0 os0 s1.mem s1.os [.ptr stBid 0, .int .i32 flush] ∧
    BlockPostComposes prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush] s1.mem ∧
    k = blockLoopMeas prog.tags s1 ∧ ScratchTyped sc s0 s1

def HuffBreakStateS (sc : List String) (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 s2 : SymState) : Prop :=
  s2.os = s0.os ∧ s2.stack = s0.stack ∧
  (∀ x, x ∉ sc → s2.regs.lookup x = s0.regs.lookup x) ∧
  ∃ stBid flush sb soff,
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) ∧
    DeflateFastPre2 prog gEnv m0 os0 s2.mem s2.os [.ptr stBid 0, .int .i32 flush] ∧
    BlockPostComposes prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush] s2.mem ∧
    readNatField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "lookahead" = some 0 ∧
    readField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    readNatField? prog.tags s2.mem (.ptr sb soff) "z_stream_s" "avail_in" = some 0 ∧
    flush.toInt ≠ 0

def HuffMidS (sc : List String) (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat)
    (s2 : SymState) : Prop :=
  s2.os = s0.os ∧ s2.stack = s0.stack ∧
  (∀ x, x ∉ sc → s2.regs.lookup x = s0.regs.lookup x) ∧
  (∃ v, s2.regs.lookup "bflush" = some (v, .int .i32)) ∧
  ∃ stBid flush,
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) ∧
    DeflateFastPre2 prog gEnv m0 os0 s2.mem s2.os [.ptr stBid 0, .int .i32 flush] ∧
    BlockPostComposes prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush] s2.mem ∧
    (∃ look, readNatField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "lookahead" = some look ∧
      1 ≤ look) ∧
    blockLoopMeas prog.tags s2 = n ∧ HWOkS sc prog.tags s2.mem stBid ∧ ScratchTyped sc s0 s2

def HuffEmittedS (sc : List String) (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat)
    (s2 : SymState) : Prop :=
  s2.os = s0.os ∧ s2.stack = s0.stack ∧
  (∀ x, x ∉ sc → s2.regs.lookup x = s0.regs.lookup x) ∧
  ∃ stBid flush bfv,
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) ∧
    s2.regs.lookup "bflush" = some (.int .i32 bfv, .int .i32) ∧
    dbA1_FastPreO prog gEnv m0 os0 s2.mem s2.os [.ptr stBid 0, .int .i32 flush] ∧
    BlockPostComposes prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush] s2.mem ∧
    blockLoopMeas prog.tags s2 < n ∧
    (bfv.toInt = 0 → DeflateFastPre2 prog gEnv m0 os0 s2.mem s2.os [.ptr stBid 0, .int .i32 flush]) ∧
    (bfv.toInt ≠ 0 →
      (∃ sn, readNatField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "sym_next" = some sn ∧ 0 < sn) ∧
      ∃ lf, readIntField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) ∧
    ScratchTyped sc s0 s2

/-- `deflate_rle` has two loops: `for (;;)` (index 0, `blockLoopInv`) and the run-length
`do {} while (prev == *++scan && ... && scan < strend)` (index 1, given by the caller). -/
def rleAnnCfgS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : AnnConfig where
  loops := fun
    | 0 => some { inv := blockLoopInvS rleScratch prog gEnv m0 os0, meas := blockLoopMeas prog.tags }
    | 1 => some { inv := scanInv, meas := scanMeas }
    | _ => none

def deflateRleAnnS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : AnnStmt :=
  annotateCStmt (rleAnnCfgS prog gEnv m0 os0 scanInv scanMeas) deflateTU_fn_deflate_rle.body

theorem deflateRleAnnS_erase (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) :
    (deflateRleAnnS prog gEnv m0 os0 scanInv scanMeas).erase = deflateTU_fn_deflate_rle.body :=
  erase_annotateCStmt _ _

/-- The remaining VC of `deflate_rle` for a chosen run-length scan invariant / measure. -/
def DeflateRleVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : Prop :=
  vcFn prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm) deflateTU_fn_deflate_rle
    (deflateRleAnnS prog gEnv m0 os0 scanInv scanMeas) (DeflateFastPre2 prog gEnv m0 os0)
    (dbA1_FrozenBlockPostO prog gEnv m0 os0)

noncomputable def deflateRleSpecS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (hvc : DeflateRleVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local (deflateBlocksSpecEnv ffw ftfb ffp flm) deflateTU_fn_deflate_rle
    (deflateRleAnnS prog gEnv m0 os0 scanInv scanMeas) (DeflateFastPre2 prog gEnv m0 os0)
    (dbA1_FrozenBlockPostO prog gEnv m0 os0)
    h.prog_fns_deflate_rle (deflateRleAnnS_erase prog gEnv m0 os0 scanInv scanMeas)
    (by intro p hp; simp [deflateTU_fn_deflate_rle] at hp; rcases hp with rfl | rfl <;> rfl)
    (Or.inl rfl) deflateBlockPost_ext (deflateFastPre2_mono h) deflateBlockPost_stack
    deflateBlockPost_drop hvc

/-- `deflate_fast` has two loops: `for (;;)` (index 0, `blockLoopInv`) and the `max_insert_length` insert loop
`do { strstart++; INSERT_STRING } while (--match_length != 0)` (index 1, given by the caller). -/
def fastAnnCfgS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnConfig where
  loops := fun
    | 0 => some { inv := blockLoopInvS fastScratch prog gEnv m0 os0, meas := blockLoopMeas prog.tags }
    | 1 => some { inv := insInv, meas := insMeas }
    | _ => none

def deflateFastAnnS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  annotateCStmt (fastAnnCfgS prog gEnv m0 os0 insInv insMeas) deflateTU_fn_deflate_fast.body

theorem deflateFastAnnS_erase (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    (deflateFastAnnS prog gEnv m0 os0 insInv insMeas).erase = deflateTU_fn_deflate_fast.body :=
  erase_annotateCStmt _ _

/-- The remaining VC of `deflate_fast` for a chosen run-length scan invariant / measure. -/
def DeflateFastVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  vcFn prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm) deflateTU_fn_deflate_fast
    (deflateFastAnnS prog gEnv m0 os0 insInv insMeas) (DeflateFastPre2 prog gEnv m0 os0)
    (dbA1_FrozenBlockPostO prog gEnv m0 os0)

noncomputable def deflateFastSpecS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hvc : DeflateFastVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local (deflateBlocksSpecEnv ffw ftfb ffp flm) deflateTU_fn_deflate_fast
    (deflateFastAnnS prog gEnv m0 os0 insInv insMeas) (DeflateFastPre2 prog gEnv m0 os0)
    (dbA1_FrozenBlockPostO prog gEnv m0 os0)
    h.prog_fns_deflate_fast (deflateFastAnnS_erase prog gEnv m0 os0 insInv insMeas)
    (by intro p hp; simp [deflateTU_fn_deflate_fast] at hp; rcases hp with rfl | rfl <;> rfl)
    (Or.inl rfl) deflateBlockPost_ext (deflateFastPre2_mono h) deflateBlockPost_stack
    deflateBlockPost_drop hvc


/-- `deflate_rle` with the proved `flush_pending` spec plugged in. -/
noncomputable def deflateRleSpecS_fp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (hvc : DeflateRleVCS prog gEnv m0 os0 userExt ffw ftfb (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateRleSpecS h userExt ffw ftfb (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas hvc

/-- `deflate_fast` with the proved `flush_pending` spec plugged in. -/
noncomputable def deflateFastSpecS_fp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hvc : DeflateFastVCS prog gEnv m0 os0 userExt ffw ftfb (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateFastSpecS h userExt ffw ftfb (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas hvc

end Zlib.Proof
