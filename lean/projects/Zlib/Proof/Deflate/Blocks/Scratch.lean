import Zlib.Proof.Deflate.Blocks.LazyEnv
import Zlib.Proof.Deflate.Blocks.Fast.S1
import Zlib.Proof.Deflate.Blocks.Rle.Rest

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

/-- The hash fields M21 asks `_tr_flush_block`'s post to keep. -/
def dbK3_hashFields : List String := ["head", "prev", "ins_h", "hash_size", "hash_bits", "hash_mask", "hash_shift"]

/-- M21, as a named premise on the `_tr_flush_block` parameter: every post leaves the hash fields unchanged. -/
def dbK3_TfbHash (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState),
    FrozenTrFlushBlockPost prog gEnv m0 os0 m os args ret m' os' →
    ∀ stBid, args.head? = some (.ptr stBid 0) →
    ∀ fld, fld ∈ dbK3_hashFields →
      readField? prog.tags m' (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr stBid 0) "internal_state" fld

/-- M11 at the head block the state points to (same content as `FastM11At`). -/
def dbK3_M11At (tags : TypeEnv) (m : Mem) (stBid : BlockId) : Prop :=
  ∃ (hb : BlockId) (sblk hblk : Block),
    readField? tags m (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0) ∧
    m.blocks stBid = some sblk ∧ sblk.kind = .heap ∧ m.blocks hb = some hblk ∧ hblk.kind = .heap ∧
    ∀ ss look hsize,
      readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some ss →
      readNatField? tags m (.ptr stBid 0) "internal_state" "lookahead" = some look →
      readNatField? tags m (.ptr stBid 0) "internal_state" "hash_size" = some hsize →
      ∀ i < hsize, ∃ hv : BitVec 16,
        Sem.readVal tags m hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
        (hv.toNat = 0 ∨ hv.toNat + 3 ≤ ss + look)

/-- The M11 head clause for the state block `stBid` and head block `hb` (`M11HeadClause` unfolded). -/
def dbK3_Clause (tags : TypeEnv) (m : Mem) (stBid hb : BlockId) : Prop :=
  ∀ ss look hsize,
    readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some ss →
    readNatField? tags m (.ptr stBid 0) "internal_state" "lookahead" = some look →
    readNatField? tags m (.ptr stBid 0) "internal_state" "hash_size" = some hsize →
    ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ hv.toNat + 3 ≤ ss + look)

/-- `fill_window` keeps M11 (definitionally `FillWindowM11`, stated per invariant witness). -/
def dbK3_FillM11 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m : Mem) (os : OSState) (stBid : BlockId) (m1 : Mem) (os1 : OSState),
    FillWindowPost2 prog gEnv m0 os0 m os [.ptr stBid 0] .void m1 os1 →
    (∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      dbK3_Clause prog.tags m dw.stBid dw.headBid) →
    (∀ lv, readIntField? prog.tags m1 (.ptr stBid 0) "internal_state" "level" = some lv → lv ≠ 0) →
    ∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw →
      dbK3_Clause prog.tags m1 dw.stBid dw.headBid

def dbK3_Ante (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  dbK3_FillM11 prog gEnv m0 os0 ∧ dbK3_TfbHash prog gEnv m0 os0

/-- Ghost M11 conjunct of the fast loop predicates (vacuous for rle / huff). -/
def dbK3_G (sc : List String) (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 s2 : SymState)
    (stBid : BlockId) : Prop :=
  sc = fastScratch → dbK3_Ante prog gEnv m0 os0 → dbK3_M11At prog.tags s0.mem stBid →
    dbK3_M11At prog.tags s2.mem stBid


/-- M11 holds outright when `lookahead ≥ 2` (strict-head clause: `hv < strstart`, so `hv + 3 ≤ strstart + 2`). -/
theorem dbK3_m11_of_inv {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness}
    {lvl : Int} {look : Nat}
    (hinv : DeflateStateInv tags gEnv m strmPtr dw)
    (hlvl : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : lvl ≠ 0)
    (hlk : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look) (h2 : 2 ≤ look) :
    dbK3_M11At tags m dw.stBid := by
  obtain ⟨sblk, hsb, hk, _⟩ := hinv.1.2.1
  rcases hinv with ⟨hcore, _, hstrict, _⟩
  rcases hcore.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8,
    w9, w10, w11, w12, w13, w14, w15, hh,
    bsS, mlS, pmS, maS, ssS, msS, lkS, plS, mcS, mlzS, gmS, nmS, insS, slS, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, wb, wbytes⟩
  obtain ⟨_, _, _, _, _, hblk, _, _, _, _, _, _, _, _, _, _, _, _, f6, hmb, k1, _⟩ := hh
  rcases hcore.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨gzidx, method, lastFlush, level, strategy, rg, rm, eme, r3, r5, l1, l2,
    r6, l3, l4⟩
  have elv : level = lvl := Option.some.inj (r5.symm.trans hlvl)
  subst elv
  obtain ⟨matches_, rmt⟩ : ∃ mt, readNatField? tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt := by
    rcases hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, mt, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, rmt, _⟩
    exact ⟨mt, rmt⟩
  refine ⟨dw.headBid, sblk, hblk, f6, hsb, hk, hmb, k1, fun ss look' hsize hss hlk' hhs i hi => ?_⟩
  have el : look' = look := Option.some.inj (hlk'.symm.trans hlk)
  subst look'
  have ess : ssS = ss := Option.some.inj (q5.symm.trans hss)
  subst ess
  obtain ⟨hh1, _⟩ := hstrict.1 level matches_ hsize wsize ssS insS r5 rmt hhs w2 q5 q13
  obtain ⟨hv, hrd, hc⟩ := hh1 (Or.inl hlvl0) i hi
  exact ⟨hv, hrd, by omega⟩

/-- M11 transfers along a step that keeps the head pointer, the head block, `hash_size` and
`strstart + lookahead` (or raises the horizon), and keeps the state block a heap block. -/
theorem dbK3_m11_of_frame {tags : TypeEnv} {m m' : Mem} {stBid : BlockId}
    (h : dbK3_M11At tags m stBid)
    (hhd : readField? tags m' (.ptr stBid 0) "internal_state" "head" =
      readField? tags m (.ptr stBid 0) "internal_state" "head")
    (hhs : readField? tags m' (.ptr stBid 0) "internal_state" "hash_size" =
      readField? tags m (.ptr stBid 0) "internal_state" "hash_size")
    (hT : ∀ ss look ss' look', readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some ss →
      readNatField? tags m (.ptr stBid 0) "internal_state" "lookahead" = some look →
      readNatField? tags m' (.ptr stBid 0) "internal_state" "strstart" = some ss' →
      readNatField? tags m' (.ptr stBid 0) "internal_state" "lookahead" = some look' → ss + look ≤ ss' + look')
    (hreads : ∃ ss look, readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
      readNatField? tags m (.ptr stBid 0) "internal_state" "lookahead" = some look)
    (hblk : ∀ hb, readField? tags m (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0) →
      m'.blocks hb = m.blocks hb)
    (hst : ∀ sblk, m.blocks stBid = some sblk → sblk.kind = .heap →
      ∃ sblk', m'.blocks stBid = some sblk' ∧ sblk'.kind = .heap) :
    dbK3_M11At tags m' stBid := by
  obtain ⟨hb, sblk, hblk0, hhd0, hsb, hk, hhb, hk2, hm⟩ := h
  obtain ⟨sblk', hsb', hk'⟩ := hst sblk hsb hk
  have hbe := hblk hb hhd0
  refine ⟨hb, sblk', hblk0, hhd.trans hhd0, hsb', hk', hbe.trans hhb, hk2, fun ss' look' hsize hss' hlk' hhs' i hi => ?_⟩
  obtain ⟨ss, look, q1, q2⟩ := hreads
  have hle := hT ss look ss' look' q1 q2 hss' hlk'
  have hhs0 : readNatField? tags m (.ptr stBid 0) "internal_state" "hash_size" = some hsize := by
    unfold readNatField? at hhs' ⊢; rw [← hhs]; exact hhs'
  obtain ⟨hv, hrd, hc⟩ := hm ss look hsize q1 q2 hhs0 i hi
  refine ⟨hv, by rw [readVal_eq_of_blocks_eq tags hbe]; exact hrd, ?_⟩
  rcases hc with h0 | h3
  · exact Or.inl h0
  · right; omega


/-- The return-side ghost: M11 at the function entry memory gives M11 at the returned memory. -/
def dbK3_GM (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (me m' : Mem) (stBid : BlockId) : Prop :=
  dbK3_Ante prog gEnv m0 os0 → dbK3_M11At prog.tags me stBid → dbK3_M11At prog.tags m' stBid

theorem dbK3_head_of_inv {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m strmPtr dw) :
    readField? tags m (.ptr dw.stBid 0) "internal_state" "head" = some (.ptr dw.headBid 0) := by
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhash, _⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, f6, _⟩ := hhash
  exact f6

theorem dbK3_m11_of_clause {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m strmPtr dw) (hc : dbK3_Clause tags m dw.stBid dw.headBid) :
    dbK3_M11At tags m dw.stBid := by
  obtain ⟨sblk, hsb, hk, _⟩ := hinv.1.2.1
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhash, _⟩
  obtain ⟨_, _, _, _, _, hblk, _, _, _, _, _, _, _, _, _, _, _, _, f6, hmb, k1, _⟩ := hhash
  exact ⟨dw.headBid, sblk, hblk, f6, hsb, hk, hmb, k1, hc⟩

theorem dbK3_clause_of_m11 {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m strmPtr dw) (h : dbK3_M11At tags m dw.stBid) :
    dbK3_Clause tags m dw.stBid dw.headBid := by
  obtain ⟨hb, _, _, hhd, _, _, _, _, hcl⟩ := h
  have e1 := Option.some.inj (hhd.symm.trans (dbK3_head_of_inv hinv))
  injection e1 with e2
  subst e2
  exact hcl

/-- M11 along a step of the state with a known witness: head field, `hash_size` and the head block kept,
the horizon `strstart + lookahead` not decreasing. -/
theorem dbK3_m11_frameD {tags : TypeEnv} {gEnv : Env} {m m' : Mem} {strmPtr : Val} {dw : DeflateWitness}
    {ss look ss' look' : Nat}
    (hinv : DeflateStateInv tags gEnv m strmPtr dw) (h : dbK3_M11At tags m dw.stBid)
    (hhd : readField? tags m' (.ptr dw.stBid 0) "internal_state" "head" =
      readField? tags m (.ptr dw.stBid 0) "internal_state" "head")
    (hhs : readField? tags m' (.ptr dw.stBid 0) "internal_state" "hash_size" =
      readField? tags m (.ptr dw.stBid 0) "internal_state" "hash_size")
    (q1 : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (q2 : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (q1' : readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "strstart" = some ss')
    (q2' : readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "lookahead" = some look')
    (hle : ss + look ≤ ss' + look')
    (hblk : m'.blocks dw.headBid = m.blocks dw.headBid)
    (hst : ∃ sblk : Block, m'.blocks dw.stBid = some sblk ∧ sblk.kind = .heap) :
    dbK3_M11At tags m' dw.stBid := by
  refine dbK3_m11_of_frame h hhd hhs (fun a b c d r1 r2 r3 r4 => ?_) ⟨ss, look, q1, q2⟩ (fun hb hh => ?_)
    (fun _ _ _ => hst)
  · rw [q1, Option.some.injEq] at r1; rw [q2, Option.some.injEq] at r2
    rw [q1', Option.some.injEq] at r3; rw [q2', Option.some.injEq] at r4
    subst r1 r2 r3 r4; exact hle
  · have e := Option.some.inj (hh.symm.trans (dbK3_head_of_inv hinv))
    injection e with e1
    subst e1; exact hblk

theorem dbK3_G_of_ne {sc : List String} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {s0 s2 : SymState}
    {stBid : BlockId} (h : sc ≠ fastScratch) : dbK3_G sc prog gEnv m0 os0 s0 s2 stBid :=
  fun e => absurd e h

theorem dbK3_G_of_mem {sc : List String} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {s0 s1 s2 : SymState}
    {stBid : BlockId} (hg : dbK3_G sc prog gEnv m0 os0 s0 s1 stBid) (he : s2.mem = s1.mem) :
    dbK3_G sc prog gEnv m0 os0 s0 s2 stBid :=
  fun a b c => he ▸ hg a b c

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
    k = blockLoopMeas prog.tags s1 ∧ ScratchTyped sc s0 s1 ∧ dbK3_G sc prog gEnv m0 os0 s0 s1 stBid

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
    flush.toInt ≠ 0 ∧ dbK3_G sc prog gEnv m0 os0 s0 s2 stBid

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
    blockLoopMeas prog.tags s2 = n ∧ HWOkS sc prog.tags s2.mem stBid ∧ ScratchTyped sc s0 s2 ∧
    dbK3_G sc prog gEnv m0 os0 s0 s2 stBid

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
      dbA2_LF prog.tags s2.mem stBid) ∧
    ScratchTyped sc s0 s2 ∧ dbK3_G sc prog gEnv m0 os0 s0 s2 stBid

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
    (hvc : DeflateRleVCS prog gEnv m0 os0 userExt ffw ftfb (dbL_fp h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateRleSpecS h userExt ffw ftfb (dbL_fp h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas hvc

/-- `deflate_fast` with the proved `flush_pending` spec plugged in. -/
noncomputable def deflateFastSpecS_fp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hvc : DeflateFastVCS prog gEnv m0 os0 userExt ffw ftfb (dbL_fp h userExt) (longestMatchSpec2 h userExt) insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateFastSpecS h userExt ffw ftfb (dbL_fp h userExt) (longestMatchSpec2 h userExt) insInv insMeas hvc

end Zlib.Proof
