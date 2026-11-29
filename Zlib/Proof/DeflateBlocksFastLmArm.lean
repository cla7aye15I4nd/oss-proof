import Zlib.Proof.DeflateBlocksFastLmCall

/-!
# `deflate_fast`: from the `longest_match` post to the match-arm state (`Zlib.Proof.DeflateBlocksFastLmArm`)

Proves P1's `dbP1_LmToArm` under two named premises.

**M17 (missing invariant clause, true at runtime).** `FrozenLongestMatchPost` bounds the match
distance `1 ≤ strstart − match_start ≤ MAX_DIST` only when `prev_length < r`; `deflate_fast` never
writes `prev_length`. In zlib `prev_length` is written only by `lm_init`, `deflateResetKeep`,
`deflateSetDictionary` (all to `MIN_MATCH − 1`) and `deflate_slow`. In `deflate_slow`, every path that
leaves `match_available = 0` sets `prev_length` to `0` (the "previous match was better" arm:
`prev_length -= 2; do … while (--prev_length != 0)`), and a `break` with `match_available = 1` is
impossible with `prev_length ≥ 3`: the arm that set `match_available = 1` kept `lookahead ≥ ml − 1 ≥ 2`.
`deflateParams` switches slow → fast only after `deflate(strm, Z_BLOCK)` left `lookahead = 0` and
`strstart = block_start` (else `Z_BUF_ERROR`), and `deflate_fast`'s pre has `match_available = 0`.
So the clause `match_available = 0 → prev_length < MIN_MATCH` holds at every block-function boundary,
but it is not in `DeflateStateInv` (which only bounds `prev_length ≤ 258`). It is stated as the
premise `dbQ3_FastPrevLenClause`, to join the invariant like M11.

**M18 (post lacks a byte-level frame).** `FrozenLongestMatchPost` says only that every *field* other
than `match_start` reads the same, plus `LocalEffect` over the whole state block; `FastAfterLm` needs a
byte-level `BlkMut` over `match_start`'s bytes (176..180). Stated as the premise `dbQ3_LmByteFrame`
(true for the code: `longest_match` writes only `s->match_start`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- M17: `match_available = 0 → prev_length < MIN_MATCH` at the `deflate_fast` pre. -/
def dbQ3_FastPrevLenClause (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m os stBid flush, DeflateFastPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] →
    ∀ pl, readNatField? prog.tags m (.ptr stBid 0) "internal_state" "prev_length" = some pl → pl < 3

/-- M18: `longest_match` changes only the bytes of `match_start` in the state block. -/
def dbQ3_LmByteFrame (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m3 os stBid cm v m4, FrozenLongestMatchPost prog gEnv m0 os0 m3 os [.ptr stBid 0, .int .u32 cm] (.int .u32 v) m4 os →
    BlkMut m3 m4 stBid (fun i => 176 ≤ i ∧ i < 180)

private theorem dbQ3_ml_untouched {fld : String} (hnf : fld ≠ "match_length") :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz, ¬ (160 ≤ fd.off + j ∧ fd.off + j < 160 + 4) := by
  intro fd hmem hname j hj hmod
  subst hname
  have := List.all_eq_true.mp ml_untouched_bl fd hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with (h | h) | h
  · exact hnf h
  all_goals omega

private theorem dbQ3_len_code_bound {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {ml : Nat} (h3 : 3 ≤ ml) (h258 : ml ≤ 258) : rlLIdx ml < 286 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hrd_lc⟩ := h._length_code_prop
  obtain ⟨bv_lc, _, hbv_lc_eq, hbv_lt⟩ := hrd_lc (ml - 3) (by omega)
  unfold rlLIdx; rw [← hbv_lc_eq]; omega

theorem dbQ3_lmToArm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hPL : dbQ3_FastPrevLenClause prog gEnv m0 os0) (hBF : dbQ3_LmByteFrame prog gEnv m0 os0) :
    dbP1_LmToArm prog gEnv m0 os0 := by
  intro s0 n r m os stBid flush look ss oldHv m3 ws v m4 m5 hctx hnz hws hguard hpost hbm45 hrd5 h3v
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  have hctx' := hctx
  obtain ⟨hl1, hl2, hr0, hs0, hmid, hhh, hlk, h3, hss, wm, hm, pb, hb, pblk, hblk, W, I, m1, m2, blkP, blkH,
    hwm, hhm, hpv, hhd, hpb, hhb, hW, hbm, hrd1, hold, hI, hpb2, hbwP, hmmP, hrdP, hothP, hhb3, hbwH, hmmH,
    hrdH, hothH⟩ := hctx'
  obtain ⟨_, _, hregs, ⟨vbf, hbf⟩, stBid', flush', hl1', _, hpre, _, _, _⟩ := id hmid
  rw [hl1] at hl1'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hl1'
  subst hl1'
  dsimp only at hregs hpre hbf
  have hpre0 := hpre
  have hroomF := hpre.2
  rcases hpre with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  obtain ⟨sblk0, hsb0, _, _, _, _⟩ := hinv.1.2.1
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r6', _, _, _, hhash, _⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, f6', _⟩ := hhash
  have epb : pb = dw.prevBid := by
    have := Option.some.inj (hpv.symm.trans r6'); injection this
  have ehb : hb = dw.headBid := by
    have := Option.some.inj (hhd.symm.trans f6'); injection this
  subst epb ehb
  -- fields at `m3` equal those at `m` (except `ins_h`)
  have fr3 : ∀ fld, fld ≠ "ins_h" → readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    rw [readField?_congr_block _ (hmmH.2.1 _ hnd.1.2.2.1), readField?_congr_block _ (hmmP.2.1 _ hnd.1.2.1)]
    exact hbm.readField?_unchanged hok hcs hsb0 (insh_field_untouched hf)
  have nr3 : ∀ fld, fld ≠ "ins_h" → readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readNatField?; rw [fr3 fld hf]
  -- the callee post
  obtain ⟨⟨_, hlib4, sPtrL, curL, strmL, dwL, wsL, ssL, lkL, plL, msL, rL, hargsL, hspL, hretL, _, hmi4, _,
    _, hssL, hlkL, hplL, hmsL, hrle, hr258, hdist, hfld, _, _, _⟩, _⟩ := hpost
  have eS : sPtrL = .ptr dw.stBid 0 := (List.cons.inj hargsL).1.symm
  subst eS
  have eD : dwL.stBid = dw.stBid := by injection hspL with h1 _; exact h1.symm
  have er : rL = v := by injection hretL with _ h2; exact (eq_of_heq h2).symm
  subst er
  have eSS : ssL = ss := Option.some.inj (hssL.symm.trans ((nr3 _ (by decide)).trans hss))
  have eLK : lkL = look := Option.some.inj (hlkL.symm.trans ((nr3 _ (by decide)).trans hlk))
  subst eSS eLK
  -- prev_length < 3 (M17), hence the distance bound
  obtain ⟨pl0, hpl0⟩ : ∃ pl, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "prev_length" = some pl :=
    ⟨plL, (nr3 _ (by decide)).symm.trans hplL⟩
  have hpl3 := hPL m os dw.stBid flush' hpre0 pl0 hpl0
  have ePL : plL = pl0 := Option.some.inj (hplL.symm.trans ((nr3 _ (by decide)).trans hpl0))
  subst ePL
  obtain ⟨hd1, hd2⟩ := hdist (by omega)
  have eWS : wsL = ws := Option.some.inj (hws.symm ▸ ((nr3 _ (by decide)).symm.trans hws) |>.symm.trans
    ((nr3 _ (by decide)).symm.trans hws) |> fun h => by
      exact Option.some.inj (((nr3 _ (by decide)).symm.trans hws).symm.trans (by
        have := (List.cons.inj hargsL).1; exact (by
          first
          | exact (by simpa using rfl)
          | exact rfl))))
  done

end Zlib.Proof
