import Zlib.Proof.DeflateFillWindowSlideRead

/-!
# `fill_window`: the state predicate at the `high_water` tail (`Zlib.Proof.DeflateFillWindowPost0`)

`FwPost0 m os dw m1 os1` is `FrozenFillWindowPost'` between the entry memory `m` and the memory `m1`
reached before the trailing `high_water` block, with the `high_water` clause replaced by the bound
`strstart + 263 ≤ window_size` (the tail establishes the remaining `high_water` facts).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

def FwPost0 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (dw : DeflateWitness) (m' : Mem) (os' : OSState) : Prop :=
  let sPtr : Val := .ptr dw.stBid 0
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ sb soff nextIn nextIn' availIn availIn' look look',
    readField? prog.tags m sPtr "internal_state" "strm" = some (.ptr sb soff) ∧ sb ∉ dw.ownedList ∧
    DeflateWindowInv prog.tags gEnv m (.ptr sb soff) dw ∧
    DeflateWindowInv prog.tags gEnv m' (.ptr sb soff) dw ∧
    (∀ lvl,
      readIntField? prog.tags m sPtr "internal_state" "level" = some lvl → lvl ≠ 0 →
      ((∃ lf, readIntField? prog.tags m sPtr "internal_state" "last_flush" = some lf ∧ lf ≠ -2) ∨
       (look' = 0 ∧ DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)) →
      DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw) ∧
    (StreamAccumulatorsInit prog.tags m (.ptr sb soff) → StreamAccumulatorsInit prog.tags m' (.ptr sb soff)) ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nextIn ∧
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some availIn ∧
    readField? prog.tags m' (.ptr sb soff) "z_stream_s" "next_in" = some nextIn' ∧
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some availIn' ∧
    readNatField? prog.tags m sPtr "internal_state" "lookahead" = some look ∧
    readNatField? prog.tags m' sPtr "internal_state" "lookahead" = some look' ∧
    availIn' ≤ availIn ∧ availIn' + look' = availIn + look ∧
    (availIn' = availIn → nextIn' = nextIn) ∧
    (availIn' < availIn → ∃ ib ioff, nextIn = .ptr ib ioff ∧
      nextIn' = .ptr ib (Int64.ofInt (ioff.toInt + (availIn - availIn'))) ∧
      (availIn' = 0 ∨ (Readable m' nextIn' availIn' ∧
        DisjointFrom nextIn' (fun b => b = sb ∨ b ∈ dw.ownedList)))) ∧
    (∀ fld, fld ∈ (["next_out", "avail_out", "total_out", "data_type", "msg"] : List String) →
      readField? prog.tags m' (.ptr sb soff) "z_stream_s" fld =
        readField? prog.tags m (.ptr sb soff) "z_stream_s" fld) ∧
    (∀ fld, fld ∈ (["sym_next", "status", "wrap", "pending", "pending_out", "pending_buf",
        "pending_buf_size", "last_flush", "match_available", "level", "strategy",
        "gzhead", "gzindex", "method", "w_size", "w_bits", "w_mask", "bi_buf",
        "bi_valid", "bi_used"] : List String) →
      readField? prog.tags m' sPtr "internal_state" fld =
        readField? prog.tags m sPtr "internal_state" fld) ∧
    (∀ str0 bks0,
      readNatField? prog.tags m sPtr "internal_state" "strstart" = some str0 →
      readIntField? prog.tags m sPtr "internal_state" "block_start" = some bks0 →
      ∃ str1 bks1,
        readNatField? prog.tags m' sPtr "internal_state" "strstart" = some str1 ∧
        readIntField? prog.tags m' sPtr "internal_state" "block_start" = some bks1 ∧
        (str1 : Int) - bks1 = (str0 : Int) - bks0) ∧
    (∃ str1 winSize,
      readNatField? prog.tags m' sPtr "internal_state" "strstart" = some str1 ∧
      readNatField? prog.tags m' sPtr "internal_state" "window_size" = some winSize ∧
      str1 + 263 ≤ winSize) ∧
    PreservesOutsideRange m m' sb soff 112 ∧
    (m'.blocks sb).isSome ∧
    (262 ≤ look' ∨ availIn' = 0) ∧
    (∀ fld, fld ∉ fwChanged →
      readField? prog.tags m' sPtr "internal_state" fld = readField? prog.tags m sPtr "internal_state" fld) ∧
    LocalEffect m m' os os' [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun b => b = dw.stBid ∨ b = dw.winBid ∨ b = dw.prevBid ∨ b = dw.headBid)
      (fun _ => False) (fun _ => False)

theorem fw_hw_clause {str1 look' hw winSize : Nat} (h263 : str1 + 263 ≤ winSize)
    (hmin : min winSize (str1 + look' + 258) ≤ hw) :
    min winSize (str1 + look' + 258) ≤ hw ∧ (1 ≤ look' → str1 + 259 ≤ hw) := by
  refine ⟨hmin, fun _ => ?_⟩
  omega

/-- Frame, stack and leak clauses of `FillWindowPost'` from the `LocalEffect` footprint. -/
theorem fw_post_frames {tags : TypeEnv} {gEnv : Env} {m m' : Mem} {os os' : OSState} {sb : BlockId}
    {soff : Int64} {dw : DeflateWitness}
    (hwin : DeflateWindowInv' tags gEnv m (.ptr sb soff) dw)
    (heff : LocalEffect m m' os os' [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun b => b = dw.stBid ∨ b = dw.winBid ∨ b = dw.prevBid ∨ b = dw.headBid)
      (fun _ => False) (fun _ => False)) :
    FramePreserved m m' (fun b =>
      b = sb ∨ b = dw.stBid ∨ b = dw.winBid ∨ b = dw.prevBid ∨ b = dw.headBid) ∧
    StackPostPreserved m m' (fun b => b = sb) ∧
    NoHeapLeak m m' (fun _ => False) := by
  refine ⟨LocalEffect.to_framePreserved heff (fun b _ hna => ⟨fun ht => hna (Or.inl (fw_touches_single ht)),
      fun hS => hna (Or.inr hS), id⟩) (fun _ _ _ h => h),
    fw_stackPost_of_localEffect heff ?_, LocalEffect.to_noHeapLeak heff (fun _ h => h.elim)⟩
  rcases hwin.1 with ⟨_, hst_rw, _, _, _, _, _, _, _, _, _, _, hwg, _⟩
  rcases hwg with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hwin_rw, _, hprev_rw, _, _, hhash, _⟩
  rcases hhash with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhb, hhk, _⟩
  rcases hst_rw with ⟨stb, hstb, hstk, _⟩
  rcases hwin_rw with ⟨wb, hwb, hwk, _⟩
  rcases hprev_rw with ⟨pb, hpb, hpk, _⟩
  intro b blk hb hk hS
  rcases hS with rfl | rfl | rfl | rfl
  · rw [hstb] at hb; cases hb; rw [hstk] at hk; cases hk
  · rw [hwb] at hb; cases hb; rw [hwk] at hk; cases hk
  · rw [hpb] at hb; cases hb; rw [hpk] at hk; cases hk
  · rw [hhb] at hb; cases hb; rw [hhk] at hk; cases hk

/-- First tail exit: `high_water` already covers `strstart + lookahead + WIN_INIT`. -/
theorem fw_post_of_post0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {dw : DeflateWitness} {m' : Mem} {os' : OSState} {hw : Nat}
    (hp : FwPost0 prog gEnv m0 os0 m os dw m' os')
    (r_hw : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "high_water" = some hw)
    (hmin : ∀ str1 look' winSize,
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "strstart" = some str1 →
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "lookahead" = some look' →
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "window_size" = some winSize →
      min winSize (str1 + look' + 258) ≤ hw) :
    FrozenFillWindowPost' prog gEnv m0 os0 m os [.ptr dw.stBid 0] .void m' os' := by
  obtain ⟨hos, hlib, sb, soff, nextIn, nextIn', availIn, availIn', look, look', r_strm, _, hwin, hwin', hsi, hacc,
    r_ni, r_ai, r_ni', r_ai', r_lk, r_lk', a1, a2, a3, a4, a5, a6, a7, ⟨str1, winSize, r_ss', r_wsz', h263⟩,
    hpor, _, _, _, heff⟩ := hp
  obtain ⟨hfp, hspp, hnhl⟩ := fw_post_frames hwin heff
  have a4' : availIn' < availIn → ∃ ib ioff, nextIn = .ptr ib ioff ∧
      nextIn' = .ptr ib (Int64.ofInt (ioff.toInt + (availIn - availIn'))) ∧
      (availIn' = 0 ∨ Readable m' nextIn' availIn') := fun hlt => by
    obtain ⟨ib, ioff, e1, e2, hr⟩ := a4 hlt
    exact ⟨ib, ioff, e1, e2, hr.imp id And.left⟩
  have hc := fw_hw_clause h263 (hmin str1 look' winSize r_ss' r_lk' r_wsz')
  exact ⟨⟨rfl, hos, hlib, .ptr dw.stBid 0, .ptr sb soff, sb, soff, dw, nextIn, nextIn', availIn, availIn',
    look, look', rfl, rfl, rfl, hwin, hwin', hsi, hacc, r_ni, r_ai, r_ni', r_ai', r_lk, r_lk', a1, a2, a3, a4',
    a5, a6, a7, ⟨str1, hw, winSize, r_ss', r_hw, r_wsz', h263, hc.1, hc.2⟩, hpor, hfp, hspp, hnhl⟩,
    dw, sb, soff, rfl, r_strm, hwin, heff⟩

/-- The three fields named by the callers (`FillWindowPost2`'s M5) follow from the general form. -/
theorem fillWindowPostStrong_m5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hp : FillWindowPostStrong prog gEnv m0 os0 m os args ret m' os') :
    ∃ stBid sb soff look' availIn', args = [.ptr stBid 0] ∧
      readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "lookahead" = some look' ∧
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some availIn' ∧
      (262 ≤ look' ∨ availIn' = 0) ∧
      (∀ fld, fld ∈ (["sym_end", "lit_bufsize", "sym_buf"] : List String) →
        readField? prog.tags m' (.ptr stBid 0) "internal_state" fld =
          readField? prog.tags m (.ptr stBid 0) "internal_state" fld) := by
  obtain ⟨_, stBid, sb, soff, look', availIn', e1, e2, e3, e4, e5, e6⟩ := hp
  refine ⟨stBid, sb, soff, look', availIn', e1, e2, e3, e4, e5, fun fld hf => e6 fld ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> decide

/-- First tail exit, strong form. -/
theorem fw_postStrong_of_post0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {dw : DeflateWitness} {m' : Mem} {os' : OSState} {hw : Nat}
    (hp : FwPost0 prog gEnv m0 os0 m os dw m' os')
    (r_hw : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "high_water" = some hw)
    (hmin : ∀ str1 look' winSize,
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "strstart" = some str1 →
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "lookahead" = some look' →
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "window_size" = some winSize →
      min winSize (str1 + look' + 258) ≤ hw) :
    FillWindowPostStrong prog gEnv m0 os0 m os [.ptr dw.stBid 0] .void m' os' := by
  refine ⟨fw_post_of_post0 hp r_hw hmin, ?_⟩
  obtain ⟨_, _, sb, soff, _, _, _, availIn', _, look', r_strm, _, _, _, _, _, _, _, _, r_ai', _, r_lk', _, _, _, _,
    _, _, _, _, _, _, hm4, hm5, _⟩ := hp
  exact ⟨dw.stBid, sb, soff, look', availIn', rfl, r_strm, r_lk', r_ai', hm4, hm5⟩

end Zlib.Proof
