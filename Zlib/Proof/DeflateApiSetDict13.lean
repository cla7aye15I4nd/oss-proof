import Zlib.Proof.DeflateApiSetDict12

/-!
# `deflateSetDictionary`: the outer termination measure (`Zlib.Proof.DeflateApiSetDict13`)

The outer `while (s->lookahead >= MIN_MATCH)` loop is measured by
`sdM1 = 2 * strm->avail_in + [s->lookahead >= MIN_MATCH]`. `fill_window`'s strong post gives
`avail_in' ≤ avail_in` and `avail_in' + lookahead' = avail_in + lookahead`; at the call `lookahead = 2`, so either
input is consumed (`lookahead' ≥ 3`, `avail_in' < avail_in`) or nothing is read and the loop exits: in both cases the
measure drops (`sd_fill_measure`). `sdLAFill_of` discharges `SDLAFill` for `M1 := sdM1` from `SDLAFillP`
(`FillWindowPre` at the call and `P` after it) and `SDLAPin` (the state's `strm` back pointer and `avail_in` at
the call are the loop-head ones).
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- Outer measure: `2 * avail_in + [lookahead ≥ 3]`, read through the `strm` / `s` registers. -/
def sdM1 (tags : TypeEnv) (s : SymState) : Nat :=
  match s.regs.lookup "strm", s.regs.lookup "s" with
  | some (.ptr sb soff, _), some (.ptr st so, _) =>
    2 * (readNatField? tags s.mem (.ptr sb soff) "z_stream_s" "avail_in").getD 0 +
      (if 3 ≤ (readNatField? tags s.mem (.ptr st so) "internal_state" "lookahead").getD 0 then 1 else 0)
  | _, _ => 0

theorem sdM1_eq (tags : TypeEnv) (dw : DeflateWitness) (dictB : BlockId) (dictOff' : Int64)
    (dlen' : BitVec IntKind.u32.bits) (sb : BlockId) (soff : Int64) (w : Int) (av : Nat) (nv strV nV : Val)
    (m : Mem) (os : OSState) :
    sdM1 tags (sdLS1 dw dictB dictOff' dlen' sb soff w av nv strV nV m os) =
      2 * (readNatField? tags m (.ptr sb soff) "z_stream_s" "avail_in").getD 0 +
        (if 3 ≤ (readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lookahead").getD 0 then 1 else 0) := by
  simp [sdM1, sdLS1, sdRegsY]
  try rfl
  try congr

/-- The measure step across `fill_window` called with `lookahead = 2`. -/
theorem sd_fill_measure {a a' l' : Nat} (hle : a' ≤ a) (hsum : a' + l' = a + 2) :
    2 * a' + (if 3 ≤ l' then 1 else 0) < 2 * a + 1 := by
  split <;> omega

/-- (fill, without the measure) After `s->strstart = str; s->lookahead = 2;`: `FillWindowPre` holds, and
`fill_window`'s strong post re-establishes `P`. -/
def SDLAFillP (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (P : SymState → Mem → Prop)
    (Q : SymState → Nat → Nat → Mem → Prop) : Prop :=
  ∀ mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv (m : Mem) (la ss : Nat)
    (str : Nat) (mI mW : Mem) (written : List String),
    SDLHead prog gEnv m0 os0 P mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5
      av nv m la ss →
    Q (sdLIn dw dictB dictOff' dlen' sb soff w av nv ss (la - 2) m os) str 0 mI →
    SymHeap1B prog.tags mI os mW os dw.stBid 0 internalStateSchema
      ((FieldVals.empty.set "strstart" (.int .u32 (BitVec.ofNat 32 str))).set "lookahead"
        (.int .u32 (BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits 3).toInt -
          BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt))) written →
    FillWindowPre prog gEnv m0 os0 mW os [.ptr dw.stBid 0] ∧
    ∀ mP, FrozenFillWindowPost prog gEnv m0 os0 mW os [.ptr dw.stBid 0] .void mP os →
      P (sdLS0 dw dictB dictOff' dlen' sb soff w av nv m5 os) mP

/-- (pin) At the second `fill_window` call the state's `strm` back pointer is the stream, and `avail_in` is
the loop-head value. -/
def SDLAPin (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (P : SymState → Mem → Prop)
    (Q : SymState → Nat → Nat → Mem → Prop) : Prop :=
  ∀ mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv (m : Mem) (la ss : Nat)
    (str : Nat) (mI mW : Mem) (written : List String),
    SDLHead prog gEnv m0 os0 P mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5
      av nv m la ss →
    Q (sdLIn dw dictB dictOff' dlen' sb soff w av nv ss (la - 2) m os) str 0 mI →
    SymHeap1B prog.tags mI os mW os dw.stBid 0 internalStateSchema
      ((FieldVals.empty.set "strstart" (.int .u32 (BitVec.ofNat 32 str))).set "lookahead"
        (.int .u32 (BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits 3).toInt -
          BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt))) written →
    readField? prog.tags mW (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    readNatField? prog.tags mW (.ptr sb soff) "z_stream_s" "avail_in" =
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" ∧
    readNatField? prog.tags mW (.ptr dw.stBid 0) "internal_state" "lookahead" = some 2

theorem sdLAFill_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (P : SymState → Mem → Prop) (Q : SymState → Nat → Nat → Mem → Prop)
    (hF : SDLAFillP prog gEnv m0 os0 P Q) (hPin : SDLAPin prog gEnv m0 os0 P Q) :
    SDLAFill prog gEnv m0 os0 P (sdM1 prog.tags) Q := by
  intro mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv m la ss
    strV nV str mI mW written hH hQ shb
  obtain ⟨hpre, hP⟩ := hF mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv
    m la ss str mI mW written hH hQ shb
  obtain ⟨hstrmW, havW, hlkW⟩ := hPin mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize
    mA m4 m5 av nv m la ss str mI mW written hH hQ shb
  refine ⟨hpre, fun mP hpo => ⟨hP mP hpo, ?_⟩⟩
  obtain ⟨⟨hbase, _⟩, stB5, sb5, soff5, look5, aI5, hargs5, hstrm5, hlk5, hai5, _⟩ := hpo
  obtain ⟨_, _, _, sP, strmP, sbB, soffB, dwB, nI, nI', aI, aI', lk, lk', hargsB, hspB, hstrmB, hwinB, _, _, _,
    _, haI, _, haI', hlk, hlk', hle, hsum, _⟩ := hbase
  have e5 : stB5 = dw.stBid := by
    have := (List.cons.inj hargs5).1; injection this with e; exact e.symm
  subst e5
  rw [hstrmW] at hstrm5
  simp only [Option.some.injEq, Val.ptr.injEq] at hstrm5
  obtain ⟨rfl, rfl⟩ := hstrm5
  have eB : sP = .ptr dw.stBid 0 := (List.cons.inj hargsB).1.symm
  subst eB
  have eSt : dwB.stBid = dw.stBid := by injection hspB with e; exact e.symm
  subst hstrmB
  have hstrm_m := hwinB.1.2.2.2.2.2.2.2.1
  rw [eSt, hstrmW] at hstrm_m
  simp only [Option.some.injEq, Val.ptr.injEq] at hstrm_m
  obtain ⟨rfl, rfl⟩ := hstrm_m
  have ea : aI5 = aI' := Option.some.inj (hai5.symm.trans haI')
  have el : look5 = lk' := Option.some.inj (hlk5.symm.trans hlk')
  have elk : lk = 2 := Option.some.inj (hlk.symm.trans hlkW)
  subst ea el elk
  obtain ⟨_, _, hla, hla3, _⟩ := hH
  rw [sdM1_eq, sdM1_eq, hai5, hlk5, ← havW, haI, hla]
  simp only [Option.getD_some, hla3, ↓reduceIte]
  exact sd_fill_measure hle hsum

end Zlib.Proof.DeflateApi
