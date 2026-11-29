import Zlib.Proof.DeflateApiSetDict14

/-!
# `deflateSetDictionary`: a concrete outer loop invariant (`Zlib.Proof.DeflateApiSetDict15`)

`sdP`: at a loop head the state and stream registers are those of the entry state, `LibGlobalsOk` holds, the
window invariant (`DeflateWindowInv`) holds for the stream, and `lookahead` / `strstart` read as numbers.
`sdLPrem_win5`: after the first `fill_window` the window invariant holds for the entry witness `dw` and stream
(by `dapiW_sdWinInv2` at the call and uniqueness of the witness). Discharged here: `SDLInit`, `SDLRead`,
`SDLReadSS` for `P := sdP`.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- The concrete outer loop invariant (memory part). -/
def sdP (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : SymState → Mem → Prop := fun s0 m =>
  ∃ (sbP : BlockId) (soffP : Int64) (dwP : DeflateWitness),
    s0.regs.lookup "s" = some (.ptr dwP.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))) ∧
    s0.regs.lookup "strm" =
      some (.ptr sbP soffP, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))) ∧
    LibGlobalsOk prog gEnv m0 os0 m s0.os ∧
    DeflateWindowInv prog.tags gEnv m (.ptr sbP soffP) dwP ∧
    (∃ la, readNatField? prog.tags m (.ptr dwP.stBid 0) "internal_state" "lookahead" = some la) ∧
    (∃ ss, readNatField? prog.tags m (.ptr dwP.stBid 0) "internal_state" "strstart" = some ss)

set_option maxHeartbeats 8000000 in
/-- After the first `fill_window`: `LibGlobalsOk`, the window invariant for the entry witness and stream, and
the `lookahead` / `strstart` reads. -/
theorem sdLPrem_win5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {mc : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {dictB : BlockId} {dictOff : Int64} {dlen : BitVec IntKind.u32.bits} {w : Int} {mR m1 m2 m3 : Mem}
    {dictOff' : Int64} {dlen' : BitVec IntKind.u32.bits} {wsize hsize : Nat} {mA m4 m5 : Mem} {av : Nat} {nv : Val}
    (hp : SDLPrem prog gEnv m0 os0 mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize
      mA m4 m5 av nv) :
    LibGlobalsOk prog gEnv m0 os0 m5 os ∧ DeflateWindowInv prog.tags gEnv m5 (.ptr sb soff) dw ∧
    (∃ la, readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "lookahead" = some la) ∧
    (∃ ss, readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss) := by
  obtain ⟨a1, a2, a3, _, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, _, _,
    a23, a24, a25, _, a27⟩ := hp
  have hw := (dapiW_sdWinInv2 h mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize
    a1 a2 a3 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 mA m4 a23 a24 a25).2
  obtain ⟨⟨hbase, _⟩, _⟩ := a27
  obtain ⟨_, _, hlib5, sP, strmP, sbB, soffB, dwB, nI, nI', aI, aI', lk, lk', hargsB, hspB, hstrmB, hwinB, hwin5B,
    _, _, _, _, _, _, _, hlk', _, _, _, _, _, _, _, hss5, _⟩ := hbase
  subst hstrmB
  have eB : sP = .ptr dw.stBid 0 := (List.cons.inj hargsB).1.symm
  subst eB
  have eSt : dwB.stBid = dw.stBid := by injection hspB with e; exact e.symm
  have := DeflateWitness.unique_of_alloc eSt hwinB.1.toAllocInv hw.1.toAllocInv
  subst this
  have e1 := hwinB.1.2.2.2.2.2.2.2.1
  rw [hw.1.2.2.2.2.2.2.2.1] at e1
  simp only [Option.some.injEq, Val.ptr.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨str1, _, _, hs1, _⟩ := hss5
  exact ⟨hlib5, hwin5B, ⟨_, hlk'⟩, ⟨_, hs1⟩⟩

theorem sdP_stBid {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {dw : DeflateWitness} {dictB : BlockId} {dictOff' : Int64} {dlen' : BitVec IntKind.u32.bits}
    {sb : BlockId} {soff : Int64} {w : Int} {av : Nat} {nv : Val} {m5 : Mem} {os : OSState} {m : Mem}
    (hP : sdP prog gEnv m0 os0 (sdLS0 dw dictB dictOff' dlen' sb soff w av nv m5 os) m) :
    (∃ la, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some la) ∧
    (∃ ss, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss) := by
  obtain ⟨sbP, soffP, dwP, hs, _, _, _, hla, hss⟩ := hP
  have e : dwP.stBid = dw.stBid := by
    simp [sdLS0, sdRegsX] at hs
    exact hs.symm
  rw [e] at hla hss
  exact ⟨hla, hss⟩

theorem sdLInit_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : SDLInit prog gEnv m0 os0 (sdP prog gEnv m0 os0) := by
  intro mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv hp
  obtain ⟨hlib5, hwin5, hla, hss⟩ := sdLPrem_win5 h hp
  exact ⟨sb, soff, dw, by simp [sdLS0, sdRegsX], by simp [sdLS0, sdRegsX], hlib5, hwin5, hla, hss⟩

theorem sdLRead_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    SDLRead prog gEnv m0 os0 (sdP prog gEnv m0 os0) := by
  intro mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv m _ hP
  exact (sdP_stBid hP).1

theorem sdLReadSS_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    SDLReadSS prog gEnv m0 os0 (sdP prog gEnv m0 os0) := by
  intro mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv m _ hP
  exact (sdP_stBid hP).2

end Zlib.Proof.DeflateApi
