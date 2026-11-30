import Zlib.Proof.Deflate.Api.Set.Dict15

/-!
# `deflateSetDictionary`: a concrete inner loop invariant (`Zlib.Proof.DeflateApiSetDict16`)

`sdQ QC`: the witness / stream pinned by the window invariant at the inner-loop entry, the insert-step data
`sdQData` (for `n ≥ 1` the premises of `dapiI_body_vc` at `str` plus the window bounds for the remaining `n`
steps; the state view; the state's `strm` back pointer; the stream block unchanged; block distinctness), and an
abstract core `QC` (the relaxed deflate invariant). Discharged here: `SDLQPre`, `SDLAView`, `SDLAPin`, and
`SDLQStep` from `SDLQCStep` (the core step only).
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem sd_readField_unchanged {tags : TypeEnv} {mInit m : Mem} {osI os : OSState} {b : BlockId}
    {vals : FieldVals} {written : List String} {freed : BlockId → Prop} {fld : String} {fd : FieldDesc}
    (sh : SymHeap1 tags mInit osI m os b 0 internalStateSchema vals written freed)
    (hok : StructLayoutOK tags internalStateSchema)
    (hf : internalStateSchema.field? fld = some fd) (hnw : fld ∉ written) :
    readField? tags m (.ptr b 0) "internal_state" fld = readField? tags mInit (.ptr b 0) "internal_state" fld := by
  have hmem := StructSchema.field?_mem hf
  have hfl := hok.fieldLayoutSome _ hmem.1
  rw [hmem.2] at hfl
  unfold readField?
  rw [show (CTy.structTy "internal_state") = internalStateSchema.ty from rfl, hfl]
  dsimp only [bind, Option.bind]
  exact sh.unchanged fd hmem.1 (hmem.2 ▸ hnw)

/-- Insert-step data of the inner loop at `str`, `n` (memory `mI`; `m` is the loop-head memory). -/
def sdQData (prog : Prog) (dw : DeflateWitness) (sb : BlockId) (soff : Int64) (m : Mem) (str n : Nat)
    (mI : Mem) : Prop :=
  (1 ≤ n → ∃ vals ih hsh hm wk hsz wblk pblk hblk, SDLInsPreW prog dw mI str vals ih hsh hm wk hsz wblk pblk hblk ∧
      ∀ j < n, str + j + 2 < wblk.size ∧ (∃ u : UInt8, wblk.bytes (str + j + 2) = .byte u) ∧ str + j + 2 < 65536) ∧
  StructAt prog.tags mI dw.stBid 0 internalStateSchema true FieldVals.empty ∧
  readField? prog.tags mI (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
  mI.blocks sb = m.blocks sb ∧ (mI.blocks sb).isSome = true ∧
  dw.winBid ≠ dw.stBid ∧ dw.winBid ≠ dw.prevBid ∧ dw.winBid ≠ dw.headBid ∧
  sb ≠ dw.stBid ∧ sb ≠ dw.prevBid ∧ sb ≠ dw.headBid

/-- The concrete inner loop invariant with abstract core `QC`. -/
def sdQ (prog : Prog) (gEnv : Env) (QC : SymState → Nat → Nat → Mem → Prop) :
    SymState → Nat → Nat → Mem → Prop := fun s0 str n mI =>
  ∃ (sbQ : BlockId) (soffQ : Int64) (dwQ : DeflateWitness),
    s0.regs.lookup "s" = some (.ptr dwQ.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))) ∧
    s0.regs.lookup "strm" =
      some (.ptr sbQ soffQ, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))) ∧
    DeflateWindowInv prog.tags gEnv s0.mem (.ptr sbQ soffQ) dwQ ∧
    sdQData prog dwQ sbQ soffQ s0.mem str n mI ∧ QC s0 str n mI

theorem sdQ_pin {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {QC : SymState → Nat → Nat → Mem → Prop}
    {mc : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {dictB : BlockId} {dictOff : Int64} {dlen : BitVec IntKind.u32.bits} {w : Int} {mR m1 m2 m3 : Mem}
    {dictOff' : Int64} {dlen' : BitVec IntKind.u32.bits} {wsize hsize : Nat} {mA m4 m5 : Mem} {av : Nat} {nv : Val}
    {m : Mem} {la ss str n : Nat} {mI : Mem}
    (hH : SDLHead prog gEnv m0 os0 (sdP prog gEnv m0 os0) mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3
      dictOff' dlen' wsize hsize mA m4 m5 av nv m la ss)
    (hQ : sdQ prog gEnv QC (sdLIn dw dictB dictOff' dlen' sb soff w av nv ss (la - 2) m os) str n mI) :
    DeflateWindowInv prog.tags gEnv m (.ptr sb soff) dw ∧ sdQData prog dw sb soff m str n mI ∧
      QC (sdLIn dw dictB dictOff' dlen' sb soff w av nv ss (la - 2) m os) str n mI := by
  obtain ⟨hp, hP, _⟩ := hH
  have hwm := (sdP_pin h hp hP).2.1
  obtain ⟨sbQ, soffQ, dwQ, hs, hst, hwin, hd, hqc⟩ := hQ
  have e : dwQ.stBid = dw.stBid := by
    simp [sdLS1, sdRegsY] at hs
    exact hs.symm
  have e2 : sbQ = sb ∧ soffQ = soff := by
    simp [sdLS1, sdRegsY] at hst
    exact ⟨hst.1.symm, hst.2.symm⟩
  obtain ⟨rfl, rfl⟩ := e2
  have := DeflateWitness.unique_of_alloc e hwin.1.toAllocInv hwm.1.toAllocInv
  subst this
  exact ⟨hwm, hd, hqc⟩

theorem sdLQPre_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (QC : SymState → Nat → Nat → Mem → Prop) :
    SDLQPre prog gEnv m0 os0 (sdP prog gEnv m0 os0) (sdQ prog gEnv QC) := by
  intro mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv m la ss str n mI
    hH hQ hn
  obtain ⟨_, hd, _⟩ := sdQ_pin h hH hQ
  obtain ⟨vals, ih, hsh, hm, wk, hsz, wblk, pblk, hblk, hpre, _⟩ := hd.1 hn
  exact ⟨vals, ih, hsh, hm, wk, hsz, wblk, pblk, hblk, hpre⟩

theorem sdLAView_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (QC : SymState → Nat → Nat → Mem → Prop) :
    SDLAView prog gEnv m0 os0 (sdP prog gEnv m0 os0) (sdQ prog gEnv QC) := by
  intro mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv m la ss str mI
    hH hQ
  exact (sdQ_pin h hH hQ).2.1.2.1

theorem sdLAPin_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (QC : SymState → Nat → Nat → Mem → Prop) :
    SDLAPin prog gEnv m0 os0 (sdP prog gEnv m0 os0) (sdQ prog gEnv QC) := by
  intro mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv m la ss str mI mW
    hH hQ shb
  obtain ⟨_, hd, _⟩ := sdQ_pin h hH hQ
  obtain ⟨_, _, hstrm, hsbm, hsbI, _, _, _, hsbst, _, _⟩ := hd
  have hok_d := internalStateLayoutOK_of_init h
  have hWsb : mW.blocks sb = mI.blocks sb :=
    shb.sh.eff_block.2.2.1 sb hsbI (touchesBlock_nil _) hsbst id
  refine ⟨?_, ?_, ?_⟩
  · rw [sd_readField_unchanged shb.sh hok_d (fd := dcFd "strm") rfl (by decide)]; exact hstrm
  · rw [readNatField?_congr_block prog.tags hWsb, readNatField?_congr_block prog.tags hsbm]
  · have hrv := shb.sh.sAt.readField (fld := "lookahead") (fd := dcFd "lookahead") rfl (by vc_field_vals_tac)
    have hfl : fieldLayout? prog.tags (.structTy "internal_state") "lookahead" =
        some ((dcFd "lookahead").off, (dcFd "lookahead").ty) := by
      have hmem := StructSchema.field?_mem (show internalStateSchema.field? "lookahead" = some (dcFd "lookahead")
        from rfl)
      have := hok_d.fieldLayoutSome _ hmem.1
      rw [hmem.2] at this; exact this
    unfold readNatField? readField?
    rw [hfl]
    dsimp only [bind, Option.bind]
    rw [hrv]
    decide

/-- (inner core step) The abstract core of the inner invariant is preserved by one insert step. -/
def SDLQCStep (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (QC : SymState → Nat → Nat → Mem → Prop) :
    Prop :=
  ∀ mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv (m : Mem) (la ss : Nat)
    (str n : Nat) (mI : Mem) vals ih hsh hm wk hsz wblk pblk hblk H mA' hv m1' pblk1 m2' hblk2,
    SDLHead prog gEnv m0 os0 (sdP prog gEnv m0 os0) mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff'
      dlen' wsize hsize mA m4 m5 av nv m la ss →
    sdQData prog dw sb soff m str n mI →
    QC (sdLIn dw dictB dictOff' dlen' sb soff w av nv ss (la - 2) m os) str n mI → 1 ≤ n →
    SDLInsPreW prog dw mI str vals ih hsh hm wk hsz wblk pblk hblk →
    SDLInsPostW prog dw mI os str vals hm wk pblk hblk H mA' hv m1' pblk1 m2' hblk2 →
    QC (sdLIn dw dictB dictOff' dlen' sb soff w av nv ss (la - 2) m os) (str + 1) (n - 1) m2'

theorem sdLQStep_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (QC : SymState → Nat → Nat → Mem → Prop)
    (hqc : SDLQCStep prog gEnv m0 os0 QC) :
    SDLQStep prog gEnv m0 os0 (sdP prog gEnv m0 os0) (sdQ prog gEnv QC) := by
  intro mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv m la ss str n mI
    vals ih hsh hm wk hsz wblk pblk hblk H mA' hv m1' pblk1 m2' hblk2 hH hQ hn hpre hpost
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨hwm, hd, hqc0⟩ := sdQ_pin h hH hQ
  have hqc1 := hqc mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv m la
    ss str n mI vals ih hsh hm wk hsz wblk pblk hblk H mA' hv m1' pblk1 m2' hblk2 hH hd hqc0 hn hpre hpost
  obtain ⟨hdpre, _, hstrm, hsbm, hsbI, hw1, hw2, hw3, hs1, hs2, hs3⟩ := hd
  obtain ⟨vals0, ih0, hsh0, hm0, wk0, hsz0, wblk0, pblk0, hblk0, hpre0, hbnd0⟩ := hdpre hn
  have ewb : wblk0 = wblk := by
    have a := hpre0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have b := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [a] at b; exact Option.some.inj b
  subst ewb
  obtain ⟨_, shbA, _, _, _, _, _, hmut1, _, _, _, _, hmut2, _, _⟩ := id hpost
  have hsp := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsh' := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hst2 : m2'.blocks dw.stBid = mA'.blocks dw.stBid := (hmut2.2.1 _ hsh').trans (hmut1.2.1 _ hsp)
  have hsb2 : m2'.blocks sb = mI.blocks sb := sdLIns_frame hpost sb hsbI hs1 hs2 hs3
  refine ⟨sb, soff, dw, by simp [sdLS1, sdRegsY], by simp [sdLS1, sdRegsY], hwm, ⟨fun hn1 => ?_,
    (shbA.sh.sAt.of_blocks_eq hst2).weaken_vals, ?_, hsb2.trans hsbm, by rw [hsb2]; exact hsbI,
    hw1, hw2, hw3, hs1, hs2, hs3⟩, hqc1⟩
  · obtain ⟨b1, b2, b3⟩ := hbnd0 1 (by omega)
    refine ⟨_, _, _, _, _, _, wblk0, _, _,
      sdLIns_pre_next hpre hpost hw1 hw2 hw3 (by omega) (by rw [show str + 3 = str + 1 + 2 by omega]; exact b2)
        (by omega), fun j hj => ?_⟩
    obtain ⟨c1, c2, c3⟩ := hbnd0 (j + 1) (by omega)
    refine ⟨by omega, by rw [show str + 1 + j + 2 = str + (j + 1) + 2 by omega]; exact c2, by omega⟩
  · rw [readField?_congr_block prog.tags hst2, sd_readField_unchanged shbA.sh hok_d (fd := dcFd "strm") rfl
      (by decide)]
    exact hstrm

/-- `deflateSetDictionary_safe` with the outer invariant `sdP`, the measure `sdM1`, the exit facts `sdX`, and
the inner invariant `sdQ QC`. -/
theorem deflateSetDictionary_safe_of_core {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hneg : SDNegWrap prog gEnv) (QC : SymState → Nat → Nat → Mem → Prop)
    (hqi : SDLQInit prog gEnv m0 os0 (sdP prog gEnv m0 os0) (sdQ prog gEnv QC))
    (hqc : SDLQCStep prog gEnv m0 os0 QC)
    (hfillP : SDLAFillP prog gEnv m0 os0 (sdP prog gEnv m0 os0) (sdQ prog gEnv QC))
    (hpost : SDTailPost prog gEnv m0 os0 (sdX prog gEnv m0 os0)) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateSetDictionary_contract :=
  deflateSetDictionary_safe_of_loopHyps' h (sdP prog gEnv m0 os0) (sdQ prog gEnv QC) (sdX prog gEnv m0 os0)
    (sdLInit_holds h hneg) sdLRead_holds sdLReadSS_holds (sdLExit_holds h) hqi (sdLQPre_holds h QC)
    (sdLQStep_of h QC hqc) (sdLAView_holds h QC) hfillP (sdLAPin_holds h QC) hpost

end Zlib.Proof.DeflateApi
