import Zlib.Proof.Deflate.Api.Set.DictEF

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
    DeflateWindowInv prog.tags gEnv s0.mem (.ptr sbP soffP) dwP ∧
    TypedCell prog.tags m (.ptr sbP soffP) (.structTy "z_stream_s") ∧
    (∃ la, readNatField? prog.tags m (.ptr dwP.stBid 0) "internal_state" "lookahead" = some la) ∧
    (∃ ss, readNatField? prog.tags m (.ptr dwP.stBid 0) "internal_state" "strstart" = some ss) ∧
    sdPX prog dwP sbP soffP m ∧ sdEF prog s0.os sbP soffP dwP s0.mem m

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
    TypedCell prog.tags m5 (.ptr sb soff) (.structTy "z_stream_s") ∧
    (∃ la, readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "lookahead" = some la) ∧
    (∃ ss, readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, _, _,
    a23, a24, a25, _, a27⟩ := hp
  obtain ⟨_, hw, htc4, _⟩ := dapiW_sdWinInv2 h mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize
    hsize a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 mA m4 a23 a24 a25
  obtain ⟨⟨hbase, _⟩, _⟩ := a27
  obtain ⟨_, _, hlib5, sP, strmP, sbB, soffB, dwB, nI, nI', aI, aI', lk, lk', hargsB, hspB, hstrmB, hwinB, hwin5B,
    _, _, _, _, _, _, _, hlk', _, _, _, _, _, _, _, hss5, hpres, _⟩ := hbase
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
  obtain ⟨_, _, sblk, hpt, hsb4, _⟩ := id htc4
  cases hpt
  obtain ⟨sblk', hsb5, hmeta⟩ := hpres.1 sblk hsb4
  exact ⟨hlib5, hwin5B, dc_typedCell_of_metaEq htc4 hsb4 hsb5 hmeta, ⟨_, hlk'⟩, ⟨_, hs1⟩⟩

theorem sdP_stBid {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {dw : DeflateWitness} {dictB : BlockId} {dictOff' : Int64} {dlen' : BitVec IntKind.u32.bits}
    {sb : BlockId} {soff : Int64} {w : Int} {av : Nat} {nv : Val} {m5 : Mem} {os : OSState} {m : Mem}
    (hP : sdP prog gEnv m0 os0 (sdLS0 dw dictB dictOff' dlen' sb soff w av nv m5 os) m) :
    (∃ la, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some la) ∧
    (∃ ss, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss) := by
  obtain ⟨sbP, soffP, dwP, hs, _, _, _, _, _, hla, hss, _⟩ := hP
  have e : dwP.stBid = dw.stBid := by
    simp [sdLS0, sdRegsX] at hs
    exact hs.symm
  rw [e] at hla hss
  exact ⟨hla, hss⟩

theorem sdLInit_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hneg : SDNegWrap prog gEnv) :
    SDLInit prog gEnv m0 os0 (sdP prog gEnv m0 os0) := by
  intro mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv hp
  obtain ⟨hlib5, hwin5, htc5, hla, hss⟩ := sdLPrem_win5 h hp
  obtain ⟨hx4, hw4⟩ := sdPX_m4 h hneg hp
  have hx5 := sdPX_fill hx4 hw4 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨sb, soff, dw, by simp [sdLS0, sdRegsX], by simp [sdLS0, sdRegsX], hlib5, hwin5, hwin5, htc5, hla, hss, hx5, sdEF_refl prog os sb soff dw m5⟩

theorem sdLRead_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    SDLRead prog gEnv m0 os0 (sdP prog gEnv m0 os0) := by
  intro mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv m _ hP
  exact (sdP_stBid hP).1

theorem sdLReadSS_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    SDLReadSS prog gEnv m0 os0 (sdP prog gEnv m0 os0) := by
  intro mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv m _ hP
  exact (sdP_stBid hP).2

/-- `sdP` at a loop head, for the entry witness and stream (pinned by uniqueness at the loop-entry memory). -/
theorem sdP_pin {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {mc : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {dictB : BlockId} {dictOff : Int64} {dlen : BitVec IntKind.u32.bits} {w : Int} {mR m1 m2 m3 : Mem}
    {dictOff' : Int64} {dlen' : BitVec IntKind.u32.bits} {wsize hsize : Nat} {mA m4 m5 : Mem} {av : Nat} {nv : Val}
    {m : Mem}
    (hp : SDLPrem prog gEnv m0 os0 mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize
      mA m4 m5 av nv)
    (hP : sdP prog gEnv m0 os0 (sdLS0 dw dictB dictOff' dlen' sb soff w av nv m5 os) m) :
    LibGlobalsOk prog gEnv m0 os0 m os ∧ DeflateWindowInv prog.tags gEnv m (.ptr sb soff) dw ∧
    TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s") ∧
    (∃ la, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some la) ∧
    (∃ ss, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss) ∧
    sdPX prog dw sb soff m ∧ sdEF prog os sb soff dw m5 m := by
  obtain ⟨sbP, soffP, dwP, hs, hst, hlib, hwin, hwin0, htc, hla, hss, hx, he⟩ := hP
  have e : dwP.stBid = dw.stBid := by
    simp [sdLS0, sdRegsX] at hs
    exact hs.symm
  have e2 : sbP = sb ∧ soffP = soff := by
    simp [sdLS0, sdRegsX] at hst
    exact ⟨hst.1.symm, hst.2.symm⟩
  obtain ⟨rfl, rfl⟩ := e2
  have hw5 := (sdLPrem_win5 h hp).2.1
  have := DeflateWitness.unique_of_alloc e hwin0.1.toAllocInv hw5.1.toAllocInv
  subst this
  exact ⟨hlib, hwin, htc, hla, hss, hx, he⟩

theorem sd_core_bound {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness} {ss la : Nat}
    (h : DeflateStateInvCore tags gEnv m strmPtr dw)
    (hss : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hla : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some la) :
    ss + la ≤ 65536 := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwinf, _⟩
  rcases hwinf with ⟨wb, ws, wm, wz, _, _, _, _, _, hb2, hb3, _, hb5, _, _, _, _, _, _, _, hpos⟩
  rcases hpos with ⟨_, _, _, _, st, _, lk, _, _, _, _, _, _, _, _, _, _, _, _, _, hst, _, hlk, _, _, _, _, _, _, _, _,
    _, hle, _⟩
  rw [hss] at hst; rw [hla] at hlk
  injection hst with e1; injection hlk with e2
  subst e1 e2
  have : 2 ^ wb ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hb2
  omega

/-- The concrete loop-exit facts: the window invariant at exit and the loop-entry premises. -/
def sdX (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : SDExitX :=
  fun mc os sb soff dw av nv w m' =>
    DeflateWindowInv prog.tags gEnv m' (.ptr sb soff) dw ∧
    ∃ (dictB : BlockId) (dictOff : Int64) (dlen : BitVec IntKind.u32.bits) (mR m1 m2 m3 : Mem) (dictOff' : Int64)
      (dlen' : BitVec IntKind.u32.bits) (wsize hsize : Nat) (mA m4 m5 : Mem),
      SDLPrem prog gEnv m0 os0 mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize
        mA m4 m5 av nv ∧ sdEF prog os sb soff dw m5 m'

theorem sdLExit_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    SDLExit prog gEnv m0 os0 (sdP prog gEnv m0 os0) (sdX prog gEnv m0 os0) := by
  intro mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv m la strV nV
    hp hP hla hla3
  obtain ⟨hlibm, hwinm, htcm, _, ⟨ss, hss⟩, _, hem⟩ := sdP_pin h hp hP
  have hok_d := internalStateLayoutOK_of_init h
  have hok_s := zStreamLayoutOK_of_init h
  have hsb_st : sb ≠ dw.stBid := fun e => hp.2.2.2.2.1 (by rw [e]; simp [DeflateWitness.ownedList])
  obtain ⟨_, hla_rf⟩ := dapiL_readField_u32 hok_d rfl (by deflate_schema_field_tac) rfl hla
  obtain ⟨_, hss_rf⟩ := dapiL_readField_u32 hok_d rfl (by deflate_schema_field_tac) rfl hss
  have hS0 := Zlib.Proof.TreesCore.DeflateStateInvCore.to_structAt_empty h hwinm.1
  have hS := (hS0.withField (fld := "lookahead") (fd := dcFd "lookahead") rfl
    (readVal_of_readField?_schema hok_d rfl rfl hla_rf)).withField (fld := "strstart") (fd := dcFd "strstart") rfl
    (readVal_of_readField?_schema hok_d rfl rfl hss_rf)
  have hbd := sd_core_bound hwinm.1 hss hla
  have hnv := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnv_sh : nv = .null ∨ ∃ pb po, nv = .ptr pb po :=
    dapi_readVal_ptr_shape rfl (readVal_of_readField?_schema hok_s rfl rfl hnv)
  exact ⟨.ptr dictB dictOff', dlen', strV, nV, m, la, ss, rfl, hlibm, hsb_st, hS,
    Zlib.Proof.typedCell_to_structAt_zStream h htcm, hla3, by omega, hnv_sh, hwinm,
    dictB, dictOff, dlen, mR, m1, m2, m3, dictOff', dlen', wsize, hsize, mA, m4, m5, hp, hem⟩

end Zlib.Proof.DeflateApi
