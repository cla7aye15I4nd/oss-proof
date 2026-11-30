import Zlib.Proof.Deflate.Api.Set.Dict17

/-!
# `deflateSetDictionary`: the inner-loop entry data (`Zlib.Proof.DeflateApiSetDict18`)

`sdQData_init`: from the window invariant at a loop head (`strstart = ss`, `lookahead = la ≥ 3`) the insert-step
data `sdQData` at `str = ss`, `n = la - 2` (state view with `ins_h` / `hash_shift` / `hash_mask` / `window` /
`prev` / `head` / `w_mask`, the hash and window geometry, the `prev` / `head` blocks, the window bytes below
`high_water ≥ strstart + lookahead`). `SDLQInit` then reduces to the core's entry `SDLQCInit`.

Remaining obligations of `deflateSetDictionary_safe_of_core''`: `SDLQCInit`, `SDLQCStep` (a core `QC` of the
inner invariant, to be chosen), `SDLAFillPre` (`FillWindowPre` and `DeflateWindowInv` at the second `fill_window`
call) and `SDTailPost`. Notes for `SDLAFillPre`: at a loop head `lookahead ≥ 3`, so `DeflateBaseRestExtra`'s
`3 ≤ lookahead → insert = 0` gives `insert = 0`, which the loop does not change; the inserted `head` entries are
`str < strstart'` (`strstart' = str` at the call), so `DeflateStrictHeadExtra`'s `hv = 0 ∨ hv + insert < strstart`
is restored; the transfer from the loop-head window invariant is `dapiW_transfer` (changed fields `ins_h`,
`strstart`, `lookahead`, plus the `prev` / `head` contents), so `QC` should carry the `StBytesOutside` frame of the
state block, `NonPtrBytes` of `prev`, and the relaxed head bound `hv = 0 ∨ hv < str` with `hv < 2 * w_size`.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

set_option maxHeartbeats 8000000 in
theorem sdQData_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {ss la : Nat}
    (hcore : DeflateStateInvCore prog.tags gEnv m (.ptr sb soff) dw)
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s")) (hsb : sb ∉ dw.ownedList)
    (hss : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hla : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some la) :
    sdQData prog dw sb soff m ss (la - 2) m := by
  have hok_d := internalStateLayoutOK_of_init h
  have hS0 := Zlib.Proof.TreesCore.DeflateStateInvCore.to_structAt_empty h hcore
  rcases hcore with ⟨hnodup, _, _, _, _, _, _, hstrm, _, _, _, _, hwinf, _⟩
  rcases hwinf with ⟨wb, ws, wm, wz, _, _, hwm_r, _, hb1, hb2, hb3, hb4, hb5, hwin_ptr, hwin_blk, hprv_ptr,
    hprv_blk, hprv_ba, _, hhash, hpos⟩
  rcases hhash with ⟨insH, hbits, hsz, hmask, hshift, hblk, hih_r, _, _, hhm_r, hsh_r, _, hh2, hh3, hh4, _, hh6,
    _, hhd_ptr, hhblk, _, hhperm, hhsize, _, hhba, hhrd⟩
  rcases hpos with ⟨_, _, _, _, st, _, lk, _, _, _, _, _, _, _, hw, wblk, _, _, _, _, hst, _, hlk, _, _, _, _, _, _, _,
    _, _, hle1, _, hle2, _, _, _, _, _, _, _, _, hwblk, hwinit⟩
  rw [hss] at hst; rw [hla] at hlk
  injection hst with e1; injection hlk with e2
  subst e1 e2
  have hp15 : 2 ^ wb ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hb2
  have hp16 : 2 ^ hbits ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hh2
  have hp1 : 1 ≤ 2 ^ hbits := Nat.one_le_two_pow
  obtain ⟨wblk', hwb', _, _, hwsz, _⟩ := hwin_blk
  rw [hwblk] at hwb'; injection hwb' with ew; subst ew
  obtain ⟨pblk, hpb, _, hpperm, hpsz, _⟩ := hprv_blk
  have hnd : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hsw, hsp, hsh, _⟩, ⟨hwp, hwh, _⟩, ⟨hph, _⟩, _⟩ := hnd
  have hsb' : sb ≠ dw.stBid ∧ sb ≠ dw.winBid ∧ sb ≠ dw.prevBid ∧ sb ≠ dw.headBid := by
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb
    exact ⟨hsb.1, hsb.2.1, hsb.2.2.1, hsb.2.2.2.1⟩
  obtain ⟨_, _, sblk, hpt, hsbm, _⟩ := id htc
  cases hpt
  obtain ⟨_, hih_rf⟩ := dapiL_readField_u32 hok_d rfl (by deflate_schema_field_tac) rfl hih_r
  obtain ⟨_, hsh_rf⟩ := dapiL_readField_u32 hok_d rfl (by deflate_schema_field_tac) rfl hsh_r
  obtain ⟨_, hhm_rf⟩ := dapiL_readField_u32 hok_d rfl (by deflate_schema_field_tac) rfl hhm_r
  obtain ⟨_, hwm_rf⟩ := dapiL_readField_u32 hok_d rfl (by deflate_schema_field_tac) rfl hwm_r
  have hS := ((((((hS0.withField (fld := "ins_h") (fd := dcFd "ins_h") rfl
      (readVal_of_readField?_schema hok_d rfl rfl hih_rf)).withField (fld := "hash_shift") (fd := dcFd "hash_shift") rfl
      (readVal_of_readField?_schema hok_d rfl rfl hsh_rf)).withField (fld := "hash_mask") (fd := dcFd "hash_mask") rfl
      (readVal_of_readField?_schema hok_d rfl rfl hhm_rf)).withField (fld := "window") (fd := dcFd "window") rfl
      (readVal_of_readField?_schema hok_d rfl rfl hwin_ptr)).withField (fld := "prev") (fd := dcFd "prev") rfl
      (readVal_of_readField?_schema hok_d rfl rfl hprv_ptr)).withField (fld := "head") (fd := dcFd "head") rfl
      (readVal_of_readField?_schema hok_d rfl rfl hhd_ptr)).withField (fld := "w_mask") (fd := dcFd "w_mask") rfl
      (readVal_of_readField?_schema hok_d rfl rfl hwm_rf)
  subst hb3 hb4 hh3 hh4
  refine ⟨fun hn => ⟨_, _, hshift, 2 ^ hbits - 1, wb, 2 ^ hbits, wblk, pblk, hblk, ⟨hS, by vc_field_vals_tac,
    by vc_field_vals_tac, by vc_field_vals_tac, by vc_field_vals_tac, by vc_field_vals_tac, by vc_field_vals_tac,
    by vc_field_vals_tac, hb2, by omega, by omega, by omega, by omega, hwblk, by omega, hwinit _ (by omega), hpb,
    hpperm, hpsz, hprv_ba pblk hpb, hhblk, hhperm, hhsize, hhba, fun i hi => ?_, hsp, hsh, hph⟩, fun j hj => ?_⟩,
    hS0, hstrm, rfl, by rw [hsbm]; rfl, Ne.symm hsw, hwp, hwh, hsb'.1, hsb'.2.2.1, hsb'.2.2.2⟩
  · obtain ⟨hv, h1, _⟩ := hhrd i hi
    exact ⟨hv, h1⟩
  · exact ⟨by omega, hwinit _ (by omega), by omega⟩

/-- (inner core entry) The abstract core holds at the inner-loop entry. -/
def SDLQCInit (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (QC : SymState → Nat → Nat → Mem → Prop) :
    Prop :=
  ∀ mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv (m : Mem) (la ss : Nat),
    SDLHead prog gEnv m0 os0 (sdP prog gEnv m0 os0) mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff'
      dlen' wsize hsize mA m4 m5 av nv m la ss →
    QC (sdLIn dw dictB dictOff' dlen' sb soff w av nv ss (la - 2) m os) ss (la - 2) m

theorem sdLQInit_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (QC : SymState → Nat → Nat → Mem → Prop)
    (hqi : SDLQCInit prog gEnv m0 os0 QC) :
    SDLQInit prog gEnv m0 os0 (sdP prog gEnv m0 os0) (sdQ prog gEnv QC) := by
  intro mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv m la ss hH
  obtain ⟨hp, hP, hla, _, hss⟩ := id hH
  obtain ⟨_, hwinm, htcm, _, _⟩ := sdP_pin h hp hP
  exact ⟨sb, soff, dw, by simp [sdLS1, sdRegsY], by simp [sdLS1, sdRegsY], hwinm,
    sdQData_init h hwinm.1 htcm hp.2.2.2.2.1 hss hla,
    hqi mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv m la ss hH⟩

/-- `deflateSetDictionary_safe` from the inner invariant's core (`SDLQCInit`, `SDLQCStep`), the state at the
second `fill_window` call (`SDLAFillPre`) and the tail's post (`SDTailPost`). -/
theorem deflateSetDictionary_safe_of_core'' {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hneg : SDNegWrap prog gEnv) (QC : SymState → Nat → Nat → Mem → Prop)
    (hqci : SDLQCInit prog gEnv m0 os0 QC) (hqc : SDLQCStep prog gEnv m0 os0 QC)
    (hfpre : SDLAFillPre prog gEnv m0 os0 (sdP prog gEnv m0 os0) (sdQ prog gEnv QC))
    (hpost : SDTailPost prog gEnv m0 os0 (sdX prog gEnv m0 os0)) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateSetDictionary_contract :=
  deflateSetDictionary_safe_of_core' h hneg QC (sdLQInit_of h QC hqci) hqc hfpre hpost

end Zlib.Proof.DeflateApi
