import Zlib.Proof.Deflate.Api.Set.Dict16

/-!
# `deflateSetDictionary`: the outer invariant after the second `fill_window` (`Zlib.Proof.DeflateApiSetDict17`)

`sdLAFillP_of`: `SDLAFillP` for `P := sdP`, `Q := sdQ QC` from `SDLAFillPre` (`FillWindowPre` and the window
invariant for the entry witness at the call, after `s->strstart = str; s->lookahead = 2;`): `fill_window`'s strong
post re-establishes `sdP` (witness pinned by uniqueness at the call, `TypedCell` through the block-meta frame).
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- (fill pre) At the second `fill_window` call: `FillWindowPre` and the window invariant for the entry witness. -/
def SDLAFillPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (P : SymState → Mem → Prop)
    (Q : SymState → Nat → Nat → Mem → Prop) : Prop :=
  ∀ mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv (m : Mem) (la ss : Nat)
    (str : Nat) (mI mW : Mem),
    SDLHead prog gEnv m0 os0 P mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5
      av nv m la ss →
    Q (sdLIn dw dictB dictOff' dlen' sb soff w av nv ss (la - 2) m os) str 0 mI →
    SymHeap1B prog.tags mI os mW os dw.stBid 0 internalStateSchema
      ((FieldVals.empty.set "strstart" (.int .u32 (BitVec.ofNat 32 str))).set "lookahead"
        (.int .u32 (BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits 3).toInt -
          BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt))) ["lookahead", "strstart"] →
    FillWindowPre prog gEnv m0 os0 mW os [.ptr dw.stBid 0] ∧
      DeflateWindowInv prog.tags gEnv mW (.ptr sb soff) dw ∧ sdPX prog dw sb soff mW ∧
      sdEF prog os sb soff dw m5 mW

set_option maxHeartbeats 8000000 in
theorem sdLAFillP_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (QC : SymState → Nat → Nat → Mem → Prop)
    (hpre : SDLAFillPre prog gEnv m0 os0 (sdP prog gEnv m0 os0) (sdQ prog gEnv QC)) :
    SDLAFillP prog gEnv m0 os0 (sdP prog gEnv m0 os0) (sdQ prog gEnv QC) := by
  intro mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv m la ss str mI mW
    hH hQ shb
  obtain ⟨hfp, hwW, hxW, heW⟩ := hpre mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av
    nv m la ss str mI mW hH hQ shb
  refine ⟨hfp, fun mP hpo => ?_⟩
  have hxP := sdPX_fill hxW hwW hpo
  have heP := sdEF_trans' heW (sdEF_fill hwW hpo) (sdEF_hex (sdLPrem_win5 h hH.1).2.1 (sdLPrem_win5 h hH.1).2.2.1)
  have hw5 := (sdLPrem_win5 h hH.1).2.1
  obtain ⟨_, _, htcm, _, _⟩ := sdP_pin h hH.1 hH.2.1
  obtain ⟨_, hd, _⟩ := sdQ_pin h hH hQ
  obtain ⟨_, _, _, hsbm, hsbI, _, _, _, hsbst, _, _⟩ := hd
  have hWsb : mW.blocks sb = mI.blocks sb :=
    shb.sh.eff_block.2.2.1 sb hsbI (touchesBlock_nil _) hsbst id
  obtain ⟨_, _, sblk, hpt, hsbm0, _⟩ := id htcm
  cases hpt
  have hsbW : mW.blocks sb = some sblk := hWsb.trans (hsbm.trans hsbm0)
  have htcW := dc_typedCell_of_metaEq htcm hsbm0 hsbW (BlockMetaEq.refl _)
  obtain ⟨⟨hbase, _⟩, _⟩ := hpo
  obtain ⟨_, _, hlibP, sP, strmP, sbB, soffB, dwB, nI, nI', aI, aI', lk, lk', hargsB, hspB, hstrmB, hwinB, hwinPB,
    _, _, _, _, _, _, _, hlk', _, _, _, _, _, _, _, hss5, hpres, _⟩ := hbase
  subst hstrmB
  have eB : sP = .ptr dw.stBid 0 := (List.cons.inj hargsB).1.symm
  subst eB
  have eSt : dwB.stBid = dw.stBid := by injection hspB with e; exact e.symm
  have := DeflateWitness.unique_of_alloc eSt hwinB.1.toAllocInv hwW.1.toAllocInv
  subst this
  have e1 := hwinB.1.2.2.2.2.2.2.2.1
  rw [hwW.1.2.2.2.2.2.2.2.1] at e1
  simp only [Option.some.injEq, Val.ptr.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨str1, _, _, hs1, _⟩ := hss5
  obtain ⟨sblk', hsbP, hmeta⟩ := hpres.1 sblk hsbW
  exact ⟨sb, soff, dwB, by simp [sdLS0, sdRegsX], by simp [sdLS0, sdRegsX], hlibP, hwinPB, hw5,
    dc_typedCell_of_metaEq htcW hsbW hsbP hmeta, ⟨_, hlk'⟩, ⟨_, hs1⟩, hxP, heP⟩

/-- `deflateSetDictionary_safe` from the inner-loop entry (`SDLQInit`), the core step (`SDLQCStep`), the state at
the second `fill_window` call (`SDLAFillPre`) and the tail's post (`SDTailPost`). -/
theorem deflateSetDictionary_safe_of_core' {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hneg : SDNegWrap prog gEnv) (QC : SymState → Nat → Nat → Mem → Prop)
    (hqi : SDLQInit prog gEnv m0 os0 (sdP prog gEnv m0 os0) (sdQ prog gEnv QC))
    (hqc : SDLQCStep prog gEnv m0 os0 QC)
    (hfpre : SDLAFillPre prog gEnv m0 os0 (sdP prog gEnv m0 os0) (sdQ prog gEnv QC))
    (hpost : SDTailPost prog gEnv m0 os0 (sdX prog gEnv m0 os0)) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateSetDictionary_contract :=
  deflateSetDictionary_safe_of_core h hneg QC hqi hqc (sdLAFillP_of h QC hfpre) hpost

end Zlib.Proof.DeflateApi
