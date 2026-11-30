import Zlib.Proof.Deflate.Api.Params.Params13

/-!
# `deflateParams` segment 4b, preliminaries (`Zlib.Proof.DeflateApiParams14`)

`dap_slidePre`: the precondition of the standalone S7a call `slide_hash(s)` (`slideHashSpec`) holds in every
state satisfying `DeflateStateInv`; with `slideHashSpec`'s post (`head`/`prev` slide maps) and
`dap_chain_after_slide` it gives the new-level chain clauses (P3).
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

theorem dap_structAt_typedCell {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {vals : FieldVals}
    (hs : StructAt tags m b off internalStateSchema true vals) :
    TypedCell tags m (.ptr b off) (.structTy "internal_state") := by
  rcases hs.cell with ⟨blk, hb, hrw, hin, hal⟩
  refine ⟨b, off, blk, rfl, hb, hrw rfl, ?_, ?_⟩
  · rw [show sizeofTy tags (.structTy "internal_state") = internalStateSchema.size from hs.layoutOK.sizeEq]
    exact hin
  · rw [show alignofTy tags (.structTy "internal_state") = internalStateSchema.align from hs.layoutOK.alignEq]
    exact hal

theorem dap_slidePre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw) :
    SlideHashPre prog gEnv m0 os0 m os [.ptr dw.stBid 0] := by
  obtain ⟨wbits, wsize, _, _, _, rws, _, _, h9, h15, hws, _, _, _, _, rprev, hprevrw, hpal, hnp, hhash, _⟩ :=
    hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, hbits, hsize, _, _, hblk, _, _, rhs, _, _, h8, h16, hhs, _, _, _, _, rhead, hhb, hhk, hhp, hhsz,
    hhal, hhbase, hhv⟩ := hhash
  have hw1 : 2 ^ 9 ≤ wsize := hws ▸ Nat.pow_le_pow_right (by decide) h9
  have hw2 : wsize ≤ 2 ^ 15 := hws ▸ Nat.pow_le_pow_right (by decide) h15
  have hh1 : 2 ^ 8 ≤ hsize := hhs ▸ Nat.pow_le_pow_right (by decide) h8
  have hh2 : hsize ≤ 2 ^ 16 := hhs ▸ Nat.pow_le_pow_right (by decide) h16
  exact ⟨hlib, dw, .ptr dw.stBid 0, wsize, hsize, hblk, rfl, rfl, hinv.1.1, hinv.1.2.1,
    dap_structAt_typedCell (dap_stCell h hinv), rws, rhs, by omega, by omega, by omega, by omega, rprev, hprevrw,
    hpal, hnp, rhead, hhb, hhk, hhp, hhsz, hhal, hhbase, fun i hi => (hhv i hi).imp fun _ hv => hv.1⟩

end Zlib.Proof.DeflateApiParams
