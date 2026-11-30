import Zlib.Proof.Gzread.Look.Init2Pre

/-! # `gz_look`: the internal `inflateReset` precondition from the `gz_state` invariant
(`Zlib.Proof.GzreadLookResetPre`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzL_gz_not_mem_stream {gw : GzWitness} {iw : InflateWitness} (hnd : gw.ownedList.Nodup)
    (hst : gw.stream? = some (.inl iw)) : gw.gzBid ∉ iw.ownedList := by
  intro hm
  simp only [GzWitness.ownedList, List.cons_append, List.nodup_cons] at hnd
  apply hnd.1
  simp only [List.mem_cons, List.mem_append, hst, GzWitness.streamOwnedList]
  exact Or.inr (Or.inr hm)

theorem gzL_stream_mem_owned {gw : GzWitness} {iw : InflateWitness} (hst : gw.stream? = some (.inl iw)) :
    ∀ b ∈ iw.ownedList, b ∈ gw.ownedList := by
  intro b hb
  simp [GzWitness.ownedList, hst, GzWitness.streamOwnedList, hb]

/-- `InflateResetPre` for `&state->strm` of a live `GZ_READ` handle with allocated buffers. -/
theorem gzLook_resetPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {tP cX cI : Bool} {m : Mem} {os : OSState} {gw : GzWitness} {sz : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hinv : GzStateInvBase tP cX cI prog.tags gEnv m gw)
    (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList)
    (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247) :
    InflateResetPre prog gEnv m0 os0 m os [.ptr gw.gzBid (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))] := by
  have hnd := hinv.1
  rcases hinv with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, mode, fd, size, want, direct, again, past, level, strategy,
    skip, err, xHave, xPos, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, b1, b2, b3, b4, b5, b6, b7, b8, b9,
    b10, hmr, hmw, hsz0, hread, hwrite⟩
  rw [f3] at hsz; cases hsz
  rw [f1] at hmode; cases hmode
  obtain ⟨_, inBid, outBid, iw, inBlk, outBlk, _, _, hst, _, _, _, _, _, _, _, _, _, _, _, _, hisi, _⟩ :=
    hread ⟨hpos, rfl⟩
  have hoff : (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) = (136 : Int64) := by decide
  rw [hoff]
  have hz := gzStrm_structAt h (gzState_to_structAt_empty h hgz_blk hpath_f)
  exact ⟨hlib, _, gw.gzBid, 136, iw, rfl, rfl, gzL_structAt_typedCell_zStream hz, hisi,
    gzL_gz_not_mem_stream hnd hst, fun b hb => hfresh b (gzL_stream_mem_owned hst b hb)⟩

end Zlib.Proof
