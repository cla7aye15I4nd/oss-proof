import Zlib.Proof.Deflate.Stored.Tail.I

/-!
# `deflate_stored` tail segment C1, no-fill path (`Zlib.Proof.DeflateStoredTailJ`)

`DsTailNoFillOk`: with `have == 0` after the clamp, the state is ready for the second `high_water` update
and satisfies `DsTailD` (including the fill facts) after it.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem ds_structAt_typedCell {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {vals : FieldVals}
    (hs : StructAt tags m b off internalStateSchema true vals) :
    TypedCell tags m (.ptr b off) (.structTy "internal_state") := by
  rcases hs.cell with ⟨blk, hb, hrw, hin, hal⟩
  refine ⟨b, off, blk, rfl, hb, hrw rfl, ?_, ?_⟩
  · rw [show sizeofTy tags (.structTy "internal_state") = internalStateSchema.size from hs.layoutOK.sizeEq]
    exact hin
  · rw [show alignofTy tags (.structTy "internal_state") = internalStateSchema.align from hs.layoutOK.alignEq]
    exact hal

theorem ds_inv_hw {tags : TypeEnv} {gEnv : Env} {m : Mem} {sp : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m sp dw) :
    ∃ hw ss, readNatField? tags m (.ptr dw.stBid 0) "internal_state" "high_water" = some hw ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧ ss ≤ hw := by
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, bsS, _, _, _, ssS, _, look, _, _, _, _, _, _, _, hwv, _, q1, _, _, _, q5,
    _, _, _, _, _, _, _, _, _, rhw, _, _, _, l4, _⟩
  exact ⟨hwv, ssS, rhw, q5, by omega⟩

theorem dsTailNoFillOk_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DsTailNoFillOk prog gEnv m0 os0 := by
  intro s0 s stBid flush mb used hr0 hs0 hent h3 hH0
  obtain ⟨r, stk, m, os⟩ := s
  obtain ⟨hc, hv, ws, ss, hH, hws, hss, hcl⟩ := h3
  simp only at hH hws hss hcl hH0
  have hv0 : hv = 0 := ds_reg_u32_uniq hH hH0
  subst hv0
  have hc0 := hc
  obtain ⟨hstk, hsr, _, dw, sb, soff, ai, hstd, hinv, hstrm, hai, htc, hsbo⟩ := ds_tailC_facts hc
  subst hstk hstd
  obtain ⟨hb, hlast0, hflush⟩ := hc0
  obtain ⟨hw, ss2, rhw, rss2, hle⟩ := ds_inv_hw hinv
  obtain ⟨wsz, ws2, _, _, _, hwz, hws2, _, _, e1, _, _, _, _⟩ := ds_inv_win hinv
  have ews : ws2 = ws := Option.some.inj (hws2.symm.trans hws)
  have ess : ss2 = ss := Option.some.inj (rss2.symm.trans hss)
  subst ews ess
  have hsb_st : sb ≠ dw.stBid := fun e => hsbo (by simp [e, DeflateWitness.ownedList])
  refine ⟨rfl, hsr, ⟨hw, ss2, rhw, rss2⟩, ⟨sb, soff, hsb_st, htc⟩,
    ds_structAt_typedCell (TreesCore.DeflateStateInvCore.to_structAt_empty h hinv.1), fun m' hstep => ?_⟩
  obtain ⟨hw', ss', e2, e3, hcase⟩ := hstep
  have ehw : hw' = hw := Option.some.inj (e2.symm.trans rhw)
  have ess' : ss' = ss2 := Option.some.inj (e3.symm.trans rss2)
  subst ehw ess'
  rcases hcase with ⟨_, rfl⟩ | ⟨hlt, _⟩
  · refine ⟨hb, hlast0, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
    intro sb' soff' ai' ss'' bs wsz' f1 f2 f3 f4 f5
    have es := f1.symm.trans hstrm
    simp only [Option.some.injEq, Val.ptr.injEq] at es
    obtain ⟨e6, e7⟩ := es
    subst e6 e7
    have eai : ai' = ai := Option.some.inj (f2.symm.trans hai)
    have ess3 : ss'' = ss' := Option.some.inj (f3.symm.trans rss2)
    have ewz : wsz' = wsz := Option.some.inj (f5.symm.trans hwz)
    subst eai ess3 ewz
    obtain ⟨hmin, hbs⟩ := hcl sb' soff' ai' bs wsz' hstrm hai f4 hwz
    rw [show (0 : BitVec IntKind.u32.bits).toNat = 0 from rfl] at hmin
    refine ⟨fun hpos => ?_, fun hf0 hf4 hai0 => ?_⟩
    · have hz : ws2 - ss'' = 0 := by omega
      have := hbs (by omega)
      omega
    · rcases hflush with h0 | h4 | hall
      · exact absurd h0 hf0
      · exact absurd h4 hf4
      · rcases hall sb' soff' hstrm ai' ss'' bs hai rss2 f4 with hne | hne
        · exact absurd hai0 hne
        · exact hne
  · exact absurd hle (by omega)

end Zlib.Proof
