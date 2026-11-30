import Zlib.Proof.Deflate.Main.LocalMut
import Zlib.Proof.Deflate.Main.PreCongr

/-!
# `deflate()` — local steps across `status` / `last_flush` writes (`Zlib.Proof.DeflateMainTrlLocal2`)

Both fields are rest-predicate reads since the merge; the slack is re-established with `dm_slack_lf`
(I10) and `dmt_slack_st0` (I7 from `sym_next = 0` when the new status is below `BUSY_STATE`).
-/

namespace Zlib.Proof.DeflateMainTrl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

theorem dmt_slack_st0 {tags : TypeEnv} {m m' : Mem} {dw : DeflateWitness}
    (hT : ∀ fld, fld ≠ "status" → readField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
      readField? tags m (.ptr dw.stBid 0) "internal_state" fld)
    {kst : Int} (hk : readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "status" = some kst)
    (hkx : kst < 113 → readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)
    (hk42 : kst ≠ 42 ∧ kst ≠ 666)
    (hold : ∃ v, readIntField? tags m (.ptr dw.stBid 0) "internal_state" "status" = some v)
    (h : DeflateRestSlack tags m dw) : DeflateRestSlack tags m' dw := by
  intro a b c d e f g k l n o h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have tN : ∀ fld, fld ≠ "status" → readNatField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readNatField?; rw [hT fld hf]
  have tI : ∀ fld, fld ≠ "status" → readIntField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readIntField?; rw [hT fld hf]
  obtain ⟨st0, r0⟩ := hold
  rw [tN _ (by decide)] at h1 h2 h3 h8 h9
  rw [tI _ (by decide)] at h4 h5 h6 h7 h11
  have en : n = kst := by rw [hk] at h10; exact (Option.some.inj h10).symm
  subst en
  obtain ⟨i1, i2, i3, i4, i5, i6, _, i8, i9, i10, _⟩ := h a b c d e f g k l st0 o h1 h2 h3 h4 h5 h6 h7 h8 h9 r0 h11
  refine ⟨i1, i2, i3, i4, i5, i6, fun hn => ?_, i8, i9, i10, fun h42 => ?_, fun h6 => absurd h6 hk42.2⟩
  · have hs := hkx hn
    rw [hs] at h1; injection h1 with e; exact e.symm
  · rcases h42 with e | e <;> exact absurd e (by first | exact hk42.1 | exact hk42.2)

/-- `dmt_local_mut` for a `status` write. -/
theorem dmt_local_mut_st {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mA mB : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {lo hi : Nat}
    (hlibA : LibGlobalsOk prog gEnv m0 os0 mA os) (hinvA : DeflateStateInv prog.tags gEnv mA (.ptr sb soff) dw)
    (hslA : DeflateRestSlack prog.tags mA dw) (hfresh : (m0.blocks dw.stBid).isNone = true)
    (hmut : MemMutRange mA mB dw.stBid lo hi) (hinvB : DeflateStateInv prog.tags gEnv mB (.ptr sb soff) dw)
    (hT : ∀ fld, fld ≠ "status" → readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" fld)
    {k : Int} (hk : readIntField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "status" = some k)
    (hkx : k < 113 → readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)
    (hk42 : k ≠ 42 ∧ k ≠ 666)
    (hwr : ∀ w, readIntField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "wrap" = some w → w ≠ 0 →
      ∃ w', readIntField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "wrap" = some w' ∧ w' ≠ 0) :
    DMLocal prog gEnv m0 os0 mA mB os sb soff dw := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨st0, rst, _⟩, _⟩ := hinvA.1
  exact DeflateMain.dm_local_mut' "status" hlibA hinvA hfresh hmut hinvB hT
    (dmt_slack_st0 hT hk hkx hk42 ⟨_, rst⟩ hslA) (by decide) hwr

/-- A new status `113` makes the `sym_next` premise of `dmt_local_mut_st` vacuous. -/
theorem dmt_st113 {tags : TypeEnv} {mA mB : Mem} {dw : DeflateWitness}
    (h : readIntField? tags mB (.ptr dw.stBid 0) "internal_state" "status" = some 113) :
    ∀ v, readIntField? tags mB (.ptr dw.stBid 0) "internal_state" "status" = some v → v < 113 →
      readNatField? tags mA (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
  intro v hv hlt; rw [h] at hv; injection hv with e; omega

/-- `dmt_local_mut` for the `last_flush = -1` write. -/
theorem dmt_local_mut_lf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mA mB : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {lo hi : Nat}
    (hlibA : LibGlobalsOk prog gEnv m0 os0 mA os) (hinvA : DeflateStateInv prog.tags gEnv mA (.ptr sb soff) dw)
    (hslA : DeflateRestSlack prog.tags mA dw) (hfresh : (m0.blocks dw.stBid).isNone = true)
    (hmut : MemMutRange mA mB dw.stBid lo hi) (hinvB : DeflateStateInv prog.tags gEnv mB (.ptr sb soff) dw)
    (hT : ∀ fld, fld ≠ "last_flush" → readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" fld)
    (hrdB : readIntField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "last_flush" = some (-1))
    (hwr : ∀ w, readIntField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "wrap" = some w → w ≠ 0 →
      ∃ w', readIntField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "wrap" = some w' ∧ w' ≠ 0) :
    DMLocal prog gEnv m0 os0 mA mB os sb soff dw :=
  DeflateMain.dm_local_mut' "last_flush" hlibA hinvA hfresh hmut hinvB hT
    (dm_slack_lf hinvA hT (fun v hv => by rw [hrdB] at hv; injection hv with e; subst e; decide) hslA)
    (by decide) hwr

end Zlib.Proof.DeflateMainTrl
