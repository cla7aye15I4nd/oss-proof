import Zlib.Proof.Deflate.Api.Prime.Basic
import Zlib.Proof.Deflate.Api.Prime.Bits

/-!
# `deflatePrime` segment (d): the `_tr_flush_bits(s)` call (`Zlib.Proof.DeflateApiPrimeFlush`)

`primeFlush_pre` discharges `TrFlushBitsPre'` (the precondition of `trFlushBitsSpec'`) at the call
in the `do … while (bits)` body; `primeFlush_post` turns `FrozenTrFlushBitsPost` back into the
loop facts: full `DeflateStateInv`, `bi_valid < 8`, the output budget
`pend + (bi_valid + r) / 8` is unchanged for every remaining bit count `r`, the fields read by
the loop are unchanged, and the effect stays within `dw.ownedList`.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem primeFlush_pre {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {bv pend pbsz : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hcore : DeflateStateInvCore prog.tags gEnv m (.ptr sb soff) dw)
    (htail : DeflateStateRestTail prog.tags m dw) (hsb : sb ∉ dw.ownedList)
    (hbv : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv)
    (hpend : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend)
    (hpbsz : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbsz)
    (hpo : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0))
    (hsn : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)
    (hbud : pend + bv / 8 ≤ pbsz) (hbv16 : bv ≤ 16) :
    Zlib.Proof.TreesCore.TrFlushBitsPre' prog gEnv m0 os0 m os [.ptr dw.stBid 0] :=
  ⟨hlib, .ptr dw.stBid 0, .ptr sb soff, sb, soff, dw, bv, pend, pbsz, rfl, rfl, rfl, hcore, htail, hsb,
    hbv, hpend, hpbsz, fun _ => hpo, fun _ => hsn, fun _ => by omega, fun _ => by omega⟩

/-- Facts after `_tr_flush_bits(s)` used by the `deflatePrime` loop. -/
theorem primeFlush_post {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {bv pend : Nat} {ret : Val}
    (hcore : DeflateStateInvCore prog.tags gEnv m (.ptr sb soff) dw)
    (hbv : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv)
    (hpend : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend)
    (hbv16 : bv ≤ 16)
    (hpost : FrozenTrFlushBitsPost prog gEnv m0 os0 m os [.ptr dw.stBid 0] ret m' os') :
    os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os ∧
    DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw ∧
    (∃ pend' bv', readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending" = some pend' ∧
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv' ∧
      bv' < 8 ∧ ∀ r, pend' + (bv' + r) / 8 = pend + (bv + r) / 8) ∧
    (∀ fld, fld ∉ (["bi_buf", "bi_valid", "pending"] : List String) →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) ∧
    LocalEffect m m' os os [] (fun b => b ∈ dw.ownedList) (fun _ => False) (fun _ => False) := by
  obtain ⟨⟨_, hos, hlib', sPtr, strmPtr, dwX, pX, pX', bX, bX', harg, hsp, hcX, hinvX, hp0, hp1, hb0, hb1,
    hbv_eq, hp_eq, _, hun, hfp, _, _⟩, _, _, _, _, heff⟩ := hpost
  injection harg with harg1; subst harg1
  injection hsp with hst
  have hdw : dwX = dw := DeflateWitness.unique_of_alloc hst.symm hcX.toAllocInv hcore.toAllocInv
  subst hdw
  have hstrm : strmPtr = .ptr sb soff := by
    have e := hcX.2.2.2.2.2.2.2.1.symm.trans hcore.2.2.2.2.2.2.2.1
    exact Option.some.inj e
  subst hstrm hos
  have e1 : bX = bv := Option.some.inj (hb0.symm.trans hbv)
  have e2 : pX = pend := Option.some.inj (hp0.symm.trans hpend)
  subst e1 e2
  refine ⟨rfl, hlib', hinvX, ⟨pX', bX', hp1, hb1, ?_, ?_⟩, hun, ?_⟩
  · rw [hbv_eq]; (repeat' split) <;> omega
  · intro r; rw [hbv_eq, hp_eq]; (repeat' split) <;> omega
  · refine (Zlib.Proof.TreesCore.localEffect_tighten_of_framePreserved heff hfp).mono
      (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
    rintro b (rfl | ⟨_, rfl⟩) <;> simp [DeflateWitness.ownedList]

end Zlib.Proof.DeflateApi
