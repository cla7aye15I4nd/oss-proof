import Zlib.Proof.Gzwrite.Zero.Top
import Zlib.Proof.Gzwrite.Comp.EntryRet

/-! # `gz_zero` entry fields of `GzZeroResidual` from `GzZeroPre` (`Zlib.Proof.GzwriteZeroEntry`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem frozenGzZeroPost_of_initFail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {gz : BlockId} {m1 : Mem} {os1 : OSState}
    (h0 : readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some 0)
    (hpo : FrozenGzInitPost prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 (BitVec.ofInt 32 (-1))) m1 os1) :
    FrozenGzZeroPost prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 (BitVec.ofInt 32 (-1))) m1 os1 := by
  obtain ⟨⟨gw, r, gw', hargs, hrv, _, hstep, hflds, _, herr, _⟩, gw2, gw2', hargs2, hfz⟩ := hpo
  have hg : gw.gzBid = gz := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.symm
  have hr : r = BitVec.ofInt 32 (-1) := by cases hrv; rfl
  subst hr
  refine ⟨⟨gw, BitVec.ofInt 32 (-1), gw', hargs, rfl, Or.inr (by decide), hstep,
    fun fld hm => hflds fld (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with
      h | h | h | h <;> simp [h]), fun sz hsz hpos => ?_, fun _ => herr (by decide), fun h' => absurd h' (by decide)⟩,
    gw2, gw2', hargs2, hfz⟩
  rw [hg, h0] at hsz; cases hsz; omega

theorem gzZero_entry_facts {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {PI : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (hPI : ∀ m os args rv m1 os1, PI m os args rv m1 os1 → FrozenGzInitPostC0 prog gEnv m0 os0 m os args rv m1 os1)
    (Q : Prop) (hIQ : Q → ∀ m os gz rv m1 os1, PI m os [.ptr gz 0] rv m1 os1 → GzWriteRest prog.tags m1 gz)
    {m : Mem} {os : OSState} {gw : GzWitness}
    (hp : GzZeroPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0]) :
    ∃ sz, StructAt prog.tags m gw.gzBid 0 gzStateSchema true FieldVals.empty ∧
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz ∧
      (sz = 0 → GzInitPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0]) ∧
      (sz = 0 → ∀ rv m1 os1, PI m os [.ptr gw.gzBid 0] rv m1 os1 →
        rv = .int .i32 (BitVec.ofInt 32 (-1)) →
        GzwZeroPostCQ Q prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 (BitVec.ofInt 32 (-1))) m1 os1) := by
  obtain ⟨gw', hargs, hstep⟩ := hp
  have hg : gw'.gzBid = gw.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.symm
  have hstep0 := hstep
  obtain ⟨_, hinv, _⟩ := hstep
  obtain ⟨_, hgz, ⟨plen, _, _, hpath⟩, _, mode, fd, size, _, _, _, _, _, _, _, _, _, _, _, _, f3, _⟩ := hinv
  rw [hg] at hgz hpath f3
  refine ⟨size, gzState_to_structAt_empty h hgz hpath, f3, fun h0 => ?_, fun h0 rv m1 os1 hpo hrv => ?_⟩
  · subst h0; exact ⟨gw', by rw [hg], hstep0, by rw [hg]; exact f3⟩
  · subst h0 hrv
    refine ⟨gzw_zeroPostC_of_initFail (frozenGzZeroPost_of_initFail f3 (hPI _ _ _ _ _ _ hpo).1) (hPI _ _ _ _ _ _ hpo),
      fun hq gz ha _ => ?_⟩
    have hgz : gz = gw.gzBid := by simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha; exact ha.symm
    subst hgz
    exact hIQ hq _ _ _ _ _ _ hpo

end Zlib.Proof
