import Zlib.Proof.Gzwrite.Comp.EntryPre

/-! # `gz_comp` entry: `gz_init` failed, `return -1` establishes `GzCompPostW` (`Zlib.Proof.GzwriteCompEntryRet`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem GzWriteStepPostCore.weaken_in {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {gw : GzWitness} {m' : Mem} {os' : OSState} {gw' : GzWitness}
    (hp : GzWriteStepPostCore true prog gEnv m0 os0 m os gw m' os' gw') :
    GzWriteStepPostCore false prog gEnv m0 os0 m os gw m' os' gw' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hp
  exact ⟨h1, h2, h3, h4, h5, GzStateInvBase.weaken id id (fun h => by cases h) h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15⟩

theorem gzCompPostW_of_initFail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {gz : BlockId} {flush : BitVec 32} {m1 : Mem} {os1 : OSState}
    (h0 : readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some 0)
    (hpo : FrozenGzInitPost prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 (BitVec.ofInt 32 (-1))) m1 os1) :
    GzCompPostW prog gEnv m0 os0 m os [.ptr gz 0, .int .i32 flush] (.int .i32 (BitVec.ofInt 32 (-1))) m1 os1 := by
  obtain ⟨⟨gw, r, gw', hargs, hrv, _, hstep, hflds, hpos, herr, _⟩, gw2, gw2', hargs2, hfz⟩ := hpo
  have hg : gw.gzBid = gz := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.symm
  have hg2 : gw2.gzBid = gz := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs2; exact hargs2.symm
  have hr : r = BitVec.ofInt 32 (-1) := by cases hrv; rfl
  subst hr
  refine ⟨⟨⟨gw, flush, BitVec.ofInt 32 (-1), gw', by rw [hg], rfl, Or.inr (by decide), hpos, hflds,
    fun _ => herr (by decide), fun _ => hstep.2.2.2.2.2.1, fun sz _ _ hsz hpos' _ _ => ?_, hstep.weaken_in⟩,
    gw2, flush, gw2', by rw [hg2], ⟨hfz.1.weaken_in, hfz.2⟩⟩, fun gz' sz hh hsz hpos' => ?_⟩
  · rw [hg, h0] at hsz; cases hsz; omega
  · simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at hh
    subst hh; rw [h0] at hsz; cases hsz; omega

end Zlib.Proof

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

/-- The entry fields of `GzCompResidual` from `GzCompPre`. -/
theorem gzComp_entry_facts {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} {flush : BitVec 32}
    (hp : GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush]) :
    ∃ sz, StructAt prog.tags m gw.gzBid 0 gzStateSchema true FieldVals.empty ∧
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz ∧
      (sz = 0 → GzInitPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0]) ∧
      (sz = 0 → ∀ rv m1 os1, FrozenGzInitPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m1 os1 →
        rv = .int .i32 (BitVec.ofInt 32 (-1)) →
        GzCompPostW prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush] (.int .i32 (BitVec.ofInt 32 (-1))) m1 os1) := by
  have hp0 := hp
  obtain ⟨gw', flush', hargs, ⟨_, hinv, _⟩, _⟩ := hp
  have hg : gw'.gzBid = gw.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1.symm
  obtain ⟨_, hgz, ⟨plen, _, _, hpath⟩, _, mode, fd, size, _, _, _, _, _, _, _, _, _, _, _, _, f3, _⟩ := hinv
  rw [hg] at hgz hpath f3
  refine ⟨size, gzState_to_structAt_empty h hgz hpath, f3, fun h0 => ?_, fun h0 rv m1 os1 hpo hrv => ?_⟩
  · subst h0; exact gzInitPre_of_gzCompPre hp0 f3
  · subst h0 hrv; exact gzCompPostW_of_initFail f3 hpo

end Zlib.Proof
