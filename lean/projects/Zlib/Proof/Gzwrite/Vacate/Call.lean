import Zlib.Proof.Gzwrite.Vacate.Ret

/-! # `gz_vacate`, segment 4: `(void)gz_comp(state, Z_NO_FLUSH);` (`Zlib.Proof.GzwriteVacateCall`)

`gzVacate_compPre` establishes `GzCompPre` at the call; `gzVacate_main_of_after` reduces
`GzVacateMainHyp` (for the `gz_vacate` callee environment) to `GzVacateAfterHyp`, the VC after the call
for every `FrozenGzCompPost` outcome. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gw_in_not_mem_w {gw : GzWitness} {ib : BlockId} (hnd : gw.ownedList.Nodup) (hib : gw.in? = some ib) :
    ib ∉ ({ gw with in? := none } : GzWitness).ownedList := by
  have hp : gw.ownedList.Perm (ib :: ({ gw with in? := none } : GzWitness).ownedList) := by
    simp only [GzWitness.ownedList, hib, Option.toList_some, Option.toList_none, List.append_nil, List.append_assoc,
      List.cons_append]
    exact (((List.perm_middle).cons _).cons _).trans (((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _))
  exact (List.nodup_cons.mp (hp.nodup_iff.mp hnd)).1

/-- The `in` buffer is distinct from every other block owned by the handle. -/
theorem gw_in_disjoint {gw : GzWitness} (hnd : gw.ownedList.Nodup) {ib : BlockId} (hin : gw.in? = some ib) :
    ib ≠ gw.gzBid ∧ ib ≠ gw.pathBid ∧ gw.msg? ≠ some ib ∧ gw.out? ≠ some ib ∧
      ib ∉ GzWitness.streamOwnedList gw.stream? := by
  have hn := gw_in_not_mem_w hnd hin
  refine ⟨fun h => hn (by rw [h]; simp [GzWitness.ownedList]), fun h => hn (by rw [h]; simp [GzWitness.ownedList]),
    fun h => hn (by simp [GzWitness.ownedList, h]), fun h => hn (by simp [GzWitness.ownedList, h]),
    fun h => hn (by simp [GzWitness.ownedList, h])⟩

theorem gzVacate_compPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness}
    (hp : GzVacatePre prog gEnv m0 os0 m os [.ptr gw.gzBid 0]) :
    GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 0] := by
  obtain ⟨gw', sz0, hargs, hstep, hsz0, hpos⟩ := hp
  have hbid : gw.gzBid = gw'.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs
  obtain ⟨hlib, hinv, hmode, hfresh, hstr, hsafe⟩ := hstep
  have hinvF : GzStateInvBase true true false prog.tags gEnv m gw' :=
    GzStateInvBase.weaken id id (fun _ => rfl) hinv
  refine ⟨gw', 0, by rw [hbid], ⟨hlib, hinvF, hmode, hfresh, hstr, hsafe⟩, by decide, by decide, Or.inr ?_⟩
  rcases hinv with ⟨hnd, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwrite⟩
  rw [hsz0] at f3; cases f3
  rw [hmode] at f1; cases f1
  obtain ⟨_, _, inBid, inBlk, hinw, hin_m, _, _, hin_sz, _, _, hwi, _, _⟩ := hwrite ⟨hpos, rfl⟩
  obtain ⟨nextIn, availIn, hni, havi, hc⟩ := hwi rfl
  obtain ⟨hne_gz, hne_p, hne_msg, hne_out, hne_st⟩ := gw_in_disjoint hnd hinw
  have hin_own : inBid ∈ gw'.ownedList := by simp [GzWitness.ownedList, hinw]
  have hdisj : DisjointFrom (.ptr inBid 0) (fun b =>
      b = gw'.gzBid ∨ b = gw'.pathBid ∨ gw'.msg? = some b ∨ b = os.errnoBlk ∨
      os.strerrorBlk = some b ∨ gw'.out? = some b ∨ b ∈ GzWitness.streamOwnedList gw'.stream?) := by
    intro b hb hbad
    simp only [PtrBlock, Option.some.injEq] at hb; subst hb
    rcases hbad with h1 | h1 | h1 | h1 | h1 | h1 | h1
    · exact hne_gz h1
    · exact hne_p h1
    · exact hne_msg h1
    · exact (hfresh inBid hin_own).2 (h1.trans hlib.2.2.errnoBlkEq)
    · exact (hstr inBid h1).1 hin_own
    · exact hne_out h1
    · exact hne_st h1
  refine ⟨sz0, nextIn, availIn, hsz0, hpos, hni, havi, ?_⟩
  rcases hc with ⟨rfl, hn⟩ | ⟨o, rfl, hole, hbytes⟩
  · refine ⟨Or.inl rfl, ?_⟩
    rcases hn with rfl | ⟨o, _, rfl⟩
    · intro b hb; simp [PtrBlock] at hb
    · intro b hb hbad; simp only [PtrBlock, Option.some.injEq] at hb; subst hb; exact hdisj _ rfl hbad
  · have hoT := int64_ofNat_toInt_of_lt (Nat.lt_of_le_of_lt (by omega : o ≤ inBlk.size) (block_size_lt_2_63 inBlk))
    refine ⟨Or.inr ⟨inBid, Int64.ofNat o, inBlk, rfl, hin_m, ?_, fun i hi => ?_⟩, ?_⟩
    · simp only [Mem.inBounds, hoT, Bool.and_eq_true, decide_eq_true_eq]; omega
    · rw [hoT]; exact hbytes i hi
    · intro b hb hbad; simp only [PtrBlock, Option.some.injEq] at hb; subst hb; exact hdisj _ rfl hbad

end Zlib.Proof
