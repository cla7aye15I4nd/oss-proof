import Libpsl.Proof.Spec

/-!
# `GetNextOffset` (`Libpsl.Proof.GetNextOffset`)
-/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

theorem sizeT_size (tags : TypeEnv) :
    sizeofTy tags (CTy.typedef "size_t" (CTy.int IntKind.u64)) = 8 := by
  unfold sizeofTy; simp [sizeofAux_typedef, sizeofAux_int, IntKind.bytes, IntKind.bits]

theorem sizeT_align (tags : TypeEnv) :
    alignofTy tags (CTy.typedef "size_t" (CTy.int IntKind.u64)) = 8 := by
  unfold alignofTy; simp [alignofAux_typedef, alignofAux_int, IntKind.align, IntKind.bytes, IntKind.bits]

/-- Returning `0` without writing. -/
theorem gnoPost_zero (m : Mem) (args : List Val) : gnoPost m args (.int .i32 0) m :=
  ⟨0, rfl, fun _ _ _ _ => ⟨Frame.refl _ _, fun _ _ _ p o _ h =>
    ⟨p, o, h.2.2.2.2.1, Nat.le_refl o, h.2.2.2.2.2.1, fun h0 => absurd rfl h0, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2⟩⟩⟩

theorem gno_vcFn {prog : Prog} {bt : BlockId} (hP : ProgFacts prog bt) :
    vcFn prog strictPointerConfig (noSpecs prog) lookupTU_fn_GetNextOffset
      (annotateCStmt {} lookupTU_fn_GetNextOffset.body)
      (fun m _ args => gnoPre m args) (fun m os args rv m' os' => os' = os ∧ gnoPost m args rv m') := by
  intro m os args _ _ hpre
  obtain ⟨pB, oB, gb, g0, L, p, o, rfl, hsh⟩ := hpre
  obtain ⟨hpo, hpg, hog, hg, hp, ho, hcp, hco⟩ := id hsh
  obtain ⟨blkP, hbP, hpermP, hinP, halP, hrdP⟩ := id hcp
  obtain ⟨blkO, hbO, hpermO, hinO, halO, hrdO⟩ := id hco
  obtain ⟨eb, henv⟩ := hP.env
  dsimp only [lookupTU_fn_GetNextOffset, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [henv]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  simp only [sizeT_size, sizeT_align]
  refine ⟨by rw [ptrDiffLimit_val]; decide, by decide, by rw [ptrDiffLimit_val]; decide, by decide,
    ⟨blkP, hbP⟩, ?_⟩
  rw [hrdP]
  simp only [bp]
  vc_unfold
  rw [hg.bp_beq hp (Nat.le_refl L)]
  by_cases hpL : p = L
  · subst hpL
    simp only [decide_true, ↓reduceIte]
    exact ⟨fun _ => gnoPost_zero _ _, fun h => absurd (by decide) h⟩
  simp only [hpL, decide_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
  have hrdP' := hrdP prog.tags
  simp only [bp] at hrdP'
  vc_unfold
  refine ⟨⟨blkP, hbP⟩, ?_⟩
  rw [hrdP']
  dsimp only
  have hd : evalPtrDiff strictPointerConfig prog.tags m (bp gb g0 L) (bp gb g0 p) (CTy.int IntKind.u8).const_ =
      some (.int .i64 (BitVec.ofInt IntKind.i64.bits ((L : Int) - p))) :=
    hg.ptrDiff (sizeofTy_const_byte _ _ rfl) (Nat.le_refl L) hp
  simp only [bp] at hd
  rw [vcBinary_ptrDiff rfl rfl hd ⟨_, _, rfl⟩]
  vc_unfold
  done

end Libpsl.Proof
