import Libpsl.Proof.Spec

/-!
# `IsEOL` (`Libpsl.Proof.IsEOL`)

The byte `*offset` is read only after `offset >= end` failed, so it lies inside the graph.
-/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

theorem isEOL_vcFn {prog : Prog} {bt : BlockId} {ext : ExtHandler} (hP : ProgFacts prog bt) :
    vcFn prog strictPointerConfig (noSpecs (ext := ext) prog) lookupTU_fn_IsEOL
      (annotateCStmt {} lookupTU_fn_IsEOL.body)
      (fun m _ args => isEOLPre m args)
      (fun m os _ rv m' os' => os' = os ∧ (MemUnchanged m m' ∧ ∃ r, rv = .int .i32 r)) := by
  intro m os args _ _ hpre
  obtain ⟨gb, g0, L, i, hg, hi, rfl⟩ := hpre
  have hstat := hP.statics "IsEOL"
  dsimp only [lookupTU_fn_IsEOL, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [hstat]
  simp only [List.nil_append]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  refine ⟨by simp [bp], by simp [bp], ?_⟩
  have hcmp := hg.ptrCmp (op := .ge) hi (Nat.le_refl L) (by simp)
  by_cases hge : L ≤ i
  · have hc : cmpOrd .ge (i : Int) (L : Int) = true := by simp [cmpOrd]; omega
    rw [hc] at hcmp
    rw [vcBinary_ptrCmp rfl (by simp) hcmp ⟨_, _, rfl⟩]
    vc_unfold
    exact ⟨fun _ => ⟨MemUnchanged.refl m, _, rfl⟩, fun h => absurd (by decide) h⟩
  have hiL : i < L := by omega
  have hc : cmpOrd .ge (i : Int) (L : Int) = false := by simp [cmpOrd]; omega
  rw [hc] at hcmp
  rw [vcBinary_ptrCmp rfl (by simp) hcmp ⟨_, _, rfl⟩]
  vc_unfold
  refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
  simp only [bp]
  vc_unfold
  obtain ⟨bv, hbv⟩ := hg.readByte (tags := prog.tags) (el := (CTy.int IntKind.u8).const_) hiL rfl rfl rfl
  refine ⟨by obtain ⟨blk, hb, _⟩ := hg; exact ⟨blk, hb⟩, ?_⟩
  rw [hbv]
  vc_unfold
  exact ⟨MemUnchanged.refl m, _, rfl⟩

/-- The `CallSpec` of `IsEOL`. -/
def isEOLSpec {prog : Prog} {bt : BlockId} {ext : ExtHandler} (hP : ProgFacts prog bt) :
    CallSpec prog strictPointerConfig ext :=
  mkPureSpec lookupTU_fn_IsEOL _ isEOLPre (fun _ rv => ∃ r, rv = .int .i32 r)
    (by rw [hP.fn_of_mem (by change "IsEOL" ∈ lookupFunctionNames; simp [lookupFunctionNames])]; rfl)
    (erase_annotateCStmt _ _)
    (fun p hp => by simp only [lookupTU_fn_IsEOL, List.mem_cons, List.not_mem_nil,
      or_false] at hp; rcases hp with rfl | rfl <;> rfl) rfl
    (fun _ _ _ _ hslot ⟨gb, g0, L, i, hg, hi, h⟩ => ⟨gb, g0, L, i, Region.of_slot hslot hg, hi, h⟩)
    (isEOL_vcFn (ext := ext) hP)

end Libpsl.Proof
