import Libpsl.Proof.Spec

/-!
# `GetReturnValue` (`Libpsl.Proof.GetReturnValue`)

`*offset` is read only after `offset >= end` failed; `*return_value` is an aligned, writable `int`.
-/

set_option pp.deepTerms true
set_option pp.proofs true
namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

theorem grvPost_zero (m : Mem) (args : List Val) : grvPost m args (.int .i32 0) m :=
  ⟨0, rfl, fun _ _ _ rb _ => ⟨Frame.refl m [rb], id, fun h => absurd rfl h⟩⟩

theorem grv_vcFn {prog : Prog} {bt : BlockId} (hP : ProgFacts prog bt) :
    vcFn prog strictPointerConfig (noSpecs prog) lookupTU_fn_GetReturnValue
      (annotateCStmt {} lookupTU_fn_GetReturnValue.body)
      (fun m _ args => grvPre m args)
      (fun m os args rv m' os' => os' = os ∧ grvPost m args rv m') := by
  intro m os args _ _ hpre
  obtain ⟨gb, g0, L, i, mb, rb, rfl, hg, hi, hmb, hrb⟩ := hpre
  obtain ⟨eb, henv⟩ := hP.env
  dsimp only [lookupTU_fn_GetReturnValue, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [henv]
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
    exact ⟨fun _ => grvPost_zero m _, fun h => absurd (by decide) h⟩
  have hiL : i < L := by omega
  have hc : cmpOrd .ge (i : Int) (L : Int) = false := by simp [cmpOrd]; omega
  rw [hc] at hcmp
  rw [vcBinary_ptrCmp rfl (by simp) hcmp ⟨_, _, rfl⟩]
  vc_unfold
  refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
  have hmbu : mb ≠ .undef := by rcases hmb with rfl | ⟨_, _, rfl⟩ <;> simp
  refine ⟨hmbu, ?_⟩
  rcases hmb with rfl | ⟨b, o, rfl⟩
  · rw [vcUnary_null_logNot]
    vc_unfold
    refine ⟨fun _ => ⟨by simp [bp], ?_⟩, fun h => absurd (by decide) h⟩
    simp only [bp]
    vc_unfold
    obtain ⟨bv, hbv⟩ := hg.readByte (tags := prog.tags) (el := (CTy.int IntKind.u8).const_) hiL rfl rfl rfl
    refine ⟨by obtain ⟨blk, hb, _⟩ := hg; exact ⟨blk, hb⟩, ?_⟩
    rw [hbv]
    vc_unfold
    refine ⟨fun _ => ⟨fun _ => ?_, fun h => absurd (by decide) h⟩,
      fun _ => ⟨fun h => absurd rfl h, fun _ => ?_⟩⟩
    · simp only [bp]
      vc_unfold
      done
      obtain ⟨blk, hb, _⟩ := hg
      refine ⟨⟨blk, hb⟩, ?_⟩
      rw [hbv]
      vc_unfold
      done
    · exact grvPost_zero m _
  · rw [vcUnary_ptr_logNot]
    vc_unfold
    done

end Libpsl.Proof
