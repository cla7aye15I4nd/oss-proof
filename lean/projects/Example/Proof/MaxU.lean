import Example.Proof.Basic

/-!
# `max_u` (`Example.Proof.MaxU`)

Straight-line code: no annotation is needed, the VC is discharged by `vc_unfold` and a case
split on `a > b`.
-/

namespace Example.Proof

open C99 C99.Sem C99.Spec C99.Proof C99.Proof.VCGen C99.Proof.Call Example.Spec Example.Bytes

theorem max_u_vcFn (prog : Prog) :
    vcFn prog strictPointerConfig (noSpecs prog) bytesTU_fn_max_u
      (annotateCStmt {} bytesTU_fn_max_u.body)
      (vcPre prog.tags max_u_contract) (vcPost prog.tags max_u_contract) := by
  intro m os args hvt hlen _
  simp only [bytesTU_fn_max_u] at hlen hvt
  match args, hlen with
  | [a, b], _ =>
  have ha := hvt (⟨"a", .int .u32⟩, a) (by simp)
  have hb := hvt (⟨"b", .int .u32⟩, b) (by simp)
  simp only [ValScalarTyped, CTy.unqual] at ha hb
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  dsimp only [bytesTU_fn_max_u, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  refine ⟨fun hgt => ⟨?_, FramePreserved.refl _ _⟩, fun hle => ⟨?_, FramePreserved.refl _ _⟩⟩
  · have hxy : y.toNat < x.toNat := by
      by_cases hc : y.toNat < x.toNat
      · exact hc
      · exfalso; apply hgt; simp only [decide_eq_true_eq]; rw [ite_eq_right (by omega)]
    simp only [max_u_contract]
    exact ⟨Nat.le_refl _, Nat.le_of_lt hxy, Or.inl trivial⟩
  · have hxy : x.toNat ≤ y.toNat := by
      by_cases hc : y.toNat < x.toNat
      · exfalso; apply hle; simp only [decide_eq_true_eq]; rw [ite_eq_left (by omega)]; decide
      · omega
    simp only [max_u_contract]
    exact ⟨hxy, Nat.le_refl _, Or.inr trivial⟩

theorem max_u_safe {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : initProg Example.allFiles globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0)) :
    ContractSafe prog gEnv max_u_contract := by
  refine contractSafe_of_vcFn (fn := bytesTU_fn_max_u) rfl
    (by rw [example_fns h]; rfl) (by rw [example_fnProtos h]; rfl) rfl rfl
    (erase_annotateCStmt {} _)
    (fun p hp => by simp only [bytesTU_fn_max_u, List.mem_cons, List.not_mem_nil, or_false] at hp
                    rcases hp with rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun m args rv m' hp => ?_⟩) (fun _ _ _ _ _ _ hp => hp) (max_u_vcFn prog)
  simp only [max_u_contract] at hp
  split at hp
  · split at hp
    · exact ⟨_, rfl⟩
    · exact hp.elim
  · exact hp.elim

end Example.Proof
