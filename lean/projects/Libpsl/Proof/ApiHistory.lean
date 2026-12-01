import Libpsl.Proof.LookupFile

namespace Libpsl.Proof

open C99 Machine C99.Spec C99.Sem C99.Proof Libpsl.Psl Libpsl.Spec Libpsl.Contract

/-- None of the 22 public source contracts permits an existing read-only
global to change. The initialized errno cell is independently writable. -/
theorem api_modifies_excludes_readonly {tags : TypeEnv} {view : ApiView} {m : Mem}
    {c : FnContract ApiView} {args : List Val} {b : BlockId} {blk : Block}
    (member : c ∈ Libpsl.apiContracts) (pre : c.pre tags (fun _ => False) view m args)
    (present : m.blocks b = some blk) (global : blk.kind = .global) (ro : blk.perm = .ro)
    (notErrno : b ≠ view.errnoBlock) :
    ¬ c.modSet tags (fun _ => False) view m args b := by
  have fresh : ¬ freshErrno view m b := by simp [freshErrno, present, notErrno]
  have output (p : Val) : ¬ ptrFreshErrno view m p b := by simp [ptrFreshErrno, fresh, present, ro]
  have context (p : Val) : ¬ contextBlockSet tags m p b := by simp [contextBlockSet, present, global]
  have stringBlock (p : Val) (owned : ownedString m p) : PtrBlock p ≠ some b := by
    rcases owned with rfl | ⟨id, off, obj, rfl, _, block, heap⟩
    · simp [PtrBlock]
    · intro eq
      change some id = some b at eq
      cases eq
      rw [present] at block
      cases block
      simp [global] at heap
  change c ∈ [psl_is_public_suffix_contract, psl_is_public_suffix2_contract, psl_unregistrable_domain_contract,
    psl_registrable_domain_contract, psl_load_file_contract, psl_load_fp_contract,
    psl_free_contract, psl_builtin_contract, psl_suffix_count_contract,
    psl_suffix_exception_count_contract, psl_suffix_wildcard_count_contract, psl_builtin_file_time_contract,
    psl_builtin_sha1sum_contract, psl_builtin_filename_contract, psl_builtin_outdated_contract,
    psl_dist_filename_contract, psl_get_version_contract, psl_check_version_number_contract,
    psl_is_cookie_domain_acceptable_contract, psl_free_string_contract, psl_str_to_utf8lower_contract,
    psl_latest_contract] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro hm
    simp only [psl_is_public_suffix_contract, psl_is_public_suffix2_contract, psl_unregistrable_domain_contract,
    psl_registrable_domain_contract, psl_load_file_contract, psl_load_fp_contract,
    psl_free_contract, psl_builtin_contract, psl_suffix_count_contract,
    psl_suffix_exception_count_contract, psl_suffix_wildcard_count_contract, psl_builtin_file_time_contract,
    psl_builtin_sha1sum_contract, psl_builtin_filename_contract, psl_builtin_outdated_contract,
    psl_dist_filename_contract, psl_get_version_contract, psl_check_version_number_contract,
    psl_is_cookie_domain_acceptable_contract, psl_free_string_contract, psl_str_to_utf8lower_contract,
    psl_latest_contract] at hm pre
    repeat' split at hm
    all_goals first | contradiction | exact fresh hm | exact output _ hm | exact context _ hm | exact notErrno hm | skip
    all_goals
      simp_all only [writes, List.mem_singleton]
      obtain ⟨_, rfl, same⟩ := hm
      exact stringBlock _ pre same

/-- Composition of per-entry proofs over arbitrary sequential call histories.
Each returned call obtains its frame from its proof of the source contract. -/
theorem api_history_of_contracts {p : Prog} {gEnv : Env} {ext : ExtHandler}
    {view : ApiView} {m₀ m : Mem} {os₀ : OSState} {isOpen}
    (viewBound : ApiViewBound p m₀ os₀ isOpen view)
    (entries : ∀ current, Star (ApiAction p gEnv ext view) m₀ current →
      RoGlobalsKept m₀ current → ∀ c ∈ Libpsl.apiContracts,
      ApiCallSafeAt p gEnv ext view current c)
    (history : Star (ApiAction p gEnv ext view) m₀ m) :
    RoGlobalsKept m₀ m ∧ ∀ c ∈ Libpsl.apiContracts, ApiCallSafeAt p gEnv ext view m c := by
  suffices kept : RoGlobalsKept m₀ m from ⟨kept, entries _ history kept⟩
  obtain ⟨_, _, _, _, _, _, _, ⟨errno, errnoBlock, _, writable⟩, _⟩ := viewBound
  induction history with
  | refl => exact lookup_globals_init _
  | tail prior action ih =>
    intro b blk init global ro
    have old := ih b blk init global ro
    cases action with
    | call member pre typed enter sameOs run =>
      have safe := entries _ prior ih _ member
      have frame := ((safe _ _ _ sameOs pre typed enter).2 _ _ _ run).2.2
      have ne : b ≠ view.errnoBlock := by
        intro eq
        subst b
        rw [errnoBlock] at init
        cases init
        simp [writable] at ro
      exact (frame.1 b (by simp [old]) (api_modifies_excludes_readonly member pre old global ro ne)).trans old
    | alloc => exact (alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt (lt_nextBlock_of_some old))).trans old
    | write h => exact writeBytes_preserves_ro old ro h
    | free h => exact free_preserves_global old global h
    | leave stack => exact freeStack_blocks_mem_nonstack _ stack old (by simp [global])

end Libpsl.Proof
