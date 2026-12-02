import Libpsl.Proof.LinkedLookup
import Libpsl.Proof.Psl.ApiView

namespace Libpsl.Proof

open C99 Machine C99.Spec C99.Sem C99.Proof Libpsl.Psl Libpsl.Spec Libpsl.Contract

mutual
private def exprHasVar (name : String) : CExpr → Bool
  | .var n => n == name
  | .sizeOfExpr e | .unary _ e | .cast _ e | .deref e | .addrOf e | .paren e | .stmtExpr e => exprHasVar name e
  | .binary _ l r | .logAnd l r | .logOr l r | .index l r | .assign _ l r | .comma l r =>
      exprHasVar name l || exprHasVar name r
  | .member l _ | .arrow l _ => exprHasVar name l
  | .cond c t f => exprHasVar name c || exprHasVar name t || exprHasVar name f
  | .ifE c t f => exprHasVar name c || exprHasVar name t || (match f with | some e => exprHasVar name e | none => false)
  | .blockE ds ss => declListHasVar name ds || ss.any (exprHasVar name)
  | .asmE _ os is _ => pairExprListHasVar name os || pairExprListHasVar name is
  | .call f args => exprHasVar name f || args.any (exprHasVar name)
  | .incDec _ e => exprHasVar name e
  | .compoundLit _ iv => initHasVar name iv
  | .lit .. | .strLit .. | .bytesLit .. | .fltLit .. | .typesCompat ..
  | .sizeOfTy .. | .offsetOf .. | .vaStart .. | .vaEnd .. | .vaArg .. => false
termination_by e => sizeOf e

private def declListHasVar (name : String) : List (String × CTy × Option CExpr) → Bool
  | [] => false
  | (_, _, some e) :: rest => exprHasVar name e || declListHasVar name rest
  | (_, _, none) :: rest => declListHasVar name rest
termination_by ds => sizeOf ds

private def pairExprListHasVar (name : String) : List (String × CExpr) → Bool
  | [] => false
  | (_, e) :: rest => exprHasVar name e || pairExprListHasVar name rest
termination_by ps => sizeOf ps

private def initHasVar (name : String) : InitVal → Bool
  | .expr e => exprHasVar name e
  | .list xs => xs.any (initHasVar name)
  | .field _ v => initHasVar name v
  | .intSeq .. => false
termination_by iv => sizeOf iv
end

mutual
private def exprTakesVarAddress (name : String) : CExpr → Bool
  | .addrOf e => exprHasVar name e || exprTakesVarAddress name e
  | .sizeOfExpr e | .unary _ e | .cast _ e | .deref e | .paren e | .stmtExpr e => exprTakesVarAddress name e
  | .binary _ l r | .logAnd l r | .logOr l r | .index l r | .assign _ l r | .comma l r =>
      exprTakesVarAddress name l || exprTakesVarAddress name r
  | .member l _ | .arrow l _ => exprTakesVarAddress name l
  | .cond c t f => exprTakesVarAddress name c || exprTakesVarAddress name t || exprTakesVarAddress name f
  | .ifE c t f => exprTakesVarAddress name c || exprTakesVarAddress name t ||
      (match f with | some e => exprTakesVarAddress name e | none => false)
  | .blockE ds ss => declListTakesVarAddress name ds || ss.any (exprTakesVarAddress name)
  | .asmE _ os is _ => pairExprListTakesVarAddress name os || pairExprListTakesVarAddress name is
  | .call f args => exprTakesVarAddress name f || args.any (exprTakesVarAddress name)
  | .incDec _ e => exprTakesVarAddress name e
  | .compoundLit _ iv => initTakesVarAddress name iv
  | .lit .. | .strLit .. | .bytesLit .. | .fltLit .. | .typesCompat ..
  | .var .. | .sizeOfTy .. | .offsetOf .. | .vaStart .. | .vaEnd .. | .vaArg .. => false
termination_by e => sizeOf e

private def declListTakesVarAddress (name : String) : List (String × CTy × Option CExpr) → Bool
  | [] => false
  | (_, _, some e) :: rest => exprTakesVarAddress name e || declListTakesVarAddress name rest
  | (_, _, none) :: rest => declListTakesVarAddress name rest
termination_by ds => sizeOf ds

private def pairExprListTakesVarAddress (name : String) : List (String × CExpr) → Bool
  | [] => false
  | (_, e) :: rest => exprTakesVarAddress name e || pairExprListTakesVarAddress name rest
termination_by ps => sizeOf ps

private def initTakesVarAddress (name : String) : InitVal → Bool
  | .expr e => exprTakesVarAddress name e
  | .list xs => xs.any (initTakesVarAddress name)
  | .field _ v => initTakesVarAddress name v
  | .intSeq .. => false
termination_by iv => sizeOf iv
end

private def stmtTakesVarAddress (name : String) : CStmt → Bool
  | .expr e => exprTakesVarAddress name e
  | .decl d => d.init?.any (initTakesVarAddress name)
  | .decls ds => ds.any (fun d => d.init?.any (initTakesVarAddress name))
  | .block ss => ss.any (stmtTakesVarAddress name)
  | .ifStmt c t f => exprTakesVarAddress name c || stmtTakesVarAddress name t ||
      (match f with | some stmt => stmtTakesVarAddress name stmt | none => false)
  | .whileStmt c body => exprTakesVarAddress name c || stmtTakesVarAddress name body
  | .doWhileStmt body c => stmtTakesVarAddress name body || exprTakesVarAddress name c
  | .forStmt init cond step body => init.any (exprTakesVarAddress name) ||
      cond.any (exprTakesVarAddress name) || step.any (exprTakesVarAddress name) ||
      stmtTakesVarAddress name body
  | .switchStmt e body => exprTakesVarAddress name e || stmtTakesVarAddress name body
  | .caseStmt _ body | .defaultStmt body | .labelStmt _ body => stmtTakesVarAddress name body
  | .returnStmt e => e.any (exprTakesVarAddress name)
  | .asmStmt _ os is _ => os.any (fun (_, e) => exprTakesVarAddress name e) || is.any (fun (_, e) => exprTakesVarAddress name e)
  | .nop | .fallthrough | .breakStmt | .continueStmt | .gotoStmt _ => false

private def sourceTakesVarAddress (name : String) : Bool :=
  stmtTakesVarAddress name pslTU_fn_psl_suffix_count.body ||
  stmtTakesVarAddress name pslTU_fn_psl_suffix_exception_count.body ||
  stmtTakesVarAddress name pslTU_fn_psl_suffix_wildcard_count.body ||
  stmtTakesVarAddress name pslTU_fn_psl_builtin_file_time.body ||
  stmtTakesVarAddress name pslTU_fn_insert_file.body ||
  stmtTakesVarAddress name pslTU_fn_psl_latest.body

private def privateScalarGlobalNames (globals : List (Linkage × VarDecl)) : List String :=
  globals.filterMap fun
    | (.static_, d) => if d.ty.isIntLike && !d.ty.isReadOnly then some d.name else none
    | _ => none

theorem allFiles_privateScalarGlobalNames :
    privateScalarGlobalNames (progOfTUs Libpsl.allFiles).globals =
      ["_psl_file_time", "_psl_nsuffixes", "_psl_nexceptions", "_psl_nwildcards"] := by
  rw [linked_globalEntries]
  rfl

theorem psl_privateScalarsNotAddressTaken :
    sourceTakesVarAddress "_psl_file_time" = false ∧
    sourceTakesVarAddress "_psl_nsuffixes" = false ∧
    sourceTakesVarAddress "_psl_nexceptions" = false ∧
    sourceTakesVarAddress "_psl_nwildcards" = false := by
  simp [sourceTakesVarAddress, stmtTakesVarAddress, exprTakesVarAddress, exprHasVar,
    pslTU_fn_psl_suffix_count, pslTU_fn_psl_suffix_exception_count,
    pslTU_fn_psl_suffix_wildcard_count, pslTU_fn_psl_builtin_file_time,
    pslTU_fn_insert_file, pslTU_fn_psl_latest]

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

/-- Public contracts cannot modify an internal writable scalar when no caller argument names it. -/
theorem api_modifies_excludes_private_static {prog : Prog} {tags : TypeEnv} {view : ApiView} {m : Mem}
    {c : FnContract ApiView} {args : List Val} {b : BlockId} {blk : Block}
    (member : c ∈ Libpsl.apiContracts) (pre : c.pre tags (fun _ => False) view m args)
    (clientArgs : ClientVisibleArgs prog args) (hprivate : PrivateStaticScalarBlock prog b)
    (present : m.blocks b = some blk) (global : blk.kind = .global) (notErrno : b ≠ view.errnoBlock) :
    ¬ c.modSet tags (fun _ => False) view m args b := by
  have fresh : ¬ freshErrno view m b := by simp [freshErrno, present, notErrno]
  have noArg (p : Val) (hp : p ∈ args) : PtrBlock p ≠ some b := by
    intro eq
    exact (clientArgs p hp b eq) hprivate
  have output (p : Val) (hp : p ∈ args) : ¬ ptrFreshErrno view m p b := by
    intro h
    simp only [ptrFreshErrno] at h
    rcases h with h | ⟨eq, _, _⟩
    · exact fresh h
    · exact noArg p hp eq
  have context (p : Val) : ¬ contextBlockSet tags m p b := by
    simp [contextBlockSet, present, global]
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
    all_goals
      try exact fresh hm
      try exact context _ hm
      try exact notErrno hm
      try exact output _ (by simp) hm
      try contradiction
    all_goals
      try simp only [writes, List.mem_singleton] at hm
      first
      | rcases hm with ⟨p, hp, hptr⟩; exact noArg p hp hptr
      | obtain ⟨_, rfl, same⟩ := hm; exact stringBlock _ pre same
      | rcases hm with ⟨p, rfl, hptr⟩; exact noArg p (by simp) hptr

private theorem writeBytes_preserves_private_static {prog : Prog} {m m' : Mem}
    {b dst : BlockId} {off : Int64} {bytes : List MemByte} {blk : Block}
    (hpriv : PrivateStaticScalarBlock prog b) (old : m.blocks b = some blk)
    (hvisible : ClientVisibleBlock prog dst) (hwrite : m.writeBytes dst off bytes = some m') :
    m'.blocks b = some blk := by
  by_cases heq : b = dst
  · subst dst
    exact False.elim (hvisible hpriv)
  · exact (writeBytes_blocks_ne hwrite heq).trans old

/-- Composition of per-entry proofs over arbitrary sequential call histories.
Each returned call obtains its frame from its proof of the source contract. -/
theorem api_history_of_contracts {p : Prog} {gEnv : Env} {ext : ExtHandler}
    {view : ApiView} {m₀ m : Mem} {os₀ : OSState} {isOpen}
    (viewBound : ApiViewBound p m₀ os₀ isOpen view)
    (privateInit : ∀ b, PrivateStaticScalarBlock p b →
      ∃ blk, m₀.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .rw)
    (entries : ∀ current, Star (ApiAction p gEnv ext view) m₀ current →
      ApiGlobalsKept p m₀ current → ∀ c ∈ Libpsl.apiContracts,
      ApiCallSafeAt p gEnv ext view current c)
    (history : Star (ApiAction p gEnv ext view) m₀ m) :
    ApiGlobalsKept p m₀ m ∧ ∀ c ∈ Libpsl.apiContracts, ApiCallSafeAt p gEnv ext view m c := by
  suffices kept : ApiGlobalsKept p m₀ m from ⟨kept, entries _ history kept⟩
  obtain ⟨_, _, _, _, _, _, _, ⟨errno, errnoBlock, _, writable⟩, _⟩ := viewBound
  induction history with
  | refl => exact ⟨fun _ _ h _ _ => h, fun _ _ _ h => h⟩
  | tail prior action ih =>
    constructor
    · intro b blk init global ro
      have old := ih.1 b blk init global ro
      cases action with
      | call member pre typed enter sameOs clientOS clientArgs run =>
        have safe := entries _ prior ih _ member
        have frame := ((safe _ _ _ sameOs pre typed enter).2 _ _ _ run).2.2
        have ne : b ≠ view.errnoBlock := by
          intro eq
          subst b
          rw [errnoBlock] at init
          cases init
          simp [writable] at ro
        exact (frame.1 b (by simp [old])
          (api_modifies_excludes_readonly member pre old global ro ne)).trans old
      | alloc => exact (alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt (lt_nextBlock_of_some old))).trans old
      | write _ _ h => exact writeBytes_preserves_ro old ro h
      | free _ h => exact free_preserves_global old global h
      | leave stack _ => exact freeStack_blocks_mem_nonstack _ stack old (by simp [global])
    · intro b blk hpriv init
      have old := ih.2 b blk hpriv init
      obtain ⟨initBlk, initBlkPresent, initBlkGlobal, _⟩ := privateInit b hpriv
      have initBlkEq : initBlk = blk := by
        exact Option.some.inj (initBlkPresent.symm.trans init)
      have blkGlobal : blk.kind = .global := by simpa [initBlkEq] using initBlkGlobal
      cases action with
      | call member pre typed enter sameOs clientOS clientArgs run =>
        have safe := entries _ prior ih _ member
        have frame := ((safe _ _ _ sameOs pre typed enter).2 _ _ _ run).2.2
        have ne : b ≠ view.errnoBlock := by
          intro eq
          subst b
          have hvisibleErrno : ClientVisibleBlock p view.errnoBlock := by
            simpa [sameOs] using clientOS.1
          exact hvisibleErrno hpriv
        exact (frame.1 b (by simp [old])
          (api_modifies_excludes_private_static member pre clientArgs hpriv old blkGlobal ne)).trans old
      | alloc => exact (alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt (lt_nextBlock_of_some old))).trans old
      | write hvisible _ h => exact writeBytes_preserves_private_static hpriv old hvisible h
      | free _ h => exact free_preserves_global old blkGlobal h
      | leave stack visible =>
        have hnot : b ∉ stack := fun hb => visible b hb hpriv
        rw [freeStack_blocks_not_mem _ stack hnot, old]

/-- Source-derived entry point for sequential API histories. It obtains the internal scalar block
facts from successful initialization and composes them with the per-call source-contract proofs. -/
theorem api_history_of_initProg {gb sb lb : Nat → UInt64} {eb : UInt64}
    {p : Prog} {gEnv : Env} {ext : ExtHandler} {m₀ m : Mem} {os₀ : OSState} {isOpen}
    {view : ApiView}
    (hinit : initProg Libpsl.allFiles gb sb lb eb = some (p, gEnv, m₀, os₀))
    (viewBound : ApiViewBound p m₀ os₀ isOpen view)
    (entries : ∀ current, Star (ApiAction p gEnv ext view) m₀ current →
      ApiGlobalsKept p m₀ current → ∀ c ∈ Libpsl.apiContracts,
      ApiCallSafeAt p gEnv ext view current c)
    (history : Star (ApiAction p gEnv ext view) m₀ m) :
    ApiGlobalsKept p m₀ m ∧ ∀ c ∈ Libpsl.apiContracts, ApiCallSafeAt p gEnv ext view m c := by
  exact api_history_of_contracts viewBound
    (privateStaticScalarsInitialized_of_initProg hinit) entries history

end Libpsl.Proof
