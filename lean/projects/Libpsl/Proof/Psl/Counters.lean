import Libpsl.Proof.Psl.Accessors
import Libpsl.Contract

/-! Source VCs for the null and built-in branches of the three count APIs. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Psl

set_option maxRecDepth 2000000

/-- A null context returns `-1` without reading from memory. -/
theorem pslSuffixCount_null_vcFn (prog : Prog) {b : BlockId} {ty : CTy}
    (bound : (prog.fnStatics "psl_suffix_count" ++ prog.globalEnv).lookup "builtin_psl" =
      some (b, ty)) :
    vcFn prog strictPointerConfig (noSpecs prog) pslTU_fn_psl_suffix_count
      (annotateCStmt {} pslTU_fn_psl_suffix_count.body)
      (fun _ _ args => args = [.null])
      (fun m os _ _ m' os' => m' = m ∧ os' = os) := by
  intro m os args htyped hlen hpre
  cases args with
  | nil => simp [pslTU_fn_psl_suffix_count] at hlen
  | cons arg rest =>
    cases rest with
    | cons arg2 rest => simp [pslTU_fn_psl_suffix_count] at hlen
    | nil =>
      have harg : arg = .null := by simpa using hpre
      subst arg
      dsimp only [pslTU_fn_psl_suffix_count, annotateCStmt, annotateCStmtAux,
        annotateCStmtListAux, fnEntryState, fnEntryPost, List.length_cons,
        List.length_nil, List.take_succ_cons, List.take_zero, List.zip,
        List.zipWith, List.reverse, List.reverseAux, List.map]
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      all_goals simp [bound] <;> decide

/-- The exception counter's null path also reads no memory. -/
theorem pslSuffixExceptionCount_null_vcFn (prog : Prog) {b : BlockId} {ty : CTy}
    (bound : (prog.fnStatics "psl_suffix_exception_count" ++ prog.globalEnv).lookup "builtin_psl" =
      some (b, ty)) :
    vcFn prog strictPointerConfig (noSpecs prog) pslTU_fn_psl_suffix_exception_count
      (annotateCStmt {} pslTU_fn_psl_suffix_exception_count.body)
      (fun _ _ args => args = [.null])
      (fun m os _ _ m' os' => m' = m ∧ os' = os) := by
  intro m os args htyped hlen hpre
  cases args with
  | nil => simp [pslTU_fn_psl_suffix_exception_count] at hlen
  | cons arg rest =>
    cases rest with
    | cons arg2 rest => simp [pslTU_fn_psl_suffix_exception_count] at hlen
    | nil =>
      have harg : arg = .null := by simpa using hpre
      subst arg
      dsimp only [pslTU_fn_psl_suffix_exception_count, annotateCStmt,
        annotateCStmtAux, annotateCStmtListAux, fnEntryState,
        fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
        List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux,
        List.map]
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      all_goals simp [bound] <;> decide

/-- The wildcard counter's null path also reads no memory. -/
theorem pslSuffixWildcardCount_null_vcFn (prog : Prog) {b : BlockId} {ty : CTy}
    (bound : (prog.fnStatics "psl_suffix_wildcard_count" ++ prog.globalEnv).lookup "builtin_psl" =
      some (b, ty)) :
    vcFn prog strictPointerConfig (noSpecs prog) pslTU_fn_psl_suffix_wildcard_count
      (annotateCStmt {} pslTU_fn_psl_suffix_wildcard_count.body)
      (fun _ _ args => args = [.null])
      (fun m os _ _ m' os' => m' = m ∧ os' = os) := by
  intro m os args htyped hlen hpre
  cases args with
  | nil => simp [pslTU_fn_psl_suffix_wildcard_count] at hlen
  | cons arg rest =>
    cases rest with
    | cons arg2 rest => simp [pslTU_fn_psl_suffix_wildcard_count] at hlen
    | nil =>
      have harg : arg = .null := by simpa using hpre
      subst arg
      dsimp only [pslTU_fn_psl_suffix_wildcard_count, annotateCStmt,
        annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost,
        List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero,
        List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      all_goals simp [bound] <;> decide

private def i32GlobalReady (prog : Prog) (m : Mem) (fnName sym : String) : Prop :=
  ∃ gb blk n,
    (prog.fnStatics fnName ++ prog.globalEnv).lookup sym = some (gb, .int .i32) ∧
    m.blocks gb = some blk ∧
    Sem.readVal prog.tags m gb 0 (.int .i32) = some (.int .i32 n)

/-- The built-in branch of the suffix count reads its initialized counter global only. -/
theorem pslSuffixCount_builtin_vcFn (prog : Prog) {b : BlockId} {ty : CTy}
    (bound : (prog.fnStatics "psl_suffix_count" ++ prog.globalEnv).lookup "builtin_psl" =
      some (b, ty)) :
    vcFn prog strictPointerConfig (noSpecs prog) pslTU_fn_psl_suffix_count
      (annotateCStmt {} pslTU_fn_psl_suffix_count.body)
      (fun m _ args =>
        args = [.ptr b 0] ∧ i32GlobalReady prog m "psl_suffix_count" "_psl_nsuffixes")
      (fun m os _ _ m' os' => m' = m ∧ os' = os) := by
  intro m os args htyped hlen ⟨hargs, hcounter⟩
  cases args with
  | nil => simp at hargs
  | cons arg rest =>
    cases rest with
    | cons arg2 rest => simp at hargs
    | nil =>
      have harg : arg = .ptr b 0 := by simpa using hargs
      subst arg
      dsimp only [pslTU_fn_psl_suffix_count, annotateCStmt, annotateCStmtAux,
        annotateCStmtListAux, fnEntryState, fnEntryPost, List.length_cons,
        List.length_nil, List.take_succ_cons, List.take_zero, List.zip,
        List.zipWith, List.reverse, List.reverseAux, List.map]
      vc_unfold
      constructor
      · rfl
      · vc_unfold
        rw [bound]
        simp
        obtain ⟨gb, blk, n, hgb, hblk, hread⟩ := hcounter
        vc_unfold
        have hbits : IntKind.i32.bits ≠ 0 := by decide
        simp [hbits, vcVarCont, hgb, hblk, hread, vcReadHeapPlace, vcCast,
          vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
        rfl

/-- The built-in branch of the exception count reads its initialized counter global only. -/
theorem pslSuffixExceptionCount_builtin_vcFn (prog : Prog) {b : BlockId} {ty : CTy}
    (bound : (prog.fnStatics "psl_suffix_exception_count" ++ prog.globalEnv).lookup "builtin_psl" =
      some (b, ty)) :
    vcFn prog strictPointerConfig (noSpecs prog) pslTU_fn_psl_suffix_exception_count
      (annotateCStmt {} pslTU_fn_psl_suffix_exception_count.body)
      (fun m _ args =>
        args = [.ptr b 0] ∧ i32GlobalReady prog m "psl_suffix_exception_count" "_psl_nexceptions")
      (fun m os _ _ m' os' => m' = m ∧ os' = os) := by
  intro m os args htyped hlen ⟨hargs, hcounter⟩
  cases args with
  | nil => simp at hargs
  | cons arg rest =>
    cases rest with
    | cons arg2 rest => simp at hargs
    | nil =>
      have harg : arg = .ptr b 0 := by simpa using hargs
      subst arg
      dsimp only [pslTU_fn_psl_suffix_exception_count, annotateCStmt,
        annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost,
        List.length_cons, List.length_nil, List.take_succ_cons,
        List.take_zero, List.zip, List.zipWith, List.reverse,
        List.reverseAux, List.map]
      vc_unfold
      constructor
      · rfl
      · vc_unfold
        rw [bound]
        simp
        obtain ⟨gb, blk, n, hgb, hblk, hread⟩ := hcounter
        vc_unfold
        have hbits : IntKind.i32.bits ≠ 0 := by decide
        simp [hbits, vcVarCont, hgb, hblk, hread, vcReadHeapPlace, vcCast,
          vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
        rfl

/-- The built-in branch of the wildcard count reads its initialized counter global only. -/
theorem pslSuffixWildcardCount_builtin_vcFn (prog : Prog) {b : BlockId} {ty : CTy}
    (bound : (prog.fnStatics "psl_suffix_wildcard_count" ++ prog.globalEnv).lookup "builtin_psl" =
      some (b, ty)) :
    vcFn prog strictPointerConfig (noSpecs prog) pslTU_fn_psl_suffix_wildcard_count
      (annotateCStmt {} pslTU_fn_psl_suffix_wildcard_count.body)
      (fun m _ args =>
        args = [.ptr b 0] ∧ i32GlobalReady prog m "psl_suffix_wildcard_count" "_psl_nwildcards")
      (fun m os _ _ m' os' => m' = m ∧ os' = os) := by
  intro m os args htyped hlen ⟨hargs, hcounter⟩
  cases args with
  | nil => simp at hargs
  | cons arg rest =>
    cases rest with
    | cons arg2 rest => simp at hargs
    | nil =>
      have harg : arg = .ptr b 0 := by simpa using hargs
      subst arg
      dsimp only [pslTU_fn_psl_suffix_wildcard_count, annotateCStmt,
        annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost,
        List.length_cons, List.length_nil, List.take_succ_cons,
        List.take_zero, List.zip, List.zipWith, List.reverse,
        List.reverseAux, List.map]
      vc_unfold
      constructor
      · rfl
      · vc_unfold
        rw [bound]
        simp
        obtain ⟨gb, blk, n, hgb, hblk, hread⟩ := hcounter
        vc_unfold
        have hbits : IntKind.i32.bits ≠ 0 := by decide
        simp [hbits, vcVarCont, hgb, hblk, hread, vcReadHeapPlace, vcCast,
          vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
        rfl

end Libpsl.Proof
