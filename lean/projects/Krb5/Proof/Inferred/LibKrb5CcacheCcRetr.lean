import Krb5.Code.src.lib.krb5.ccache.«cc_retr.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/krb5/ccache/cc_retr.c`: bodies proved under an inferred footprint

`times_match_exact`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKrb5CcacheCcRetr

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `times_match_exact`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def times_match_exact_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.CcRetr.sourceTU_fn_times_match_exact.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.CcRetr.sourceTU_fn_times_match_exact.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 12 < ptrDiffLimit ∧ g.2.2.2.1 + 12 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 12) g.2.2.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4) g.2.2.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 12) g.2.2.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Ccache.CcRetr.sourceTU_fn_times_match_exact.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 12) g.2.2.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4) g.2.2.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 12) g.2.2.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2)

theorem times_match_exact_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_ticket_times") "authtime" = some (0, (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_ticket_times") "starttime" = some (4, (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_ticket_times") "endtime" = some (8, (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_ticket_times") "renew_till" = some (12, (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "times_match_exact" Krb5.LibKrb5Ccache.CcRetr.sourceTU_fn_times_match_exact (times_match_exact_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2, v4, v6, v1, v3, v5, v7⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Krb5.Proof.Inferred.LibKrb5CcacheCcRetr
