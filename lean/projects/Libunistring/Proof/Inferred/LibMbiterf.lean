import Libunistring.Code.lib.«mbiterf.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/mbiterf.c`: bodies proved under an inferred footprint

`libunistring_mb_copy`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libunistring/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libunistring.Proof.Inferred.LibMbiterf

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_mb_copy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def libunistring_mb_copy_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Libunistring.Lib.Mbiterf.sourceTU_fn_libunistring_mb_copy.params.map (·.ty)
  retTy := Libunistring.Lib.Mbiterf.sourceTU_fn_libunistring_mb_copy.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 64 × BitVec 8 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 20 < ptrDiffLimit ∧ g.2.2.2.1 + 20 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1.toNat ≤ 1⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.const_ (.int .i8))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .u8) ∗
    PointsToAny tags g.1 (g.2.1 + 20) (.typedef "char32_t" (.typedef "__uint_least32_t" (.typedef "__uint32_t" (.int .u32)))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 20) g.2.2.2.2.1 (.typedef "char32_t" (.typedef "__uint_least32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Libunistring.Lib.Mbiterf.sourceTU_fn_libunistring_mb_copy.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.const_ (.int .i8))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .u8) ∗
    PointsToAny tags g.1 (g.2.1 + 20) (.typedef "char32_t" (.typedef "__uint_least32_t" (.typedef "__uint32_t" (.int .u32)))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 20) g.2.2.2.2.1 (.typedef "char32_t" (.typedef "__uint_least32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.2.2.2.2)

theorem libunistring_mb_copy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "mbchar") "ptr" = some (0, (.ptr (.const_ (.int .i8)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "mbchar") "bytes" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "mbchar") "wc_valid" = some (16, .bool))
    (hfl3 : fieldLayout? prog.tags (.structTy "mbchar") "wc" = some (20, (.typedef "char32_t" (.typedef "__uint_least32_t" (.typedef "__uint32_t" (.int .u32)))))) :
    PCMBodyValid prog cfg ext n "libunistring_mb_copy" Libunistring.Lib.Mbiterf.sourceTU_fn_libunistring_mb_copy (libunistring_mb_copy_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2, v4, v6⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Libunistring.Proof.Inferred.LibMbiterf
