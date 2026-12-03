import OpenSSL.Code.crypto.bio.«bss_file.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/bio/bss_file.c`: bodies proved under an inferred footprint

`BIO_s_file`, `file_new`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoBioBssFile

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_s_file`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BIO_s_file_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BssFile.sourceTU_fn_BIO_s_file.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BssFile.sourceTU_fn_BIO_s_file.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBio.BssFile.sourceTU_fn_BIO_s_file.retTy rv⌝

theorem BIO_s_file_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "BIO_s_file" ++ prog.globalEnv).lookup "methods_filep" = some (b0, (.const_ (.typedef "BIO_METHOD" (.structTy "bio_method_st"))))) :
    PCMBodyValid prog cfg ext n "BIO_s_file" OpenSSL.CryptoBio.BssFile.sourceTU_fn_BIO_s_file (BIO_s_file_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `file_new`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def file_new_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BssFile.sourceTU_fn_file_new.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BssFile.sourceTU_fn_file_new.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 64 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 40) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 48) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 56) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 64) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BssFile.sourceTU_fn_file_new.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 40) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 48) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 56) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 64) (.ptr .void)

theorem file_new_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "init" = some (40, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "bio_st") "num" = some (56, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "bio_st") "ptr" = some (64, (.ptr .void)))
    (hfl3 : fieldLayout? prog.tags (.structTy "bio_st") "flags" = some (48, (.int .i32))) :
    PCMBodyValid prog cfg ext n "file_new" OpenSSL.CryptoBio.BssFile.sourceTU_fn_file_new (file_new_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoBioBssFile
