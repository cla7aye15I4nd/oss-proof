import OpenSSL.Code.crypto.«ctype.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ctype.c`: bodies proved under an inferred footprint

`ossl_ascii_isdigit`, `ossl_isdigit`, `ossl_islower`, `ossl_isupper`, `ossl_tolower`,
`ossl_toupper`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoCtype

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_ascii_isdigit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_ascii_isdigit_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_ascii_isdigit.params.map (·.ty)
  retTy := OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_ascii_isdigit.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_ascii_isdigit.retTy rv⌝

theorem ossl_ascii_isdigit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_ascii_isdigit" OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_ascii_isdigit (ossl_ascii_isdigit_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_isdigit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_isdigit_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_isdigit.params.map (·.ty)
  retTy := OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_isdigit.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_isdigit.retTy rv⌝

theorem ossl_isdigit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_isdigit" OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_isdigit (ossl_isdigit_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_islower`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_islower_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_islower.params.map (·.ty)
  retTy := OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_islower.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_islower.retTy rv⌝

theorem ossl_islower_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_islower" OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_islower (ossl_islower_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_isupper`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_isupper_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_isupper.params.map (·.ty)
  retTy := OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_isupper.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_isupper.retTy rv⌝

theorem ossl_isupper_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_isupper" OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_isupper (ossl_isupper_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_tolower`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_tolower_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_tolower.params.map (·.ty)
  retTy := OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_tolower.retTy
  ghost := BitVec 32 × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g.1]⌝ ∗
    PointsTo tags b1 0 g.2.1 (.const_ (.int .i32)) (.int .i32 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_tolower.retTy rv⌝ ∗
    PointsTo tags b1 0 g.2.1 (.const_ (.int .i32)) (.int .i32 g.2.2)

theorem ossl_tolower_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "ossl_tolower" ++ prog.globalEnv).lookup "case_change" = some (b1, (.const_ (.int .i32)))) :
    PCMBodyValid prog cfg ext n "ossl_tolower" OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_tolower (ossl_tolower_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨_x0, q, v0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_toupper`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_toupper_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_toupper.params.map (·.ty)
  retTy := OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_toupper.retTy
  ghost := BitVec 32 × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g.1]⌝ ∗
    PointsTo tags b1 0 g.2.1 (.const_ (.int .i32)) (.int .i32 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_toupper.retTy rv⌝ ∗
    PointsTo tags b1 0 g.2.1 (.const_ (.int .i32)) (.int .i32 g.2.2)

theorem ossl_toupper_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "ossl_toupper" ++ prog.globalEnv).lookup "case_change" = some (b1, (.const_ (.int .i32)))) :
    PCMBodyValid prog cfg ext n "ossl_toupper" OpenSSL.Crypto.Ctype.sourceTU_fn_ossl_toupper (ossl_toupper_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨_x0, q, v0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoCtype
