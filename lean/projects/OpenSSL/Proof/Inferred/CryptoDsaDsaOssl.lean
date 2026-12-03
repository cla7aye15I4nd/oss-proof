import OpenSSL.Code.crypto.dsa.«dsa_ossl.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/dsa/dsa_ossl.c`: bodies proved under an inferred footprint

`DSA_OpenSSL`, `DSA_get_default_method`, `DSA_set_default_method`, `dsa_init`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoDsaDsaOssl

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `DSA_OpenSSL`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def DSA_OpenSSL_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDsa.DsaOssl.sourceTU_fn_DSA_OpenSSL.params.map (·.ty)
  retTy := OpenSSL.CryptoDsa.DsaOssl.sourceTU_fn_DSA_OpenSSL.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoDsa.DsaOssl.sourceTU_fn_DSA_OpenSSL.retTy rv⌝

theorem DSA_OpenSSL_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "DSA_OpenSSL" ++ prog.globalEnv).lookup "openssl_dsa_meth" = some (b0, (.const_ (.typedef "DSA_METHOD" (.structTy "dsa_method"))))) :
    PCMBodyValid prog cfg ext n "DSA_OpenSSL" OpenSSL.CryptoDsa.DsaOssl.sourceTU_fn_DSA_OpenSSL (DSA_OpenSSL_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `DSA_get_default_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DSA_get_default_method_inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDsa.DsaOssl.sourceTU_fn_DSA_get_default_method.params.map (·.ty)
  retTy := OpenSSL.CryptoDsa.DsaOssl.sourceTU_fn_DSA_get_default_method.retTy
  ghost := Frac × Val
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsTo tags b0 0 g.1 (.ptr (.const_ (.typedef "DSA_METHOD" (.structTy "dsa_method")))) g.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDsa.DsaOssl.sourceTU_fn_DSA_get_default_method.retTy rv⌝ ∗
    PointsTo tags b0 0 g.1 (.ptr (.const_ (.typedef "DSA_METHOD" (.structTy "dsa_method")))) g.2

theorem DSA_get_default_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "DSA_get_default_method" ++ prog.globalEnv).lookup "default_DSA_method" = some (b0, (.ptr (.const_ (.typedef "DSA_METHOD" (.structTy "dsa_method")))))) :
    PCMBodyValid prog cfg ext n "DSA_get_default_method" OpenSSL.CryptoDsa.DsaOssl.sourceTU_fn_DSA_get_default_method (DSA_get_default_method_inferred_spec prog.tags b0) := by
  pcm_enter
  rcases _g with ⟨q, v0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `DSA_set_default_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DSA_set_default_method_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDsa.DsaOssl.sourceTU_fn_DSA_set_default_method.params.map (·.ty)
  retTy := OpenSSL.CryptoDsa.DsaOssl.sourceTU_fn_DSA_set_default_method.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags b1 0 (.ptr (.const_ (.typedef "DSA_METHOD" (.structTy "dsa_method"))))
  post := fun _ _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDsa.DsaOssl.sourceTU_fn_DSA_set_default_method.retTy rv⌝ ∗
    PointsToAny tags b1 0 (.ptr (.const_ (.typedef "DSA_METHOD" (.structTy "dsa_method"))))

theorem DSA_set_default_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "DSA_set_default_method" ++ prog.globalEnv).lookup "default_DSA_method" = some (b1, (.ptr (.const_ (.typedef "DSA_METHOD" (.structTy "dsa_method")))))) :
    PCMBodyValid prog cfg ext n "DSA_set_default_method" OpenSSL.CryptoDsa.DsaOssl.sourceTU_fn_DSA_set_default_method (DSA_set_default_method_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dsa_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dsa_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDsa.DsaOssl.sourceTU_fn_dsa_init.params.map (·.ty)
  retTy := OpenSSL.CryptoDsa.DsaOssl.sourceTU_fn_dsa_init.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 184 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 120) (.int .i32) (.int .i32 g.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 184) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDsa.DsaOssl.sourceTU_fn_dsa_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 120) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 184) (.typedef "size_t" (.int .u64))

theorem dsa_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dsa_st") "flags" = some (120, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "dsa_st") "dirty_cnt" = some (184, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "dsa_init" OpenSSL.CryptoDsa.DsaOssl.sourceTU_fn_dsa_init (dsa_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoDsaDsaOssl
