import OpenSSL.Code.crypto.dh.«dh_key.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/dh/dh_key.c`: bodies proved under an inferred footprint

`DH_OpenSSL`, `DH_get_default_method`, `DH_set_default_method`, `dh_init`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoDhDhKey

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `DH_OpenSSL`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def DH_OpenSSL_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhKey.sourceTU_fn_DH_OpenSSL.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhKey.sourceTU_fn_DH_OpenSSL.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoDh.DhKey.sourceTU_fn_DH_OpenSSL.retTy rv⌝

theorem DH_OpenSSL_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "DH_OpenSSL" ++ prog.globalEnv).lookup "dh_ossl" = some (b0, (.typedef "DH_METHOD" (.structTy "dh_method")))) :
    PCMBodyValid prog cfg ext n "DH_OpenSSL" OpenSSL.CryptoDh.DhKey.sourceTU_fn_DH_OpenSSL (DH_OpenSSL_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `DH_get_default_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_get_default_method_inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhKey.sourceTU_fn_DH_get_default_method.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhKey.sourceTU_fn_DH_get_default_method.retTy
  ghost := Frac × Val
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsTo tags b0 0 g.1 (.ptr (.const_ (.typedef "DH_METHOD" (.structTy "dh_method")))) g.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhKey.sourceTU_fn_DH_get_default_method.retTy rv⌝ ∗
    PointsTo tags b0 0 g.1 (.ptr (.const_ (.typedef "DH_METHOD" (.structTy "dh_method")))) g.2

theorem DH_get_default_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "DH_get_default_method" ++ prog.globalEnv).lookup "default_DH_method" = some (b0, (.ptr (.const_ (.typedef "DH_METHOD" (.structTy "dh_method")))))) :
    PCMBodyValid prog cfg ext n "DH_get_default_method" OpenSSL.CryptoDh.DhKey.sourceTU_fn_DH_get_default_method (DH_get_default_method_inferred_spec prog.tags b0) := by
  pcm_enter
  rcases _g with ⟨q, v0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `DH_set_default_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_set_default_method_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhKey.sourceTU_fn_DH_set_default_method.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhKey.sourceTU_fn_DH_set_default_method.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags b1 0 (.ptr (.const_ (.typedef "DH_METHOD" (.structTy "dh_method"))))
  post := fun _ _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhKey.sourceTU_fn_DH_set_default_method.retTy rv⌝ ∗
    PointsToAny tags b1 0 (.ptr (.const_ (.typedef "DH_METHOD" (.structTy "dh_method"))))

theorem DH_set_default_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "DH_set_default_method" ++ prog.globalEnv).lookup "default_DH_method" = some (b1, (.ptr (.const_ (.typedef "DH_METHOD" (.structTy "dh_method")))))) :
    PCMBodyValid prog cfg ext n "DH_set_default_method" OpenSSL.CryptoDh.DhKey.sourceTU_fn_DH_set_default_method (DH_set_default_method_inferred_spec prog.tags b1) := by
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

/-- `dh_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dh_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhKey.sourceTU_fn_dh_init.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhKey.sourceTU_fn_dh_init.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 192 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 128) (.int .i32) (.int .i32 g.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 192) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhKey.sourceTU_fn_dh_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 128) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 192) (.typedef "size_t" (.int .u64))

theorem dh_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_st") "flags" = some (128, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "dh_st") "dirty_cnt" = some (192, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "dh_init" OpenSSL.CryptoDh.DhKey.sourceTU_fn_dh_init (dh_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoDhDhKey
