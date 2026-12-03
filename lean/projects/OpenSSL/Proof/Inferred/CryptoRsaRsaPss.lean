import OpenSSL.Code.crypto.rsa.«rsa_pss.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/rsa/rsa_pss.c`: bodies proved under an inferred footprint

`ossl_rsa_pss_params_30_hashalg`, `ossl_rsa_pss_params_30_maskgenalg`,
`ossl_rsa_pss_params_30_maskgenhashalg`, `ossl_rsa_pss_params_30_saltlen`,
`ossl_rsa_pss_params_30_set_hashalg`, `ossl_rsa_pss_params_30_set_saltlen`,
`ossl_rsa_pss_params_30_set_trailerfield`, `ossl_rsa_pss_params_30_trailerfield`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoRsaRsaPss

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_rsa_pss_params_30_hashalg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_rsa_pss_params_30_hashalg_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_hashalg.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_hashalg.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_hashalg.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem ossl_rsa_pss_params_30_hashalg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_pss_params_30_st") "hash_algorithm_nid" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_rsa_pss_params_30_hashalg" OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_hashalg (ossl_rsa_pss_params_30_hashalg_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_rsa_pss_params_30_maskgenalg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_rsa_pss_params_30_maskgenalg_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_maskgenalg.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_maskgenalg.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_maskgenalg.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem ossl_rsa_pss_params_30_maskgenalg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_pss_params_30_st") "mask_gen" = some (4, (.anonStruct [("algorithm_nid", (.int .i32)), ("hash_algorithm_nid", (.int .i32))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("algorithm_nid", (.int .i32)), ("hash_algorithm_nid", (.int .i32))]) "algorithm_nid" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_rsa_pss_params_30_maskgenalg" OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_maskgenalg (ossl_rsa_pss_params_30_maskgenalg_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_rsa_pss_params_30_maskgenhashalg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_rsa_pss_params_30_maskgenhashalg_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_maskgenhashalg.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_maskgenhashalg.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_maskgenhashalg.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem ossl_rsa_pss_params_30_maskgenhashalg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_pss_params_30_st") "mask_gen" = some (4, (.anonStruct [("algorithm_nid", (.int .i32)), ("hash_algorithm_nid", (.int .i32))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("algorithm_nid", (.int .i32)), ("hash_algorithm_nid", (.int .i32))]) "hash_algorithm_nid" = some (4, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_rsa_pss_params_30_maskgenhashalg" OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_maskgenhashalg (ossl_rsa_pss_params_30_maskgenhashalg_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_rsa_pss_params_30_saltlen`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_rsa_pss_params_30_saltlen_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_saltlen.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_saltlen.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 12 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 12) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_saltlen.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 12) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem ossl_rsa_pss_params_30_saltlen_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_pss_params_30_st") "salt_len" = some (12, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_rsa_pss_params_30_saltlen" OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_saltlen (ossl_rsa_pss_params_30_saltlen_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_rsa_pss_params_30_set_hashalg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_rsa_pss_params_30_set_hashalg_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_set_hashalg.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_set_hashalg.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_set_hashalg.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i32)

theorem ossl_rsa_pss_params_30_set_hashalg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_pss_params_30_st") "hash_algorithm_nid" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_rsa_pss_params_30_set_hashalg" OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_set_hashalg (ossl_rsa_pss_params_30_set_hashalg_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_rsa_pss_params_30_set_saltlen`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_rsa_pss_params_30_set_saltlen_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_set_saltlen.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_set_saltlen.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 12 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_set_saltlen.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.int .i32)

theorem ossl_rsa_pss_params_30_set_saltlen_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_pss_params_30_st") "salt_len" = some (12, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_rsa_pss_params_30_set_saltlen" OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_set_saltlen (ossl_rsa_pss_params_30_set_saltlen_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_rsa_pss_params_30_set_trailerfield`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_rsa_pss_params_30_set_trailerfield_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_set_trailerfield.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_set_trailerfield.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_set_trailerfield.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .i32)

theorem ossl_rsa_pss_params_30_set_trailerfield_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_pss_params_30_st") "trailer_field" = some (16, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_rsa_pss_params_30_set_trailerfield" OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_set_trailerfield (ossl_rsa_pss_params_30_set_trailerfield_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_rsa_pss_params_30_trailerfield`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_rsa_pss_params_30_trailerfield_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_trailerfield.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_trailerfield.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_trailerfield.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem ossl_rsa_pss_params_30_trailerfield_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_pss_params_30_st") "trailer_field" = some (16, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_rsa_pss_params_30_trailerfield" OpenSSL.CryptoRsa.RsaPss.sourceTU_fn_ossl_rsa_pss_params_30_trailerfield (ossl_rsa_pss_params_30_trailerfield_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoRsaRsaPss
