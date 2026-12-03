import OpenSSL.Code.crypto.evp.«evp_rand.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/evp/evp_rand.c`: bodies proved under an inferred footprint

`EVP_RAND_CTX_get0_rand`, `EVP_RAND_get0_description`, `EVP_RAND_get0_name`,
`EVP_RAND_get0_provider`, `OSSL_FUNC_rand_clear_seed`, `OSSL_FUNC_rand_enable_locking`,
`OSSL_FUNC_rand_freectx`, `OSSL_FUNC_rand_generate`, `OSSL_FUNC_rand_get_ctx_params`,
`OSSL_FUNC_rand_get_params`, `OSSL_FUNC_rand_get_seed`, `OSSL_FUNC_rand_gettable_ctx_params`,
`OSSL_FUNC_rand_gettable_params`, `OSSL_FUNC_rand_instantiate`, `OSSL_FUNC_rand_lock`,
`OSSL_FUNC_rand_newctx`, `OSSL_FUNC_rand_nonce`, `OSSL_FUNC_rand_reseed`,
`OSSL_FUNC_rand_set_ctx_params`, `OSSL_FUNC_rand_settable_ctx_params`,
`OSSL_FUNC_rand_uninstantiate`, `OSSL_FUNC_rand_unlock`, `OSSL_FUNC_rand_verify_zeroization`,
`evp_rand_get_number`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEvpEvpRand

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_RAND_CTX_get0_rand`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_RAND_CTX_get0_rand_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_EVP_RAND_CTX_get0_rand.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_EVP_RAND_CTX_get0_rand.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "EVP_RAND" (.structTy "evp_rand_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_EVP_RAND_CTX_get0_rand.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "EVP_RAND" (.structTy "evp_rand_st"))) g.2.2.2

theorem EVP_RAND_CTX_get0_rand_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_rand_ctx_st") "meth" = some (0, (.ptr (.typedef "EVP_RAND" (.structTy "evp_rand_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_RAND_CTX_get0_rand" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_EVP_RAND_CTX_get0_rand (EVP_RAND_CTX_get0_rand_inferred_spec prog.tags) := by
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

/-- `EVP_RAND_get0_description`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_RAND_get0_description_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_EVP_RAND_get0_description.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_EVP_RAND_get0_description.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_EVP_RAND_get0_description.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2

theorem EVP_RAND_get0_description_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_rand_st") "description" = some (24, (.ptr (.const_ (.int .i8))))) :
    PCMBodyValid prog cfg ext n "EVP_RAND_get0_description" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_EVP_RAND_get0_description (EVP_RAND_get0_description_inferred_spec prog.tags) := by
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

/-- `EVP_RAND_get0_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_RAND_get0_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_EVP_RAND_get0_name.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_EVP_RAND_get0_name.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_EVP_RAND_get0_name.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.int .i8)) g.2.2.2

theorem EVP_RAND_get0_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_rand_st") "type_name" = some (16, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "EVP_RAND_get0_name" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_EVP_RAND_get0_name (EVP_RAND_get0_name_inferred_spec prog.tags) := by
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

/-- `EVP_RAND_get0_provider`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_RAND_get0_provider_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_EVP_RAND_get0_provider.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_EVP_RAND_get0_provider.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "OSSL_PROVIDER" (.structTy "ossl_provider_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_EVP_RAND_get0_provider.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "OSSL_PROVIDER" (.structTy "ossl_provider_st"))) g.2.2.2

theorem EVP_RAND_get0_provider_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_rand_st") "prov" = some (0, (.ptr (.typedef "OSSL_PROVIDER" (.structTy "ossl_provider_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_RAND_get0_provider" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_EVP_RAND_get0_provider (EVP_RAND_get0_provider_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rand_clear_seed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rand_clear_seed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_clear_seed.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_clear_seed.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_clear_seed.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rand_clear_seed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rand_clear_seed" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_clear_seed (OSSL_FUNC_rand_clear_seed_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rand_enable_locking`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rand_enable_locking_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_enable_locking.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_enable_locking.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_enable_locking.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rand_enable_locking_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rand_enable_locking" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_enable_locking (OSSL_FUNC_rand_enable_locking_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rand_freectx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rand_freectx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_freectx.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_freectx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_freectx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rand_freectx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rand_freectx" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_freectx (OSSL_FUNC_rand_freectx_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rand_generate`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rand_generate_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_generate.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_generate.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_generate.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rand_generate_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rand_generate" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_generate (OSSL_FUNC_rand_generate_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rand_get_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rand_get_ctx_params_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_get_ctx_params.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_get_ctx_params.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_get_ctx_params.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rand_get_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rand_get_ctx_params" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_get_ctx_params (OSSL_FUNC_rand_get_ctx_params_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rand_get_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rand_get_params_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_get_params.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_get_params.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_get_params.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rand_get_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rand_get_params" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_get_params (OSSL_FUNC_rand_get_params_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rand_get_seed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rand_get_seed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_get_seed.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_get_seed.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_get_seed.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rand_get_seed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rand_get_seed" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_get_seed (OSSL_FUNC_rand_get_seed_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rand_gettable_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rand_gettable_ctx_params_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_gettable_ctx_params.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_gettable_ctx_params.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_gettable_ctx_params.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rand_gettable_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rand_gettable_ctx_params" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_gettable_ctx_params (OSSL_FUNC_rand_gettable_ctx_params_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rand_gettable_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rand_gettable_params_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_gettable_params.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_gettable_params.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_gettable_params.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rand_gettable_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rand_gettable_params" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_gettable_params (OSSL_FUNC_rand_gettable_params_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rand_instantiate`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rand_instantiate_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_instantiate.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_instantiate.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_instantiate.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rand_instantiate_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rand_instantiate" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_instantiate (OSSL_FUNC_rand_instantiate_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rand_lock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rand_lock_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_lock.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_lock.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_lock.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rand_lock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rand_lock" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_lock (OSSL_FUNC_rand_lock_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rand_newctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rand_newctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_newctx.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_newctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_newctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rand_newctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rand_newctx" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_newctx (OSSL_FUNC_rand_newctx_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rand_nonce`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rand_nonce_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_nonce.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_nonce.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_nonce.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rand_nonce_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rand_nonce" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_nonce (OSSL_FUNC_rand_nonce_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rand_reseed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rand_reseed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_reseed.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_reseed.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_reseed.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rand_reseed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rand_reseed" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_reseed (OSSL_FUNC_rand_reseed_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rand_set_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rand_set_ctx_params_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_set_ctx_params.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_set_ctx_params.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_set_ctx_params.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rand_set_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rand_set_ctx_params" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_set_ctx_params (OSSL_FUNC_rand_set_ctx_params_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rand_settable_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rand_settable_ctx_params_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_settable_ctx_params.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_settable_ctx_params.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_settable_ctx_params.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rand_settable_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rand_settable_ctx_params" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_settable_ctx_params (OSSL_FUNC_rand_settable_ctx_params_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rand_uninstantiate`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rand_uninstantiate_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_uninstantiate.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_uninstantiate.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_uninstantiate.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rand_uninstantiate_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rand_uninstantiate" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_uninstantiate (OSSL_FUNC_rand_uninstantiate_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rand_unlock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rand_unlock_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_unlock.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_unlock.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_unlock.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rand_unlock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rand_unlock" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_unlock (OSSL_FUNC_rand_unlock_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rand_verify_zeroization`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rand_verify_zeroization_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_verify_zeroization.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_verify_zeroization.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_verify_zeroization.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rand_verify_zeroization_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rand_verify_zeroization" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_OSSL_FUNC_rand_verify_zeroization (OSSL_FUNC_rand_verify_zeroization_inferred_spec prog.tags) := by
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

/-- `evp_rand_get_number`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def evp_rand_get_number_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_evp_rand_get_number.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_evp_rand_get_number.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_evp_rand_get_number.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem evp_rand_get_number_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_rand_st") "name_id" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "evp_rand_get_number" OpenSSL.CryptoEvp.EvpRand.sourceTU_fn_evp_rand_get_number (evp_rand_get_number_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEvpEvpRand
