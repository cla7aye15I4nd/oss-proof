import OpenSSL.Code.crypto.evp.«kem.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/evp/kem.c`: bodies proved under an inferred footprint

`EVP_KEM_get0_description`, `EVP_KEM_get0_name`, `EVP_KEM_get0_provider`,
`OSSL_FUNC_kem_auth_decapsulate_init`, `OSSL_FUNC_kem_auth_encapsulate_init`,
`OSSL_FUNC_kem_decapsulate`, `OSSL_FUNC_kem_decapsulate_init`, `OSSL_FUNC_kem_dupctx`,
`OSSL_FUNC_kem_encapsulate`, `OSSL_FUNC_kem_encapsulate_init`, `OSSL_FUNC_kem_freectx`,
`OSSL_FUNC_kem_get_ctx_params`, `OSSL_FUNC_kem_gettable_ctx_params`, `OSSL_FUNC_kem_newctx`,
`OSSL_FUNC_kem_set_ctx_params`, `OSSL_FUNC_kem_settable_ctx_params`, `evp_kem_get_number`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEvpKem

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_KEM_get0_description`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_KEM_get0_description_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.Kem.sourceTU_fn_EVP_KEM_get0_description.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.Kem.sourceTU_fn_EVP_KEM_get0_description.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.Kem.sourceTU_fn_EVP_KEM_get0_description.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2

theorem EVP_KEM_get0_description_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_kem_st") "description" = some (16, (.ptr (.const_ (.int .i8))))) :
    PCMBodyValid prog cfg ext n "EVP_KEM_get0_description" OpenSSL.CryptoEvp.Kem.sourceTU_fn_EVP_KEM_get0_description (EVP_KEM_get0_description_inferred_spec prog.tags) := by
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

/-- `EVP_KEM_get0_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_KEM_get0_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.Kem.sourceTU_fn_EVP_KEM_get0_name.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.Kem.sourceTU_fn_EVP_KEM_get0_name.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.Kem.sourceTU_fn_EVP_KEM_get0_name.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.int .i8)) g.2.2.2

theorem EVP_KEM_get0_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_kem_st") "type_name" = some (8, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "EVP_KEM_get0_name" OpenSSL.CryptoEvp.Kem.sourceTU_fn_EVP_KEM_get0_name (EVP_KEM_get0_name_inferred_spec prog.tags) := by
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

/-- `EVP_KEM_get0_provider`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_KEM_get0_provider_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.Kem.sourceTU_fn_EVP_KEM_get0_provider.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.Kem.sourceTU_fn_EVP_KEM_get0_provider.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "OSSL_PROVIDER" (.structTy "ossl_provider_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.Kem.sourceTU_fn_EVP_KEM_get0_provider.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "OSSL_PROVIDER" (.structTy "ossl_provider_st"))) g.2.2.2

theorem EVP_KEM_get0_provider_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_kem_st") "prov" = some (24, (.ptr (.typedef "OSSL_PROVIDER" (.structTy "ossl_provider_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_KEM_get0_provider" OpenSSL.CryptoEvp.Kem.sourceTU_fn_EVP_KEM_get0_provider (EVP_KEM_get0_provider_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_kem_auth_decapsulate_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_kem_auth_decapsulate_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_auth_decapsulate_init.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_auth_decapsulate_init.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_auth_decapsulate_init.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_kem_auth_decapsulate_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_kem_auth_decapsulate_init" OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_auth_decapsulate_init (OSSL_FUNC_kem_auth_decapsulate_init_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_kem_auth_encapsulate_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_kem_auth_encapsulate_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_auth_encapsulate_init.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_auth_encapsulate_init.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_auth_encapsulate_init.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_kem_auth_encapsulate_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_kem_auth_encapsulate_init" OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_auth_encapsulate_init (OSSL_FUNC_kem_auth_encapsulate_init_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_kem_decapsulate`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_kem_decapsulate_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_decapsulate.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_decapsulate.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_decapsulate.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_kem_decapsulate_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_kem_decapsulate" OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_decapsulate (OSSL_FUNC_kem_decapsulate_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_kem_decapsulate_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_kem_decapsulate_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_decapsulate_init.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_decapsulate_init.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_decapsulate_init.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_kem_decapsulate_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_kem_decapsulate_init" OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_decapsulate_init (OSSL_FUNC_kem_decapsulate_init_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_kem_dupctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_kem_dupctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_dupctx.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_dupctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_dupctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_kem_dupctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_kem_dupctx" OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_dupctx (OSSL_FUNC_kem_dupctx_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_kem_encapsulate`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_kem_encapsulate_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_encapsulate.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_encapsulate.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_encapsulate.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_kem_encapsulate_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_kem_encapsulate" OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_encapsulate (OSSL_FUNC_kem_encapsulate_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_kem_encapsulate_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_kem_encapsulate_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_encapsulate_init.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_encapsulate_init.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_encapsulate_init.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_kem_encapsulate_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_kem_encapsulate_init" OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_encapsulate_init (OSSL_FUNC_kem_encapsulate_init_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_kem_freectx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_kem_freectx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_freectx.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_freectx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_freectx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_kem_freectx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_kem_freectx" OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_freectx (OSSL_FUNC_kem_freectx_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_kem_get_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_kem_get_ctx_params_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_get_ctx_params.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_get_ctx_params.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_get_ctx_params.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_kem_get_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_kem_get_ctx_params" OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_get_ctx_params (OSSL_FUNC_kem_get_ctx_params_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_kem_gettable_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_kem_gettable_ctx_params_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_gettable_ctx_params.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_gettable_ctx_params.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_gettable_ctx_params.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_kem_gettable_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_kem_gettable_ctx_params" OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_gettable_ctx_params (OSSL_FUNC_kem_gettable_ctx_params_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_kem_newctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_kem_newctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_newctx.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_newctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_newctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_kem_newctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_kem_newctx" OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_newctx (OSSL_FUNC_kem_newctx_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_kem_set_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_kem_set_ctx_params_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_set_ctx_params.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_set_ctx_params.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_set_ctx_params.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_kem_set_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_kem_set_ctx_params" OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_set_ctx_params (OSSL_FUNC_kem_set_ctx_params_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_kem_settable_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_kem_settable_ctx_params_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_settable_ctx_params.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_settable_ctx_params.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_settable_ctx_params.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_kem_settable_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_kem_settable_ctx_params" OpenSSL.CryptoEvp.Kem.sourceTU_fn_OSSL_FUNC_kem_settable_ctx_params (OSSL_FUNC_kem_settable_ctx_params_inferred_spec prog.tags) := by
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

/-- `evp_kem_get_number`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def evp_kem_get_number_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.Kem.sourceTU_fn_evp_kem_get_number.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.Kem.sourceTU_fn_evp_kem_get_number.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.Kem.sourceTU_fn_evp_kem_get_number.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem evp_kem_get_number_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_kem_st") "name_id" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "evp_kem_get_number" OpenSSL.CryptoEvp.Kem.sourceTU_fn_evp_kem_get_number (evp_kem_get_number_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEvpKem
