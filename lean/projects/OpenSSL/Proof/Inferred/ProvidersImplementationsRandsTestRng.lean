import OpenSSL.Code.providers.implementations.rands.«test_rng.c»
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/rands/test_rng.c`: bodies proved under an inferred footprint

`gen_byte`, `test_rng_get_seed`, `test_rng_gettable_ctx_params`, `test_rng_reseed`,
`test_rng_settable_ctx_params`, `test_rng_verify_zeroization`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.ProvidersImplementationsRandsTestRng

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gen_byte`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def gen_byte_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_gen_byte.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_gen_byte.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_gen_byte.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem gen_byte_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("provctx", (.ptr .void)), ("generate", (.int .u32)), ("state", (.int .i32)), ("strength", (.int .u32)), ("max_request", (.typedef "size_t" (.int .u64))), ("entropy", (.ptr (.int .u8))), ("nonce", (.ptr (.int .u8))), ("entropy_len", (.typedef "size_t" (.int .u64))), ("entropy_pos", (.typedef "size_t" (.int .u64))), ("nonce_len", (.typedef "size_t" (.int .u64))), ("lock", (.ptr (.typedef "CRYPTO_RWLOCK" .void))), ("seed", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))]) "seed" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "gen_byte" OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_gen_byte (gen_byte_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `test_rng_get_seed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def test_rng_get_seed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_test_rng_get_seed.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_test_rng_get_seed.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 64 × BitVec 64 × BitVec 32 × BlockId × Nat × BitVec 64 × Frac × Val × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1, .int .u64 g.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 + 48 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.2.2.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.int .u8))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_test_rng_get_seed.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.2.2.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.int .u8))

theorem test_rng_get_seed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("provctx", (.ptr .void)), ("generate", (.int .u32)), ("state", (.int .i32)), ("strength", (.int .u32)), ("max_request", (.typedef "size_t" (.int .u64))), ("entropy", (.ptr (.int .u8))), ("nonce", (.ptr (.int .u8))), ("entropy_len", (.typedef "size_t" (.int .u64))), ("entropy_pos", (.typedef "size_t" (.int .u64))), ("nonce_len", (.typedef "size_t" (.int .u64))), ("lock", (.ptr (.typedef "CRYPTO_RWLOCK" .void))), ("seed", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))]) "entropy" = some (32, (.ptr (.int .u8))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("provctx", (.ptr .void)), ("generate", (.int .u32)), ("state", (.int .i32)), ("strength", (.int .u32)), ("max_request", (.typedef "size_t" (.int .u64))), ("entropy", (.ptr (.int .u8))), ("nonce", (.ptr (.int .u8))), ("entropy_len", (.typedef "size_t" (.int .u64))), ("entropy_pos", (.typedef "size_t" (.int .u64))), ("nonce_len", (.typedef "size_t" (.int .u64))), ("lock", (.ptr (.typedef "CRYPTO_RWLOCK" .void))), ("seed", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))]) "entropy_len" = some (48, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "test_rng_get_seed" OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_test_rng_get_seed (test_rng_get_seed_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, _x4, _x5, b6, o6, _x7, q, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  subst _ha1
  subst _ha6
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `test_rng_gettable_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def test_rng_gettable_ctx_params_inferred_spec (_tags : TypeEnv) (_b2 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_test_rng_gettable_ctx_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_test_rng_gettable_ctx_params.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_test_rng_gettable_ctx_params.retTy rv⌝

theorem test_rng_gettable_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hgv2 : (prog.fnStatics "test_rng_gettable_ctx_params" ++ prog.globalEnv).lookup "test_rng_get_ctx_params_list" = some (b2, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 5)))) :
    PCMBodyValid prog cfg ext n "test_rng_gettable_ctx_params" OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_test_rng_gettable_ctx_params (test_rng_gettable_ctx_params_inferred_spec prog.tags b2) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `test_rng_reseed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def test_rng_reseed_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_test_rng_reseed.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_test_rng_reseed.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_test_rng_reseed.retTy rv⌝

theorem test_rng_reseed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "test_rng_reseed" OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_test_rng_reseed (test_rng_reseed_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, b4, o4, _x5⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 _
  subst _ha0
  subst _ha2
  subst _ha4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `test_rng_settable_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def test_rng_settable_ctx_params_inferred_spec (_tags : TypeEnv) (_b2 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_test_rng_settable_ctx_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_test_rng_settable_ctx_params.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_test_rng_settable_ctx_params.retTy rv⌝

theorem test_rng_settable_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hgv2 : (prog.fnStatics "test_rng_settable_ctx_params" ++ prog.globalEnv).lookup "test_rng_set_ctx_params_list" = some (b2, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 6)))) :
    PCMBodyValid prog cfg ext n "test_rng_settable_ctx_params" OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_test_rng_settable_ctx_params (test_rng_settable_ctx_params_inferred_spec prog.tags b2) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `test_rng_verify_zeroization`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def test_rng_verify_zeroization_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_test_rng_verify_zeroization.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_test_rng_verify_zeroization.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_test_rng_verify_zeroization.retTy rv⌝

theorem test_rng_verify_zeroization_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "test_rng_verify_zeroization" OpenSSL.ProvidersImplementationsRands.TestRng.sourceTU_fn_test_rng_verify_zeroization (test_rng_verify_zeroization_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.ProvidersImplementationsRandsTestRng
