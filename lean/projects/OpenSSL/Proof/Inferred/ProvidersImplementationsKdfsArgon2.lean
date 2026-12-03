import OpenSSL.Code.providers.implementations.kdfs.«argon2.c»
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/kdfs/argon2.c`: bodies proved under an inferred footprint

`data_indep_addressing`, `kdf_argon2_gettable_ctx_params`, `kdf_argon2_settable_ctx_params`,
`load64`, `mul_lower`, `store32`, `store64`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.ProvidersImplementationsKdfsArgon2

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `data_indep_addressing`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def data_indep_addressing_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_data_indep_addressing.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_data_indep_addressing.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 8 × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .int .u8 g.2.2.2.1] ∧ g.2.1 + 100 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 100) g.2.2.2.2.1 (.typedef "ARGON2_TYPE" (.int .u32)) (.int .u32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_data_indep_addressing.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 100) g.2.2.2.2.1 (.typedef "ARGON2_TYPE" (.int .u32)) (.int .u32 g.2.2.2.2.2)

theorem data_indep_addressing_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("provctx", (.ptr .void)), ("outlen", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("pwd", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("pwdlen", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("salt", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("saltlen", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("secret", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("secretlen", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("ad", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("adlen", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("t_cost", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("m_cost", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("lanes", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("threads", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("version", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("early_clean", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("type", (.typedef "ARGON2_TYPE" (.int .u32))), ("memory", (.ptr (.typedef "BLOCK" (.anonStruct [("v", (.array (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (some 128)))])))), ("passes", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("memory_blocks", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("segment_length", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("lane_length", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("libctx", (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st")))), ("md", (.ptr (.typedef "EVP_MD" (.structTy "evp_md_st")))), ("mac", (.ptr (.typedef "EVP_MAC" (.structTy "evp_mac_st")))), ("propq", (.ptr (.int .i8)))]) "type" = some (100, (.typedef "ARGON2_TYPE" (.int .u32)))) :
    PCMBodyValid prog cfg ext n "data_indep_addressing" OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_data_indep_addressing (data_indep_addressing_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kdf_argon2_gettable_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kdf_argon2_gettable_ctx_params_inferred_spec (_tags : TypeEnv) (_b2 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_kdf_argon2_gettable_ctx_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_kdf_argon2_gettable_ctx_params.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_kdf_argon2_gettable_ctx_params.retTy rv⌝

theorem kdf_argon2_gettable_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hgv2 : (prog.fnStatics "kdf_argon2_gettable_ctx_params" ++ prog.globalEnv).lookup "argon2_get_ctx_params_list" = some (b2, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 2)))) :
    PCMBodyValid prog cfg ext n "kdf_argon2_gettable_ctx_params" OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_kdf_argon2_gettable_ctx_params (kdf_argon2_gettable_ctx_params_inferred_spec prog.tags b2) := by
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

/-- `kdf_argon2_settable_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kdf_argon2_settable_ctx_params_inferred_spec (_tags : TypeEnv) (_b2 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_kdf_argon2_settable_ctx_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_kdf_argon2_settable_ctx_params.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_kdf_argon2_settable_ctx_params.retTy rv⌝

theorem kdf_argon2_settable_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hgv2 : (prog.fnStatics "kdf_argon2_settable_ctx_params" ++ prog.globalEnv).lookup "argon2_set_ctx_params_list" = some (b2, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 13)))) :
    PCMBodyValid prog cfg ext n "kdf_argon2_settable_ctx_params" OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_kdf_argon2_settable_ctx_params (kdf_argon2_settable_ctx_params_inferred_spec prog.tags b2) := by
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

/-- `load64`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def load64_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_load64.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_load64.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 7 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 5) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 6) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 7) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_load64.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 5) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 6) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 7) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2)

theorem load64_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "load64" OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_load64 (load64_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2, v3, v4, v5, v6, v7⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `mul_lower`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def mul_lower_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_mul_lower.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_mul_lower.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_mul_lower.retTy rv⌝

theorem mul_lower_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "mul_lower" OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_mul_lower (mul_lower_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `store32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 4 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def store32_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_store32.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_store32.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.length) ∧ (1 < (g.2.2.2.2.set 0 { toBitVec := BitVec.ofInt 8 (↑(((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat / 1) : Int) }).length) ∧ (2 <  ((g.2.2.2.2.set 0 { toBitVec := BitVec.ofInt 8 (↑(((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat / 1) : Int) }).set 1    { toBitVec := BitVec.ofInt 8 (↑(((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat / 256) : Int) }).length) ∧ (3 <  (((g.2.2.2.2.set 0 { toBitVec := BitVec.ofInt 8 (↑(((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat / 1) : Int) }).set 1      { toBitVec := BitVec.ofInt 8 (↑(((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat / 256) : Int) }).set    2 { toBitVec := BitVec.ofInt 8 (↑(((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat / 65536) : Int) }).length)⌝ ∗
    BlockInfo g.1 g.2.2.2.1 ∗
    BytesAt g.1 g.2.1 Frac.full g.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_store32.retTy rv⌝

theorem store32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "store32" OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_store32 (store32_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, bi0, bs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0, _hreq1, _hreq2, _hreq3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0 _hreq1 _hreq2 _hreq3
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `store64`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 8 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def store64_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_store64.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_store64.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.length) ∧ (1 <  (g.2.2.2.2.set 0    { toBitVec := BitVec.ofInt 8 (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 1) : Int) }).length) ∧ (2 <  ((g.2.2.2.2.set 0      { toBitVec := BitVec.ofInt 8 (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 1) : Int) }).set    1    { toBitVec := BitVec.ofInt 8 (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 256) : Int) }).length) ∧ (3 <  (((g.2.2.2.2.set 0        {         toBitVec :=          BitVec.ofInt 8 (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 1) : Int) }).set      1      {       toBitVec :=        BitVec.ofInt 8 (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 256) : Int) }).set    2    {     toBitVec :=      BitVec.ofInt 8 (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 65536) : Int) }).length) ∧ (4 <  ((((g.2.2.2.2.set 0          {           toBitVec :=            BitVec.ofInt 8 (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 1) : Int) }).set        1        {         toBitVec :=          BitVec.ofInt 8 (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 256) : Int) }).set      2      {       toBitVec :=        BitVec.ofInt 8 (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 65536) : Int) }).set    3    {     toBitVec :=      BitVec.ofInt 8 (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 16777216) : Int) }).length) ∧ (5 <  (((((g.2.2.2.2.set 0            {             toBitVec :=              BitVec.ofInt 8               (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 1) : Int) }).set          1          {           toBitVec :=            BitVec.ofInt 8 (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 256) : Int) }).set        2        {         toBitVec :=          BitVec.ofInt 8 (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 65536) : Int) }).set      3      {       toBitVec :=        BitVec.ofInt 8 (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 16777216) : Int) }).set    4    {     toBitVec :=      BitVec.ofInt 8 (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 4294967296) : Int) }).length) ∧ (6 <  ((((((g.2.2.2.2.set 0              {               toBitVec :=                BitVec.ofInt 8                 (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 1) : Int) }).set            1            {             toBitVec :=              BitVec.ofInt 8               (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 256) : Int) }).set          2          {           toBitVec :=            BitVec.ofInt 8             (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 65536) : Int) }).set        3        {         toBitVec :=          BitVec.ofInt 8 (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 16777216) : Int) }).set      4      {       toBitVec :=        BitVec.ofInt 8 (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 4294967296) : Int) }).set    5    {     toBitVec :=      BitVec.ofInt 8 (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 1099511627776) : Int) }).length) ∧ (7 <  (((((((g.2.2.2.2.set 0                {                 toBitVec :=                  BitVec.ofInt 8                   (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 1) : Int) }).set              1              {               toBitVec :=                BitVec.ofInt 8                 (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 256) : Int) }).set            2            {             toBitVec :=              BitVec.ofInt 8               (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 65536) : Int) }).set          3          {           toBitVec :=            BitVec.ofInt 8             (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 16777216) : Int) }).set        4        {         toBitVec :=          BitVec.ofInt 8           (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 4294967296) : Int) }).set      5      {       toBitVec :=        BitVec.ofInt 8         (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 1099511627776) : Int) }).set    6    {     toBitVec :=      BitVec.ofInt 8       (↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 281474976710656) : Int) }).length)⌝ ∗
    BlockInfo g.1 g.2.2.2.1 ∗
    BytesAt g.1 g.2.1 Frac.full g.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_store64.retTy rv⌝

theorem store64_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "store64" OpenSSL.ProvidersImplementationsKdfs.Argon2.sourceTU_fn_store64 (store64_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, bi0, bs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0, _hreq1, _hreq2, _hreq3, _hreq4, _hreq5, _hreq6, _hreq7⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0 _hreq1 _hreq2 _hreq3 _hreq4 _hreq5 _hreq6 _hreq7
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end OpenSSL.Proof.Inferred.ProvidersImplementationsKdfsArgon2
