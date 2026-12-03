import OpenSSL.Code.providers.implementations.keymgmt.«dh_kmgmt.c»
import OpenSSL.Proof.Inferred.CryptoDhDhLib
import OpenSSL.Proof.Inferred.ProvidersProvRunning
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/keymgmt/dh_kmgmt.c`: bodies that call functions

`dh_gen_set_template`, `dh_has`, `dh_load`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`OpenSSL/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred2.ProvidersImplementationsKeymgmtDhKmgmt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dh_gen_set_template`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_prov_is_running`, `ossl_dh_get0_params`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dh_gen_set_template_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKeymgmt.DhKmgmt.sourceTU_fn_dh_gen_set_template.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKeymgmt.DhKmgmt.sourceTU_fn_dh_gen_set_template.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.typedef "FFC_PARAMS" (.structTy "ffc_params_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKeymgmt.DhKmgmt.sourceTU_fn_dh_gen_set_template.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.typedef "FFC_PARAMS" (.structTy "ffc_params_st")))

theorem dh_gen_set_template_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "dh_gen_set_template" ++ prog.globalEnv).lookup "ossl_prov_is_running" = none)
    (hce0 : enumConst? prog.tags "ossl_prov_is_running" = none)
    (hcp0 : prog.fnProtos "ossl_prov_is_running" = some ((OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_prov_is_running" (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "dh_gen_set_template" ++ prog.globalEnv).lookup "ossl_dh_get0_params" = none)
    (hce1 : enumConst? prog.tags "ossl_dh_get0_params" = none)
    (hcp1 : prog.fnProtos "ossl_dh_get0_params" = some ((OpenSSL.Proof.Inferred.CryptoDhDhLib.ossl_dh_get0_params_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoDhDhLib.ossl_dh_get0_params_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoDhDhLib.ossl_dh_get0_params_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ossl_dh_get0_params" (OpenSSL.Proof.Inferred.CryptoDhDhLib.ossl_dh_get0_params_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_gen_ctx") "ffc_params" = some (8, (.ptr (.typedef "FFC_PARAMS" (.structTy "ffc_params_st"))))) :
    PCMBodyValid prog cfg ext n "dh_gen_set_template" OpenSSL.ProvidersImplementationsKeymgmt.DhKmgmt.sourceTU_fn_dh_gen_set_template (dh_gen_set_template_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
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

/-- `dh_has`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_prov_is_running`, `DH_get0_pub_key`, `DH_get0_p`, `DH_get0_g`, `DH_get0_priv_key`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dh_has_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKeymgmt.DhKmgmt.sourceTU_fn_dh_has.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKeymgmt.DhKmgmt.sourceTU_fn_dh_has.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × Val × Val × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 120 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKeymgmt.DhKmgmt.sourceTU_fn_dh_has.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.2.2

theorem dh_has_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "dh_has" ++ prog.globalEnv).lookup "ossl_prov_is_running" = none)
    (hce0 : enumConst? prog.tags "ossl_prov_is_running" = none)
    (hcp0 : prog.fnProtos "ossl_prov_is_running" = some ((OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_prov_is_running" (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "dh_has" ++ prog.globalEnv).lookup "DH_get0_pub_key" = none)
    (hce1 : enumConst? prog.tags "DH_get0_pub_key" = none)
    (hcp1 : prog.fnProtos "DH_get0_pub_key" = some ((OpenSSL.Proof.Inferred.CryptoDhDhLib.DH_get0_pub_key_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoDhDhLib.DH_get0_pub_key_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoDhDhLib.DH_get0_pub_key_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "DH_get0_pub_key" (OpenSSL.Proof.Inferred.CryptoDhDhLib.DH_get0_pub_key_inferred_spec prog.tags))
    (hcl2 : (prog.fnStatics "dh_has" ++ prog.globalEnv).lookup "DH_get0_p" = none)
    (hce2 : enumConst? prog.tags "DH_get0_p" = none)
    (hcp2 : prog.fnProtos "DH_get0_p" = some ((OpenSSL.Proof.Inferred.CryptoDhDhLib.DH_get0_p_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoDhDhLib.DH_get0_p_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoDhDhLib.DH_get0_p_inferred_spec prog.tags).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "DH_get0_p" (OpenSSL.Proof.Inferred.CryptoDhDhLib.DH_get0_p_inferred_spec prog.tags))
    (hcl3 : (prog.fnStatics "dh_has" ++ prog.globalEnv).lookup "DH_get0_g" = none)
    (hce3 : enumConst? prog.tags "DH_get0_g" = none)
    (hcp3 : prog.fnProtos "DH_get0_g" = some ((OpenSSL.Proof.Inferred.CryptoDhDhLib.DH_get0_g_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoDhDhLib.DH_get0_g_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoDhDhLib.DH_get0_g_inferred_spec prog.tags).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "DH_get0_g" (OpenSSL.Proof.Inferred.CryptoDhDhLib.DH_get0_g_inferred_spec prog.tags))
    (hcl4 : (prog.fnStatics "dh_has" ++ prog.globalEnv).lookup "DH_get0_priv_key" = none)
    (hce4 : enumConst? prog.tags "DH_get0_priv_key" = none)
    (hcp4 : prog.fnProtos "DH_get0_priv_key" = some ((OpenSSL.Proof.Inferred.CryptoDhDhLib.DH_get0_priv_key_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoDhDhLib.DH_get0_priv_key_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoDhDhLib.DH_get0_priv_key_inferred_spec prog.tags).variadic))
    (hcv4 : ∀ i, PCMFnValid prog cfg ext i "DH_get0_priv_key" (OpenSSL.Proof.Inferred.CryptoDhDhLib.DH_get0_priv_key_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "dh_has" OpenSSL.ProvidersImplementationsKeymgmt.DhKmgmt.sourceTU_fn_dh_has (dh_has_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  have _hcv4 := hcv4 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v1, v2, v0, v3⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dh_load`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_prov_is_running`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dh_load_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKeymgmt.DhKmgmt.sourceTU_fn_dh_load.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKeymgmt.DhKmgmt.sourceTU_fn_dh_load.retTy
  ghost := BlockId × Nat × BitVec 64 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.ptr (.typedef "DH" (.structTy "dh_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKeymgmt.DhKmgmt.sourceTU_fn_dh_load.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "DH" (.structTy "dh_st")))

theorem dh_load_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "dh_load" ++ prog.globalEnv).lookup "ossl_prov_is_running" = none)
    (hce0 : enumConst? prog.tags "ossl_prov_is_running" = none)
    (hcp0 : prog.fnProtos "ossl_prov_is_running" = some ((OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_prov_is_running" (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "dh_load" OpenSSL.ProvidersImplementationsKeymgmt.DhKmgmt.sourceTU_fn_dh_load (dh_load_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.ProvidersImplementationsKeymgmtDhKmgmt
