import OpenSSL.Code.crypto.x509.«pcy_lib.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/pcy_lib.c`: bodies proved under an inferred footprint

`X509_policy_node_get0_parent`, `X509_policy_node_get0_policy`,
`X509_policy_node_get0_qualifiers`, `X509_policy_tree_get0_policies`,
`X509_policy_tree_get0_user_policies`, `X509_policy_tree_level_count`,
`ossl_check_const_X509_POLICY_NODE_sk_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509PcyLib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_policy_node_get0_parent`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_policy_node_get0_parent_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_node_get0_parent.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_node_get0_parent.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "X509_POLICY_NODE" (.structTy "X509_POLICY_NODE_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_node_get0_parent.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "X509_POLICY_NODE" (.structTy "X509_POLICY_NODE_st"))) g.2.2.2

theorem X509_policy_node_get0_parent_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_POLICY_NODE_st") "parent" = some (8, (.ptr (.typedef "X509_POLICY_NODE" (.structTy "X509_POLICY_NODE_st"))))) :
    PCMBodyValid prog cfg ext n "X509_policy_node_get0_parent" OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_node_get0_parent (X509_policy_node_get0_parent_inferred_spec prog.tags) := by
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

/-- `X509_policy_node_get0_policy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_policy_node_get0_policy_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_node_get0_policy.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_node_get0_policy.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.const_ (.typedef "X509_POLICY_DATA" (.structTy "X509_POLICY_DATA_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_node_get0_policy.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.const_ (.typedef "X509_POLICY_DATA" (.structTy "X509_POLICY_DATA_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) g.2.2.2.2.2

theorem X509_policy_node_get0_policy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_POLICY_NODE_st") "data" = some (0, (.ptr (.const_ (.typedef "X509_POLICY_DATA" (.structTy "X509_POLICY_DATA_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_POLICY_DATA_st") "valid_policy" = some (8, (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))))) :
    PCMBodyValid prog cfg ext n "X509_policy_node_get0_policy" OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_node_get0_policy (X509_policy_node_get0_policy_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_policy_node_get0_qualifiers`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_policy_node_get0_qualifiers_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_node_get0_qualifiers.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_node_get0_qualifiers.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.const_ (.typedef "X509_POLICY_DATA" (.structTy "X509_POLICY_DATA_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "stack_st_POLICYQUALINFO")) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_node_get0_qualifiers.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.const_ (.typedef "X509_POLICY_DATA" (.structTy "X509_POLICY_DATA_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "stack_st_POLICYQUALINFO")) g.2.2.2.2.2

theorem X509_policy_node_get0_qualifiers_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_POLICY_NODE_st") "data" = some (0, (.ptr (.const_ (.typedef "X509_POLICY_DATA" (.structTy "X509_POLICY_DATA_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_POLICY_DATA_st") "qualifier_set" = some (16, (.ptr (.structTy "stack_st_POLICYQUALINFO")))) :
    PCMBodyValid prog cfg ext n "X509_policy_node_get0_qualifiers" OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_node_get0_qualifiers (X509_policy_node_get0_qualifiers_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_policy_tree_get0_policies`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_policy_tree_get0_policies_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_tree_get0_policies.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_tree_get0_policies.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.structTy "stack_st_X509_POLICY_NODE")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_tree_get0_policies.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.structTy "stack_st_X509_POLICY_NODE")) g.2.2.2

theorem X509_policy_tree_get0_policies_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_POLICY_TREE_st") "auth_policies" = some (40, (.ptr (.structTy "stack_st_X509_POLICY_NODE")))) :
    PCMBodyValid prog cfg ext n "X509_policy_tree_get0_policies" OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_tree_get0_policies (X509_policy_tree_get0_policies_inferred_spec prog.tags) := by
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

/-- `X509_policy_tree_get0_user_policies`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_policy_tree_get0_user_policies_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_tree_get0_user_policies.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_tree_get0_user_policies.retTy
  ghost := BlockId × Nat × Frac × Val × Val × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.structTy "stack_st_X509_POLICY_NODE")) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.structTy "stack_st_X509_POLICY_NODE")) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_tree_get0_user_policies.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.structTy "stack_st_X509_POLICY_NODE")) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.structTy "stack_st_X509_POLICY_NODE")) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2)

theorem X509_policy_tree_get0_user_policies_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_POLICY_TREE_st") "flags" = some (56, (.int .u32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_POLICY_TREE_st") "auth_policies" = some (40, (.ptr (.structTy "stack_st_X509_POLICY_NODE"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "X509_POLICY_TREE_st") "user_policies" = some (48, (.ptr (.structTy "stack_st_X509_POLICY_NODE")))) :
    PCMBodyValid prog cfg ext n "X509_policy_tree_get0_user_policies" OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_tree_get0_user_policies (X509_policy_tree_get0_user_policies_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v2, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_policy_tree_level_count`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_policy_tree_level_count_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_tree_level_count.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_tree_level_count.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_tree_level_count.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem X509_policy_tree_level_count_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_POLICY_TREE_st") "nlevel" = some (24, (.int .i32))) :
    PCMBodyValid prog cfg ext n "X509_policy_tree_level_count" OpenSSL.CryptoX509.PcyLib.sourceTU_fn_X509_policy_tree_level_count (X509_policy_tree_level_count_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_X509_POLICY_NODE_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_X509_POLICY_NODE_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.PcyLib.sourceTU_fn_ossl_check_const_X509_POLICY_NODE_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.PcyLib.sourceTU_fn_ossl_check_const_X509_POLICY_NODE_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.PcyLib.sourceTU_fn_ossl_check_const_X509_POLICY_NODE_sk_type.retTy rv⌝

theorem ossl_check_const_X509_POLICY_NODE_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_X509_POLICY_NODE_sk_type" OpenSSL.CryptoX509.PcyLib.sourceTU_fn_ossl_check_const_X509_POLICY_NODE_sk_type (ossl_check_const_X509_POLICY_NODE_sk_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509PcyLib
