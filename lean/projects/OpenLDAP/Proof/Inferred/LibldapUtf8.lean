import OpenLDAP.Code.libraries.libldap.«utf-8.c»
import SepLogic.PCM.AutoSegment

/-!
# `libraries/libldap/utf-8.c`: bodies proved under an inferred footprint

`ldap_utf8_isalnum`, `ldap_utf8_isalpha`, `ldap_utf8_isascii`, `ldap_utf8_isdigit`,
`ldap_utf8_islower`, `ldap_utf8_isspace`, `ldap_utf8_isupper`, `ldap_utf8_isxdigit`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenLDAP/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenLDAP.Proof.Inferred.LibldapUtf8

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_utf8_isalnum`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ldap_utf8_isalnum_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isalnum.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isalnum.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.const_ (.int .u8)) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isalnum.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.const_ (.int .u8)) (.int .u8 g.2.2.2)

theorem ldap_utf8_isalnum_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ldap_utf8_isalnum" OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isalnum (ldap_utf8_isalnum_inferred_spec prog.tags) := by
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

/-- `ldap_utf8_isalpha`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ldap_utf8_isalpha_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isalpha.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isalpha.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.const_ (.int .u8)) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isalpha.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.const_ (.int .u8)) (.int .u8 g.2.2.2)

theorem ldap_utf8_isalpha_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ldap_utf8_isalpha" OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isalpha (ldap_utf8_isalpha_inferred_spec prog.tags) := by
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

/-- `ldap_utf8_isascii`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ldap_utf8_isascii_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isascii.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isascii.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.const_ (.int .u8)) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isascii.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.const_ (.int .u8)) (.int .u8 g.2.2.2)

theorem ldap_utf8_isascii_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ldap_utf8_isascii" OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isascii (ldap_utf8_isascii_inferred_spec prog.tags) := by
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

/-- `ldap_utf8_isdigit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ldap_utf8_isdigit_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isdigit.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isdigit.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.const_ (.int .u8)) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isdigit.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.const_ (.int .u8)) (.int .u8 g.2.2.2)

theorem ldap_utf8_isdigit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ldap_utf8_isdigit" OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isdigit (ldap_utf8_isdigit_inferred_spec prog.tags) := by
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

/-- `ldap_utf8_islower`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ldap_utf8_islower_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_islower.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_islower.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.const_ (.int .u8)) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_islower.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.const_ (.int .u8)) (.int .u8 g.2.2.2)

theorem ldap_utf8_islower_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ldap_utf8_islower" OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_islower (ldap_utf8_islower_inferred_spec prog.tags) := by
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

/-- `ldap_utf8_isspace`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ldap_utf8_isspace_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isspace.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isspace.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.const_ (.int .u8)) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isspace.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.const_ (.int .u8)) (.int .u8 g.2.2.2)

theorem ldap_utf8_isspace_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ldap_utf8_isspace" OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isspace (ldap_utf8_isspace_inferred_spec prog.tags) := by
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

/-- `ldap_utf8_isupper`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ldap_utf8_isupper_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isupper.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isupper.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.const_ (.int .u8)) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isupper.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.const_ (.int .u8)) (.int .u8 g.2.2.2)

theorem ldap_utf8_isupper_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ldap_utf8_isupper" OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isupper (ldap_utf8_isupper_inferred_spec prog.tags) := by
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

/-- `ldap_utf8_isxdigit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ldap_utf8_isxdigit_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isxdigit.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isxdigit.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.const_ (.int .u8)) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isxdigit.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.const_ (.int .u8)) (.int .u8 g.2.2.2)

theorem ldap_utf8_isxdigit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ldap_utf8_isxdigit" OpenLDAP.Libldap.Utf8.sourceTU_fn_ldap_utf8_isxdigit (ldap_utf8_isxdigit_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenLDAP.Proof.Inferred.LibldapUtf8
