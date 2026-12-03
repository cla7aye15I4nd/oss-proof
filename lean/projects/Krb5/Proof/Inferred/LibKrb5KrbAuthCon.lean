import Krb5.Code.src.lib.krb5.krb.«auth_con.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/krb5/krb/auth_con.c`: bodies proved under an inferred footprint

`krb5_auth_con_get_authdata_context`, `krb5_auth_con_get_checksum_func`,
`krb5_auth_con_get_subkey_enctype`, `krb5_auth_con_getflags`, `krb5_auth_con_getivector`,
`krb5_auth_con_getlocalseqnumber`, `krb5_auth_con_getrcache`, `krb5_auth_con_getremoteseqnumber`,
`krb5_auth_con_set_authdata_context`, `krb5_auth_con_set_checksum_func`,
`krb5_auth_con_set_req_cksumtype`, `krb5_auth_con_set_safe_cksumtype`, `krb5_auth_con_setflags`,
`krb5_auth_con_setivector`, `krb5_auth_con_setrcache`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKrb5KrbAuthCon

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_auth_con_get_authdata_context`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_auth_con_get_authdata_context_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_get_authdata_context.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_get_authdata_context.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 160 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 160) g.2.2.2.2.2.2.1 (.typedef "krb5_authdata_context" (.ptr (.structTy "_krb5_authdata_context"))) g.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_authdata_context" (.ptr (.structTy "_krb5_authdata_context")))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_get_authdata_context.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 160) g.2.2.2.2.2.2.1 (.typedef "krb5_authdata_context" (.ptr (.structTy "_krb5_authdata_context"))) g.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_authdata_context" (.ptr (.structTy "_krb5_authdata_context")))

theorem krb5_auth_con_get_authdata_context_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_auth_context") "ad_context" = some (160, (.typedef "krb5_authdata_context" (.ptr (.structTy "_krb5_authdata_context"))))) :
    PCMBodyValid prog cfg ext n "krb5_auth_con_get_authdata_context" Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_get_authdata_context (krb5_auth_con_get_authdata_context_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_auth_con_get_checksum_func`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_auth_con_get_checksum_func_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_get_checksum_func.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_get_checksum_func.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 144 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 136) g.2.2.2.2.2.2.2.2.1 (.typedef "krb5_mk_req_checksum_func" (.fnPtr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_auth_context" (.ptr (.structTy "_krb5_auth_context"))), (.ptr .void), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false)) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 144) g.2.2.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_mk_req_checksum_func" (.fnPtr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_auth_context" (.ptr (.structTy "_krb5_auth_context"))), (.ptr .void), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false)) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_get_checksum_func.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 136) g.2.2.2.2.2.2.2.2.1 (.typedef "krb5_mk_req_checksum_func" (.fnPtr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_auth_context" (.ptr (.structTy "_krb5_auth_context"))), (.ptr .void), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false)) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 144) g.2.2.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_mk_req_checksum_func" (.fnPtr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_auth_context" (.ptr (.structTy "_krb5_auth_context"))), (.ptr .void), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false)) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.ptr .void)

theorem krb5_auth_con_get_checksum_func_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_auth_context") "checksum_func" = some (136, (.typedef "krb5_mk_req_checksum_func" (.fnPtr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_auth_context" (.ptr (.structTy "_krb5_auth_context"))), (.ptr .void), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_auth_context") "checksum_func_data" = some (144, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "krb5_auth_con_get_checksum_func" Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_get_checksum_func (krb5_auth_con_get_checksum_func_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_auth_con_get_subkey_enctype`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_auth_con_get_subkey_enctype_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_get_subkey_enctype.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_get_subkey_enctype.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 152 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 152) g.2.2.2.2.2.2.1 (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_get_subkey_enctype.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 152) g.2.2.2.2.2.2.1 (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))

theorem krb5_auth_con_get_subkey_enctype_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_auth_context") "negotiated_etype" = some (152, (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "krb5_auth_con_get_subkey_enctype" Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_get_subkey_enctype (krb5_auth_con_get_subkey_enctype_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_auth_con_getflags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_auth_con_getflags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_getflags.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_getflags.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 64 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.2.2.1 (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) (.int .i32 g.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_getflags.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.2.2.1 (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) (.int .i32 g.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))

theorem krb5_auth_con_getflags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_auth_context") "auth_context_flags" = some (64, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) :
    PCMBodyValid prog cfg ext n "krb5_auth_con_getflags" Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_getflags (krb5_auth_con_getflags_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_auth_con_getivector`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_auth_con_getivector_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_getivector.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_getivector.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 104 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 104) g.2.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_pointer" (.ptr .void))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_getivector.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 104) g.2.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_pointer" (.ptr .void))

theorem krb5_auth_con_getivector_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_auth_context") "cstate" = some (96, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "krb5_auth_con_getivector" Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_getivector (krb5_auth_con_getivector_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_auth_con_getlocalseqnumber`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_auth_con_getlocalseqnumber_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_getlocalseqnumber.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_getlocalseqnumber.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 72 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 72) g.2.2.2.2.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_getlocalseqnumber.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 72) g.2.2.2.2.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))

theorem krb5_auth_con_getlocalseqnumber_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_auth_context") "local_seq_number" = some (72, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))) :
    PCMBodyValid prog cfg ext n "krb5_auth_con_getlocalseqnumber" Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_getlocalseqnumber (krb5_auth_con_getlocalseqnumber_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_auth_con_getrcache`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_auth_con_getrcache_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_getrcache.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_getrcache.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 112 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 112) g.2.2.2.2.2.2.1 (.typedef "krb5_rcache" (.ptr (.structTy "krb5_rc_st"))) g.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_rcache" (.ptr (.structTy "krb5_rc_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_getrcache.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 112) g.2.2.2.2.2.2.1 (.typedef "krb5_rcache" (.ptr (.structTy "krb5_rc_st"))) g.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_rcache" (.ptr (.structTy "krb5_rc_st")))

theorem krb5_auth_con_getrcache_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_auth_context") "rcache" = some (112, (.typedef "krb5_rcache" (.ptr (.structTy "krb5_rc_st"))))) :
    PCMBodyValid prog cfg ext n "krb5_auth_con_getrcache" Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_getrcache (krb5_auth_con_getrcache_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_auth_con_getremoteseqnumber`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_auth_con_getremoteseqnumber_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_getremoteseqnumber.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_getremoteseqnumber.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 68 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 68) g.2.2.2.2.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_getremoteseqnumber.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 68) g.2.2.2.2.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))

theorem krb5_auth_con_getremoteseqnumber_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_auth_context") "remote_seq_number" = some (68, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))) :
    PCMBodyValid prog cfg ext n "krb5_auth_con_getremoteseqnumber" Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_getremoteseqnumber (krb5_auth_con_getremoteseqnumber_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_auth_con_set_authdata_context`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_auth_con_set_authdata_context_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_set_authdata_context.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_set_authdata_context.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 160 < ptrDiffLimit ∧ g.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 160) (.typedef "krb5_authdata_context" (.ptr (.structTy "_krb5_authdata_context")))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_set_authdata_context.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 160) (.typedef "krb5_authdata_context" (.ptr (.structTy "_krb5_authdata_context")))

theorem krb5_auth_con_set_authdata_context_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_auth_context") "ad_context" = some (160, (.typedef "krb5_authdata_context" (.ptr (.structTy "_krb5_authdata_context"))))) :
    PCMBodyValid prog cfg ext n "krb5_auth_con_set_authdata_context" Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_set_authdata_context (krb5_auth_con_set_authdata_context_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_auth_con_set_checksum_func`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_auth_con_set_checksum_func_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_set_checksum_func.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_set_checksum_func.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 144 < ptrDiffLimit ∧ g.2.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 136) (.typedef "krb5_mk_req_checksum_func" (.fnPtr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_auth_context" (.ptr (.structTy "_krb5_auth_context"))), (.ptr .void), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 144) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_set_checksum_func.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 136) (.typedef "krb5_mk_req_checksum_func" (.fnPtr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_auth_context" (.ptr (.structTy "_krb5_auth_context"))), (.ptr .void), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 144) (.ptr .void)

theorem krb5_auth_con_set_checksum_func_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_auth_context") "checksum_func" = some (136, (.typedef "krb5_mk_req_checksum_func" (.fnPtr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_auth_context" (.ptr (.structTy "_krb5_auth_context"))), (.ptr .void), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_auth_context") "checksum_func_data" = some (144, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "krb5_auth_con_set_checksum_func" Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_set_checksum_func (krb5_auth_con_set_checksum_func_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_auth_con_set_req_cksumtype`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_auth_con_set_req_cksumtype_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_set_req_cksumtype.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_set_req_cksumtype.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 88) (.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_set_req_cksumtype.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 88) (.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))

theorem krb5_auth_con_set_req_cksumtype_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_auth_context") "req_cksumtype" = some (88, (.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "krb5_auth_con_set_req_cksumtype" Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_set_req_cksumtype (krb5_auth_con_set_req_cksumtype_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_auth_con_set_safe_cksumtype`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_auth_con_set_safe_cksumtype_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_set_safe_cksumtype.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_set_safe_cksumtype.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 92 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 92) (.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_set_safe_cksumtype.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 92) (.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))

theorem krb5_auth_con_set_safe_cksumtype_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_auth_context") "safe_cksumtype" = some (92, (.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "krb5_auth_con_set_safe_cksumtype" Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_set_safe_cksumtype (krb5_auth_con_set_safe_cksumtype_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_auth_con_setflags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_auth_con_setflags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_setflags.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_setflags.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 64) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_setflags.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 64) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))

theorem krb5_auth_con_setflags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_auth_context") "auth_context_flags" = some (64, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) :
    PCMBodyValid prog cfg ext n "krb5_auth_con_setflags" Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_setflags (krb5_auth_con_setflags_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_auth_con_setivector`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_auth_con_setivector_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_setivector.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_setivector.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_setivector.retTy rv⌝

theorem krb5_auth_con_setivector_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "krb5_auth_con_setivector" Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_setivector (krb5_auth_con_setivector_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_auth_con_setrcache`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_auth_con_setrcache_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_setrcache.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_setrcache.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 112 < ptrDiffLimit ∧ g.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 112) (.typedef "krb5_rcache" (.ptr (.structTy "krb5_rc_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_setrcache.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 112) (.typedef "krb5_rcache" (.ptr (.structTy "krb5_rc_st")))

theorem krb5_auth_con_setrcache_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_auth_context") "rcache" = some (112, (.typedef "krb5_rcache" (.ptr (.structTy "krb5_rc_st"))))) :
    PCMBodyValid prog cfg ext n "krb5_auth_con_setrcache" Krb5.LibKrb5Krb.AuthCon.sourceTU_fn_krb5_auth_con_setrcache (krb5_auth_con_setrcache_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

end Krb5.Proof.Inferred.LibKrb5KrbAuthCon
