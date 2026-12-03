import OpenLDAP.Code.libraries.libldap.«request.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `libraries/libldap/request.c`: bodies that call functions

`ldap_alloc_ber_with_options`, `use_connection`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`OpenLDAP/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenLDAP/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenLDAP.Proof.Inferred2.LibldapRequest

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_alloc_ber_with_options`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_alloc_t`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ldap_alloc_ber_with_options_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Request.sourceTU_fn_ldap_alloc_ber_with_options.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Request.sourceTU_fn_ldap_alloc_ber_with_options.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 16 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.structTy "ldap_common")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "ber_int_t" (.int .i32)) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.int .u16) (.int .u16 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2 [ofIntCast IntKind.i32 (if IntKind.u16.signed = true then g.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.1.toNat : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.Request.sourceTU_fn_ldap_alloc_ber_with_options.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.structTy "ldap_common")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "ber_int_t" (.int .i32)) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.int .u16) (.int .u16 g.2.2.2.2.2.1)

theorem ldap_alloc_ber_with_options_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_alloc_ber_with_options" ++ prog.globalEnv).lookup "ber_alloc_t" = none)
    (hce0 : enumConst? prog.tags "ber_alloc_t" = none)
    (hcp0 : prog.fnProtos "ber_alloc_t" = some ((PCMFnSpec.handed [(.int .i32)] false (.ptr (.typedef "BerElement" (.structTy "berelement"))) P0).retTy, (PCMFnSpec.handed [(.int .i32)] false (.ptr (.typedef "BerElement" (.structTy "berelement"))) P0).paramTys, (PCMFnSpec.handed [(.int .i32)] false (.ptr (.typedef "BerElement" (.structTy "berelement"))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_alloc_t" (PCMFnSpec.handed [(.int .i32)] false (.ptr (.typedef "BerElement" (.structTy "berelement"))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ldap") "ldc" = some (0, (.ptr (.structTy "ldap_common"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ldap_common") "ldc_lberoptions" = some (8, (.int .u16)))
    (hfl2 : fieldLayout? prog.tags (.structTy "ldap") "ld_errno" = some (8, (.typedef "ber_int_t" (.int .i32)))) :
    PCMBodyValid prog cfg ext n "ldap_alloc_ber_with_options" OpenLDAP.Libldap.Request.sourceTU_fn_ldap_alloc_ber_with_options (ldap_alloc_ber_with_options_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `use_connection`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
No specification is known here for `time`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def use_connection_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Request.sourceTU_fn_use_connection.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Request.sourceTU_fn_use_connection.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit ∧ (-2147483648 ≤ g.2.2.2.2.1.toInt + 1 ∧ g.2.2.2.2.1.toInt + 1 ≤ 2147483647)⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 8) (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 24) (.typedef "time_t" (.typedef "__time_t" (.int .i64))) ∗
    P0 g.2.2.2.2.2 [Val.null]
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.Request.sourceTU_fn_use_connection.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 24) (.typedef "time_t" (.typedef "__time_t" (.int .i64)))

theorem use_connection_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "use_connection" ++ prog.globalEnv).lookup "time" = none)
    (hce0 : enumConst? prog.tags "time" = none)
    (hcp0 : prog.fnProtos "time" = some ((PCMFnSpec.handed [(.ptr (.typedef "time_t" (.typedef "__time_t" (.int .i64))))] false (.typedef "time_t" (.typedef "__time_t" (.int .i64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "time_t" (.typedef "__time_t" (.int .i64))))] false (.typedef "time_t" (.typedef "__time_t" (.int .i64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "time_t" (.typedef "__time_t" (.int .i64))))] false (.typedef "time_t" (.typedef "__time_t" (.int .i64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "time" (PCMFnSpec.handed [(.ptr (.typedef "time_t" (.typedef "__time_t" (.int .i64))))] false (.typedef "time_t" (.typedef "__time_t" (.int .i64))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ldap_conn") "lconn_refcnt" = some (8, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ldap_conn") "lconn_lastused" = some (24, (.typedef "time_t" (.typedef "__time_t" (.int .i64))))) :
    PCMBodyValid prog cfg ext n "use_connection" OpenLDAP.Libldap.Request.sourceTU_fn_use_connection (use_connection_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end OpenLDAP.Proof.Inferred2.LibldapRequest
