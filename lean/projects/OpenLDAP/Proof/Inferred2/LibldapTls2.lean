import OpenLDAP.Code.libraries.libldap.«tls2.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `libraries/libldap/tls2.c`: bodies that call functions

`ldap_install_tls`, `ldap_pvt_tls_init`, `ldap_pvt_tls_inplace`.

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

namespace OpenLDAP.Proof.Inferred2.LibldapTls2

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_install_tls`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ldap_tls_inplace`, `ldap_int_tls_start`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_install_tls_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Tls2.sourceTU_fn_ldap_install_tls.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Tls2.sourceTU_fn_ldap_install_tls.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.structTy "ldap_common")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.1 (.ptr (.typedef "LDAPConn" (.structTy "ldap_conn"))) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1, Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Tls2.sourceTU_fn_ldap_install_tls.retTy rv⌝

theorem ldap_install_tls_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_install_tls" ++ prog.globalEnv).lookup "ldap_tls_inplace" = none)
    (hce0 : enumConst? prog.tags "ldap_tls_inplace" = none)
    (hcp0 : prog.fnProtos "ldap_tls_inplace" = some ((PCMFnSpec.handed [(.ptr (.typedef "LDAP" (.structTy "ldap")))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "LDAP" (.structTy "ldap")))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "LDAP" (.structTy "ldap")))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ldap_tls_inplace" (PCMFnSpec.handed [(.ptr (.typedef "LDAP" (.structTy "ldap")))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "ldap_install_tls" ++ prog.globalEnv).lookup "ldap_int_tls_start" = none)
    (hce1 : enumConst? prog.tags "ldap_int_tls_start" = none)
    (hcp1 : prog.fnProtos "ldap_int_tls_start" = some ((PCMFnSpec.handed [(.ptr (.typedef "LDAP" (.structTy "ldap"))), (.ptr (.typedef "LDAPConn" (.structTy "ldap_conn"))), (.ptr (.typedef "LDAPURLDesc" (.structTy "ldap_url_desc")))] false (.int .i32) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "LDAP" (.structTy "ldap"))), (.ptr (.typedef "LDAPConn" (.structTy "ldap_conn"))), (.ptr (.typedef "LDAPURLDesc" (.structTy "ldap_url_desc")))] false (.int .i32) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "LDAP" (.structTy "ldap"))), (.ptr (.typedef "LDAPConn" (.structTy "ldap_conn"))), (.ptr (.typedef "LDAPURLDesc" (.structTy "ldap_url_desc")))] false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ldap_int_tls_start" (PCMFnSpec.handed [(.ptr (.typedef "LDAP" (.structTy "ldap"))), (.ptr (.typedef "LDAPConn" (.structTy "ldap_conn"))), (.ptr (.typedef "LDAPURLDesc" (.structTy "ldap_url_desc")))] false (.int .i32) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "ldap") "ldc" = some (0, (.ptr (.structTy "ldap_common"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ldap_common") "ldc_defconn" = some (64, (.ptr (.typedef "LDAPConn" (.structTy "ldap_conn"))))) :
    PCMBodyValid prog cfg ext n "ldap_install_tls" OpenLDAP.Libldap.Tls2.sourceTU_fn_ldap_install_tls (ldap_install_tls_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_pvt_tls_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `tls_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ldap_pvt_tls_init_inferred_spec (tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Tls2.sourceTU_fn_ldap_pvt_tls_init.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Tls2.sourceTU_fn_ldap_pvt_tls_init.retTy
  ghost := BitVec 32 × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.int .i32 g.1]⌝ ∗
    PointsTo tags b1 0 g.2.1 (.ptr (.typedef "tls_impl" (.structTy "tls_impl"))) g.2.2.1 ∗
    P0 g.2.2.2 [g.2.2.1, Val.int IntKind.i32 g.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.Tls2.sourceTU_fn_ldap_pvt_tls_init.retTy rv⌝ ∗
    PointsTo tags b1 0 g.2.1 (.ptr (.typedef "tls_impl" (.structTy "tls_impl"))) g.2.2.1

theorem ldap_pvt_tls_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_tls_init" ++ prog.globalEnv).lookup "tls_init" = none)
    (hce0 : enumConst? prog.tags "tls_init" = none)
    (hcp0 : prog.fnProtos "tls_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "tls_impl" (.structTy "tls_impl"))), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "tls_impl" (.structTy "tls_impl"))), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "tls_impl" (.structTy "tls_impl"))), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "tls_init" (PCMFnSpec.handed [(.ptr (.typedef "tls_impl" (.structTy "tls_impl"))), (.int .i32)] false (.int .i32) P0))
    (hgv1 : (prog.fnStatics "ldap_pvt_tls_init" ++ prog.globalEnv).lookup "tls_imp" = some (b1, (.ptr (.typedef "tls_impl" (.structTy "tls_impl"))))) :
    PCMBodyValid prog cfg ext n "ldap_pvt_tls_init" OpenLDAP.Libldap.Tls2.sourceTU_fn_ldap_pvt_tls_init (ldap_pvt_tls_init_inferred_spec prog.tags b1 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, q, v0, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_pvt_tls_inplace`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_sockbuf_ctrl`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ldap_pvt_tls_inplace_inferred_spec (tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Tls2.sourceTU_fn_ldap_pvt_tls_inplace.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Tls2.sourceTU_fn_ldap_pvt_tls_inplace.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 176 < ptrDiffLimit⌝ ∗
    PointsTo tags b1 0 g.2.2.2.2.1 (.ptr (.typedef "tls_impl" (.structTy "tls_impl"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 176) g.2.2.2.2.1 (.ptr (.typedef "Sockbuf_IO" (.structTy "sockbuf_io"))) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 3), g.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.Tls2.sourceTU_fn_ldap_pvt_tls_inplace.retTy rv⌝ ∗
    PointsTo tags b1 0 g.2.2.2.2.1 (.ptr (.typedef "tls_impl" (.structTy "tls_impl"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 176) g.2.2.2.2.1 (.ptr (.typedef "Sockbuf_IO" (.structTy "sockbuf_io"))) g.2.2.2.2.2.1

theorem ldap_pvt_tls_inplace_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_tls_inplace" ++ prog.globalEnv).lookup "ber_sockbuf_ctrl" = none)
    (hce0 : enumConst? prog.tags "ber_sockbuf_ctrl" = none)
    (hcp0 : prog.fnProtos "ber_sockbuf_ctrl" = some ((PCMFnSpec.handed [(.ptr (.typedef "Sockbuf" (.structTy "sockbuf"))), (.int .i32), (.ptr .void)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "Sockbuf" (.structTy "sockbuf"))), (.int .i32), (.ptr .void)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "Sockbuf" (.structTy "sockbuf"))), (.int .i32), (.ptr .void)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_sockbuf_ctrl" (PCMFnSpec.handed [(.ptr (.typedef "Sockbuf" (.structTy "sockbuf"))), (.int .i32), (.ptr .void)] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "tls_impl") "ti_sbio" = some (176, (.ptr (.typedef "Sockbuf_IO" (.structTy "sockbuf_io")))))
    (hgv1 : (prog.fnStatics "ldap_pvt_tls_inplace" ++ prog.globalEnv).lookup "tls_imp" = some (b1, (.ptr (.typedef "tls_impl" (.structTy "tls_impl"))))) :
    PCMBodyValid prog cfg ext n "ldap_pvt_tls_inplace" OpenLDAP.Libldap.Tls2.sourceTU_fn_ldap_pvt_tls_inplace (ldap_pvt_tls_inplace_inferred_spec prog.tags b1 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b2, o2, q, v1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenLDAP.Proof.Inferred2.LibldapTls2
