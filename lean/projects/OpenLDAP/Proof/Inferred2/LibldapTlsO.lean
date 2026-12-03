import OpenLDAP.Code.libraries.libldap.«tls_o.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `libraries/libldap/tls_o.c`: bodies that call functions

`tlso_bio_create`, `tlso_bio_destroy`, `tlso_ctx_free`, `tlso_ctx_ref`, `tlso_get_cert`,
`tlso_session_new`, `tlso_session_unique`, `tlso_session_upflags`, `tlso_session_version`,
`tlso_verify_ok`.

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

namespace OpenLDAP.Proof.Inferred2.LibldapTlsO

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tlso_bio_create`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BIO_set_init`, `BIO_set_data`, `BIO_clear_flags`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlso_bio_create_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_bio_create.params.map (·.ty)
  retTy := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_bio_create.retTy
  ghost := BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)] ∗
    P1 g.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null] ∗
    P2 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.i32   (~~~BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_bio_create.retTy rv⌝

theorem tlso_bio_create_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "tlso_bio_create" ++ prog.globalEnv).lookup "BIO_set_init" = none)
    (hce0 : enumConst? prog.tags "BIO_set_init" = none)
    (hcp0 : prog.fnProtos "BIO_set_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BIO_set_init" (PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32)] false .void P0))
    (hcl1 : (prog.fnStatics "tlso_bio_create" ++ prog.globalEnv).lookup "BIO_set_data" = none)
    (hce1 : enumConst? prog.tags "BIO_set_data" = none)
    (hcp1 : prog.fnProtos "BIO_set_data" = some ((PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "BIO_set_data" (PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr .void)] false .void P1))
    (hcl2 : (prog.fnStatics "tlso_bio_create" ++ prog.globalEnv).lookup "BIO_clear_flags" = none)
    (hce2 : enumConst? prog.tags "BIO_clear_flags" = none)
    (hcp2 : prog.fnProtos "BIO_clear_flags" = some ((PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32)] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32)] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32)] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "BIO_clear_flags" (PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32)] false .void P2)) :
    PCMBodyValid prog cfg ext n "tlso_bio_create" OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_bio_create (tlso_bio_create_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tlso_bio_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BIO_set_data`, `BIO_set_init`, `BIO_clear_flags`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlso_bio_destroy_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_bio_destroy.params.map (·.ty)
  retTy := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_bio_destroy.retTy
  ghost := BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null] ∗
    P1 g.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)] ∗
    P2 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.i32   (~~~BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_bio_destroy.retTy rv⌝

theorem tlso_bio_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "tlso_bio_destroy" ++ prog.globalEnv).lookup "BIO_set_data" = none)
    (hce0 : enumConst? prog.tags "BIO_set_data" = none)
    (hcp0 : prog.fnProtos "BIO_set_data" = some ((PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BIO_set_data" (PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr .void)] false .void P0))
    (hcl1 : (prog.fnStatics "tlso_bio_destroy" ++ prog.globalEnv).lookup "BIO_set_init" = none)
    (hce1 : enumConst? prog.tags "BIO_set_init" = none)
    (hcp1 : prog.fnProtos "BIO_set_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "BIO_set_init" (PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32)] false .void P1))
    (hcl2 : (prog.fnStatics "tlso_bio_destroy" ++ prog.globalEnv).lookup "BIO_clear_flags" = none)
    (hce2 : enumConst? prog.tags "BIO_clear_flags" = none)
    (hcp2 : prog.fnProtos "BIO_clear_flags" = some ((PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32)] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32)] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32)] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "BIO_clear_flags" (PCMFnSpec.handed [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32)] false .void P2)) :
    PCMBodyValid prog cfg ext n "tlso_bio_destroy" OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_bio_destroy (tlso_bio_destroy_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tlso_ctx_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `SSL_CTX_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlso_ctx_free_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_ctx_free.params.map (·.ty)
  retTy := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_ctx_free.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_ctx_free.retTy rv⌝

theorem tlso_ctx_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "tlso_ctx_free" ++ prog.globalEnv).lookup "SSL_CTX_free" = none)
    (hce0 : enumConst? prog.tags "SSL_CTX_free" = none)
    (hcp0 : prog.fnProtos "SSL_CTX_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "SSL_CTX_free" (PCMFnSpec.handed [(.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st")))] false .void P0)) :
    PCMBodyValid prog cfg ext n "tlso_ctx_free" OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_ctx_free (tlso_ctx_free_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tlso_ctx_ref`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `SSL_CTX_up_ref`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlso_ctx_ref_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_ctx_ref.params.map (·.ty)
  retTy := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_ctx_ref.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_ctx_ref.retTy rv⌝

theorem tlso_ctx_ref_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "tlso_ctx_ref" ++ prog.globalEnv).lookup "SSL_CTX_up_ref" = none)
    (hce0 : enumConst? prog.tags "SSL_CTX_up_ref" = none)
    (hcp0 : prog.fnProtos "SSL_CTX_up_ref" = some ((PCMFnSpec.handed [(.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st")))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st")))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st")))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "SSL_CTX_up_ref" (PCMFnSpec.handed [(.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st")))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "tlso_ctx_ref" OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_ctx_ref (tlso_ctx_ref_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tlso_get_cert`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `SSL_get_verify_result`, `SSL_get1_peer_certificate`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlso_get_cert_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_get_cert.params.map (·.ty)
  retTy := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_get_cert.retTy
  ghost := BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_get_cert.retTy rv⌝

theorem tlso_get_cert_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "tlso_get_cert" ++ prog.globalEnv).lookup "SSL_get_verify_result" = none)
    (hce0 : enumConst? prog.tags "SSL_get_verify_result" = none)
    (hcp0 : prog.fnProtos "SSL_get_verify_result" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st"))))] false (.int .i64) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st"))))] false (.int .i64) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st"))))] false (.int .i64) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "SSL_get_verify_result" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st"))))] false (.int .i64) P0))
    (hcl1 : (prog.fnStatics "tlso_get_cert" ++ prog.globalEnv).lookup "SSL_get1_peer_certificate" = none)
    (hce1 : enumConst? prog.tags "SSL_get1_peer_certificate" = none)
    (hcp1 : prog.fnProtos "SSL_get1_peer_certificate" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st"))))] false (.ptr (.typedef "X509" (.structTy "x509_st"))) P1).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st"))))] false (.ptr (.typedef "X509" (.structTy "x509_st"))) P1).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st"))))] false (.ptr (.typedef "X509" (.structTy "x509_st"))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "SSL_get1_peer_certificate" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st"))))] false (.ptr (.typedef "X509" (.structTy "x509_st"))) P1)) :
    PCMBodyValid prog cfg ext n "tlso_get_cert" OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_get_cert (tlso_get_cert_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tlso_session_new`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `SSL_new`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlso_session_new_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_session_new.params.map (·.ty)
  retTy := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_session_new.retTy
  ghost := BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_session_new.retTy rv⌝

theorem tlso_session_new_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "tlso_session_new" ++ prog.globalEnv).lookup "SSL_new" = none)
    (hce0 : enumConst? prog.tags "SSL_new" = none)
    (hcp0 : prog.fnProtos "SSL_new" = some ((PCMFnSpec.handed [(.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st")))] false (.ptr (.typedef "SSL" (.structTy "ssl_st"))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st")))] false (.ptr (.typedef "SSL" (.structTy "ssl_st"))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st")))] false (.ptr (.typedef "SSL" (.structTy "ssl_st"))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "SSL_new" (PCMFnSpec.handed [(.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st")))] false (.ptr (.typedef "SSL" (.structTy "ssl_st"))) P0)) :
    PCMBodyValid prog cfg ext n "tlso_session_new" OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_session_new (tlso_session_new_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tlso_session_unique`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `SSL_session_reused`, `SSL_get_finished`, `SSL_get_peer_finished`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlso_session_unique_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_session_unique.params.map (·.ty)
  retTy := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_session_unique.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × Frac × BitVec 64 × Val × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "ber_len_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_session_unique.retTy rv⌝

theorem tlso_session_unique_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "tlso_session_unique" ++ prog.globalEnv).lookup "SSL_session_reused" = none)
    (hce0 : enumConst? prog.tags "SSL_session_reused" = none)
    (hcp0 : prog.fnProtos "SSL_session_reused" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st"))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st"))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st"))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "SSL_session_reused" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st"))))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "tlso_session_unique" ++ prog.globalEnv).lookup "SSL_get_finished" = none)
    (hce1 : enumConst? prog.tags "SSL_get_finished" = none)
    (hcp1 : prog.fnProtos "SSL_get_finished" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.ptr .void), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.ptr .void), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.ptr .void), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "SSL_get_finished" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.ptr .void), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1))
    (hcl2 : (prog.fnStatics "tlso_session_unique" ++ prog.globalEnv).lookup "SSL_get_peer_finished" = none)
    (hce2 : enumConst? prog.tags "SSL_get_peer_finished" = none)
    (hcp2 : prog.fnProtos "SSL_get_peer_finished" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.ptr .void), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.ptr .void), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.ptr .void), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "SSL_get_peer_finished" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.ptr .void), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "berval") "bv_len" = some (0, (.typedef "ber_len_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "berval") "bv_val" = some (8, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "tlso_session_unique" OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_session_unique (tlso_session_unique_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, v1, v0, gc0, gc1, gc2⟩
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

/-- `tlso_session_upflags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
No specification is known here for `SSL_get_error`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tlso_session_upflags_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_session_upflags.params.map (·.ty)
  retTy := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_session_upflags.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1] ∧ g.2.1 + 32 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ (-2147483648 ≤ g.2.2.2.2.1.toInt + 1 ∧ g.2.2.2.2.1.toInt + 1 ≤ 2147483647)⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 32) (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.int IntKind.i32   (BitVec.ofInt 32 ((BitVec.ofInt 32 g.2.2.2.2.1.toInt).toInt + (BitVec.ofInt 32 (BitVec.ofInt 32 1).toInt).toInt))]
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_session_upflags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.int .u8)

theorem tlso_session_upflags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "tlso_session_upflags" ++ prog.globalEnv).lookup "SSL_get_error" = none)
    (hce0 : enumConst? prog.tags "SSL_get_error" = none)
    (hcp0 : prog.fnProtos "SSL_get_error" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "SSL_get_error" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.int .i32)] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "sockbuf") "sb_trans_needs_read" = some (32, (.bitField (.int .u32) 1 0)))
    (hfl1 : fieldLayout? prog.tags (.structTy "sockbuf") "sb_trans_needs_write" = some (32, (.bitField (.int .u32) 1 1))) :
    PCMBodyValid prog cfg ext n "tlso_session_upflags" OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_session_upflags (tlso_session_upflags_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tlso_session_version`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `SSL_get_version`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlso_session_version_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_session_version.params.map (·.ty)
  retTy := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_session_version.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_session_version.retTy rv⌝

theorem tlso_session_version_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "tlso_session_version" ++ prog.globalEnv).lookup "SSL_get_version" = none)
    (hce0 : enumConst? prog.tags "SSL_get_version" = none)
    (hcp0 : prog.fnProtos "SSL_get_version" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st"))))] false (.ptr (.const_ (.int .i8))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st"))))] false (.ptr (.const_ (.int .i8))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st"))))] false (.ptr (.const_ (.int .i8))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "SSL_get_version" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st"))))] false (.ptr (.const_ (.int .i8))) P0)) :
    PCMBodyValid prog cfg ext n "tlso_session_version" OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_session_version (tlso_session_version_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tlso_verify_ok`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `tlso_verify_cb`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlso_verify_ok_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_verify_ok.params.map (·.ty)
  retTy := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_verify_ok.retTy
  ghost := BitVec 32 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.int IntKind.i32 g.1, Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_verify_ok.retTy rv⌝

theorem tlso_verify_ok_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "tlso_verify_ok" ++ prog.globalEnv).lookup "tlso_verify_cb" = none)
    (hce0 : enumConst? prog.tags "tlso_verify_cb" = none)
    (hcp0 : prog.fnProtos "tlso_verify_cb" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "tlso_verify_cb" (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "tlso_verify_ok" OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_verify_ok (tlso_verify_ok_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

end OpenLDAP.Proof.Inferred2.LibldapTlsO
