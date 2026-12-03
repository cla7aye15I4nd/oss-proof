import Krb5.Code.src.lib.gssapi.generic.«util_errmap.c»
import Krb5.Proof.Inferred.LibApputilsNetServer
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/gssapi/generic/util_errmap.c`: bodies that call functions

`gssint_mecherrmap_init`, `gssint_mecherrmap_map_errcode`, `mecherrmap__pairarray_destroy`,
`mecherrmap__pairarray_init`, `mecherrmap_destroy`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Krb5/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred2.LibGssapiGenericUtilErrmap

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gssint_mecherrmap_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `k5_mutex_finish_init`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
No specification is known here for `mecherrmap_init`, `mecherrmap_destroy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gssint_mecherrmap_init_inferred_spec (_tags : TypeEnv) (b0 : BlockId) (_b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiGeneric.UtilErrmap.sourceTU_fn_gssint_mecherrmap_init.params.map (·.ty)
  retTy := Krb5.LibGssapiGeneric.UtilErrmap.sourceTU_fn_gssint_mecherrmap_init.retTy
  ghost := G0 × G2
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g.1 [Val.ptr b0 0] ∗
    P2 g.2 [Val.ptr b0 0]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiGeneric.UtilErrmap.sourceTU_fn_gssint_mecherrmap_init.retTy rv⌝

theorem gssint_mecherrmap_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssint_mecherrmap_init" ++ prog.globalEnv).lookup "mecherrmap_init" = none)
    (hce0 : enumConst? prog.tags "mecherrmap_init" = none)
    (hcp0 : prog.fnProtos "mecherrmap_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "mecherrmap" (.anonStruct [("a", (.typedef "mecherrmap__pairarray" (.structTy "mecherrmap__pairarray__header"))), ("nextidx", (.int .i64))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "mecherrmap" (.anonStruct [("a", (.typedef "mecherrmap__pairarray" (.structTy "mecherrmap__pairarray__header"))), ("nextidx", (.int .i64))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "mecherrmap" (.anonStruct [("a", (.typedef "mecherrmap__pairarray" (.structTy "mecherrmap__pairarray__header"))), ("nextidx", (.int .i64))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "mecherrmap_init" (PCMFnSpec.handed [(.ptr (.typedef "mecherrmap" (.anonStruct [("a", (.typedef "mecherrmap__pairarray" (.structTy "mecherrmap__pairarray__header"))), ("nextidx", (.int .i64))])))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "gssint_mecherrmap_init" ++ prog.globalEnv).lookup "k5_mutex_finish_init" = none)
    (hce1 : enumConst? prog.tags "k5_mutex_finish_init" = none)
    (hcp1 : prog.fnProtos "k5_mutex_finish_init" = some ((Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_finish_init" (Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags))
    (hcl2 : (prog.fnStatics "gssint_mecherrmap_init" ++ prog.globalEnv).lookup "mecherrmap_destroy" = none)
    (hce2 : enumConst? prog.tags "mecherrmap_destroy" = none)
    (hcp2 : prog.fnProtos "mecherrmap_destroy" = some ((PCMFnSpec.handed [(.ptr (.typedef "mecherrmap" (.anonStruct [("a", (.typedef "mecherrmap__pairarray" (.structTy "mecherrmap__pairarray__header"))), ("nextidx", (.int .i64))])))] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "mecherrmap" (.anonStruct [("a", (.typedef "mecherrmap__pairarray" (.structTy "mecherrmap__pairarray__header"))), ("nextidx", (.int .i64))])))] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "mecherrmap" (.anonStruct [("a", (.typedef "mecherrmap__pairarray" (.structTy "mecherrmap__pairarray__header"))), ("nextidx", (.int .i64))])))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "mecherrmap_destroy" (PCMFnSpec.handed [(.ptr (.typedef "mecherrmap" (.anonStruct [("a", (.typedef "mecherrmap__pairarray" (.structTy "mecherrmap__pairarray__header"))), ("nextidx", (.int .i64))])))] false .void P2))
    (hgv0 : (prog.fnStatics "gssint_mecherrmap_init" ++ prog.globalEnv).lookup "m" = some (b0, (.typedef "mecherrmap" (.anonStruct [("a", (.typedef "mecherrmap__pairarray" (.structTy "mecherrmap__pairarray__header"))), ("nextidx", (.int .i64))]))))
    (hgv1 : (prog.fnStatics "gssint_mecherrmap_init" ++ prog.globalEnv).lookup "mutex" = some (b1, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))) :
    PCMBodyValid prog cfg ext n "gssint_mecherrmap_init" Krb5.LibGssapiGeneric.UtilErrmap.sourceTU_fn_gssint_mecherrmap_init (gssint_mecherrmap_init_inferred_spec prog.tags b0 b1 P0 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨gc0, gc1⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gssint_mecherrmap_map_errcode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssint_mecherrmap_map`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gssint_mecherrmap_map_errcode_inferred_spec (_tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiGeneric.UtilErrmap.sourceTU_fn_gssint_mecherrmap_map_errcode.params.map (·.ty)
  retTy := Krb5.LibGssapiGeneric.UtilErrmap.sourceTU_fn_gssint_mecherrmap_map_errcode.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u32 g.1, Val.ptr b1 0]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiGeneric.UtilErrmap.sourceTU_fn_gssint_mecherrmap_map_errcode.retTy rv⌝

theorem gssint_mecherrmap_map_errcode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssint_mecherrmap_map_errcode" ++ prog.globalEnv).lookup "gssint_mecherrmap_map" = none)
    (hce0 : enumConst? prog.tags "gssint_mecherrmap_map" = none)
    (hcp0 : prog.fnProtos "gssint_mecherrmap_map" = some ((PCMFnSpec.handed [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "gss_OID_desc" (.structTy "gss_OID_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "gss_OID_desc" (.structTy "gss_OID_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "gss_OID_desc" (.structTy "gss_OID_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssint_mecherrmap_map" (PCMFnSpec.handed [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "gss_OID_desc" (.structTy "gss_OID_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0))
    (hgv1 : (prog.fnStatics "gssint_mecherrmap_map_errcode" ++ prog.globalEnv).lookup "no_oid" = some (b1, (.typedef "gss_OID_desc" (.structTy "gss_OID_desc_struct")))) :
    PCMBodyValid prog cfg ext n "gssint_mecherrmap_map_errcode" Krb5.LibGssapiGeneric.UtilErrmap.sourceTU_fn_gssint_mecherrmap_map_errcode (gssint_mecherrmap_map_errcode_inferred_spec prog.tags b1 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, gc0⟩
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

/-- `mecherrmap__pairarray_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def mecherrmap__pairarray_destroy_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiGeneric.UtilErrmap.sourceTU_fn_mecherrmap__pairarray_destroy.params.map (·.ty)
  retTy := Krb5.LibGssapiGeneric.UtilErrmap.sourceTU_fn_mecherrmap__pairarray_destroy.retTy
  ghost := BlockId × Nat × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 8) (.ptr (.structTy "mecherrmap__pair")) g.2.2.1 ∗
    P0 g.2.2.2 [g.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibGssapiGeneric.UtilErrmap.sourceTU_fn_mecherrmap__pairarray_destroy.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.structTy "mecherrmap__pair"))

theorem mecherrmap__pairarray_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "mecherrmap__pairarray_destroy" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "mecherrmap__pairarray__header") "elts" = some (8, (.ptr (.structTy "mecherrmap__pair")))) :
    PCMBodyValid prog cfg ext n "mecherrmap__pairarray_destroy" Krb5.LibGssapiGeneric.UtilErrmap.sourceTU_fn_mecherrmap__pairarray_destroy (mecherrmap__pairarray_destroy_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `mecherrmap__pairarray_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `calloc`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def mecherrmap__pairarray_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiGeneric.UtilErrmap.sourceTU_fn_mecherrmap__pairarray_init.params.map (·.ty)
  retTy := Krb5.LibGssapiGeneric.UtilErrmap.sourceTU_fn_mecherrmap__pairarray_init.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.structTy "mecherrmap__pair")) ∗
    P0 g.2.2 [ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 10).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 10).toNat : Int)),  Val.int IntKind.u64 (BitVec.ofNat 64 (sizeofTy tags (CTy.structTy "mecherrmap__pair")))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibGssapiGeneric.UtilErrmap.sourceTU_fn_mecherrmap__pairarray_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.structTy "mecherrmap__pair"))

theorem mecherrmap__pairarray_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "mecherrmap__pairarray_init" ++ prog.globalEnv).lookup "calloc" = none)
    (hce0 : enumConst? prog.tags "calloc" = none)
    (hcp0 : prog.fnProtos "calloc" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "calloc" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "mecherrmap__pairarray__header") "elts" = some (8, (.ptr (.structTy "mecherrmap__pair"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "mecherrmap__pairarray__header") "allocated" = some (0, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "mecherrmap__pairarray_init" Krb5.LibGssapiGeneric.UtilErrmap.sourceTU_fn_mecherrmap__pairarray_init (mecherrmap__pairarray_init_inferred_spec prog.tags P0) := by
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

/-- `mecherrmap_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `mecherrmap__pairarray_destroy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def mecherrmap_destroy_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiGeneric.UtilErrmap.sourceTU_fn_mecherrmap_destroy.params.map (·.ty)
  retTy := Krb5.LibGssapiGeneric.UtilErrmap.sourceTU_fn_mecherrmap_destroy.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1   (Int64.ofInt    (↑(g.2.1 +       memberBit 0         (if           (CTy.typedef "mecherrmap__pairarray"               (CTy.structTy "mecherrmap__pairarray__header")).bitWidth?.isSome =            true then          max 1           (alignofTy tags            (CTy.typedef "mecherrmap__pairarray" (CTy.structTy "mecherrmap__pairarray__header")))         else          sizeofTy tags           (CTy.typedef "mecherrmap__pairarray" (CTy.structTy "mecherrmap__pairarray__header")))         (max 1          (alignofTy tags           (CTy.typedef "mecherrmap__pairarray" (CTy.structTy "mecherrmap__pairarray__header"))))         (CTy.typedef "mecherrmap__pairarray" (CTy.structTy "mecherrmap__pairarray__header")).bitWidth? /        8) :     Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiGeneric.UtilErrmap.sourceTU_fn_mecherrmap_destroy.retTy rv⌝

theorem mecherrmap_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "mecherrmap_destroy" ++ prog.globalEnv).lookup "mecherrmap__pairarray_destroy" = none)
    (hce0 : enumConst? prog.tags "mecherrmap__pairarray_destroy" = none)
    (hcp0 : prog.fnProtos "mecherrmap__pairarray_destroy" = some ((PCMFnSpec.handed [(.ptr (.typedef "mecherrmap__pairarray" (.structTy "mecherrmap__pairarray__header")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "mecherrmap__pairarray" (.structTy "mecherrmap__pairarray__header")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "mecherrmap__pairarray" (.structTy "mecherrmap__pairarray__header")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "mecherrmap__pairarray_destroy" (PCMFnSpec.handed [(.ptr (.typedef "mecherrmap__pairarray" (.structTy "mecherrmap__pairarray__header")))] false .void P0)) :
    PCMBodyValid prog cfg ext n "mecherrmap_destroy" Krb5.LibGssapiGeneric.UtilErrmap.sourceTU_fn_mecherrmap_destroy (mecherrmap_destroy_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred2.LibGssapiGenericUtilErrmap
