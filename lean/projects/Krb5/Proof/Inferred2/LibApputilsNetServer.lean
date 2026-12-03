import Krb5.Code.src.lib.apputils.«net-server.c»
import Krb5.Proof.Inferred.LibApputilsNetServer
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/apputils/net-server.c`: bodies that call functions

`alloc_data`, `fini_sockact_list`, `k5_htonll`, `k5_mutex_init`, `k5_ntohll`, `k5alloc`,
`k5calloc`, `k5memcpy`, `k5memmove`, `loop_add_tcp_address`, `loop_add_udp_address`,
`loop_add_unix_socket`, `loop_init`, `setkeepalive`, `ts_within`, `zapfree`, `zapfreedata`.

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

namespace Krb5.Proof.Inferred2.LibApputilsNetServer

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `alloc_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `calloc`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def alloc_data_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_alloc_data.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_alloc_data.retTy
  ghost := BlockId × Nat × BitVec 32 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "krb5_magic" (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.int .u32) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.int .i8)) ∗
    P0 g.2.2.2.1 [ofIntCast IntKind.u64 (if IntKind.u32.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))] ∗
    P0 g.2.2.2.2 [ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_alloc_data.retTy rv⌝

theorem alloc_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "alloc_data" ++ prog.globalEnv).lookup "calloc" = none)
    (hce0 : enumConst? prog.tags "calloc" = none)
    (hcp0 : prog.fnProtos "calloc" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "calloc" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_data") "magic" = some (0, (.typedef "krb5_magic" (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_data") "length" = some (4, (.int .u32))) :
    PCMBodyValid prog cfg ext n "alloc_data" Krb5.LibApputils.NetServer.sourceTU_fn_alloc_data (alloc_data_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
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

/-- `fini_sockact_list`: footprint inferred by `pcm_infer_fn`.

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
def fini_sockact_list_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_fini_sockact_list.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_fini_sockact_list.retTy
  ghost := BlockId × Nat × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsToRW tags g.1 (g.2.1 + 8) (.ptr (.structTy "sockact_fd")) g.2.2.1 ∗
    P0 g.2.2.2 [g.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_fini_sockact_list.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.structTy "sockact_fd"))

theorem fini_sockact_list_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "fini_sockact_list" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "sockact_list") "fds" = some (8, (.ptr (.structTy "sockact_fd"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "sockact_list") "nsockets" = some (0, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "fini_sockact_list" Krb5.LibApputils.NetServer.sourceTU_fn_fini_sockact_list (fini_sockact_list_inferred_spec prog.tags P0) := by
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

/-- `k5_htonll`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `__bswap_64`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_htonll_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_k5_htonll.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_k5_htonll.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_k5_htonll.retTy rv⌝

theorem k5_htonll_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "k5_htonll" ++ prog.globalEnv).lookup "__bswap_64" = none)
    (hce0 : enumConst? prog.tags "__bswap_64" = none)
    (hcp0 : prog.fnProtos "__bswap_64" = some ((Krb5.Proof.Inferred.LibApputilsNetServer.__bswap_64_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.LibApputilsNetServer.__bswap_64_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.LibApputilsNetServer.__bswap_64_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "__bswap_64" (Krb5.Proof.Inferred.LibApputilsNetServer.__bswap_64_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "k5_htonll" Krb5.LibApputils.NetServer.sourceTU_fn_k5_htonll (k5_htonll_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_mutex_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_os_mutex_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_mutex_init_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_k5_mutex_init.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_k5_mutex_init.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_k5_mutex_init.retTy rv⌝

theorem k5_mutex_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_mutex_init" ++ prog.globalEnv).lookup "k5_os_mutex_init" = none)
    (hce0 : enumConst? prog.tags "k5_os_mutex_init" = none)
    (hcp0 : prog.fnProtos "k5_os_mutex_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_os_mutex_init" (PCMFnSpec.handed [(.ptr (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "k5_mutex_init" Krb5.LibApputils.NetServer.sourceTU_fn_k5_mutex_init (k5_mutex_init_inferred_spec prog.tags P0) := by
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

/-- `k5_ntohll`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_htonll`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_ntohll_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_k5_ntohll.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_k5_ntohll.retTy
  ghost := BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u64 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_k5_ntohll.retTy rv⌝

theorem k5_ntohll_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_ntohll" ++ prog.globalEnv).lookup "k5_htonll" = none)
    (hce0 : enumConst? prog.tags "k5_htonll" = none)
    (hcp0 : prog.fnProtos "k5_htonll" = some ((PCMFnSpec.handed [(.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).retTy, (PCMFnSpec.handed [(.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).paramTys, (PCMFnSpec.handed [(.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_htonll" (PCMFnSpec.handed [(.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0)) :
    PCMBodyValid prog cfg ext n "k5_ntohll" Krb5.LibApputils.NetServer.sourceTU_fn_k5_ntohll (k5_ntohll_inferred_spec prog.tags P0) := by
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

/-- `k5alloc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5calloc`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5alloc_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_k5alloc.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_k5alloc.retTy
  ghost := BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  Val.int IntKind.u64 g.1, Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_k5alloc.retTy rv⌝

theorem k5alloc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5alloc" ++ prog.globalEnv).lookup "k5calloc" = none)
    (hce0 : enumConst? prog.tags "k5calloc" = none)
    (hcp0 : prog.fnProtos "k5calloc" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5calloc" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "k5alloc" Krb5.LibApputils.NetServer.sourceTU_fn_k5alloc (k5alloc_inferred_spec prog.tags P0) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5calloc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `calloc`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5calloc_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_k5calloc.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_k5calloc.retTy
  ghost := BitVec 64 × BitVec 64 × BlockId × Nat × G0 × G0 × G0 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2.1, .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) ∗
    P0 g.2.2.2.2.1 [Val.int IntKind.u64 g.1, Val.int IntKind.u64 g.2.1] ∗
    P0 g.2.2.2.2.2.1 [Val.int IntKind.u64 g.1,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))] ∗
    P0 g.2.2.2.2.2.2.1 [ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  Val.int IntKind.u64 g.2.1] ∗
    P0 g.2.2.2.2.2.2.2 [ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_k5calloc.retTy rv⌝

theorem k5calloc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5calloc" ++ prog.globalEnv).lookup "calloc" = none)
    (hce0 : enumConst? prog.tags "calloc" = none)
    (hcp0 : prog.fnProtos "calloc" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "calloc" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "k5calloc" Krb5.LibApputils.NetServer.sourceTU_fn_k5calloc (k5calloc_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, _x1, b2, o2, gc0, gc1, gc2, gc3⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha2
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5memcpy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memcpy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5memcpy_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_k5memcpy.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_k5memcpy.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_k5memcpy.retTy rv⌝

theorem k5memcpy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5memcpy" ++ prog.globalEnv).lookup "memcpy" = none)
    (hce0 : enumConst? prog.tags "memcpy" = none)
    (hcp0 : prog.fnProtos "memcpy" = some ((PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memcpy" (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "k5memcpy" Krb5.LibApputils.NetServer.sourceTU_fn_k5memcpy (k5memcpy_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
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

/-- `k5memmove`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memmove`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5memmove_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_k5memmove.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_k5memmove.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_k5memmove.retTy rv⌝

theorem k5memmove_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5memmove" ++ prog.globalEnv).lookup "memmove" = none)
    (hce0 : enumConst? prog.tags "memmove" = none)
    (hcp0 : prog.fnProtos "memmove" = some ((PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memmove" (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "k5memmove" Krb5.LibApputils.NetServer.sourceTU_fn_k5memmove (k5memmove_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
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

/-- `loop_add_tcp_address`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `loop_add_addresses`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def loop_add_tcp_address_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_loop_add_tcp_address.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_loop_add_tcp_address.retTy
  ghost := BitVec 32 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int)), Val.int IntKind.i32 g.1,  ofIntCast (if true = true then IntKind.u32 else IntKind.i32)   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int)),  Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_loop_add_tcp_address.retTy rv⌝

theorem loop_add_tcp_address_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "loop_add_tcp_address" ++ prog.globalEnv).lookup "loop_add_addresses" = none)
    (hce0 : enumConst? prog.tags "loop_add_addresses" = none)
    (hcp0 : prog.fnProtos "loop_add_addresses" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32), (.enumTy "bind_type" true), (.ptr (.structTy "rpc_svc_data"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32), (.enumTy "bind_type" true), (.ptr (.structTy "rpc_svc_data"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32), (.enumTy "bind_type" true), (.ptr (.structTy "rpc_svc_data"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "loop_add_addresses" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32), (.enumTy "bind_type" true), (.ptr (.structTy "rpc_svc_data"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hen0 : enumConst? prog.tags "TCP" = some 1)
    (hgl0 : (prog.fnStatics "loop_add_tcp_address" ++ prog.globalEnv).lookup "TCP" = none) :
    PCMBodyValid prog cfg ext n "loop_add_tcp_address" Krb5.LibApputils.NetServer.sourceTU_fn_loop_add_tcp_address (loop_add_tcp_address_inferred_spec prog.tags P0) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `loop_add_udp_address`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `loop_add_addresses`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def loop_add_udp_address_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_loop_add_udp_address.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_loop_add_udp_address.retTy
  ghost := BitVec 32 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int)), Val.int IntKind.i32 g.1,  ofIntCast (if true = true then IntKind.u32 else IntKind.i32)   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_loop_add_udp_address.retTy rv⌝

theorem loop_add_udp_address_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "loop_add_udp_address" ++ prog.globalEnv).lookup "loop_add_addresses" = none)
    (hce0 : enumConst? prog.tags "loop_add_addresses" = none)
    (hcp0 : prog.fnProtos "loop_add_addresses" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32), (.enumTy "bind_type" true), (.ptr (.structTy "rpc_svc_data"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32), (.enumTy "bind_type" true), (.ptr (.structTy "rpc_svc_data"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32), (.enumTy "bind_type" true), (.ptr (.structTy "rpc_svc_data"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "loop_add_addresses" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32), (.enumTy "bind_type" true), (.ptr (.structTy "rpc_svc_data"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hen0 : enumConst? prog.tags "UDP" = some 0)
    (hgl0 : (prog.fnStatics "loop_add_udp_address" ++ prog.globalEnv).lookup "UDP" = none) :
    PCMBodyValid prog cfg ext n "loop_add_udp_address" Krb5.LibApputils.NetServer.sourceTU_fn_loop_add_udp_address (loop_add_udp_address_inferred_spec prog.tags P0) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `loop_add_unix_socket`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `loop_add_addresses`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def loop_add_unix_socket_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_loop_add_unix_socket.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_loop_add_unix_socket.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0),  ofIntCast (if true = true then IntKind.u32 else IntKind.i32)   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int)),  Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_loop_add_unix_socket.retTy rv⌝

theorem loop_add_unix_socket_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "loop_add_unix_socket" ++ prog.globalEnv).lookup "loop_add_addresses" = none)
    (hce0 : enumConst? prog.tags "loop_add_addresses" = none)
    (hcp0 : prog.fnProtos "loop_add_addresses" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32), (.enumTy "bind_type" true), (.ptr (.structTy "rpc_svc_data"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32), (.enumTy "bind_type" true), (.ptr (.structTy "rpc_svc_data"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32), (.enumTy "bind_type" true), (.ptr (.structTy "rpc_svc_data"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "loop_add_addresses" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32), (.enumTy "bind_type" true), (.ptr (.structTy "rpc_svc_data"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hen0 : enumConst? prog.tags "UNX" = some 3)
    (hgl0 : (prog.fnStatics "loop_add_unix_socket" ++ prog.globalEnv).lookup "UNX" = none) :
    PCMBodyValid prog cfg ext n "loop_add_unix_socket" Krb5.LibApputils.NetServer.sourceTU_fn_loop_add_unix_socket (loop_add_unix_socket_inferred_spec prog.tags P0) := by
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

/-- `loop_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `verto_default`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def loop_init_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_loop_init.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_loop_init.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    P0 g.2 [Val.null,  Val.int IntKind.u32   (BitVec.ofInt IntKind.u32.bits     (if IntKind.u32.signed = true then      (BitVec.ofInt IntKind.u32.bits         (if IntKind.u32.signed = true then          (BitVec.ofInt IntKind.u32.bits             (if IntKind.u32.signed = true then BitVec.toInt g.1 else (↑(BitVec.toNat g.1) : Int)) |||            BitVec.ofInt IntKind.u32.bits             (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt             else (↑(BitVec.ofInt 32 1).toNat : Int))).toInt         else          (↑(BitVec.ofInt IntKind.u32.bits               (if IntKind.u32.signed = true then BitVec.toInt g.1 else (↑(BitVec.toNat g.1) : Int)) |||              BitVec.ofInt IntKind.u32.bits               (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt               else (↑(BitVec.ofInt 32 1).toNat : Int))).toNat :           Int)) |||        BitVec.ofInt IntKind.u32.bits         (if IntKind.i32.signed = true then (BitVec.ofInt 32 8).toInt         else (↑(BitVec.ofInt 32 8).toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.u32.bits           (if IntKind.u32.signed = true then            (BitVec.ofInt IntKind.u32.bits               (if IntKind.u32.signed = true then BitVec.toInt g.1 else (↑(BitVec.toNat g.1) : Int)) |||              BitVec.ofInt IntKind.u32.bits               (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt               else (↑(BitVec.ofInt 32 1).toNat : Int))).toInt           else            (↑(BitVec.ofInt IntKind.u32.bits                 (if IntKind.u32.signed = true then BitVec.toInt g.1 else (↑(BitVec.toNat g.1) : Int)) |||                BitVec.ofInt IntKind.u32.bits                 (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt                 else (↑(BitVec.ofInt 32 1).toNat : Int))).toNat :             Int)) |||          BitVec.ofInt IntKind.u32.bits           (if IntKind.i32.signed = true then (BitVec.ofInt 32 8).toInt           else (↑(BitVec.ofInt 32 8).toNat : Int))).toNat :       Int)) |||    BitVec.ofInt IntKind.u32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_loop_init.retTy rv⌝

theorem loop_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "loop_init" ++ prog.globalEnv).lookup "verto_default" = none)
    (hce0 : enumConst? prog.tags "verto_default" = none)
    (hcp0 : prog.fnProtos "verto_default" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "verto_ev_type" (.int .u32))] false (.ptr (.typedef "verto_ctx" (.structTy "verto_ctx"))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "verto_ev_type" (.int .u32))] false (.ptr (.typedef "verto_ctx" (.structTy "verto_ctx"))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "verto_ev_type" (.int .u32))] false (.ptr (.typedef "verto_ctx" (.structTy "verto_ctx"))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "verto_default" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "verto_ev_type" (.int .u32))] false (.ptr (.typedef "verto_ctx" (.structTy "verto_ctx"))) P0))
    (hen0 : enumConst? prog.tags "VERTO_EV_TYPE_IO" = some 1)
    (hgl0 : (prog.fnStatics "loop_init" ++ prog.globalEnv).lookup "VERTO_EV_TYPE_IO" = none)
    (hen1 : enumConst? prog.tags "VERTO_EV_TYPE_SIGNAL" = some 8)
    (hgl1 : (prog.fnStatics "loop_init" ++ prog.globalEnv).lookup "VERTO_EV_TYPE_SIGNAL" = none)
    (hen2 : enumConst? prog.tags "VERTO_EV_TYPE_TIMEOUT" = some 2)
    (hgl2 : (prog.fnStatics "loop_init" ++ prog.globalEnv).lookup "VERTO_EV_TYPE_TIMEOUT" = none) :
    PCMBodyValid prog cfg ext n "loop_init" Krb5.LibApputils.NetServer.sourceTU_fn_loop_init (loop_init_inferred_spec prog.tags P0) := by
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

/-- `setkeepalive`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `setsockopt`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def setkeepalive_inferred_spec (_tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_setkeepalive.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_setkeepalive.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .i32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.i32 g.1, Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 9), Val.ptr b1 0,  ofIntCast IntKind.u32   (if IntKind.u64.signed = true then (BitVec.ofNat 64 IntKind.i32.bytes).toInt   else (↑(BitVec.ofNat 64 IntKind.i32.bytes).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_setkeepalive.retTy rv⌝

theorem setkeepalive_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "setkeepalive" ++ prog.globalEnv).lookup "setsockopt" = none)
    (hce0 : enumConst? prog.tags "setsockopt" = none)
    (hcp0 : prog.fnProtos "setsockopt" = some ((PCMFnSpec.handed [(.int .i32), (.int .i32), (.int .i32), (.ptr (.const_ .void)), (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32)))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.int .i32), (.int .i32), (.ptr (.const_ .void)), (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32)))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.int .i32), (.int .i32), (.ptr (.const_ .void)), (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32)))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "setsockopt" (PCMFnSpec.handed [(.int .i32), (.int .i32), (.int .i32), (.ptr (.const_ .void)), (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32)))] false (.int .i32) P0))
    (hgv1 : (prog.fnStatics "setkeepalive" ++ prog.globalEnv).lookup "one" = some (b1, (.const_ (.int .i32)))) :
    PCMBodyValid prog cfg ext n "setkeepalive" Krb5.LibApputils.NetServer.sourceTU_fn_setkeepalive (setkeepalive_inferred_spec prog.tags b1 P0) := by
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

/-- `ts_within`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ts_after`, `ts_incr`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ts_within_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_ts_within.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_ts_within.retTy
  ghost := BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .i32 g.2.1, .int .i32 g.2.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_ts_within.retTy rv⌝

theorem ts_within_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ts_within" ++ prog.globalEnv).lookup "ts_after" = none)
    (hce0 : enumConst? prog.tags "ts_after" = none)
    (hcp0 : prog.fnProtos "ts_after" = some ((Krb5.Proof.Inferred.LibApputilsNetServer.ts_after_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.LibApputilsNetServer.ts_after_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.LibApputilsNetServer.ts_after_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ts_after" (Krb5.Proof.Inferred.LibApputilsNetServer.ts_after_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "ts_within" ++ prog.globalEnv).lookup "ts_incr" = none)
    (hce1 : enumConst? prog.tags "ts_incr" = none)
    (hcp1 : prog.fnProtos "ts_incr" = some ((Krb5.Proof.Inferred.LibApputilsNetServer.ts_incr_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.LibApputilsNetServer.ts_incr_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.LibApputilsNetServer.ts_incr_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ts_incr" (Krb5.Proof.Inferred.LibApputilsNetServer.ts_incr_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ts_within" Krb5.LibApputils.NetServer.sourceTU_fn_ts_within (ts_within_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `zapfree`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `explicit_bzero`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def zapfree_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_zapfree.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_zapfree.retTy
  ghost := BlockId × Nat × BitVec 64 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1] ∗
    P1 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_zapfree.retTy rv⌝

theorem zapfree_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "zapfree" ++ prog.globalEnv).lookup "explicit_bzero" = none)
    (hce0 : enumConst? prog.tags "explicit_bzero" = none)
    (hcp0 : prog.fnProtos "explicit_bzero" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "explicit_bzero" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0))
    (hcl1 : (prog.fnStatics "zapfree" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1)) :
    PCMBodyValid prog cfg ext n "zapfree" Krb5.LibApputils.NetServer.sourceTU_fn_zapfree (zapfree_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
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

/-- `zapfreedata`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `zapfree`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def zapfreedata_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_zapfreedata.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_zapfreedata.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.1 [g.2.2.2.2.1, ofIntCast IntKind.u64 (if IntKind.u32.signed = true then g.2.2.2.1.toInt else (↑g.2.2.2.1.toNat : Int))] ∗
    P1 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_zapfreedata.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.1

theorem zapfreedata_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "zapfreedata" ++ prog.globalEnv).lookup "zapfree" = none)
    (hce0 : enumConst? prog.tags "zapfree" = none)
    (hcp0 : prog.fnProtos "zapfree" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "zapfree" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0))
    (hcl1 : (prog.fnStatics "zapfreedata" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_data") "length" = some (4, (.int .u32))) :
    PCMBodyValid prog cfg ext n "zapfreedata" Krb5.LibApputils.NetServer.sourceTU_fn_zapfreedata (zapfreedata_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred2.LibApputilsNetServer
