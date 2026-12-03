import Krb5.Code.src.lib.rpc.«get_myaddress.c»
import Krb5.Proof.Inferred.LibApputilsNetServer
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/rpc/get_myaddress.c`: bodies that call functions

`gssrpc_get_myaddress`.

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

namespace Krb5.Proof.Inferred2.LibRpcGetMyaddress

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gssrpc_get_myaddress`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `__bswap_16`, `__bswap_32`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
No specification is known here for `memset`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def gssrpc_get_myaddress_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.GetMyaddress.sourceTU_fn_gssrpc_get_myaddress.params.map (·.ty)
  retTy := Krb5.LibRpc.GetMyaddress.sourceTU_fn_gssrpc_get_myaddress.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "sa_family_t" (.int .u16)) ∗
    PointsToAny tags g.1 (g.2.1 + 2) (.typedef "in_port_t" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.typedef "in_addr_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0),  Val.int IntKind.u64 (BitVec.ofNat 64 (sizeofTy tags (CTy.structTy "sockaddr_in")))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibRpc.GetMyaddress.sourceTU_fn_gssrpc_get_myaddress.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "sa_family_t" (.int .u16)) ∗
    PointsToAny tags g.1 (g.2.1 + 2) (.typedef "in_port_t" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.typedef "in_addr_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))

theorem gssrpc_get_myaddress_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssrpc_get_myaddress" ++ prog.globalEnv).lookup "memset" = none)
    (hce0 : enumConst? prog.tags "memset" = none)
    (hcp0 : prog.fnProtos "memset" = some ((PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memset" (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0))
    (hcl1 : (prog.fnStatics "gssrpc_get_myaddress" ++ prog.globalEnv).lookup "__bswap_16" = none)
    (hce1 : enumConst? prog.tags "__bswap_16" = none)
    (hcp1 : prog.fnProtos "__bswap_16" = some ((Krb5.Proof.Inferred.LibApputilsNetServer.__bswap_16_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.LibApputilsNetServer.__bswap_16_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.LibApputilsNetServer.__bswap_16_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "__bswap_16" (Krb5.Proof.Inferred.LibApputilsNetServer.__bswap_16_inferred_spec prog.tags))
    (hcl2 : (prog.fnStatics "gssrpc_get_myaddress" ++ prog.globalEnv).lookup "__bswap_32" = none)
    (hce2 : enumConst? prog.tags "__bswap_32" = none)
    (hcp2 : prog.fnProtos "__bswap_32" = some ((Krb5.Proof.Inferred.LibApputilsNetServer.__bswap_32_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.LibApputilsNetServer.__bswap_32_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.LibApputilsNetServer.__bswap_32_inferred_spec prog.tags).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "__bswap_32" (Krb5.Proof.Inferred.LibApputilsNetServer.__bswap_32_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "sockaddr_in") "sin_family" = some (0, (.typedef "sa_family_t" (.int .u16))))
    (hfl1 : fieldLayout? prog.tags (.structTy "sockaddr_in") "sin_port" = some (2, (.typedef "in_port_t" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "sockaddr_in") "sin_addr" = some (4, (.structTy "in_addr")))
    (hfl3 : fieldLayout? prog.tags (.structTy "in_addr") "s_addr" = some (0, (.typedef "in_addr_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))) :
    PCMBodyValid prog cfg ext n "gssrpc_get_myaddress" Krb5.LibRpc.GetMyaddress.sourceTU_fn_gssrpc_get_myaddress (gssrpc_get_myaddress_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred2.LibRpcGetMyaddress
