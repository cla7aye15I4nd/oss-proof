import Krb5.Code.src.lib.rpc.«pmap_prot.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/rpc/pmap_prot.c`: bodies that call functions

`gssrpc_xdr_pmap`.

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

namespace Krb5.Proof.Inferred2.LibRpcPmapProt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gssrpc_xdr_pmap`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_u_int32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gssrpc_xdr_pmap_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.PmapProt.sourceTU_fn_gssrpc_xdr_pmap.params.map (·.ty)
  retTy := Krb5.LibRpc.PmapProt.sourceTU_fn_gssrpc_xdr_pmap.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G0 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P0 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 4) : Int))] ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))] ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 12) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.PmapProt.sourceTU_fn_gssrpc_xdr_pmap.retTy rv⌝

theorem gssrpc_xdr_pmap_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssrpc_xdr_pmap" ++ prog.globalEnv).lookup "gssrpc_xdr_u_int32" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_u_int32" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_u_int32" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_u_int32" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "pmap") "pm_prog" = some (0, (.typedef "rpcprog_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "pmap") "pm_vers" = some (4, (.typedef "rpcvers_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "pmap") "pm_prot" = some (8, (.typedef "rpcprot_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "pmap") "pm_port" = some (12, (.typedef "rpcport_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))) :
    PCMBodyValid prog cfg ext n "gssrpc_xdr_pmap" Krb5.LibRpc.PmapProt.sourceTU_fn_gssrpc_xdr_pmap (gssrpc_xdr_pmap_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1, gc2, gc3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Krb5.Proof.Inferred2.LibRpcPmapProt
