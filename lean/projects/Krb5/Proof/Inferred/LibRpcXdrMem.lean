import Krb5.Code.src.lib.rpc.«xdr_mem.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/rpc/xdr_mem.c`: bodies proved under an inferred footprint

`gssrpc_xdrmem_create`, `xdrmem_destroy`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibRpcXdrMem

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gssrpc_xdrmem_create`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def gssrpc_xdrmem_create_inferred_spec (tags : TypeEnv) (_b4 : BlockId) : PCMFnSpec where
  paramTys := Krb5.LibRpc.XdrMem.sourceTU_fn_gssrpc_xdrmem_create.params.map (·.ty)
  retTy := Krb5.LibRpc.XdrMem.sourceTU_fn_gssrpc_xdrmem_create.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1, .int .u32 g.2.2.2.2.2] ∧ g.2.1 + 40 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.enumTy "xdr_op" true) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.structTy "xdr_ops")) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.ptr .void) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8)))) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibRpc.XdrMem.sourceTU_fn_gssrpc_xdrmem_create.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.enumTy "xdr_op" true) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.structTy "xdr_ops")) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.ptr .void) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8)))) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.int .i32)

theorem gssrpc_xdrmem_create_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b4 : BlockId}
    (hfl0 : fieldLayout? prog.tags (.structTy "XDR") "x_op" = some (0, (.enumTy "xdr_op" true)))
    (hfl1 : fieldLayout? prog.tags (.structTy "XDR") "x_ops" = some (8, (.ptr (.structTy "xdr_ops"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "XDR") "x_private" = some (24, (.ptr .void)))
    (hfl3 : fieldLayout? prog.tags (.structTy "XDR") "x_base" = some (32, (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8))))))
    (hfl4 : fieldLayout? prog.tags (.structTy "XDR") "x_handy" = some (40, (.int .i32)))
    (hgv4 : (prog.fnStatics "gssrpc_xdrmem_create" ++ prog.globalEnv).lookup "xdrmem_ops" = some (b4, (.structTy "xdr_ops"))) :
    PCMBodyValid prog cfg ext n "gssrpc_xdrmem_create" Krb5.LibRpc.XdrMem.sourceTU_fn_gssrpc_xdrmem_create (gssrpc_xdrmem_create_inferred_spec prog.tags b4) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdrmem_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdrmem_destroy_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibRpc.XdrMem.sourceTU_fn_xdrmem_destroy.params.map (·.ty)
  retTy := Krb5.LibRpc.XdrMem.sourceTU_fn_xdrmem_destroy.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.XdrMem.sourceTU_fn_xdrmem_destroy.retTy rv⌝

theorem xdrmem_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "xdrmem_destroy" Krb5.LibRpc.XdrMem.sourceTU_fn_xdrmem_destroy (xdrmem_destroy_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred.LibRpcXdrMem
