import Krb5.Code.src.lib.rpc.«xdr_stdio.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/rpc/xdr_stdio.c`: bodies proved under an inferred footprint

`gssrpc_xdrstdio_create`, `xdrstdio_inline`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibRpcXdrStdio

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gssrpc_xdrstdio_create`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def gssrpc_xdrstdio_create_inferred_spec (tags : TypeEnv) (_b3 : BlockId) : PCMFnSpec where
  paramTys := Krb5.LibRpc.XdrStdio.sourceTU_fn_gssrpc_xdrstdio_create.params.map (·.ty)
  retTy := Krb5.LibRpc.XdrStdio.sourceTU_fn_gssrpc_xdrstdio_create.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2] ∧ g.2.1 + 40 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.enumTy "xdr_op" true) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.structTy "xdr_ops")) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.ptr .void) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8)))) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibRpc.XdrStdio.sourceTU_fn_gssrpc_xdrstdio_create.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.enumTy "xdr_op" true) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.structTy "xdr_ops")) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.ptr .void) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8)))) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.int .i32)

theorem gssrpc_xdrstdio_create_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b3 : BlockId}
    (hfl0 : fieldLayout? prog.tags (.structTy "XDR") "x_op" = some (0, (.enumTy "xdr_op" true)))
    (hfl1 : fieldLayout? prog.tags (.structTy "XDR") "x_ops" = some (8, (.ptr (.structTy "xdr_ops"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "XDR") "x_private" = some (24, (.ptr .void)))
    (hfl3 : fieldLayout? prog.tags (.structTy "XDR") "x_handy" = some (40, (.int .i32)))
    (hfl4 : fieldLayout? prog.tags (.structTy "XDR") "x_base" = some (32, (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8))))))
    (hgv3 : (prog.fnStatics "gssrpc_xdrstdio_create" ++ prog.globalEnv).lookup "xdrstdio_ops" = some (b3, (.structTy "xdr_ops"))) :
    PCMBodyValid prog cfg ext n "gssrpc_xdrstdio_create" Krb5.LibRpc.XdrStdio.sourceTU_fn_gssrpc_xdrstdio_create (gssrpc_xdrstdio_create_inferred_spec prog.tags b3) := by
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

/-- `xdrstdio_inline`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdrstdio_inline_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_inline.params.map (·.ty)
  retTy := Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_inline.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_inline.retTy rv⌝

theorem xdrstdio_inline_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "xdrstdio_inline" Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_inline (xdrstdio_inline_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred.LibRpcXdrStdio
