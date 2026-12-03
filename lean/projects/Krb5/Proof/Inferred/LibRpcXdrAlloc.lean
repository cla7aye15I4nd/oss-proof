import Krb5.Code.src.lib.rpc.«xdr_alloc.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/rpc/xdr_alloc.c`: bodies proved under an inferred footprint

`xdralloc_inline`, `xdralloc_notsup_getbytes`, `xdralloc_notsup_getlong`,
`xdralloc_notsup_setpos`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibRpcXdrAlloc

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdralloc_inline`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdralloc_inline_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_inline.params.map (·.ty)
  retTy := Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_inline.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_inline.retTy rv⌝

theorem xdralloc_inline_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "xdralloc_inline" Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_inline (xdralloc_inline_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdralloc_notsup_getbytes`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdralloc_notsup_getbytes_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_notsup_getbytes.params.map (·.ty)
  retTy := Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_notsup_getbytes.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_notsup_getbytes.retTy rv⌝

theorem xdralloc_notsup_getbytes_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "xdralloc_notsup_getbytes" Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_notsup_getbytes (xdralloc_notsup_getbytes_inferred_spec prog.tags) := by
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

/-- `xdralloc_notsup_getlong`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdralloc_notsup_getlong_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_notsup_getlong.params.map (·.ty)
  retTy := Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_notsup_getlong.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_notsup_getlong.retTy rv⌝

theorem xdralloc_notsup_getlong_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "xdralloc_notsup_getlong" Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_notsup_getlong (xdralloc_notsup_getlong_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdralloc_notsup_setpos`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdralloc_notsup_setpos_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_notsup_setpos.params.map (·.ty)
  retTy := Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_notsup_setpos.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_notsup_setpos.retTy rv⌝

theorem xdralloc_notsup_setpos_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "xdralloc_notsup_setpos" Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_notsup_setpos (xdralloc_notsup_setpos_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred.LibRpcXdrAlloc
