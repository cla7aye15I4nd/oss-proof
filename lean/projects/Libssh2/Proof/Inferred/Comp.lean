import Libssh2.Code.src.«comp.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/comp.c`: bodies proved under an inferred footprint

`comp_method_none_comp`, `comp_method_none_decomp`, `ssh2_comp_methods`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libssh2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libssh2.Proof.Inferred.Comp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `comp_method_none_comp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def comp_method_none_comp_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libssh2.Comp.sourceTU_fn_comp_method_none_comp.params.map (·.ty)
  retTy := Libssh2.Comp.sourceTU_fn_comp_method_none_comp.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Comp.sourceTU_fn_comp_method_none_comp.retTy rv⌝

theorem comp_method_none_comp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "comp_method_none_comp" Libssh2.Comp.sourceTU_fn_comp_method_none_comp (comp_method_none_comp_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, b5, o5⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha5
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `comp_method_none_decomp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def comp_method_none_decomp_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libssh2.Comp.sourceTU_fn_comp_method_none_decomp.params.map (·.ty)
  retTy := Libssh2.Comp.sourceTU_fn_comp_method_none_decomp.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Comp.sourceTU_fn_comp_method_none_decomp.retTy rv⌝

theorem comp_method_none_decomp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "comp_method_none_decomp" Libssh2.Comp.sourceTU_fn_comp_method_none_decomp (comp_method_none_decomp_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3, b4, o4, _x5, b6, o6⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha4
  subst _ha6
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssh2_comp_methods`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def ssh2_comp_methods_inferred_spec (tags : TypeEnv) (_b1 : BlockId) (_b2 : BlockId) : PCMFnSpec where
  paramTys := Libssh2.Comp.sourceTU_fn_ssh2_comp_methods.params.map (·.ty)
  retTy := Libssh2.Comp.sourceTU_fn_ssh2_comp_methods.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 136 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 136) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Comp.sourceTU_fn_ssh2_comp_methods.retTy rv⌝

theorem ssh2_comp_methods_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId}
    (hfl0 : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "flag" = some (132, (.structTy "flags")))
    (hfl1 : fieldLayout? prog.tags (.structTy "flags") "compress" = some (4, (.int .i32)))
    (hgv1 : (prog.fnStatics "ssh2_comp_methods" ++ prog.globalEnv).lookup "comp_methods" = some (b1, (.array (.ptr (.const_ (.structTy "comp_method"))) (some 2))))
    (hgv2 : (prog.fnStatics "ssh2_comp_methods" ++ prog.globalEnv).lookup "comp_methods_none" = some (b2, (.array (.ptr (.const_ (.structTy "comp_method"))) (some 2)))) :
    PCMBodyValid prog cfg ext n "ssh2_comp_methods" Libssh2.Comp.sourceTU_fn_ssh2_comp_methods (ssh2_comp_methods_inferred_spec prog.tags b1 b2) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Libssh2.Proof.Inferred.Comp
