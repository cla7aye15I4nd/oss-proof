import Nghttp3.Code.lib.«nghttp3_frame.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/nghttp3_frame.c`: bodies that call functions

`nghttp3_frame_write_origin_len`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Nghttp3/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Nghttp3/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Nghttp3.Proof.Inferred2.LibFrame

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_frame_write_origin_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_put_uvarintlen`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp3_frame_write_origin_len_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Frame.frameTU_fn_nghttp3_frame_write_origin_len.params.map (·.ty)
  retTy := Nghttp3.Lib.Frame.frameTU_fn_nghttp3_frame_write_origin_len.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 64 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.int IntKind.u64 g.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.int IntKind.u64 g.2.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp3.Lib.Frame.frameTU_fn_nghttp3_frame_write_origin_len.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1)

theorem nghttp3_frame_write_origin_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_frame_write_origin_len" ++ prog.globalEnv).lookup "nghttp3_put_uvarintlen" = none)
    (hce0 : enumConst? prog.tags "nghttp3_put_uvarintlen" = none)
    (hcp0 : prog.fnProtos "nghttp3_put_uvarintlen" = some ((PCMFnSpec.handed [(.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_put_uvarintlen" (PCMFnSpec.handed [(.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.typedef "size_t" (.int .u64)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_frame_origin") "origin_list" = some (8, (.typedef "nghttp3_vec" (.structTy "nghttp3_vec"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_vec") "len" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp3_frame_origin") "type" = some (0, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "nghttp3_frame_write_origin_len" Nghttp3.Lib.Frame.frameTU_fn_nghttp3_frame_write_origin_len (nghttp3_frame_write_origin_len_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v2, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Nghttp3.Proof.Inferred2.LibFrame
