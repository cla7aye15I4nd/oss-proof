import Nghttp2.Code.lib.«nghttp2_pq.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/nghttp2_pq.c`: bodies that call functions

`nghttp2_pq_free`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Nghttp2/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Nghttp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Nghttp2.Proof.Inferred2.LibPq

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_pq_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_mem_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_pq_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Pq.pqTU_fn_nghttp2_pq_free.params.map (·.ty)
  retTy := Nghttp2.Lib.Pq.pqTU_fn_nghttp2_pq_free.retTy
  ghost := BlockId × Nat × Frac × Val × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.ptr (.ptr (.typedef "nghttp2_pq_entry" (.anonStruct [("index", (.typedef "size_t" (.int .u64)))])))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))) g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2 [g.2.2.2.2.1, g.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Pq.pqTU_fn_nghttp2_pq_free.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.ptr (.typedef "nghttp2_pq_entry" (.anonStruct [("index", (.typedef "size_t" (.int .u64)))])))) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))) g.2.2.2.2.1

theorem nghttp2_pq_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_pq_free" ++ prog.globalEnv).lookup "nghttp2_mem_free" = none)
    (hce0 : enumConst? prog.tags "nghttp2_mem_free" = none)
    (hcp0 : prog.fnProtos "nghttp2_mem_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_mem_free" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("q", (.ptr (.ptr (.typedef "nghttp2_pq_entry" (.anonStruct [("index", (.typedef "size_t" (.int .u64)))]))))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("length", (.typedef "size_t" (.int .u64))), ("capacity", (.typedef "size_t" (.int .u64))), ("less", (.typedef "nghttp2_less" (.fnPtr (.int .i32) [(.ptr (.const_ .void)), (.ptr (.const_ .void))] false)))]) "mem" = some (8, (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("q", (.ptr (.ptr (.typedef "nghttp2_pq_entry" (.anonStruct [("index", (.typedef "size_t" (.int .u64)))]))))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("length", (.typedef "size_t" (.int .u64))), ("capacity", (.typedef "size_t" (.int .u64))), ("less", (.typedef "nghttp2_less" (.fnPtr (.int .i32) [(.ptr (.const_ .void)), (.ptr (.const_ .void))] false)))]) "q" = some (0, (.ptr (.ptr (.typedef "nghttp2_pq_entry" (.anonStruct [("index", (.typedef "size_t" (.int .u64)))])))))) :
    PCMBodyValid prog cfg ext n "nghttp2_pq_free" Nghttp2.Lib.Pq.pqTU_fn_nghttp2_pq_free (nghttp2_pq_free_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Nghttp2.Proof.Inferred2.LibPq
