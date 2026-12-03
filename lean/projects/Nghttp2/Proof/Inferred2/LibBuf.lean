import Nghttp2.Code.lib.«nghttp2_buf.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/nghttp2_buf.c`: bodies that call functions

`buf_chain_del`, `nghttp2_buf_free`, `nghttp2_buf_init2`, `nghttp2_bufs_addb_hold`,
`nghttp2_bufs_advance`, `nghttp2_bufs_init`, `nghttp2_bufs_init2`, `nghttp2_bufs_orb_hold`.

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

namespace Nghttp2.Proof.Inferred2.LibBuf

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `buf_chain_del`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_buf_free`, `nghttp2_mem_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def buf_chain_del_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Buf.bufTU_fn_buf_chain_del.params.map (·.ty)
  retTy := Nghttp2.Lib.Buf.bufTU_fn_buf_chain_del.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 8) : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Buf.bufTU_fn_buf_chain_del.retTy rv⌝

theorem buf_chain_del_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "buf_chain_del" ++ prog.globalEnv).lookup "nghttp2_buf_free" = none)
    (hce0 : enumConst? prog.tags "nghttp2_buf_free" = none)
    (hcp0 : prog.fnProtos "nghttp2_buf_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_buf" (.anonStruct [("begin", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("end", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("pos", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("last", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("mark", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))]))), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_buf" (.anonStruct [("begin", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("end", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("pos", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("last", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("mark", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))]))), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_buf" (.anonStruct [("begin", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("end", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("pos", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("last", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("mark", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))]))), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_buf_free" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_buf" (.anonStruct [("begin", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("end", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("pos", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("last", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("mark", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))]))), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false .void P0))
    (hcl1 : (prog.fnStatics "buf_chain_del" ++ prog.globalEnv).lookup "nghttp2_mem_free" = none)
    (hce1 : enumConst? prog.tags "nghttp2_mem_free" = none)
    (hcp1 : prog.fnProtos "nghttp2_mem_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_mem_free" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_buf_chain") "buf" = some (8, (.typedef "nghttp2_buf" (.anonStruct [("begin", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("end", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("pos", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("last", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("mark", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))])))) :
    PCMBodyValid prog cfg ext n "buf_chain_del" Nghttp2.Lib.Buf.bufTU_fn_buf_chain_del (buf_chain_del_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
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

/-- `nghttp2_buf_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_mem_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_buf_free_inferred_spec (tags : TypeEnv) (_b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Buf.bufTU_fn_nghttp2_buf_free.params.map (·.ty)
  retTy := Nghttp2.Lib.Buf.bufTU_fn_nghttp2_buf_free.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), g.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Buf.bufTU_fn_nghttp2_buf_free.retTy rv⌝

theorem nghttp2_buf_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_buf_free" ++ prog.globalEnv).lookup "nghttp2_mem_free" = none)
    (hce0 : enumConst? prog.tags "nghttp2_mem_free" = none)
    (hcp0 : prog.fnProtos "nghttp2_mem_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_mem_free" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("begin", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("end", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("pos", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("last", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("mark", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))]) "begin" = some (0, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))
    (hgv2 : (prog.fnStatics "nghttp2_buf_free" ++ prog.globalEnv).lookup "inibuf" = some (b2, (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))) :
    PCMBodyValid prog cfg ext n "nghttp2_buf_free" Nghttp2.Lib.Buf.bufTU_fn_nghttp2_buf_free (nghttp2_buf_free_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0, gc0⟩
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

/-- `nghttp2_buf_init2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_buf_init`, `nghttp2_buf_reserve`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_buf_init2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Buf.bufTU_fn_nghttp2_buf_init2.params.map (·.ty)
  retTy := Nghttp2.Lib.Buf.bufTU_fn_nghttp2_buf_init2.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Buf.bufTU_fn_nghttp2_buf_init2.retTy rv⌝

theorem nghttp2_buf_init2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_buf_init2" ++ prog.globalEnv).lookup "nghttp2_buf_init" = none)
    (hce0 : enumConst? prog.tags "nghttp2_buf_init" = none)
    (hcp0 : prog.fnProtos "nghttp2_buf_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_buf" (.anonStruct [("begin", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("end", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("pos", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("last", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("mark", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))])))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_buf" (.anonStruct [("begin", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("end", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("pos", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("last", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("mark", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))])))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_buf" (.anonStruct [("begin", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("end", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("pos", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("last", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("mark", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))])))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_buf_init" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_buf" (.anonStruct [("begin", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("end", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("pos", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("last", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("mark", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))])))] false .void P0))
    (hcl1 : (prog.fnStatics "nghttp2_buf_init2" ++ prog.globalEnv).lookup "nghttp2_buf_reserve" = none)
    (hce1 : enumConst? prog.tags "nghttp2_buf_reserve" = none)
    (hcp1 : prog.fnProtos "nghttp2_buf_reserve" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_buf" (.anonStruct [("begin", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("end", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("pos", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("last", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("mark", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))]))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_buf" (.anonStruct [("begin", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("end", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("pos", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("last", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("mark", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))]))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_buf" (.anonStruct [("begin", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("end", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("pos", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("last", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("mark", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))]))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_buf_reserve" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_buf" (.anonStruct [("begin", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("end", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("pos", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("last", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("mark", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))]))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P1)) :
    PCMBodyValid prog cfg ext n "nghttp2_buf_init2" Nghttp2.Lib.Buf.bufTU_fn_nghttp2_buf_init2 (nghttp2_buf_init2_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_bufs_addb_hold`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `bufs_ensure_addb`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_bufs_addb_hold_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Buf.bufTU_fn_nghttp2_bufs_addb_hold.params.map (·.ty)
  retTy := Nghttp2.Lib.Buf.bufTU_fn_nghttp2_bufs_addb_hold.retTy
  ghost := BlockId × Nat × BitVec 8 × BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.1 + 32 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.1 (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain"))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 32) g.2.2.2.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (.ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.2.1 (g.2.2.2.2.2.2.1 + 0) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Buf.bufTU_fn_nghttp2_bufs_addb_hold.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.1 (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain"))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 32) g.2.2.2.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (.ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.2.1 (g.2.2.2.2.2.2.1 + 0) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))

theorem nghttp2_bufs_addb_hold_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_bufs_addb_hold" ++ prog.globalEnv).lookup "bufs_ensure_addb" = none)
    (hce0 : enumConst? prog.tags "bufs_ensure_addb" = none)
    (hcp0 : prog.fnProtos "bufs_ensure_addb" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "bufs_ensure_addb" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))])))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))]) "cur" = some (8, (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_buf_chain") "buf" = some (8, (.typedef "nghttp2_buf" (.anonStruct [("begin", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("end", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("pos", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("last", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("mark", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))]))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("begin", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("end", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("pos", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("last", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("mark", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))]) "last" = some (24, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))) :
    PCMBodyValid prog cfg ext n "nghttp2_bufs_addb_hold" Nghttp2.Lib.Buf.bufTU_fn_nghttp2_bufs_addb_hold (nghttp2_bufs_addb_hold_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, b3, o3, q, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_bufs_advance`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `bufs_alloc_chain`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_bufs_advance_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Buf.bufTU_fn_nghttp2_bufs_advance.params.map (·.ty)
  retTy := Nghttp2.Lib.Buf.bufTU_fn_nghttp2_bufs_advance.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Buf.bufTU_fn_nghttp2_bufs_advance.retTy rv⌝

theorem nghttp2_bufs_advance_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_bufs_advance" ++ prog.globalEnv).lookup "bufs_alloc_chain" = none)
    (hce0 : enumConst? prog.tags "bufs_alloc_chain" = none)
    (hcp0 : prog.fnProtos "bufs_alloc_chain" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "bufs_alloc_chain" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "nghttp2_bufs_advance" Nghttp2.Lib.Buf.bufTU_fn_nghttp2_bufs_advance (nghttp2_bufs_advance_inferred_spec prog.tags P0) := by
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

/-- `nghttp2_bufs_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_bufs_init2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_bufs_init_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Buf.bufTU_fn_nghttp2_bufs_init.params.map (·.ty)
  retTy := Nghttp2.Lib.Buf.bufTU_fn_nghttp2_bufs_init.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.int IntKind.u64 g.2.2.2.1,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Buf.bufTU_fn_nghttp2_bufs_init.retTy rv⌝

theorem nghttp2_bufs_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_bufs_init" ++ prog.globalEnv).lookup "nghttp2_bufs_init2" = none)
    (hce0 : enumConst? prog.tags "nghttp2_bufs_init2" = none)
    (hcp0 : prog.fnProtos "nghttp2_bufs_init2" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))]))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))]))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))]))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_bufs_init2" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))]))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "nghttp2_bufs_init" Nghttp2.Lib.Buf.bufTU_fn_nghttp2_bufs_init (nghttp2_bufs_init_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha3
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_bufs_init2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_bufs_init3`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_bufs_init2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Buf.bufTU_fn_nghttp2_bufs_init2.params.map (·.ty)
  retTy := Nghttp2.Lib.Buf.bufTU_fn_nghttp2_bufs_init2.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2.1, .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.int IntKind.u64 g.2.2.2.1, Val.int IntKind.u64 g.2.2.2.1,  Val.int IntKind.u64 g.2.2.2.2.1, Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Buf.bufTU_fn_nghttp2_bufs_init2.retTy rv⌝

theorem nghttp2_bufs_init2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_bufs_init2" ++ prog.globalEnv).lookup "nghttp2_bufs_init3" = none)
    (hce0 : enumConst? prog.tags "nghttp2_bufs_init3" = none)
    (hcp0 : prog.fnProtos "nghttp2_bufs_init3" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))]))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))]))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))]))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_bufs_init3" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))]))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "nghttp2_bufs_init2" Nghttp2.Lib.Buf.bufTU_fn_nghttp2_bufs_init2 (nghttp2_bufs_init2_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, _x3, b4, o4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha4
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_bufs_orb_hold`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `bufs_ensure_addb`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_bufs_orb_hold_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Buf.bufTU_fn_nghttp2_bufs_orb_hold.params.map (·.ty)
  retTy := Nghttp2.Lib.Buf.bufTU_fn_nghttp2_bufs_orb_hold.retTy
  ghost := BlockId × Nat × BitVec 8 × BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.1 + 32 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.1 (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain"))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 32) g.2.2.2.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (.ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))) ∗
    PointsToRW tags g.2.2.2.2.2.1 (g.2.2.2.2.2.2.1 + 0) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Buf.bufTU_fn_nghttp2_bufs_orb_hold.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.1 (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain"))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 32) g.2.2.2.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (.ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.2.1 (g.2.2.2.2.2.2.1 + 0) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))

theorem nghttp2_bufs_orb_hold_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_bufs_orb_hold" ++ prog.globalEnv).lookup "bufs_ensure_addb" = none)
    (hce0 : enumConst? prog.tags "bufs_ensure_addb" = none)
    (hcp0 : prog.fnProtos "bufs_ensure_addb" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "bufs_ensure_addb" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))])))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))]) "cur" = some (8, (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_buf_chain") "buf" = some (8, (.typedef "nghttp2_buf" (.anonStruct [("begin", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("end", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("pos", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("last", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("mark", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))]))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("begin", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("end", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("pos", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("last", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("mark", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))]) "last" = some (24, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))) :
    PCMBodyValid prog cfg ext n "nghttp2_bufs_orb_hold" Nghttp2.Lib.Buf.bufTU_fn_nghttp2_bufs_orb_hold (nghttp2_bufs_orb_hold_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, b3, o3, q, v2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end Nghttp2.Proof.Inferred2.LibBuf
