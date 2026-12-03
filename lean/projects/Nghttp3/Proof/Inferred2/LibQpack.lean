import Nghttp3.Code.lib.«nghttp3_qpack.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/nghttp3_qpack.c`: bodies that call functions

`map_stream_free`, `memeq`, `nghttp3_qpack_decoder_del`, `nghttp3_qpack_decoder_free`,
`nghttp3_qpack_decoder_get_decoder_streamlen`, `nghttp3_qpack_decoder_init`,
`nghttp3_qpack_encoder_add_icnt`, `nghttp3_qpack_encoder_del`,
`nghttp3_qpack_encoder_find_stream`, `nghttp3_qpack_encoder_new`,
`nghttp3_qpack_encoder_process_dtable_update`, `nghttp3_qpack_encoder_stream_is_blocked`,
`nghttp3_qpack_entry_free`, `nghttp3_qpack_header_block_ref_del`,
`nghttp3_qpack_read_state_free`, `nghttp3_qpack_read_state_reset`,
`nghttp3_qpack_stream_context_del`, `nghttp3_qpack_stream_context_free`,
`nghttp3_qpack_stream_context_init`, `nghttp3_qpack_stream_context_reset`, `qpack_context_init`,
`qpack_decoder_dbuf_overflow`, `qpack_nv_name_eq`, `qpack_nv_value_eq`,
`qpack_read_state_terminate_name`, `qpack_read_state_terminate_value`.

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

namespace Nghttp3.Proof.Inferred2.LibQpack

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `map_stream_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_qpack_stream_del`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def map_stream_free_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_map_stream_free.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_map_stream_free.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_map_stream_free.retTy rv⌝

theorem map_stream_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "map_stream_free" ++ prog.globalEnv).lookup "nghttp3_qpack_stream_del" = none)
    (hce0 : enumConst? prog.tags "nghttp3_qpack_stream_del" = none)
    (hcp0 : prog.fnProtos "nghttp3_qpack_stream_del" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_stream" (.structTy "nghttp3_qpack_stream"))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_stream" (.structTy "nghttp3_qpack_stream"))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_stream" (.structTy "nghttp3_qpack_stream"))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_qpack_stream_del" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_stream" (.structTy "nghttp3_qpack_stream"))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false .void P0)) :
    PCMBodyValid prog cfg ext n "map_stream_free" Nghttp3.Lib.Qpack.qpackTU_fn_map_stream_free (map_stream_free_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `memeq`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memcmp`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def memeq_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_memeq.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_memeq.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_memeq.retTy rv⌝

theorem memeq_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "memeq" ++ prog.globalEnv).lookup "memcmp" = none)
    (hce0 : enumConst? prog.tags "memcmp" = none)
    (hcp0 : prog.fnProtos "memcmp" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memcmp" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "memeq" Nghttp3.Lib.Qpack.qpackTU_fn_memeq (memeq_inferred_spec prog.tags P0) := by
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

/-- `nghttp3_qpack_decoder_del`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_qpack_decoder_free`, `nghttp3_mem_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp3_qpack_decoder_del_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_decoder_del.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_decoder_del.retTy
  ghost := BlockId × Nat × Frac × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))) g.2.2.2.1 ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2 [g.2.2.2.1, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_decoder_del.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))) g.2.2.2.1

theorem nghttp3_qpack_decoder_del_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_qpack_decoder_del" ++ prog.globalEnv).lookup "nghttp3_qpack_decoder_free" = none)
    (hce0 : enumConst? prog.tags "nghttp3_qpack_decoder_free" = none)
    (hcp0 : prog.fnProtos "nghttp3_qpack_decoder_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_decoder" (.structTy "nghttp3_qpack_decoder")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_decoder" (.structTy "nghttp3_qpack_decoder")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_decoder" (.structTy "nghttp3_qpack_decoder")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_qpack_decoder_free" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_decoder" (.structTy "nghttp3_qpack_decoder")))] false .void P0))
    (hcl1 : (prog.fnStatics "nghttp3_qpack_decoder_del" ++ prog.globalEnv).lookup "nghttp3_mem_free" = none)
    (hce1 : enumConst? prog.tags "nghttp3_mem_free" = none)
    (hcp1 : prog.fnProtos "nghttp3_mem_free" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_mem_free" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_decoder") "ctx" = some (0, (.typedef "nghttp3_qpack_context" (.structTy "nghttp3_qpack_context"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_context") "mem" = some (48, (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))))) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_decoder_del" Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_decoder_del (nghttp3_qpack_decoder_del_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_qpack_decoder_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_buf_free`, `nghttp3_qpack_read_state_free`, `qpack_context_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp3_qpack_decoder_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_decoder_free.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_decoder_free.retTy
  ghost := BlockId × Nat × Frac × Val × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))) g.2.2.2.1 ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 264) : Int)), g.2.2.2.1] ∗
    P1 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 128) : Int))] ∗
    P2 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_decoder_free.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))) g.2.2.2.1

theorem nghttp3_qpack_decoder_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_qpack_decoder_free" ++ prog.globalEnv).lookup "nghttp3_buf_free" = none)
    (hce0 : enumConst? prog.tags "nghttp3_buf_free" = none)
    (hcp0 : prog.fnProtos "nghttp3_buf_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_buf_free" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false .void P0))
    (hcl1 : (prog.fnStatics "nghttp3_qpack_decoder_free" ++ prog.globalEnv).lookup "nghttp3_qpack_read_state_free" = none)
    (hce1 : enumConst? prog.tags "nghttp3_qpack_read_state_free" = none)
    (hcp1 : prog.fnProtos "nghttp3_qpack_read_state_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_read_state" (.structTy "nghttp3_qpack_read_state")))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_read_state" (.structTy "nghttp3_qpack_read_state")))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_read_state" (.structTy "nghttp3_qpack_read_state")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_qpack_read_state_free" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_read_state" (.structTy "nghttp3_qpack_read_state")))] false .void P1))
    (hcl2 : (prog.fnStatics "nghttp3_qpack_decoder_free" ++ prog.globalEnv).lookup "qpack_context_free" = none)
    (hce2 : enumConst? prog.tags "qpack_context_free" = none)
    (hcp2 : prog.fnProtos "qpack_context_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_context" (.structTy "nghttp3_qpack_context")))] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_context" (.structTy "nghttp3_qpack_context")))] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_context" (.structTy "nghttp3_qpack_context")))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "qpack_context_free" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_context" (.structTy "nghttp3_qpack_context")))] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_decoder") "dbuf" = some (264, (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_decoder") "ctx" = some (0, (.typedef "nghttp3_qpack_context" (.structTy "nghttp3_qpack_context"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_context") "mem" = some (48, (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_decoder") "rstate" = some (128, (.typedef "nghttp3_qpack_read_state" (.structTy "nghttp3_qpack_read_state")))) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_decoder_free" Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_decoder_free (nghttp3_qpack_decoder_free_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_qpack_decoder_get_decoder_streamlen`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_qpack_decoder_get_decoder_streamlen2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_qpack_decoder_get_decoder_streamlen_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_decoder_get_decoder_streamlen.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_decoder_get_decoder_streamlen.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_decoder_get_decoder_streamlen.retTy rv⌝

theorem nghttp3_qpack_decoder_get_decoder_streamlen_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_qpack_decoder_get_decoder_streamlen" ++ prog.globalEnv).lookup "nghttp3_qpack_decoder_get_decoder_streamlen2" = none)
    (hce0 : enumConst? prog.tags "nghttp3_qpack_decoder_get_decoder_streamlen2" = none)
    (hcp0 : prog.fnProtos "nghttp3_qpack_decoder_get_decoder_streamlen2" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_qpack_decoder" (.structTy "nghttp3_qpack_decoder"))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_qpack_decoder" (.structTy "nghttp3_qpack_decoder"))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_qpack_decoder" (.structTy "nghttp3_qpack_decoder"))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_qpack_decoder_get_decoder_streamlen2" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_qpack_decoder" (.structTy "nghttp3_qpack_decoder"))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_decoder_get_decoder_streamlen" Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_decoder_get_decoder_streamlen (nghttp3_qpack_decoder_get_decoder_streamlen_inferred_spec prog.tags P0) := by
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

/-- `nghttp3_qpack_decoder_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `qpack_context_init`, `nghttp3_qpack_read_state_reset`, `nghttp3_buf_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp3_qpack_decoder_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_decoder_init.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_decoder_init.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 304 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 120) (.typedef "nghttp3_qpack_encoder_stream_state" (.enumTy "nghttp3_qpack_encoder_stream_state" true)) ∗
    PointsToAny tags g.1 (g.2.1 + 124) (.typedef "nghttp3_qpack_encoder_stream_opcode" (.enumTy "nghttp3_qpack_encoder_stream_opcode" true)) ∗
    PointsToAny tags g.1 (g.2.1 + 296) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 304) (.typedef "size_t" (.int .u64)) ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int)), Val.int IntKind.u64 g.2.2.1, Val.int IntKind.u64 g.2.2.2.1,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 128) : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 264) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_decoder_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 120) (.typedef "nghttp3_qpack_encoder_stream_state" (.enumTy "nghttp3_qpack_encoder_stream_state" true)) ∗
    PointsToAny tags g.1 (g.2.1 + 124) (.typedef "nghttp3_qpack_encoder_stream_opcode" (.enumTy "nghttp3_qpack_encoder_stream_opcode" true)) ∗
    PointsToAny tags g.1 (g.2.1 + 296) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 304) (.typedef "size_t" (.int .u64))

theorem nghttp3_qpack_decoder_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_qpack_decoder_init" ++ prog.globalEnv).lookup "qpack_context_init" = none)
    (hce0 : enumConst? prog.tags "qpack_context_init" = none)
    (hcp0 : prog.fnProtos "qpack_context_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_context" (.structTy "nghttp3_qpack_context"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_context" (.structTy "nghttp3_qpack_context"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_context" (.structTy "nghttp3_qpack_context"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "qpack_context_init" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_context" (.structTy "nghttp3_qpack_context"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false .void P0))
    (hcl1 : (prog.fnStatics "nghttp3_qpack_decoder_init" ++ prog.globalEnv).lookup "nghttp3_qpack_read_state_reset" = none)
    (hce1 : enumConst? prog.tags "nghttp3_qpack_read_state_reset" = none)
    (hcp1 : prog.fnProtos "nghttp3_qpack_read_state_reset" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_read_state" (.structTy "nghttp3_qpack_read_state")))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_read_state" (.structTy "nghttp3_qpack_read_state")))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_read_state" (.structTy "nghttp3_qpack_read_state")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_qpack_read_state_reset" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_read_state" (.structTy "nghttp3_qpack_read_state")))] false .void P1))
    (hcl2 : (prog.fnStatics "nghttp3_qpack_decoder_init" ++ prog.globalEnv).lookup "nghttp3_buf_init" = none)
    (hce2 : enumConst? prog.tags "nghttp3_buf_init" = none)
    (hcp2 : prog.fnProtos "nghttp3_buf_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_buf" (.structTy "nghttp3_buf")))] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_buf" (.structTy "nghttp3_buf")))] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_buf" (.structTy "nghttp3_buf")))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_buf_init" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_buf" (.structTy "nghttp3_buf")))] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_decoder") "ctx" = some (0, (.typedef "nghttp3_qpack_context" (.structTy "nghttp3_qpack_context"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_decoder") "state" = some (120, (.typedef "nghttp3_qpack_encoder_stream_state" (.enumTy "nghttp3_qpack_encoder_stream_state" true))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_decoder") "opcode" = some (124, (.typedef "nghttp3_qpack_encoder_stream_opcode" (.enumTy "nghttp3_qpack_encoder_stream_opcode" true))))
    (hfl3 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_decoder") "written_icnt" = some (296, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl4 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_decoder") "uninterrupted_encoderlen" = some (304, (.typedef "size_t" (.int .u64))))
    (hfl5 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_decoder") "rstate" = some (128, (.typedef "nghttp3_qpack_read_state" (.structTy "nghttp3_qpack_read_state"))))
    (hfl6 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_decoder") "dbuf" = some (264, (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))))
    (hen0 : enumConst? prog.tags "NGHTTP3_QPACK_ES_STATE_OPCODE" = some 0)
    (hgl0 : (prog.fnStatics "nghttp3_qpack_decoder_init" ++ prog.globalEnv).lookup "NGHTTP3_QPACK_ES_STATE_OPCODE" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_decoder_init" Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_decoder_init (nghttp3_qpack_decoder_init_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, gc0, gc1, gc2⟩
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

/-- `nghttp3_qpack_encoder_add_icnt`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_qpack_encoder_unblock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_qpack_encoder_add_icnt_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_add_icnt.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_add_icnt.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 64 × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 856 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 856) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits    ((if IntKind.u64.signed = true then      (BitVec.ofInt IntKind.u64.bits (if IntKind.u64.signed = true then g.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.1.toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.u64.bits (if IntKind.u64.signed = true then g.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.1.toNat : Int))).toNat :       Int)) +     if IntKind.u64.signed = true then      (BitVec.ofInt IntKind.u64.bits (if IntKind.u64.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.u64.bits          (if IntKind.u64.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int))).toNat :       Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_add_icnt.retTy rv⌝

theorem nghttp3_qpack_encoder_add_icnt_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_qpack_encoder_add_icnt" ++ prog.globalEnv).lookup "nghttp3_qpack_encoder_unblock" = none)
    (hce0 : enumConst? prog.tags "nghttp3_qpack_encoder_unblock" = none)
    (hcp0 : prog.fnProtos "nghttp3_qpack_encoder_unblock" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder"))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder"))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder"))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_qpack_encoder_unblock" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder"))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_encoder") "ctx" = some (0, (.typedef "nghttp3_qpack_context" (.structTy "nghttp3_qpack_context"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_context") "next_absidx" = some (104, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_encoder") "krcnt" = some (856, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_encoder_add_icnt" Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_add_icnt (nghttp3_qpack_encoder_add_icnt_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0, v1, gc0⟩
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

/-- `nghttp3_qpack_encoder_del`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_qpack_encoder_free`, `nghttp3_mem_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp3_qpack_encoder_del_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_del.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_del.retTy
  ghost := BlockId × Nat × Frac × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))) g.2.2.2.1 ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2 [g.2.2.2.1, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_del.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))) g.2.2.2.1

theorem nghttp3_qpack_encoder_del_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_qpack_encoder_del" ++ prog.globalEnv).lookup "nghttp3_qpack_encoder_free" = none)
    (hce0 : enumConst? prog.tags "nghttp3_qpack_encoder_free" = none)
    (hcp0 : prog.fnProtos "nghttp3_qpack_encoder_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_qpack_encoder_free" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder")))] false .void P0))
    (hcl1 : (prog.fnStatics "nghttp3_qpack_encoder_del" ++ prog.globalEnv).lookup "nghttp3_mem_free" = none)
    (hce1 : enumConst? prog.tags "nghttp3_mem_free" = none)
    (hcp1 : prog.fnProtos "nghttp3_mem_free" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_mem_free" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_encoder") "ctx" = some (0, (.typedef "nghttp3_qpack_context" (.structTy "nghttp3_qpack_context"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_context") "mem" = some (48, (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))))) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_encoder_del" Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_del (nghttp3_qpack_encoder_del_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_qpack_encoder_find_stream`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_map_find`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_qpack_encoder_find_stream_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_find_stream.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_find_stream.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 632) : Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits (if IntKind.i64.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_find_stream.retTy rv⌝

theorem nghttp3_qpack_encoder_find_stream_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_qpack_encoder_find_stream" ++ prog.globalEnv).lookup "nghttp3_map_find" = none)
    (hce0 : enumConst? prog.tags "nghttp3_map_find" = none)
    (hcp0 : prog.fnProtos "nghttp3_map_find" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_map" (.structTy "nghttp3_map")))), (.typedef "nghttp3_map_key_type" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_map" (.structTy "nghttp3_map")))), (.typedef "nghttp3_map_key_type" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_map" (.structTy "nghttp3_map")))), (.typedef "nghttp3_map_key_type" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_map_find" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_map" (.structTy "nghttp3_map")))), (.typedef "nghttp3_map_key_type" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.ptr .void) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_encoder") "streams" = some (632, (.typedef "nghttp3_map" (.structTy "nghttp3_map")))) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_encoder_find_stream" Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_find_stream (nghttp3_qpack_encoder_find_stream_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0⟩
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

/-- `nghttp3_qpack_encoder_new`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_qpack_encoder_new2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_qpack_encoder_new_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_new.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_new.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_new.retTy rv⌝

theorem nghttp3_qpack_encoder_new_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_qpack_encoder_new" ++ prog.globalEnv).lookup "nghttp3_qpack_encoder_new2" = none)
    (hce0 : enumConst? prog.tags "nghttp3_qpack_encoder_new2" = none)
    (hcp0 : prog.fnProtos "nghttp3_qpack_encoder_new2" = some ((PCMFnSpec.handed [(.ptr (.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder")))), (.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder")))), (.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder")))), (.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_qpack_encoder_new2" (PCMFnSpec.handed [(.ptr (.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder")))), (.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_encoder_new" Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_new (nghttp3_qpack_encoder_new_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, gc0⟩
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

/-- `nghttp3_qpack_encoder_process_dtable_update`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_qpack_encoder_shrink_dtable`, `nghttp3_qpack_encoder_write_set_dtable_cap`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_qpack_encoder_process_dtable_update_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_process_dtable_update.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_process_dtable_update.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 8 × G0 × G1 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 1044 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 1008) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1016) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 1044) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_process_dtable_update.retTy rv⌝

theorem nghttp3_qpack_encoder_process_dtable_update_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_qpack_encoder_process_dtable_update" ++ prog.globalEnv).lookup "nghttp3_qpack_encoder_shrink_dtable" = none)
    (hce0 : enumConst? prog.tags "nghttp3_qpack_encoder_shrink_dtable" = none)
    (hcp0 : prog.fnProtos "nghttp3_qpack_encoder_shrink_dtable" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_qpack_encoder_shrink_dtable" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder")))] false .void P0))
    (hcl1 : (prog.fnStatics "nghttp3_qpack_encoder_process_dtable_update" ++ prog.globalEnv).lookup "nghttp3_qpack_encoder_write_set_dtable_cap" = none)
    (hce1 : enumConst? prog.tags "nghttp3_qpack_encoder_write_set_dtable_cap" = none)
    (hcp1 : prog.fnProtos "nghttp3_qpack_encoder_write_set_dtable_cap" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder"))), (.ptr (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))), (.typedef "size_t" (.int .u64))] false (.int .i32) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder"))), (.ptr (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))), (.typedef "size_t" (.int .u64))] false (.int .i32) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder"))), (.ptr (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))), (.typedef "size_t" (.int .u64))] false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_qpack_encoder_write_set_dtable_cap" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder"))), (.ptr (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))), (.typedef "size_t" (.int .u64))] false (.int .i32) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_encoder") "ctx" = some (0, (.typedef "nghttp3_qpack_context" (.structTy "nghttp3_qpack_context"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_context") "max_dtable_capacity" = some (80, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_context") "dtable_size" = some (56, (.typedef "size_t" (.int .u64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_encoder") "flags" = some (1044, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hfl4 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_encoder") "min_dtable_update" = some (1008, (.typedef "size_t" (.int .u64))))
    (hfl5 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_encoder") "last_max_dtable_update" = some (1016, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_encoder_process_dtable_update" Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_process_dtable_update (nghttp3_qpack_encoder_process_dtable_update_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v0, v3, v4, v2, gc0, gc1, gc2⟩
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

/-- `nghttp3_qpack_encoder_stream_is_blocked`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_qpack_stream_get_max_cnt`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp3_qpack_encoder_stream_is_blocked_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_stream_is_blocked.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_stream_is_blocked.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 856 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 856) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_stream_is_blocked.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 856) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1)

theorem nghttp3_qpack_encoder_stream_is_blocked_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_qpack_encoder_stream_is_blocked" ++ prog.globalEnv).lookup "nghttp3_qpack_stream_get_max_cnt" = none)
    (hce0 : enumConst? prog.tags "nghttp3_qpack_stream_get_max_cnt" = none)
    (hcp0 : prog.fnProtos "nghttp3_qpack_stream_get_max_cnt" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_qpack_stream" (.structTy "nghttp3_qpack_stream"))))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_qpack_stream" (.structTy "nghttp3_qpack_stream"))))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_qpack_stream" (.structTy "nghttp3_qpack_stream"))))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_qpack_stream_get_max_cnt" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_qpack_stream" (.structTy "nghttp3_qpack_stream"))))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_encoder") "krcnt" = some (856, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_encoder_stream_is_blocked" Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_encoder_stream_is_blocked (nghttp3_qpack_encoder_stream_is_blocked_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0⟩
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

/-- `nghttp3_qpack_entry_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_rcbuf_decref`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp3_qpack_entry_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_entry_free.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_entry_free.retTy
  ghost := BlockId × Nat × Frac × Val × Val × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf"))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf"))) g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.1 [g.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2 [g.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_entry_free.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf"))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf"))) g.2.2.2.2.1

theorem nghttp3_qpack_entry_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_qpack_entry_free" ++ prog.globalEnv).lookup "nghttp3_rcbuf_decref" = none)
    (hce0 : enumConst? prog.tags "nghttp3_rcbuf_decref" = none)
    (hcp0 : prog.fnProtos "nghttp3_rcbuf_decref" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_rcbuf_decref" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_entry") "nv" = some (0, (.typedef "nghttp3_qpack_nv" (.structTy "nghttp3_qpack_nv"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_nv") "value" = some (8, (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_nv") "name" = some (0, (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf"))))) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_entry_free" Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_entry_free (nghttp3_qpack_entry_free_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_qpack_header_block_ref_del`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_mem_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_qpack_header_block_ref_del_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_header_block_ref_del.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_header_block_ref_del.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_header_block_ref_del.retTy rv⌝

theorem nghttp3_qpack_header_block_ref_del_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_qpack_header_block_ref_del" ++ prog.globalEnv).lookup "nghttp3_mem_free" = none)
    (hce0 : enumConst? prog.tags "nghttp3_mem_free" = none)
    (hcp0 : prog.fnProtos "nghttp3_mem_free" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_mem_free" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_header_block_ref_del" Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_header_block_ref_del (nghttp3_qpack_header_block_ref_del_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `nghttp3_qpack_read_state_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_rcbuf_decref`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp3_qpack_read_state_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_read_state_free.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_read_state_free.retTy
  ghost := BlockId × Nat × Frac × Val × Val × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf"))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf"))) g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.1 [g.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2 [g.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_read_state_free.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf"))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf"))) g.2.2.2.2.1

theorem nghttp3_qpack_read_state_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_qpack_read_state_free" ++ prog.globalEnv).lookup "nghttp3_rcbuf_decref" = none)
    (hce0 : enumConst? prog.tags "nghttp3_rcbuf_decref" = none)
    (hcp0 : prog.fnProtos "nghttp3_rcbuf_decref" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_rcbuf_decref" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_read_state") "value" = some (80, (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_read_state") "name" = some (72, (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf"))))) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_read_state_free" Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_read_state_free (nghttp3_qpack_read_state_free_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_qpack_read_state_reset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_buf_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp3_qpack_read_state_reset_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_read_state_reset.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_read_state_reset.retTy
  ghost := BlockId × Nat × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 128 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf"))) ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf"))) ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 120) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 124) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 128) (.int .i32) ∗
    P0 g.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 8) : Int))] ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 40) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_read_state_reset.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf"))) ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf"))) ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 120) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 124) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 128) (.int .i32)

theorem nghttp3_qpack_read_state_reset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_qpack_read_state_reset" ++ prog.globalEnv).lookup "nghttp3_buf_init" = none)
    (hce0 : enumConst? prog.tags "nghttp3_buf_init" = none)
    (hcp0 : prog.fnProtos "nghttp3_buf_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_buf" (.structTy "nghttp3_buf")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_buf" (.structTy "nghttp3_buf")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_buf" (.structTy "nghttp3_buf")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_buf_init" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_buf" (.structTy "nghttp3_buf")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_read_state") "name" = some (72, (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_read_state") "value" = some (80, (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_read_state") "namebuf" = some (8, (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_read_state") "valuebuf" = some (40, (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))))
    (hfl4 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_read_state") "left" = some (88, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl5 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_read_state") "prefix" = some (96, (.typedef "size_t" (.int .u64))))
    (hfl6 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_read_state") "shift" = some (104, (.typedef "size_t" (.int .u64))))
    (hfl7 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_read_state") "absidx" = some (112, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl8 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_read_state") "never" = some (120, (.int .i32)))
    (hfl9 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_read_state") "dynamic" = some (124, (.int .i32)))
    (hfl10 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_read_state") "huffman_encoded" = some (128, (.int .i32))) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_read_state_reset" Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_read_state_reset (nghttp3_qpack_read_state_reset_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_qpack_stream_context_del`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_qpack_stream_context_free`, `nghttp3_mem_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp3_qpack_stream_context_del_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_stream_context_del.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_stream_context_del.retTy
  ghost := BlockId × Nat × Frac × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 136 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 136) g.2.2.1 (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))) g.2.2.2.1 ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2 [g.2.2.2.1, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_stream_context_del.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 136) g.2.2.1 (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))) g.2.2.2.1

theorem nghttp3_qpack_stream_context_del_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_qpack_stream_context_del" ++ prog.globalEnv).lookup "nghttp3_qpack_stream_context_free" = none)
    (hce0 : enumConst? prog.tags "nghttp3_qpack_stream_context_free" = none)
    (hcp0 : prog.fnProtos "nghttp3_qpack_stream_context_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_stream_context" (.structTy "nghttp3_qpack_stream_context")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_stream_context" (.structTy "nghttp3_qpack_stream_context")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_stream_context" (.structTy "nghttp3_qpack_stream_context")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_qpack_stream_context_free" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_stream_context" (.structTy "nghttp3_qpack_stream_context")))] false .void P0))
    (hcl1 : (prog.fnStatics "nghttp3_qpack_stream_context_del" ++ prog.globalEnv).lookup "nghttp3_mem_free" = none)
    (hce1 : enumConst? prog.tags "nghttp3_mem_free" = none)
    (hcp1 : prog.fnProtos "nghttp3_mem_free" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_mem_free" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_stream_context") "mem" = some (136, (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))))) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_stream_context_del" Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_stream_context_del (nghttp3_qpack_stream_context_del_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_qpack_stream_context_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_qpack_read_state_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_qpack_stream_context_free_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_stream_context_free.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_stream_context_free.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_stream_context_free.retTy rv⌝

theorem nghttp3_qpack_stream_context_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_qpack_stream_context_free" ++ prog.globalEnv).lookup "nghttp3_qpack_read_state_free" = none)
    (hce0 : enumConst? prog.tags "nghttp3_qpack_read_state_free" = none)
    (hcp0 : prog.fnProtos "nghttp3_qpack_read_state_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_read_state" (.structTy "nghttp3_qpack_read_state")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_read_state" (.structTy "nghttp3_qpack_read_state")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_read_state" (.structTy "nghttp3_qpack_read_state")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_qpack_read_state_free" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_read_state" (.structTy "nghttp3_qpack_read_state")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_stream_context") "rstate" = some (0, (.typedef "nghttp3_qpack_read_state" (.structTy "nghttp3_qpack_read_state")))) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_stream_context_free" Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_stream_context_free (nghttp3_qpack_stream_context_free_inferred_spec prog.tags P0) := by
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

/-- `nghttp3_qpack_stream_context_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_qpack_read_state_reset`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp3_qpack_stream_context_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_stream_context_init.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_stream_context_init.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 + 176 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 136) (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))) ∗
    PointsToAny tags g.1 (g.2.1 + 144) (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))) ∗
    PointsToAny tags g.1 (g.2.1 + 152) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 160) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 168) (.typedef "nghttp3_qpack_request_stream_state" (.enumTy "nghttp3_qpack_request_stream_state" true)) ∗
    PointsToAny tags g.1 (g.2.1 + 172) (.typedef "nghttp3_qpack_request_stream_opcode" (.enumTy "nghttp3_qpack_request_stream_opcode" true)) ∗
    PointsToAny tags g.1 (g.2.1 + 176) (.int .i32) ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_stream_context_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 136) (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))) ∗
    PointsToAny tags g.1 (g.2.1 + 144) (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))) ∗
    PointsToAny tags g.1 (g.2.1 + 152) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 160) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 168) (.typedef "nghttp3_qpack_request_stream_state" (.enumTy "nghttp3_qpack_request_stream_state" true)) ∗
    PointsToAny tags g.1 (g.2.1 + 172) (.typedef "nghttp3_qpack_request_stream_opcode" (.enumTy "nghttp3_qpack_request_stream_opcode" true)) ∗
    PointsToAny tags g.1 (g.2.1 + 176) (.int .i32)

theorem nghttp3_qpack_stream_context_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_qpack_stream_context_init" ++ prog.globalEnv).lookup "nghttp3_qpack_read_state_reset" = none)
    (hce0 : enumConst? prog.tags "nghttp3_qpack_read_state_reset" = none)
    (hcp0 : prog.fnProtos "nghttp3_qpack_read_state_reset" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_read_state" (.structTy "nghttp3_qpack_read_state")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_read_state" (.structTy "nghttp3_qpack_read_state")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_read_state" (.structTy "nghttp3_qpack_read_state")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_qpack_read_state_reset" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_read_state" (.structTy "nghttp3_qpack_read_state")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_stream_context") "rstate" = some (0, (.typedef "nghttp3_qpack_read_state" (.structTy "nghttp3_qpack_read_state"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_stream_context") "mem" = some (136, (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_read_state") "prefix" = some (96, (.typedef "size_t" (.int .u64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_stream_context") "state" = some (168, (.typedef "nghttp3_qpack_request_stream_state" (.enumTy "nghttp3_qpack_request_stream_state" true))))
    (hfl4 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_stream_context") "opcode" = some (172, (.typedef "nghttp3_qpack_request_stream_opcode" (.enumTy "nghttp3_qpack_request_stream_opcode" true))))
    (hfl5 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_stream_context") "stream_id" = some (144, (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))))
    (hfl6 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_stream_context") "ricnt" = some (152, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl7 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_stream_context") "dbase_sign" = some (176, (.int .i32)))
    (hfl8 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_stream_context") "base" = some (160, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hen0 : enumConst? prog.tags "NGHTTP3_QPACK_RS_STATE_RICNT" = some 0)
    (hgl0 : (prog.fnStatics "nghttp3_qpack_stream_context_init" ++ prog.globalEnv).lookup "NGHTTP3_QPACK_RS_STATE_RICNT" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_stream_context_init" Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_stream_context_init (nghttp3_qpack_stream_context_init_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_qpack_stream_context_reset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_qpack_stream_context_free`, `nghttp3_qpack_stream_context_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp3_qpack_stream_context_reset_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_stream_context_reset.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_stream_context_reset.retTy
  ghost := BlockId × Nat × Frac × Val × BitVec 64 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 144 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 136) g.2.2.1 (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 144) g.2.2.1 (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))) (.int .i64 g.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i64 g.2.2.2.2.1, g.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_stream_context_reset.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 136) g.2.2.1 (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 144) g.2.2.1 (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))) (.int .i64 g.2.2.2.2.1)

theorem nghttp3_qpack_stream_context_reset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_qpack_stream_context_reset" ++ prog.globalEnv).lookup "nghttp3_qpack_stream_context_free" = none)
    (hce0 : enumConst? prog.tags "nghttp3_qpack_stream_context_free" = none)
    (hcp0 : prog.fnProtos "nghttp3_qpack_stream_context_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_stream_context" (.structTy "nghttp3_qpack_stream_context")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_stream_context" (.structTy "nghttp3_qpack_stream_context")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_stream_context" (.structTy "nghttp3_qpack_stream_context")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_qpack_stream_context_free" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_stream_context" (.structTy "nghttp3_qpack_stream_context")))] false .void P0))
    (hcl1 : (prog.fnStatics "nghttp3_qpack_stream_context_reset" ++ prog.globalEnv).lookup "nghttp3_qpack_stream_context_init" = none)
    (hce1 : enumConst? prog.tags "nghttp3_qpack_stream_context_init" = none)
    (hcp1 : prog.fnProtos "nghttp3_qpack_stream_context_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_stream_context" (.structTy "nghttp3_qpack_stream_context"))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_stream_context" (.structTy "nghttp3_qpack_stream_context"))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_stream_context" (.structTy "nghttp3_qpack_stream_context"))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_qpack_stream_context_init" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_stream_context" (.structTy "nghttp3_qpack_stream_context"))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_stream_context") "stream_id" = some (144, (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_stream_context") "mem" = some (136, (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))))) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_stream_context_reset" Nghttp3.Lib.Qpack.qpackTU_fn_nghttp3_qpack_stream_context_reset (nghttp3_qpack_stream_context_reset_inferred_spec prog.tags P0 P1) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `qpack_context_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_ringbuf_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def qpack_context_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_qpack_context_init.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_qpack_context_init.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2.1, .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 112 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))) ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.int IntKind.u64 8#64, Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_qpack_context_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))) ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))

theorem qpack_context_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "qpack_context_init" ++ prog.globalEnv).lookup "nghttp3_ringbuf_init" = none)
    (hce0 : enumConst? prog.tags "nghttp3_ringbuf_init" = none)
    (hcp0 : prog.fnProtos "nghttp3_ringbuf_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_ringbuf" (.structTy "nghttp3_ringbuf"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_ringbuf" (.structTy "nghttp3_ringbuf"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_ringbuf" (.structTy "nghttp3_ringbuf"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_ringbuf_init" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_ringbuf" (.structTy "nghttp3_ringbuf"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_context") "dtable" = some (0, (.typedef "nghttp3_ringbuf" (.structTy "nghttp3_ringbuf"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_context") "mem" = some (48, (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_context") "dtable_size" = some (56, (.typedef "size_t" (.int .u64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_context") "dtable_sum" = some (64, (.typedef "size_t" (.int .u64))))
    (hfl4 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_context") "hard_max_dtable_capacity" = some (72, (.typedef "size_t" (.int .u64))))
    (hfl5 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_context") "max_dtable_capacity" = some (80, (.typedef "size_t" (.int .u64))))
    (hfl6 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_context") "max_blocked_streams" = some (88, (.typedef "size_t" (.int .u64))))
    (hfl7 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_context") "max_concurrent_streams" = some (96, (.typedef "size_t" (.int .u64))))
    (hfl8 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_context") "next_absidx" = some (104, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl9 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_context") "bad" = some (112, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) :
    PCMBodyValid prog cfg ext n "qpack_context_init" Nghttp3.Lib.Qpack.qpackTU_fn_qpack_context_init (qpack_context_init_inferred_spec prog.tags P0) := by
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
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `qpack_decoder_dbuf_overflow`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_max_unsigned_long_int`, `nghttp3_buf_len`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def qpack_decoder_dbuf_overflow_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_qpack_decoder_dbuf_overflow.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_qpack_decoder_dbuf_overflow.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    P0 g.2.2.2.2.1 [Val.int IntKind.u64 g.2.2.2.1,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 100).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 100).toNat : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 264) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_qpack_decoder_dbuf_overflow.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1)

theorem qpack_decoder_dbuf_overflow_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "qpack_decoder_dbuf_overflow" ++ prog.globalEnv).lookup "nghttp3_max_unsigned_long_int" = none)
    (hce0 : enumConst? prog.tags "nghttp3_max_unsigned_long_int" = none)
    (hcp0 : prog.fnProtos "nghttp3_max_unsigned_long_int" = some ((PCMFnSpec.handed [(.int .u64), (.int .u64)] false (.int .u64) P0).retTy, (PCMFnSpec.handed [(.int .u64), (.int .u64)] false (.int .u64) P0).paramTys, (PCMFnSpec.handed [(.int .u64), (.int .u64)] false (.int .u64) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_max_unsigned_long_int" (PCMFnSpec.handed [(.int .u64), (.int .u64)] false (.int .u64) P0))
    (hcl1 : (prog.fnStatics "qpack_decoder_dbuf_overflow" ++ prog.globalEnv).lookup "nghttp3_buf_len" = none)
    (hce1 : enumConst? prog.tags "nghttp3_buf_len" = none)
    (hcp1 : prog.fnProtos "nghttp3_buf_len" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))))] false (.typedef "size_t" (.int .u64)) P1).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))))] false (.typedef "size_t" (.int .u64)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))))] false (.typedef "size_t" (.int .u64)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_buf_len" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))))] false (.typedef "size_t" (.int .u64)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_decoder") "ctx" = some (0, (.typedef "nghttp3_qpack_context" (.structTy "nghttp3_qpack_context"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_context") "max_concurrent_streams" = some (96, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_decoder") "dbuf" = some (264, (.typedef "nghttp3_buf" (.structTy "nghttp3_buf")))) :
    PCMBodyValid prog cfg ext n "qpack_decoder_dbuf_overflow" Nghttp3.Lib.Qpack.qpackTU_fn_qpack_decoder_dbuf_overflow (qpack_decoder_dbuf_overflow_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `qpack_nv_name_eq`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memeq`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def qpack_nv_name_eq_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_qpack_nv_name_eq.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_qpack_nv_name_eq.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 64 × Val × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_qpack_nv_name_eq.retTy rv⌝

theorem qpack_nv_name_eq_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "qpack_nv_name_eq" ++ prog.globalEnv).lookup "memeq" = none)
    (hce0 : enumConst? prog.tags "memeq" = none)
    (hcp0 : prog.fnProtos "memeq" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memeq" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_nv") "name" = some (0, (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "len" = some (16, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp3_nv") "namelen" = some (16, (.typedef "size_t" (.int .u64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "base" = some (8, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))
    (hfl4 : fieldLayout? prog.tags (.structTy "nghttp3_nv") "name" = some (0, (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))) :
    PCMBodyValid prog cfg ext n "qpack_nv_name_eq" Nghttp3.Lib.Qpack.qpackTU_fn_qpack_nv_name_eq (qpack_nv_name_eq_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v4, v2, v3, v1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `qpack_nv_value_eq`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memeq`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def qpack_nv_value_eq_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_qpack_nv_value_eq.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_qpack_nv_value_eq.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 64 × Val × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_qpack_nv_value_eq.retTy rv⌝

theorem qpack_nv_value_eq_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "qpack_nv_value_eq" ++ prog.globalEnv).lookup "memeq" = none)
    (hce0 : enumConst? prog.tags "memeq" = none)
    (hcp0 : prog.fnProtos "memeq" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memeq" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_nv") "value" = some (8, (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "len" = some (16, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp3_nv") "valuelen" = some (24, (.typedef "size_t" (.int .u64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "base" = some (8, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))
    (hfl4 : fieldLayout? prog.tags (.structTy "nghttp3_nv") "value" = some (8, (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))) :
    PCMBodyValid prog cfg ext n "qpack_nv_value_eq" Nghttp3.Lib.Qpack.qpackTU_fn_qpack_nv_value_eq (qpack_nv_value_eq_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v4, v2, v3, v1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `qpack_read_state_terminate_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_buf_len`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def qpack_read_state_terminate_name_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_qpack_read_state_terminate_name.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_qpack_read_state_terminate_name.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.2.2.2.2.1 (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 16) (.typedef "size_t" (.int .u64)) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 8) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_qpack_read_state_terminate_name.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.2.2.2.2.1 (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 16) (.typedef "size_t" (.int .u64))

theorem qpack_read_state_terminate_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "qpack_read_state_terminate_name" ++ prog.globalEnv).lookup "nghttp3_buf_len" = none)
    (hce0 : enumConst? prog.tags "nghttp3_buf_len" = none)
    (hcp0 : prog.fnProtos "nghttp3_buf_len" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_buf_len" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))))] false (.typedef "size_t" (.int .u64)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_read_state") "namebuf" = some (8, (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_buf") "last" = some (24, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_read_state") "name" = some (72, (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "len" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "qpack_read_state_terminate_name" Nghttp3.Lib.Qpack.qpackTU_fn_qpack_read_state_terminate_name (qpack_read_state_terminate_name_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `qpack_read_state_terminate_value`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_buf_len`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def qpack_read_state_terminate_value_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Qpack.qpackTU_fn_qpack_read_state_terminate_value.params.map (·.ty)
  retTy := Nghttp3.Lib.Qpack.qpackTU_fn_qpack_read_state_terminate_value.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.2.2.2.2.1 (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 16) (.typedef "size_t" (.int .u64)) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 40) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp3.Lib.Qpack.qpackTU_fn_qpack_read_state_terminate_value.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.2.2.2.2.1 (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 16) (.typedef "size_t" (.int .u64))

theorem qpack_read_state_terminate_value_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "qpack_read_state_terminate_value" ++ prog.globalEnv).lookup "nghttp3_buf_len" = none)
    (hce0 : enumConst? prog.tags "nghttp3_buf_len" = none)
    (hcp0 : prog.fnProtos "nghttp3_buf_len" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_buf_len" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))))] false (.typedef "size_t" (.int .u64)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_read_state") "valuebuf" = some (40, (.typedef "nghttp3_buf" (.structTy "nghttp3_buf"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_buf") "last" = some (24, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_read_state") "value" = some (80, (.ptr (.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "len" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "qpack_read_state_terminate_value" Nghttp3.Lib.Qpack.qpackTU_fn_qpack_read_state_terminate_value (qpack_read_state_terminate_value_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Nghttp3.Proof.Inferred2.LibQpack
