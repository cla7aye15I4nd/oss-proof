import Nghttp3.Code.lib.«nghttp3_conn.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/nghttp3_conn.c`: bodies that call functions

`conn_glitch_ratelim_drain`, `conn_qpack_blocked_streams`, `free_stream`,
`internal_seed_fallback`, `nghttp3_conn_client_new_versioned`, `nghttp3_conn_close_stream`,
`nghttp3_conn_find_stream`, `nghttp3_conn_get_frame_payload_left`,
`nghttp3_conn_get_stream_priority_versioned`, `nghttp3_conn_is_drained`,
`nghttp3_conn_is_stream_writable`, `nghttp3_conn_on_headers`, `nghttp3_conn_read_qpack_decoder`,
`nghttp3_conn_read_stream`, `nghttp3_conn_reject_stream`, `nghttp3_conn_server_new_versioned`,
`nghttp3_ksl_it_key`, `nghttp3_ksl_range_exclusive_compar`, `nghttp3_objalloc_chunk_release`.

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

namespace Nghttp3.Proof.Inferred2.LibConn

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `conn_glitch_ratelim_drain`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_ratelim_drain`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def conn_glitch_ratelim_drain_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_conn_glitch_ratelim_drain.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_conn_glitch_ratelim_drain.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 1752) : Int)), Val.int IntKind.u64 g.2.2.1, Val.int IntKind.u64 g.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_conn_glitch_ratelim_drain.retTy rv⌝

theorem conn_glitch_ratelim_drain_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "conn_glitch_ratelim_drain" ++ prog.globalEnv).lookup "nghttp3_ratelim_drain" = none)
    (hce0 : enumConst? prog.tags "nghttp3_ratelim_drain" = none)
    (hcp0 : prog.fnProtos "nghttp3_ratelim_drain" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_ratelim" (.structTy "nghttp3_ratelim"))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.typedef "nghttp3_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_ratelim" (.structTy "nghttp3_ratelim"))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.typedef "nghttp3_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_ratelim" (.structTy "nghttp3_ratelim"))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.typedef "nghttp3_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_ratelim_drain" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_ratelim" (.structTy "nghttp3_ratelim"))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.typedef "nghttp3_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_conn") "glitch_rlim" = some (1752, (.typedef "nghttp3_ratelim" (.structTy "nghttp3_ratelim")))) :
    PCMBodyValid prog cfg ext n "conn_glitch_ratelim_drain" Nghttp3.Lib.Conn.connTU_fn_conn_glitch_ratelim_drain (conn_glitch_ratelim_drain_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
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

/-- `conn_qpack_blocked_streams`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_pq_size`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def conn_qpack_blocked_streams_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_conn_qpack_blocked_streams.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_conn_qpack_blocked_streams.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1744 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1744) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 1704) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_conn_qpack_blocked_streams.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1744) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1)

theorem conn_qpack_blocked_streams_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "conn_qpack_blocked_streams" ++ prog.globalEnv).lookup "nghttp3_pq_size" = none)
    (hce0 : enumConst? prog.tags "nghttp3_pq_size" = none)
    (hcp0 : prog.fnProtos "nghttp3_pq_size" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_pq" (.structTy "nghttp3_pq"))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_pq" (.structTy "nghttp3_pq"))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_pq" (.structTy "nghttp3_pq"))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_pq_size" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_pq" (.structTy "nghttp3_pq"))))] false (.typedef "size_t" (.int .u64)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_conn") "qpack_blocked_streams" = some (1704, (.typedef "nghttp3_pq" (.structTy "nghttp3_pq"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_conn") "qpack_blocked_streams_cancelled" = some (1744, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "conn_qpack_blocked_streams" Nghttp3.Lib.Conn.connTU_fn_conn_qpack_blocked_streams (conn_qpack_blocked_streams_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `free_stream`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_stream_del`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def free_stream_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_free_stream.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_free_stream.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_free_stream.retTy rv⌝

theorem free_stream_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "free_stream" ++ prog.globalEnv).lookup "nghttp3_stream_del" = none)
    (hce0 : enumConst? prog.tags "nghttp3_stream_del" = none)
    (hcp0 : prog.fnProtos "nghttp3_stream_del" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_stream" (.structTy "nghttp3_stream")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_stream" (.structTy "nghttp3_stream")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_stream" (.structTy "nghttp3_stream")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_stream_del" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_stream" (.structTy "nghttp3_stream")))] false .void P0)) :
    PCMBodyValid prog cfg ext n "free_stream" Nghttp3.Lib.Conn.connTU_fn_free_stream (free_stream_inferred_spec prog.tags P0) := by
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

/-- `internal_seed_fallback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `time`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def internal_seed_fallback_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_internal_seed_fallback.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_internal_seed_fallback.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g [Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_internal_seed_fallback.retTy rv⌝

theorem internal_seed_fallback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "internal_seed_fallback" ++ prog.globalEnv).lookup "time" = none)
    (hce0 : enumConst? prog.tags "time" = none)
    (hcp0 : prog.fnProtos "time" = some ((PCMFnSpec.handed [(.ptr (.typedef "time_t" (.typedef "__time_t" (.int .i64))))] false (.typedef "time_t" (.typedef "__time_t" (.int .i64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "time_t" (.typedef "__time_t" (.int .i64))))] false (.typedef "time_t" (.typedef "__time_t" (.int .i64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "time_t" (.typedef "__time_t" (.int .i64))))] false (.typedef "time_t" (.typedef "__time_t" (.int .i64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "time" (PCMFnSpec.handed [(.ptr (.typedef "time_t" (.typedef "__time_t" (.int .i64))))] false (.typedef "time_t" (.typedef "__time_t" (.int .i64))) P0)) :
    PCMBodyValid prog cfg ext n "internal_seed_fallback" Nghttp3.Lib.Conn.connTU_fn_internal_seed_fallback (internal_seed_fallback_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_conn_client_new_versioned`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `conn_new`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_conn_client_new_versioned_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_client_new_versioned.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_client_new_versioned.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0), Val.int IntKind.i32 g.2.2.1,  Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_client_new_versioned.retTy rv⌝

theorem nghttp3_conn_client_new_versioned_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_conn_client_new_versioned" ++ prog.globalEnv).lookup "conn_new" = none)
    (hce0 : enumConst? prog.tags "conn_new" = none)
    (hcp0 : prog.fnProtos "conn_new" = some ((PCMFnSpec.handed [(.ptr (.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn")))), (.int .i32), (.int .i32), (.ptr (.const_ (.typedef "nghttp3_callbacks" (.structTy "nghttp3_callbacks")))), (.int .i32), (.ptr (.const_ (.typedef "nghttp3_settings" (.structTy "nghttp3_settings")))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn")))), (.int .i32), (.int .i32), (.ptr (.const_ (.typedef "nghttp3_callbacks" (.structTy "nghttp3_callbacks")))), (.int .i32), (.ptr (.const_ (.typedef "nghttp3_settings" (.structTy "nghttp3_settings")))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn")))), (.int .i32), (.int .i32), (.ptr (.const_ (.typedef "nghttp3_callbacks" (.structTy "nghttp3_callbacks")))), (.int .i32), (.ptr (.const_ (.typedef "nghttp3_settings" (.structTy "nghttp3_settings")))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "conn_new" (PCMFnSpec.handed [(.ptr (.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn")))), (.int .i32), (.int .i32), (.ptr (.const_ (.typedef "nghttp3_callbacks" (.structTy "nghttp3_callbacks")))), (.int .i32), (.ptr (.const_ (.typedef "nghttp3_settings" (.structTy "nghttp3_settings")))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "nghttp3_conn_client_new_versioned" Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_client_new_versioned (nghttp3_conn_client_new_versioned_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, b4, o4, b5, o5, b6, o6, gc0⟩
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
  subst _ha2
  subst _ha4
  subst _ha5
  subst _ha6
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_conn_close_stream`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_conn_close_stream2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_conn_close_stream_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_close_stream.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_close_stream.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2.1, .int .u64 g.2.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.u32   (BitVec.ofInt IntKind.u32.bits     (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.u32.bits 1).toNat : Int)) |||    BitVec.ofInt IntKind.u32.bits     (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 2).toInt     else (↑(BitVec.ofInt IntKind.u32.bits 2).toNat : Int))),  Val.int IntKind.i64 g.2.2.1, Val.int IntKind.u64 g.2.2.2.1, Val.int IntKind.u64 g.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_close_stream.retTy rv⌝

theorem nghttp3_conn_close_stream_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_conn_close_stream" ++ prog.globalEnv).lookup "nghttp3_conn_close_stream2" = none)
    (hce0 : enumConst? prog.tags "nghttp3_conn_close_stream2" = none)
    (hcp0 : prog.fnProtos "nghttp3_conn_close_stream2" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_conn_close_stream2" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "nghttp3_conn_close_stream" Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_close_stream (nghttp3_conn_close_stream_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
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

/-- `nghttp3_conn_find_stream`: footprint inferred by `pcm_infer_fn`.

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
def nghttp3_conn_find_stream_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_find_stream.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_find_stream.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 288) : Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits (if IntKind.i64.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_find_stream.retTy rv⌝

theorem nghttp3_conn_find_stream_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_conn_find_stream" ++ prog.globalEnv).lookup "nghttp3_map_find" = none)
    (hce0 : enumConst? prog.tags "nghttp3_map_find" = none)
    (hcp0 : prog.fnProtos "nghttp3_map_find" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_map" (.structTy "nghttp3_map")))), (.typedef "nghttp3_map_key_type" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_map" (.structTy "nghttp3_map")))), (.typedef "nghttp3_map_key_type" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_map" (.structTy "nghttp3_map")))), (.typedef "nghttp3_map_key_type" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_map_find" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_map" (.structTy "nghttp3_map")))), (.typedef "nghttp3_map_key_type" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.ptr .void) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_conn") "streams" = some (288, (.typedef "nghttp3_map" (.structTy "nghttp3_map")))) :
    PCMBodyValid prog cfg ext n "nghttp3_conn_find_stream" Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_find_stream (nghttp3_conn_find_stream_inferred_spec prog.tags P0) := by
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

/-- `nghttp3_conn_get_frame_payload_left`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_conn_get_frame_payload_left2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_conn_get_frame_payload_left_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_get_frame_payload_left.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_get_frame_payload_left.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i64 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_get_frame_payload_left.retTy rv⌝

theorem nghttp3_conn_get_frame_payload_left_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_conn_get_frame_payload_left" ++ prog.globalEnv).lookup "nghttp3_conn_get_frame_payload_left2" = none)
    (hce0 : enumConst? prog.tags "nghttp3_conn_get_frame_payload_left2" = none)
    (hcp0 : prog.fnProtos "nghttp3_conn_get_frame_payload_left2" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_conn" (.structTy "nghttp3_conn")))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_conn" (.structTy "nghttp3_conn")))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_conn" (.structTy "nghttp3_conn")))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_conn_get_frame_payload_left2" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_conn" (.structTy "nghttp3_conn")))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0)) :
    PCMBodyValid prog cfg ext n "nghttp3_conn_get_frame_payload_left" Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_get_frame_payload_left (nghttp3_conn_get_frame_payload_left_inferred_spec prog.tags P0) := by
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

/-- `nghttp3_conn_get_stream_priority_versioned`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_conn_get_stream_priority2_versioned`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_conn_get_stream_priority_versioned_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_get_stream_priority_versioned.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_get_stream_priority_versioned.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .i64 g.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.i64 g.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_get_stream_priority_versioned.retTy rv⌝

theorem nghttp3_conn_get_stream_priority_versioned_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_conn_get_stream_priority_versioned" ++ prog.globalEnv).lookup "nghttp3_conn_get_stream_priority2_versioned" = none)
    (hce0 : enumConst? prog.tags "nghttp3_conn_get_stream_priority2_versioned" = none)
    (hcp0 : prog.fnProtos "nghttp3_conn_get_stream_priority2_versioned" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_conn" (.structTy "nghttp3_conn")))), (.int .i32), (.ptr (.typedef "nghttp3_pri" (.structTy "nghttp3_pri"))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_conn" (.structTy "nghttp3_conn")))), (.int .i32), (.ptr (.typedef "nghttp3_pri" (.structTy "nghttp3_pri"))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_conn" (.structTy "nghttp3_conn")))), (.int .i32), (.ptr (.typedef "nghttp3_pri" (.structTy "nghttp3_pri"))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_conn_get_stream_priority2_versioned" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_conn" (.structTy "nghttp3_conn")))), (.int .i32), (.ptr (.typedef "nghttp3_pri" (.structTy "nghttp3_pri"))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "nghttp3_conn_get_stream_priority_versioned" Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_get_stream_priority_versioned (nghttp3_conn_get_stream_priority_versioned_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha2
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_conn_is_drained`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_conn_is_drained2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_conn_is_drained_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_is_drained.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_is_drained.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_is_drained.retTy rv⌝

theorem nghttp3_conn_is_drained_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_conn_is_drained" ++ prog.globalEnv).lookup "nghttp3_conn_is_drained2" = none)
    (hce0 : enumConst? prog.tags "nghttp3_conn_is_drained2" = none)
    (hcp0 : prog.fnProtos "nghttp3_conn_is_drained2" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_conn_is_drained2" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "nghttp3_conn_is_drained" Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_is_drained (nghttp3_conn_is_drained_inferred_spec prog.tags P0) := by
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

/-- `nghttp3_conn_is_stream_writable`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_conn_is_stream_writable2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_conn_is_stream_writable_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_is_stream_writable.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_is_stream_writable.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i64 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_is_stream_writable.retTy rv⌝

theorem nghttp3_conn_is_stream_writable_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_conn_is_stream_writable" ++ prog.globalEnv).lookup "nghttp3_conn_is_stream_writable2" = none)
    (hce0 : enumConst? prog.tags "nghttp3_conn_is_stream_writable2" = none)
    (hcp0 : prog.fnProtos "nghttp3_conn_is_stream_writable2" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_conn" (.structTy "nghttp3_conn")))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_conn" (.structTy "nghttp3_conn")))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_conn" (.structTy "nghttp3_conn")))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_conn_is_stream_writable2" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_conn" (.structTy "nghttp3_conn")))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "nghttp3_conn_is_stream_writable" Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_is_stream_writable (nghttp3_conn_is_stream_writable_inferred_spec prog.tags P0) := by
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

/-- `nghttp3_conn_on_headers`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `conn_decode_headers`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_conn_on_headers_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_on_headers.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_on_headers.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_on_headers.retTy rv⌝

theorem nghttp3_conn_on_headers_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_conn_on_headers" ++ prog.globalEnv).lookup "conn_decode_headers" = none)
    (hce0 : enumConst? prog.tags "conn_decode_headers" = none)
    (hcp0 : prog.fnProtos "conn_decode_headers" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))), (.ptr (.typedef "nghttp3_stream" (.structTy "nghttp3_stream"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.typedef "nghttp3_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "nghttp3_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))), (.ptr (.typedef "nghttp3_stream" (.structTy "nghttp3_stream"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.typedef "nghttp3_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "nghttp3_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))), (.ptr (.typedef "nghttp3_stream" (.structTy "nghttp3_stream"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.typedef "nghttp3_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "nghttp3_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "conn_decode_headers" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))), (.ptr (.typedef "nghttp3_stream" (.structTy "nghttp3_stream"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.typedef "nghttp3_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "nghttp3_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0)) :
    PCMBodyValid prog cfg ext n "nghttp3_conn_on_headers" Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_on_headers (nghttp3_conn_on_headers_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3, _x4, _x5, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 _
  subst _ha0
  subst _ha1
  subst _ha2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_conn_read_qpack_decoder`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_qpack_encoder_read_decoder`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_conn_read_qpack_decoder_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_read_qpack_decoder.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_read_qpack_decoder.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 656) : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_read_qpack_decoder.retTy rv⌝

theorem nghttp3_conn_read_qpack_decoder_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_conn_read_qpack_decoder" ++ prog.globalEnv).lookup "nghttp3_qpack_encoder_read_decoder" = none)
    (hce0 : enumConst? prog.tags "nghttp3_qpack_encoder_read_decoder" = none)
    (hcp0 : prog.fnProtos "nghttp3_qpack_encoder_read_decoder" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.typedef "nghttp3_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.typedef "nghttp3_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.typedef "nghttp3_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_qpack_encoder_read_decoder" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.typedef "nghttp3_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_conn") "qenc" = some (656, (.typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder")))) :
    PCMBodyValid prog cfg ext n "nghttp3_conn_read_qpack_decoder" Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_read_qpack_decoder (nghttp3_conn_read_qpack_decoder_inferred_spec prog.tags P0) := by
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

/-- `nghttp3_conn_read_stream`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_conn_read_stream2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_conn_read_stream_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_read_stream.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_read_stream.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.1,  Val.int IntKind.u64 (BitVec.ofInt IntKind.u64.bits 18446744073709551615)]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_read_stream.retTy rv⌝

theorem nghttp3_conn_read_stream_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_conn_read_stream" ++ prog.globalEnv).lookup "nghttp3_conn_read_stream2" = none)
    (hce0 : enumConst? prog.tags "nghttp3_conn_read_stream2" = none)
    (hcp0 : prog.fnProtos "nghttp3_conn_read_stream2" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.typedef "nghttp3_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "nghttp3_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.typedef "nghttp3_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "nghttp3_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.typedef "nghttp3_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "nghttp3_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_conn_read_stream2" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))), (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.typedef "nghttp3_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "nghttp3_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0)) :
    PCMBodyValid prog cfg ext n "nghttp3_conn_read_stream" Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_read_stream (nghttp3_conn_read_stream_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha2
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_conn_reject_stream`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `conn_call_stop_sending`, `conn_call_reset_stream`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_conn_reject_stream_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_reject_stream.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_reject_stream.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 267).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 267).toNat : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 267).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 267).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_reject_stream.retTy rv⌝

theorem nghttp3_conn_reject_stream_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_conn_reject_stream" ++ prog.globalEnv).lookup "conn_call_stop_sending" = none)
    (hce0 : enumConst? prog.tags "conn_call_stop_sending" = none)
    (hcp0 : prog.fnProtos "conn_call_stop_sending" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))), (.ptr (.typedef "nghttp3_stream" (.structTy "nghttp3_stream"))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))), (.ptr (.typedef "nghttp3_stream" (.structTy "nghttp3_stream"))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))), (.ptr (.typedef "nghttp3_stream" (.structTy "nghttp3_stream"))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "conn_call_stop_sending" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))), (.ptr (.typedef "nghttp3_stream" (.structTy "nghttp3_stream"))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "nghttp3_conn_reject_stream" ++ prog.globalEnv).lookup "conn_call_reset_stream" = none)
    (hce1 : enumConst? prog.tags "conn_call_reset_stream" = none)
    (hcp1 : prog.fnProtos "conn_call_reset_stream" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))), (.ptr (.typedef "nghttp3_stream" (.structTy "nghttp3_stream"))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.int .i32) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))), (.ptr (.typedef "nghttp3_stream" (.structTy "nghttp3_stream"))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.int .i32) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))), (.ptr (.typedef "nghttp3_stream" (.structTy "nghttp3_stream"))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "conn_call_reset_stream" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn"))), (.ptr (.typedef "nghttp3_stream" (.structTy "nghttp3_stream"))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.int .i32) P1)) :
    PCMBodyValid prog cfg ext n "nghttp3_conn_reject_stream" Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_reject_stream (nghttp3_conn_reject_stream_inferred_spec prog.tags P0 P1) := by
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

/-- `nghttp3_conn_server_new_versioned`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `conn_new`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_conn_server_new_versioned_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_server_new_versioned.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_server_new_versioned.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1), Val.int IntKind.i32 g.2.2.1,  Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_server_new_versioned.retTy rv⌝

theorem nghttp3_conn_server_new_versioned_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_conn_server_new_versioned" ++ prog.globalEnv).lookup "conn_new" = none)
    (hce0 : enumConst? prog.tags "conn_new" = none)
    (hcp0 : prog.fnProtos "conn_new" = some ((PCMFnSpec.handed [(.ptr (.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn")))), (.int .i32), (.int .i32), (.ptr (.const_ (.typedef "nghttp3_callbacks" (.structTy "nghttp3_callbacks")))), (.int .i32), (.ptr (.const_ (.typedef "nghttp3_settings" (.structTy "nghttp3_settings")))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn")))), (.int .i32), (.int .i32), (.ptr (.const_ (.typedef "nghttp3_callbacks" (.structTy "nghttp3_callbacks")))), (.int .i32), (.ptr (.const_ (.typedef "nghttp3_settings" (.structTy "nghttp3_settings")))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn")))), (.int .i32), (.int .i32), (.ptr (.const_ (.typedef "nghttp3_callbacks" (.structTy "nghttp3_callbacks")))), (.int .i32), (.ptr (.const_ (.typedef "nghttp3_settings" (.structTy "nghttp3_settings")))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "conn_new" (PCMFnSpec.handed [(.ptr (.ptr (.typedef "nghttp3_conn" (.structTy "nghttp3_conn")))), (.int .i32), (.int .i32), (.ptr (.const_ (.typedef "nghttp3_callbacks" (.structTy "nghttp3_callbacks")))), (.int .i32), (.ptr (.const_ (.typedef "nghttp3_settings" (.structTy "nghttp3_settings")))), (.ptr (.const_ (.typedef "nghttp3_mem" (.structTy "nghttp3_mem")))), (.ptr .void)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "nghttp3_conn_server_new_versioned" Nghttp3.Lib.Conn.connTU_fn_nghttp3_conn_server_new_versioned (nghttp3_conn_server_new_versioned_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, b4, o4, b5, o5, b6, o6, gc0⟩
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
  subst _ha2
  subst _ha4
  subst _ha5
  subst _ha6
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_ksl_it_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_ksl_blk_nth_key`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp3_ksl_it_key_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_ksl_it_key.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_ksl_it_key.retTy
  ghost := BlockId × Nat × Frac × Val × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk"))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2 [g.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_ksl_it_key.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk"))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.1)

theorem nghttp3_ksl_it_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_ksl_it_key" ++ prog.globalEnv).lookup "nghttp3_ksl_blk_nth_key" = none)
    (hce0 : enumConst? prog.tags "nghttp3_ksl_blk_nth_key" = none)
    (hcp0 : prog.fnProtos "nghttp3_ksl_blk_nth_key" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk")))), (.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.typedef "nghttp3_ksl_key" .void))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk")))), (.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.typedef "nghttp3_ksl_key" .void))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk")))), (.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.typedef "nghttp3_ksl_key" .void))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_ksl_blk_nth_key" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk")))), (.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.typedef "nghttp3_ksl_key" .void))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_ksl_it") "blk" = some (0, (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_ksl_it") "i" = some (8, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "nghttp3_ksl_it_key" Nghttp3.Lib.Conn.connTU_fn_nghttp3_ksl_it_key (nghttp3_ksl_it_key_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_ksl_range_exclusive_compar`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_max_unsigned_long_int`, `nghttp3_min_unsigned_long_int`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_ksl_range_exclusive_compar_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_ksl_range_exclusive_compar.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_ksl_range_exclusive_compar.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.1 [Val.int IntKind.u64 g.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2 [Val.int IntKind.u64 g.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_ksl_range_exclusive_compar.retTy rv⌝

theorem nghttp3_ksl_range_exclusive_compar_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_ksl_range_exclusive_compar" ++ prog.globalEnv).lookup "nghttp3_max_unsigned_long_int" = none)
    (hce0 : enumConst? prog.tags "nghttp3_max_unsigned_long_int" = none)
    (hcp0 : prog.fnProtos "nghttp3_max_unsigned_long_int" = some ((PCMFnSpec.handed [(.int .u64), (.int .u64)] false (.int .u64) P0).retTy, (PCMFnSpec.handed [(.int .u64), (.int .u64)] false (.int .u64) P0).paramTys, (PCMFnSpec.handed [(.int .u64), (.int .u64)] false (.int .u64) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_max_unsigned_long_int" (PCMFnSpec.handed [(.int .u64), (.int .u64)] false (.int .u64) P0))
    (hcl1 : (prog.fnStatics "nghttp3_ksl_range_exclusive_compar" ++ prog.globalEnv).lookup "nghttp3_min_unsigned_long_int" = none)
    (hce1 : enumConst? prog.tags "nghttp3_min_unsigned_long_int" = none)
    (hcp1 : prog.fnProtos "nghttp3_min_unsigned_long_int" = some ((PCMFnSpec.handed [(.int .u64), (.int .u64)] false (.int .u64) P1).retTy, (PCMFnSpec.handed [(.int .u64), (.int .u64)] false (.int .u64) P1).paramTys, (PCMFnSpec.handed [(.int .u64), (.int .u64)] false (.int .u64) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_min_unsigned_long_int" (PCMFnSpec.handed [(.int .u64), (.int .u64)] false (.int .u64) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_range") "begin" = some (0, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_range") "end" = some (8, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "nghttp3_ksl_range_exclusive_compar" Nghttp3.Lib.Conn.connTU_fn_nghttp3_ksl_range_exclusive_compar (nghttp3_ksl_range_exclusive_compar_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2, v1, v3, gc0, gc1⟩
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

/-- `nghttp3_objalloc_chunk_release`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_opl_push`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_objalloc_chunk_release_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_objalloc_chunk_release.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_objalloc_chunk_release.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 56) : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_objalloc_chunk_release.retTy rv⌝

theorem nghttp3_objalloc_chunk_release_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_objalloc_chunk_release" ++ prog.globalEnv).lookup "nghttp3_opl_push" = none)
    (hce0 : enumConst? prog.tags "nghttp3_opl_push" = none)
    (hcp0 : prog.fnProtos "nghttp3_opl_push" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_opl" (.structTy "nghttp3_opl"))), (.ptr (.typedef "nghttp3_opl_entry" (.structTy "nghttp3_opl_entry")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_opl" (.structTy "nghttp3_opl"))), (.ptr (.typedef "nghttp3_opl_entry" (.structTy "nghttp3_opl_entry")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_opl" (.structTy "nghttp3_opl"))), (.ptr (.typedef "nghttp3_opl_entry" (.structTy "nghttp3_opl_entry")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_opl_push" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_opl" (.structTy "nghttp3_opl"))), (.ptr (.typedef "nghttp3_opl_entry" (.structTy "nghttp3_opl_entry")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_objalloc") "opl" = some (56, (.typedef "nghttp3_opl" (.structTy "nghttp3_opl"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_chunk") "oplent" = some (0, (.typedef "nghttp3_opl_entry" (.structTy "nghttp3_opl_entry")))) :
    PCMBodyValid prog cfg ext n "nghttp3_objalloc_chunk_release" Nghttp3.Lib.Conn.connTU_fn_nghttp3_objalloc_chunk_release (nghttp3_objalloc_chunk_release_inferred_spec prog.tags P0) := by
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

end Nghttp3.Proof.Inferred2.LibConn
