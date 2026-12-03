import Krb5.Code.src.util.verto.«verto-k5ev.c»
import Krb5.Proof.Inferred.UtilVertoVerto
import Krb5.Proof.Inferred.UtilVertoVertoK5ev
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/util/verto/verto-k5ev.c`: bodies that call functions

`ecb_big_endian`, `ecb_little_endian`, `enable_secure`, `ev_loop`, `ev_loop_count`,
`ev_loop_depth`, `ev_loop_verify`, `ev_realloc_emul`, `ev_sighandler`, `ev_unloop`,
`k5ev_ctx_default`, `k5ev_ctx_del`, `k5ev_ctx_free`, `k5ev_ctx_new`, `k5ev_ctx_reinitialize`,
`k5ev_ctx_run`, `k5ev_ctx_run_once`, `k5ev_embeddable_backends`, `k5ev_feed_fd_event`,
`k5ev_recommended_backends`, `k5ev_suspend`, `poll_destroy`, `select_destroy`,
`verto_default_k5ev`, `verto_new_k5ev`.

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

namespace Krb5.Proof.Inferred2.UtilVertoVertoK5ev

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ecb_big_endian`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ecb_byteorder_helper`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ecb_big_endian_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_big_endian.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_big_endian.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_big_endian.retTy rv⌝

theorem ecb_big_endian_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ecb_big_endian" ++ prog.globalEnv).lookup "ecb_byteorder_helper" = none)
    (hce0 : enumConst? prog.tags "ecb_byteorder_helper" = none)
    (hcp0 : prog.fnProtos "ecb_byteorder_helper" = some ((Krb5.Proof.Inferred.UtilVertoVertoK5ev.ecb_byteorder_helper_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.UtilVertoVertoK5ev.ecb_byteorder_helper_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.UtilVertoVertoK5ev.ecb_byteorder_helper_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ecb_byteorder_helper" (Krb5.Proof.Inferred.UtilVertoVertoK5ev.ecb_byteorder_helper_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ecb_big_endian" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_big_endian (ecb_big_endian_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ecb_little_endian`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ecb_byteorder_helper`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ecb_little_endian_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_little_endian.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_little_endian.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_little_endian.retTy rv⌝

theorem ecb_little_endian_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ecb_little_endian" ++ prog.globalEnv).lookup "ecb_byteorder_helper" = none)
    (hce0 : enumConst? prog.tags "ecb_byteorder_helper" = none)
    (hcp0 : prog.fnProtos "ecb_byteorder_helper" = some ((Krb5.Proof.Inferred.UtilVertoVertoK5ev.ecb_byteorder_helper_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.UtilVertoVertoK5ev.ecb_byteorder_helper_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.UtilVertoVertoK5ev.ecb_byteorder_helper_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ecb_byteorder_helper" (Krb5.Proof.Inferred.UtilVertoVertoK5ev.ecb_byteorder_helper_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ecb_little_endian" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_little_endian (ecb_little_endian_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `enable_secure`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `getuid`, `geteuid`, `getgid`, `getegid`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def enable_secure_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_enable_secure.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_enable_secure.retTy
  ghost := G0 × G1 × G2 × G3
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g.1 [] ∗
    P1 g.2.1 [] ∗
    P2 g.2.2.1 [] ∗
    P3 g.2.2.2 []
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_enable_secure.retTy rv⌝

theorem enable_secure_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp}
    (hcl0 : (prog.fnStatics "enable_secure" ++ prog.globalEnv).lookup "getuid" = none)
    (hce0 : enumConst? prog.tags "getuid" = none)
    (hcp0 : prog.fnProtos "getuid" = some ((PCMFnSpec.handed ([] : List CTy) false (.typedef "__uid_t" (.int .u32)) P0).retTy, (PCMFnSpec.handed ([] : List CTy) false (.typedef "__uid_t" (.int .u32)) P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.typedef "__uid_t" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "getuid" (PCMFnSpec.handed ([] : List CTy) false (.typedef "__uid_t" (.int .u32)) P0))
    (hcl1 : (prog.fnStatics "enable_secure" ++ prog.globalEnv).lookup "geteuid" = none)
    (hce1 : enumConst? prog.tags "geteuid" = none)
    (hcp1 : prog.fnProtos "geteuid" = some ((PCMFnSpec.handed ([] : List CTy) false (.typedef "__uid_t" (.int .u32)) P1).retTy, (PCMFnSpec.handed ([] : List CTy) false (.typedef "__uid_t" (.int .u32)) P1).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.typedef "__uid_t" (.int .u32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "geteuid" (PCMFnSpec.handed ([] : List CTy) false (.typedef "__uid_t" (.int .u32)) P1))
    (hcl2 : (prog.fnStatics "enable_secure" ++ prog.globalEnv).lookup "getgid" = none)
    (hce2 : enumConst? prog.tags "getgid" = none)
    (hcp2 : prog.fnProtos "getgid" = some ((PCMFnSpec.handed ([] : List CTy) false (.typedef "__gid_t" (.int .u32)) P2).retTy, (PCMFnSpec.handed ([] : List CTy) false (.typedef "__gid_t" (.int .u32)) P2).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.typedef "__gid_t" (.int .u32)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "getgid" (PCMFnSpec.handed ([] : List CTy) false (.typedef "__gid_t" (.int .u32)) P2))
    (hcl3 : (prog.fnStatics "enable_secure" ++ prog.globalEnv).lookup "getegid" = none)
    (hce3 : enumConst? prog.tags "getegid" = none)
    (hcp3 : prog.fnProtos "getegid" = some ((PCMFnSpec.handed ([] : List CTy) false (.typedef "__gid_t" (.int .u32)) P3).retTy, (PCMFnSpec.handed ([] : List CTy) false (.typedef "__gid_t" (.int .u32)) P3).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.typedef "__gid_t" (.int .u32)) P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "getegid" (PCMFnSpec.handed ([] : List CTy) false (.typedef "__gid_t" (.int .u32)) P3)) :
    PCMBodyValid prog cfg ext n "enable_secure" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_enable_secure (enable_secure_inferred_spec prog.tags P0 P1 P2 P3) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  pcm_enter
  rcases _g with ⟨gc0, gc1, gc2, gc3⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ev_loop`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5ev_run`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ev_loop_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_loop.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_loop.retTy
  ghost := BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_loop.retTy rv⌝

theorem ev_loop_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ev_loop" ++ prog.globalEnv).lookup "k5ev_run" = none)
    (hce0 : enumConst? prog.tags "k5ev_run" = none)
    (hcp0 : prog.fnProtos "k5ev_run" = some ((PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5ev_run" (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ev_loop" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_loop (ev_loop_inferred_spec prog.tags P0) := by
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

/-- `ev_loop_count`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `k5ev_iteration`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ev_loop_count_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_loop_count.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_loop_count.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 724 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 724) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_loop_count.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 724) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)

theorem ev_loop_count_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ev_loop_count" ++ prog.globalEnv).lookup "k5ev_iteration" = none)
    (hce0 : enumConst? prog.tags "k5ev_iteration" = none)
    (hcp0 : prog.fnProtos "k5ev_iteration" = some ((Krb5.Proof.Inferred.UtilVertoVertoK5ev.k5ev_iteration_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.UtilVertoVertoK5ev.k5ev_iteration_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.UtilVertoVertoK5ev.k5ev_iteration_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5ev_iteration" (Krb5.Proof.Inferred.UtilVertoVertoK5ev.k5ev_iteration_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ev_loop_count" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_loop_count (ev_loop_count_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ev_loop_depth`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `k5ev_depth`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ev_loop_depth_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_loop_depth.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_loop_depth.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 728 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 728) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_loop_depth.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 728) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)

theorem ev_loop_depth_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ev_loop_depth" ++ prog.globalEnv).lookup "k5ev_depth" = none)
    (hce0 : enumConst? prog.tags "k5ev_depth" = none)
    (hcp0 : prog.fnProtos "k5ev_depth" = some ((Krb5.Proof.Inferred.UtilVertoVertoK5ev.k5ev_depth_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.UtilVertoVertoK5ev.k5ev_depth_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.UtilVertoVertoK5ev.k5ev_depth_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5ev_depth" (Krb5.Proof.Inferred.UtilVertoVertoK5ev.k5ev_depth_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ev_loop_depth" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_loop_depth (ev_loop_depth_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ev_loop_verify`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5ev_verify`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ev_loop_verify_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_loop_verify.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_loop_verify.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_loop_verify.retTy rv⌝

theorem ev_loop_verify_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ev_loop_verify" ++ prog.globalEnv).lookup "k5ev_verify" = none)
    (hce0 : enumConst? prog.tags "k5ev_verify" = none)
    (hcp0 : prog.fnProtos "k5ev_verify" = some ((PCMFnSpec.handed [(.ptr (.structTy "ev_loop"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5ev_verify" (PCMFnSpec.handed [(.ptr (.structTy "ev_loop"))] false .void P0)) :
    PCMBodyValid prog cfg ext n "ev_loop_verify" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_loop_verify (ev_loop_verify_inferred_spec prog.tags P0) := by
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

/-- `ev_realloc_emul`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `realloc`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ev_realloc_emul_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_realloc_emul.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_realloc_emul.retTy
  ghost := BlockId × Nat × BitVec 64 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u64 (if IntKind.i64.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int))] ∗
    P1 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_realloc_emul.retTy rv⌝

theorem ev_realloc_emul_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ev_realloc_emul" ++ prog.globalEnv).lookup "realloc" = none)
    (hce0 : enumConst? prog.tags "realloc" = none)
    (hcp0 : prog.fnProtos "realloc" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "realloc" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0))
    (hcl1 : (prog.fnStatics "ev_realloc_emul" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1)) :
    PCMBodyValid prog cfg ext n "ev_realloc_emul" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_realloc_emul (ev_realloc_emul_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0, gc1⟩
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

/-- `ev_sighandler`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5ev_feed_signal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ev_sighandler_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_sighandler.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_sighandler.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .i32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.i32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_sighandler.retTy rv⌝

theorem ev_sighandler_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ev_sighandler" ++ prog.globalEnv).lookup "k5ev_feed_signal" = none)
    (hce0 : enumConst? prog.tags "k5ev_feed_signal" = none)
    (hcp0 : prog.fnProtos "k5ev_feed_signal" = some ((PCMFnSpec.handed [(.int .i32)] false .void P0).retTy, (PCMFnSpec.handed [(.int .i32)] false .void P0).paramTys, (PCMFnSpec.handed [(.int .i32)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5ev_feed_signal" (PCMFnSpec.handed [(.int .i32)] false .void P0)) :
    PCMBodyValid prog cfg ext n "ev_sighandler" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_sighandler (ev_sighandler_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ev_unloop`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `k5ev_break`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ev_unloop_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_unloop.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_unloop.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 192 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 192) (.typedef "volatile" (.typedef "sig_atomic_t" (.typedef "__sig_atomic_t" (.int .i32))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_unloop.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 192) (.typedef "volatile" (.typedef "sig_atomic_t" (.typedef "__sig_atomic_t" (.int .i32))))

theorem ev_unloop_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ev_unloop" ++ prog.globalEnv).lookup "k5ev_break" = none)
    (hce0 : enumConst? prog.tags "k5ev_break" = none)
    (hcp0 : prog.fnProtos "k5ev_break" = some ((Krb5.Proof.Inferred.UtilVertoVertoK5ev.k5ev_break_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.UtilVertoVertoK5ev.k5ev_break_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.UtilVertoVertoK5ev.k5ev_break_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5ev_break" (Krb5.Proof.Inferred.UtilVertoVertoK5ev.k5ev_break_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ev_unloop" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_unloop (ev_unloop_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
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

/-- `k5ev_ctx_default`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5ev_default_loop`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5ev_ctx_default_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_default.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_default.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g [ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_default.retTy rv⌝

theorem k5ev_ctx_default_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5ev_ctx_default" ++ prog.globalEnv).lookup "k5ev_default_loop" = none)
    (hce0 : enumConst? prog.tags "k5ev_default_loop" = none)
    (hcp0 : prog.fnProtos "k5ev_default_loop" = some ((PCMFnSpec.handed [(.int .u32)] false (.ptr (.structTy "ev_loop")) P0).retTy, (PCMFnSpec.handed [(.int .u32)] false (.ptr (.structTy "ev_loop")) P0).paramTys, (PCMFnSpec.handed [(.int .u32)] false (.ptr (.structTy "ev_loop")) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5ev_default_loop" (PCMFnSpec.handed [(.int .u32)] false (.ptr (.structTy "ev_loop")) P0))
    (hen0 : enumConst? prog.tags "EVFLAG_AUTO" = some 0)
    (hgl0 : (prog.fnStatics "k5ev_ctx_default" ++ prog.globalEnv).lookup "EVFLAG_AUTO" = none) :
    PCMBodyValid prog cfg ext n "k5ev_ctx_default" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_default (k5ev_ctx_default_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5ev_ctx_del`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `verto_get_type`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
No specification is known here for `k5ev_io_stop`, `free`, `k5ev_timer_stop`, `k5ev_idle_stop`, `k5ev_signal_stop`, `k5ev_child_stop`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5ev_ctx_del_inferred_spec (tags : TypeEnv) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) {G4 : Type} (P4 : G4 → List Val → PProp) {G5 : Type} (P5 : G5 → List Val → PProp) {G6 : Type} (P6 : G6 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_del.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_del.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G1 × G2 × G3 × G4 × G5 × G6
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.typedef "verto_ev_type" (.int .u32)) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    P1 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P3 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P4 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P5 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P6 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_del.retTy rv⌝

theorem k5ev_ctx_del_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp} {G4 : Type} {P4 : G4 → List Val → PProp} {G5 : Type} {P5 : G5 → List Val → PProp} {G6 : Type} {P6 : G6 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5ev_ctx_del" ++ prog.globalEnv).lookup "verto_get_type" = none)
    (hce0 : enumConst? prog.tags "verto_get_type" = none)
    (hcp0 : prog.fnProtos "verto_get_type" = some ((Krb5.Proof.Inferred.UtilVertoVerto.verto_get_type_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.UtilVertoVerto.verto_get_type_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.UtilVertoVerto.verto_get_type_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "verto_get_type" (Krb5.Proof.Inferred.UtilVertoVerto.verto_get_type_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "k5ev_ctx_del" ++ prog.globalEnv).lookup "k5ev_io_stop" = none)
    (hce1 : enumConst? prog.tags "k5ev_io_stop" = none)
    (hcp1 : prog.fnProtos "k5ev_io_stop" = some ((PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.ptr (.typedef "ev_io" (.structTy "ev_io")))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.ptr (.typedef "ev_io" (.structTy "ev_io")))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.ptr (.typedef "ev_io" (.structTy "ev_io")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "k5ev_io_stop" (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.ptr (.typedef "ev_io" (.structTy "ev_io")))] false .void P1))
    (hcl2 : (prog.fnStatics "k5ev_ctx_del" ++ prog.globalEnv).lookup "free" = none)
    (hce2 : enumConst? prog.tags "free" = none)
    (hcp2 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P2).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P2))
    (hcl3 : (prog.fnStatics "k5ev_ctx_del" ++ prog.globalEnv).lookup "k5ev_timer_stop" = none)
    (hce3 : enumConst? prog.tags "k5ev_timer_stop" = none)
    (hcp3 : prog.fnProtos "k5ev_timer_stop" = some ((PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.ptr (.typedef "ev_timer" (.structTy "ev_timer")))] false .void P3).retTy, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.ptr (.typedef "ev_timer" (.structTy "ev_timer")))] false .void P3).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.ptr (.typedef "ev_timer" (.structTy "ev_timer")))] false .void P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "k5ev_timer_stop" (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.ptr (.typedef "ev_timer" (.structTy "ev_timer")))] false .void P3))
    (hcl4 : (prog.fnStatics "k5ev_ctx_del" ++ prog.globalEnv).lookup "k5ev_idle_stop" = none)
    (hce4 : enumConst? prog.tags "k5ev_idle_stop" = none)
    (hcp4 : prog.fnProtos "k5ev_idle_stop" = some ((PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.ptr (.typedef "ev_idle" (.structTy "ev_idle")))] false .void P4).retTy, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.ptr (.typedef "ev_idle" (.structTy "ev_idle")))] false .void P4).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.ptr (.typedef "ev_idle" (.structTy "ev_idle")))] false .void P4).variadic))
    (hcv4 : ∀ i, PCMFnValid prog cfg ext i "k5ev_idle_stop" (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.ptr (.typedef "ev_idle" (.structTy "ev_idle")))] false .void P4))
    (hcl5 : (prog.fnStatics "k5ev_ctx_del" ++ prog.globalEnv).lookup "k5ev_signal_stop" = none)
    (hce5 : enumConst? prog.tags "k5ev_signal_stop" = none)
    (hcp5 : prog.fnProtos "k5ev_signal_stop" = some ((PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.ptr (.typedef "ev_signal" (.structTy "ev_signal")))] false .void P5).retTy, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.ptr (.typedef "ev_signal" (.structTy "ev_signal")))] false .void P5).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.ptr (.typedef "ev_signal" (.structTy "ev_signal")))] false .void P5).variadic))
    (hcv5 : ∀ i, PCMFnValid prog cfg ext i "k5ev_signal_stop" (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.ptr (.typedef "ev_signal" (.structTy "ev_signal")))] false .void P5))
    (hcl6 : (prog.fnStatics "k5ev_ctx_del" ++ prog.globalEnv).lookup "k5ev_child_stop" = none)
    (hce6 : enumConst? prog.tags "k5ev_child_stop" = none)
    (hcp6 : prog.fnProtos "k5ev_child_stop" = some ((PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.ptr (.typedef "ev_child" (.structTy "ev_child")))] false .void P6).retTy, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.ptr (.typedef "ev_child" (.structTy "ev_child")))] false .void P6).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.ptr (.typedef "ev_child" (.structTy "ev_child")))] false .void P6).variadic))
    (hcv6 : ∀ i, PCMFnValid prog cfg ext i "k5ev_child_stop" (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.ptr (.typedef "ev_child" (.structTy "ev_child")))] false .void P6)) :
    PCMBodyValid prog cfg ext n "k5ev_ctx_del" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_del (k5ev_ctx_del_inferred_spec prog.tags P1 P2 P3 P4 P5 P6) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  have _hcv4 := hcv4 n
  have _hcv5 := hcv5 n
  have _hcv6 := hcv6 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, gc0, gc1, gc2, gc3, gc4, gc5⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5ev_ctx_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5ev_default_loop`, `k5ev_loop_destroy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5ev_ctx_free_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_free.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_free.retTy
  ghost := BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.1 [ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))] ∗
    P1 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_free.retTy rv⌝

theorem k5ev_ctx_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5ev_ctx_free" ++ prog.globalEnv).lookup "k5ev_default_loop" = none)
    (hce0 : enumConst? prog.tags "k5ev_default_loop" = none)
    (hcp0 : prog.fnProtos "k5ev_default_loop" = some ((PCMFnSpec.handed [(.int .u32)] false (.ptr (.structTy "ev_loop")) P0).retTy, (PCMFnSpec.handed [(.int .u32)] false (.ptr (.structTy "ev_loop")) P0).paramTys, (PCMFnSpec.handed [(.int .u32)] false (.ptr (.structTy "ev_loop")) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5ev_default_loop" (PCMFnSpec.handed [(.int .u32)] false (.ptr (.structTy "ev_loop")) P0))
    (hcl1 : (prog.fnStatics "k5ev_ctx_free" ++ prog.globalEnv).lookup "k5ev_loop_destroy" = none)
    (hce1 : enumConst? prog.tags "k5ev_loop_destroy" = none)
    (hcp1 : prog.fnProtos "k5ev_loop_destroy" = some ((PCMFnSpec.handed [(.ptr (.structTy "ev_loop"))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop"))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop"))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "k5ev_loop_destroy" (PCMFnSpec.handed [(.ptr (.structTy "ev_loop"))] false .void P1)) :
    PCMBodyValid prog cfg ext n "k5ev_ctx_free" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_free (k5ev_ctx_free_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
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

/-- `k5ev_ctx_new`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5ev_loop_new`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5ev_ctx_new_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_new.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_new.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g [ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_new.retTy rv⌝

theorem k5ev_ctx_new_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5ev_ctx_new" ++ prog.globalEnv).lookup "k5ev_loop_new" = none)
    (hce0 : enumConst? prog.tags "k5ev_loop_new" = none)
    (hcp0 : prog.fnProtos "k5ev_loop_new" = some ((PCMFnSpec.handed [(.int .u32)] false (.ptr (.structTy "ev_loop")) P0).retTy, (PCMFnSpec.handed [(.int .u32)] false (.ptr (.structTy "ev_loop")) P0).paramTys, (PCMFnSpec.handed [(.int .u32)] false (.ptr (.structTy "ev_loop")) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5ev_loop_new" (PCMFnSpec.handed [(.int .u32)] false (.ptr (.structTy "ev_loop")) P0))
    (hen0 : enumConst? prog.tags "EVFLAG_AUTO" = some 0)
    (hgl0 : (prog.fnStatics "k5ev_ctx_new" ++ prog.globalEnv).lookup "EVFLAG_AUTO" = none) :
    PCMBodyValid prog cfg ext n "k5ev_ctx_new" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_new (k5ev_ctx_new_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5ev_ctx_reinitialize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `k5ev_loop_fork`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5ev_ctx_reinitialize_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_reinitialize.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_reinitialize.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 308 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 308) (.int .i8)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_reinitialize.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 308) (.int .i8)

theorem k5ev_ctx_reinitialize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "k5ev_ctx_reinitialize" ++ prog.globalEnv).lookup "k5ev_loop_fork" = none)
    (hce0 : enumConst? prog.tags "k5ev_loop_fork" = none)
    (hcp0 : prog.fnProtos "k5ev_loop_fork" = some ((Krb5.Proof.Inferred.UtilVertoVertoK5ev.k5ev_loop_fork_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.UtilVertoVertoK5ev.k5ev_loop_fork_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.UtilVertoVertoK5ev.k5ev_loop_fork_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5ev_loop_fork" (Krb5.Proof.Inferred.UtilVertoVertoK5ev.k5ev_loop_fork_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "k5ev_ctx_reinitialize" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_reinitialize (k5ev_ctx_reinitialize_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5ev_ctx_run`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5ev_run`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5ev_ctx_run_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_run.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_run.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_run.retTy rv⌝

theorem k5ev_ctx_run_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5ev_ctx_run" ++ prog.globalEnv).lookup "k5ev_run" = none)
    (hce0 : enumConst? prog.tags "k5ev_run" = none)
    (hcp0 : prog.fnProtos "k5ev_run" = some ((PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5ev_run" (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "k5ev_ctx_run" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_run (k5ev_ctx_run_inferred_spec prog.tags P0) := by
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

/-- `k5ev_ctx_run_once`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5ev_run`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5ev_ctx_run_once_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_run_once.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_run_once.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt 32 2)]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_run_once.retTy rv⌝

theorem k5ev_ctx_run_once_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5ev_ctx_run_once" ++ prog.globalEnv).lookup "k5ev_run" = none)
    (hce0 : enumConst? prog.tags "k5ev_run" = none)
    (hcp0 : prog.fnProtos "k5ev_run" = some ((PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5ev_run" (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.int .i32)] false (.int .i32) P0))
    (hen0 : enumConst? prog.tags "EVRUN_ONCE" = some 2)
    (hgl0 : (prog.fnStatics "k5ev_ctx_run_once" ++ prog.globalEnv).lookup "EVRUN_ONCE" = none) :
    PCMBodyValid prog cfg ext n "k5ev_ctx_run_once" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ctx_run_once (k5ev_ctx_run_once_inferred_spec prog.tags P0) := by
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

/-- `k5ev_embeddable_backends`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ev_linux_version`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5ev_embeddable_backends_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_embeddable_backends.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_embeddable_backends.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g []
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_embeddable_backends.retTy rv⌝

theorem k5ev_embeddable_backends_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5ev_embeddable_backends" ++ prog.globalEnv).lookup "ev_linux_version" = none)
    (hce0 : enumConst? prog.tags "ev_linux_version" = none)
    (hcp0 : prog.fnProtos "ev_linux_version" = some ((PCMFnSpec.handed ([] : List CTy) false (.int .u32) P0).retTy, (PCMFnSpec.handed ([] : List CTy) false (.int .u32) P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.int .u32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ev_linux_version" (PCMFnSpec.handed ([] : List CTy) false (.int .u32) P0))
    (hen0 : enumConst? prog.tags "EVBACKEND_EPOLL" = some 4)
    (hgl0 : (prog.fnStatics "k5ev_embeddable_backends" ++ prog.globalEnv).lookup "EVBACKEND_EPOLL" = none)
    (hen1 : enumConst? prog.tags "EVBACKEND_KQUEUE" = some 8)
    (hgl1 : (prog.fnStatics "k5ev_embeddable_backends" ++ prog.globalEnv).lookup "EVBACKEND_KQUEUE" = none)
    (hen2 : enumConst? prog.tags "EVBACKEND_PORT" = some 32)
    (hgl2 : (prog.fnStatics "k5ev_embeddable_backends" ++ prog.globalEnv).lookup "EVBACKEND_PORT" = none) :
    PCMBodyValid prog cfg ext n "k5ev_embeddable_backends" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_embeddable_backends (k5ev_embeddable_backends_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5ev_feed_fd_event`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `fd_event_nocheck`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5ev_feed_fd_event_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_feed_fd_event.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_feed_fd_event.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .i32 g.2.2.2.1] ∧ g.2.1 + 232 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 232) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1, Val.int IntKind.i32 g.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_feed_fd_event.retTy rv⌝

theorem k5ev_feed_fd_event_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5ev_feed_fd_event" ++ prog.globalEnv).lookup "fd_event_nocheck" = none)
    (hce0 : enumConst? prog.tags "fd_event_nocheck" = none)
    (hcp0 : prog.fnProtos "fd_event_nocheck" = some ((PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.int .i32), (.int .i32)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.int .i32), (.int .i32)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.int .i32), (.int .i32)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "fd_event_nocheck" (PCMFnSpec.handed [(.ptr (.structTy "ev_loop")), (.int .i32), (.int .i32)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ev_loop") "anfdmax" = some (232, (.int .i32))) :
    PCMBodyValid prog cfg ext n "k5ev_feed_fd_event" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_feed_fd_event (k5ev_feed_fd_event_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, q, v0, gc0⟩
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

/-- `k5ev_recommended_backends`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5ev_supported_backends`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5ev_recommended_backends_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_recommended_backends.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_recommended_backends.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g []
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_recommended_backends.retTy rv⌝

theorem k5ev_recommended_backends_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5ev_recommended_backends" ++ prog.globalEnv).lookup "k5ev_supported_backends" = none)
    (hce0 : enumConst? prog.tags "k5ev_supported_backends" = none)
    (hcp0 : prog.fnProtos "k5ev_supported_backends" = some ((PCMFnSpec.handed ([] : List CTy) false (.int .u32) P0).retTy, (PCMFnSpec.handed ([] : List CTy) false (.int .u32) P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.int .u32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5ev_supported_backends" (PCMFnSpec.handed ([] : List CTy) false (.int .u32) P0))
    (hen0 : enumConst? prog.tags "EVBACKEND_KQUEUE" = some 8)
    (hgl0 : (prog.fnStatics "k5ev_recommended_backends" ++ prog.globalEnv).lookup "EVBACKEND_KQUEUE" = none) :
    PCMBodyValid prog cfg ext n "k5ev_recommended_backends" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_recommended_backends (k5ev_recommended_backends_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5ev_suspend`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5ev_now_update`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5ev_suspend_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_suspend.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_suspend.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_suspend.retTy rv⌝

theorem k5ev_suspend_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5ev_suspend" ++ prog.globalEnv).lookup "k5ev_now_update" = none)
    (hce0 : enumConst? prog.tags "k5ev_now_update" = none)
    (hcp0 : prog.fnProtos "k5ev_now_update" = some ((PCMFnSpec.handed [(.ptr (.structTy "ev_loop"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "ev_loop"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5ev_now_update" (PCMFnSpec.handed [(.ptr (.structTy "ev_loop"))] false .void P0)) :
    PCMBodyValid prog cfg ext n "k5ev_suspend" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_suspend (k5ev_suspend_inferred_spec prog.tags P0) := by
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

/-- `poll_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ev_realloc`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def poll_destroy_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_poll_destroy.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_poll_destroy.retTy
  ghost := BlockId × Nat × Frac × Val × Val × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 368 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 352) g.2.2.1 (.ptr (.structTy "pollfd")) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 368) g.2.2.1 (.ptr (.int .i32)) g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.1 [g.2.2.2.2.1,  ofIntCast IntKind.i64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))] ∗
    P0 g.2.2.2.2.2.2 [g.2.2.2.1,  ofIntCast IntKind.i64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_poll_destroy.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 352) g.2.2.1 (.ptr (.structTy "pollfd")) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 368) g.2.2.1 (.ptr (.int .i32)) g.2.2.2.2.1

theorem poll_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "poll_destroy" ++ prog.globalEnv).lookup "ev_realloc" = none)
    (hce0 : enumConst? prog.tags "ev_realloc" = none)
    (hcp0 : prog.fnProtos "ev_realloc" = some ((PCMFnSpec.handed [(.ptr .void), (.int .i64)] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.int .i64)] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.int .i64)] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ev_realloc" (PCMFnSpec.handed [(.ptr .void), (.int .i64)] false (.ptr .void) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ev_loop") "pollidxs" = some (368, (.ptr (.int .i32))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ev_loop") "polls" = some (352, (.ptr (.structTy "pollfd")))) :
    PCMBodyValid prog cfg ext n "poll_destroy" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_poll_destroy (poll_destroy_inferred_spec prog.tags P0) := by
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

/-- `select_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ev_realloc`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def select_destroy_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_select_destroy.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_select_destroy.retTy
  ghost := BlockId × Nat × Frac × Val × Val × Val × Val × G0 × G0 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 336 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 312) g.2.2.1 (.ptr .void) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 320) g.2.2.1 (.ptr .void) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 328) g.2.2.1 (.ptr .void) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 336) g.2.2.1 (.ptr .void) g.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.1 [g.2.2.2.1,  ofIntCast IntKind.i64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.1,  ofIntCast IntKind.i64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.1,  ofIntCast IntKind.i64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.1,  ofIntCast IntKind.i64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_select_destroy.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 312) g.2.2.1 (.ptr .void) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 320) g.2.2.1 (.ptr .void) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 328) g.2.2.1 (.ptr .void) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 336) g.2.2.1 (.ptr .void) g.2.2.2.2.2.2.1

theorem select_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "select_destroy" ++ prog.globalEnv).lookup "ev_realloc" = none)
    (hce0 : enumConst? prog.tags "ev_realloc" = none)
    (hcp0 : prog.fnProtos "ev_realloc" = some ((PCMFnSpec.handed [(.ptr .void), (.int .i64)] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.int .i64)] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.int .i64)] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ev_realloc" (PCMFnSpec.handed [(.ptr .void), (.int .i64)] false (.ptr .void) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ev_loop") "vec_ri" = some (312, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ev_loop") "vec_ro" = some (320, (.ptr .void)))
    (hfl2 : fieldLayout? prog.tags (.structTy "ev_loop") "vec_wi" = some (328, (.ptr .void)))
    (hfl3 : fieldLayout? prog.tags (.structTy "ev_loop") "vec_wo" = some (336, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "select_destroy" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_select_destroy (select_destroy_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2, v3, gc0, gc1, gc2, gc3⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `verto_default_k5ev`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `verto_convert_module`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def verto_default_k5ev_inferred_spec (_tags : TypeEnv) (b0 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_verto_default_k5ev.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_verto_default_k5ev.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g [Val.ptr b0 0, Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_verto_default_k5ev.retTy rv⌝

theorem verto_default_k5ev_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "verto_default_k5ev" ++ prog.globalEnv).lookup "verto_convert_module" = none)
    (hce0 : enumConst? prog.tags "verto_convert_module" = none)
    (hcp0 : prog.fnProtos "verto_convert_module" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "verto_module" (.anonStruct [("vers", (.int .u32)), ("name", (.ptr (.const_ (.int .i8)))), ("symb", (.ptr (.const_ (.int .i8)))), ("types", (.typedef "verto_ev_type" (.int .u32))), ("funcs", (.ptr (.typedef "verto_ctx_funcs" (.anonStruct [("ctx_new", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] false)), ("ctx_default", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] false)), ("ctx_free", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run_once", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_break", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_reinitialize", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_set_flags", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false)), ("ctx_add", (.fnPtr (.ptr (.typedef "verto_mod_ev" .void)) [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_ev_flag" (.int .u32)))] false)), ("ctx_del", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false))]))))])))), (.int .i32), (.ptr (.typedef "verto_mod_ctx" .void))] false (.ptr (.typedef "verto_ctx" (.structTy "verto_ctx"))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "verto_module" (.anonStruct [("vers", (.int .u32)), ("name", (.ptr (.const_ (.int .i8)))), ("symb", (.ptr (.const_ (.int .i8)))), ("types", (.typedef "verto_ev_type" (.int .u32))), ("funcs", (.ptr (.typedef "verto_ctx_funcs" (.anonStruct [("ctx_new", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] false)), ("ctx_default", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] false)), ("ctx_free", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run_once", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_break", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_reinitialize", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_set_flags", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false)), ("ctx_add", (.fnPtr (.ptr (.typedef "verto_mod_ev" .void)) [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_ev_flag" (.int .u32)))] false)), ("ctx_del", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false))]))))])))), (.int .i32), (.ptr (.typedef "verto_mod_ctx" .void))] false (.ptr (.typedef "verto_ctx" (.structTy "verto_ctx"))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "verto_module" (.anonStruct [("vers", (.int .u32)), ("name", (.ptr (.const_ (.int .i8)))), ("symb", (.ptr (.const_ (.int .i8)))), ("types", (.typedef "verto_ev_type" (.int .u32))), ("funcs", (.ptr (.typedef "verto_ctx_funcs" (.anonStruct [("ctx_new", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] false)), ("ctx_default", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] false)), ("ctx_free", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run_once", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_break", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_reinitialize", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_set_flags", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false)), ("ctx_add", (.fnPtr (.ptr (.typedef "verto_mod_ev" .void)) [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_ev_flag" (.int .u32)))] false)), ("ctx_del", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false))]))))])))), (.int .i32), (.ptr (.typedef "verto_mod_ctx" .void))] false (.ptr (.typedef "verto_ctx" (.structTy "verto_ctx"))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "verto_convert_module" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "verto_module" (.anonStruct [("vers", (.int .u32)), ("name", (.ptr (.const_ (.int .i8)))), ("symb", (.ptr (.const_ (.int .i8)))), ("types", (.typedef "verto_ev_type" (.int .u32))), ("funcs", (.ptr (.typedef "verto_ctx_funcs" (.anonStruct [("ctx_new", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] false)), ("ctx_default", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] false)), ("ctx_free", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run_once", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_break", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_reinitialize", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_set_flags", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false)), ("ctx_add", (.fnPtr (.ptr (.typedef "verto_mod_ev" .void)) [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_ev_flag" (.int .u32)))] false)), ("ctx_del", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false))]))))])))), (.int .i32), (.ptr (.typedef "verto_mod_ctx" .void))] false (.ptr (.typedef "verto_ctx" (.structTy "verto_ctx"))) P0))
    (hgv0 : (prog.fnStatics "verto_default_k5ev" ++ prog.globalEnv).lookup "verto_module_table_k5ev" = some (b0, (.typedef "verto_module" (.anonStruct [("vers", (.int .u32)), ("name", (.ptr (.const_ (.int .i8)))), ("symb", (.ptr (.const_ (.int .i8)))), ("types", (.typedef "verto_ev_type" (.int .u32))), ("funcs", (.ptr (.typedef "verto_ctx_funcs" (.anonStruct [("ctx_new", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] false)), ("ctx_default", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] false)), ("ctx_free", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run_once", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_break", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_reinitialize", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_set_flags", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false)), ("ctx_add", (.fnPtr (.ptr (.typedef "verto_mod_ev" .void)) [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_ev_flag" (.int .u32)))] false)), ("ctx_del", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false))]))))])))) :
    PCMBodyValid prog cfg ext n "verto_default_k5ev" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_verto_default_k5ev (verto_default_k5ev_inferred_spec prog.tags b0 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `verto_new_k5ev`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `verto_convert_module`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def verto_new_k5ev_inferred_spec (_tags : TypeEnv) (b0 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_verto_new_k5ev.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_verto_new_k5ev.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g [Val.ptr b0 0, Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_verto_new_k5ev.retTy rv⌝

theorem verto_new_k5ev_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "verto_new_k5ev" ++ prog.globalEnv).lookup "verto_convert_module" = none)
    (hce0 : enumConst? prog.tags "verto_convert_module" = none)
    (hcp0 : prog.fnProtos "verto_convert_module" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "verto_module" (.anonStruct [("vers", (.int .u32)), ("name", (.ptr (.const_ (.int .i8)))), ("symb", (.ptr (.const_ (.int .i8)))), ("types", (.typedef "verto_ev_type" (.int .u32))), ("funcs", (.ptr (.typedef "verto_ctx_funcs" (.anonStruct [("ctx_new", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] false)), ("ctx_default", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] false)), ("ctx_free", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run_once", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_break", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_reinitialize", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_set_flags", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false)), ("ctx_add", (.fnPtr (.ptr (.typedef "verto_mod_ev" .void)) [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_ev_flag" (.int .u32)))] false)), ("ctx_del", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false))]))))])))), (.int .i32), (.ptr (.typedef "verto_mod_ctx" .void))] false (.ptr (.typedef "verto_ctx" (.structTy "verto_ctx"))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "verto_module" (.anonStruct [("vers", (.int .u32)), ("name", (.ptr (.const_ (.int .i8)))), ("symb", (.ptr (.const_ (.int .i8)))), ("types", (.typedef "verto_ev_type" (.int .u32))), ("funcs", (.ptr (.typedef "verto_ctx_funcs" (.anonStruct [("ctx_new", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] false)), ("ctx_default", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] false)), ("ctx_free", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run_once", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_break", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_reinitialize", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_set_flags", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false)), ("ctx_add", (.fnPtr (.ptr (.typedef "verto_mod_ev" .void)) [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_ev_flag" (.int .u32)))] false)), ("ctx_del", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false))]))))])))), (.int .i32), (.ptr (.typedef "verto_mod_ctx" .void))] false (.ptr (.typedef "verto_ctx" (.structTy "verto_ctx"))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "verto_module" (.anonStruct [("vers", (.int .u32)), ("name", (.ptr (.const_ (.int .i8)))), ("symb", (.ptr (.const_ (.int .i8)))), ("types", (.typedef "verto_ev_type" (.int .u32))), ("funcs", (.ptr (.typedef "verto_ctx_funcs" (.anonStruct [("ctx_new", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] false)), ("ctx_default", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] false)), ("ctx_free", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run_once", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_break", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_reinitialize", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_set_flags", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false)), ("ctx_add", (.fnPtr (.ptr (.typedef "verto_mod_ev" .void)) [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_ev_flag" (.int .u32)))] false)), ("ctx_del", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false))]))))])))), (.int .i32), (.ptr (.typedef "verto_mod_ctx" .void))] false (.ptr (.typedef "verto_ctx" (.structTy "verto_ctx"))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "verto_convert_module" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "verto_module" (.anonStruct [("vers", (.int .u32)), ("name", (.ptr (.const_ (.int .i8)))), ("symb", (.ptr (.const_ (.int .i8)))), ("types", (.typedef "verto_ev_type" (.int .u32))), ("funcs", (.ptr (.typedef "verto_ctx_funcs" (.anonStruct [("ctx_new", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] false)), ("ctx_default", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] false)), ("ctx_free", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run_once", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_break", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_reinitialize", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_set_flags", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false)), ("ctx_add", (.fnPtr (.ptr (.typedef "verto_mod_ev" .void)) [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_ev_flag" (.int .u32)))] false)), ("ctx_del", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false))]))))])))), (.int .i32), (.ptr (.typedef "verto_mod_ctx" .void))] false (.ptr (.typedef "verto_ctx" (.structTy "verto_ctx"))) P0))
    (hgv0 : (prog.fnStatics "verto_new_k5ev" ++ prog.globalEnv).lookup "verto_module_table_k5ev" = some (b0, (.typedef "verto_module" (.anonStruct [("vers", (.int .u32)), ("name", (.ptr (.const_ (.int .i8)))), ("symb", (.ptr (.const_ (.int .i8)))), ("types", (.typedef "verto_ev_type" (.int .u32))), ("funcs", (.ptr (.typedef "verto_ctx_funcs" (.anonStruct [("ctx_new", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] false)), ("ctx_default", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] false)), ("ctx_free", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run_once", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_break", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_reinitialize", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_set_flags", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false)), ("ctx_add", (.fnPtr (.ptr (.typedef "verto_mod_ev" .void)) [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_ev_flag" (.int .u32)))] false)), ("ctx_del", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false))]))))])))) :
    PCMBodyValid prog cfg ext n "verto_new_k5ev" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_verto_new_k5ev (verto_new_k5ev_inferred_spec prog.tags b0 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

end Krb5.Proof.Inferred2.UtilVertoVertoK5ev
