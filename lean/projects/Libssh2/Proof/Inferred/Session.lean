import Libssh2.Code.src.«session.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/session.c`: bodies proved under an inferred footprint

`libssh2_session_abstract`, `libssh2_session_banner_get`, `libssh2_session_flag`,
`libssh2_session_set_timeout`, `session_poll_channel_write`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libssh2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libssh2.Proof.Inferred.Session

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libssh2_session_abstract`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def libssh2_session_abstract_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libssh2.Session.sourceTU_fn_libssh2_session_abstract.params.map (·.ty)
  retTy := Libssh2.Session.sourceTU_fn_libssh2_session_abstract.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Session.sourceTU_fn_libssh2_session_abstract.retTy rv⌝

theorem libssh2_session_abstract_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "abstract" = some (0, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "libssh2_session_abstract" Libssh2.Session.sourceTU_fn_libssh2_session_abstract (libssh2_session_abstract_inferred_spec prog.tags) := by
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

/-- `libssh2_session_banner_get`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def libssh2_session_banner_get_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Libssh2.Session.sourceTU_fn_libssh2_session_banner_get.params.map (·.ty)
  retTy := Libssh2.Session.sourceTU_fn_libssh2_session_banner_get.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 296 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 296) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Session.sourceTU_fn_libssh2_session_banner_get.retTy rv⌝

theorem libssh2_session_banner_get_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "remote" = some (296, (.structTy "endpoint_data")))
    (hfl1 : fieldLayout? prog.tags (.structTy "endpoint_data") "banner" = some (0, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "libssh2_session_banner_get" Libssh2.Session.sourceTU_fn_libssh2_session_banner_get (libssh2_session_banner_get_inferred_spec prog.tags) := by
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

/-- `libssh2_session_flag`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def libssh2_session_flag_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Libssh2.Session.sourceTU_fn_libssh2_session_flag.params.map (·.ty)
  retTy := Libssh2.Session.sourceTU_fn_libssh2_session_flag.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .i32 g.2.2.2] ∧ g.2.1 + 140 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 132) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 136) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 140) (.int .i32)
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Session.sourceTU_fn_libssh2_session_flag.retTy rv⌝

theorem libssh2_session_flag_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "flag" = some (132, (.structTy "flags")))
    (hfl1 : fieldLayout? prog.tags (.structTy "flags") "sigpipe" = some (0, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "flags") "compress" = some (4, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "flags") "quote_paths" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "libssh2_session_flag" Libssh2.Session.sourceTU_fn_libssh2_session_flag (libssh2_session_flag_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libssh2_session_set_timeout`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def libssh2_session_set_timeout_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Libssh2.Session.sourceTU_fn_libssh2_session_set_timeout.params.map (·.ty)
  retTy := Libssh2.Session.sourceTU_fn_libssh2_session_set_timeout.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2] ∧ g.2.1 + 176 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 176) (.int .i64)
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Session.sourceTU_fn_libssh2_session_set_timeout.retTy rv⌝

theorem libssh2_session_set_timeout_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "api_timeout_ms" = some (176, (.int .i64))) :
    PCMBodyValid prog cfg ext n "libssh2_session_set_timeout" Libssh2.Session.sourceTU_fn_libssh2_session_set_timeout (libssh2_session_set_timeout_inferred_spec prog.tags) := by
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

/-- `session_poll_channel_write`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def session_poll_channel_write_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Libssh2.Session.sourceTU_fn_session_poll_channel_write.params.map (·.ty)
  retTy := Libssh2.Session.sourceTU_fn_session_poll_channel_write.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Session.sourceTU_fn_session_poll_channel_write.retTy rv⌝

theorem session_poll_channel_write_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_LIBSSH2_CHANNEL") "local" = some (56, (.structTy "channel_data")))
    (hfl1 : fieldLayout? prog.tags (.structTy "channel_data") "window_size" = some (8, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "session_poll_channel_write" Libssh2.Session.sourceTU_fn_session_poll_channel_write (session_poll_channel_write_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Libssh2.Proof.Inferred.Session
