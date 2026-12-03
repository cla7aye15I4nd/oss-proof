import Libssh2.Code.src.«sftp.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/sftp.c`: bodies proved under an inferred footprint

`libssh2_sftp_tell`, `libssh2_sftp_tell64`, `sftp_attrsize`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libssh2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libssh2.Proof.Inferred.Sftp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libssh2_sftp_tell`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def libssh2_sftp_tell_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Libssh2.Sftp.sourceTU_fn_libssh2_sftp_tell.params.map (·.ty)
  retTy := Libssh2.Sftp.sourceTU_fn_libssh2_sftp_tell.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4144 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4144) g.2.2.1 (.typedef "libssh2_uint64_t" (.typedef "unsigned long long" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Sftp.sourceTU_fn_libssh2_sftp_tell.retTy rv⌝

theorem libssh2_sftp_tell_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_LIBSSH2_SFTP_HANDLE") "u" = some (4144, (.unionTy "ssh2_sftp_handle_data")))
    (hfl1 : fieldLayout? prog.tags (.unionTy "ssh2_sftp_handle_data") "file" = some (0, (.structTy "ssh2_sftp_handle_file_data")))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssh2_sftp_handle_file_data") "offset" = some (0, (.typedef "libssh2_uint64_t" (.typedef "unsigned long long" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "libssh2_sftp_tell" Libssh2.Sftp.sourceTU_fn_libssh2_sftp_tell (libssh2_sftp_tell_inferred_spec prog.tags) := by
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

/-- `libssh2_sftp_tell64`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def libssh2_sftp_tell64_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Libssh2.Sftp.sourceTU_fn_libssh2_sftp_tell64.params.map (·.ty)
  retTy := Libssh2.Sftp.sourceTU_fn_libssh2_sftp_tell64.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4144 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4144) g.2.2.1 (.typedef "libssh2_uint64_t" (.typedef "unsigned long long" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Sftp.sourceTU_fn_libssh2_sftp_tell64.retTy rv⌝

theorem libssh2_sftp_tell64_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_LIBSSH2_SFTP_HANDLE") "u" = some (4144, (.unionTy "ssh2_sftp_handle_data")))
    (hfl1 : fieldLayout? prog.tags (.unionTy "ssh2_sftp_handle_data") "file" = some (0, (.structTy "ssh2_sftp_handle_file_data")))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssh2_sftp_handle_file_data") "offset" = some (0, (.typedef "libssh2_uint64_t" (.typedef "unsigned long long" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "libssh2_sftp_tell64" Libssh2.Sftp.sourceTU_fn_libssh2_sftp_tell64 (libssh2_sftp_tell64_inferred_spec prog.tags) := by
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

/-- `sftp_attrsize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def sftp_attrsize_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libssh2.Sftp.sourceTU_fn_sftp_attrsize.params.map (·.ty)
  retTy := Libssh2.Sftp.sourceTU_fn_sftp_attrsize.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Sftp.sourceTU_fn_sftp_attrsize.retTy rv⌝

theorem sftp_attrsize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "sftp_attrsize" Libssh2.Sftp.sourceTU_fn_sftp_attrsize (sftp_attrsize_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Libssh2.Proof.Inferred.Sftp
