import Libssh2.Code.src.«hostkey.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/hostkey.c`: bodies proved under an inferred footprint

`libssh2_hostkey_hash`, `ssh2_hostkey_methods`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libssh2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libssh2.Proof.Inferred.Hostkey

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libssh2_hostkey_hash`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def libssh2_hostkey_hash_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Libssh2.Hostkey.sourceTU_fn_libssh2_hostkey_hash.params.map (·.ty)
  retTy := Libssh2.Hostkey.sourceTU_fn_libssh2_hostkey_hash.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 268 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 232) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 268) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Hostkey.sourceTU_fn_libssh2_hostkey_hash.retTy rv⌝

theorem libssh2_hostkey_hash_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "server_hostkey_sha1_valid" = some (232, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "server_hostkey_sha1" = some (212, (.array (.int .u8) (some 20))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "server_hostkey_sha256_valid" = some (268, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "server_hostkey_sha256" = some (236, (.array (.int .u8) (some 32)))) :
    PCMBodyValid prog cfg ext n "libssh2_hostkey_hash" Libssh2.Hostkey.sourceTU_fn_libssh2_hostkey_hash (libssh2_hostkey_hash_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssh2_hostkey_methods`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ssh2_hostkey_methods_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := Libssh2.Hostkey.sourceTU_fn_ssh2_hostkey_methods.params.map (·.ty)
  retTy := Libssh2.Hostkey.sourceTU_fn_ssh2_hostkey_methods.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Hostkey.sourceTU_fn_ssh2_hostkey_methods.retTy rv⌝

theorem ssh2_hostkey_methods_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ssh2_hostkey_methods" ++ prog.globalEnv).lookup "hostkey_methods" = some (b0, (.array (.ptr (.const_ (.structTy "hostkey_method"))) (some 13)))) :
    PCMBodyValid prog cfg ext n "ssh2_hostkey_methods" Libssh2.Hostkey.sourceTU_fn_ssh2_hostkey_methods (ssh2_hostkey_methods_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end Libssh2.Proof.Inferred.Hostkey
