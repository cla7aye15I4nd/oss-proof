import OpenSSL.Code.crypto.evp.«bio_b64.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/evp/bio_b64.c`: bodies proved under an inferred footprint

`BIO_f_base64`, `b64_write_pending`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEvpBioB64

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_f_base64`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BIO_f_base64_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.BioB64.sourceTU_fn_BIO_f_base64.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.BioB64.sourceTU_fn_BIO_f_base64.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.BioB64.sourceTU_fn_BIO_f_base64.retTy rv⌝

theorem BIO_f_base64_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "BIO_f_base64" ++ prog.globalEnv).lookup "methods_b64" = some (b0, (.const_ (.typedef "BIO_METHOD" (.structTy "bio_method_st"))))) :
    PCMBodyValid prog cfg ext n "BIO_f_base64" OpenSSL.CryptoEvp.BioB64.sourceTU_fn_BIO_f_base64 (BIO_f_base64_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `b64_write_pending`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def b64_write_pending_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.BioB64.sourceTU_fn_b64_write_pending.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.BioB64.sourceTU_fn_b64_write_pending.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2592 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2584) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2592) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.BioB64.sourceTU_fn_b64_write_pending.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2584) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2592) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2)

theorem b64_write_pending_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "b64_struct") "encoded_len" = some (2584, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "b64_struct") "encoded_off" = some (2592, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "b64_struct") "buf_len" = some (0, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "b64_struct") "buf_off" = some (4, (.int .i32))) :
    PCMBodyValid prog cfg ext n "b64_write_pending" OpenSSL.CryptoEvp.BioB64.sourceTU_fn_b64_write_pending (b64_write_pending_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v2, v3, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEvpBioB64
