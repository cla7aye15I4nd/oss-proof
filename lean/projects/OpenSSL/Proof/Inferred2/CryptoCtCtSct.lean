import OpenSSL.Code.crypto.ct.«ct_sct.c»
import OpenSSL.Proof.Inferred.CryptoCtCtSct
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ct/ct_sct.c`: bodies that call functions

`SCT_signature_is_complete`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`OpenSSL/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred2.CryptoCtCtSct

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SCT_signature_is_complete`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `SCT_get_signature_nid`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SCT_signature_is_complete_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_signature_is_complete.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_signature_is_complete.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 8 × BitVec 8 × Val × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "sct_version_t" (.int .i32)) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 65) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_signature_is_complete.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "sct_version_t" (.int .i32)) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 65) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2)

theorem SCT_signature_is_complete_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "SCT_signature_is_complete" ++ prog.globalEnv).lookup "SCT_get_signature_nid" = none)
    (hce0 : enumConst? prog.tags "SCT_get_signature_nid" = none)
    (hcp0 : prog.fnProtos "SCT_get_signature_nid" = some ((OpenSSL.Proof.Inferred.CryptoCtCtSct.SCT_get_signature_nid_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoCtCtSct.SCT_get_signature_nid_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoCtCtSct.SCT_get_signature_nid_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "SCT_get_signature_nid" (OpenSSL.Proof.Inferred.CryptoCtCtSct.SCT_get_signature_nid_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "sct_st") "sig" = some (72, (.ptr (.int .u8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "sct_st") "sig_len" = some (80, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "SCT_signature_is_complete" OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_signature_is_complete (SCT_signature_is_complete_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2, v3, v4⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.CryptoCtCtSct
