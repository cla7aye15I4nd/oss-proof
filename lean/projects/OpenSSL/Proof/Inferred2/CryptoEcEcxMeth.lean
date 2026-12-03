import OpenSSL.Code.crypto.ec.«ecx_meth.c»
import OpenSSL.Proof.Inferred.CryptoX509X509Set
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ec/ecx_meth.c`: bodies that call functions

`ecd_sig_info_set25519`, `ecd_sig_info_set448`.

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

namespace OpenSSL.Proof.Inferred2.CryptoEcEcxMeth

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ecd_sig_info_set25519`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `X509_SIG_INFO_set`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ecd_sig_info_set25519_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecd_sig_info_set25519.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecd_sig_info_set25519.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2 : Int))] ∧ g.2.1 + 12 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecd_sig_info_set25519.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem ecd_sig_info_set25519_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ecd_sig_info_set25519" ++ prog.globalEnv).lookup "X509_SIG_INFO_set" = none)
    (hce0 : enumConst? prog.tags "X509_SIG_INFO_set" = none)
    (hcp0 : prog.fnProtos "X509_SIG_INFO_set" = some ((OpenSSL.Proof.Inferred.CryptoX509X509Set.X509_SIG_INFO_set_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoX509X509Set.X509_SIG_INFO_set_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoX509X509Set.X509_SIG_INFO_set_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "X509_SIG_INFO_set" (OpenSSL.Proof.Inferred.CryptoX509X509Set.X509_SIG_INFO_set_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ecd_sig_info_set25519" OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecd_sig_info_set25519 (ecd_sig_info_set25519_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2⟩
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

/-- `ecd_sig_info_set448`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `X509_SIG_INFO_set`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ecd_sig_info_set448_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecd_sig_info_set448.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecd_sig_info_set448.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2 : Int))] ∧ g.2.1 + 12 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecd_sig_info_set448.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem ecd_sig_info_set448_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ecd_sig_info_set448" ++ prog.globalEnv).lookup "X509_SIG_INFO_set" = none)
    (hce0 : enumConst? prog.tags "X509_SIG_INFO_set" = none)
    (hcp0 : prog.fnProtos "X509_SIG_INFO_set" = some ((OpenSSL.Proof.Inferred.CryptoX509X509Set.X509_SIG_INFO_set_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoX509X509Set.X509_SIG_INFO_set_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoX509X509Set.X509_SIG_INFO_set_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "X509_SIG_INFO_set" (OpenSSL.Proof.Inferred.CryptoX509X509Set.X509_SIG_INFO_set_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ecd_sig_info_set448" OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecd_sig_info_set448 (ecd_sig_info_set448_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2⟩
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

end OpenSSL.Proof.Inferred2.CryptoEcEcxMeth
