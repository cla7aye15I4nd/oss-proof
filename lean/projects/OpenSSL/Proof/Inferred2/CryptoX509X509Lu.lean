import OpenSSL.Code.crypto.x509.«x509_lu.c»
import OpenSSL.Proof.Inferred.CryptoCoreNamemap
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/x509_lu.c`: bodies that call functions

`ossl_queue_x509_objs_init_elem`.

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

namespace OpenSSL.Proof.Inferred2.CryptoX509X509Lu

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_queue_x509_objs_init_elem`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_qnode_init`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_queue_x509_objs_init_elem_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_queue_x509_objs_init_elem.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_queue_x509_objs_init_elem.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 16) (.ptr (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st"))) ∗
    PointsToAny tags g.1 (g.2 + 24) (.ptr (.ptr (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st"))))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_queue_x509_objs_init_elem.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 16) (.ptr (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st"))) ∗
    PointsToAny tags g.1 (g.2 + 24) (.ptr (.ptr (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st"))))

theorem ossl_queue_x509_objs_init_elem_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_queue_x509_objs_init_elem" ++ prog.globalEnv).lookup "ossl_qnode_init" = none)
    (hce0 : enumConst? prog.tags "ossl_qnode_init" = none)
    (hcp0 : prog.fnProtos "ossl_qnode_init" = some ((OpenSSL.Proof.Inferred.CryptoCoreNamemap.ossl_qnode_init_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoCoreNamemap.ossl_qnode_init_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoCoreNamemap.ossl_qnode_init_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_qnode_init" (OpenSSL.Proof.Inferred.CryptoCoreNamemap.ossl_qnode_init_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_object_st") "ossl_queue_x509_objs" = some (16, (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st")))) :
    PCMBodyValid prog cfg ext n "ossl_queue_x509_objs_init_elem" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_queue_x509_objs_init_elem (ossl_queue_x509_objs_init_elem_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.CryptoX509X509Lu
