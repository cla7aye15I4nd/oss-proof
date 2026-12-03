import OpenSSL.Code.crypto.pkcs12.«p12_attr.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/pkcs12/p12_attr.c`: bodies proved under an inferred footprint

`PKCS12_SAFEBAG_get0_attrs`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoPkcs12P12Attr

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS12_SAFEBAG_get0_attrs`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def PKCS12_SAFEBAG_get0_attrs_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs12.P12Attr.sourceTU_fn_PKCS12_SAFEBAG_get0_attrs.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs12.P12Attr.sourceTU_fn_PKCS12_SAFEBAG_get0_attrs.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.structTy "stack_st_X509_ATTRIBUTE")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoPkcs12.P12Attr.sourceTU_fn_PKCS12_SAFEBAG_get0_attrs.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.structTy "stack_st_X509_ATTRIBUTE")) g.2.2.2

theorem PKCS12_SAFEBAG_get0_attrs_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "PKCS12_SAFEBAG_st") "attrib" = some (16, (.ptr (.structTy "stack_st_X509_ATTRIBUTE")))) :
    PCMBodyValid prog cfg ext n "PKCS12_SAFEBAG_get0_attrs" OpenSSL.CryptoPkcs12.P12Attr.sourceTU_fn_PKCS12_SAFEBAG_get0_attrs (PKCS12_SAFEBAG_get0_attrs_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoPkcs12P12Attr
