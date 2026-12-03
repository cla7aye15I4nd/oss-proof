import OpenLDAP.Code.libraries.liblunicode.ure.«ure.c»
import SepLogic.PCM.AutoSegment

/-!
# `libraries/liblunicode/ure/ure.c`: bodies proved under an inferred footprint

`_ure_peek`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenLDAP/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenLDAP.Proof.Inferred.LiblunicodeUre

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `_ure_peek`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def _ure_peek_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Liblunicode.Ure.sourceTU_fn__ure_peek.params.map (·.ty)
  retTy := OpenLDAP.Liblunicode.Ure.sourceTU_fn__ure_peek.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 16 × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 26 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ (¬(↑g.2.2.2.2.2.1.toNat : Int).bmod 4294967296 = 0 → (((↑g.2.2.2.2.2.1.toNat : Int).bmod 4294967296 - 1).bmod 4294967296).toNat < g.2.2.2.2.2.2.length)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.typedef "ucs2_t" (.int .u16))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 26) g.2.2.2.2.1 (.typedef "ucs2_t" (.int .u16)) (.int .u16 g.2.2.2.2.2.1) ∗
    ArrayAt tags g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 (.int .u16) g.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Liblunicode.Ure.sourceTU_fn__ure_peek.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.typedef "ucs2_t" (.int .u16))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 26) g.2.2.2.2.1 (.typedef "ucs2_t" (.int .u16)) (.int .u16 g.2.2.2.2.2.1) ∗
    ArrayAt tags g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 (.int .u16) g.2.2.2.2.2.2

theorem _ure_peek_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_ure_buffer_t") "stack" = some (16, (.typedef "_ure_stlist_t" (.anonStruct [("slist", (.ptr (.typedef "ucs2_t" (.int .u16)))), ("slist_size", (.typedef "ucs2_t" (.int .u16))), ("slist_used", (.typedef "ucs2_t" (.int .u16)))]))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("slist", (.ptr (.typedef "ucs2_t" (.int .u16)))), ("slist_size", (.typedef "ucs2_t" (.int .u16))), ("slist_used", (.typedef "ucs2_t" (.int .u16)))]) "slist_used" = some (10, (.typedef "ucs2_t" (.int .u16))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("slist", (.ptr (.typedef "ucs2_t" (.int .u16)))), ("slist_size", (.typedef "ucs2_t" (.int .u16))), ("slist_used", (.typedef "ucs2_t" (.int .u16)))]) "slist" = some (0, (.ptr (.typedef "ucs2_t" (.int .u16))))) :
    PCMBodyValid prog cfg ext n "_ure_peek" OpenLDAP.Liblunicode.Ure.sourceTU_fn__ure_peek (_ure_peek_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenLDAP.Proof.Inferred.LiblunicodeUre
