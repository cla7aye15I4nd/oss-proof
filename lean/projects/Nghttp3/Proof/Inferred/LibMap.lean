import Nghttp3.Code.lib.«nghttp3_map.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/nghttp3_map.c`: bodies proved under an inferred footprint

`map_set_entry`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Nghttp3/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Nghttp3.Proof.Inferred.LibMap

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `map_set_entry`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 3 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def map_set_entry_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Map.mapTU_fn_map_set_entry.params.map (·.ty)
  retTy := Nghttp3.Lib.Map.mapTU_fn_map_set_entry.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 64 × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BlockMeta × List Val × BlockMeta × List Val × BlockMeta × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2.1, .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.perm = .rw ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.perm = .rw ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.perm = .rw ∧ (g.2.2.1.toNat < g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length) ∧ (g.2.2.1.toNat < g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length → g.2.2.1.toNat < g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length) ∧ (g.2.2.1.toNat < g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length → g.2.2.1.toNat < g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length → g.2.2.1.toNat < g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.length)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "nghttp3_map_key_type" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) (.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "size_t" (.int .u64))) (.ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.ptr .void)) (.ptr g.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    BlockInfo g.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    ArrayAt tags g.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.1 Frac.full (.int .u64) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    BlockInfo g.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    ArrayAt tags g.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.1 Frac.full (.int .u64) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    BlockInfo g.2.2.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    ArrayAt tags g.2.2.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.1 Frac.full (.ptr .void) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Map.mapTU_fn_map_set_entry.retTy rv⌝

theorem map_set_entry_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_map") "keys" = some (0, (.ptr (.typedef "nghttp3_map_key_type" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_map") "psl" = some (8, (.ptr (.typedef "size_t" (.int .u64)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp3_map") "data" = some (16, (.ptr (.ptr .void)))) :
    PCMBodyValid prog cfg ext n "map_set_entry" Nghttp3.Lib.Map.mapTU_fn_map_set_entry (map_set_entry_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, _x3, b4, o4, b5, o5, b6, o6, b7, o7, q, bi0, vs0, bi1, vs1, bi2, vs2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6, _hlim7, _hreq0, _hreq1, _hreq2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6 _hlim7 _hreq0 _hreq1 _hreq2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha4
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

end Nghttp3.Proof.Inferred.LibMap
