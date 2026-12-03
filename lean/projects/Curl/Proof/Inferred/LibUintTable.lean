import Curl.Code.lib.«uint-table.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/uint-table.c`: bodies proved under an inferred footprint

`Curl_uint32_tbl_capacity`, `Curl_uint32_tbl_contains`, `Curl_uint32_tbl_count`,
`Curl_uint32_tbl_get`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibUintTable

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_uint32_tbl_capacity`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def Curl_uint32_tbl_capacity_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_capacity.params.map (·.ty)
  retTy := Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_capacity.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_capacity.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)

theorem Curl_uint32_tbl_capacity_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "uint32_tbl") "nrows" = some (8, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "Curl_uint32_tbl_capacity" Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_capacity (Curl_uint32_tbl_capacity_inferred_spec prog.tags) := by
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

/-- `Curl_uint32_tbl_contains`: footprint inferred by `pcm_infer_fn`.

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
def Curl_uint32_tbl_contains_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_contains.params.map (·.ty)
  retTy := Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_contains.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × Frac × BitVec 32 × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ ((↑((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) < (↑((↑g.2.2.2.2.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) →  g.2.2.1.toNat < g.2.2.2.2.2.2.2.length)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.ptr .void)) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.1) ∗
    ArrayAt tags g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_contains.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.ptr .void)) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.1) ∗
    ArrayAt tags g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2

theorem Curl_uint32_tbl_contains_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "uint32_tbl") "nrows" = some (8, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "uint32_tbl") "rows" = some (0, (.ptr (.ptr .void)))) :
    PCMBodyValid prog cfg ext n "Curl_uint32_tbl_contains" Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_contains (Curl_uint32_tbl_contains_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_uint32_tbl_count`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def Curl_uint32_tbl_count_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_count.params.map (·.ty)
  retTy := Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_count.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 12 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 12) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_count.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 12) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)

theorem Curl_uint32_tbl_count_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "uint32_tbl") "nentries" = some (12, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "Curl_uint32_tbl_count" Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_count (Curl_uint32_tbl_count_inferred_spec prog.tags) := by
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

/-- `Curl_uint32_tbl_get`: footprint inferred by `pcm_infer_fn`.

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
def Curl_uint32_tbl_get_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_get.params.map (·.ty)
  retTy := Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_get.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × Frac × BitVec 32 × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ ((↑((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) < (↑((↑g.2.2.2.2.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) →  g.2.2.1.toNat < g.2.2.2.2.2.2.2.length)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.ptr .void)) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.1) ∗
    ArrayAt tags g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_get.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.ptr .void)) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.1) ∗
    ArrayAt tags g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2

theorem Curl_uint32_tbl_get_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "uint32_tbl") "nrows" = some (8, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "uint32_tbl") "rows" = some (0, (.ptr (.ptr .void)))) :
    PCMBodyValid prog cfg ext n "Curl_uint32_tbl_get" Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_get (Curl_uint32_tbl_get_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end Curl.Proof.Inferred.LibUintTable
