import Curl.Code.lib.«hash.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/hash.c`: bodies proved under an inferred footprint

`hash_elem_link`, `hash_elem_unlink`, `hash_key_is_valid`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibHash

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `hash_elem_link`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def hash_elem_link_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Hash.sourceTU_fn_hash_elem_link.params.map (·.ty)
  retTy := Curl.Lib.Hash.sourceTU_fn_hash_elem_link.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 24) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.structTy "Curl_hash_element")) g.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.structTy "Curl_hash_element"))
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Hash.sourceTU_fn_hash_elem_link.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.structTy "Curl_hash_element")) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.structTy "Curl_hash_element"))

theorem hash_elem_link_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_hash_element") "next" = some (0, (.ptr (.structTy "Curl_hash_element"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_hash") "size" = some (24, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "hash_elem_link" Curl.Lib.Hash.sourceTU_fn_hash_elem_link (hash_elem_link_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, v2, v0⟩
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

/-- `hash_elem_unlink`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def hash_elem_unlink_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Hash.sourceTU_fn_hash_elem_unlink.params.map (·.ty)
  retTy := Curl.Lib.Hash.sourceTU_fn_hash_elem_unlink.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 24) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.structTy "Curl_hash_element")) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_hash_element")) g.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Hash.sourceTU_fn_hash_elem_unlink.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.structTy "Curl_hash_element")) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_hash_element")) g.2.2.2.2.2.2.2.2

theorem hash_elem_unlink_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_hash_element") "next" = some (0, (.ptr (.structTy "Curl_hash_element"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_hash") "size" = some (24, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "hash_elem_unlink" Curl.Lib.Hash.sourceTU_fn_hash_elem_unlink (hash_elem_unlink_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v2, v0⟩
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

/-- `hash_key_is_valid`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def hash_key_is_valid_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Hash.sourceTU_fn_hash_key_is_valid.params.map (·.ty)
  retTy := Curl.Lib.Hash.sourceTU_fn_hash_key_is_valid.retTy
  ghost := BitVec 8 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u8 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Hash.sourceTU_fn_hash_key_is_valid.retTy rv⌝

theorem hash_key_is_valid_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "CURL_HASH_TYPE_BYTES" = some 0)
    (hgl0 : (prog.fnStatics "hash_key_is_valid" ++ prog.globalEnv).lookup "CURL_HASH_TYPE_BYTES" = none)
    (hen1 : enumConst? prog.tags "CURL_HASH_TYPE_SOCKET" = some 1)
    (hgl1 : (prog.fnStatics "hash_key_is_valid" ++ prog.globalEnv).lookup "CURL_HASH_TYPE_SOCKET" = none) :
    PCMBodyValid prog cfg ext n "hash_key_is_valid" Curl.Lib.Hash.sourceTU_fn_hash_key_is_valid (hash_key_is_valid_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Curl.Proof.Inferred.LibHash
