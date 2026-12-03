import Brotli.Code.c.enc.«encoder_dict.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `c/enc/encoder_dict.c`: bodies that call functions

`BrotliDestroyEncoderDictionary`, `BrotliDestroyManagedDictionary`, `BrotliTrieFree`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Brotli/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Brotli/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Brotli.Proof.Inferred2.EncoderDict

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliDestroyEncoderDictionary`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliFree`, `BrotliTrieFree`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BrotliDestroyEncoderDictionary_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.EncoderDict.sourceTU_fn_BrotliDestroyEncoderDictionary.params.map (·.ty)
  retTy := Brotli.EncoderDict.sourceTU_fn_BrotliDestroyEncoderDictionary.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × Val × Val × Val × G0 × G0 × G0 × G0 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 160 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 112) g.2.2.2.2.1 (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 120) g.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 136) g.2.2.2.2.1 (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 152) g.2.2.2.2.1 (.ptr (.typedef "DictWord" (.structTy "DictWord"))) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 160) g.2.2.2.2.1 (.ptr (.typedef "BrotliDictionary" (.structTy "BrotliDictionary"))) g.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 56) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.EncoderDict.sourceTU_fn_BrotliDestroyEncoderDictionary.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 112) g.2.2.2.2.1 (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 120) g.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 136) g.2.2.2.2.1 (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 152) g.2.2.2.2.1 (.ptr (.typedef "DictWord" (.structTy "DictWord"))) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 160) g.2.2.2.2.1 (.ptr (.typedef "BrotliDictionary" (.structTy "BrotliDictionary"))) g.2.2.2.2.2.2.2.2.2.1

theorem BrotliDestroyEncoderDictionary_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BrotliDestroyEncoderDictionary" ++ prog.globalEnv).lookup "BrotliFree" = none)
    (hce0 : enumConst? prog.tags "BrotliFree" = none)
    (hcp0 : prog.fnProtos "BrotliFree" = some ((PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliFree" (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0))
    (hcl1 : (prog.fnStatics "BrotliDestroyEncoderDictionary" ++ prog.globalEnv).lookup "BrotliTrieFree" = none)
    (hce1 : enumConst? prog.tags "BrotliTrieFree" = none)
    (hcp1 : prog.fnProtos "BrotliTrieFree" = some ((PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr (.typedef "BrotliTrie" (.structTy "BrotliTrie")))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr (.typedef "BrotliTrie" (.structTy "BrotliTrie")))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr (.typedef "BrotliTrie" (.structTy "BrotliTrie")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "BrotliTrieFree" (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr (.typedef "BrotliTrie" (.structTy "BrotliTrie")))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliEncoderDictionary") "hash_table_data_words_" = some (112, (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "BrotliEncoderDictionary") "hash_table_data_lengths_" = some (120, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "BrotliEncoderDictionary") "buckets_data_" = some (136, (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "BrotliEncoderDictionary") "dict_words_data_" = some (152, (.ptr (.typedef "DictWord" (.structTy "DictWord")))))
    (hfl4 : fieldLayout? prog.tags (.structTy "BrotliEncoderDictionary") "words_instance_" = some (160, (.ptr (.typedef "BrotliDictionary" (.structTy "BrotliDictionary")))))
    (hfl5 : fieldLayout? prog.tags (.structTy "BrotliEncoderDictionary") "trie" = some (56, (.typedef "BrotliTrie" (.structTy "BrotliTrie")))) :
    PCMBodyValid prog cfg ext n "BrotliDestroyEncoderDictionary" Brotli.EncoderDict.sourceTU_fn_BrotliDestroyEncoderDictionary (BrotliDestroyEncoderDictionary_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, v2, v3, v4, gc0, gc1, gc2, gc3, gc4, gc5⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliDestroyManagedDictionary`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliBootstrapFree`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliDestroyManagedDictionary_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.EncoderDict.sourceTU_fn_BrotliDestroyManagedDictionary.params.map (·.ty)
  retTy := Brotli.EncoderDict.sourceTU_fn_BrotliDestroyManagedDictionary.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 8) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.EncoderDict.sourceTU_fn_BrotliDestroyManagedDictionary.retTy rv⌝

theorem BrotliDestroyManagedDictionary_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BrotliDestroyManagedDictionary" ++ prog.globalEnv).lookup "BrotliBootstrapFree" = none)
    (hce0 : enumConst? prog.tags "BrotliBootstrapFree" = none)
    (hcp0 : prog.fnProtos "BrotliBootstrapFree" = some ((PCMFnSpec.handed [(.ptr .void), (.ptr (.typedef "MemoryManager" (.structTy "MemoryManager")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.ptr (.typedef "MemoryManager" (.structTy "MemoryManager")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.ptr (.typedef "MemoryManager" (.structTy "MemoryManager")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliBootstrapFree" (PCMFnSpec.handed [(.ptr .void), (.ptr (.typedef "MemoryManager" (.structTy "MemoryManager")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ManagedDictionary") "memory_manager_" = some (8, (.typedef "MemoryManager" (.structTy "MemoryManager")))) :
    PCMBodyValid prog cfg ext n "BrotliDestroyManagedDictionary" Brotli.EncoderDict.sourceTU_fn_BrotliDestroyManagedDictionary (BrotliDestroyManagedDictionary_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliTrieFree`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliFree`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BrotliTrieFree_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.EncoderDict.sourceTU_fn_BrotliTrieFree.params.map (·.ty)
  retTy := Brotli.EncoderDict.sourceTU_fn_BrotliTrieFree.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "BrotliTrieNode" (.structTy "BrotliTrieNode"))) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.EncoderDict.sourceTU_fn_BrotliTrieFree.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "BrotliTrieNode" (.structTy "BrotliTrieNode"))) g.2.2.2.2.2.1

theorem BrotliTrieFree_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BrotliTrieFree" ++ prog.globalEnv).lookup "BrotliFree" = none)
    (hce0 : enumConst? prog.tags "BrotliFree" = none)
    (hcp0 : prog.fnProtos "BrotliFree" = some ((PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliFree" (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliTrie") "pool" = some (0, (.ptr (.typedef "BrotliTrieNode" (.structTy "BrotliTrieNode"))))) :
    PCMBodyValid prog cfg ext n "BrotliTrieFree" Brotli.EncoderDict.sourceTU_fn_BrotliTrieFree (BrotliTrieFree_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Brotli.Proof.Inferred2.EncoderDict
