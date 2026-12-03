import OpenSSL.Code.crypto.«core_namemap.c»
import OpenSSL.Proof.Inferred.CryptoCoreNamemap
import OpenSSL.Proof.Inferred.CryptoStackStack
import SepLogic.PCM.AutoSegment

/-!
# `crypto/core_namemap.c`: bodies that call functions

`ossl_queue_namenum_hashed`, `ossl_queue_namenum_init_elem`, `sk_NAMES_is_sorted`,
`sk_NAMES_num`, `sk_NAMES_zero`.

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

namespace OpenSSL.Proof.Inferred2.CryptoCoreNamemap

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_queue_namenum_hashed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_qnode_hashed`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_queue_namenum_hashed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_queue_namenum_hashed.params.map (·.ty)
  retTy := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_queue_namenum_hashed.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.ptr (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_queue_namenum_hashed.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.ptr (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st")))) g.2.2.2

theorem ossl_queue_namenum_hashed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_queue_namenum_hashed" ++ prog.globalEnv).lookup "ossl_qnode_hashed" = none)
    (hce0 : enumConst? prog.tags "ossl_qnode_hashed" = none)
    (hcp0 : prog.fnProtos "ossl_qnode_hashed" = some ((OpenSSL.Proof.Inferred.CryptoCoreNamemap.ossl_qnode_hashed_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoCoreNamemap.ossl_qnode_hashed_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoCoreNamemap.ossl_qnode_hashed_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_qnode_hashed" (OpenSSL.Proof.Inferred.CryptoCoreNamemap.ossl_qnode_hashed_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "namemap_entry_st") "ossl_queue_namenum" = some (0, (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st")))) :
    PCMBodyValid prog cfg ext n "ossl_queue_namenum_hashed" OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_queue_namenum_hashed (ossl_queue_namenum_hashed_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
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

/-- `ossl_queue_namenum_init_elem`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_qnode_init`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_queue_namenum_init_elem_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_queue_namenum_init_elem.params.map (·.ty)
  retTy := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_queue_namenum_init_elem.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st"))) ∗
    PointsToAny tags g.1 (g.2 + 8) (.ptr (.ptr (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st"))))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_queue_namenum_init_elem.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st"))) ∗
    PointsToAny tags g.1 (g.2 + 8) (.ptr (.ptr (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st"))))

theorem ossl_queue_namenum_init_elem_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_queue_namenum_init_elem" ++ prog.globalEnv).lookup "ossl_qnode_init" = none)
    (hce0 : enumConst? prog.tags "ossl_qnode_init" = none)
    (hcp0 : prog.fnProtos "ossl_qnode_init" = some ((OpenSSL.Proof.Inferred.CryptoCoreNamemap.ossl_qnode_init_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoCoreNamemap.ossl_qnode_init_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoCoreNamemap.ossl_qnode_init_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_qnode_init" (OpenSSL.Proof.Inferred.CryptoCoreNamemap.ossl_qnode_init_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "namemap_entry_st") "ossl_queue_namenum" = some (0, (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st")))) :
    PCMBodyValid prog cfg ext n "ossl_queue_namenum_init_elem" OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_queue_namenum_init_elem (ossl_queue_namenum_init_elem_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `sk_NAMES_is_sorted`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `OPENSSL_sk_is_sorted`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def sk_NAMES_is_sorted_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_sk_NAMES_is_sorted.params.map (·.ty)
  retTy := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_sk_NAMES_is_sorted.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.CoreNamemap.sourceTU_fn_sk_NAMES_is_sorted.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem sk_NAMES_is_sorted_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "sk_NAMES_is_sorted" ++ prog.globalEnv).lookup "OPENSSL_sk_is_sorted" = none)
    (hce0 : enumConst? prog.tags "OPENSSL_sk_is_sorted" = none)
    (hcp0 : prog.fnProtos "OPENSSL_sk_is_sorted" = some ((OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_is_sorted_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_is_sorted_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_is_sorted_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "OPENSSL_sk_is_sorted" (OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_is_sorted_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "sk_NAMES_is_sorted" OpenSSL.Crypto.CoreNamemap.sourceTU_fn_sk_NAMES_is_sorted (sk_NAMES_is_sorted_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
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

/-- `sk_NAMES_num`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `OPENSSL_sk_num`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def sk_NAMES_num_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_sk_NAMES_num.params.map (·.ty)
  retTy := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_sk_NAMES_num.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.CoreNamemap.sourceTU_fn_sk_NAMES_num.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem sk_NAMES_num_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "sk_NAMES_num" ++ prog.globalEnv).lookup "OPENSSL_sk_num" = none)
    (hce0 : enumConst? prog.tags "OPENSSL_sk_num" = none)
    (hcp0 : prog.fnProtos "OPENSSL_sk_num" = some ((OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_num_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_num_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_num_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "OPENSSL_sk_num" (OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_num_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "sk_NAMES_num" OpenSSL.Crypto.CoreNamemap.sourceTU_fn_sk_NAMES_num (sk_NAMES_num_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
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

/-- `sk_NAMES_zero`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `OPENSSL_sk_zero`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def sk_NAMES_zero_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_sk_NAMES_zero.params.map (·.ty)
  retTy := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_sk_NAMES_zero.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .i32) (.int .i32 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.CoreNamemap.sourceTU_fn_sk_NAMES_zero.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i32)

theorem sk_NAMES_zero_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "sk_NAMES_zero" ++ prog.globalEnv).lookup "OPENSSL_sk_zero" = none)
    (hce0 : enumConst? prog.tags "OPENSSL_sk_zero" = none)
    (hcp0 : prog.fnProtos "OPENSSL_sk_zero" = some ((OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_zero_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_zero_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_zero_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "OPENSSL_sk_zero" (OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_zero_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "sk_NAMES_zero" OpenSSL.Crypto.CoreNamemap.sourceTU_fn_sk_NAMES_zero (sk_NAMES_zero_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.CryptoCoreNamemap
