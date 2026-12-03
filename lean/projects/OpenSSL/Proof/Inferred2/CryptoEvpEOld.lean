import OpenSSL.Code.crypto.evp.«e_old.c»
import OpenSSL.Proof.Inferred.CryptoEvpEAes
import OpenSSL.Proof.Inferred.CryptoEvpEBf
import OpenSSL.Proof.Inferred.CryptoEvpECast
import OpenSSL.Proof.Inferred.CryptoEvpEDes
import OpenSSL.Proof.Inferred.CryptoEvpEDes3
import OpenSSL.Proof.Inferred.CryptoEvpEIdea
import OpenSSL.Proof.Inferred.CryptoEvpERc2
import SepLogic.PCM.AutoSegment

/-!
# `crypto/evp/e_old.c`: bodies that call functions

`EVP_aes_128_cfb`, `EVP_aes_192_cfb`, `EVP_aes_256_cfb`, `EVP_bf_cfb`, `EVP_cast5_cfb`,
`EVP_des_cfb`, `EVP_des_ede3_cfb`, `EVP_des_ede_cfb`, `EVP_idea_cfb`, `EVP_rc2_cfb`.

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

namespace OpenSSL.Proof.Inferred2.CryptoEvpEOld

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_aes_128_cfb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `EVP_aes_128_cfb128`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_aes_128_cfb_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_aes_128_cfb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_aes_128_cfb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_aes_128_cfb.retTy rv⌝

theorem EVP_aes_128_cfb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {cb0_0 : BlockId}
    (hcl0 : (prog.fnStatics "EVP_aes_128_cfb" ++ prog.globalEnv).lookup "EVP_aes_128_cfb128" = none)
    (hce0 : enumConst? prog.tags "EVP_aes_128_cfb128" = none)
    (hcp0 : prog.fnProtos "EVP_aes_128_cfb128" = some ((OpenSSL.Proof.Inferred.CryptoEvpEAes.EVP_aes_128_cfb128_inferred_spec prog.tags cb0_0).retTy, (OpenSSL.Proof.Inferred.CryptoEvpEAes.EVP_aes_128_cfb128_inferred_spec prog.tags cb0_0).paramTys, (OpenSSL.Proof.Inferred.CryptoEvpEAes.EVP_aes_128_cfb128_inferred_spec prog.tags cb0_0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "EVP_aes_128_cfb128" (OpenSSL.Proof.Inferred.CryptoEvpEAes.EVP_aes_128_cfb128_inferred_spec prog.tags cb0_0)) :
    PCMBodyValid prog cfg ext n "EVP_aes_128_cfb" OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_aes_128_cfb (EVP_aes_128_cfb_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_aes_192_cfb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `EVP_aes_192_cfb128`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_aes_192_cfb_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_aes_192_cfb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_aes_192_cfb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_aes_192_cfb.retTy rv⌝

theorem EVP_aes_192_cfb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {cb0_0 : BlockId}
    (hcl0 : (prog.fnStatics "EVP_aes_192_cfb" ++ prog.globalEnv).lookup "EVP_aes_192_cfb128" = none)
    (hce0 : enumConst? prog.tags "EVP_aes_192_cfb128" = none)
    (hcp0 : prog.fnProtos "EVP_aes_192_cfb128" = some ((OpenSSL.Proof.Inferred.CryptoEvpEAes.EVP_aes_192_cfb128_inferred_spec prog.tags cb0_0).retTy, (OpenSSL.Proof.Inferred.CryptoEvpEAes.EVP_aes_192_cfb128_inferred_spec prog.tags cb0_0).paramTys, (OpenSSL.Proof.Inferred.CryptoEvpEAes.EVP_aes_192_cfb128_inferred_spec prog.tags cb0_0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "EVP_aes_192_cfb128" (OpenSSL.Proof.Inferred.CryptoEvpEAes.EVP_aes_192_cfb128_inferred_spec prog.tags cb0_0)) :
    PCMBodyValid prog cfg ext n "EVP_aes_192_cfb" OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_aes_192_cfb (EVP_aes_192_cfb_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_aes_256_cfb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `EVP_aes_256_cfb128`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_aes_256_cfb_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_aes_256_cfb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_aes_256_cfb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_aes_256_cfb.retTy rv⌝

theorem EVP_aes_256_cfb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {cb0_0 : BlockId}
    (hcl0 : (prog.fnStatics "EVP_aes_256_cfb" ++ prog.globalEnv).lookup "EVP_aes_256_cfb128" = none)
    (hce0 : enumConst? prog.tags "EVP_aes_256_cfb128" = none)
    (hcp0 : prog.fnProtos "EVP_aes_256_cfb128" = some ((OpenSSL.Proof.Inferred.CryptoEvpEAes.EVP_aes_256_cfb128_inferred_spec prog.tags cb0_0).retTy, (OpenSSL.Proof.Inferred.CryptoEvpEAes.EVP_aes_256_cfb128_inferred_spec prog.tags cb0_0).paramTys, (OpenSSL.Proof.Inferred.CryptoEvpEAes.EVP_aes_256_cfb128_inferred_spec prog.tags cb0_0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "EVP_aes_256_cfb128" (OpenSSL.Proof.Inferred.CryptoEvpEAes.EVP_aes_256_cfb128_inferred_spec prog.tags cb0_0)) :
    PCMBodyValid prog cfg ext n "EVP_aes_256_cfb" OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_aes_256_cfb (EVP_aes_256_cfb_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_bf_cfb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `EVP_bf_cfb64`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_bf_cfb_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_bf_cfb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_bf_cfb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_bf_cfb.retTy rv⌝

theorem EVP_bf_cfb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {cb0_0 : BlockId}
    (hcl0 : (prog.fnStatics "EVP_bf_cfb" ++ prog.globalEnv).lookup "EVP_bf_cfb64" = none)
    (hce0 : enumConst? prog.tags "EVP_bf_cfb64" = none)
    (hcp0 : prog.fnProtos "EVP_bf_cfb64" = some ((OpenSSL.Proof.Inferred.CryptoEvpEBf.EVP_bf_cfb64_inferred_spec prog.tags cb0_0).retTy, (OpenSSL.Proof.Inferred.CryptoEvpEBf.EVP_bf_cfb64_inferred_spec prog.tags cb0_0).paramTys, (OpenSSL.Proof.Inferred.CryptoEvpEBf.EVP_bf_cfb64_inferred_spec prog.tags cb0_0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "EVP_bf_cfb64" (OpenSSL.Proof.Inferred.CryptoEvpEBf.EVP_bf_cfb64_inferred_spec prog.tags cb0_0)) :
    PCMBodyValid prog cfg ext n "EVP_bf_cfb" OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_bf_cfb (EVP_bf_cfb_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_cast5_cfb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `EVP_cast5_cfb64`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_cast5_cfb_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_cast5_cfb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_cast5_cfb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_cast5_cfb.retTy rv⌝

theorem EVP_cast5_cfb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {cb0_0 : BlockId}
    (hcl0 : (prog.fnStatics "EVP_cast5_cfb" ++ prog.globalEnv).lookup "EVP_cast5_cfb64" = none)
    (hce0 : enumConst? prog.tags "EVP_cast5_cfb64" = none)
    (hcp0 : prog.fnProtos "EVP_cast5_cfb64" = some ((OpenSSL.Proof.Inferred.CryptoEvpECast.EVP_cast5_cfb64_inferred_spec prog.tags cb0_0).retTy, (OpenSSL.Proof.Inferred.CryptoEvpECast.EVP_cast5_cfb64_inferred_spec prog.tags cb0_0).paramTys, (OpenSSL.Proof.Inferred.CryptoEvpECast.EVP_cast5_cfb64_inferred_spec prog.tags cb0_0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "EVP_cast5_cfb64" (OpenSSL.Proof.Inferred.CryptoEvpECast.EVP_cast5_cfb64_inferred_spec prog.tags cb0_0)) :
    PCMBodyValid prog cfg ext n "EVP_cast5_cfb" OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_cast5_cfb (EVP_cast5_cfb_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_des_cfb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `EVP_des_cfb64`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_des_cfb_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_des_cfb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_des_cfb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_des_cfb.retTy rv⌝

theorem EVP_des_cfb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {cb0_0 : BlockId}
    (hcl0 : (prog.fnStatics "EVP_des_cfb" ++ prog.globalEnv).lookup "EVP_des_cfb64" = none)
    (hce0 : enumConst? prog.tags "EVP_des_cfb64" = none)
    (hcp0 : prog.fnProtos "EVP_des_cfb64" = some ((OpenSSL.Proof.Inferred.CryptoEvpEDes.EVP_des_cfb64_inferred_spec prog.tags cb0_0).retTy, (OpenSSL.Proof.Inferred.CryptoEvpEDes.EVP_des_cfb64_inferred_spec prog.tags cb0_0).paramTys, (OpenSSL.Proof.Inferred.CryptoEvpEDes.EVP_des_cfb64_inferred_spec prog.tags cb0_0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "EVP_des_cfb64" (OpenSSL.Proof.Inferred.CryptoEvpEDes.EVP_des_cfb64_inferred_spec prog.tags cb0_0)) :
    PCMBodyValid prog cfg ext n "EVP_des_cfb" OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_des_cfb (EVP_des_cfb_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_des_ede3_cfb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `EVP_des_ede3_cfb64`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_des_ede3_cfb_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_des_ede3_cfb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_des_ede3_cfb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_des_ede3_cfb.retTy rv⌝

theorem EVP_des_ede3_cfb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {cb0_0 : BlockId}
    (hcl0 : (prog.fnStatics "EVP_des_ede3_cfb" ++ prog.globalEnv).lookup "EVP_des_ede3_cfb64" = none)
    (hce0 : enumConst? prog.tags "EVP_des_ede3_cfb64" = none)
    (hcp0 : prog.fnProtos "EVP_des_ede3_cfb64" = some ((OpenSSL.Proof.Inferred.CryptoEvpEDes3.EVP_des_ede3_cfb64_inferred_spec prog.tags cb0_0).retTy, (OpenSSL.Proof.Inferred.CryptoEvpEDes3.EVP_des_ede3_cfb64_inferred_spec prog.tags cb0_0).paramTys, (OpenSSL.Proof.Inferred.CryptoEvpEDes3.EVP_des_ede3_cfb64_inferred_spec prog.tags cb0_0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "EVP_des_ede3_cfb64" (OpenSSL.Proof.Inferred.CryptoEvpEDes3.EVP_des_ede3_cfb64_inferred_spec prog.tags cb0_0)) :
    PCMBodyValid prog cfg ext n "EVP_des_ede3_cfb" OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_des_ede3_cfb (EVP_des_ede3_cfb_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_des_ede_cfb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `EVP_des_ede_cfb64`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_des_ede_cfb_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_des_ede_cfb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_des_ede_cfb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_des_ede_cfb.retTy rv⌝

theorem EVP_des_ede_cfb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {cb0_0 : BlockId}
    (hcl0 : (prog.fnStatics "EVP_des_ede_cfb" ++ prog.globalEnv).lookup "EVP_des_ede_cfb64" = none)
    (hce0 : enumConst? prog.tags "EVP_des_ede_cfb64" = none)
    (hcp0 : prog.fnProtos "EVP_des_ede_cfb64" = some ((OpenSSL.Proof.Inferred.CryptoEvpEDes3.EVP_des_ede_cfb64_inferred_spec prog.tags cb0_0).retTy, (OpenSSL.Proof.Inferred.CryptoEvpEDes3.EVP_des_ede_cfb64_inferred_spec prog.tags cb0_0).paramTys, (OpenSSL.Proof.Inferred.CryptoEvpEDes3.EVP_des_ede_cfb64_inferred_spec prog.tags cb0_0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "EVP_des_ede_cfb64" (OpenSSL.Proof.Inferred.CryptoEvpEDes3.EVP_des_ede_cfb64_inferred_spec prog.tags cb0_0)) :
    PCMBodyValid prog cfg ext n "EVP_des_ede_cfb" OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_des_ede_cfb (EVP_des_ede_cfb_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_idea_cfb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `EVP_idea_cfb64`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_idea_cfb_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_idea_cfb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_idea_cfb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_idea_cfb.retTy rv⌝

theorem EVP_idea_cfb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {cb0_0 : BlockId}
    (hcl0 : (prog.fnStatics "EVP_idea_cfb" ++ prog.globalEnv).lookup "EVP_idea_cfb64" = none)
    (hce0 : enumConst? prog.tags "EVP_idea_cfb64" = none)
    (hcp0 : prog.fnProtos "EVP_idea_cfb64" = some ((OpenSSL.Proof.Inferred.CryptoEvpEIdea.EVP_idea_cfb64_inferred_spec prog.tags cb0_0).retTy, (OpenSSL.Proof.Inferred.CryptoEvpEIdea.EVP_idea_cfb64_inferred_spec prog.tags cb0_0).paramTys, (OpenSSL.Proof.Inferred.CryptoEvpEIdea.EVP_idea_cfb64_inferred_spec prog.tags cb0_0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "EVP_idea_cfb64" (OpenSSL.Proof.Inferred.CryptoEvpEIdea.EVP_idea_cfb64_inferred_spec prog.tags cb0_0)) :
    PCMBodyValid prog cfg ext n "EVP_idea_cfb" OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_idea_cfb (EVP_idea_cfb_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_rc2_cfb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `EVP_rc2_cfb64`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_rc2_cfb_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_rc2_cfb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_rc2_cfb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_rc2_cfb.retTy rv⌝

theorem EVP_rc2_cfb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {cb0_0 : BlockId}
    (hcl0 : (prog.fnStatics "EVP_rc2_cfb" ++ prog.globalEnv).lookup "EVP_rc2_cfb64" = none)
    (hce0 : enumConst? prog.tags "EVP_rc2_cfb64" = none)
    (hcp0 : prog.fnProtos "EVP_rc2_cfb64" = some ((OpenSSL.Proof.Inferred.CryptoEvpERc2.EVP_rc2_cfb64_inferred_spec prog.tags cb0_0).retTy, (OpenSSL.Proof.Inferred.CryptoEvpERc2.EVP_rc2_cfb64_inferred_spec prog.tags cb0_0).paramTys, (OpenSSL.Proof.Inferred.CryptoEvpERc2.EVP_rc2_cfb64_inferred_spec prog.tags cb0_0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "EVP_rc2_cfb64" (OpenSSL.Proof.Inferred.CryptoEvpERc2.EVP_rc2_cfb64_inferred_spec prog.tags cb0_0)) :
    PCMBodyValid prog cfg ext n "EVP_rc2_cfb" OpenSSL.CryptoEvp.EOld.sourceTU_fn_EVP_rc2_cfb (EVP_rc2_cfb_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred2.CryptoEvpEOld
