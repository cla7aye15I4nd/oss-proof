import OpenSSL.Code.providers.implementations.encode_decode.«decode_der2key.c»
import OpenSSL.Proof.Inferred.CryptoEcEcKey
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/encode_decode/decode_der2key.c`: bodies that call functions

`ec_check`.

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

namespace OpenSSL.Proof.Inferred2.ProvidersImplementationsEncodeDecodeDecodeDer2key

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ec_check`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `EC_KEY_get_flags`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ec_check_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsEncodeDecode.DecodeDer2key.sourceTU_fn_ec_check.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsEncodeDecode.DecodeDer2key.sourceTU_fn_ec_check.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit ∧ g.2.2.2.1 + 264 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 264) g.2.2.2.2.2.2.1 (.ptr (.const_ (.structTy "keytype_desc_st"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 24) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsEncodeDecode.DecodeDer2key.sourceTU_fn_ec_check.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 264) g.2.2.2.2.2.2.1 (.ptr (.const_ (.structTy "keytype_desc_st"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 24) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2)

theorem ec_check_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ec_check" ++ prog.globalEnv).lookup "EC_KEY_get_flags" = none)
    (hce0 : enumConst? prog.tags "EC_KEY_get_flags" = none)
    (hcp0 : prog.fnProtos "EC_KEY_get_flags" = some ((OpenSSL.Proof.Inferred.CryptoEcEcKey.EC_KEY_get_flags_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoEcEcKey.EC_KEY_get_flags_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoEcEcKey.EC_KEY_get_flags_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "EC_KEY_get_flags" (OpenSSL.Proof.Inferred.CryptoEcEcKey.EC_KEY_get_flags_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "der2key_ctx_st") "desc" = some (264, (.ptr (.const_ (.structTy "keytype_desc_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "keytype_desc_st") "evp_type" = some (24, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ec_check" OpenSSL.ProvidersImplementationsEncodeDecode.DecodeDer2key.sourceTU_fn_ec_check (ec_check_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end OpenSSL.Proof.Inferred2.ProvidersImplementationsEncodeDecodeDecodeDer2key
