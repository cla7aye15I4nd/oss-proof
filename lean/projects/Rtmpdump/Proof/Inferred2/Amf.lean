import Rtmpdump.Code.librtmp.«amf.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `librtmp/amf.c`: bodies that call functions

`AMFProp_Reset`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Rtmpdump/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Rtmpdump/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Rtmpdump.Proof.Inferred2.Amf

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `AMFProp_Reset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `AMF_Reset`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def AMFProp_Reset_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Rtmpdump.Amf.amfTU_fn_AMFProp_Reset.params.map (·.ty)
  retTy := Rtmpdump.Amf.amfTU_fn_AMFProp_Reset.retTy
  ghost := BlockId × Nat × BitVec 32 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 16) (.typedef "AMFDataType" (.int .u32)) (.int .u32 g.2.2.1) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.ptr (.int .i8)) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.int .i32) ∗
    P0 g.2.2.2.1 [Val.ptr g.1 (Int64.ofInt ((Int64.ofInt (↑(g.2.1 + 24) : Int)).toInt + (↑0 : Int)))] ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 24 + 0) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Rtmpdump.Amf.amfTU_fn_AMFProp_Reset.retTy rv⌝

theorem AMFProp_Reset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "AMFProp_Reset" ++ prog.globalEnv).lookup "AMF_Reset" = none)
    (hce0 : enumConst? prog.tags "AMF_Reset" = none)
    (hcp0 : prog.fnProtos "AMF_Reset" = some ((PCMFnSpec.handed [(.ptr (.typedef "AMFObject" (.structTy "AMFObject")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "AMFObject" (.structTy "AMFObject")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "AMFObject" (.structTy "AMFObject")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "AMF_Reset" (PCMFnSpec.handed [(.ptr (.typedef "AMFObject" (.structTy "AMFObject")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "AMFObjectProperty") "p_type" = some (16, (.typedef "AMFDataType" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.structTy "AMFObjectProperty") "p_vu" = some (24, (.anonUnion [("p_number", (.flt .f64)), ("p_aval", (.typedef "AVal" (.structTy "AVal"))), ("p_object", (.typedef "AMFObject" (.structTy "AMFObject")))])))
    (hfl2 : fieldLayout? prog.tags (.structTy "AVal") "av_len" = some (8, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "AVal") "av_val" = some (0, (.ptr (.int .i8))))
    (hen0 : enumConst? prog.tags "AMF_OBJECT" = some 3)
    (hgl0 : (prog.fnStatics "AMFProp_Reset" ++ prog.globalEnv).lookup "AMF_OBJECT" = none)
    (hen1 : enumConst? prog.tags "AMF_INVALID" = some 255)
    (hgl1 : (prog.fnStatics "AMFProp_Reset" ++ prog.globalEnv).lookup "AMF_INVALID" = none)
    (hen2 : enumConst? prog.tags "AMF_ECMA_ARRAY" = some 8)
    (hgl2 : (prog.fnStatics "AMFProp_Reset" ++ prog.globalEnv).lookup "AMF_ECMA_ARRAY" = none)
    (hen3 : enumConst? prog.tags "AMF_STRICT_ARRAY" = some 10)
    (hgl3 : (prog.fnStatics "AMFProp_Reset" ++ prog.globalEnv).lookup "AMF_STRICT_ARRAY" = none) :
    PCMBodyValid prog cfg ext n "AMFProp_Reset" Rtmpdump.Amf.amfTU_fn_AMFProp_Reset (AMFProp_Reset_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Rtmpdump.Proof.Inferred2.Amf
