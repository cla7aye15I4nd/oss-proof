import Curl.Code.lib.«curl_sasl.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/curl_sasl.c`: bodies proved under an inferred footprint

`Curl_sasl_can_authenticate`, `Curl_sasl_init`, `sasl_state`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibCurlSasl

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_sasl_can_authenticate`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_sasl_can_authenticate_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.CurlSasl.sourceTU_fn_Curl_sasl_can_authenticate.params.map (·.ty)
  retTy := Curl.Lib.CurlSasl.sourceTU_fn_Curl_sasl_can_authenticate.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 16 × BitVec 16 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 26 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.1 (.int .u16) (.int .u16 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 26) g.2.2.2.2.2.2.1 (.int .u16) (.int .u16 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 48) g.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_creds")) g.2.2.2.2.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.CurlSasl.sourceTU_fn_Curl_sasl_can_authenticate.retTy rv⌝

theorem Curl_sasl_can_authenticate_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "conn" = some (8, (.ptr (.structTy "connectdata"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "connectdata") "creds" = some (48, (.ptr (.structTy "Curl_creds"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "SASL") "authmechs" = some (24, (.int .u16)))
    (hfl3 : fieldLayout? prog.tags (.structTy "SASL") "prefmech" = some (26, (.int .u16))) :
    PCMBodyValid prog cfg ext n "Curl_sasl_can_authenticate" Curl.Lib.CurlSasl.sourceTU_fn_Curl_sasl_can_authenticate (Curl_sasl_can_authenticate_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v2, v3, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_sasl_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def Curl_sasl_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.CurlSasl.sourceTU_fn_Curl_sasl_init.params.map (·.ty)
  retTy := Curl.Lib.CurlSasl.sourceTU_fn_Curl_sasl_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × BitVec 32 × BitVec 16
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 30 < ptrDiffLimit ∧ g.2.2.2.1 + 416 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.const_ (.structTy "SASLproto"))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "saslstate" (.int .u32)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.const_ (.int .i8))) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.int .u16) ∗
    PointsToAny tags g.1 (g.2.1 + 26) (.int .u16) ∗
    PointsToAny tags g.1 (g.2.1 + 28) (.int .u16) ∗
    PointsToRW tags g.1 (g.2.1 + 30) (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 416) g.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 56) g.2.2.2.2.2.2.1 (.int .u16) (.int .u16 g.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.CurlSasl.sourceTU_fn_Curl_sasl_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.const_ (.structTy "SASLproto"))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "saslstate" (.int .u32)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.const_ (.int .i8))) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.int .u16) ∗
    PointsToAny tags g.1 (g.2.1 + 26) (.int .u16) ∗
    PointsToAny tags g.1 (g.2.1 + 28) (.int .u16) ∗
    PointsToAny tags g.1 (g.2.1 + 30) (.int .u8) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 416) g.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 56) g.2.2.2.2.2.2.1 (.int .u16) (.int .u16 g.2.2.2.2.2.2.2.2.2)

theorem Curl_sasl_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "set" = some (368, (.structTy "UserDefined")))
    (hfl1 : fieldLayout? prog.tags (.structTy "UserDefined") "httpauth" = some (48, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "SASL") "params" = some (0, (.ptr (.const_ (.structTy "SASLproto")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "SASL") "state" = some (8, (.typedef "saslstate" (.int .u32))))
    (hfl4 : fieldLayout? prog.tags (.structTy "SASL") "curmech" = some (16, (.ptr (.const_ (.int .i8)))))
    (hfl5 : fieldLayout? prog.tags (.structTy "SASL") "authmechs" = some (24, (.int .u16)))
    (hfl6 : fieldLayout? prog.tags (.structTy "SASL") "prefmech" = some (26, (.int .u16)))
    (hfl7 : fieldLayout? prog.tags (.structTy "SASLproto") "defmechs" = some (56, (.int .u16)))
    (hfl8 : fieldLayout? prog.tags (.structTy "SASL") "authused" = some (28, (.int .u16)))
    (hfl9 : fieldLayout? prog.tags (.structTy "SASL") "resetprefs" = some (30, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hfl10 : fieldLayout? prog.tags (.structTy "SASL") "mutual_auth" = some (30, (.bitField (.typedef "curl_bit" (.int .u32)) 1 1)))
    (hfl11 : fieldLayout? prog.tags (.structTy "SASL") "force_ir" = some (30, (.bitField (.typedef "curl_bit" (.int .u32)) 1 2)))
    (hen0 : enumConst? prog.tags "SASL_STOP" = some 0)
    (hgl0 : (prog.fnStatics "Curl_sasl_init" ++ prog.globalEnv).lookup "SASL_STOP" = none) :
    PCMBodyValid prog cfg ext n "Curl_sasl_init" Curl.Lib.CurlSasl.sourceTU_fn_Curl_sasl_init (Curl_sasl_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v8, v0, v5⟩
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

/-- `sasl_state`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def sasl_state_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.CurlSasl.sourceTU_fn_sasl_state.params.map (·.ty)
  retTy := Curl.Lib.CurlSasl.sourceTU_fn_sasl_state.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "saslstate" (.int .u32))
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.CurlSasl.sourceTU_fn_sasl_state.retTy rv⌝

theorem sasl_state_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "SASL") "state" = some (8, (.typedef "saslstate" (.int .u32)))) :
    PCMBodyValid prog cfg ext n "sasl_state" Curl.Lib.CurlSasl.sourceTU_fn_sasl_state (sasl_state_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Curl.Proof.Inferred.LibCurlSasl
