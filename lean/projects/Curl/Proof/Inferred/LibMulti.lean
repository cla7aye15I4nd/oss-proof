import Curl.Code.lib.«multi.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/multi.c`: bodies proved under an inferred footprint

`Curl_is_connecting`, `Curl_multi_connchanged`, `Curl_multiplex_wanted`, `multi_posttransfer`,
`multi_timeouts_init`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibMulti

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_is_connecting`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def Curl_is_connecting_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Multi.sourceTU_fn_Curl_is_connecting.params.map (·.ty)
  retTy := Curl.Lib.Multi.sourceTU_fn_Curl_is_connecting.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2948 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2690) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2948) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Multi.sourceTU_fn_Curl_is_connecting.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2690) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2948) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2)

theorem Curl_is_connecting_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "mstate" = some (2948, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_easy") "state" = some (1792, (.structTy "UrlState")))
    (hfl2 : fieldLayout? prog.tags (.structTy "UrlState") "still_connecting" = some (898, (.bitField (.typedef "curl_bit" (.int .u32)) 1 6)))
    (hen0 : enumConst? prog.tags "MSTATE_DO" = some 7)
    (hgl0 : (prog.fnStatics "Curl_is_connecting" ++ prog.globalEnv).lookup "MSTATE_DO" = none) :
    PCMBodyValid prog cfg ext n "Curl_is_connecting" Curl.Lib.Multi.sourceTU_fn_Curl_is_connecting (Curl_is_connecting_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_multi_connchanged`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def Curl_multi_connchanged_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Multi.sourceTU_fn_Curl_multi_connchanged.params.map (·.ty)
  retTy := Curl.Lib.Multi.sourceTU_fn_Curl_multi_connchanged.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 588 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 588) (.int .u8) (.int .u8 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Multi.sourceTU_fn_Curl_multi_connchanged.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 588) (.int .u8)

theorem Curl_multi_connchanged_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_multi") "recheckstate" = some (588, (.bitField (.typedef "curl_bit" (.int .u32)) 1 2))) :
    PCMBodyValid prog cfg ext n "Curl_multi_connchanged" Curl.Lib.Multi.sourceTU_fn_Curl_multi_connchanged (Curl_multi_connchanged_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_multiplex_wanted`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def Curl_multiplex_wanted_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Multi.sourceTU_fn_Curl_multiplex_wanted.params.map (·.ty)
  retTy := Curl.Lib.Multi.sourceTU_fn_Curl_multiplex_wanted.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 588 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 588) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Multi.sourceTU_fn_Curl_multiplex_wanted.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 588) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem Curl_multiplex_wanted_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_multi") "multiplexing" = some (588, (.bitField (.typedef "curl_bit" (.int .u32)) 1 1))) :
    PCMBodyValid prog cfg ext n "Curl_multiplex_wanted" Curl.Lib.Multi.sourceTU_fn_Curl_multiplex_wanted (Curl_multiplex_wanted_inferred_spec prog.tags) := by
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

/-- `multi_posttransfer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def multi_posttransfer_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Multi.sourceTU_fn_multi_posttransfer.params.map (·.ty)
  retTy := Curl.Lib.Multi.sourceTU_fn_multi_posttransfer.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Multi.sourceTU_fn_multi_posttransfer.retTy rv⌝

theorem multi_posttransfer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "multi_posttransfer" Curl.Lib.Multi.sourceTU_fn_multi_posttransfer (multi_posttransfer_inferred_spec prog.tags) := by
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

/-- `multi_timeouts_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def multi_timeouts_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Multi.sourceTU_fn_multi_timeouts_init.params.map (·.ty)
  retTy := Curl.Lib.Multi.sourceTU_fn_multi_timeouts_init.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2221 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 2100) (.int .u8) (.int .u8 g.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 2221) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Multi.sourceTU_fn_multi_timeouts_init.retTy rv⌝

theorem multi_timeouts_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "state" = some (1792, (.structTy "UrlState")))
    (hfl1 : fieldLayout? prog.tags (.structTy "UrlState") "timeouts" = some (272, (.structTy "expire_timers")))
    (hfl2 : fieldLayout? prog.tags (.structTy "expire_timers") "first" = some (157, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hfl3 : fieldLayout? prog.tags (.structTy "expire_timers") "splaynode" = some (0, (.structTy "Curl_tree")))
    (hfl4 : fieldLayout? prog.tags (.structTy "Curl_tree") "registered" = some (36, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hen0 : enumConst? prog.tags "EXPIRE_LAST" = some 13)
    (hgl0 : (prog.fnStatics "multi_timeouts_init" ++ prog.globalEnv).lookup "EXPIRE_LAST" = none) :
    PCMBodyValid prog cfg ext n "multi_timeouts_init" Curl.Lib.Multi.sourceTU_fn_multi_timeouts_init (multi_timeouts_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibMulti
