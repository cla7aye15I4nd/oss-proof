import Curl.Code.lib.«cfilters.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/cfilters.c`: bodies proved under an inferred footprint

`Curl_cf_def_adjust_pollset`, `Curl_cf_def_cntrl`, `Curl_cf_def_shutdown`, `Curl_cfchain_init`,
`Curl_cfchain_init_child`, `Curl_protocol_for_transport`, `Curl_socktype_for_transport`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibCfilters

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_cf_def_adjust_pollset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_cf_def_adjust_pollset_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Cfilters.sourceTU_fn_Curl_cf_def_adjust_pollset.params.map (·.ty)
  retTy := Curl.Lib.Cfilters.sourceTU_fn_Curl_cf_def_adjust_pollset.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Cfilters.sourceTU_fn_Curl_cf_def_adjust_pollset.retTy rv⌝

theorem Curl_cf_def_adjust_pollset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "Curl_cf_def_adjust_pollset" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "Curl_cf_def_adjust_pollset" Curl.Lib.Cfilters.sourceTU_fn_Curl_cf_def_adjust_pollset (Curl_cf_def_adjust_pollset_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2⟩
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

/-- `Curl_cf_def_cntrl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_cf_def_cntrl_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Cfilters.sourceTU_fn_Curl_cf_def_cntrl.params.map (·.ty)
  retTy := Curl.Lib.Cfilters.sourceTU_fn_Curl_cf_def_cntrl.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1, .int .i32 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Cfilters.sourceTU_fn_Curl_cf_def_cntrl.retTy rv⌝

theorem Curl_cf_def_cntrl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "Curl_cf_def_cntrl" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "Curl_cf_def_cntrl" Curl.Lib.Cfilters.sourceTU_fn_Curl_cf_def_cntrl (Curl_cf_def_cntrl_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, b4, o4⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_cf_def_shutdown`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_cf_def_shutdown_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Cfilters.sourceTU_fn_Curl_cf_def_shutdown.params.map (·.ty)
  retTy := Curl.Lib.Cfilters.sourceTU_fn_Curl_cf_def_shutdown.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2 + 0) (.int .u8)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Cfilters.sourceTU_fn_Curl_cf_def_shutdown.retTy rv⌝

theorem Curl_cf_def_shutdown_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "Curl_cf_def_shutdown" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "Curl_cf_def_shutdown" Curl.Lib.Cfilters.sourceTU_fn_Curl_cf_def_shutdown (Curl_cf_def_shutdown_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2⟩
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

/-- `Curl_cfchain_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def Curl_cfchain_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_init.params.map (·.ty)
  retTy := Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u8 g.2.2.2.2.1] ∧ g.2.1 + 44 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.structTy "Curl_cfilter")) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.structTy "connectdata")) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.structTy "Curl_cfchain")) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "curl_socket_t" (.int .i32)) ∗
    PointsToRW tags g.1 (g.2.1 + 44) (.int .u8) (.int .u8 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.structTy "Curl_cfilter")) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.structTy "connectdata")) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.structTy "Curl_cfchain")) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "curl_socket_t" (.int .i32)) ∗
    PointsToAny tags g.1 (g.2.1 + 44) (.int .u8)

theorem Curl_cfchain_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "cf" = some (0, (.ptr (.structTy "Curl_cfilter"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "parent" = some (16, (.ptr (.structTy "Curl_cfchain"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "conn" = some (8, (.ptr (.structTy "connectdata"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "sock" = some (40, (.typedef "curl_socket_t" (.int .i32))))
    (hfl4 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "shutdown_start_ms" = some (24, (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64)))))
    (hfl5 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "primary" = some (44, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hfl6 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "ipv6" = some (44, (.bitField (.typedef "curl_bit" (.int .u32)) 1 1))) :
    PCMBodyValid prog cfg ext n "Curl_cfchain_init" Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_init (Curl_cfchain_init_inferred_spec prog.tags) := by
  pcm_enter_ext
  rcases _g with ⟨b0, o0, b1, o1, _x2, v5⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_cfchain_init_child`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def Curl_cfchain_init_child_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_init_child.params.map (·.ty)
  retTy := Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_init_child.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × Val × BitVec 64 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 44 < ptrDiffLimit ∧ g.2.2.2.1 + 44 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.structTy "Curl_cfilter")) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.structTy "connectdata")) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.structTy "Curl_cfchain")) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "curl_socket_t" (.int .i32)) ∗
    PointsToRW tags g.1 (g.2.1 + 44) (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.structTy "connectdata")) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) (.int .i64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 44) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_init_child.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.structTy "Curl_cfilter")) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.structTy "connectdata")) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.structTy "Curl_cfchain")) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "curl_socket_t" (.int .i32)) ∗
    PointsToAny tags g.1 (g.2.1 + 44) (.int .u8) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.structTy "connectdata")) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) (.int .i64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 44) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2)

theorem Curl_cfchain_init_child_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "cf" = some (0, (.ptr (.structTy "Curl_cfilter"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "parent" = some (16, (.ptr (.structTy "Curl_cfchain"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "conn" = some (8, (.ptr (.structTy "connectdata"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "sock" = some (40, (.typedef "curl_socket_t" (.int .i32))))
    (hfl4 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "shutdown_start_ms" = some (24, (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64)))))
    (hfl5 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "primary" = some (44, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hfl6 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "ipv6" = some (44, (.bitField (.typedef "curl_bit" (.int .u32)) 1 1))) :
    PCMBodyValid prog cfg ext n "Curl_cfchain_init_child" Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_init_child (Curl_cfchain_init_child_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v8, v2, v5, v7⟩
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

/-- `Curl_protocol_for_transport`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_protocol_for_transport_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Cfilters.sourceTU_fn_Curl_protocol_for_transport.params.map (·.ty)
  retTy := Curl.Lib.Cfilters.sourceTU_fn_Curl_protocol_for_transport.retTy
  ghost := BitVec 8
  pre := fun g args =>
    ⌜args = [.int .u8 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Cfilters.sourceTU_fn_Curl_protocol_for_transport.retTy rv⌝

theorem Curl_protocol_for_transport_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "IPPROTO_TCP" = some 6)
    (hgl0 : (prog.fnStatics "Curl_protocol_for_transport" ++ prog.globalEnv).lookup "IPPROTO_TCP" = none)
    (hen1 : enumConst? prog.tags "IPPROTO_IP" = some 0)
    (hgl1 : (prog.fnStatics "Curl_protocol_for_transport" ++ prog.globalEnv).lookup "IPPROTO_IP" = none)
    (hen2 : enumConst? prog.tags "IPPROTO_UDP" = some 17)
    (hgl2 : (prog.fnStatics "Curl_protocol_for_transport" ++ prog.globalEnv).lookup "IPPROTO_UDP" = none) :
    PCMBodyValid prog cfg ext n "Curl_protocol_for_transport" Curl.Lib.Cfilters.sourceTU_fn_Curl_protocol_for_transport (Curl_protocol_for_transport_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_socktype_for_transport`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_socktype_for_transport_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Cfilters.sourceTU_fn_Curl_socktype_for_transport.params.map (·.ty)
  retTy := Curl.Lib.Cfilters.sourceTU_fn_Curl_socktype_for_transport.retTy
  ghost := BitVec 8
  pre := fun g args =>
    ⌜args = [.int .u8 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Cfilters.sourceTU_fn_Curl_socktype_for_transport.retTy rv⌝

theorem Curl_socktype_for_transport_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "SOCK_STREAM" = some 1)
    (hgl0 : (prog.fnStatics "Curl_socktype_for_transport" ++ prog.globalEnv).lookup "SOCK_STREAM" = none)
    (hen1 : enumConst? prog.tags "SOCK_DGRAM" = some 2)
    (hgl1 : (prog.fnStatics "Curl_socktype_for_transport" ++ prog.globalEnv).lookup "SOCK_DGRAM" = none) :
    PCMBodyValid prog cfg ext n "Curl_socktype_for_transport" Curl.Lib.Cfilters.sourceTU_fn_Curl_socktype_for_transport (Curl_socktype_for_transport_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Curl.Proof.Inferred.LibCfilters
