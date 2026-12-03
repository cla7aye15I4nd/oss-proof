import Krb5.Code.src.lib.krb5.os.«sendto_kdc.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/krb5/os/sendto_kdc.c`: bodies proved under an inferred footprint

`cm_init_selstate`, `krb5_set_kdc_recv_hook`, `krb5_set_kdc_send_hook`, `socktype_for_transport`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKrb5OsSendtoKdc

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cm_init_selstate`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def cm_init_selstate_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Os.SendtoKdc.sourceTU_fn_cm_init_selstate.params.map (·.ty)
  retTy := Krb5.LibKrb5Os.SendtoKdc.sourceTU_fn_cm_init_selstate.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 8192 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 8192) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Os.SendtoKdc.sourceTU_fn_cm_init_selstate.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 8192) (.int .i32)

theorem cm_init_selstate_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "select_state") "nfds" = some (8192, (.int .i32))) :
    PCMBodyValid prog cfg ext n "cm_init_selstate" Krb5.LibKrb5Os.SendtoKdc.sourceTU_fn_cm_init_selstate (cm_init_selstate_inferred_spec prog.tags) := by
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

/-- `krb5_set_kdc_recv_hook`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_set_kdc_recv_hook_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Os.SendtoKdc.sourceTU_fn_krb5_set_kdc_recv_hook.params.map (·.ty)
  retTy := Krb5.LibKrb5Os.SendtoKdc.sourceTU_fn_krb5_set_kdc_recv_hook.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 248 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 240) (.typedef "krb5_post_recv_fn" (.fnPtr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr .void), (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 248) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Os.SendtoKdc.sourceTU_fn_krb5_set_kdc_recv_hook.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 240) (.typedef "krb5_post_recv_fn" (.fnPtr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr .void), (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 248) (.ptr .void)

theorem krb5_set_kdc_recv_hook_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_context") "kdc_recv_hook" = some (240, (.typedef "krb5_post_recv_fn" (.fnPtr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr .void), (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_context") "kdc_recv_hook_data" = some (248, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "krb5_set_kdc_recv_hook" Krb5.LibKrb5Os.SendtoKdc.sourceTU_fn_krb5_set_kdc_recv_hook (krb5_set_kdc_recv_hook_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_set_kdc_send_hook`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_set_kdc_send_hook_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Os.SendtoKdc.sourceTU_fn_krb5_set_kdc_send_hook.params.map (·.ty)
  retTy := Krb5.LibKrb5Os.SendtoKdc.sourceTU_fn_krb5_set_kdc_send_hook.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 232 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 224) (.typedef "krb5_pre_send_fn" (.fnPtr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr .void), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 232) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Os.SendtoKdc.sourceTU_fn_krb5_set_kdc_send_hook.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 224) (.typedef "krb5_pre_send_fn" (.fnPtr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr .void), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 232) (.ptr .void)

theorem krb5_set_kdc_send_hook_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_context") "kdc_send_hook" = some (224, (.typedef "krb5_pre_send_fn" (.fnPtr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr .void), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_context") "kdc_send_hook_data" = some (232, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "krb5_set_kdc_send_hook" Krb5.LibKrb5Os.SendtoKdc.sourceTU_fn_krb5_set_kdc_send_hook (krb5_set_kdc_send_hook_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `socktype_for_transport`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def socktype_for_transport_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Os.SendtoKdc.sourceTU_fn_socktype_for_transport.params.map (·.ty)
  retTy := Krb5.LibKrb5Os.SendtoKdc.sourceTU_fn_socktype_for_transport.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Os.SendtoKdc.sourceTU_fn_socktype_for_transport.retTy rv⌝

theorem socktype_for_transport_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "SOCK_DGRAM" = some 2)
    (hgl0 : (prog.fnStatics "socktype_for_transport" ++ prog.globalEnv).lookup "SOCK_DGRAM" = none)
    (hen1 : enumConst? prog.tags "SOCK_STREAM" = some 1)
    (hgl1 : (prog.fnStatics "socktype_for_transport" ++ prog.globalEnv).lookup "SOCK_STREAM" = none) :
    PCMBodyValid prog cfg ext n "socktype_for_transport" Krb5.LibKrb5Os.SendtoKdc.sourceTU_fn_socktype_for_transport (socktype_for_transport_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Krb5.Proof.Inferred.LibKrb5OsSendtoKdc
