import Krb5.Code.src.lib.kadm5.«alt_prof.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/kadm5/alt_prof.c`: bodies that call functions

`kadm5_free_config_params`, `krb5_aprof_getvals`, `ulog_index`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Krb5/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred2.LibKadm5AltProf

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kadm5_free_config_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def kadm5_free_config_params_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.AltProf.sourceTU_fn_kadm5_free_config_params.params.map (·.ty)
  retTy := Krb5.LibKadm5.AltProf.sourceTU_fn_kadm5_free_config_params.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × Val × Val × Val × Val × Val × Val × Val × Val × Val × Val × G0 × G0 × G0 × G0 × G0 × G0 × G0 × G0 × G0 × G0 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 168 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 48) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 72) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 104) g.2.2.2.2.1 (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))) g.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 136) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 152) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 160) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 168) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKadm5.AltProf.sourceTU_fn_kadm5_free_config_params.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 48) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 72) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 104) g.2.2.2.2.1 (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))) g.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 136) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 152) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 160) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 168) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem kadm5_free_config_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kadm5_free_config_params" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_kadm5_config_params") "dbname" = some (32, (.ptr (.int .i8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_kadm5_config_params") "mkey_name" = some (72, (.ptr (.int .i8))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_kadm5_config_params") "stash_file" = some (64, (.ptr (.int .i8))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_kadm5_config_params") "keysalts" = some (104, (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple")))))
    (hfl4 : fieldLayout? prog.tags (.structTy "_kadm5_config_params") "admin_server" = some (24, (.ptr (.int .i8))))
    (hfl5 : fieldLayout? prog.tags (.structTy "_kadm5_config_params") "dict_file" = some (48, (.ptr (.int .i8))))
    (hfl6 : fieldLayout? prog.tags (.structTy "_kadm5_config_params") "acl_file" = some (40, (.ptr (.int .i8))))
    (hfl7 : fieldLayout? prog.tags (.structTy "_kadm5_config_params") "realm" = some (8, (.ptr (.int .i8))))
    (hfl8 : fieldLayout? prog.tags (.structTy "_kadm5_config_params") "iprop_logfile" = some (136, (.ptr (.int .i8))))
    (hfl9 : fieldLayout? prog.tags (.structTy "_kadm5_config_params") "iprop_listen" = some (168, (.ptr (.int .i8))))
    (hfl10 : fieldLayout? prog.tags (.structTy "_kadm5_config_params") "kadmind_listen" = some (152, (.ptr (.int .i8))))
    (hfl11 : fieldLayout? prog.tags (.structTy "_kadm5_config_params") "kpasswd_listen" = some (160, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "kadm5_free_config_params" Krb5.LibKadm5.AltProf.sourceTU_fn_kadm5_free_config_params (kadm5_free_config_params_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v7, v4, v0, v6, v5, v2, v1, v3, v8, v10, v11, v9, gc0, gc1, gc2, gc3, gc4, gc5, gc6, gc7, gc8, gc9, gc10, gc11⟩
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

/-- `krb5_aprof_getvals`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `profile_get_values`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_aprof_getvals_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.AltProf.sourceTU_fn_krb5_aprof_getvals.params.map (·.ty)
  retTy := Krb5.LibKadm5.AltProf.sourceTU_fn_krb5_aprof_getvals.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.AltProf.sourceTU_fn_krb5_aprof_getvals.retTy rv⌝

theorem krb5_aprof_getvals_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_aprof_getvals" ++ prog.globalEnv).lookup "profile_get_values" = none)
    (hce0 : enumConst? prog.tags "profile_get_values" = none)
    (hcp0 : prog.fnProtos "profile_get_values" = some ((PCMFnSpec.handed [(.typedef "profile_t" (.ptr (.structTy "_profile_t"))), (.ptr (.const_ (.ptr (.const_ (.int .i8))))), (.ptr (.ptr (.ptr (.int .i8))))] false (.int .i64) P0).retTy, (PCMFnSpec.handed [(.typedef "profile_t" (.ptr (.structTy "_profile_t"))), (.ptr (.const_ (.ptr (.const_ (.int .i8))))), (.ptr (.ptr (.ptr (.int .i8))))] false (.int .i64) P0).paramTys, (PCMFnSpec.handed [(.typedef "profile_t" (.ptr (.structTy "_profile_t"))), (.ptr (.const_ (.ptr (.const_ (.int .i8))))), (.ptr (.ptr (.ptr (.int .i8))))] false (.int .i64) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "profile_get_values" (PCMFnSpec.handed [(.typedef "profile_t" (.ptr (.structTy "_profile_t"))), (.ptr (.const_ (.ptr (.const_ (.int .i8))))), (.ptr (.ptr (.ptr (.int .i8))))] false (.int .i64) P0)) :
    PCMBodyValid prog cfg ext n "krb5_aprof_getvals" Krb5.LibKadm5.AltProf.sourceTU_fn_krb5_aprof_getvals (krb5_aprof_getvals_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, gc0⟩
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

/-- `ulog_index`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ulog_record_ptr`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ulog_index_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.AltProf.sourceTU_fn_ulog_index.params.map (·.ty)
  retTy := Krb5.LibKadm5.AltProf.sourceTU_fn_ulog_index.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 16 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 38 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 38) g.2.2.2.1 (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (.int .u16 g.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1,  ofIntCast IntKind.u64 (if IntKind.u16.signed = true then g.2.2.2.2.1.toInt else (↑g.2.2.2.2.1.toNat : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKadm5.AltProf.sourceTU_fn_ulog_index.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 38) g.2.2.2.1 (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (.int .u16 g.2.2.2.2.1)

theorem ulog_index_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ulog_index" ++ prog.globalEnv).lookup "ulog_record_ptr" = none)
    (hce0 : enumConst? prog.tags "ulog_record_ptr" = none)
    (hcp0 : prog.fnProtos "ulog_record_ptr" = some ((PCMFnSpec.handed [(.ptr (.typedef "kdb_hlog_t" (.structTy "kdb_hlog"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "kdb_hlog_t" (.structTy "kdb_hlog"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "kdb_hlog_t" (.structTy "kdb_hlog"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ulog_record_ptr" (PCMFnSpec.handed [(.ptr (.typedef "kdb_hlog_t" (.structTy "kdb_hlog"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "kdb_hlog") "kdb_block" = some (38, (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))) :
    PCMBodyValid prog cfg ext n "ulog_index" Krb5.LibKadm5.AltProf.sourceTU_fn_ulog_index (ulog_index_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end Krb5.Proof.Inferred2.LibKadm5AltProf
