import Krb5.Code.src.lib.krb5.os.«locate_kdc.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krb5/os/locate_kdc.c`: bodies that call functions

`k5_locate_kdc`, `mark_entry`.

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

namespace Krb5.Proof.Inferred2.LibKrb5OsLocateKdc

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_locate_kdc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_locate_server`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_locate_kdc_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Os.LocateKdc.sourceTU_fn_k5_locate_kdc.params.map (·.ty)
  retTy := Krb5.LibKrb5Os.LocateKdc.sourceTU_fn_k5_locate_kdc.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int (if true = true then IntKind.u32 else IntKind.i32)   (BitVec.ofInt (if true = true then IntKind.u32 else IntKind.i32).bits    (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))),  Val.int IntKind.u32 g.2.2.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int (if true = true then IntKind.u32 else IntKind.i32)   (BitVec.ofInt (if true = true then IntKind.u32 else IntKind.i32).bits    (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int))),  Val.int IntKind.u32 g.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Os.LocateKdc.sourceTU_fn_k5_locate_kdc.retTy rv⌝

theorem k5_locate_kdc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_locate_kdc" ++ prog.globalEnv).lookup "k5_locate_server" = none)
    (hce0 : enumConst? prog.tags "k5_locate_server" = none)
    (hcp0 : prog.fnProtos "k5_locate_server" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.structTy "serverlist")), (.enumTy "locate_service_type" true), (.typedef "krb5_boolean" (.int .u32))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.structTy "serverlist")), (.enumTy "locate_service_type" true), (.typedef "krb5_boolean" (.int .u32))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.structTy "serverlist")), (.enumTy "locate_service_type" true), (.typedef "krb5_boolean" (.int .u32))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_locate_server" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.structTy "serverlist")), (.enumTy "locate_service_type" true), (.typedef "krb5_boolean" (.int .u32))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hen0 : enumConst? prog.tags "locate_service_primary_kdc" = some 2)
    (hgl0 : (prog.fnStatics "k5_locate_kdc" ++ prog.globalEnv).lookup "locate_service_primary_kdc" = none)
    (hen1 : enumConst? prog.tags "locate_service_kdc" = some 1)
    (hgl1 : (prog.fnStatics "k5_locate_kdc" ++ prog.globalEnv).lookup "locate_service_kdc" = none) :
    PCMBodyValid prog cfg ext n "k5_locate_kdc" Krb5.LibKrb5Os.LocateKdc.sourceTU_fn_k5_locate_kdc (k5_locate_kdc_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3, _x4, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `mark_entry`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `server_list_contains`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def mark_entry_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Os.LocateKdc.sourceTU_fn_mark_entry.params.map (·.ty)
  retTy := Krb5.LibKrb5Os.LocateKdc.sourceTU_fn_mark_entry.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 44 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 44) (.int .i32) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 16) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Os.LocateKdc.sourceTU_fn_mark_entry.retTy rv⌝

theorem mark_entry_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "mark_entry" ++ prog.globalEnv).lookup "server_list_contains" = none)
    (hce0 : enumConst? prog.tags "server_list_contains" = none)
    (hcp0 : prog.fnProtos "server_list_contains" = some ((PCMFnSpec.handed [(.ptr (.structTy "serverlist")), (.ptr (.structTy "server_entry"))] false (.typedef "krb5_boolean" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "serverlist")), (.ptr (.structTy "server_entry"))] false (.typedef "krb5_boolean" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "serverlist")), (.ptr (.structTy "server_entry"))] false (.typedef "krb5_boolean" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "server_list_contains" (PCMFnSpec.handed [(.ptr (.structTy "serverlist")), (.ptr (.structTy "server_entry"))] false (.typedef "krb5_boolean" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "serverlist") "nservers" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "kdclist_entry") "server" = some (16, (.structTy "server_entry")))
    (hfl2 : fieldLayout? prog.tags (.structTy "server_entry") "primary" = some (28, (.int .i32))) :
    PCMBodyValid prog cfg ext n "mark_entry" Krb5.LibKrb5Os.LocateKdc.sourceTU_fn_mark_entry (mark_entry_inferred_spec prog.tags P0) := by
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

end Krb5.Proof.Inferred2.LibKrb5OsLocateKdc
