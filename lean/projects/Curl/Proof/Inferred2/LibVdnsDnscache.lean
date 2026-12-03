import Curl.Code.lib.vdns.«dnscache.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/vdns/dnscache.c`: bodies that call functions

`Curl_dnscache_destroy`, `dnsc_id_matches_entry`, `dnscache_lock`, `dnscache_unlock`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Curl/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred2.LibVdnsDnscache

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_dnscache_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_hash_destroy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_dnscache_destroy_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibVdns.Dnscache.sourceTU_fn_Curl_dnscache_destroy.params.map (·.ty)
  retTy := Curl.LibVdns.Dnscache.sourceTU_fn_Curl_dnscache_destroy.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVdns.Dnscache.sourceTU_fn_Curl_dnscache_destroy.retTy rv⌝

theorem Curl_dnscache_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_dnscache_destroy" ++ prog.globalEnv).lookup "Curl_hash_destroy" = none)
    (hce0 : enumConst? prog.tags "Curl_hash_destroy" = none)
    (hcp0 : prog.fnProtos "Curl_hash_destroy" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_hash"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_hash"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_hash"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_hash_destroy" (PCMFnSpec.handed [(.ptr (.structTy "Curl_hash"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_dnscache") "entries" = some (0, (.structTy "Curl_hash"))) :
    PCMBodyValid prog cfg ext n "Curl_dnscache_destroy" Curl.LibVdns.Dnscache.sourceTU_fn_Curl_dnscache_destroy (Curl_dnscache_destroy_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dnsc_id_matches_entry`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `strcmp`, `curl_strequal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def dnsc_id_matches_entry_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibVdns.Dnscache.sourceTU_fn_dnsc_id_matches_entry.params.map (·.ty)
  retTy := Curl.LibVdns.Dnscache.sourceTU_fn_dnsc_id_matches_entry.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 64 × BitVec 16 × BitVec 16 × BitVec 16 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 + 30 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (.int .u16 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 28) g.2.2.2.2.1 (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (.int .u16 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 30) g.2.2.2.2.1 (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (.int .u16 g.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 36) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 36) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVdns.Dnscache.sourceTU_fn_dnsc_id_matches_entry.retTy rv⌝

theorem dnsc_id_matches_entry_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "dnsc_id_matches_entry" ++ prog.globalEnv).lookup "strcmp" = none)
    (hce0 : enumConst? prog.tags "strcmp" = none)
    (hcp0 : prog.fnProtos "strcmp" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "strcmp" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "dnsc_id_matches_entry" ++ prog.globalEnv).lookup "curl_strequal" = none)
    (hce1 : enumConst? prog.tags "curl_strequal" = none)
    (hcp1 : prog.fnProtos "curl_strequal" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P1).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P1).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "curl_strequal" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_dns_entry") "hostlen" = some (28, (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "dnsc_id") "port" = some (16, (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "Curl_dns_entry") "port" = some (30, (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))))
    (hfl3 : fieldLayout? prog.tags (.structTy "dnsc_id") "name" = some (0, (.structTy "Curl_str")))
    (hfl4 : fieldLayout? prog.tags (.structTy "Curl_str") "len" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl5 : fieldLayout? prog.tags (.structTy "Curl_str") "str" = some (0, (.ptr (.const_ (.int .i8)))))
    (hfl6 : fieldLayout? prog.tags (.structTy "Curl_dns_entry") "hostname" = some (36, (.array (.int .i8) (some 1)))) :
    PCMBodyValid prog cfg ext n "dnsc_id_matches_entry" Curl.LibVdns.Dnscache.sourceTU_fn_dnsc_id_matches_entry (dnsc_id_matches_entry_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v4, v3, v1, v0, v2, gc0, gc1⟩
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

/-- `dnscache_lock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_share_lock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def dnscache_lock_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibVdns.Dnscache.sourceTU_fn_dnscache_lock.params.map (·.ty)
  retTy := Curl.LibVdns.Dnscache.sourceTU_fn_dnscache_lock.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_share")) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVdns.Dnscache.sourceTU_fn_dnscache_lock.retTy rv⌝

theorem dnscache_lock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "dnscache_lock" ++ prog.globalEnv).lookup "Curl_share_lock" = none)
    (hce0 : enumConst? prog.tags "Curl_share_lock" = none)
    (hcp0 : prog.fnProtos "Curl_share_lock" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32)), (.typedef "curl_lock_access" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32)), (.typedef "curl_lock_access" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32)), (.typedef "curl_lock_access" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_share_lock" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32)), (.typedef "curl_lock_access" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "share" = some (40, (.ptr (.structTy "Curl_share"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_share") "dnscache" = some (224, (.structTy "Curl_dnscache")))
    (hen0 : enumConst? prog.tags "CURL_LOCK_DATA_DNS" = some 3)
    (hgl0 : (prog.fnStatics "dnscache_lock" ++ prog.globalEnv).lookup "CURL_LOCK_DATA_DNS" = none)
    (hen1 : enumConst? prog.tags "CURL_LOCK_ACCESS_SINGLE" = some 2)
    (hgl1 : (prog.fnStatics "dnscache_lock" ++ prog.globalEnv).lookup "CURL_LOCK_ACCESS_SINGLE" = none) :
    PCMBodyValid prog cfg ext n "dnscache_lock" Curl.LibVdns.Dnscache.sourceTU_fn_dnscache_lock (dnscache_lock_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, gc0⟩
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

/-- `dnscache_unlock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_share_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def dnscache_unlock_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibVdns.Dnscache.sourceTU_fn_dnscache_unlock.params.map (·.ty)
  retTy := Curl.LibVdns.Dnscache.sourceTU_fn_dnscache_unlock.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_share")) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVdns.Dnscache.sourceTU_fn_dnscache_unlock.retTy rv⌝

theorem dnscache_unlock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "dnscache_unlock" ++ prog.globalEnv).lookup "Curl_share_unlock" = none)
    (hce0 : enumConst? prog.tags "Curl_share_unlock" = none)
    (hcp0 : prog.fnProtos "Curl_share_unlock" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_share_unlock" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "share" = some (40, (.ptr (.structTy "Curl_share"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_share") "dnscache" = some (224, (.structTy "Curl_dnscache")))
    (hen0 : enumConst? prog.tags "CURL_LOCK_DATA_DNS" = some 3)
    (hgl0 : (prog.fnStatics "dnscache_unlock" ++ prog.globalEnv).lookup "CURL_LOCK_DATA_DNS" = none) :
    PCMBodyValid prog cfg ext n "dnscache_unlock" Curl.LibVdns.Dnscache.sourceTU_fn_dnscache_unlock (dnscache_unlock_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Curl.Proof.Inferred2.LibVdnsDnscache
