import Curl.Code.lib.vdns.«doh.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/vdns/doh.c`: bodies that call functions

`de_init`, `doh_rdata`.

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

namespace Curl.Proof.Inferred2.LibVdnsDoh

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `de_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memset`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def de_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibVdns.Doh.sourceTU_fn_de_init.params.map (·.ty)
  retTy := Curl.LibVdns.Doh.sourceTU_fn_de_init.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 484 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 484) (.int .u32) ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0),  Val.int IntKind.u64 (BitVec.ofNat 64 (sizeofTy tags (CTy.structTy "dohentry")))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.LibVdns.Doh.sourceTU_fn_de_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 484) (.int .u32)

theorem de_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "de_init" ++ prog.globalEnv).lookup "memset" = none)
    (hce0 : enumConst? prog.tags "memset" = none)
    (hcp0 : prog.fnProtos "memset" = some ((PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memset" (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "dohentry") "ttl" = some (484, (.int .u32))) :
    PCMBodyValid prog cfg ext n "de_init" Curl.LibVdns.Doh.sourceTU_fn_de_init (de_init_inferred_spec prog.tags P0) := by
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

/-- `doh_rdata`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `doh_store_a`, `doh_store_aaaa`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def doh_rdata_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibVdns.Doh.sourceTU_fn_doh_rdata.params.map (·.ty)
  retTy := Curl.LibVdns.Doh.sourceTU_fn_doh_rdata.retTy
  ghost := BlockId × Nat × BitVec 16 × BitVec 16 × BitVec 32 × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u16 g.2.2.1, .int .u16 g.2.2.2.1, .int .i32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1, Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1, Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVdns.Doh.sourceTU_fn_doh_rdata.retTy rv⌝

theorem doh_rdata_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "doh_rdata" ++ prog.globalEnv).lookup "doh_store_a" = none)
    (hce0 : enumConst? prog.tags "doh_store_a" = none)
    (hcp0 : prog.fnProtos "doh_store_a" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.structTy "dohentry"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.structTy "dohentry"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.structTy "dohentry"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "doh_store_a" (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.structTy "dohentry"))] false .void P0))
    (hcl1 : (prog.fnStatics "doh_rdata" ++ prog.globalEnv).lookup "doh_store_aaaa" = none)
    (hce1 : enumConst? prog.tags "doh_store_aaaa" = none)
    (hcp1 : prog.fnProtos "doh_store_aaaa" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.structTy "dohentry"))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.structTy "dohentry"))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.structTy "dohentry"))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "doh_store_aaaa" (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.structTy "dohentry"))] false .void P1))
    (hen0 : enumConst? prog.tags "DOH_DNS_RDATA_LEN" = some 6)
    (hgl0 : (prog.fnStatics "doh_rdata" ++ prog.globalEnv).lookup "DOH_DNS_RDATA_LEN" = none)
    (hen1 : enumConst? prog.tags "DOH_OK" = some 0)
    (hgl1 : (prog.fnStatics "doh_rdata" ++ prog.globalEnv).lookup "DOH_OK" = none) :
    PCMBodyValid prog cfg ext n "doh_rdata" Curl.LibVdns.Doh.sourceTU_fn_doh_rdata (doh_rdata_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, _x3, b4, o4, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha4
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

end Curl.Proof.Inferred2.LibVdnsDoh
