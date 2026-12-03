import Krb5.Code.src.lib.krad.«packet.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krad/packet.c`: bodies that call functions

`has_pkt_msgauth`, `idmap_init`, `krad_packet_bytes_needed`, `krad_packet_free`,
`krad_packet_get_attr`.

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

namespace Krb5.Proof.Inferred2.LibKradPacket

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `has_pkt_msgauth`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krad_attrset_get`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def has_pkt_msgauth_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrad.Packet.sourceTU_fn_has_pkt_msgauth.params.map (·.ty)
  retTy := Krb5.LibKrad.Packet.sourceTU_fn_has_pkt_msgauth.retTy
  ghost := BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4096 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4096) g.2.2.1 (.ptr (.typedef "krad_attrset" (.structTy "krad_attrset_st"))) g.2.2.2.1 ∗
    P0 g.2.2.2.2 [g.2.2.2.1,  ofIntCast IntKind.u8   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 80).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 80).toNat : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrad.Packet.sourceTU_fn_has_pkt_msgauth.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4096) g.2.2.1 (.ptr (.typedef "krad_attrset" (.structTy "krad_attrset_st"))) g.2.2.2.1

theorem has_pkt_msgauth_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "has_pkt_msgauth" ++ prog.globalEnv).lookup "krad_attrset_get" = none)
    (hce0 : enumConst? prog.tags "krad_attrset_get" = none)
    (hcp0 : prog.fnProtos "krad_attrset_get" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "krad_attrset" (.structTy "krad_attrset_st")))), (.typedef "krad_attr" (.int .u8)), (.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "krad_attrset" (.structTy "krad_attrset_st")))), (.typedef "krad_attr" (.int .u8)), (.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "krad_attrset" (.structTy "krad_attrset_st")))), (.typedef "krad_attr" (.int .u8)), (.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krad_attrset_get" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "krad_attrset" (.structTy "krad_attrset_st")))), (.typedef "krad_attr" (.int .u8)), (.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "krad_packet_st") "attrset" = some (4096, (.ptr (.typedef "krad_attrset" (.structTy "krad_attrset_st"))))) :
    PCMBodyValid prog cfg ext n "has_pkt_msgauth" Krb5.LibKrad.Packet.sourceTU_fn_has_pkt_msgauth (has_pkt_msgauth_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `idmap_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memset`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def idmap_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrad.Packet.sourceTU_fn_idmap_init.params.map (·.ty)
  retTy := Krb5.LibKrad.Packet.sourceTU_fn_idmap_init.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0),  Val.int IntKind.u64   (BitVec.ofNat 64    (sizeofTy tags     (CTy.typedef "idmap" (CTy.anonStruct [("x", (CTy.typedef "uchar" (CTy.int IntKind.u8)).array (some 32))]))))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrad.Packet.sourceTU_fn_idmap_init.retTy rv⌝

theorem idmap_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "idmap_init" ++ prog.globalEnv).lookup "memset" = none)
    (hce0 : enumConst? prog.tags "memset" = none)
    (hcp0 : prog.fnProtos "memset" = some ((PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memset" (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "idmap_init" Krb5.LibKrad.Packet.sourceTU_fn_idmap_init (idmap_init_inferred_spec prog.tags P0) := by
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

/-- `krad_packet_bytes_needed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
No specification is known here for `load_16_be`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krad_packet_bytes_needed_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrad.Packet.sourceTU_fn_krad_packet_bytes_needed.params.map (·.ty)
  retTy := Krb5.LibKrad.Packet.sourceTU_fn_krad_packet_bytes_needed.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BlockMeta × List UInt8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ (2 < g.2.2.2.2.2.2.2.1.length)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.int .i8)) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    BlockInfo g.2.2.1 g.2.2.2.2.2.2.1 ∗
    BytesAt g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + (BitVec.ofInt IntKind.i32.bits 2).toInt.toNat) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrad.Packet.sourceTU_fn_krad_packet_bytes_needed.retTy rv⌝

theorem krad_packet_bytes_needed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krad_packet_bytes_needed" ++ prog.globalEnv).lookup "load_16_be" = none)
    (hce0 : enumConst? prog.tags "load_16_be" = none)
    (hcp0 : prog.fnProtos "load_16_be" = some ((PCMFnSpec.handed [(.ptr (.const_ .void))] false (.int .u16) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.int .u16) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.int .u16) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "load_16_be" (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.int .u16) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_data") "length" = some (4, (.int .u32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "krad_packet_bytes_needed" Krb5.LibKrad.Packet.sourceTU_fn_krad_packet_bytes_needed (krad_packet_bytes_needed_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, bi0, bs0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krad_packet_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krad_attrset_free`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krad_packet_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrad.Packet.sourceTU_fn_krad_packet_free.params.map (·.ty)
  retTy := Krb5.LibKrad.Packet.sourceTU_fn_krad_packet_free.retTy
  ghost := BlockId × Nat × Frac × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4096 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4096) g.2.2.1 (.ptr (.typedef "krad_attrset" (.structTy "krad_attrset_st"))) g.2.2.2.1 ∗
    P0 g.2.2.2.2.1 [g.2.2.2.1] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrad.Packet.sourceTU_fn_krad_packet_free.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4096) g.2.2.1 (.ptr (.typedef "krad_attrset" (.structTy "krad_attrset_st"))) g.2.2.2.1

theorem krad_packet_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krad_packet_free" ++ prog.globalEnv).lookup "krad_attrset_free" = none)
    (hce0 : enumConst? prog.tags "krad_attrset_free" = none)
    (hcp0 : prog.fnProtos "krad_attrset_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "krad_attrset" (.structTy "krad_attrset_st")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "krad_attrset" (.structTy "krad_attrset_st")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "krad_attrset" (.structTy "krad_attrset_st")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krad_attrset_free" (PCMFnSpec.handed [(.ptr (.typedef "krad_attrset" (.structTy "krad_attrset_st")))] false .void P0))
    (hcl1 : (prog.fnStatics "krad_packet_free" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "krad_packet_st") "attrset" = some (4096, (.ptr (.typedef "krad_attrset" (.structTy "krad_attrset_st"))))) :
    PCMBodyValid prog cfg ext n "krad_packet_free" Krb5.LibKrad.Packet.sourceTU_fn_krad_packet_free (krad_packet_free_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krad_packet_get_attr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krad_attrset_get`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krad_packet_get_attr_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrad.Packet.sourceTU_fn_krad_packet_get_attr.params.map (·.ty)
  retTy := Krb5.LibKrad.Packet.sourceTU_fn_krad_packet_get_attr.retTy
  ghost := BlockId × Nat × BitVec 8 × BitVec 64 × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1, .int .u64 g.2.2.2.1] ∧ g.2.1 + 4096 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4096) g.2.2.2.2.1 (.ptr (.typedef "krad_attrset" (.structTy "krad_attrset_st"))) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2 [g.2.2.2.2.2.1, Val.int IntKind.u8 g.2.2.1, Val.int IntKind.u64 g.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrad.Packet.sourceTU_fn_krad_packet_get_attr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4096) g.2.2.2.2.1 (.ptr (.typedef "krad_attrset" (.structTy "krad_attrset_st"))) g.2.2.2.2.2.1

theorem krad_packet_get_attr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krad_packet_get_attr" ++ prog.globalEnv).lookup "krad_attrset_get" = none)
    (hce0 : enumConst? prog.tags "krad_attrset_get" = none)
    (hcp0 : prog.fnProtos "krad_attrset_get" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "krad_attrset" (.structTy "krad_attrset_st")))), (.typedef "krad_attr" (.int .u8)), (.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "krad_attrset" (.structTy "krad_attrset_st")))), (.typedef "krad_attr" (.int .u8)), (.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "krad_attrset" (.structTy "krad_attrset_st")))), (.typedef "krad_attr" (.int .u8)), (.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krad_attrset_get" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "krad_attrset" (.structTy "krad_attrset_st")))), (.typedef "krad_attr" (.int .u8)), (.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "krad_packet_st") "attrset" = some (4096, (.ptr (.typedef "krad_attrset" (.structTy "krad_attrset_st"))))) :
    PCMBodyValid prog cfg ext n "krad_packet_get_attr" Krb5.LibKrad.Packet.sourceTU_fn_krad_packet_get_attr (krad_packet_get_attr_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

end Krb5.Proof.Inferred2.LibKradPacket
