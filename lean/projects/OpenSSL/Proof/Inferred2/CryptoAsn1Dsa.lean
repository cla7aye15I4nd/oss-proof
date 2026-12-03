import OpenSSL.Code.crypto.«asn1_dsa.c»
import OpenSSL.Proof.Inferred.CryptoAsn1Dsa
import SepLogic.PCM.AutoSegment

/-!
# `crypto/asn1_dsa.c`: bodies that call functions

`PACKET_peek_1`, `PACKET_peek_bytes`, `WPACKET_is_null_buf`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`OpenSSL/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred2.CryptoAsn1Dsa

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PACKET_peek_1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `PACKET_remaining`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def PACKET_peek_1_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_PACKET_peek_1.params.map (·.ty)
  retTy := OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_PACKET_peek_1.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.const_ (.int .u8))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .u32) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.const_ (.int .u8)) (.int .u8 g.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_PACKET_peek_1.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.const_ (.int .u8))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .u32) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.const_ (.int .u8)) (.int .u8 g.2.2.2.2.2.2.2.2)

theorem PACKET_peek_1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "PACKET_peek_1" ++ prog.globalEnv).lookup "PACKET_remaining" = none)
    (hce0 : enumConst? prog.tags "PACKET_remaining" = none)
    (hcp0 : prog.fnProtos "PACKET_remaining" = some ((OpenSSL.Proof.Inferred.CryptoAsn1Dsa.PACKET_remaining_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoAsn1Dsa.PACKET_remaining_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoAsn1Dsa.PACKET_remaining_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "PACKET_remaining" (OpenSSL.Proof.Inferred.CryptoAsn1Dsa.PACKET_remaining_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("curr", (.ptr (.const_ (.int .u8)))), ("msgstart", (.ptr (.const_ (.int .u8)))), ("remaining", (.typedef "size_t" (.int .u64)))]) "curr" = some (0, (.ptr (.const_ (.int .u8))))) :
    PCMBodyValid prog cfg ext n "PACKET_peek_1" OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_PACKET_peek_1 (PACKET_peek_1_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v2⟩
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

/-- `PACKET_peek_bytes`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `PACKET_remaining`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def PACKET_peek_bytes_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_PACKET_peek_bytes.params.map (·.ty)
  retTy := OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_PACKET_peek_bytes.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × Frac × Val × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.const_ (.int .u8))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.int .u8)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_PACKET_peek_bytes.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.const_ (.int .u8))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.int .u8)))

theorem PACKET_peek_bytes_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "PACKET_peek_bytes" ++ prog.globalEnv).lookup "PACKET_remaining" = none)
    (hce0 : enumConst? prog.tags "PACKET_remaining" = none)
    (hcp0 : prog.fnProtos "PACKET_remaining" = some ((OpenSSL.Proof.Inferred.CryptoAsn1Dsa.PACKET_remaining_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoAsn1Dsa.PACKET_remaining_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoAsn1Dsa.PACKET_remaining_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "PACKET_remaining" (OpenSSL.Proof.Inferred.CryptoAsn1Dsa.PACKET_remaining_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("curr", (.ptr (.const_ (.int .u8)))), ("msgstart", (.ptr (.const_ (.int .u8)))), ("remaining", (.typedef "size_t" (.int .u64)))]) "curr" = some (0, (.ptr (.const_ (.int .u8))))) :
    PCMBodyValid prog cfg ext n "PACKET_peek_bytes" OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_PACKET_peek_bytes (PACKET_peek_bytes_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, v1, v0⟩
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

/-- `WPACKET_is_null_buf`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `WPACKET_is_null_buf_int`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def WPACKET_is_null_buf_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_WPACKET_is_null_buf.params.map (·.ty)
  retTy := OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_WPACKET_is_null_buf.retTy
  ghost := BlockId × Nat × Frac × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "BUF_MEM" (.structTy "buf_mem_st"))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.int .u8)) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_WPACKET_is_null_buf.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "BUF_MEM" (.structTy "buf_mem_st"))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.int .u8)) g.2.2.2.2

theorem WPACKET_is_null_buf_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "WPACKET_is_null_buf" ++ prog.globalEnv).lookup "WPACKET_is_null_buf_int" = none)
    (hce0 : enumConst? prog.tags "WPACKET_is_null_buf_int" = none)
    (hcp0 : prog.fnProtos "WPACKET_is_null_buf_int" = some ((OpenSSL.Proof.Inferred.CryptoAsn1Dsa.WPACKET_is_null_buf_int_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoAsn1Dsa.WPACKET_is_null_buf_int_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoAsn1Dsa.WPACKET_is_null_buf_int_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "WPACKET_is_null_buf_int" (OpenSSL.Proof.Inferred.CryptoAsn1Dsa.WPACKET_is_null_buf_int_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "WPACKET_is_null_buf" OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_WPACKET_is_null_buf (WPACKET_is_null_buf_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.CryptoAsn1Dsa
