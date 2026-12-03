import Curl.Code.lib.«cf-socket.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/cf-socket.c`: bodies proved under an inferred footprint

`__bswap_16`, `__bswap_32`, `cf_is_socket`, `cf_socktype`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibCfSocket

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `__bswap_16`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def __bswap_16_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.CfSocket.sourceTU_fn___bswap_16.params.map (·.ty)
  retTy := Curl.Lib.CfSocket.sourceTU_fn___bswap_16.retTy
  ghost := BitVec 16
  pre := fun g args =>
    ⌜args = [.int .u16 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.CfSocket.sourceTU_fn___bswap_16.retTy rv⌝

theorem __bswap_16_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "__bswap_16" Curl.Lib.CfSocket.sourceTU_fn___bswap_16 (__bswap_16_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `__bswap_32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def __bswap_32_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.CfSocket.sourceTU_fn___bswap_32.params.map (·.ty)
  retTy := Curl.Lib.CfSocket.sourceTU_fn___bswap_32.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.CfSocket.sourceTU_fn___bswap_32.retTy rv⌝

theorem __bswap_32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "__bswap_32" Curl.Lib.CfSocket.sourceTU_fn___bswap_32 (__bswap_32_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cf_is_socket`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def cf_is_socket_inferred_spec (tags : TypeEnv) (_b1 : BlockId) (_b2 : BlockId) (_b3 : BlockId) (_b4 : BlockId) : PCMFnSpec where
  paramTys := Curl.Lib.CfSocket.sourceTU_fn_cf_is_socket.params.map (·.ty)
  retTy := Curl.Lib.CfSocket.sourceTU_fn_cf_is_socket.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.structTy "Curl_cftype"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.CfSocket.sourceTU_fn_cf_is_socket.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.structTy "Curl_cftype"))) g.2.2.2

theorem cf_is_socket_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId} {b3 : BlockId} {b4 : BlockId}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_cfilter") "cft" = some (0, (.ptr (.const_ (.structTy "Curl_cftype")))))
    (hgv1 : (prog.fnStatics "cf_is_socket" ++ prog.globalEnv).lookup "Curl_cft_tcp" = some (b1, (.structTy "Curl_cftype")))
    (hgv2 : (prog.fnStatics "cf_is_socket" ++ prog.globalEnv).lookup "Curl_cft_udp" = some (b2, (.structTy "Curl_cftype")))
    (hgv3 : (prog.fnStatics "cf_is_socket" ++ prog.globalEnv).lookup "Curl_cft_unix" = some (b3, (.structTy "Curl_cftype")))
    (hgv4 : (prog.fnStatics "cf_is_socket" ++ prog.globalEnv).lookup "Curl_cft_tcp_accept" = some (b4, (.structTy "Curl_cftype"))) :
    PCMBodyValid prog cfg ext n "cf_is_socket" Curl.Lib.CfSocket.sourceTU_fn_cf_is_socket (cf_is_socket_inferred_spec prog.tags b1 b2 b3 b4) := by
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

/-- `cf_socktype`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def cf_socktype_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.CfSocket.sourceTU_fn_cf_socktype.params.map (·.ty)
  retTy := Curl.Lib.CfSocket.sourceTU_fn_cf_socktype.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.CfSocket.sourceTU_fn_cf_socktype.retTy rv⌝

theorem cf_socktype_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "SOCK_CLOEXEC" = some 524288)
    (hgl0 : (prog.fnStatics "cf_socktype" ++ prog.globalEnv).lookup "SOCK_CLOEXEC" = none)
    (hen1 : enumConst? prog.tags "SOCK_NONBLOCK" = some 2048)
    (hgl1 : (prog.fnStatics "cf_socktype" ++ prog.globalEnv).lookup "SOCK_NONBLOCK" = none) :
    PCMBodyValid prog cfg ext n "cf_socktype" Curl.Lib.CfSocket.sourceTU_fn_cf_socktype (cf_socktype_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Curl.Proof.Inferred.LibCfSocket
