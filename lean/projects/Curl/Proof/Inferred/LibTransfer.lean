import Curl.Code.lib.«transfer.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/transfer.c`: bodies proved under an inferred footprint

`Curl_init_CONNECT`, `Curl_xfer_write_is_paused`, `xfer_recv_shutdown_started`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibTransfer

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_init_CONNECT`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_init_CONNECT_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Transfer.sourceTU_fn_Curl_init_CONNECT.params.map (·.ty)
  retTy := Curl.Lib.Transfer.sourceTU_fn_Curl_init_CONNECT.retTy
  ghost := BlockId × Nat × Frac × Val × Val × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2689 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 400) g.2.2.1 (.ptr .void) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 472) g.2.2.1 (.typedef "curl_read_callback" (.fnPtr (.typedef "size_t" (.int .u64)) [(.ptr (.int .i8)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)) g.2.2.2.2.1 ∗
    PointsToAny tags g.1 (g.2.1 + 2256) (.typedef "curl_read_callback" (.fnPtr (.typedef "size_t" (.int .u64)) [(.ptr (.int .i8)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 2264) (.ptr .void) ∗
    PointsTo tags g.1 (g.2.1 + 2687) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 2689) (.int .u8) (.int .u8 g.2.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Transfer.sourceTU_fn_Curl_init_CONNECT.retTy rv⌝

theorem Curl_init_CONNECT_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "state" = some (1792, (.structTy "UrlState")))
    (hfl1 : fieldLayout? prog.tags (.structTy "UrlState") "fread_func" = some (464, (.typedef "curl_read_callback" (.fnPtr (.typedef "size_t" (.int .u64)) [(.ptr (.int .i8)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))))
    (hfl2 : fieldLayout? prog.tags (.structTy "Curl_easy") "set" = some (368, (.structTy "UserDefined")))
    (hfl3 : fieldLayout? prog.tags (.structTy "UserDefined") "fread_func_set" = some (104, (.typedef "curl_read_callback" (.fnPtr (.typedef "size_t" (.int .u64)) [(.ptr (.int .i8)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))))
    (hfl4 : fieldLayout? prog.tags (.structTy "UrlState") "in" = some (472, (.ptr .void)))
    (hfl5 : fieldLayout? prog.tags (.structTy "UserDefined") "in_set" = some (32, (.ptr .void)))
    (hfl6 : fieldLayout? prog.tags (.structTy "UrlState") "upload" = some (897, (.bitField (.typedef "curl_bit" (.int .u32)) 1 6)))
    (hfl7 : fieldLayout? prog.tags (.structTy "UrlState") "httpreq" = some (895, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hen0 : enumConst? prog.tags "HTTPREQ_PUT" = some 4)
    (hgl0 : (prog.fnStatics "Curl_init_CONNECT" ++ prog.globalEnv).lookup "HTTPREQ_PUT" = none) :
    PCMBodyValid prog cfg ext n "Curl_init_CONNECT" Curl.Lib.Transfer.sourceTU_fn_Curl_init_CONNECT (Curl_init_CONNECT_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v2, v0, v4, v5⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_xfer_write_is_paused`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def Curl_xfer_write_is_paused_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_write_is_paused.params.map (·.ty)
  retTy := Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_write_is_paused.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 224 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 224) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_write_is_paused.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 224) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem Curl_xfer_write_is_paused_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "req" = some (136, (.structTy "SingleRequest")))
    (hfl1 : fieldLayout? prog.tags (.structTy "SingleRequest") "writer" = some (80, (.anonStruct [("stack", (.ptr (.structTy "Curl_cwriter"))), ("paused", (.bitField (.typedef "curl_bit" (.int .u32)) 1 0))])))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("stack", (.ptr (.structTy "Curl_cwriter"))), ("paused", (.bitField (.typedef "curl_bit" (.int .u32)) 1 0))]) "paused" = some (8, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0))) :
    PCMBodyValid prog cfg ext n "Curl_xfer_write_is_paused" Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_write_is_paused (Curl_xfer_write_is_paused_inferred_spec prog.tags) := by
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

/-- `xfer_recv_shutdown_started`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def xfer_recv_shutdown_started_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Transfer.sourceTU_fn_xfer_recv_shutdown_started.params.map (·.ty)
  retTy := Curl.Lib.Transfer.sourceTU_fn_xfer_recv_shutdown_started.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 + 240 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 240) g.2.2.2.2.1 (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) (.int .i64 g.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Transfer.sourceTU_fn_xfer_recv_shutdown_started.retTy rv⌝

theorem xfer_recv_shutdown_started_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "conn" = some (8, (.ptr (.structTy "connectdata"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "connectdata") "chain" = some (216, (.structTy "Curl_cfchain")))
    (hfl2 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "shutdown_start_ms" = some (24, (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))))) :
    PCMBodyValid prog cfg ext n "xfer_recv_shutdown_started" Curl.Lib.Transfer.sourceTU_fn_xfer_recv_shutdown_started (xfer_recv_shutdown_started_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibTransfer
