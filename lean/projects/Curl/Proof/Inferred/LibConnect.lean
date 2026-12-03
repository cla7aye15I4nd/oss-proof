import Curl.Code.lib.«connect.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/connect.c`: bodies proved under an inferred footprint

`Curl_cf_get_origin`, `Curl_cfchain_get_via_peer`, `Curl_conn_get_destination`,
`Curl_conn_get_first_peer`, `Curl_conn_get_origin`, `cfchain_get_destination`,
`cfchain_get_first_peer`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibConnect

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_cf_get_origin`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def Curl_cf_get_origin_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Connect.sourceTU_fn_Curl_cf_get_origin.params.map (·.ty)
  retTy := Curl.Lib.Connect.sourceTU_fn_Curl_cf_get_origin.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 + 44 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_cfchain")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 44) g.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 32) g.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Connect.sourceTU_fn_Curl_cf_get_origin.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_cfchain")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 44) g.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 32) g.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.2.2.2

theorem Curl_cf_get_origin_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_cfilter") "chain" = some (24, (.ptr (.structTy "Curl_cfchain"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "conn" = some (8, (.ptr (.structTy "connectdata"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "primary" = some (44, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hfl3 : fieldLayout? prog.tags (.structTy "connectdata") "origin" = some (16, (.ptr (.structTy "Curl_peer"))))
    (hfl4 : fieldLayout? prog.tags (.structTy "connectdata") "origin2" = some (32, (.ptr (.structTy "Curl_peer")))) :
    PCMBodyValid prog cfg ext n "Curl_cf_get_origin" Curl.Lib.Connect.sourceTU_fn_Curl_cf_get_origin (Curl_cf_get_origin_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v2, v3, v4⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_cfchain_get_via_peer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def Curl_cfchain_get_via_peer_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Connect.sourceTU_fn_Curl_cfchain_get_via_peer.params.map (·.ty)
  retTy := Curl.Lib.Connect.sourceTU_fn_Curl_cfchain_get_via_peer.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 44 < ptrDiffLimit ∧ g.2.2.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 44) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Connect.sourceTU_fn_Curl_cfchain_get_via_peer.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 44) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.2

theorem Curl_cfchain_get_via_peer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "conn" = some (8, (.ptr (.structTy "connectdata"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "primary" = some (44, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hfl2 : fieldLayout? prog.tags (.structTy "connectdata") "via_peer" = some (24, (.ptr (.structTy "Curl_peer"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "connectdata") "via_peer2" = some (40, (.ptr (.structTy "Curl_peer")))) :
    PCMBodyValid prog cfg ext n "Curl_cfchain_get_via_peer" Curl.Lib.Connect.sourceTU_fn_Curl_cfchain_get_via_peer (Curl_cfchain_get_via_peer_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v2, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_conn_get_destination`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_conn_get_destination_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Connect.sourceTU_fn_Curl_conn_get_destination.params.map (·.ty)
  retTy := Curl.Lib.Connect.sourceTU_fn_Curl_conn_get_destination.retTy
  ghost := BlockId × Nat × Frac × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Connect.sourceTU_fn_Curl_conn_get_destination.retTy rv⌝

theorem Curl_conn_get_destination_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "connectdata") "via_peer" = some (24, (.ptr (.structTy "Curl_peer"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "connectdata") "origin" = some (16, (.ptr (.structTy "Curl_peer")))) :
    PCMBodyValid prog cfg ext n "Curl_conn_get_destination" Curl.Lib.Connect.sourceTU_fn_Curl_conn_get_destination (Curl_conn_get_destination_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_conn_get_first_peer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_conn_get_first_peer_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Connect.sourceTU_fn_Curl_conn_get_first_peer.params.map (·.ty)
  retTy := Curl.Lib.Connect.sourceTU_fn_Curl_conn_get_first_peer.retTy
  ghost := BlockId × Nat × Frac × Val × Val × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 192 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 168) g.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 192) g.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Connect.sourceTU_fn_Curl_conn_get_first_peer.retTy rv⌝

theorem Curl_conn_get_first_peer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "connectdata") "socks_proxy" = some (168, (.structTy "proxy_info")))
    (hfl1 : fieldLayout? prog.tags (.structTy "proxy_info") "peer" = some (0, (.ptr (.structTy "Curl_peer"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "connectdata") "http_proxy" = some (192, (.structTy "proxy_info")))
    (hfl3 : fieldLayout? prog.tags (.structTy "connectdata") "via_peer" = some (24, (.ptr (.structTy "Curl_peer"))))
    (hfl4 : fieldLayout? prog.tags (.structTy "connectdata") "origin" = some (16, (.ptr (.structTy "Curl_peer")))) :
    PCMBodyValid prog cfg ext n "Curl_conn_get_first_peer" Curl.Lib.Connect.sourceTU_fn_Curl_conn_get_first_peer (Curl_conn_get_first_peer_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v3, v2, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_conn_get_origin`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def Curl_conn_get_origin_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Connect.sourceTU_fn_Curl_conn_get_origin.params.map (·.ty)
  retTy := Curl.Lib.Connect.sourceTU_fn_Curl_conn_get_origin.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Connect.sourceTU_fn_Curl_conn_get_origin.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2

theorem Curl_conn_get_origin_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "connectdata") "origin" = some (16, (.ptr (.structTy "Curl_peer")))) :
    PCMBodyValid prog cfg ext n "Curl_conn_get_origin" Curl.Lib.Connect.sourceTU_fn_Curl_conn_get_origin (Curl_conn_get_origin_inferred_spec prog.tags) := by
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

/-- `cfchain_get_destination`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def cfchain_get_destination_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Connect.sourceTU_fn_cfchain_get_destination.params.map (·.ty)
  retTy := Curl.Lib.Connect.sourceTU_fn_cfchain_get_destination.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × Val × Val × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 44 < ptrDiffLimit ∧ g.2.2.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 44) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Connect.sourceTU_fn_cfchain_get_destination.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 44) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.2.2.2

theorem cfchain_get_destination_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "conn" = some (8, (.ptr (.structTy "connectdata"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "primary" = some (44, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hfl2 : fieldLayout? prog.tags (.structTy "connectdata") "via_peer" = some (24, (.ptr (.structTy "Curl_peer"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "connectdata") "origin" = some (16, (.ptr (.structTy "Curl_peer"))))
    (hfl4 : fieldLayout? prog.tags (.structTy "connectdata") "via_peer2" = some (40, (.ptr (.structTy "Curl_peer"))))
    (hfl5 : fieldLayout? prog.tags (.structTy "connectdata") "origin2" = some (32, (.ptr (.structTy "Curl_peer")))) :
    PCMBodyValid prog cfg ext n "cfchain_get_destination" Curl.Lib.Connect.sourceTU_fn_cfchain_get_destination (cfchain_get_destination_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v3, v2, v5, v4⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cfchain_get_first_peer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def cfchain_get_first_peer_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Connect.sourceTU_fn_cfchain_get_first_peer.params.map (·.ty)
  retTy := Curl.Lib.Connect.sourceTU_fn_cfchain_get_first_peer.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × Val × Val × Val × Val × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 44 < ptrDiffLimit ∧ g.2.2.2.1 + 192 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 44) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 168) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 192) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Connect.sourceTU_fn_cfchain_get_first_peer.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 44) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 168) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 192) g.2.2.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2.2.2.2.2.2

theorem cfchain_get_first_peer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "conn" = some (8, (.ptr (.structTy "connectdata"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "connectdata") "socks_proxy" = some (168, (.structTy "proxy_info")))
    (hfl2 : fieldLayout? prog.tags (.structTy "proxy_info") "peer" = some (0, (.ptr (.structTy "Curl_peer"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "connectdata") "http_proxy" = some (192, (.structTy "proxy_info")))
    (hfl4 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "primary" = some (44, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hfl5 : fieldLayout? prog.tags (.structTy "connectdata") "via_peer2" = some (40, (.ptr (.structTy "Curl_peer"))))
    (hfl6 : fieldLayout? prog.tags (.structTy "connectdata") "origin2" = some (32, (.ptr (.structTy "Curl_peer"))))
    (hfl7 : fieldLayout? prog.tags (.structTy "connectdata") "via_peer" = some (24, (.ptr (.structTy "Curl_peer"))))
    (hfl8 : fieldLayout? prog.tags (.structTy "connectdata") "origin" = some (16, (.ptr (.structTy "Curl_peer")))) :
    PCMBodyValid prog cfg ext n "cfchain_get_first_peer" Curl.Lib.Connect.sourceTU_fn_cfchain_get_first_peer (cfchain_get_first_peer_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v3, v7, v6, v5, v4, v1, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibConnect
