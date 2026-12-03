import OpenSSL.Code.ssl.«dgram_demux.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/dgram_demux.c`: bodies proved under an inferred footprint

`ossl_dgram_demux_set_default_handler`, `ossl_list_urxe_head`, `ossl_list_urxe_next`,
`ossl_list_urxe_num`, `ossl_list_urxe_prev`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslDgramDemux

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_dgram_demux_set_default_handler`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_dgram_demux_set_default_handler_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_dgram_demux_set_default_handler.params.map (·.ty)
  retTy := OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_dgram_demux_set_default_handler.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "ossl_dgram_demux_cb_fn *" (.fnPtr .void [(.ptr (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st"))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_dgram_demux_set_default_handler.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "ossl_dgram_demux_cb_fn *" (.fnPtr .void [(.ptr (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st"))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.ptr .void)

theorem ossl_dgram_demux_set_default_handler_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dgram_demux_st") "default_cb" = some (40, (.typedef "ossl_dgram_demux_cb_fn *" (.fnPtr .void [(.ptr (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st"))), (.ptr .void)] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "dgram_demux_st") "default_cb_arg" = some (48, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "ossl_dgram_demux_set_default_handler" OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_dgram_demux_set_default_handler (ossl_dgram_demux_set_default_handler_inferred_spec prog.tags) := by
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

/-- `ossl_list_urxe_head`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_urxe_head_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_list_urxe_head.params.map (·.ty)
  retTy := OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_list_urxe_head.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_list_urxe_head.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st"))) g.2.2.2

theorem ossl_list_urxe_head_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_urxe") "alpha" = some (0, (.ptr (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_urxe_head" OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_list_urxe_head (ossl_list_urxe_head_inferred_spec prog.tags) := by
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

/-- `ossl_list_urxe_next`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_urxe_next_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_list_urxe_next.params.map (·.ty)
  retTy := OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_list_urxe_next.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_list_urxe_next.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st"))) g.2.2.2

theorem ossl_list_urxe_next_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dgram_urxe_st") "ossl_list_urxe" = some (0, (.anonStruct [("next", (.ptr (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st")))), ("prev", (.ptr (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st"))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("next", (.ptr (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st")))), ("prev", (.ptr (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st"))))]) "next" = some (0, (.ptr (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_urxe_next" OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_list_urxe_next (ossl_list_urxe_next_inferred_spec prog.tags) := by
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

/-- `ossl_list_urxe_num`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_urxe_num_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_list_urxe_num.params.map (·.ty)
  retTy := OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_list_urxe_num.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_list_urxe_num.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_list_urxe_num_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_urxe") "num_elems" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_list_urxe_num" OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_list_urxe_num (ossl_list_urxe_num_inferred_spec prog.tags) := by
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

/-- `ossl_list_urxe_prev`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_urxe_prev_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_list_urxe_prev.params.map (·.ty)
  retTy := OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_list_urxe_prev.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_list_urxe_prev.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st"))) g.2.2.2

theorem ossl_list_urxe_prev_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dgram_urxe_st") "ossl_list_urxe" = some (0, (.anonStruct [("next", (.ptr (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st")))), ("prev", (.ptr (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st"))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("next", (.ptr (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st")))), ("prev", (.ptr (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st"))))]) "prev" = some (8, (.ptr (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_urxe_prev" OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_list_urxe_prev (ossl_list_urxe_prev_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslDgramDemux
