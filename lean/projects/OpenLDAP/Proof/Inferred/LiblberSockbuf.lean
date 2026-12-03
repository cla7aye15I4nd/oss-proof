import OpenLDAP.Code.libraries.liblber.«sockbuf.c»
import SepLogic.PCM.AutoSegment

/-!
# `libraries/liblber/sockbuf.c`: bodies proved under an inferred footprint

`ber_pvt_sb_buf_init`, `sb_fd_ctrl`, `sb_stream_ctrl`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenLDAP/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenLDAP.Proof.Inferred.LiblberSockbuf

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ber_pvt_sb_buf_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ber_pvt_sb_buf_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Sockbuf.sourceTU_fn_ber_pvt_sb_buf_init.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Sockbuf.sourceTU_fn_ber_pvt_sb_buf_init.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.typedef "ber_len_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 8) (.typedef "ber_len_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 16) (.typedef "ber_len_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 24) (.ptr (.int .i8))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Liblber.Sockbuf.sourceTU_fn_ber_pvt_sb_buf_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.typedef "ber_len_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 8) (.typedef "ber_len_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 16) (.typedef "ber_len_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 24) (.ptr (.int .i8))

theorem ber_pvt_sb_buf_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "sockbuf_buf") "buf_base" = some (24, (.ptr (.int .i8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "sockbuf_buf") "buf_ptr" = some (8, (.typedef "ber_len_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "sockbuf_buf") "buf_end" = some (16, (.typedef "ber_len_t" (.int .u64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "sockbuf_buf") "buf_size" = some (0, (.typedef "ber_len_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ber_pvt_sb_buf_init" OpenLDAP.Liblber.Sockbuf.sourceTU_fn_ber_pvt_sb_buf_init (ber_pvt_sb_buf_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `sb_fd_ctrl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def sb_fd_ctrl_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Sockbuf.sourceTU_fn_sb_fd_ctrl.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Sockbuf.sourceTU_fn_sb_fd_ctrl.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Sockbuf.sourceTU_fn_sb_fd_ctrl.retTy rv⌝

theorem sb_fd_ctrl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "sb_fd_ctrl" OpenLDAP.Liblber.Sockbuf.sourceTU_fn_sb_fd_ctrl (sb_fd_ctrl_inferred_spec prog.tags) := by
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

/-- `sb_stream_ctrl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def sb_stream_ctrl_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Sockbuf.sourceTU_fn_sb_stream_ctrl.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Sockbuf.sourceTU_fn_sb_stream_ctrl.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Sockbuf.sourceTU_fn_sb_stream_ctrl.retTy rv⌝

theorem sb_stream_ctrl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "sb_stream_ctrl" OpenLDAP.Liblber.Sockbuf.sourceTU_fn_sb_stream_ctrl (sb_stream_ctrl_inferred_spec prog.tags) := by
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

end OpenLDAP.Proof.Inferred.LiblberSockbuf
