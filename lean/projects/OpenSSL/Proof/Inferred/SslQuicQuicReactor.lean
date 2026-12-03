import OpenSSL.Code.ssl.quic.«quic_reactor.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_reactor.c`: bodies proved under an inferred footprint

`ossl_quic_reactor_can_poll_r`, `ossl_quic_reactor_can_poll_w`,
`ossl_quic_reactor_can_support_poll_descriptor`, `ossl_quic_reactor_enter_blocking_section`,
`ossl_quic_reactor_get0_notifier`, `ossl_quic_reactor_get_poll_r`,
`ossl_quic_reactor_get_poll_w`, `ossl_quic_reactor_net_read_desired`,
`ossl_quic_reactor_net_write_desired`, `poll_descriptor_to_fd`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicReactor

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_reactor_can_poll_r`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_reactor_can_poll_r_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_can_poll_r.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_can_poll_r.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_can_poll_r.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_reactor_can_poll_r_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_reactor_st") "can_poll_r" = some (88, (.bitField (.int .u32) 1 2))) :
    PCMBodyValid prog cfg ext n "ossl_quic_reactor_can_poll_r" OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_can_poll_r (ossl_quic_reactor_can_poll_r_inferred_spec prog.tags) := by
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

/-- `ossl_quic_reactor_can_poll_w`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_reactor_can_poll_w_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_can_poll_w.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_can_poll_w.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_can_poll_w.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_reactor_can_poll_w_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_reactor_st") "can_poll_w" = some (88, (.bitField (.int .u32) 1 3))) :
    PCMBodyValid prog cfg ext n "ossl_quic_reactor_can_poll_w" OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_can_poll_w (ossl_quic_reactor_can_poll_w_inferred_spec prog.tags) := by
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

/-- `ossl_quic_reactor_can_support_poll_descriptor`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_reactor_can_support_poll_descriptor_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_can_support_poll_descriptor.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_can_support_poll_descriptor.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_can_support_poll_descriptor.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2)

theorem ossl_quic_reactor_can_support_poll_descriptor_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_poll_descriptor_st") "type" = some (0, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_reactor_can_support_poll_descriptor" OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_can_support_poll_descriptor (ossl_quic_reactor_can_support_poll_descriptor_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0⟩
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

/-- `ossl_quic_reactor_enter_blocking_section`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_reactor_enter_blocking_section_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_enter_blocking_section.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_enter_blocking_section.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_enter_blocking_section.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "size_t" (.int .u64))

theorem ossl_quic_reactor_enter_blocking_section_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_reactor_st") "cur_blocking_waiters" = some (80, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_quic_reactor_enter_blocking_section" OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_enter_blocking_section (ossl_quic_reactor_enter_blocking_section_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_reactor_get0_notifier`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_reactor_get0_notifier_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_get0_notifier.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_get0_notifier.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_get0_notifier.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_reactor_get0_notifier_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_reactor_st") "have_notifier" = some (88, (.bitField (.int .u32) 1 4)))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_reactor_st") "notifier" = some (64, (.typedef "RIO_NOTIFIER" (.structTy "rio_notifier_st")))) :
    PCMBodyValid prog cfg ext n "ossl_quic_reactor_get0_notifier" OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_get0_notifier (ossl_quic_reactor_get0_notifier_inferred_spec prog.tags) := by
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

/-- `ossl_quic_reactor_get_poll_r`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_reactor_get_poll_r_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_get_poll_r.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_get_poll_r.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_get_poll_r.retTy rv⌝

theorem ossl_quic_reactor_get_poll_r_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_reactor_st") "poll_r" = some (0, (.typedef "BIO_POLL_DESCRIPTOR" (.structTy "bio_poll_descriptor_st")))) :
    PCMBodyValid prog cfg ext n "ossl_quic_reactor_get_poll_r" OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_get_poll_r (ossl_quic_reactor_get_poll_r_inferred_spec prog.tags) := by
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

/-- `ossl_quic_reactor_get_poll_w`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_reactor_get_poll_w_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_get_poll_w.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_get_poll_w.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_get_poll_w.retTy rv⌝

theorem ossl_quic_reactor_get_poll_w_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_reactor_st") "poll_w" = some (16, (.typedef "BIO_POLL_DESCRIPTOR" (.structTy "bio_poll_descriptor_st")))) :
    PCMBodyValid prog cfg ext n "ossl_quic_reactor_get_poll_w" OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_get_poll_w (ossl_quic_reactor_get_poll_w_inferred_spec prog.tags) := by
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

/-- `ossl_quic_reactor_net_read_desired`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_reactor_net_read_desired_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_net_read_desired.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_net_read_desired.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_net_read_desired.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_reactor_net_read_desired_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_reactor_st") "net_read_desired" = some (88, (.bitField (.int .u32) 1 0))) :
    PCMBodyValid prog cfg ext n "ossl_quic_reactor_net_read_desired" OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_net_read_desired (ossl_quic_reactor_net_read_desired_inferred_spec prog.tags) := by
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

/-- `ossl_quic_reactor_net_write_desired`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_reactor_net_write_desired_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_net_write_desired.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_net_write_desired.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_net_write_desired.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_reactor_net_write_desired_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_reactor_st") "net_write_desired" = some (88, (.bitField (.int .u32) 1 1))) :
    PCMBodyValid prog cfg ext n "ossl_quic_reactor_net_write_desired" OpenSSL.SslQuic.QuicReactor.sourceTU_fn_ossl_quic_reactor_net_write_desired (ossl_quic_reactor_net_write_desired_inferred_spec prog.tags) := by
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

/-- `poll_descriptor_to_fd`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def poll_descriptor_to_fd_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicReactor.sourceTU_fn_poll_descriptor_to_fd.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicReactor.sourceTU_fn_poll_descriptor_to_fd.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicReactor.sourceTU_fn_poll_descriptor_to_fd.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32)

theorem poll_descriptor_to_fd_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_poll_descriptor_st") "type" = some (0, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "bio_poll_descriptor_st") "value" = some (8, (.anonUnion [("fd", (.int .i32)), ("custom", (.ptr .void)), ("custom_ui", (.typedef "uintptr_t" (.int .u64))), ("ssl", (.ptr (.typedef "SSL" (.structTy "ssl_st"))))])))
    (hfl2 : fieldLayout? prog.tags (.anonUnion [("fd", (.int .i32)), ("custom", (.ptr .void)), ("custom_ui", (.typedef "uintptr_t" (.int .u64))), ("ssl", (.ptr (.typedef "SSL" (.structTy "ssl_st"))))]) "fd" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "poll_descriptor_to_fd" OpenSSL.SslQuic.QuicReactor.sourceTU_fn_poll_descriptor_to_fd (poll_descriptor_to_fd_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end OpenSSL.Proof.Inferred.SslQuicQuicReactor
