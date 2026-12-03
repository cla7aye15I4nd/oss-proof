import Krb5.Code.src.lib.apputils.«net-server.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/apputils/net-server.c`: bodies proved under an inferred footprint

`__bswap_16`, `__bswap_32`, `__bswap_64`, `k5_mutex_finish_init`, `k5_os_nothread_mutex_destroy`,
`k5_os_nothread_mutex_finish_init`, `k5_os_nothread_mutex_init`, `k5_os_nothread_mutex_lock`,
`k5_os_nothread_mutex_unlock`, `sa2sin`, `sa2sin6`, `sa2sun`, `sa_is_inet`, `ss2sa`, `ss2sin`,
`ss2sin6`, `ss2sun`, `ts2tt`, `ts_after`, `ts_delta`, `ts_incr`, `ts_interval`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibApputilsNetServer

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `__bswap_16`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def __bswap_16_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn___bswap_16.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn___bswap_16.retTy
  ghost := BitVec 16
  pre := fun g args =>
    ⌜args = [.int .u16 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn___bswap_16.retTy rv⌝

theorem __bswap_16_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "__bswap_16" Krb5.LibApputils.NetServer.sourceTU_fn___bswap_16 (__bswap_16_inferred_spec prog.tags) := by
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
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def __bswap_32_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn___bswap_32.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn___bswap_32.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn___bswap_32.retTy rv⌝

theorem __bswap_32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "__bswap_32" Krb5.LibApputils.NetServer.sourceTU_fn___bswap_32 (__bswap_32_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `__bswap_64`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def __bswap_64_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn___bswap_64.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn___bswap_64.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn___bswap_64.retTy rv⌝

theorem __bswap_64_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "__bswap_64" Krb5.LibApputils.NetServer.sourceTU_fn___bswap_64 (__bswap_64_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_mutex_finish_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_mutex_finish_init_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_k5_mutex_finish_init.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_k5_mutex_finish_init.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_k5_mutex_finish_init.retTy rv⌝

theorem k5_mutex_finish_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "k5_mutex_finish_init" Krb5.LibApputils.NetServer.sourceTU_fn_k5_mutex_finish_init (k5_mutex_finish_init_inferred_spec prog.tags) := by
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

/-- `k5_os_nothread_mutex_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_os_nothread_mutex_destroy_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_k5_os_nothread_mutex_destroy.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_k5_os_nothread_mutex_destroy.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_k5_os_nothread_mutex_destroy.retTy rv⌝

theorem k5_os_nothread_mutex_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "k5_os_nothread_mutex_destroy" Krb5.LibApputils.NetServer.sourceTU_fn_k5_os_nothread_mutex_destroy (k5_os_nothread_mutex_destroy_inferred_spec prog.tags) := by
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

/-- `k5_os_nothread_mutex_finish_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_os_nothread_mutex_finish_init_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_k5_os_nothread_mutex_finish_init.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_k5_os_nothread_mutex_finish_init.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_k5_os_nothread_mutex_finish_init.retTy rv⌝

theorem k5_os_nothread_mutex_finish_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "k5_os_nothread_mutex_finish_init" Krb5.LibApputils.NetServer.sourceTU_fn_k5_os_nothread_mutex_finish_init (k5_os_nothread_mutex_finish_init_inferred_spec prog.tags) := by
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

/-- `k5_os_nothread_mutex_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_os_nothread_mutex_init_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_k5_os_nothread_mutex_init.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_k5_os_nothread_mutex_init.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_k5_os_nothread_mutex_init.retTy rv⌝

theorem k5_os_nothread_mutex_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "k5_os_nothread_mutex_init" Krb5.LibApputils.NetServer.sourceTU_fn_k5_os_nothread_mutex_init (k5_os_nothread_mutex_init_inferred_spec prog.tags) := by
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

/-- `k5_os_nothread_mutex_lock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_os_nothread_mutex_lock_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_k5_os_nothread_mutex_lock.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_k5_os_nothread_mutex_lock.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_k5_os_nothread_mutex_lock.retTy rv⌝

theorem k5_os_nothread_mutex_lock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "k5_os_nothread_mutex_lock" Krb5.LibApputils.NetServer.sourceTU_fn_k5_os_nothread_mutex_lock (k5_os_nothread_mutex_lock_inferred_spec prog.tags) := by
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

/-- `k5_os_nothread_mutex_unlock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_os_nothread_mutex_unlock_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_k5_os_nothread_mutex_unlock.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_k5_os_nothread_mutex_unlock.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_k5_os_nothread_mutex_unlock.retTy rv⌝

theorem k5_os_nothread_mutex_unlock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "k5_os_nothread_mutex_unlock" Krb5.LibApputils.NetServer.sourceTU_fn_k5_os_nothread_mutex_unlock (k5_os_nothread_mutex_unlock_inferred_spec prog.tags) := by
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

/-- `sa2sin`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def sa2sin_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_sa2sin.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_sa2sin.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_sa2sin.retTy rv⌝

theorem sa2sin_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "sa2sin" Krb5.LibApputils.NetServer.sourceTU_fn_sa2sin (sa2sin_inferred_spec prog.tags) := by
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

/-- `sa2sin6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def sa2sin6_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_sa2sin6.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_sa2sin6.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_sa2sin6.retTy rv⌝

theorem sa2sin6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "sa2sin6" Krb5.LibApputils.NetServer.sourceTU_fn_sa2sin6 (sa2sin6_inferred_spec prog.tags) := by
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

/-- `sa2sun`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def sa2sun_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_sa2sun.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_sa2sun.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_sa2sun.retTy rv⌝

theorem sa2sun_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "sa2sun" Krb5.LibApputils.NetServer.sourceTU_fn_sa2sun (sa2sun_inferred_spec prog.tags) := by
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

/-- `sa_is_inet`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def sa_is_inet_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_sa_is_inet.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_sa_is_inet.retTy
  ghost := BlockId × Nat × Frac × BitVec 16
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "sa_family_t" (.int .u16)) (.int .u16 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_sa_is_inet.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "sa_family_t" (.int .u16)) (.int .u16 g.2.2.2)

theorem sa_is_inet_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "sockaddr") "sa_family" = some (0, (.typedef "sa_family_t" (.int .u16)))) :
    PCMBodyValid prog cfg ext n "sa_is_inet" Krb5.LibApputils.NetServer.sourceTU_fn_sa_is_inet (sa_is_inet_inferred_spec prog.tags) := by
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

/-- `ss2sa`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ss2sa_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_ss2sa.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_ss2sa.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_ss2sa.retTy rv⌝

theorem ss2sa_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ss2sa" Krb5.LibApputils.NetServer.sourceTU_fn_ss2sa (ss2sa_inferred_spec prog.tags) := by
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

/-- `ss2sin`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ss2sin_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_ss2sin.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_ss2sin.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_ss2sin.retTy rv⌝

theorem ss2sin_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ss2sin" Krb5.LibApputils.NetServer.sourceTU_fn_ss2sin (ss2sin_inferred_spec prog.tags) := by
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

/-- `ss2sin6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ss2sin6_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_ss2sin6.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_ss2sin6.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_ss2sin6.retTy rv⌝

theorem ss2sin6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ss2sin6" Krb5.LibApputils.NetServer.sourceTU_fn_ss2sin6 (ss2sin6_inferred_spec prog.tags) := by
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

/-- `ss2sun`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ss2sun_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_ss2sun.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_ss2sun.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_ss2sun.retTy rv⌝

theorem ss2sun_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ss2sun" Krb5.LibApputils.NetServer.sourceTU_fn_ss2sun (ss2sun_inferred_spec prog.tags) := by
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

/-- `ts2tt`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ts2tt_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_ts2tt.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_ts2tt.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_ts2tt.retTy rv⌝

theorem ts2tt_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ts2tt" Krb5.LibApputils.NetServer.sourceTU_fn_ts2tt (ts2tt_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ts_after`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ts_after_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_ts_after.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_ts_after.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .i32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_ts_after.retTy rv⌝

theorem ts_after_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ts_after" Krb5.LibApputils.NetServer.sourceTU_fn_ts_after (ts_after_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ts_delta`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ts_delta_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_ts_delta.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_ts_delta.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .i32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_ts_delta.retTy rv⌝

theorem ts_delta_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ts_delta" Krb5.LibApputils.NetServer.sourceTU_fn_ts_delta (ts_delta_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ts_incr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ts_incr_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_ts_incr.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_ts_incr.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .i32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_ts_incr.retTy rv⌝

theorem ts_incr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ts_incr" Krb5.LibApputils.NetServer.sourceTU_fn_ts_incr (ts_incr_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ts_interval`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ts_interval_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibApputils.NetServer.sourceTU_fn_ts_interval.params.map (·.ty)
  retTy := Krb5.LibApputils.NetServer.sourceTU_fn_ts_interval.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .i32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.NetServer.sourceTU_fn_ts_interval.retTy rv⌝

theorem ts_interval_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ts_interval" Krb5.LibApputils.NetServer.sourceTU_fn_ts_interval (ts_interval_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Krb5.Proof.Inferred.LibApputilsNetServer
