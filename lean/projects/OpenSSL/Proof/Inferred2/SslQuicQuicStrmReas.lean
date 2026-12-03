import OpenSSL.Code.ssl.quic.«quic_strm_reas.c»
import OpenSSL.Proof.Inferred.SslQuicQuicStrmReas
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_strm_reas.c`: bodies that call functions

`srange_OSSL_RBT_COMPARE`, `srange_OSSL_RBT_EMPTY`, `srange_OSSL_RBT_INIT`.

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

namespace OpenSSL.Proof.Inferred2.SslQuicQuicStrmReas

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `srange_OSSL_RBT_COMPARE`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `srange_cmp`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def srange_OSSL_RBT_COMPARE_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicStrmReas.sourceTU_fn_srange_OSSL_RBT_COMPARE.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicStrmReas.sourceTU_fn_srange_OSSL_RBT_COMPARE.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit ∧ g.2.2.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 56) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicStrmReas.sourceTU_fn_srange_OSSL_RBT_COMPARE.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 56) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.2)

theorem srange_OSSL_RBT_COMPARE_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "srange_OSSL_RBT_COMPARE" ++ prog.globalEnv).lookup "srange_cmp" = none)
    (hce0 : enumConst? prog.tags "srange_cmp" = none)
    (hcp0 : prog.fnProtos "srange_cmp" = some ((OpenSSL.Proof.Inferred.SslQuicQuicStrmReas.srange_cmp_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicStrmReas.srange_cmp_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicStrmReas.srange_cmp_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "srange_cmp" (OpenSSL.Proof.Inferred.SslQuicQuicStrmReas.srange_cmp_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "srange_OSSL_RBT_COMPARE" OpenSSL.SslQuic.QuicStrmReas.sourceTU_fn_srange_OSSL_RBT_COMPARE (srange_OSSL_RBT_COMPARE_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, v2, v3⟩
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

/-- `srange_OSSL_RBT_EMPTY`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_rbt_empty`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def srange_OSSL_RBT_EMPTY_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicStrmReas.sourceTU_fn_srange_OSSL_RBT_EMPTY.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicStrmReas.sourceTU_fn_srange_OSSL_RBT_EMPTY.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.structTy "ossl_rbt_entry")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicStrmReas.sourceTU_fn_srange_OSSL_RBT_EMPTY.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.structTy "ossl_rbt_entry")) g.2.2.2

theorem srange_OSSL_RBT_EMPTY_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "srange_OSSL_RBT_EMPTY" ++ prog.globalEnv).lookup "ossl_rbt_empty" = none)
    (hce0 : enumConst? prog.tags "ossl_rbt_empty" = none)
    (hcp0 : prog.fnProtos "ossl_rbt_empty" = some ((OpenSSL.Proof.Inferred.SslQuicQuicStrmReas.ossl_rbt_empty_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicStrmReas.ossl_rbt_empty_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicStrmReas.ossl_rbt_empty_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_rbt_empty" (OpenSSL.Proof.Inferred.SslQuicQuicStrmReas.ossl_rbt_empty_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "srange") "rbh_root" = some (0, (.structTy "ossl_rbt_tree"))) :
    PCMBodyValid prog cfg ext n "srange_OSSL_RBT_EMPTY" OpenSSL.SslQuic.QuicStrmReas.sourceTU_fn_srange_OSSL_RBT_EMPTY (srange_OSSL_RBT_EMPTY_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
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

/-- `srange_OSSL_RBT_INIT`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_rbt_init`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def srange_OSSL_RBT_INIT_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicStrmReas.sourceTU_fn_srange_OSSL_RBT_INIT.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicStrmReas.sourceTU_fn_srange_OSSL_RBT_INIT.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.structTy "ossl_rbt_entry"))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicStrmReas.sourceTU_fn_srange_OSSL_RBT_INIT.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.structTy "ossl_rbt_entry"))

theorem srange_OSSL_RBT_INIT_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "srange_OSSL_RBT_INIT" ++ prog.globalEnv).lookup "ossl_rbt_init" = none)
    (hce0 : enumConst? prog.tags "ossl_rbt_init" = none)
    (hcp0 : prog.fnProtos "ossl_rbt_init" = some ((OpenSSL.Proof.Inferred.SslQuicQuicStrmReas.ossl_rbt_init_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicStrmReas.ossl_rbt_init_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicStrmReas.ossl_rbt_init_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_rbt_init" (OpenSSL.Proof.Inferred.SslQuicQuicStrmReas.ossl_rbt_init_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "srange") "rbh_root" = some (0, (.structTy "ossl_rbt_tree"))) :
    PCMBodyValid prog cfg ext n "srange_OSSL_RBT_INIT" OpenSSL.SslQuic.QuicStrmReas.sourceTU_fn_srange_OSSL_RBT_INIT (srange_OSSL_RBT_INIT_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.SslQuicQuicStrmReas
