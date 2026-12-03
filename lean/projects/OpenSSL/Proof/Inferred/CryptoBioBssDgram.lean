import OpenSSL.Code.crypto.bio.«bss_dgram.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/bio/bss_dgram.c`: bodies proved under an inferred footprint

`BIO_dgram_non_fatal_error`, `BIO_s_datagram`, `dgram_get_sock_family`, `safe_sub_time`,
`translate_flags`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoBioBssDgram

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_dgram_non_fatal_error`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BIO_dgram_non_fatal_error_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BssDgram.sourceTU_fn_BIO_dgram_non_fatal_error.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BssDgram.sourceTU_fn_BIO_dgram_non_fatal_error.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBio.BssDgram.sourceTU_fn_BIO_dgram_non_fatal_error.retTy rv⌝

theorem BIO_dgram_non_fatal_error_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "BIO_dgram_non_fatal_error" OpenSSL.CryptoBio.BssDgram.sourceTU_fn_BIO_dgram_non_fatal_error (BIO_dgram_non_fatal_error_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_s_datagram`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BIO_s_datagram_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BssDgram.sourceTU_fn_BIO_s_datagram.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BssDgram.sourceTU_fn_BIO_s_datagram.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBio.BssDgram.sourceTU_fn_BIO_s_datagram.retTy rv⌝

theorem BIO_s_datagram_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "BIO_s_datagram" ++ prog.globalEnv).lookup "methods_dgramp" = some (b0, (.const_ (.typedef "BIO_METHOD" (.structTy "bio_method_st"))))) :
    PCMBodyValid prog cfg ext n "BIO_s_datagram" OpenSSL.CryptoBio.BssDgram.sourceTU_fn_BIO_s_datagram (BIO_s_datagram_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dgram_get_sock_family`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dgram_get_sock_family_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BssDgram.sourceTU_fn_dgram_get_sock_family.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BssDgram.sourceTU_fn_dgram_get_sock_family.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 16
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit ∧ g.2.2.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 112) g.2.2.2.2.1 (.typedef "sa_family_t" (.int .u16)) (.int .u16 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BssDgram.sourceTU_fn_dgram_get_sock_family.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 112) g.2.2.2.2.1 (.typedef "sa_family_t" (.int .u16)) (.int .u16 g.2.2.2.2.2)

theorem dgram_get_sock_family_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "ptr" = some (64, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "bio_dgram_data_st") "local_addr" = some (112, (.typedef "BIO_ADDR" (.unionTy "bio_addr_st"))))
    (hfl2 : fieldLayout? prog.tags (.unionTy "bio_addr_st") "sa" = some (0, (.structTy "sockaddr")))
    (hfl3 : fieldLayout? prog.tags (.structTy "sockaddr") "sa_family" = some (0, (.typedef "sa_family_t" (.int .u16)))) :
    PCMBodyValid prog cfg ext n "dgram_get_sock_family" OpenSSL.CryptoBio.BssDgram.sourceTU_fn_dgram_get_sock_family (dgram_get_sock_family_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `safe_sub_time`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def safe_sub_time_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BssDgram.sourceTU_fn_safe_sub_time.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BssDgram.sourceTU_fn_safe_sub_time.retTy
  ghost := BitVec 64 × BitVec 64 × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2.1, .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BssDgram.sourceTU_fn_safe_sub_time.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32)

theorem safe_sub_time_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "safe_sub_time" OpenSSL.CryptoBio.BssDgram.sourceTU_fn_safe_sub_time (safe_sub_time_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1, b2, o2, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `translate_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def translate_flags_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BssDgram.sourceTU_fn_translate_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BssDgram.sourceTU_fn_translate_flags.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBio.BssDgram.sourceTU_fn_translate_flags.retTy rv⌝

theorem translate_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "translate_flags" OpenSSL.CryptoBio.BssDgram.sourceTU_fn_translate_flags (translate_flags_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoBioBssDgram
