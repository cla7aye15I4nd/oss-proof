import OpenSSL.Code.crypto.bio.«bss_conn.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/bio/bss_conn.c`: bodies proved under an inferred footprint

`BIO_s_connect`, `conn_callback_ctrl`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoBioBssConn

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_s_connect`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BIO_s_connect_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BssConn.sourceTU_fn_BIO_s_connect.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BssConn.sourceTU_fn_BIO_s_connect.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBio.BssConn.sourceTU_fn_BIO_s_connect.retTy rv⌝

theorem BIO_s_connect_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "BIO_s_connect" ++ prog.globalEnv).lookup "methods_connectp" = some (b0, (.const_ (.typedef "BIO_METHOD" (.structTy "bio_method_st"))))) :
    PCMBodyValid prog cfg ext n "BIO_s_connect" OpenSSL.CryptoBio.BssConn.sourceTU_fn_BIO_s_connect (BIO_s_connect_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `conn_callback_ctrl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def conn_callback_ctrl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BssConn.sourceTU_fn_conn_callback_ctrl.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BssConn.sourceTU_fn_conn_callback_ctrl.retTy
  ghost := BlockId × Nat × BitVec 32 × Val × BlockId × Nat × Frac
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, g.2.2.2.1] ∧ g.2.1 + 64 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.2.2 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 56) (.typedef "BIO_info_cb *" (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.int .i32)] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BssConn.sourceTU_fn_conn_callback_ctrl.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.2.2 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 56) (.typedef "BIO_info_cb *" (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.int .i32)] false))

theorem conn_callback_ctrl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "ptr" = some (64, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "bio_connect_st") "info_callback" = some (56, (.typedef "BIO_info_cb *" (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.int .i32)] false)))) :
    PCMBodyValid prog cfg ext n "conn_callback_ctrl" OpenSSL.CryptoBio.BssConn.sourceTU_fn_conn_callback_ctrl (conn_callback_ctrl_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, q⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoBioBssConn
