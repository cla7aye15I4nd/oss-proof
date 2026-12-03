import OpenSSL.Code.ssl.«ssl_ciph.c»
import OpenSSL.Proof.Inferred.CryptoCompCompLib
import OpenSSL.Proof.Inferred.SslSslLib
import SepLogic.PCM.AutoSegment

/-!
# `ssl/ssl_ciph.c`: bodies that call functions

`SSL_CIPHER_get_version`, `SSL_COMP_get_name`.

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

namespace OpenSSL.Proof.Inferred2.SslSslCiph

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CIPHER_get_version`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ssl_protocol_to_string`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SSL_CIPHER_get_version_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslCiph.sourceTU_fn_SSL_CIPHER_get_version.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslCiph.sourceTU_fn_SSL_CIPHER_get_version.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 44 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 44) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslCiph.sourceTU_fn_SSL_CIPHER_get_version.retTy rv⌝

theorem SSL_CIPHER_get_version_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "SSL_CIPHER_get_version" ++ prog.globalEnv).lookup "ssl_protocol_to_string" = none)
    (hce0 : enumConst? prog.tags "ssl_protocol_to_string" = none)
    (hcp0 : prog.fnProtos "ssl_protocol_to_string" = some ((OpenSSL.Proof.Inferred.SslSslLib.ssl_protocol_to_string_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslSslLib.ssl_protocol_to_string_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslSslLib.ssl_protocol_to_string_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ssl_protocol_to_string" (OpenSSL.Proof.Inferred.SslSslLib.ssl_protocol_to_string_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_cipher_st") "min_tls" = some (44, (.int .i32))) :
    PCMBodyValid prog cfg ext n "SSL_CIPHER_get_version" OpenSSL.Ssl.SslCiph.sourceTU_fn_SSL_CIPHER_get_version (SSL_CIPHER_get_version_inferred_spec prog.tags) := by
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

/-- `SSL_COMP_get_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `COMP_get_name`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_COMP_get_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslCiph.sourceTU_fn_SSL_COMP_get_name.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslCiph.sourceTU_fn_SSL_COMP_get_name.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslCiph.sourceTU_fn_SSL_COMP_get_name.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2

theorem SSL_COMP_get_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "SSL_COMP_get_name" ++ prog.globalEnv).lookup "COMP_get_name" = none)
    (hce0 : enumConst? prog.tags "COMP_get_name" = none)
    (hcp0 : prog.fnProtos "COMP_get_name" = some ((OpenSSL.Proof.Inferred.CryptoCompCompLib.COMP_get_name_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoCompCompLib.COMP_get_name_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoCompCompLib.COMP_get_name_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "COMP_get_name" (OpenSSL.Proof.Inferred.CryptoCompCompLib.COMP_get_name_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "SSL_COMP_get_name" OpenSSL.Ssl.SslCiph.sourceTU_fn_SSL_COMP_get_name (SSL_COMP_get_name_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.SslSslCiph
