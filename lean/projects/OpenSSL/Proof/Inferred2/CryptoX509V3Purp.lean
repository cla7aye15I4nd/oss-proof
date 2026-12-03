import OpenSSL.Code.crypto.x509.«v3_purp.c»
import OpenSSL.Proof.Inferred.CryptoX509V3Purp
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/v3_purp.c`: bodies that call functions

`check_purpose_crl_sign`, `check_purpose_ocsp_helper`, `check_ssl_ca`, `purpose_smime`.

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

namespace OpenSSL.Proof.Inferred2.CryptoX509V3Purp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `check_purpose_crl_sign`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `check_ca`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def check_purpose_crl_sign_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_check_purpose_crl_sign.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_check_purpose_crl_sign.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × Frac × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 228 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 216) g.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 220) g.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 228) g.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Purp.sourceTU_fn_check_purpose_crl_sign.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 216) g.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 220) g.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 228) g.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2)

theorem check_purpose_crl_sign_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "check_purpose_crl_sign" ++ prog.globalEnv).lookup "check_ca" = none)
    (hce0 : enumConst? prog.tags "check_ca" = none)
    (hcp0 : prog.fnProtos "check_ca" = some ((OpenSSL.Proof.Inferred.CryptoX509V3Purp.check_ca_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoX509V3Purp.check_ca_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoX509V3Purp.check_ca_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "check_ca" (OpenSSL.Proof.Inferred.CryptoX509V3Purp.check_ca_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "ex_flags" = some (216, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_st") "ex_kusage" = some (220, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "check_purpose_crl_sign" OpenSSL.CryptoX509.V3Purp.sourceTU_fn_check_purpose_crl_sign (check_purpose_crl_sign_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, v0, v1, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `check_purpose_ocsp_helper`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `check_ca`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def check_purpose_ocsp_helper_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_check_purpose_ocsp_helper.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_check_purpose_ocsp_helper.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × Frac × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 228 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 216) g.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 220) g.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 228) g.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Purp.sourceTU_fn_check_purpose_ocsp_helper.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 216) g.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 220) g.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 228) g.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2)

theorem check_purpose_ocsp_helper_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "check_purpose_ocsp_helper" ++ prog.globalEnv).lookup "check_ca" = none)
    (hce0 : enumConst? prog.tags "check_ca" = none)
    (hcp0 : prog.fnProtos "check_ca" = some ((OpenSSL.Proof.Inferred.CryptoX509V3Purp.check_ca_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoX509V3Purp.check_ca_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoX509V3Purp.check_ca_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "check_ca" (OpenSSL.Proof.Inferred.CryptoX509V3Purp.check_ca_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "check_purpose_ocsp_helper" OpenSSL.CryptoX509.V3Purp.sourceTU_fn_check_purpose_ocsp_helper (check_purpose_ocsp_helper_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, v0, v1, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `check_ssl_ca`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `check_ca`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def check_ssl_ca_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_check_ssl_ca.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_check_ssl_ca.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 228 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 216) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 220) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 228) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Purp.sourceTU_fn_check_ssl_ca.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 216) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 220) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 228) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2)

theorem check_ssl_ca_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "check_ssl_ca" ++ prog.globalEnv).lookup "check_ca" = none)
    (hce0 : enumConst? prog.tags "check_ca" = none)
    (hcp0 : prog.fnProtos "check_ca" = some ((OpenSSL.Proof.Inferred.CryptoX509V3Purp.check_ca_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoX509V3Purp.check_ca_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoX509V3Purp.check_ca_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "check_ca" (OpenSSL.Proof.Inferred.CryptoX509V3Purp.check_ca_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "ex_nscert" = some (228, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "check_ssl_ca" OpenSSL.CryptoX509.V3Purp.sourceTU_fn_check_ssl_ca (check_ssl_ca_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `purpose_smime`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `check_ca`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def purpose_smime_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_purpose_smime.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_purpose_smime.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 228 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 216) g.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 220) g.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 224) g.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 228) g.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Purp.sourceTU_fn_purpose_smime.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 216) g.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 220) g.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 224) g.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 228) g.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2)

theorem purpose_smime_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "purpose_smime" ++ prog.globalEnv).lookup "check_ca" = none)
    (hce0 : enumConst? prog.tags "check_ca" = none)
    (hcp0 : prog.fnProtos "check_ca" = some ((OpenSSL.Proof.Inferred.CryptoX509V3Purp.check_ca_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoX509V3Purp.check_ca_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoX509V3Purp.check_ca_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "check_ca" (OpenSSL.Proof.Inferred.CryptoX509V3Purp.check_ca_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "ex_flags" = some (216, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_st") "ex_nscert" = some (228, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "x509_st") "ex_xkusage" = some (224, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "purpose_smime" OpenSSL.CryptoX509.V3Purp.sourceTU_fn_purpose_smime (purpose_smime_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0, v1, v3, v2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.CryptoX509V3Purp
