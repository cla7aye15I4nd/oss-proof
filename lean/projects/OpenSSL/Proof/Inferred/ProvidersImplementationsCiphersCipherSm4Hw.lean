import OpenSSL.Code.providers.implementations.ciphers.«cipher_sm4_hw.c»
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/ciphers/cipher_sm4_hw.c`: bodies proved under an inferred footprint

`ossl_prov_cipher_hw_sm4_cbc`, `ossl_prov_cipher_hw_sm4_cfb128`, `ossl_prov_cipher_hw_sm4_ctr`,
`ossl_prov_cipher_hw_sm4_ecb`, `ossl_prov_cipher_hw_sm4_ofb128`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.ProvidersImplementationsCiphersCipherSm4Hw

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_cipher_hw_sm4_cbc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_prov_cipher_hw_sm4_cbc_inferred_spec (tags : TypeEnv) (b1 : BlockId) (_b2 : BlockId) (_b3 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CipherSm4Hw.sourceTU_fn_ossl_prov_cipher_hw_sm4_cbc.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CipherSm4Hw.sourceTU_fn_ossl_prov_cipher_hw_sm4_cbc.retTy
  ghost := BitVec 64 × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    PointsTo tags b1 8 g.2.1 (.int .u32) (.int .u32 g.2.2.1) ∗
    PointsTo tags b1 20 g.2.1 (.int .u32) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CipherSm4Hw.sourceTU_fn_ossl_prov_cipher_hw_sm4_cbc.retTy rv⌝ ∗
    PointsTo tags b1 8 g.2.1 (.int .u32) (.int .u32 g.2.2.1) ∗
    PointsTo tags b1 20 g.2.1 (.int .u32) (.int .u32 g.2.2.2)

theorem ossl_prov_cipher_hw_sm4_cbc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId} {b3 : BlockId}
    (hgv1 : (prog.fnStatics "ossl_prov_cipher_hw_sm4_cbc" ++ prog.globalEnv).lookup "OPENSSL_ia32cap_P" = some (b1, (.array (.int .u32) none)))
    (hgv2 : (prog.fnStatics "ossl_prov_cipher_hw_sm4_cbc" ++ prog.globalEnv).lookup "sm4_cbc" = some (b2, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st")))))
    (hgv3 : (prog.fnStatics "ossl_prov_cipher_hw_sm4_cbc" ++ prog.globalEnv).lookup "hw_x86_64_sm4_cbc" = some (b3, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_cipher_hw_sm4_cbc" OpenSSL.ProvidersImplementationsCiphers.CipherSm4Hw.sourceTU_fn_ossl_prov_cipher_hw_sm4_cbc (ossl_prov_cipher_hw_sm4_cbc_inferred_spec prog.tags b1 b2 b3) := by
  pcm_enter
  rcases _g with ⟨_x0, q, v0, v1⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_cipher_hw_sm4_cfb128`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_prov_cipher_hw_sm4_cfb128_inferred_spec (tags : TypeEnv) (b1 : BlockId) (_b2 : BlockId) (_b3 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CipherSm4Hw.sourceTU_fn_ossl_prov_cipher_hw_sm4_cfb128.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CipherSm4Hw.sourceTU_fn_ossl_prov_cipher_hw_sm4_cfb128.retTy
  ghost := BitVec 64 × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    PointsTo tags b1 8 g.2.1 (.int .u32) (.int .u32 g.2.2.1) ∗
    PointsTo tags b1 20 g.2.1 (.int .u32) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CipherSm4Hw.sourceTU_fn_ossl_prov_cipher_hw_sm4_cfb128.retTy rv⌝ ∗
    PointsTo tags b1 8 g.2.1 (.int .u32) (.int .u32 g.2.2.1) ∗
    PointsTo tags b1 20 g.2.1 (.int .u32) (.int .u32 g.2.2.2)

theorem ossl_prov_cipher_hw_sm4_cfb128_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId} {b3 : BlockId}
    (hgv1 : (prog.fnStatics "ossl_prov_cipher_hw_sm4_cfb128" ++ prog.globalEnv).lookup "OPENSSL_ia32cap_P" = some (b1, (.array (.int .u32) none)))
    (hgv2 : (prog.fnStatics "ossl_prov_cipher_hw_sm4_cfb128" ++ prog.globalEnv).lookup "sm4_cfb128" = some (b2, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st")))))
    (hgv3 : (prog.fnStatics "ossl_prov_cipher_hw_sm4_cfb128" ++ prog.globalEnv).lookup "hw_x86_64_sm4_cfb128" = some (b3, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_cipher_hw_sm4_cfb128" OpenSSL.ProvidersImplementationsCiphers.CipherSm4Hw.sourceTU_fn_ossl_prov_cipher_hw_sm4_cfb128 (ossl_prov_cipher_hw_sm4_cfb128_inferred_spec prog.tags b1 b2 b3) := by
  pcm_enter
  rcases _g with ⟨_x0, q, v0, v1⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_cipher_hw_sm4_ctr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_prov_cipher_hw_sm4_ctr_inferred_spec (tags : TypeEnv) (b1 : BlockId) (_b2 : BlockId) (_b3 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CipherSm4Hw.sourceTU_fn_ossl_prov_cipher_hw_sm4_ctr.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CipherSm4Hw.sourceTU_fn_ossl_prov_cipher_hw_sm4_ctr.retTy
  ghost := BitVec 64 × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    PointsTo tags b1 8 g.2.1 (.int .u32) (.int .u32 g.2.2.1) ∗
    PointsTo tags b1 20 g.2.1 (.int .u32) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CipherSm4Hw.sourceTU_fn_ossl_prov_cipher_hw_sm4_ctr.retTy rv⌝ ∗
    PointsTo tags b1 8 g.2.1 (.int .u32) (.int .u32 g.2.2.1) ∗
    PointsTo tags b1 20 g.2.1 (.int .u32) (.int .u32 g.2.2.2)

theorem ossl_prov_cipher_hw_sm4_ctr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId} {b3 : BlockId}
    (hgv1 : (prog.fnStatics "ossl_prov_cipher_hw_sm4_ctr" ++ prog.globalEnv).lookup "OPENSSL_ia32cap_P" = some (b1, (.array (.int .u32) none)))
    (hgv2 : (prog.fnStatics "ossl_prov_cipher_hw_sm4_ctr" ++ prog.globalEnv).lookup "sm4_ctr" = some (b2, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st")))))
    (hgv3 : (prog.fnStatics "ossl_prov_cipher_hw_sm4_ctr" ++ prog.globalEnv).lookup "hw_x86_64_sm4_ctr" = some (b3, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_cipher_hw_sm4_ctr" OpenSSL.ProvidersImplementationsCiphers.CipherSm4Hw.sourceTU_fn_ossl_prov_cipher_hw_sm4_ctr (ossl_prov_cipher_hw_sm4_ctr_inferred_spec prog.tags b1 b2 b3) := by
  pcm_enter
  rcases _g with ⟨_x0, q, v0, v1⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_cipher_hw_sm4_ecb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_prov_cipher_hw_sm4_ecb_inferred_spec (tags : TypeEnv) (b1 : BlockId) (_b2 : BlockId) (_b3 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CipherSm4Hw.sourceTU_fn_ossl_prov_cipher_hw_sm4_ecb.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CipherSm4Hw.sourceTU_fn_ossl_prov_cipher_hw_sm4_ecb.retTy
  ghost := BitVec 64 × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    PointsTo tags b1 8 g.2.1 (.int .u32) (.int .u32 g.2.2.1) ∗
    PointsTo tags b1 20 g.2.1 (.int .u32) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CipherSm4Hw.sourceTU_fn_ossl_prov_cipher_hw_sm4_ecb.retTy rv⌝ ∗
    PointsTo tags b1 8 g.2.1 (.int .u32) (.int .u32 g.2.2.1) ∗
    PointsTo tags b1 20 g.2.1 (.int .u32) (.int .u32 g.2.2.2)

theorem ossl_prov_cipher_hw_sm4_ecb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId} {b3 : BlockId}
    (hgv1 : (prog.fnStatics "ossl_prov_cipher_hw_sm4_ecb" ++ prog.globalEnv).lookup "OPENSSL_ia32cap_P" = some (b1, (.array (.int .u32) none)))
    (hgv2 : (prog.fnStatics "ossl_prov_cipher_hw_sm4_ecb" ++ prog.globalEnv).lookup "sm4_ecb" = some (b2, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st")))))
    (hgv3 : (prog.fnStatics "ossl_prov_cipher_hw_sm4_ecb" ++ prog.globalEnv).lookup "hw_x86_64_sm4_ecb" = some (b3, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_cipher_hw_sm4_ecb" OpenSSL.ProvidersImplementationsCiphers.CipherSm4Hw.sourceTU_fn_ossl_prov_cipher_hw_sm4_ecb (ossl_prov_cipher_hw_sm4_ecb_inferred_spec prog.tags b1 b2 b3) := by
  pcm_enter
  rcases _g with ⟨_x0, q, v0, v1⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_cipher_hw_sm4_ofb128`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_prov_cipher_hw_sm4_ofb128_inferred_spec (tags : TypeEnv) (b1 : BlockId) (_b2 : BlockId) (_b3 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CipherSm4Hw.sourceTU_fn_ossl_prov_cipher_hw_sm4_ofb128.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CipherSm4Hw.sourceTU_fn_ossl_prov_cipher_hw_sm4_ofb128.retTy
  ghost := BitVec 64 × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    PointsTo tags b1 8 g.2.1 (.int .u32) (.int .u32 g.2.2.1) ∗
    PointsTo tags b1 20 g.2.1 (.int .u32) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CipherSm4Hw.sourceTU_fn_ossl_prov_cipher_hw_sm4_ofb128.retTy rv⌝ ∗
    PointsTo tags b1 8 g.2.1 (.int .u32) (.int .u32 g.2.2.1) ∗
    PointsTo tags b1 20 g.2.1 (.int .u32) (.int .u32 g.2.2.2)

theorem ossl_prov_cipher_hw_sm4_ofb128_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId} {b3 : BlockId}
    (hgv1 : (prog.fnStatics "ossl_prov_cipher_hw_sm4_ofb128" ++ prog.globalEnv).lookup "OPENSSL_ia32cap_P" = some (b1, (.array (.int .u32) none)))
    (hgv2 : (prog.fnStatics "ossl_prov_cipher_hw_sm4_ofb128" ++ prog.globalEnv).lookup "sm4_ofb128" = some (b2, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st")))))
    (hgv3 : (prog.fnStatics "ossl_prov_cipher_hw_sm4_ofb128" ++ prog.globalEnv).lookup "hw_x86_64_sm4_ofb128" = some (b3, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_cipher_hw_sm4_ofb128" OpenSSL.ProvidersImplementationsCiphers.CipherSm4Hw.sourceTU_fn_ossl_prov_cipher_hw_sm4_ofb128 (ossl_prov_cipher_hw_sm4_ofb128_inferred_spec prog.tags b1 b2 b3) := by
  pcm_enter
  rcases _g with ⟨_x0, q, v0, v1⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  pcm_run

end

end OpenSSL.Proof.Inferred.ProvidersImplementationsCiphersCipherSm4Hw
