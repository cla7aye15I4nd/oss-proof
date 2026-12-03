import OpenSSL.Code.crypto.ec.«ec_mult.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ec/ec_mult.c`: bodies proved under an inferred footprint

`ossl_ec_wNAF_have_precompute_mult`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEcEcMult

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_ec_wNAF_have_precompute_mult`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_ec_wNAF_have_precompute_mult_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcMult.sourceTU_fn_ossl_ec_wNAF_have_precompute_mult.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcMult.sourceTU_fn_ossl_ec_wNAF_have_precompute_mult.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 160 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.1 (.ptr (.typedef "EC_PRE_COMP" (.structTy "ec_pre_comp_st"))) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcMult.sourceTU_fn_ossl_ec_wNAF_have_precompute_mult.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.1 (.ptr (.typedef "EC_PRE_COMP" (.structTy "ec_pre_comp_st"))) g.2.2.2.2

theorem ossl_ec_wNAF_have_precompute_mult_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_group_st") "pre_comp_type" = some (152, (.int .u32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ec_group_st") "pre_comp" = some (160, (.anonUnion [("nistp224", (.ptr (.typedef "NISTP224_PRE_COMP" (.structTy "nistp224_pre_comp_st")))), ("nistp256", (.ptr (.typedef "NISTP256_PRE_COMP" (.structTy "nistp256_pre_comp_st")))), ("nistp384", (.ptr (.typedef "NISTP384_PRE_COMP" (.structTy "nistp384_pre_comp_st")))), ("nistp521", (.ptr (.typedef "NISTP521_PRE_COMP" (.structTy "nistp521_pre_comp_st")))), ("nistz256", (.ptr (.typedef "NISTZ256_PRE_COMP" (.structTy "nistz256_pre_comp_st")))), ("ec", (.ptr (.typedef "EC_PRE_COMP" (.structTy "ec_pre_comp_st"))))])))
    (hfl2 : fieldLayout? prog.tags (.anonUnion [("nistp224", (.ptr (.typedef "NISTP224_PRE_COMP" (.structTy "nistp224_pre_comp_st")))), ("nistp256", (.ptr (.typedef "NISTP256_PRE_COMP" (.structTy "nistp256_pre_comp_st")))), ("nistp384", (.ptr (.typedef "NISTP384_PRE_COMP" (.structTy "nistp384_pre_comp_st")))), ("nistp521", (.ptr (.typedef "NISTP521_PRE_COMP" (.structTy "nistp521_pre_comp_st")))), ("nistz256", (.ptr (.typedef "NISTZ256_PRE_COMP" (.structTy "nistz256_pre_comp_st")))), ("ec", (.ptr (.typedef "EC_PRE_COMP" (.structTy "ec_pre_comp_st"))))]) "ec" = some (0, (.ptr (.typedef "EC_PRE_COMP" (.structTy "ec_pre_comp_st")))))
    (hen0 : enumConst? prog.tags "PCT_ec" = some 6)
    (hgl0 : (prog.fnStatics "ossl_ec_wNAF_have_precompute_mult" ++ prog.globalEnv).lookup "PCT_ec" = none) :
    PCMBodyValid prog cfg ext n "ossl_ec_wNAF_have_precompute_mult" OpenSSL.CryptoEc.EcMult.sourceTU_fn_ossl_ec_wNAF_have_precompute_mult (ossl_ec_wNAF_have_precompute_mult_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEcEcMult
