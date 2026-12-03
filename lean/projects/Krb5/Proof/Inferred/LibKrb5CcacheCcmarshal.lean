import Krb5.Code.src.lib.krb5.ccache.«ccmarshal.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/krb5/ccache/ccmarshal.c`: bodies proved under an inferred footprint

`mcred_header`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKrb5CcacheCcmarshal

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `mcred_header`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def mcred_header_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_mcred_header.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_mcred_header.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val × BitVec 32 × BitVec 32 × BitVec 32 × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 112 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 28) g.2.2.2.2.2.2.1 (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 84) g.2.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 100) g.2.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata")))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))) g.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))) g.2.2.2.2.2.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_mcred_header.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 28) g.2.2.2.2.2.2.1 (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 84) g.2.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 100) g.2.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata")))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))) g.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))) g.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem mcred_header_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_creds") "client" = some (8, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_creds") "server" = some (16, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_creds") "keyblock" = some (24, (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_keyblock") "enctype" = some (4, (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl4 : fieldLayout? prog.tags (.structTy "_krb5_creds") "ticket" = some (80, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl5 : fieldLayout? prog.tags (.structTy "_krb5_data") "length" = some (4, (.int .u32)))
    (hfl6 : fieldLayout? prog.tags (.structTy "_krb5_creds") "second_ticket" = some (96, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl7 : fieldLayout? prog.tags (.structTy "_krb5_creds") "authdata" = some (112, (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))))
    (hfl8 : fieldLayout? prog.tags (.structTy "_krb5_creds") "addresses" = some (72, (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))))) :
    PCMBodyValid prog cfg ext n "mcred_header" Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_mcred_header (mcred_header_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v1, v2, v3, v4, v7, v8⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred.LibKrb5CcacheCcmarshal
