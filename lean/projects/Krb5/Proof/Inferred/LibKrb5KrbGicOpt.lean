import Krb5.Code.src.lib.krb5.krb.«gic_opt.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/krb5/krb/gic_opt.c`: bodies proved under an inferred footprint

`k5_gic_opt_get_expire_cb`, `k5_gic_opt_get_fast_ccache_name`, `k5_gic_opt_get_fast_flags`,
`k5_gic_opt_get_in_ccache`, `k5_gic_opt_get_out_ccache`, `k5_gic_opt_get_responder`,
`k5_gic_opt_pac_request`, `krb5_get_init_creds_opt_get_fast_flags`,
`krb5_get_init_creds_opt_init`, `krb5_get_init_creds_opt_set_address_list`,
`krb5_get_init_creds_opt_set_anonymous`, `krb5_get_init_creds_opt_set_canonicalize`,
`krb5_get_init_creds_opt_set_change_password_prompt`, `krb5_get_init_creds_opt_set_etype_list`,
`krb5_get_init_creds_opt_set_expire_callback`, `krb5_get_init_creds_opt_set_fast_flags`,
`krb5_get_init_creds_opt_set_forwardable`, `krb5_get_init_creds_opt_set_in_ccache`,
`krb5_get_init_creds_opt_set_out_ccache`, `krb5_get_init_creds_opt_set_pac_request`,
`krb5_get_init_creds_opt_set_preauth_list`, `krb5_get_init_creds_opt_set_proxiable`,
`krb5_get_init_creds_opt_set_renew_life`, `krb5_get_init_creds_opt_set_responder`,
`krb5_get_init_creds_opt_set_salt`, `krb5_get_init_creds_opt_set_tkt_life`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKrb5KrbGicOpt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_gic_opt_get_expire_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_gic_opt_get_expire_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_expire_cb.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_expire_cb.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 128 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.2.2.2.2.1 (.typedef "krb5_expire_callback_func" (.fnPtr .void [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr .void), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_boolean" (.int .u32))] false)) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "krb5_expire_callback_func" (.fnPtr .void [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr .void), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_boolean" (.int .u32))] false)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_expire_cb.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.2.2.2.2.1 (.typedef "krb5_expire_callback_func" (.fnPtr .void [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr .void), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_boolean" (.int .u32))] false)) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "krb5_expire_callback_func" (.fnPtr .void [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr .void), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_boolean" (.int .u32))] false)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr .void)

theorem k5_gic_opt_get_expire_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "extended_options") "expire_cb" = some (120, (.typedef "krb5_expire_callback_func" (.fnPtr .void [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr .void), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_boolean" (.int .u32))] false))))
    (hfl2 : fieldLayout? prog.tags (.structTy "extended_options") "expire_data" = some (128, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "k5_gic_opt_get_expire_cb" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_expire_cb (k5_gic_opt_get_expire_cb_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v2, v3, v4⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_gic_opt_get_fast_ccache_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_gic_opt_get_fast_ccache_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_fast_ccache_name.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_fast_ccache_name.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_fast_ccache_name.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2

theorem k5_gic_opt_get_fast_ccache_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "extended_options") "fast_ccache_name" = some (88, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "k5_gic_opt_get_fast_ccache_name" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_fast_ccache_name (k5_gic_opt_get_fast_ccache_name_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_gic_opt_get_fast_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_gic_opt_get_fast_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_fast_flags.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_fast_flags.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_fast_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2)

theorem k5_gic_opt_get_fast_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "extended_options") "fast_flags" = some (112, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "k5_gic_opt_get_fast_flags" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_fast_flags (k5_gic_opt_get_fast_flags_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_gic_opt_get_in_ccache`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_gic_opt_get_in_ccache_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_in_ccache.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_in_ccache.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_in_ccache.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))) g.2.2.2.2

theorem k5_gic_opt_get_in_ccache_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "extended_options") "in_ccache" = some (96, (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))))) :
    PCMBodyValid prog cfg ext n "k5_gic_opt_get_in_ccache" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_in_ccache (k5_gic_opt_get_in_ccache_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_gic_opt_get_out_ccache`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_gic_opt_get_out_ccache_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_out_ccache.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_out_ccache.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 104 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_out_ccache.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))) g.2.2.2.2

theorem k5_gic_opt_get_out_ccache_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "extended_options") "out_ccache" = some (104, (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))))) :
    PCMBodyValid prog cfg ext n "k5_gic_opt_get_out_ccache" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_out_ccache (k5_gic_opt_get_out_ccache_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_gic_opt_get_responder`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_gic_opt_get_responder_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_responder.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_responder.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 144 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 136) g.2.2.2.2.2.2.1 (.typedef "krb5_responder_fn" (.fnPtr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr .void), (.typedef "krb5_responder_context" (.ptr (.structTy "krb5_responder_context_st")))] false)) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 144) g.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "krb5_responder_fn" (.fnPtr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr .void), (.typedef "krb5_responder_context" (.ptr (.structTy "krb5_responder_context_st")))] false)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_responder.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 136) g.2.2.2.2.2.2.1 (.typedef "krb5_responder_fn" (.fnPtr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr .void), (.typedef "krb5_responder_context" (.ptr (.structTy "krb5_responder_context_st")))] false)) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 144) g.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "krb5_responder_fn" (.fnPtr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr .void), (.typedef "krb5_responder_context" (.ptr (.structTy "krb5_responder_context_st")))] false)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr .void)

theorem k5_gic_opt_get_responder_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "extended_options") "responder" = some (136, (.typedef "krb5_responder_fn" (.fnPtr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr .void), (.typedef "krb5_responder_context" (.ptr (.structTy "krb5_responder_context_st")))] false))))
    (hfl2 : fieldLayout? prog.tags (.structTy "extended_options") "responder_data" = some (144, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "k5_gic_opt_get_responder" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_get_responder (k5_gic_opt_get_responder_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v2, v3, v4⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_gic_opt_pac_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_gic_opt_pac_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_pac_request.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_pac_request.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 152 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_pac_request.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)

theorem k5_gic_opt_pac_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "extended_options") "pac_request" = some (152, (.int .i32))) :
    PCMBodyValid prog cfg ext n "k5_gic_opt_pac_request" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_k5_gic_opt_pac_request (k5_gic_opt_pac_request_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_get_init_creds_opt_get_fast_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_get_init_creds_opt_get_fast_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_get_fast_flags.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_get_fast_flags.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 112 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 112) g.2.2.2.2.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_get_fast_flags.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 112) g.2.2.2.2.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))

theorem krb5_get_init_creds_opt_get_fast_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "extended_options") "fast_flags" = some (112, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "krb5_get_init_creds_opt_get_fast_flags" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_get_fast_flags (krb5_get_init_creds_opt_get_fast_flags_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v1, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_get_init_creds_opt_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_get_init_creds_opt_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_init.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_init.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))

theorem krb5_get_init_creds_opt_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "krb5_get_init_creds_opt_init" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_init (krb5_get_init_creds_opt_init_inferred_spec prog.tags) := by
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

/-- `krb5_get_init_creds_opt_set_address_list`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_get_init_creds_opt_set_address_list_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_address_list.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_address_list.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_address_list.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))

theorem krb5_get_init_creds_opt_set_address_list_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "address_list" = some (40, (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))))) :
    PCMBodyValid prog cfg ext n "krb5_get_init_creds_opt_set_address_list" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_address_list (krb5_get_init_creds_opt_set_address_list_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0⟩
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

/-- `krb5_get_init_creds_opt_set_anonymous`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_get_init_creds_opt_set_anonymous_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_anonymous.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_anonymous.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_anonymous.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))

theorem krb5_get_init_creds_opt_set_anonymous_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "krb5_get_init_creds_opt_set_anonymous" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_anonymous (krb5_get_init_creds_opt_set_anonymous_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_get_init_creds_opt_set_canonicalize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_get_init_creds_opt_set_canonicalize_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_canonicalize.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_canonicalize.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_canonicalize.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))

theorem krb5_get_init_creds_opt_set_canonicalize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "krb5_get_init_creds_opt_set_canonicalize" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_canonicalize (krb5_get_init_creds_opt_set_canonicalize_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_get_init_creds_opt_set_change_password_prompt`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_get_init_creds_opt_set_change_password_prompt_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_change_password_prompt.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_change_password_prompt.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_change_password_prompt.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))

theorem krb5_get_init_creds_opt_set_change_password_prompt_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "krb5_get_init_creds_opt_set_change_password_prompt" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_change_password_prompt (krb5_get_init_creds_opt_set_change_password_prompt_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_get_init_creds_opt_set_etype_list`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_get_init_creds_opt_set_etype_list_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_etype_list.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_etype_list.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1] ∧ g.2.1 + 32 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.ptr (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_etype_list.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.ptr (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.int .i32)

theorem krb5_get_init_creds_opt_set_etype_list_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "etype_list" = some (24, (.ptr (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "etype_list_length" = some (32, (.int .i32))) :
    PCMBodyValid prog cfg ext n "krb5_get_init_creds_opt_set_etype_list" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_etype_list (krb5_get_init_creds_opt_set_etype_list_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, v0⟩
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

/-- `krb5_get_init_creds_opt_set_expire_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_get_init_creds_opt_set_expire_callback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_expire_callback.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_expire_callback.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 128 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 120) (.typedef "krb5_expire_callback_func" (.fnPtr .void [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr .void), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_boolean" (.int .u32))] false)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 128) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_expire_callback.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 120) (.typedef "krb5_expire_callback_func" (.fnPtr .void [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr .void), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_boolean" (.int .u32))] false)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 128) (.ptr .void)

theorem krb5_get_init_creds_opt_set_expire_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "extended_options") "expire_cb" = some (120, (.typedef "krb5_expire_callback_func" (.fnPtr .void [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr .void), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_boolean" (.int .u32))] false))))
    (hfl2 : fieldLayout? prog.tags (.structTy "extended_options") "expire_data" = some (128, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "krb5_get_init_creds_opt_set_expire_callback" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_expire_callback (krb5_get_init_creds_opt_set_expire_callback_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_get_init_creds_opt_set_fast_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_get_init_creds_opt_set_fast_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_fast_flags.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_fast_flags.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 112) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_fast_flags.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 112) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))

theorem krb5_get_init_creds_opt_set_fast_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "extended_options") "fast_flags" = some (112, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "krb5_get_init_creds_opt_set_fast_flags" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_fast_flags (krb5_get_init_creds_opt_set_fast_flags_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, v0⟩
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

/-- `krb5_get_init_creds_opt_set_forwardable`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_get_init_creds_opt_set_forwardable_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_forwardable.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_forwardable.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 12 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_forwardable.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.int .i32)

theorem krb5_get_init_creds_opt_set_forwardable_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "forwardable" = some (12, (.int .i32))) :
    PCMBodyValid prog cfg ext n "krb5_get_init_creds_opt_set_forwardable" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_forwardable (krb5_get_init_creds_opt_set_forwardable_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_get_init_creds_opt_set_in_ccache`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_get_init_creds_opt_set_in_ccache_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_in_ccache.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_in_ccache.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 96 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 96) (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache")))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_in_ccache.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 96) (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache")))

theorem krb5_get_init_creds_opt_set_in_ccache_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "extended_options") "in_ccache" = some (96, (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))))) :
    PCMBodyValid prog cfg ext n "krb5_get_init_creds_opt_set_in_ccache" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_in_ccache (krb5_get_init_creds_opt_set_in_ccache_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_get_init_creds_opt_set_out_ccache`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_get_init_creds_opt_set_out_ccache_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_out_ccache.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_out_ccache.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 104 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 104) (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache")))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_out_ccache.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 104) (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache")))

theorem krb5_get_init_creds_opt_set_out_ccache_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "extended_options") "out_ccache" = some (104, (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))))) :
    PCMBodyValid prog cfg ext n "krb5_get_init_creds_opt_set_out_ccache" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_out_ccache (krb5_get_init_creds_opt_set_out_ccache_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_get_init_creds_opt_set_pac_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_get_init_creds_opt_set_pac_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_pac_request.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_pac_request.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 152 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 152) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_pac_request.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 152) (.int .i32)

theorem krb5_get_init_creds_opt_set_pac_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "extended_options") "pac_request" = some (152, (.int .i32))) :
    PCMBodyValid prog cfg ext n "krb5_get_init_creds_opt_set_pac_request" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_pac_request (krb5_get_init_creds_opt_set_pac_request_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, v0⟩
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

/-- `krb5_get_init_creds_opt_set_preauth_list`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_get_init_creds_opt_set_preauth_list_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_preauth_list.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_preauth_list.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1] ∧ g.2.1 + 56 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.ptr (.typedef "krb5_preauthtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_preauth_list.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.ptr (.typedef "krb5_preauthtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.int .i32)

theorem krb5_get_init_creds_opt_set_preauth_list_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "preauth_list" = some (48, (.ptr (.typedef "krb5_preauthtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "preauth_list_length" = some (56, (.int .i32))) :
    PCMBodyValid prog cfg ext n "krb5_get_init_creds_opt_set_preauth_list" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_preauth_list (krb5_get_init_creds_opt_set_preauth_list_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, v0⟩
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

/-- `krb5_get_init_creds_opt_set_proxiable`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_get_init_creds_opt_set_proxiable_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_proxiable.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_proxiable.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_proxiable.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .i32)

theorem krb5_get_init_creds_opt_set_proxiable_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "proxiable" = some (16, (.int .i32))) :
    PCMBodyValid prog cfg ext n "krb5_get_init_creds_opt_set_proxiable" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_proxiable (krb5_get_init_creds_opt_set_proxiable_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_get_init_creds_opt_set_renew_life`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_get_init_creds_opt_set_renew_life_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_renew_life.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_renew_life.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "krb5_deltat" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_renew_life.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "krb5_deltat" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))

theorem krb5_get_init_creds_opt_set_renew_life_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "renew_life" = some (8, (.typedef "krb5_deltat" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "krb5_get_init_creds_opt_set_renew_life" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_renew_life (krb5_get_init_creds_opt_set_renew_life_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_get_init_creds_opt_set_responder`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_get_init_creds_opt_set_responder_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_responder.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_responder.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 144 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 136) (.typedef "krb5_responder_fn" (.fnPtr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr .void), (.typedef "krb5_responder_context" (.ptr (.structTy "krb5_responder_context_st")))] false)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 144) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_responder.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 136) (.typedef "krb5_responder_fn" (.fnPtr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr .void), (.typedef "krb5_responder_context" (.ptr (.structTy "krb5_responder_context_st")))] false)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 144) (.ptr .void)

theorem krb5_get_init_creds_opt_set_responder_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "extended_options") "responder" = some (136, (.typedef "krb5_responder_fn" (.fnPtr (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr .void), (.typedef "krb5_responder_context" (.ptr (.structTy "krb5_responder_context_st")))] false))))
    (hfl2 : fieldLayout? prog.tags (.structTy "extended_options") "responder_data" = some (144, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "krb5_get_init_creds_opt_set_responder" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_responder (krb5_get_init_creds_opt_set_responder_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_get_init_creds_opt_set_salt`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_get_init_creds_opt_set_salt_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_salt.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_salt.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_salt.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))

theorem krb5_get_init_creds_opt_set_salt_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "salt" = some (64, (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))) :
    PCMBodyValid prog cfg ext n "krb5_get_init_creds_opt_set_salt" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_salt (krb5_get_init_creds_opt_set_salt_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0⟩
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

/-- `krb5_get_init_creds_opt_set_tkt_life`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_get_init_creds_opt_set_tkt_life_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_tkt_life.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_tkt_life.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.typedef "krb5_deltat" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_tkt_life.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.typedef "krb5_deltat" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))

theorem krb5_get_init_creds_opt_set_tkt_life_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_get_init_creds_opt") "tkt_life" = some (4, (.typedef "krb5_deltat" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "krb5_get_init_creds_opt_set_tkt_life" Krb5.LibKrb5Krb.GicOpt.sourceTU_fn_krb5_get_init_creds_opt_set_tkt_life (krb5_get_init_creds_opt_set_tkt_life_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred.LibKrb5KrbGicOpt
