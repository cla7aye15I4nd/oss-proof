import Krb5.Code.src.lib.crypto.krb.«old_api_glue.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/crypto/krb/old_api_glue.c`: bodies proved under an inferred footprint

`krb5_eblock_enctype`, `krb5_finish_key`, `krb5_finish_random_key`, `krb5_process_key`,
`krb5_use_enctype`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibCryptoKrbOldApiGlue

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_eblock_enctype`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_eblock_enctype_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_eblock_enctype.params.map (·.ty)
  retTy := Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_eblock_enctype.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4) g.2.2.2.2.1 (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_eblock_enctype.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4) g.2.2.2.2.1 (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2)

theorem krb5_eblock_enctype_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_encrypt_block") "crypto_entry" = some (4, (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "krb5_eblock_enctype" Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_eblock_enctype (krb5_eblock_enctype_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0⟩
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

/-- `krb5_finish_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_finish_key_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_finish_key.params.map (·.ty)
  retTy := Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_finish_key.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_finish_key.retTy rv⌝

theorem krb5_finish_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "krb5_finish_key" Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_finish_key (krb5_finish_key_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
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

/-- `krb5_finish_random_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_finish_random_key_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_finish_random_key.params.map (·.ty)
  retTy := Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_finish_random_key.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_finish_random_key.retTy rv⌝

theorem krb5_finish_random_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "krb5_finish_random_key" Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_finish_random_key (krb5_finish_random_key_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2⟩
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

/-- `krb5_process_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_process_key_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_process_key.params.map (·.ty)
  retTy := Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_process_key.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_process_key.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))

theorem krb5_process_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_encrypt_block") "key" = some (8, (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))))) :
    PCMBodyValid prog cfg ext n "krb5_process_key" Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_process_key (krb5_process_key_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2⟩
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

/-- `krb5_use_enctype`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_use_enctype_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_use_enctype.params.map (·.ty)
  retTy := Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_use_enctype.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 4) (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_use_enctype.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 4) (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))

theorem krb5_use_enctype_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_encrypt_block") "crypto_entry" = some (4, (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "krb5_use_enctype" Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_use_enctype (krb5_use_enctype_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Krb5.Proof.Inferred.LibCryptoKrbOldApiGlue
