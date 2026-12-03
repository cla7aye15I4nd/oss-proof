import Krb5.Code.src.lib.crypto.builtin.aes.«aescrypt.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/crypto/builtin/aes/aescrypt.c`: bodies proved under an inferred footprint

`iov_cursor_advance`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibCryptoBuiltinAesAescrypt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `iov_cursor_advance`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def iov_cursor_advance_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibCryptoBuiltinAes.Aescrypt.sourceTU_fn_iov_cursor_advance.params.map (·.ty)
  retTy := Krb5.LibCryptoBuiltinAes.Aescrypt.sourceTU_fn_iov_cursor_advance.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 40) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 56) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibCryptoBuiltinAes.Aescrypt.sourceTU_fn_iov_cursor_advance.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.1) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.typedef "size_t" (.int .u64))

theorem iov_cursor_advance_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "iov_cursor") "in_pos" = some (40, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "iov_cursor") "block_size" = some (16, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "iov_cursor") "out_pos" = some (56, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "iov_cursor_advance" Krb5.LibCryptoBuiltinAes.Aescrypt.sourceTU_fn_iov_cursor_advance (iov_cursor_advance_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0, v1, v2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred.LibCryptoBuiltinAesAescrypt
