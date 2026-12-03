import Curl.Code.lib.«conncache.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/conncache.c`: bodies proved under an inferred footprint

`cpool_conn_can_be_closed`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibConncache

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cpool_conn_can_be_closed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def cpool_conn_can_be_closed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Conncache.sourceTU_fn_cpool_conn_can_be_closed.params.map (·.ty)
  retTy := Curl.Lib.Conncache.sourceTU_fn_cpool_conn_can_be_closed.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 620 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 616) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 620) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Conncache.sourceTU_fn_cpool_conn_can_be_closed.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 616) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 620) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2)

theorem cpool_conn_can_be_closed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "connectdata") "attached_xfers" = some (620, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "connectdata") "bits" = some (616, (.structTy "ConnectBits")))
    (hfl2 : fieldLayout? prog.tags (.structTy "ConnectBits") "connect_only" = some (0, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0))) :
    PCMBodyValid prog cfg ext n "cpool_conn_can_be_closed" Curl.Lib.Conncache.sourceTU_fn_cpool_conn_can_be_closed (cpool_conn_can_be_closed_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibConncache
