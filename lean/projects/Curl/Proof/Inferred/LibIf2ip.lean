import Curl.Code.lib.«if2ip.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/if2ip.c`: bodies proved under an inferred footprint

`Curl_ipv6_scope`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibIf2ip

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_ipv6_scope`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def Curl_ipv6_scope_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.If2ip.sourceTU_fn_Curl_ipv6_scope.params.map (·.ty)
  retTy := Curl.Lib.If2ip.sourceTU_fn_Curl_ipv6_scope.retTy
  ghost := BlockId × Nat × Frac × BitVec 16 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 23 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "sa_family_t" (.int .u16)) (.int .u16 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 9) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 10) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 11) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 12) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 13) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 14) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 15) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 17) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 18) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 19) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 20) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 21) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 22) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 23) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.If2ip.sourceTU_fn_Curl_ipv6_scope.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "sa_family_t" (.int .u16)) (.int .u16 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 9) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 10) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 11) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 12) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 13) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 14) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 15) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 17) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 18) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 19) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 20) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 21) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 22) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 23) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

theorem Curl_ipv6_scope_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "sockaddr") "sa_family" = some (0, (.typedef "sa_family_t" (.int .u16))))
    (hfl1 : fieldLayout? prog.tags (.structTy "sockaddr_in6") "sin6_addr" = some (8, (.structTy "in6_addr")))
    (hfl2 : fieldLayout? prog.tags (.structTy "in6_addr") "__in6_u" = some (0, (.anonUnion [("__u6_addr8", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 16))), ("__u6_addr16", (.array (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (some 8))), ("__u6_addr32", (.array (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (some 4)))]))) :
    PCMBodyValid prog cfg ext n "Curl_ipv6_scope" Curl.Lib.If2ip.sourceTU_fn_Curl_ipv6_scope (Curl_ipv6_scope_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibIf2ip
