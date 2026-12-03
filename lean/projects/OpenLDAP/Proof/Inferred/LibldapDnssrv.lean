import OpenLDAP.Code.libraries.libldap.«dnssrv.c»
import SepLogic.PCM.AutoSegment

/-!
# `libraries/libldap/dnssrv.c`: bodies proved under an inferred footprint

`srv_cmp`, `srv_rand`, `srv_srand`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenLDAP/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenLDAP.Proof.Inferred.LibldapDnssrv

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `srv_cmp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the 2 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def srv_cmp_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Dnssrv.sourceTU_fn_srv_cmp.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Dnssrv.sourceTU_fn_srv_cmp.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 16 × BitVec 16 × BitVec 16 × BitVec 16
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 2 < ptrDiffLimit ∧ g.2.2.2.1 + 2 < ptrDiffLimit ∧ (-2147483648 ≤ (↑g.2.2.2.2.2.2.2.2.toNat : Int).bmod 4294967296 - (↑g.2.2.2.2.2.2.1.toNat : Int).bmod 4294967296 ∧  (↑g.2.2.2.2.2.2.2.2.toNat : Int).bmod 4294967296 - (↑g.2.2.2.2.2.2.1.toNat : Int).bmod 4294967296 ≤ 2147483647) ∧ (-2147483648 ≤ (↑g.2.2.2.2.2.1.toNat : Int).bmod 4294967296 - (↑g.2.2.2.2.2.2.2.1.toNat : Int).bmod 4294967296 ∧  (↑g.2.2.2.2.2.1.toNat : Int).bmod 4294967296 - (↑g.2.2.2.2.2.2.2.1.toNat : Int).bmod 4294967296 ≤ 2147483647)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "u_short" (.typedef "__u_short" (.int .u16))) (.int .u16 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.2.2.1 (.typedef "u_short" (.typedef "__u_short" (.int .u16))) (.int .u16 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "u_short" (.typedef "__u_short" (.int .u16))) (.int .u16 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 2) g.2.2.2.2.1 (.typedef "u_short" (.typedef "__u_short" (.int .u16))) (.int .u16 g.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.Dnssrv.sourceTU_fn_srv_cmp.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "u_short" (.typedef "__u_short" (.int .u16))) (.int .u16 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.2.2.1 (.typedef "u_short" (.typedef "__u_short" (.int .u16))) (.int .u16 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "u_short" (.typedef "__u_short" (.int .u16))) (.int .u16 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 2) g.2.2.2.2.1 (.typedef "u_short" (.typedef "__u_short" (.int .u16))) (.int .u16 g.2.2.2.2.2.2.2.2)

theorem srv_cmp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "srv_record") "priority" = some (0, (.typedef "u_short" (.typedef "__u_short" (.int .u16)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "srv_record") "weight" = some (2, (.typedef "u_short" (.typedef "__u_short" (.int .u16))))) :
    PCMBodyValid prog cfg ext n "srv_cmp" OpenLDAP.Libldap.Dnssrv.sourceTU_fn_srv_cmp (srv_cmp_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v3, v1, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0, _hreq1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0 _hreq1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `srv_rand`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def srv_rand_inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Dnssrv.sourceTU_fn_srv_rand.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Dnssrv.sourceTU_fn_srv_rand.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsToRW tags b0 0 (.typedef "ac_uint4" (.int .u32)) (.int .u32 g)
  post := fun _ _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.Dnssrv.sourceTU_fn_srv_rand.retTy rv⌝ ∗
    PointsToAny tags b0 0 (.typedef "ac_uint4" (.int .u32))

theorem srv_rand_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "srv_rand" ++ prog.globalEnv).lookup "srv_seed" = some (b0, (.typedef "ac_uint4" (.int .u32)))) :
    PCMBodyValid prog cfg ext n "srv_rand" OpenLDAP.Libldap.Dnssrv.sourceTU_fn_srv_rand (srv_rand_inferred_spec prog.tags b0) := by
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `srv_srand`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def srv_srand_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Dnssrv.sourceTU_fn_srv_srand.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Dnssrv.sourceTU_fn_srv_srand.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝ ∗
    PointsToAny tags b1 0 (.typedef "ac_uint4" (.int .u32))
  post := fun _ _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.Dnssrv.sourceTU_fn_srv_srand.retTy rv⌝ ∗
    PointsToAny tags b1 0 (.typedef "ac_uint4" (.int .u32))

theorem srv_srand_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "srv_srand" ++ prog.globalEnv).lookup "srv_seed" = some (b1, (.typedef "ac_uint4" (.int .u32)))) :
    PCMBodyValid prog cfg ext n "srv_srand" OpenLDAP.Libldap.Dnssrv.sourceTU_fn_srv_srand (srv_srand_inferred_spec prog.tags b1) := by
  pcm_enter
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with _ha0 _
  pcm_run

end

end OpenLDAP.Proof.Inferred.LibldapDnssrv
