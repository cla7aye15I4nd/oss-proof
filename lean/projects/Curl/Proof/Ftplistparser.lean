import Curl.Code.lib.«ftplistparser.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/ftplistparser.c`: `ftp_pl_get_permission`

`ftp_pl_get_permission` turns the nine permission characters of a UNIX `LIST` line
(`rwxr-xr-x`) into a bit mask. It reads `str[0]` … `str[8]` and, for each character, runs an
`if` / `else if` chain that sets bits of a local: nine statements one after another with 3, 3, 5,
3, 3, 5, 3, 3 and 5 ways through, 91 125 paths from the first statement to the `return`.

`ftp_pl_get_permission_body` proves the body in `SepLogic.PCM` against a byte-granular
specification: the argument points at any offset of any block, the nine bytes there are readable
with any fraction, they hold any values, and they are given back unchanged. The proof is one call
of `pcm_big`, which merges the paths where each statement ends, so the body is executed once
(24 joins) instead of once per path.

The function is `static` and has no contract of its own; this theorem is a statement about its
body in the PCM logic and is not a conjunct of `Curl.Spec.Goal.safety`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Ftplistparser

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM
open Curl.Lib.Ftplistparser

/-- The nine permission characters: readable with fraction `q` at offset `o` of block `b`,
character `i` holding `cs i`. -/
def PermChars (tags : TypeEnv) (b : BlockId) (o : Nat) (q : Frac) (cs : Nat → BitVec 8) : PProp :=
  PointsTo tags b (o + 0) q (.int .i8) (.int .i8 (cs 0)) ∗
  PointsTo tags b (o + 1) q (.int .i8) (.int .i8 (cs 1)) ∗
  PointsTo tags b (o + 2) q (.int .i8) (.int .i8 (cs 2)) ∗
  PointsTo tags b (o + 3) q (.int .i8) (.int .i8 (cs 3)) ∗
  PointsTo tags b (o + 4) q (.int .i8) (.int .i8 (cs 4)) ∗
  PointsTo tags b (o + 5) q (.int .i8) (.int .i8 (cs 5)) ∗
  PointsTo tags b (o + 6) q (.int .i8) (.int .i8 (cs 6)) ∗
  PointsTo tags b (o + 7) q (.int .i8) (.int .i8 (cs 7)) ∗
  PointsTo tags b (o + 8) q (.int .i8) (.int .i8 (cs 8))

/-- `ftp_pl_get_permission(str)`: `str` points at nine readable characters, which are returned
as they were; the result is an `unsigned int`. -/
def getPermissionSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := sourceTU_fn_ftp_pl_get_permission.params.map (·.ty)
  retTy := sourceTU_fn_ftp_pl_get_permission.retTy
  ghost := BlockId × Nat × Frac × (Nat → BitVec 8)
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PermChars tags g.1 g.2.1 g.2.2.1 g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon sourceTU_fn_ftp_pl_get_permission.retTy rv⌝ ∗
    PermChars tags g.1 g.2.1 g.2.2.1 g.2.2.2

theorem ftp_pl_get_permission_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} :
    PCMBodyValid prog cfg ext n "ftp_pl_get_permission" sourceTU_fn_ftp_pl_get_permission
      (getPermissionSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, q, cs⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with hp _
  subst hp
  dsimp only [PermChars] at _hSt hk
  pcm_big

/-- info: 'Curl.Proof.Ftplistparser.ftp_pl_get_permission_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ftp_pl_get_permission_body

end Curl.Proof.Ftplistparser
