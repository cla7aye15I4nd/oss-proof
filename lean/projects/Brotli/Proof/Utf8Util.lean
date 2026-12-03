import Brotli.Code.c.enc.«utf8_util.c»
import SepLogic.PCM.AutoSegment

/-!
# `c/enc/utf8_util.c`: `BrotliParseAsUTF8`

`BrotliParseAsUTF8(symbol, input, size)` decodes one UTF-8 sequence of at most four bytes from
`input`, stores the code point (or `0x110000 | input[0]` for a byte that does not start a valid
sequence) into `*symbol` and returns the number of bytes it consumed. It reads `input[0]`
always and `input[k]` only under `size > k`, so it reads `min(size, 4)` bytes.

`BrotliParseAsUTF8_body` proves the body in `SepLogic.PCM` for every `size ≥ 1` (its only
caller, `BrotliIsMostlyUTF8`, calls it inside `while (i < length)` with `length - i`):

- the first `min(size, 4)` bytes of `input` are readable with any fraction, at any offset of
  their block (`InBytes`), and are given back unchanged;
- `*symbol` is a writable `int` that may be uninitialised (`PointsToAny`); it is given back
  written (`∃ v, PointsToRW`), since every path stores into it.

The proof splits on `size` (1, 2, 3, at least 4) because the number of readable bytes depends
on it; each case is one call of `pcm_run`, which proves the masks and the shifts
(`(input[0] & 7) << 18`) defined, merges the paths at the end of each `if` and leaves only the
postcondition, where the written cell is handed back by `pexists_intro`.

This theorem is a statement about the body in the PCM logic and is not a conjunct of the
project's `Goal.safety`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Brotli.Proof.Utf8Util

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM
open Brotli.Utf8Util

/-- The first `min k 4` input bytes (at least one): readable with fraction `q` at offset `o` of
block `b`, byte `i` holding `cs i`. -/
def InBytes (tags : TypeEnv) (b : BlockId) (o : Nat) (q : Frac) (cs : Nat → BitVec 8) :
    Nat → PProp
  | 0 | 1 => PointsTo tags b (o + 0) q (.int .u8) (.int .u8 (cs 0))
  | 2 =>
    PointsTo tags b (o + 0) q (.int .u8) (.int .u8 (cs 0)) ∗
    PointsTo tags b (o + 1) q (.int .u8) (.int .u8 (cs 1))
  | 3 =>
    PointsTo tags b (o + 0) q (.int .u8) (.int .u8 (cs 0)) ∗
    PointsTo tags b (o + 1) q (.int .u8) (.int .u8 (cs 1)) ∗
    PointsTo tags b (o + 2) q (.int .u8) (.int .u8 (cs 2))
  | _ + 4 =>
    PointsTo tags b (o + 0) q (.int .u8) (.int .u8 (cs 0)) ∗
    PointsTo tags b (o + 1) q (.int .u8) (.int .u8 (cs 1)) ∗
    PointsTo tags b (o + 2) q (.int .u8) (.int .u8 (cs 2)) ∗
    PointsTo tags b (o + 3) q (.int .u8) (.int .u8 (cs 3))

/-- `BrotliParseAsUTF8(symbol, input, size)`. Ghost: the block and offset of `*symbol`, the
block, offset and fraction of `input`, its bytes, and `size`. -/
def parseSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := sourceTU_fn_BrotliParseAsUTF8.params.map (·.ty)
  retTy := sourceTU_fn_BrotliParseAsUTF8.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × (Nat → BitVec 8) × Nat
  pre := fun g args =>
    let (bs, os, bi, oi, q, cs, sz) := g
    ⌜args = [.ptr bs (Int64.ofInt (os : Int)), .ptr bi (Int64.ofInt (oi : Int)),
        .int .u64 (BitVec.ofNat 64 sz)] ∧
      1 ≤ sz ∧ sz < 2 ^ 64 ∧ os + 4 < ptrDiffLimit ∧ oi + 4 < ptrDiffLimit⌝ ∗
    PointsToAny tags bs os (.int .i32) ∗
    InBytes tags bi oi q cs sz
  post := fun g _ rv =>
    let (bs, os, bi, oi, q, cs, sz) := g
    ⌜PCMRetCanon sourceTU_fn_BrotliParseAsUTF8.retTy rv⌝ ∗
    pexists (fun v => PointsToRW tags bs os (.int .i32) v) ∗
    InBytes tags bi oi q cs sz

theorem BrotliParseAsUTF8_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "BrotliParseAsUTF8" sourceTU_fn_BrotliParseAsUTF8
      (parseSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨bs, os, bi, oi, q, cs, sz⟩
  have ⟨⟨heq, h1, h64, hlo, hli⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with hp t1
  injection t1 with hp2 t2
  injection t2 with hp3 _
  subst hp hp2
  cases hp3
  obtain _ | _ | _ | _ | k := sz
  · omega
  all_goals dsimp only [InBytes] at _hSt hk
  · pcm_run
    all_goals exact psep_mono_left (pexists_intro _ (Entails.refl _))
  · pcm_run
    all_goals exact psep_mono_left (pexists_intro _ (Entails.refl _))
  · pcm_run
    all_goals exact psep_mono_left (pexists_intro _ (Entails.refl _))
  · pcm_run
    all_goals exact psep_mono_left (pexists_intro _ (Entails.refl _))

/-- info: 'Brotli.Proof.Utf8Util.BrotliParseAsUTF8_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BrotliParseAsUTF8_body

end Brotli.Proof.Utf8Util
