import Brotli.Code.c.enc.«encode.c»
import SepLogic.PCM.AutoSegment

/-!
# `c/enc/encode.c`: `EncodeWindowBits`

`EncodeWindowBits(lgwin, large_window, last_bytes, last_bytes_bits)` stores the stream header's
window-size bits into `*last_bytes` (a `uint16_t`) and their number into `*last_bytes_bits` (a
`uint8_t`). `EncodeWindowBits_body` proves the body in `SepLogic.PCM`:

- both cells are writable and may be uninitialised (`PointsToAny`), at any offsets of any
  blocks (the caller passes two fields of the encoder state); they are given back written
  (`∃ v, PointsToRW`), since every path stores into both;
- `large_window` is any `int`; when it is zero, `lgwin` lies in `[8, 2^30 + 16]`. This is the
  exact condition under which the body is defined: for `lgwin > 17` the signed
  `(lgwin - 17) << 1` overflows above `2^30 + 16`, and for `lgwin < 16` the shift
  `(lgwin - 8) << 4` of a negative value is undefined below 8. Its callers meet it with room to
  spare: `BrotliEncoderCreateInstance`/`EnsureInitialized` call it after `SanitizeParams` has
  clamped `lgwin` to `[BROTLI_MIN_WINDOW_BITS, BROTLI_MAX_WINDOW_BITS] = [10, 24]` (or to
  `[10, 30]` with `large_window`), and the quality 0/1 path only raises it to `18`.

The proof splits on that disjunction. Each case is one call of `pcm_run`; in the case
`large_window ≠ 0` the branch `large_window == 0` contradicts the case hypothesis, and
`contradiction` closes it where `pcm_run` stops. The two written cells are handed back by
`pexists_intro`.

This theorem is a statement about the body in the PCM logic and is not a conjunct of the
project's `Goal.safety`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Brotli.Proof.Encode

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM
open Brotli.Encode

/-- `uint16_t`, the type of `*last_bytes`. -/
abbrev u16Ty : CTy := .typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))
/-- `uint8_t`, the type of `*last_bytes_bits`. -/
abbrev u8Ty : CTy := .typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))

/-- `EncodeWindowBits(lgwin, large_window, last_bytes, last_bytes_bits)`. Ghost: the block and
offset of each of the two cells, `lgwin` and `large_window`. -/
def encodeWindowBitsSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := sourceTU_fn_EncodeWindowBits.params.map (·.ty)
  retTy := sourceTU_fn_EncodeWindowBits.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    let (b1, o1, b2, o2, lg, lw) := g
    ⌜args = [.int .i32 lg, .int .i32 lw, .ptr b1 (Int64.ofInt (o1 : Int)),
        .ptr b2 (Int64.ofInt (o2 : Int))] ∧
      o1 + 2 < ptrDiffLimit ∧ o2 + 1 < ptrDiffLimit ∧
      (lw ≠ 0 ∨ (8 ≤ lg.toInt ∧ lg.toInt ≤ 2 ^ 30 + 16))⌝ ∗
    PointsToAny tags b1 o1 u16Ty ∗ PointsToAny tags b2 o2 u8Ty
  post := fun g _ rv =>
    let (b1, o1, b2, o2, _, _) := g
    ⌜PCMRetCanon sourceTU_fn_EncodeWindowBits.retTy rv⌝ ∗
    pexists (fun v => PointsToRW tags b1 o1 u16Ty v) ∗
    pexists (fun v => PointsToRW tags b2 o2 u8Ty v)

/-- The postcondition: the two written cells, handed back without their values. -/
macro "cells_close" : tactic => `(tactic|
  exact (psep_comm _ _).mp.trans
    (psep_mono (pexists_intro _ (Entails.refl _)) (pexists_intro _ (Entails.refl _))))

theorem EncodeWindowBits_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "EncodeWindowBits" sourceTU_fn_EncodeWindowBits
      (encodeWindowBitsSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b1, o1, b2, o2, lg, lw⟩
  have hpre := _hSt.elim_pure_sep_right
  clear _hSt
  obtain ⟨⟨heq, hl1, hl2, hlg⟩, _hSt⟩ := hpre
  injection heq with hp t1
  injection t1 with hp2 t2
  injection t2 with hp3 t3
  injection t3 with hp4 _
  cases hp
  cases hp2
  subst hp3 hp4
  dsimp only at _hSt hk
  rcases hlg with hlw | ⟨hlo, hhi⟩
  · pcm_run with (contradiction)
    all_goals cells_close
  · pcm_run
    all_goals cells_close

/-- info: 'Brotli.Proof.Encode.EncodeWindowBits_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EncodeWindowBits_body

end Brotli.Proof.Encode
