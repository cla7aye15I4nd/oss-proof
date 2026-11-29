import Zlib.Proof.InfbackMain14
import Zlib.Proof.InfbackModesLen51
import Zlib.Proof.LibzSafety

/-!
# `Zlib.Proof.InfbackBundle` — the `FrozenInfbackSpecs` producer for `LibzSafety.mkInfback`

`frozenInfbackSpecs` has the `BundleProducer FrozenInfbackSpecs` shape expected by
`libz_safety_of_frozen`. It is assembled from `inflateBackInit__safe`, `inflateBackEnd_safe`
(`InfbackInit.lean`) and `inflateBack_safe_afterState` (`InfbackMain14`), and still takes the two
open `inflateBack` obligations as named hypotheses.

## Hand-off notes (current)
* Open hypothesis 1, `LenCopyW` (`InfbackModesLen51`): the window copy loop `[67]` and `break`
  `[68]` from `LenCopyEntry` (which carries `offset ≤ wsize - (whave < wsize ? left : 0)`).
  Everything before is proved: `lenTailW_of_copy : LenCopyW → LenTailW` (Len37–51: length extra
  bits, distance root and second-level decode, `DROPBITS`, invalid-distance arm, `state->offset`,
  distance extra bits, "too far back" check). Slot validity (`op & 15 ≤ 13`, `offset ≤ 32768`,
  `length ≤ 258`) is not threaded; the copy loop needs `length < 2^32` (in `IbStateAt`) and the
  exported "too far back" bound, not those slot bounds.
* Open hypothesis 2, `IbAfterStateW` (`InfbackMain14`): statements 15..24 and `IbCtx` /
  `IbLoopInv` construction. It is NOT provable as stated, for three reasons (see the report):
  (a) `IbCore.state_at : IbStateAt` requires `Sem.readVal` to succeed for `state->length`,
  `offset`, `extra`, `lencode`, `distcode`, `lenbits`, `distbits`, `ncode`, `nlen`, `ndist`,
  `have`, `next` (offsets 108..160), which neither the contract nor `InflateBackInv` provides
  (those fields are uninitialised after `inflateBackInit_`; C writes them before reading);
  (b) `IbCtx.hsafe` needs `DisjointSets owned userWrite`, not implied by `ZlibInv` or the
  contract; (c) `IbCtx.hno_win_stream` (`(ibw.winBid, k) ∉ v.streams`) is not implied by
  `ZlibInv`.
-/

namespace Zlib.Proof.Infback

open C99 Zlib.Spec Zlib.Proof Zlib.Proof.LibzSafety

/-- Bundle producer for `inflateBackInit_` / `inflateBack` / `inflateBackEnd`. -/
noncomputable def frozenInfbackSpecs
    (hcopy : ∀ (ctx : IbCtx) strict, LenCopyW ctx strict)
    (hafter : ∀ prog gEnv m0 os0 userWrite userExt,
      IbAfterStateW prog gEnv m0 os0 userWrite userExt) :
    BundleProducer FrozenInfbackSpecs :=
  fun prog gEnv m0 os0 h userExt userWrite hcb =>
    { inflateBackInit__safe := inflateBackInit__safe h
      inflateBack_safe := inflateBack_safe_afterState h hcb
        (fun ctx strict => lenTailW_of_copy (hcopy ctx strict))
        (hafter prog gEnv m0 os0 userWrite userExt)
      inflateBackEnd_safe := inflateBackEnd_safe h }

end Zlib.Proof.Infback
