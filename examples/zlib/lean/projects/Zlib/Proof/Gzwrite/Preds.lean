import Zlib.Proof.Gzwrite.Base

/-! # Locally corrected gzwrite predicates (`Zlib.Proof.GzwritePreds`)

Corrections of frozen predicates found by the audit in `GzwriteBase.lean`, under distinct names, to be
folded into `FrozenSpecs.lean` by the consolidation pass:
* `GzCompPostW` (audit item 13): `FrozenGzCompPost` + `state->in` unchanged when `size > 0` on entry.
* `GzwDeflatePostW` (audit item 1, as revised with the `deflate()` proof): `FrozenDeflatePost` + tuple
  non-increase when `8 ≤ availOut` or `flush ∈ {0,4,5}`, strict decrease when `avail_out` hits `0` from
  `≥ 8`.  (The earlier unguarded version was false: `Z_SYNC_FLUSH`, `pending = 0`, `avail_out = 3`.)

Audit additions (continuing the list in `GzwriteBase.lean`):
17. `DeflateInit2Post` failure branch: only `PreservesOutsideRange … sb soff 112`, so the `z_stream`
   fields (in particular `avail_in`) may change; `gz_init` returns `-1` right after a failed
   `deflateInit2` with `size = 0`, and the `size = 0` write invariant needs `avail_in = 0`: the failure
   post of `gz_init` is not derivable.  Fix: all `z_stream` fields except `state`/`msg` preserved on failure.
18. `gz_comp` termination with the revised `GzwDeflatePostW`: `size ≥ 8` holds (`8 ≤ want`,
   `size = 0 ∨ size = want`), so every `deflate` call right after the `avail_out = state->size` reset and
   every call with `flush ∈ {0,4,5}` is covered.  NOT covered: `flush ∈ {Z_PARTIAL_FLUSH, Z_SYNC_FLUSH,
   Z_FULL_FLUSH}` (reachable via `gzflush`) with `deflate` entered at `0 < avail_out < 8`, i.e. the residue
   of the previous iteration (output produced without filling, `have > 0`, no reset because
   `avail_out ≠ 0`) or of the previous `gz_comp` call.  If such a call drives `avail_out` to `0` the tuple
   is unconstrained, the buffer is reset to `size`, and "big call leaves 0 < avail_out < 8, small call
   fills" can repeat with the tuple growing: no decreasing measure.  Sufficient extra `deflate` fact: for
   `flush ∈ {1,2,3}` and `0 < availOut < 8`, either `availOut' = availOut` (then `have = 0`, loop exits) or
   `Tuple5Le t' t`; the real code satisfies a variant of it because a repeated flush with
   `last_flush = flush`, no input and no pending output returns `Z_BUF_ERROR` without output.
19. libc `write` (`writeSpec`): for `put > 0` either `writ = -1` or `1 ≤ writ ≤ put`; `writ = 0` cannot
   happen, so the direct-mode loop strictly decreases `avail_in`; `put ≤ 2^30`, so `(int)writ` does not wrap.
-/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

/-- Corrected `gz_comp` post: frozen post + `state->in` is not changed when `size > 0` on entry. -/
def GzCompPostW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenGzCompPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ gz sz, args.head? = some (.ptr gz 0) →
    readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz → 0 < sz →
    readField? prog.tags m' (.ptr gz 0) "gz_state" "in" = readField? prog.tags m (.ptr gz 0) "gz_state" "in"

/-- Corrected `deflate` post (the clause agreed with the `deflate()` proof): frozen post + the emit tuple
does not increase when output is produced with `8 ≤ availOut` or `flush ∈ {Z_NO_FLUSH, Z_FINISH, Z_BLOCK}`,
and strictly decreases when `avail_out` is driven to `0` from `8 ≤ availOut`. -/
def GzwDeflatePostW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenDeflatePost prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ sb soff dw (flush : BitVec 32) availIn availIn' availOut availOut',
    args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some availIn →
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some availIn' →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut →
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some availOut' →
    availOut' < availOut →
    ((8 ≤ availOut ∨ flush.toInt = 0 ∨ flush.toInt = 4 ∨ flush.toInt = 5) →
      Tuple5Le (deflateEmitTuple prog.tags m' dw availIn' flush.toInt)
        (deflateEmitTuple prog.tags m dw availIn flush.toInt)) ∧
    (availOut' = 0 → 8 ≤ availOut →
      Tuple5Lt (deflateEmitTuple prog.tags m' dw availIn' flush.toInt)
        (deflateEmitTuple prog.tags m dw availIn flush.toInt))

theorem GzCompPostW.toFrozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (h : GzCompPostW prog gEnv m0 os0 m os args ret m' os') : FrozenGzCompPost prog gEnv m0 os0 m os args ret m' os' :=
  h.1

end Zlib.Proof
