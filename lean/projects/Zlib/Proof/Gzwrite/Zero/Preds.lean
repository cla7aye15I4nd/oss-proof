import Zlib.Proof.Gzwrite.Preds

/-! # The `gz_comp` post clause `gz_zero` needs (audit item 20) (`Zlib.Proof.GzwriteZeroPreds`)

`gz_zero` subtracts from `state->skip` exactly the bytes `gz_comp(state, Z_NO_FLUSH)` consumed
(`n -= strm->avail_in`), so its loop terminates iff a successful `gz_comp` with `Z_NO_FLUSH` consumes all input.
`GzCompPostZ` adds that clause to `GzCompPostW`.

* Direct mode: guaranteed by `gz_comp` itself (`while (strm->avail_in)` exits only with `avail_in = 0`; the error
  exit returns `-1`).
* `reset` early return (`avail_in == 0 && flush == Z_NO_FLUSH`): `avail_in = 0` holds.
* Compressed mode: the loop exits when a `deflate(strm, Z_NO_FLUSH)` call produced no output (`have = 0`); this
  gives `avail_in = 0` only from the `deflate()` fact "after a call with `Z_NO_FLUSH` that does not return
  `Z_STREAM_ERROR` and leaves `avail_out ≠ 0`, `avail_in = 0`" (zlib's documented contract: `deflate` runs until the
  input is empty or the output is full).  `GzwDeflatePostW` does not state it. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec

def GzCompPostZ (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzCompPostW prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ gz (flush : BitVec 32), args = [.ptr gz 0, .int .i32 flush] → flush = 0 → ret = .int .i32 0 →
    readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some 0

/-- The `deflate()` clause the compressed-mode case of `GzCompPostZ` needs. -/
def GzwDeflateNoFlushDrains (prog : Prog) (_m : Mem) (args : List Val) (ret : Val) (m' : Mem) : Prop :=
  ∀ sb soff, args = [.ptr sb soff, .int .i32 0] → ret ≠ .int .i32 (BitVec.ofInt 32 (-2)) →
    (∃ ao', readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some ao' ∧ ao' ≠ 0) →
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some 0

/-- Coherent `gz_comp` post (used by `gz_zero`): the frozen post plus, for every witness of a pre-state with
allocated buffers (`size > 0`, so no `gz_init` inside the call), a frozen step from that witness (the frozen post's own witnesses are existential, hence not composable), keeping
the `in` buffer. -/
def GzCompPostC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzCompPostW prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ (gw : GzWitness) (flush : BitVec 32), args = [.ptr gw.gzBid 0, .int .i32 flush] →
    GzWriteStepPreCore false prog gEnv m0 os0 m os gw →
    ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → 0 < sz →
    ∃ gw', gw'.gzBid = gw.gzBid ∧ gw'.in? = gw.in? ∧ (∀ ib, gw.in? = some ib → m'.blocks ib = m.blocks ib) ∧
      FrozenGzWriteStepPostCore false prog gEnv m0 os0 m os gw m' os' gw'

theorem GzCompPostZ.toW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (h : GzCompPostZ prog gEnv m0 os0 m os args ret m' os') : GzCompPostW prog gEnv m0 os0 m os args ret m' os' := h.1

end Zlib.Proof
