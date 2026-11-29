import Zlib.Proof.GzwriteCompLI

/-! # `gz_comp` termination: what is needed from `deflate` (`Zlib.Proof.GzwriteCompTermG`)

Statement-only restatement of the deflate agent's progress clause (copied from `DeflateMainSpec`, not imported):
`GzwDeflateProgressG` says that every output-producing `deflate` call strictly decreases
`gzwDeflateFlushMeasure` (lexicographically), provided that a call entered with `last_flush = -1` has
`avail_out ≥ 8`. `GzwDeflateLastFlushOut` is the extra deflate fact the guard needs on the `gz_comp` side:
a call that leaves output space does not leave `last_flush = -1` (in `deflate.c`, `last_flush = -1` is only
set on the `avail_out == 0` returns). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec

/-- Copy of `deflateFlushMeasure`: the emit tuple's first three components, then
`pending + 8·[last_flush ∉ {flush, -1}]`, then `[last_flush = -1]`. -/
def gzwDeflateFlushMeasure (tags : TypeEnv) (m : Mem) (dw : DeflateWitness) (availIn : Nat) (flush : Int) :
    Nat × Nat × Nat × Nat × Nat :=
  let t := deflateEmitTuple tags m dw availIn flush
  let st := Val.ptr dw.stBid 0
  let lf := (readIntField? tags m st "internal_state" "last_flush").getD (-2)
  let pend := (readNatField? tags m st "internal_state" "pending").getD 0
  (t.1, t.2.1, t.2.2.1, pend + (if lf = flush ∨ lf = -1 then 0 else 8), if lf = -1 then 1 else 0)

/-- Copy of `DeflateProgressG`. -/
def GzwDeflateProgressG (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (m' : Mem) : Prop :=
  ∀ sb soff dw flush availIn availIn' availOut availOut',
    args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some availIn →
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some availIn' →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut →
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some availOut' →
    availOut' < availOut →
    (readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some (-1) → 8 ≤ availOut) →
    Tuple5Lt (gzwDeflateFlushMeasure prog.tags m' dw availIn' flush.toInt)
      (gzwDeflateFlushMeasure prog.tags m dw availIn flush.toInt)

/-- The guard fact requested from `deflate`: leaving output space means `last_flush ≠ -1`. -/
def GzwDeflateLastFlushOut (prog : Prog) (gEnv : Env) (args : List Val) (m' : Mem) : Prop :=
  ∀ sb soff dw (flush : BitVec 32) availOut',
    args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw →
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some availOut' →
    availOut' ≠ 0 →
    readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "last_flush" ≠ some (-1)

/-- The restated termination hypothesis of `gz_comp`: the `deflate` spec's post satisfies the progress clause
and the guard fact. (`GzCompTermHypC` asks for a `Nat`-valued measure; `Tuple5Lt` is lexicographic on `Nat⁵`, so
the reduction additionally needs the first four components bounded along one `gz_comp` loop.) -/
def GzCompTermHypG (prog : Prog) (gEnv : Env) (DPost : Mem → OSState → List Val → Val → Mem → OSState → Prop) :
    Prop :=
  ∀ m os args rv m' os', DPost m os args rv m' os' →
    GzwDeflateProgressG prog gEnv m args m' ∧ GzwDeflateLastFlushOut prog gEnv args m'

end Zlib.Proof
