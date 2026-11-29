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

/-- The guard fact requested from `deflate`: a call that does not return `Z_STREAM_ERROR` and leaves output space
leaves `last_flush ≠ -1`.  (Checked against `deflate.c`: `last_flush = -1` is set only on returns taken with
`avail_out == 0` after `flush_pending` (or `pending != 0` after it, which implies `avail_out == 0`); every other
return after `s->last_flush = flush` leaves `flush ∈ [0, 5]`.  The two `Z_STREAM_ERROR` returns before that
assignment leave the previous value, possibly `-1`, with `avail_out ≠ 0`, hence the `r ≠ -2` premise; the
`Z_BUF_ERROR` return before it has `avail_out == 0`.) -/
def GzwDeflateLastFlushOut (prog : Prog) (gEnv : Env) (args : List Val) (ret : Val) (m' : Mem) : Prop :=
  ∀ sb soff dw (flush : BitVec 32) availOut',
    args = [.ptr sb soff, .int .i32 flush] → ret ≠ .int .i32 (BitVec.ofInt 32 (-2)) →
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
    GzwDeflateProgressG prog gEnv m args m' ∧ GzwDeflateLastFlushOut prog gEnv args rv m'

/-! ## Lexicographic measures through the `Nat` loop rule

The loop rule (`vcStmtGen_doWhileLoop_mk`, with `LoopAnn.meas : SymState → Nat`) takes a `Nat` measure. A
5-tuple measure decreasing in `Tuple5Lt` is accepted through the base-`2^66` encoding below, provided every
component stays below `2^66` (each component of `deflateEmitTuple` / `deflateFlushMeasure` is a sum of at most
four field values of width `≤ 64` plus a constant, so this bound holds for every memory). -/

def gzwEnc5 (t : Nat × Nat × Nat × Nat × Nat) : Nat :=
  (((t.1 * 2 ^ 66 + t.2.1) * 2 ^ 66 + t.2.2.1) * 2 ^ 66 + t.2.2.2.1) * 2 ^ 66 + t.2.2.2.2

def gzwBounded5 (t : Nat × Nat × Nat × Nat × Nat) : Prop :=
  t.2.1 < 2 ^ 66 ∧ t.2.2.1 < 2 ^ 66 ∧ t.2.2.2.1 < 2 ^ 66 ∧ t.2.2.2.2 < 2 ^ 66

private theorem gzw_lex_step {a b x y B : Nat} (h : a < b ∨ (a = b ∧ x < y)) (hx : x < B) :
    a * B + x < b * B + y := by
  rcases h with h | ⟨rfl, h⟩
  · have : (a + 1) * B ≤ b * B := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  · omega

theorem gzwEnc5_lt {a b : Nat × Nat × Nat × Nat × Nat} (ha : gzwBounded5 a) (hb : gzwBounded5 b)
    (h : Tuple5Lt a b) : gzwEnc5 a < gzwEnc5 b := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  obtain ⟨ha2, ha3, ha4, ha5⟩ := ha
  obtain ⟨hb2, hb3, hb4, hb5⟩ := hb
  simp only [gzwEnc5, Tuple5Lt] at *
  have l1 : a1 < b1 ∨ (a1 = b1 ∧ (a2 < b2 ∨ (a2 = b2 ∧ (a3 < b3 ∨ (a3 = b3 ∧ (a4 < b4 ∨ (a4 = b4 ∧ a5 < b5))))))) := h
  have s1 : a1 * 2 ^ 66 + a2 < b1 * 2 ^ 66 + b2 ∨ (a1 * 2 ^ 66 + a2 = b1 * 2 ^ 66 + b2 ∧
      (a3 < b3 ∨ (a3 = b3 ∧ (a4 < b4 ∨ (a4 = b4 ∧ a5 < b5))))) := by
    rcases l1 with h1 | ⟨rfl, h2 | ⟨rfl, h3⟩⟩
    · exact Or.inl (gzw_lex_step (Or.inl h1) ha2)
    · exact Or.inl (gzw_lex_step (Or.inr ⟨rfl, h2⟩) ha2)
    · exact Or.inr ⟨rfl, h3⟩
  have s2 : (a1 * 2 ^ 66 + a2) * 2 ^ 66 + a3 < (b1 * 2 ^ 66 + b2) * 2 ^ 66 + b3 ∨
      ((a1 * 2 ^ 66 + a2) * 2 ^ 66 + a3 = (b1 * 2 ^ 66 + b2) * 2 ^ 66 + b3 ∧ (a4 < b4 ∨ (a4 = b4 ∧ a5 < b5))) := by
    rcases s1 with h1 | ⟨e, h3 | ⟨rfl, h4⟩⟩
    · exact Or.inl (gzw_lex_step (Or.inl h1) ha3)
    · exact Or.inl (gzw_lex_step (Or.inr ⟨e, h3⟩) ha3)
    · exact Or.inr ⟨by rw [e], h4⟩
  have s3 : ((a1 * 2 ^ 66 + a2) * 2 ^ 66 + a3) * 2 ^ 66 + a4 < ((b1 * 2 ^ 66 + b2) * 2 ^ 66 + b3) * 2 ^ 66 + b4 ∨
      (((a1 * 2 ^ 66 + a2) * 2 ^ 66 + a3) * 2 ^ 66 + a4 = ((b1 * 2 ^ 66 + b2) * 2 ^ 66 + b3) * 2 ^ 66 + b4 ∧ a5 < b5) := by
    rcases s2 with h1 | ⟨e, h4 | ⟨rfl, h5⟩⟩
    · exact Or.inl (gzw_lex_step (Or.inl h1) ha4)
    · exact Or.inl (gzw_lex_step (Or.inr ⟨e, h4⟩) ha4)
    · exact Or.inr ⟨by rw [e], h5⟩
  exact gzw_lex_step s3 ha5

/-- Lexicographic form of the `gz_comp` termination hypothesis. -/
def GzCompTermHypLex (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop) : Prop :=
  ∃ ν : BlockId → BitVec 32 → Mem → OSState → Nat × Nat × Nat × Nat × Nat,
    (∀ gz f m os, gzwBounded5 (ν gz f m os)) ∧
    ∀ gz flush mm osm m os m' os' (hv : BitVec 32),
      LI gz flush mm osm m os → GzCompIterFacts prog gEnv m0 os0 gz flush m os m' os' hv → hv ≠ 0 →
      Tuple5Lt (ν gz flush m' os') (ν gz flush m os)

theorem gzCompTermHyp_of_lex {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop}
    (H : GzCompTermHypLex prog gEnv m0 os0 LI) : GzCompTermHyp prog gEnv m0 os0 LI := by
  obtain ⟨ν, hb, hd⟩ := H
  exact ⟨fun gz f m os => gzwEnc5 (ν gz f m os), fun gz flush mm osm m os m' os' hv hli hif hne =>
    gzwEnc5_lt (hb _ _ _ _) (hb _ _ _ _) (hd gz flush mm osm m os m' os' hv hli hif hne)⟩

end Zlib.Proof
