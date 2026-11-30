import Zlib.Proof.Deflate.Main.Trl.Local

/-!
# `deflate()` trailer — the measure drop (`Zlib.Proof.DeflateMainTrlMeas`)

After the trailer is written, `status = FINISH_STATE` and `wrap` turns negative: the phase rank drops from 2 to 1
while the first two emit-tuple components are unchanged.
-/

namespace Zlib.Proof.DeflateMainTrl

set_option linter.unusedSimpArgs false

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

/-- Strict lexicographic `<` on the first three components. -/
def dmtLex3Lt (a b : Nat × Nat × Nat × Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2.1 < b.2.2.1)))

theorem dmt_lex3_step {a b c : Nat × Nat × Nat × Nat × Nat} (e1 : a.1 = b.1) (e2 : a.2.1 = b.2.1)
    (e3 : a.2.2.1 < b.2.2.1) (h : dmLex3Le b c) : dmtLex3Lt a c := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  obtain ⟨c1, c2, c3, c4, c5⟩ := c
  simp only [dmLex3Le, dmtLex3Lt] at *
  omega

theorem dmt_lex3_of_t5 {a b : Nat × Nat × Nat × Nat × Nat} (h : Tuple5Lt a b) : dmLex3Le a b := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  simp only [dmLex3Le, Tuple5Lt] at *
  omega

theorem dmt_lex3_of_t5le {a b : Nat × Nat × Nat × Nat × Nat} (h : Tuple5Le a b) : dmLex3Le a b := by
  rcases h with rfl | h
  · exact Or.inr ⟨rfl, Or.inr ⟨rfl, Nat.le_refl _⟩⟩
  · exact dmt_lex3_of_t5 h

theorem dmt_meas_lexL {tags : TypeEnv} {m m' : Mem} {dw : DeflateWitness} {a a' : Nat} {f lf : Int}
    (h : dmtLex3Lt (deflateEmitTuple tags m' dw a' f) (deflateEmitTuple tags m dw a f)) :
    Tuple5Lt (deflateFlushMeasure tags m' dw a' f) (deflateFlushMeasureL tags m dw a f lf) := by
  unfold deflateFlushMeasure deflateFlushMeasureL
  simp only [dmtLex3Lt] at h
  simp only [Tuple5Lt]
  omega

theorem dmt_lex_of_measL {tags : TypeEnv} {m m' : Mem} {dw : DeflateWitness} {a a' : Nat} {f lf : Int}
    (h : Tuple5Lt (deflateFlushMeasure tags m' dw a' f) (deflateFlushMeasureL tags m dw a f lf)) :
    dmLex3Le (deflateEmitTuple tags m' dw a' f) (deflateEmitTuple tags m dw a f) := by
  unfold deflateFlushMeasure deflateFlushMeasureL at h
  simp only [Tuple5Lt] at h
  simp only [dmLex3Le]
  omega

theorem dmt_t5_of_lex3 {a b : Nat × Nat × Nat × Nat × Nat} (h : dmtLex3Lt a b) : Tuple5Lt a b := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  simp only [dmtLex3Lt, Tuple5Lt] at *
  omega

theorem dmt_meas_lex {tags : TypeEnv} {m m' : Mem} {dw : DeflateWitness} {a a' : Nat} {f : Int}
    (h : dmtLex3Lt (deflateEmitTuple tags m' dw a' f) (deflateEmitTuple tags m dw a f)) :
    Tuple5Lt (deflateFlushMeasure tags m' dw a' f) (deflateFlushMeasure tags m dw a f) := by
  unfold deflateFlushMeasure
  simp only [dmtLex3Lt] at h
  simp only [Tuple5Lt]
  omega

theorem dmt_lex_of_meas {tags : TypeEnv} {m m' : Mem} {dw : DeflateWitness} {a a' : Nat} {f : Int}
    (h : Tuple5Lt (deflateFlushMeasure tags m' dw a' f) (deflateFlushMeasure tags m dw a f)) :
    dmLex3Le (deflateEmitTuple tags m' dw a' f) (deflateEmitTuple tags m dw a f) := by
  unfold deflateFlushMeasure at h
  simp only [Tuple5Lt] at h
  simp only [dmLex3Le]
  omega

theorem dmt_emit_drop {tags : TypeEnv} {mm m9 : Mem} {dw : DeflateWitness} {a : Nat} {f w : Int}
    (hT : ∀ fld, fld ∈ (["lookahead", "match_available", "level", "strstart", "block_start", "sym_next",
        "status"] : List String) →
      readField? tags m9 (.ptr dw.stBid 0) "internal_state" fld = readField? tags mm (.ptr dw.stBid 0) "internal_state" fld)
    (hwm : readIntField? tags mm (.ptr dw.stBid 0) "internal_state" "wrap" = some w) (hw : 0 < w)
    (hw9 : readIntField? tags m9 (.ptr dw.stBid 0) "internal_state" "wrap" = some (-w))
    (hs : readIntField? tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 666) :
    (deflateEmitTuple tags m9 dw a f).1 = (deflateEmitTuple tags mm dw a f).1 ∧
    (deflateEmitTuple tags m9 dw a f).2.1 = (deflateEmitTuple tags mm dw a f).2.1 ∧
    (deflateEmitTuple tags m9 dw a f).2.2.1 < (deflateEmitTuple tags mm dw a f).2.2.1 := by
  have rN : ∀ fld, fld ∈ (["lookahead", "match_available", "level", "strstart", "block_start", "sym_next",
      "status"] : List String) → readNatField? tags m9 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags mm (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld h => by unfold readNatField?; rw [hT fld h]
  have rI : ∀ fld, fld ∈ (["lookahead", "match_available", "level", "strstart", "block_start", "sym_next",
      "status"] : List String) → readIntField? tags m9 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags mm (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld h => by unfold readIntField?; rw [hT fld h]
  unfold deflateEmitTuple
  simp only [rN "lookahead" (by simp), rN "match_available" (by simp), rI "level" (by simp),
    rN "strstart" (by simp), rI "block_start" (by simp), rN "sym_next" (by simp), rI "status" (by simp),
    hs, hwm, hw9, Option.getD_some]
  have h1 : ¬ w < 0 := by omega
  refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl | simp [deflatePhaseRank, h1, hw]

/-- The output accounting from a strict drop of the emit tuple's first three components. -/
theorem dmt_acct_lt {prog : Prog} {m3 mm : Mem} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits}
    {dw : DeflateWitness} {aIm : Nat}
    (haim : readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" = some aIm)
    (h : ∀ aI, readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
      dmtLex3Lt (deflateEmitTuple prog.tags mm dw aIm flush.toInt)
        (deflateEmitTuple prog.tags m3 dw aI flush.toInt)) :
    DMAcctAt prog m3 mm sb soff flush dw := by
  intro aI3 aIm' aO3 aOm p3 h1 h2 _ _ _ hg
  have e : aIm' = aIm := by rw [haim] at h2; exact (Option.some.inj h2).symm
  subst e
  right
  have := h aI3 h1 hg
  simp only [dmtLex3Lt] at this
  simp only [Tuple5Lt]
  omega

end Zlib.Proof.DeflateMainTrl
