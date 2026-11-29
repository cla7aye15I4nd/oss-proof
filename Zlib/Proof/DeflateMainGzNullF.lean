import Zlib.Proof.DeflateMainGzNullBP

/-!
# `deflate()` GZIP_STATE NULL branch — `DMGzNullFin` proved (`Zlib.Proof.DeflateMainGzNullF`)

The header is `NULL`, so the progress clauses are owed: the phase rank drops from GZIP_STATE (8) to BUSY_STATE (3)
with the first two emit-tuple components unchanged.
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

theorem dmg_emit_drop57 {tags : TypeEnv} {mm m9 : Mem} {dw : DeflateWitness} {a : Nat} {f : Int}
    (hT : ∀ fld, fld ∈ (["lookahead", "match_available", "level", "strstart", "block_start", "sym_next",
        "wrap"] : List String) →
      readField? tags m9 (.ptr dw.stBid 0) "internal_state" fld = readField? tags mm (.ptr dw.stBid 0) "internal_state" fld)
    (hs : readIntField? tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 57)
    (hs9 : readIntField? tags m9 (.ptr dw.stBid 0) "internal_state" "status" = some 113) :
    (deflateEmitTuple tags m9 dw a f).1 = (deflateEmitTuple tags mm dw a f).1 ∧
    (deflateEmitTuple tags m9 dw a f).2.1 = (deflateEmitTuple tags mm dw a f).2.1 ∧
    (deflateEmitTuple tags m9 dw a f).2.2.1 < (deflateEmitTuple tags mm dw a f).2.2.1 := by
  have rN : ∀ fld, fld ∈ (["lookahead", "match_available", "level", "strstart", "block_start", "sym_next",
      "wrap"] : List String) → readNatField? tags m9 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags mm (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld h => by unfold readNatField?; rw [hT fld h]
  have rI : ∀ fld, fld ∈ (["lookahead", "match_available", "level", "strstart", "block_start", "sym_next",
      "wrap"] : List String) → readIntField? tags m9 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags mm (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld h => by unfold readIntField?; rw [hT fld h]
  unfold deflateEmitTuple
  simp only [rN "lookahead" (by simp), rN "match_available" (by simp), rI "level" (by simp),
    rN "strstart" (by simp), rI "block_start" (by simp), rN "sym_next" (by simp), rI "wrap" (by simp),
    hs, hs9, Option.getD_some]
  refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl | simp [deflatePhaseRank]

end Zlib.Proof.DeflateMainGz
