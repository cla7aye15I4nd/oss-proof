import Zlib.Proof.Gzread.Rd.Loop.Loop22

/-! # `gz_read` loop: measure facts (phase, decrease over a `gz_fetch` back edge) (`Zlib.Proof.GzreadRdLoop23`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrdReadMeas_eq (prog : Prog) (gz : BlockId) (buf : Val) (len : BitVec 64) (got err : Val) (stk : Env)
    (m : Mem) (os : OSState) :
    gzrdReadMeas prog { regs := gzrdReadRegs gz buf len got err, stack := stk, mem := m, os := os } =
      gzrdReadMeasN (os.readBudget.getD 0) len.toNat (gzrdReadPhase prog.tags m gz) := rfl

theorem gzrdReadPhase_le (tags : TypeEnv) (m : Mem) (gz : BlockId) : gzrdReadPhase tags m gz ≤ 2 := by
  unfold gzrdReadPhase; split
  · omega
  · split <;> omega

theorem gzrdReadPhase_zero {tags : TypeEnv} {m : Mem} {gz : BlockId}
    (h : readNatField? tags m (.ptr gz 0) "gzFile_s" "have" ≠ some 0 ∨
      (readIntField? tags m (.ptr gz 0) "gz_state" "eof" ≠ some 0 ∧
        readNatField? tags m (.ptr gz 136) "z_stream_s" "avail_in" = some 0)) : gzrdReadPhase tags m gz = 0 := by
  unfold gzrdReadPhase; split
  · rfl
  · rename_i hc; exact absurd h hc

theorem gzrdReadPhase_pos {tags : TypeEnv} {m : Mem} {gz : BlockId} (h : GzrdNoData tags m gz) :
    1 ≤ gzrdReadPhase tags m gz := by
  unfold gzrdReadPhase
  split
  · rename_i hc; exact absurd hc (fun hc => hc.elim (fun h1 => h1 h.1) h.2)
  · split <;> omega

theorem gzrdReadPhase_congr {tags : TypeEnv} {m m' : Mem} {gz : BlockId} (he : m'.blocks gz = m.blocks gz) :
    gzrdReadPhase tags m' gz = gzrdReadPhase tags m gz := by
  unfold gzrdReadPhase
  rw [readNatField?_congr_block tags he, readIntField?_congr_block tags he, readNatField?_congr_block tags he,
    readIntField?_congr_block tags he]

theorem gzrdReadMeasN_lt {rb rb' L p p' : Nat} (hp : p' ≤ 2) (hle : rb' ≤ rb)
    (hc : (p' = 0 ∧ 1 ≤ p) ∨ rb' < rb) : gzrdReadMeasN rb' L p' < gzrdReadMeasN rb L p := by
  unfold gzrdReadMeasN
  rcases hc with ⟨h0, h1⟩ | hlt
  · have := Nat.mul_le_mul_right (2 ^ 70) hle; omega
  · have := Nat.mul_le_mul_right (2 ^ 70) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this; omega

end Zlib.Proof.GzreadRd
