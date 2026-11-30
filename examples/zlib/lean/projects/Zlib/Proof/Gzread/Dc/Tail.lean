import Zlib.Proof.Gzread.Dc.Tail3
import Zlib.Proof.Gzread.Dc.Iter

/-! # `gz_decomp`: the tail after the loop, composed (`Zlib.Proof.GzreadDcTail`)

`GzdTailObl` is the state-level obligation at loop exit (break or condition false): the reads needed by
`x.have = had - avail_out; x.next = next_out - x.have;` and, after those two stores (byte ranges `0..4`
and `8..16` of the handle), the three return paths against `X.K.onReturn` (= `FrozenGzDecompPostCoh`
for the function entry). -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

def GzdTailObl (X : GzdCtx) (ret : Val) (m : Mem) (os : OSState) : Prop :=
  ∃ (r : BitVec 32) (ao : Nat) (fvals : FieldVals) (ob : BlockId) (o2 : Int64), ret = .int .i32 r ∧
    readField? X.prog.tags m (.ptr X.gz gzdZ) "z_stream_s" "avail_out" = some (.int .u32 (BitVec.ofNat 32 ao)) ∧
    ao ≤ X.had ∧ X.had < 2 ^ 32 ∧ StructAt X.prog.tags m X.gz 0 gzFileSchema true fvals ∧
    ∀ m2, StructAt X.prog.tags m2 X.gz 0 gzFileSchema true
        (fvals.set "have" (.int .u32 (BitVec.ofNat 32 (X.had - ao)))) → MemMutRange m m2 X.gz 0 4 →
      readField? X.prog.tags m2 (.ptr X.gz gzdZ) "z_stream_s" "next_out" = some (.ptr ob o2) ∧
      ∃ blk, m2.blocks ob = some blk ∧ 0 ≤ o2.toInt - ((X.had - ao : Nat) : Int) ∧
        o2.toInt - ((X.had - ao : Nat) : Int) ≤ blk.size ∧
      ∀ m3, StructAt X.prog.tags m3 X.gz 0 gzFileSchema true
          ((fvals.set "have" (.int .u32 (BitVec.ofNat 32 (X.had - ao)))).set "next"
            (.ptr ob (Int64.ofInt (o2.toInt - ((X.had - ao : Nat) : Int))))) → MemMutRange m2 m3 X.gz 8 16 →
        ∃ vals, StructAt X.prog.tags m3 X.gz 0 gzStateSchema true vals ∧
          (r.toInt = 1 → ∀ m4, StructAt X.prog.tags m4 X.gz 0 gzStateSchema true
              (vals.set "junk" (.int .i32 (BitVec.ofInt 32 0))) → MemMutRange m3 m4 X.gz 68 72 →
            ∀ m5, StructAt X.prog.tags m5 X.gz 0 gzStateSchema true
              ((vals.set "junk" (.int .i32 (BitVec.ofInt 32 0))).set "how" (.int .i32 (BitVec.ofInt 32 0))) →
              MemMutRange m4 m5 X.gz 72 76 → X.K.onReturn (.int .i32 (BitVec.ofInt 32 0)) m5 os) ∧
          (r.toInt ≠ 1 → r.toInt ≠ 0 → X.K.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m3 os) ∧
          (r.toInt = 0 → X.K.onReturn (.int .i32 (BitVec.ofInt 32 0)) m3 os)

theorem gzd_tail_of {m0 : Mem} {os0 : OSState} (X : GzdCtx) (h : InitLibzAllProps X.prog X.gEnv m0 os0)
    {ret : Val} {m : Mem} {os : OSState} (H : GzdTailObl X ret m os) : GzdTail X (X.st ret m os) := by
  obtain ⟨r, ao, fvals, ob, o2, rfl, hao, hle, hhad, hfs, H2⟩ := H
  unfold GzdTail
  refine gzd_tailHave h hao hle hhad hfs (fun m2 hfs2 hmm2 => ?_)
  obtain ⟨hno, blk, hblk, hlo, hhi, H3⟩ := H2 m2 hfs2 hmm2
  refine gzd_tailNext h hno hfs2 (FieldVals.set_self _ _ _) (by omega) hblk hlo hhi (fun m3 hfs3 hmm3 => ?_)
  obtain ⟨vals, hsat, HE, HM, HZ⟩ := H3 m3 hfs3 hmm3
  exact gzd_tailRet h hsat HE HM HZ

end Zlib.Proof.GzreadDc
