import Zlib.Proof.Gzread.Fetch.Copy1
import Zlib.Proof.Gzread.Look.CopyPre

/-! # `gz_fetch`, `COPY` arm: invariant facts (`Zlib.Proof.GzreadFetchCopyAux`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Read-mode state with buffers (`how ≠ LOOK`): `size`, `out` and the `COPY` clause `avail_in = 0`. -/
theorem gzr_copy_state_facts {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {hw : Int}
    (h : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmd : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hh : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "how" = some hw) (hw0 : hw ≠ 0) :
    ∃ sz ob obk, readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz ∧ 0 < sz ∧ sz < 2 ^ 31 ∧
      gw.out? = some ob ∧ readField? tags m (.ptr gw.gzBid 0) "gz_state" "out" = some (.ptr ob 0) ∧
      m.blocks ob = some obk ∧ obk.kind = .heap ∧ obk.perm = .rw ∧ 2 * sz ≤ obk.size ∧
      (hw = 1 → readNatField? tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0) ∧
      readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "want" = some sz := by
  rcases h with ⟨_, _, _, _, mode, _, size, want, _, _, _, _, _, _, _, _, _,
    f1, _, f3, f4, _, _, _, _, _, _, _, _, _, _, _, b3, b4, b5, _, _, _, _, _, hmr, _, _, hread, _⟩
  rw [hmd] at f1; cases f1
  obtain ⟨_, how, _, _, _, hh', _, _, _, _, j0, _, jhow, _⟩ := hmr rfl
  rw [hh] at hh'; cases hh'
  have hpos : 0 < size := by
    rcases Nat.eq_zero_or_pos size with h0 | h0
    · exact absurd (j0 h0) hw0
    · exact h0
  have hsw : size = want := by rcases b5 with h0 | h0; omega; exact h0
  subst hsw
  obtain ⟨_, _, outBid, _, _, outBlk, _, hout, _, _, _, _, _, _, _, hob, hok, hop, hosz, _, houf, _⟩ :=
    hread ⟨hpos, rfl⟩
  exact ⟨size, outBid, outBlk, f3, hpos, b4, hout, houf, hob, hok, hop, hosz, jhow, f4⟩

theorem gzr_typedCell_have {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {gz : BlockId} {v : Val} (hrw : HeapRwBlock m gz 248 8)
    (hpath : readField? prog.tags m (.ptr gz 0) "gz_state" "path" = some v) :
    TypedCell prog.tags m (.ptr gz 0) (.int .u32) := by
  obtain ⟨blk, hb, _, hp, hs, _⟩ := hrw
  have ha8 := isAligned_8_of_readField?_gz_path h hb hpath
  refine ⟨gz, 0, blk, rfl, hb, hp, ?_, ?_⟩
  · rw [inBounds_iff]; simp
    have : IntKind.u32.bytes = 4 := rfl
    omega
  · simp only [Mem.isAligned, Bool.and_eq_true, decide_eq_true_eq] at ha8 ⊢
    simp only [alignofTy_int] at ⊢
    refine ⟨⟨ha8.1.1, by decide⟩, ?_⟩
    have := ha8.2
    simp only [beq_iff_eq] at this ⊢
    show _ % 4 = 0
    omega

end Zlib.Proof.Gzread
