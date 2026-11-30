import Zlib.Proof.Gzread.Rd.Loop.Loop45
import Zlib.Proof.Gzread.Avail.OkInv

/-! # `gz_read` loop, copy arm: the buffered output `[x.next, x.next + x.have)` of a `GZ_READ` state
(`Zlib.Proof.GzreadRdLoop46`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_xnext_facts {tP cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {xh : Nat}
    (hinv : GzStateInvBase tP true cI tags gEnv m gw)
    (hmd : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hh : readNatField? tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some xh) (hx0 : xh ≠ 0) :
    ∃ sz ob oblk xOff, readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz ∧ sz < 2 ^ 31 ∧
      gw.out? = some ob ∧ m.blocks ob = some oblk ∧ 2 * sz ≤ oblk.size ∧
      readField? tags m (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat xOff)) ∧
      xOff + xh ≤ 2 * sz ∧ (∀ j < xh, ∃ u : UInt8, oblk.bytes (xOff + j) = .byte u) := by
  rcases hinv with ⟨_, _, _, _, mode, _, size, want, _, _, _, _, _, _, _, xHave, _,
    f1, _, f3, _, _, _, _, _, _, _, _, f12, _, _, _, _, b4, b5, _, _, _, _, _, _, _, hsz0, hread, _⟩
  rw [hmd] at f1; cases f1
  rw [hh] at f12; cases f12
  rcases Nat.eq_zero_or_pos size with hz | hpos
  · subst hz; exact absurd (hsz0 rfl).2.2.2.1 hx0
  obtain ⟨-, -, outBid, -, -, outBlk, -, houtw, -, -, -, -, -, -, -, hout_m, -, -, hosz, -, -, -, -, -, -, -, hrx⟩ :=
    hread ⟨hpos, rfl⟩
  obtain ⟨_, hxn⟩ := hrx rfl
  rcases hxn with hz | ⟨xOff, hxf, hxle, hbytes⟩
  · exact absurd hz hx0
  exact ⟨size, outBid, outBlk, xOff, f3, by rcases b5 with h | h <;> omega, houtw, hout_m, hosz, hxf, hxle, hbytes⟩

theorem gzrd_xnext_readable {m : Mem} {ob : BlockId} {oblk : Block} {xOff xh sz : Nat}
    (hob : m.blocks ob = some oblk) (hosz : 2 * sz ≤ oblk.size) (hsz : sz < 2 ^ 31) (hxle : xOff + xh ≤ 2 * sz)
    (hbytes : ∀ j < xh, ∃ u : UInt8, oblk.bytes (xOff + j) = .byte u) :
    Readable m (.ptr ob (Int64.ofNat xOff)) xh := by
  have ho : (Int64.ofNat xOff).toInt = (xOff : Int) := gzAv_i64_ofNat_toInt (by omega)
  refine ⟨ob, _, oblk, rfl, hob, ?_, fun i hi => ?_⟩
  · simp only [Mem.inBounds, Bool.and_eq_true, decide_eq_true_eq, ho]; omega
  · rw [ho]; simpa using hbytes i hi

end Zlib.Proof.GzreadRd
