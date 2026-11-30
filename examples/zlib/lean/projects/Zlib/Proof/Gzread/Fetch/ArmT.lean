import Zlib.Proof.Gzread.Fetch.Body

/-! # `gz_fetch`: the `switch` targets of the three arms (`Zlib.Proof.GzreadFetchArmT`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore

def gzrFetchCaseList (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : List AnnStmt :=
  match gzrFetchSwitchBody inv meas with
  | .block l => l
  | _ => []

theorem gzr_fetchSwitchBody_eq (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) :
    gzrFetchSwitchBody inv meas = .block (gzrFetchCaseList inv meas) := rfl

theorem gzr_fetchTgt0 (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) :
    AnnStmt.findSwitchAnnTarget 0 (gzrFetchSwitchBody inv meas) =
      some (.block (.nop :: (gzrFetchCaseList inv meas).drop 1)) := rfl

theorem gzr_fetchTgt1 (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) :
    AnnStmt.findSwitchAnnTarget 1 (gzrFetchSwitchBody inv meas) =
      some (.block (.nop :: (gzrFetchCaseList inv meas).drop 5)) := rfl

theorem gzr_fetchTgt2 (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) :
    AnnStmt.findSwitchAnnTarget 2 (gzrFetchSwitchBody inv meas) =
      some (.block (.nop :: (gzrFetchCaseList inv meas).drop 10)) := rfl

theorem gzr_how_range_of_inv {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {hw : Int}
    (h : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmd : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hh : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "how" = some hw) : hw = 0 ∨ hw = 1 ∨ hw = 2 := by
  rcases h with ⟨_, _, _, _, _, _, size, _, _, _, _, _, _, _, _, _, _, r1, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, H, _⟩
  rw [hmd] at r1; cases r1
  obtain ⟨_, how, _, _, _, hh', _, _, _, _, j0, j1, _⟩ := H rfl
  rw [hh] at hh'; cases hh'
  rcases Nat.eq_zero_or_pos size with h0 | h0
  · exact Or.inl (j0 h0)
  · exact j1 h0

end Zlib.Proof.Gzread
