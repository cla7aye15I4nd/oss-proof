import Zlib.Proof.GzreadPubGets10

/-! # `gzgets` loop body: the in-iteration state `GzrpGI` and its link to the loop-head state `GzrpGAtP`
(`Zlib.Proof.GzreadPubGets11`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzwriteApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

/-- The statements of the loop body. -/
def gzrpGBL (LA : LoopAnn) : List AnnStmt :=
  match gzrpGBody LA with
  | .block ss => ss
  | _ => []

/-- The in-iteration state: one read step from the loop-entry state `S0` writing only the buffer `b`, the
handle still a read-step precondition (tight position bound only when `pos < GZ_OFF_MAX`). -/
def GzrpGI (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (S0 : SymState) (gz b : BlockId) (o : Int64)
    (bv : BitVec 32) (j : Nat) (s : SymState) (gw2 : GzWitness) : Prop :=
  S0.regs = gzrpGRegs5 gz b o bv (bv.toInt.toNat - 1) ∧ j < bv.toInt.toNat - 1 ∧ 0 ≤ o.toInt ∧ 2 ≤ bv.toInt ∧
  (∃ gw1, GzReadStepPre prog gEnv m0 os0 S0.mem S0.os gw1 ∧ gw1.gzBid = gz ∧
    FrozenGzReadStepPost prog gEnv m0 os0 S0.mem S0.os gw1 (fun x => x = b) s.mem s.os gw2) ∧
  GzReadStepPre prog gEnv m0 os0 s.mem s.os gw2 ∧ gw2.gzBid = gz ∧
  (∀ rb, S0.os.readBudget = some rb → ∃ rb', s.os.readBudget = some rb' ∧ rb' ≤ rb) ∧
  (S0.os.readBudget.isSome = true → s.os.readBudget.isSome = true) ∧
  (∃ blk, s.mem.blocks b = some blk ∧ blk.perm = .rw ∧ o.toInt.toNat + bv.toInt.toNat ≤ blk.size) ∧
  ¬ (b ∈ gw2.ownedList ∨ b = s.os.errnoBlk ∨ s.os.strerrorBlk = some b) ∧
  readIntField? prog.tags s.mem (.ptr gz 0) "gz_state" "skip" = some 0 ∧ s.stack = [] ∧
  (∀ x, readIntField? prog.tags s.mem (.ptr gz 0) "gzFile_s" "pos" = some x → x ≤ 2 ^ 63 - 1) ∧
  (∀ x, readIntField? prog.tags s.mem (.ptr gz 0) "gzFile_s" "pos" = some x → x < 2 ^ 63 - 1 →
    GzStateInv prog.tags gEnv s.mem gw2)

/-- Position and `have` bounds of a handle. -/
theorem gzrp_pos_bounds {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    {x : Int} {hv : Nat} (hinv : GzStateInvBase tP cX cI tags gEnv m gw)
    (hp : readIntField? tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some x)
    (hh : readNatField? tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some hv) :
    0 ≤ x + (hv : Int) ∧ (tP = true → x + (hv : Int) ≤ 2 ^ 63 - 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, xHave, xPos, _, _, _, _, _, _, _, _, _, _, _, f12, f13,
    _, _, _, _, _, _, _, b8, b9, _⟩ := hinv
  rw [hp] at f13; cases f13
  rw [hh] at f12; cases f12
  refine ⟨b8, fun ht => ?_⟩
  subst ht; exact b9

theorem gzrp_have_exists {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw) :
    ∃ hv, readNatField? tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some hv := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, xHave, _, _, _, _, _, _, _, _, _, _, _, _, f12, _⟩ := hinv
  exact ⟨xHave, f12⟩

/-- The buffer block stays apart from the handle, `errno` and `strerror` over a read step. -/
theorem gzrp_keep_apart {cX : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m1 m3 : Mem} {os1 os3 : OSState} {gw1 gw3 : GzWitness} {X : BlockSet} {bb : BlockId}
    (F : FrozenGzReadStepPostCore cX prog gEnv m0 os0 m1 os1 gw1 X m3 os3 gw3)
    (hd : ¬ (bb ∈ gw1.ownedList ∨ bb = os1.errnoBlk ∨ os1.strerrorBlk = some bb))
    (hbS : (m1.blocks bb).isSome = true) :
    ¬ (bb ∈ gw3.ownedList ∨ bb = os3.errnoBlk ∨ os3.strerrorBlk = some bb) := by
  intro hc
  rcases hc with h | h | h
  · by_cases h1 : bb ∈ gw1.ownedList
    · exact hd (Or.inl h1)
    · have := F.1.2.2.2.2.2.2.2.1 bb h h1; rw [Option.isNone_iff_eq_none] at this; rw [this] at hbS; cases hbS
  · exact hd (Or.inr (Or.inl (h.trans F.1.2.1)))
  · rcases F.1.2.2.2.2.2.2.2.2.2.1 bb h with h1 | h1
    · exact hd (Or.inr (Or.inr h1))
    · rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hbS; cases hbS

/-- A loop-head state with bytes left is an in-iteration state. -/
theorem gzrp_GI_of_at {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {b : BlockId}
    {o : Int64} {bv : BitVec 32} {s : SymState} {j : Nat} {eolV nV : Val}
    (hgw : GzStateInv prog.tags gEnv m gw) (St : GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1)
    (hbf : GzrpGetsBuf m os gw b o bv)
    (hA : GzrpGAtP prog gEnv m0 os0 (gzrpGS0 gw.gzBid b o bv m1 os1) s gw.gzBid b o bv j eolV nV)
    (hj : j < bv.toInt.toNat - 1) :
    ∃ gw2, GzrpGI prog gEnv m0 os0 (gzrpGS0 gw.gzBid b o bv m1 os1) gw.gzBid b o bv j s gw2 := by
  obtain ⟨hr0, _, _, ho0, h2, gw1', gw2, S1', hg1', F, hinv2, hb1, hb2, hbk, hsk, hstk⟩ := hA
  have e : gw1' = gw1 := GzStateInvBase.gzr_witness_unique S1'.2.1 St.2.2.1 (hg1'.trans St.2.2.2.1.symm) S1'.2.2.1
  subst e
  have hg2 : gw2.gzBid = gw.gzBid := F.1.2.2.1.trans hg1'
  obtain ⟨_, hW, hdE, hdO⟩ := hbf
  obtain ⟨b', o', bm, he, hbm, _, _⟩ := hW
  injection he with e1 _
  subst e1
  have hown : ∀ x ∈ gw.ownedList, (m.blocks x).isSome = true := fun x hx => by
    obtain ⟨blk, h1, _⟩ := hgw.owned_heap x hx; rw [h1]; rfl
  obtain ⟨_, F0, _, _, _, _⟩ := St
  have FT := gzrd_frozenStep_trans hown F0 F
  have hap := gzrp_keep_apart FT (fun hc => by
    rcases hc with h | h | h
    · exact hdO b rfl h
    · exact hdE b rfl (Or.inl h)
    · exact hdE b rfl (Or.inr h)) (by rw [hbm]; rfl)
  refine ⟨gw2, hr0, hj, ho0, h2, ⟨gw1', S1', hg1', F⟩, gzrd_stepPre_of_post F.1, hg2, hb1, hb2, hbk, hap, hsk, hstk,
    fun x hx => ?_, fun _ _ _ => hinv2⟩
  rw [← hg2] at hx
  obtain ⟨hv, hh⟩ := gzrp_have_exists hinv2
  have := (gzrp_pos_bounds hinv2 hx hh).2 rfl
  omega

/-- A read step without extra blocks that keeps `pos` and `skip` keeps the in-iteration state. -/
theorem gzrp_GI_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {S0 : SymState}
    {gz b : BlockId} {o : Int64} {bv : BitVec 32} {j : Nat} {s : SymState} {gw2 : GzWitness}
    {m3 : Mem} {os3 : OSState} {gw3 : GzWitness} (stk : Env) (r3 : RegEnv)
    (G : GzrpGI prog gEnv m0 os0 S0 gz b o bv j s gw2)
    (F : FrozenGzReadStepPost prog gEnv m0 os0 s.mem s.os gw2 (fun _ => False) m3 os3 gw3)
    (hb1 : ∀ rb, s.os.readBudget = some rb → ∃ rb', os3.readBudget = some rb' ∧ rb' ≤ rb)
    (hb2 : s.os.readBudget.isSome = true → os3.readBudget.isSome = true)
    (hpos : readIntField? prog.tags m3 (.ptr gz 0) "gzFile_s" "pos" =
      readIntField? prog.tags s.mem (.ptr gz 0) "gzFile_s" "pos")
    (hskp : readIntField? prog.tags m3 (.ptr gz 0) "gz_state" "skip" =
      readIntField? prog.tags s.mem (.ptr gz 0) "gz_state" "skip")
    (htight : ∀ x, readIntField? prog.tags s.mem (.ptr gz 0) "gzFile_s" "pos" = some x → x < 2 ^ 63 - 1 →
      GzStateInv prog.tags gEnv m3 gw3)
    (hstk : stk = []) :
    GzrpGI prog gEnv m0 os0 S0 gz b o bv j { regs := r3, stack := stk, mem := m3, os := os3 } gw3 := by
  obtain ⟨hr0, hj, ho0, h2, ⟨gw1, S1, hg1, F1⟩, S2, hg2, c1, c2, ⟨blk, hbk, hrw, hsz⟩, hap, hsk, _, hpb, _⟩ := G
  have hown : ∀ x ∈ gw1.ownedList, (S0.mem.blocks x).isSome = true := fun x hx => by
    obtain ⟨blk, h1, _⟩ := S1.2.1.owned_heap x hx; rw [h1]; rfl
  have heq : m3.blocks b = s.mem.blocks b := gzrd_block_eq_of_step F hap id (by rw [hbk]; rfl)
  refine ⟨hr0, hj, ho0, h2, ⟨gw1, S1, hg1,
    gzrd_frozenStep_mono (fun _ h => h.elim id False.elim) (gzrd_frozenStep_trans hown F1 F)⟩,
    gzrd_stepPre_of_post F.1, F.1.2.2.1.trans hg2, fun rb h => ?_, fun h => hb2 (c2 h),
    ⟨blk, heq.trans hbk, hrw, hsz⟩, gzrp_keep_apart F hap (by rw [hbk]; rfl), hskp.trans hsk, hstk,
    fun x hx => hpb x (hpos ▸ hx), fun x hx hlt => htight x (hpos ▸ hx) hlt⟩
  obtain ⟨rb', h1, hle⟩ := c1 rb h
  obtain ⟨rb'', h2', hle'⟩ := hb1 rb' h1
  exact ⟨rb'', h2', Nat.le_trans hle' hle⟩

/-- An in-iteration state with `x.have = 0` is a loop-head state (for a `break`). -/
theorem gzrp_at_of_GI_have0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {S0 : SymState}
    {gz b : BlockId} {o : Int64} {bv : BitVec 32} {j : Nat} {s : SymState} {gw2 : GzWitness} {eolV nV : Val}
    (G : GzrpGI prog gEnv m0 os0 S0 gz b o bv j s gw2)
    (hregs : s.regs = gzrpGRegsF gz b o bv eolV nV (.int .u32 (BitVec.ofNat 32 (bv.toInt.toNat - 1 - j)))
      (Int64.ofNat (o.toInt.toNat + j)))
    (hh : readNatField? prog.tags s.mem (.ptr gz 0) "gzFile_s" "have" = some 0) :
    GzrpGAtP prog gEnv m0 os0 S0 s gz b o bv j eolV nV := by
  obtain ⟨hr0, hj, ho0, h2, ⟨gw1, S1, hg1, F1⟩, S2, hg2, c1, c2, hbk, _, hsk, hstk, hpb, _⟩ := G
  obtain ⟨x, hx⟩ := gzrd_pos_exists S2.2.1
  rw [hg2] at hx
  refine ⟨hr0, hregs, by omega, ho0, h2, gw1, gw2, S1, hg1, F1, ?_, c1, c2, hbk, hsk, hstk⟩
  rw [← hg2] at hx hh
  exact Zlib.Proof.Gzread.gzr_inv_tight_of_bound S2.2.1 hx hh (by have := hpb x (hg2 ▸ hx); omega)

end Zlib.Proof.GzreadPub
