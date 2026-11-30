import Zlib.Proof.Gzwrite.Wr.Branch

/-! # `gz_write`, small-write branch: the `for (;;)` loop rule (`Zlib.Proof.GzwriteWrSmall`)

Loop annotation `gzwwSmallAnn P` for an abstract head relation `P gz buf0 put mm osm buf len m os` (loop entry
`(mm, osm)` with `buf = buf0`, `len = put`; head state `(m, os)` with registers `buf`, `len`); the measure is the
`len` register.  `gzww_small_loop`: the branch VC from `P`'s reflexivity at the entry and one iteration
(`HB`, the body: back edge with `len` strictly smaller, `break` into `GzwwJoin`). -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The `len` register (loop measure of both `gz_write` loops). -/
def gzwwLenMeas (s : SymState) : Nat :=
  match s.regs.lookup "len" with
  | some (.int .u64 l, _) => l.toNat
  | _ => 0

theorem gzwwRegs_inj {gz gz' : BlockId} {b b' rm rm' rt rt' : Val} {l l' p p' : BitVec 64}
    (he : gzwwRegs gz b l p rm rt = gzwwRegs gz' b' l' p' rm' rt') :
    gz = gz' ∧ b = b' ∧ l = l' ∧ p = p' ∧ rm = rm' ∧ rt = rt' := by
  simp only [gzwwRegs, List.cons.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true, true_and] at he
  obtain ⟨hrt, hrm, hp, hl, hb, hg⟩ := he
  exact ⟨hg, hb, by cases hl; rfl, by cases hp; rfl, hrm, hrt⟩

abbrev GzwwHeadRel : Type :=
  BlockId → Val → BitVec 64 → Mem → OSState → Val → BitVec 64 → Mem → OSState → Prop

/-- `1` iff `avail_in ≠ 0` (an iteration may copy nothing when the buffer is full; it then drains it). -/
def gzwwAvailInd (tags : TypeEnv) (m : Mem) (gz : BlockId) : Nat :=
  match readNatField? tags m (.ptr gz 136) "z_stream_s" "avail_in" with
  | some 0 => 0
  | some _ => 1
  | none => 0

/-- Measure of the small-write loop: `2 * len + [avail_in ≠ 0]`. -/
def gzwwSmallMu (tags : TypeEnv) (gz : BlockId) (l : BitVec 64) (m : Mem) : Nat :=
  2 * l.toNat + gzwwAvailInd tags m gz

def gzwwSmallMeas (tags : TypeEnv) (s : SymState) : Nat :=
  match s.regs.lookup "state", s.regs.lookup "len" with
  | some (.ptr g _, _), some (.int .u64 l, _) => gzwwSmallMu tags g l s.mem
  | _, _ => 0

def gzwwSmallInv (tags : TypeEnv) (P : GzwwHeadRel) : SymState → Nat → SymState → Prop := fun s0 n s =>
  ∀ gz b0 put rm, s0.regs = gzwwRegs gz b0 put put rm .undef →
    n = gzwwSmallMeas tags s ∧ s.stack = [] ∧
      ∃ b l, s.regs = gzwwRegs gz b l put rm .undef ∧ P gz b0 put s0.mem s0.os b l s.mem s.os

def gzwwSmallAnn (tags : TypeEnv) (P : GzwwHeadRel) : LoopAnn := ⟨gzwwSmallInv tags P, gzwwSmallMeas tags⟩

/-- The `for (;;)` body. -/
def gzwwSmallBody (L : Nat → Option LoopAnn) : AnnStmt :=
  match gzwwSmall L with
  | .block [.forLoop _ _ _ b _ _] => b
  | _ => .nop

theorem gzww_join_exit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {gw : GzWitness} {len : BitVec 64} {s : SymState} (hs : GzwwJoin prog gEnv m0 os0 m os gw len s) :
    s.exitBlock 6 0 = s := by
  obtain ⟨r, st, mm, oo⟩ := s
  obtain ⟨hst, _, b', l', rm, rt, hr, _, _⟩ := hs
  dsimp only at hst hr
  subst hst hr
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  simp [SymState.exitBlock, hfs]

theorem gzww_small_loop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {contracts : ContractEnv}
    {L : Nat → Option LoopAnn} {P : GzwwHeadRel} (hl0 : L 0 = some (gzwwSmallAnn prog.tags P))
    {m : Mem} {os : OSState} {gw : GzWitness} {bufPtr : Val} {len : BitVec 64} {m2 : Mem} {os2 : OSState}
    {roomV : Val} {k : ContPost}
    (hJ : ∀ s, GzwwJoin prog gEnv m0 os0 m os gw len s → k.normal s)
    (hrefl : P gw.gzBid bufPtr len m2 os2 bufPtr len m2 os2)
    (HB : ∀ b l mm oss, P gw.gzBid bufPtr len m2 os2 b l mm oss → ∀ kk : ContPost, kk.onReturn = k.onReturn →
      (∀ b' l' m' os', gzwwSmallMu prog.tags gw.gzBid l' m' < gzwwSmallMu prog.tags gw.gzBid l mm →
        P gw.gzBid bufPtr len m2 os2 b' l' m' os' →
        kk.normal { regs := gzwwRegs gw.gzBid b' l' len roomV .undef, stack := [], mem := m', os := os' }) →
      (∀ s, GzwwJoin prog gEnv m0 os0 m os gw len s → kk.onBreak s) →
      vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) kk
        { regs := gzwwRegs gw.gzBid b l len roomV .undef, stack := [], mem := mm, os := oss } (gzwwSmallBody L)) :
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k
      { regs := gzwwRegs gw.gzBid bufPtr len len roomV .undef, stack := [], mem := m2, os := os2 } (gzwwSmall L) := by
  unfold gzwwSmallBody at HB
  unfold gzwwSmall at HB ⊢
  dsimp only [gzwwRest6, gzwwCfg, gzwriteTU_fn_gz_write, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop] at HB ⊢
  simp only [hl0] at HB ⊢
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_forLoop_mk]
  simp only [gzwwSmallAnn, ↓reduceIte]
  refine ⟨fun gz' b0 put rm he => ?_, ?_⟩
  · obtain ⟨rfl, rfl, rfl, -, rfl, -⟩ := gzwwRegs_inj he
    exact ⟨rfl, rfl, _, _, rfl, hrefl⟩
  intro n s1 hinv
  obtain ⟨r1, st1, m1, os1⟩ := s1
  obtain ⟨hn, hst, b, l, hr, hP⟩ := hinv gw.gzBid bufPtr len roomV rfl
  dsimp only at hn hst hr hP
  subst hst hr
  refine HB b l m1 os1 hP _ rfl (fun b' l' m' os' hlt hP' => ?_) (fun s hs => ?_)
  · refine ⟨?_, fun gz' b0 put rm he => ?_⟩
    · rw [hn]; exact hlt
    · obtain ⟨rfl, rfl, rfl, -, rfl, -⟩ := gzwwRegs_inj he
      exact ⟨rfl, rfl, _, _, rfl, hP'⟩
  · show k.normal (s.exitBlock 6 0)
    rw [gzww_join_exit hs]
    exact hJ s hs

end Zlib.Proof.GzwriteWr
