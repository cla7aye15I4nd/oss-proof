import Zlib.Proof.Deflate.Api.Params.Params20

/-!
# `deflateParams` segment 4a/4d: the level change without the inner block (`Zlib.Proof.DeflateApiParams21`)

* `DapSymHyp`: P2, the clause `DapSymClause` at the two kinds of rest points `deflateParams` meets (its entry,
  the exit of `deflate`).  Named hypothesis `hSym` of the final theorem.
* `dap_level0_facts`: at a change to level 0 (old level `≠ 0`), `sym_next = 0` (I3) and the idle-lookahead facts (P5).
* `dap_R7_skip`: `¬ (s->level == 0 && s->matches != 0)` gives `DapR7 … m1 m1` (P3 for this path).
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

/-- P2: `DapSymClause` at `deflateParams`' entry and at the exit of `deflate`. -/
structure DapSymHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop where
  entry : ∀ m os sb soff (lv st : BitVec IntKind.i32.bits) dw,
    DeflateParamsPre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw → DapSymClause prog.tags m dw
  post : ∀ mc os sb soff (r : BitVec IntKind.i32.bits) m1 dw,
    DeflatePostW prog gEnv m0 os0 mc os [.ptr sb soff, .int .i32 5] (.int .i32 r) m1 os →
    DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw → DapSymClause prog.tags m1 dw

theorem DapSymClause.congr_block {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    (hst : m2.blocks dw.stBid = m1.blocks dw.stBid) (h : DapSymClause tags m1 dw) : DapSymClause tags m2 dw := by
  intro sn ss bs h1 h2 h3
  rw [readNatField?_congr_block tags hst] at h1 h2; rw [readIntField?_congr_block tags hst] at h3
  exact h sn ss bs h1 h2 h3

/-- I3 and P5 at a change to level 0 from a non-zero level. -/
theorem dap_level0_facts {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (S : DapSymHyp prog gEnv m0 os0)
    {m mc m1 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {lv st lv' : BitVec IntKind.i32.bits}
    {dw : DeflateWitness} {k : Nat}
    (hpre : DeflateParamsPre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st])
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hmu : MemBlocksUnchanged m mc) (hinv1 : DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw)
    (hlv : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some (k : Int)) (hk9 : k ≤ 9)
    (hmid : (m1 = mc ∧ DapNoFlush prog m dw st k lv') ∨ DapAfterFlush prog gEnv m0 os0 mc m1 os sb soff dw)
    (hl1 : ∀ l1, readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some l1 → l1 ≠ 0)
    (hlv0 : lv'.toInt = 0) :
    (∀ sn, readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn → sn = 0) ∧
    (∀ lookahead blockStart,
      readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some lookahead →
      readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "block_start" = some blockStart →
      lookahead = 0 ∧ 0 ≤ blockStart) := by
  rcases hmid with ⟨rfl, hnf⟩ | hA
  · rcases hnf with hlf | ⟨_, hfn⟩
    · have hlf1 := (readIntField?_congr_block _ (hmu.2 _)).trans hlf
      obtain ⟨ss, bs, rss, rbs, he, rlk⟩ := dap_idle_eq hinv1 hlf1
      have hc := (S.entry m os sb soff lv st dw hpre hinv).congr_block (hmu.2 _)
      refine ⟨dap_symZero_of_eq hc rss rbs he, fun lk bs' h1 h2 => ?_⟩
      rw [rlk] at h1; rw [rbs] at h2; injection h1 with e1; injection h2 with e2; subst e1 e2; omega
    · exfalso
      have hk0 : k ≠ 0 := fun h0 => hl1 k ((readIntField?_congr_block _ (hmu.2 _)).trans hlv) (by omega)
      have h0 : lv'.toInt.toNat = 0 := by omega
      rw [h0] at hfn
      have := (dap_cfg_func_family k (by omega) 0 (by omega) hfn).1
      omega
  · obtain ⟨ss, bs, _, rss, rbs, rlk, _, he, _⟩ := dap_after_flush_facts (DeflateApi.DeflateStateInv.congr_all hmu.2 hinv) hinv1 hA
    obtain ⟨r, _, _, hpoW, _⟩ := hA
    have hc := S.post mc os sb soff r m1 dw hpoW hinv1
    refine ⟨dap_symZero_of_eq hc rss rbs he, fun lk bs' h1 h2 => ?_⟩
    rw [rlk] at h1; rw [rbs] at h2; injection h1 with e1; injection h2 with e2; subst e1 e2; omega

theorem dap_R7_skip {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (S : DapSymHyp prog gEnv m0 os0)
    {m mc m1 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {lv st lv' : BitVec IntKind.i32.bits}
    {dw : DeflateWitness} {k : Nat} {l1 : Int} {mt : Nat}
    (hpre : DeflateParamsPre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st])
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hmu : MemBlocksUnchanged m mc) (hlibc : LibGlobalsOk prog gEnv m0 os0 mc os)
    (a1 : 0 ≤ lv'.toInt) (a2 : lv'.toInt ≤ 9) (a3 : 0 ≤ st.toInt) (a4 : st.toInt ≤ 4)
    (hlv : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some (k : Int)) (hk9 : k ≤ 9)
    (hmid : (m1 = mc ∧ DapNoFlush prog m dw st k lv') ∨ DapAfterFlush prog gEnv m0 os0 mc m1 os sb soff dw)
    (hl1 : readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some l1)
    (hne : l1 ≠ lv'.toInt)
    (hmt : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "matches" = some mt)
    (hskip : ¬ (l1 = 0 ∧ mt ≠ 0)) :
    DapR7 prog gEnv m0 os0 m m1 m1 os sb soff lv st lv' dw := by
  obtain ⟨hpo1, hinv1, hslk1, hlib1⟩ := dap_mid_basics hpre hinv hmu hlibc hmid
  obtain ⟨_, _, _, _, p5, p6, p7, p8⟩ := dap_inv_pieces hinv1
  have hmA := dap_matchAvail hk9 a1 a2 hmu hinv hinv1 hlv hmid
  have hL0 : lv'.toInt = 0 → _ := fun h0 => dap_level0_facts S hpre hinv hmu hinv1 hlv hk9 hmid
    (fun l hl => by rw [hl1] at hl; injection hl with e; subst e; omega) h0
  rcases hinv1 with ⟨hcore, hbase, hstrict, hidle⟩
  have hinv1' : DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw := ⟨hcore, hbase, hstrict, hidle⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsc, _, _, _, _, _, _, _, _, _, hchain, _⟩ := hcore
  obtain ⟨_, _, _, _, sg1, _, _, _, _, _, _, _, rsg1, _, _⟩ := hsc
  have hpremise : ∀ mt', readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "matches" = some mt' →
      l1 ≠ 0 ∨ mt' = 0 := by
    intro mt' h'; rw [hmt] at h'; injection h' with e; subst e
    by_cases hl : l1 = 0
    · right; exact Classical.byContradiction fun hc => hskip ⟨hl, hc⟩
    · exact Or.inl hl
  refine ⟨hpre, hpo1, hinv1', hslk1, hlib1, ?_, fun _ _ => rfl, fun blk hb => ⟨blk, hb, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    fun _ _ _ => rfl⟩, dap_stCell h hinv1', ⟨a1, a2, a3, a4⟩, p5, p6, p7, p8, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact LocalEffect.mono (fun _ _ h => h) (fun _ h => h) (fun _ h => h.elim) (fun _ h => h)
      (LocalEffect.refl m1 os)
  · intro mt' ws hs ss ins f2 f3 f4 f5 f6
    obtain ⟨c1, _⟩ := hchain l1 mt' ws hs ss ins hl1 f2 f3 f4 f5 f6
    obtain ⟨s1, _⟩ := hstrict.1 l1 mt' hs ws ss ins hl1 f2 f4 f3 f5 f6
    have hp := hpremise mt' f2
    exact ⟨fun _ => c1 hp, fun _ => dap_slidOnce_of_strict (s1 hp)⟩
  · intro ml ma lk lf bs ss ins f1 f2 f3 f5 f6 f7 f8
    obtain ⟨c1, c2, c3⟩ := hbase.2.2 ml ma lk l1 sg1 lf bs ss ins f1 f2 f3 hl1 rsg1 f5 f6 f7 f8
    refine ⟨c1, fun hma => ?_, c3⟩
    obtain ⟨_, _, _, hlf, hbs⟩ := c2 hma
    obtain ⟨h4, hs2, hs3⟩ := hmA ma f2 hma
    exact ⟨h4, hs2, hs3, hlf, hbs⟩
  · intro mt' hs ws ss ins f2 f3 f4 f5 f6
    obtain ⟨s1, _⟩ := hstrict.1 l1 mt' hs ws ss ins hl1 f2 f3 f4 f5 f6
    have hp := hpremise mt' f2
    exact ⟨fun _ => s1 hp, fun _ => dap_slidOnce_of_strict (s1 hp)⟩
  · intro mt' hs ws ss lk f2 f3 f4 f5 f6
    obtain ⟨z1, _⟩ := hstrict.2 l1 mt' hs ws ss lk hl1 f2 f3 f4 f5 f6
    have hp := hpremise mt' f2
    refine ⟨fun _ => z1 hp, fun _ i hi => ?_⟩
    obtain ⟨hv, hrv, hb⟩ := z1 hp i hi
    exact ⟨hv, hrv, by omega⟩
  · intro lk lf bs ss f1 f2 f3 f4
    obtain ⟨_, hi2⟩ := hidle lk l1 lf bs ss f1 hl1 f2 f3 f4
    exact ⟨fun h0 => (hL0 h0).2 lk bs f1 f3, hi2⟩
  · exact fun h0 => (hL0 h0).1

end Zlib.Proof.DeflateApiParams
