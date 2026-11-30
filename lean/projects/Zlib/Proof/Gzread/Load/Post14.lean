import Zlib.Proof.Gzread.Load.Post13

/-! # `gz_load` obligation `eof` (`Zlib.Proof.GzreadLoadPost14`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The `gz_state` block and its `path` field after the loop and one more buffer-neutral `read`. -/
theorem gzLoad_gz_after {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {m : Mem} {os : OSState} {gw : GzWitness} {bb : BlockId} {bo : Nat} {len : BitVec 32}
    {hb : BlockId} {hoff : Int64} {m1 m2 m3 mc : Mem} {osc : OSState} {hv : BitVec 32}
    {fd : BitVec 32} {off : Int64} {cnt : BitVec 64} {rv : Val} {m' : Mem} {os' : OSState}
    (W : GzLoadPreW prog gEnv m0 os0 m os gw bb bo len hb hoff)
    (hw1 : Sem.writeVal m gw.gzBid (Int64.ofInt (Int64.toInt 0 + 76)) (.int .i32) (.int .i32 0) = some m1)
    (hw2 : Sem.writeVal m1 os0.errnoBlk 0 (.int .i32) (.int .i32 0) = some m2)
    (hw3 : Sem.writeVal m2 hb hoff (.int .u32) (.int .u32 0) = some m3)
    (hrel : GzLoadLoopRel strict bb bo len hb hoff m3 os mc osc hv)
    (hp : ReadPost mc osc [.int .i32 fd, .ptr bb off, .int .u64 cnt] rv m' os') :
    StructAt prog.tags m' gw.gzBid 0 gzStateSchema true FieldVals.empty ∧
    m'.blocks gw.gzBid = mc.blocks gw.gzBid ∧
    Sem.readVal prog.tags m' gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((76 : Nat) : Int))) (.int .i32) = some (.int .i32 0) := by
  obtain ⟨effD, hagc, _⟩ := W.toLoopExit hw1 hw2 hw3 hrel
  have herrEq : osc.errnoBlk = os.errnoBlk := hrel.1.2.1
  obtain ⟨gblk, hgb, hgk, hgp, hgs, hga⟩ := W.step.2.1.2.1
  have hgsn : os.strerrorBlk ≠ some gw.gzBid :=
    fun hs => (W.step.2.2.2.2.1 _ hs).1 (by simp [GzWitness.ownedList])
  obtain ⟨gblkc, hgbc, hm⟩ := OSLocalEffect.some_of_some effD hgb W.gz_ne_err hgsn
  have hgb' : m'.blocks gw.gzBid = mc.blocks gw.gzBid := by
    obtain ⟨_, _, _, fd1, b1, off1, cnt1, hargs, hother, _⟩ := hp
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
    obtain ⟨_, ⟨rfl, rfl⟩, _⟩ := hargs
    exact hother _ (Ne.symm W.bb_ne_gz) (by rw [herrEq]; exact W.gz_ne_err)
  obtain ⟨_, ⟨pb, hpbm, _⟩, _, hpath_f⟩ := W.step.2.1.2.2.1
  have hpath' : readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw.pathBid 0) := by
    rw [readField?_congr_block prog.tags hgb', readField?_gz_of_osLocalEffect h effD hgb W.gz_ne_err id
      (fun hs => absurd hs hgsn) (by gz_schema_field_tac : gzStateSchema.field? "path" = some _) (fun r hr hr1 => ?_)]
    · exact hpath_f
    · simp only [gzLoadMrD, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · dsimp only; omega
      · have := W.hgzhb hr1; subst this; dsimp only; left; decide
      · exact absurd hr1 W.bb_ne_gz
  refine ⟨gzState_to_structAt_empty h ⟨gblkc, hgb'.trans hgbc, hm.2.2.2.1.trans hgk, hm.2.2.1.trans hgp,
      hm.1.symm ▸ hgs, hm.2.1.symm ▸ hga⟩ hpath', hgb', ?_⟩
  rw [readVal_congr_block_gz prog.tags hgb']; exact hagc

theorem gzLoad_eof {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (strict : Bool) :
    ∀ m os (gw : GzWitness) bb bo len hb hoff m3 mc osc hv (fdv gv : BitVec 32) (v : BitVec 64) m' os',
    GzLoadExitCtx (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict m os gw bb bo len hb hoff m3 mc osc hv →
    gv.toNat = min (len - hv).toNat (2 ^ 30) →
    ReadPost mc osc [.int .i32 fdv, .ptr bb (Int64.ofNat (bo + hv.toNat)), .int .u64 (BitVec.ofInt 64 (gv.toNat : Int))]
      (.int .i64 v) m' os' →
    (BitVec.ofInt 32 v.toInt).toInt = 0 →
    StructAt prog.tags m' gw.gzBid 0 gzStateSchema true FieldVals.empty ∧
    ∀ mf, Sem.writeVal m' gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((88 : Nat) : Int))) (.int .i32) (.int .i32 1) = some mf →
      FrozenGzLoadPostCoh prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .ptr bb (Int64.ofNat bo), .int .u32 len, .ptr hb hoff]
        (.int .i32 0) mf os' := by
  intro m os gw bb bo len hb hoff m3 mc osc hv fdv gv v m' os' hctx hgv hpo h0
  obtain ⟨hpre, hbo, _, ⟨m1, m2, hw1, hw2, hw3⟩, hrel, hrd, hle⟩ := hctx
  obtain ⟨gw', hgz, W⟩ := GzLoadPre.toW hpre hbo
  rw [← hgz] at hw1 ⊢
  have herrEq : osc.errnoBlk = os.errnoBlk := hrel.1.2.1
  obtain ⟨hbudeq, hkeep⟩ := readPost_zero hpo (by omega) h0 (by rw [herrEq]; exact W.bb_ne_err)
  obtain ⟨hsat', hgb', hag'⟩ := gzLoad_gz_after h W hw1 hw2 hw3 hrel hpo
  refine ⟨hsat', fun mf hw => ?_⟩
  obtain ⟨gblk', hgbm', _⟩ := hsat'.cell
  have hagf : Sem.readVal prog.tags mf gw'.gzBid (Int64.ofInt (Int64.toInt 0 + ((76 : Nat) : Int))) (.int .i32) =
      some (.int .i32 0) := by
    rw [readVal_eq_of_memMutRange (tags := prog.tags) (os := os) (memMutRange_of_writeVal_int hgbm' hw) hgbm'
      W.gz_ne_err (by decide) (Or.inr (by rw [sizeofTy_int]; decide))]
    exact hag'
  exact gzLoad_post_afterRead W hw1 hw2 hw3 hrel hrd hle hpo hkeep hbudeq hw (Or.inr rfl)
    (readIntField?_gz_of_readVal h fieldLayout_gz_state_again hagf)
    (readIntField?_gz_of_readVal h fieldLayout_gz_state_eof (readVal_writeVal_same_int prog.tags hgbm' hw))
    (fun _ => by decide) (fun _ => Or.inl (by decide)) (fun _ _ => by decide)

end Zlib.Proof
