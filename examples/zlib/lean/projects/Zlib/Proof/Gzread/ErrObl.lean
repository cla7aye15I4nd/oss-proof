import Zlib.Proof.Gzread.ErrPost

/-! # `gz_load` error exit: `GzLoadErrCallObl` (`Zlib.Proof.GzreadErrObl`)

Proved whenever `state->strm.msg` does not alias the `strerror` buffer at entry
(`StrmMsgSafe`). The aliasing case, which the frozen `GzLoadPre` does not exclude and in which
`strerror` frees the message `GzStateInvBase` still points to, is `GzLoadErrAliasObl`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `GzLoadErrCallObl` restricted to entry states where `state->strm.msg` aliases the `strerror` buffer. -/
def GzLoadErrAliasObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (strict : Bool) : Prop :=
  ∀ m os (gw : GzWitness) bb bo len hb hoff m3 mc osc hv (fdv gv : BitVec 32) (v : BitVec 64) m' os',
    GzLoadExitCtx (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict m os gw bb bo len hb hoff m3 mc osc hv →
    ¬ StrmMsgSafe prog.tags m os gw.gzBid →
    gv.toNat = min (len - hv).toNat (2 ^ 30) →
    ReadPost mc osc [.int .i32 fdv, .ptr bb (Int64.ofNat (bo + hv.toNat)), .int .u64 (BitVec.ofInt 64 (gv.toNat : Int))]
      (.int .i64 v) m' os' →
    (BitVec.ofInt 32 v.toInt).toInt < 0 →
    ∀ e : BitVec 32, Sem.readVal prog.tags m' os0.errnoBlk 0 (.int .i32) = some (.int .i32 e) →
    ∀ mX, (mX = m' ∨ (e.toInt = 35 ∧ hv.toNat = 0 ∧
        Sem.writeVal m' gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((76 : Nat) : Int))) (.int .i32) (.int .i32 1) = some mX)) →
      ∀ sb m'' os'', StrerrorPost mX os' [.int .i32 e] (.ptr sb 0) m'' os'' →
        GzErrorCorePre prog gEnv m0 os0 m'' os'' [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] ∧
        ∀ rv2 m3' os3', GzErrorCorePost prog gEnv m0 os0 m'' os'' [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0]
            rv2 m3' os3' →
          FrozenGzLoadPostCoh prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .ptr bb (Int64.ofNat bo), .int .u32 len, .ptr hb hoff]
            (.int .i32 (BitVec.ofInt 32 (-1))) m3' os3'

theorem gzLoad_errCall {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (strict : Bool) (HA : GzLoadErrAliasObl (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict) :
    GzLoadErrCallObl (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict := by
  intro m os gw bb bo len hb hoff m3 mc osc hv fdv gv v m' os' hctx hgv hpo hn e he mX hmX sb m'' os'' hS
  refine (Classical.em (StrmMsgSafe prog.tags m os gw.gzBid)).elim (fun hsafe => ?_) (fun hns =>
    HA m os gw bb bo len hb hoff m3 mc osc hv fdv gv v m' os' hctx hns hgv hpo hn e he mX hmX sb m'' os'' hS)
  obtain ⟨hpre, hbo, _, ⟨m1, m2, hw1, hw2, hw3⟩, hrel, hrd, hle⟩ := hctx
  obtain ⟨gw', hgz, W⟩ := GzLoadPre.toW hpre hbo
  rw [← hgz] at hw1 hmX hsafe ⊢
  have herrEq : osc.errnoBlk = os.errnoBlk := hrel.1.2.1
  obtain ⟨hbudeq, hkeep⟩ := readPost_neg hpo (by omega) hn (by rw [herrEq]; exact W.bb_ne_err)
  obtain ⟨effD, _, _⟩ := W.toLoopExit hw1 hw2 hw3 hrel
  obtain ⟨hsat, hgb', hag'⟩ := gzLoad_gz_after h W hw1 hw2 hw3 hrel hpo
  obtain ⟨gblk, hgb, _⟩ := W.step.2.1.2.1
  have hgsn : os.strerrorBlk ≠ some gw'.gzBid :=
    fun hs => (W.step.2.2.2.2.1 _ hs).1 (by simp [GzWitness.ownedList])
  obtain ⟨eof0, heof0⟩ := W.step.2.1.eof_exists W.step.2.2.1
  have hE1 := readField?_gz_of_osLocalEffect h effD hgb W.gz_ne_err id (fun hs => absurd hs hgsn)
    (by gz_schema_field_tac : gzStateSchema.field? "eof" = some _)
    (fun r hr hr1 => by
      simp only [gzLoadMrD, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · dsimp only; omega
      · have := W.hgzhb hr1; subst this; dsimp only; left; decide
      · exact absurd hr1 W.bb_ne_gz)
  have heofm' : readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "eof" = some eof0 :=
    readIntField?_of_field_eq ((readField?_congr_block prog.tags hgb').trans hE1) heof0
  obtain ⟨gblk', hgbm', _⟩ := hsat.cell
  have hF : ∃ a ef, GzLoadFin prog gEnv m0 os0 m os gw' bb bo len hb hoff mX os' hv a ef := by
    rcases hmX with rfl | ⟨_, _, hw⟩
    · exact ⟨_, _, gzLoad_fin_read W hw1 hw2 hw3 hrel hrd hle hpo hkeep hbudeq
        (readIntField?_gz_of_readVal h fieldLayout_gz_state_again hag') heofm' (fun _ => Or.inl (by decide))
        (fun hz hne => by rw [heof0] at hz; cases hz; exact absurd rfl hne)⟩
    · have ho' : (Int64.ofInt (Int64.toInt 0 + ((76 : Nat) : Int))).toInt.toNat = 76 := by decide
      have hmutW := memMutRange_of_writeVal_int hgbm' hw
      rw [ho'] at hmutW
      have effW : OSLocalEffect m' mX os' os' [(gw'.gzBid, 76, 80)] (fun _ => False) (fun _ => False) (fun _ => False) :=
        OSLocalEffect.step_range_mem ((OSLocalEffect.refl m' os').mono (fun _ _ ⟨_, h, _⟩ => by cases h)
          (fun _ ⟨_, h, _⟩ => by cases h) (fun _ h => h) (fun _ h => h)) hmutW (by simp [hgbm']) (.head _)
          (Nat.le_refl _) (Nat.le_refl _)
      have hE3 := readField?_gz_of_osLocalEffect h effW hgbm'
        (by rw [hpo.2.1, herrEq]; exact W.gz_ne_err) id (fun _ => rfl)
        (by gz_schema_field_tac : gzStateSchema.field? "eof" = some _)
        (fun r hr _ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          subst hr; dsimp only; omega)
      have heof4 : readIntField? prog.tags mX (.ptr gw'.gzBid 0) "gz_state" "eof" = some eof0 :=
        readIntField?_of_field_eq (hE3.trans ((readField?_congr_block prog.tags hgb').trans hE1)) heof0
      have hagf := readVal_writeVal_same_int prog.tags hgbm' hw
      exact ⟨_, _, gzLoad_fin_afterRead W hw1 hw2 hw3 hrel hrd hle hpo hkeep hbudeq hw (Or.inl rfl)
        (readIntField?_gz_of_readVal h fieldLayout_gz_state_again hagf) heof4
        (fun hne => Or.inr (W.eof2 eof0 heof0 hne))
        (fun hz hne => by rw [heof0] at hz; cases hz; exact absurd rfl hne)⟩
  obtain ⟨a, ef, F⟩ := hF
  have hsafeX : StrmMsgSafe prog.tags mX os' gw'.gzBid := fun old ho mb hmf =>
    hsafe old (by rw [← F.str]; exact ho) mb (by rw [← F.strmf (by gz_schema_field_tac : zStreamSchema.field? "msg" = some _)]; exact hmf)
  exact ⟨gzErr_corePre F.libOk F.inv F.step.2.2.2.1 F.stepPost.2.2.2.2.2.2.2.2.1 hS,
    fun rv2 m3' os3' hG => gzErr_post h F hsafeX hS hG⟩

noncomputable def gzLoadSpecA {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (HS : GzLoadErrAliasObl (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) false)
    (HT : GzLoadErrAliasObl (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) true) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0) :=
  gzLoadSpec h userExt (gzLoad_errCall h false HS) (gzLoad_errCall h true HT)

end Zlib.Proof
