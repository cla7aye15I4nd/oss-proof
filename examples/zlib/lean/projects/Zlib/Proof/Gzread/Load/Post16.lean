import Zlib.Proof.Gzread.Load.Post15

/-! # `gz_load` obligation `err` (`Zlib.Proof.GzreadLoadPost16`)

Everything in `GzLoadErrSem` except the `gz_error` call (`GzLoadErrCallObl`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- A failing `read` (negative `int` result) leaves the buffer block and the budget alone. -/
theorem readPost_neg {m m' : Mem} {os os' : OSState} {fd : BitVec 32} {b : BlockId} {off : Int64}
    {g : BitVec 32} {v : BitVec 64}
    (hp : ReadPost m os [.int .i32 fd, .ptr b off, .int .u64 (BitVec.ofInt 64 (g.toNat : Int))] (.int .i64 v) m' os')
    (hg : g.toNat ≤ 2 ^ 30) (hn : (BitVec.ofInt 32 v.toInt).toInt < 0) (hbe : b ≠ os.errnoBlk) :
    os'.readBudget = os.readBudget ∧ (∀ blk, m.blocks b = some blk → m'.blocks b = some blk) := by
  obtain ⟨_, _, _, fd1, b1, off1, cnt1, hargs, _, _, _, hres⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨_, ⟨rfl, rfl⟩, hc⟩ := hargs
  have hc' : BitVec.ofInt 64 (g.toNat : Int) = cnt1 := by cases hc; rfl
  subst hc'
  rcases hres with ⟨_, hbud, hkeep⟩ | ⟨k, bs, hk, hlen, _, hrv, hbud, hwr⟩
  · exact ⟨hbud, hkeep hbe⟩
  · have hv : v = BitVec.ofNat 64 k := by cases hrv; rfl
    subst hv
    have hk30 : k ≤ 2 ^ 30 := by have := bv64_ofInt_u32_toNat g; omega
    rw [gz_load_ret_cast_toInt hk30] at hn
    omega

theorem readPost_errno_val (tags : TypeEnv) {m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hp : ReadPost m os args rv m' os') {eblk : Block} (he : m.blocks os.errnoBlk = some eblk)
    (hsz : eblk.size = 4) (hal : eblk.align = 4) :
    (m'.blocks os.errnoBlk).isSome = true ∧
      ∃ e : BitVec 32, Sem.readVal tags m' os.errnoBlk 0 (.int .i32) = some (.int .i32 e) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, herr, _, _⟩ := hp
  obtain ⟨eblk', ev, he', hmeta, hbytes⟩ := herr eblk he
  exact ⟨by simp [he'], readVal_errno_of_encoded tags he' (hmeta.1.trans hsz) (hmeta.2.1.trans hal) hbytes⟩

/-- The remaining `gz_error` part of `GzLoadErrSem`. -/
def GzLoadErrCallObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (strict : Bool) : Prop :=
  ∀ m os (gw : GzWitness) bb bo len hb hoff m3 mc osc hv (fdv gv : BitVec 32) (v : BitVec 64) m' os',
    GzLoadExitCtx (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict m os gw bb bo len hb hoff m3 mc osc hv →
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

theorem gzLoad_err {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (strict : Bool) (H : GzLoadErrCallObl (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict) :
    GzLoadErrSem (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict := by
  intro m os gw bb bo len hb hoff m3 mc osc hv fdv gv v m' os' hctx hgv hpo hn
  have hctx' := hctx
  obtain ⟨hpre, hbo, hbs, ⟨m1, m2, hw1, hw2, hw3⟩, hrel, hrd, hle⟩ := hctx
  obtain ⟨gw', hgz, W⟩ := GzLoadPre.toW hpre hbo
  have HH := H m os gw bb bo len hb hoff m3 mc osc hv fdv gv v m' os' hctx' hgv hpo hn
  rw [← hgz] at hw1 HH ⊢
  obtain ⟨effD, _, _⟩ := W.toLoopExit hw1 hw2 hw3 hrel
  have herrEq : osc.errnoBlk = os.errnoBlk := hrel.1.2.1
  have herr0 : os.errnoBlk = os0.errnoBlk := W.step.1.2.2.errnoBlkEq
  have hstrL : osc.strerrorBlk = os.strerrorBlk := hrel.2.1
  have hstrR : os'.strerrorBlk = osc.strerrorBlk := hpo.2.2.1
  obtain ⟨hbudeq, hkeep⟩ := readPost_neg hpo (by omega) hn (by rw [herrEq]; exact W.bb_ne_err)
  obtain ⟨hsat, hgb', hag'⟩ := gzLoad_gz_after h W hw1 hw2 hw3 hrel hpo
  obtain ⟨gblk, hgb, _⟩ := W.step.2.1.2.1
  have hgsn : os.strerrorBlk ≠ some gw'.gzBid :=
    fun hs => (W.step.2.2.2.2.1 _ hs).1 (by simp [GzWitness.ownedList])
  -- errno
  obtain ⟨eblk, heb, hesz, heal, _, _⟩ := W.step.1.2.2.errnoValid
  obtain ⟨eblkc, hebc, hemeta, _⟩ := effD.2.2.2.2.2.2.1 eblk heb id
    (fun hs => absurd hs (fun hs' => (W.step.2.2.2.2.1 _ hs').2.2.1 rfl))
  rw [← herrEq] at hebc
  obtain ⟨heS, e, heV⟩ := readPost_errno_val prog.tags hpo hebc (hemeta.1.trans hesz) (hemeta.2.1.trans heal)
  rw [herrEq, herr0] at heS heV
  -- the `hb` cell
  obtain ⟨hb1, ho1, hblk1, hp1, hhb1, _⟩ := W.cell
  cases hp1
  obtain ⟨hblkc, hhbc, _⟩ := OSLocalEffect.some_of_some effD hhb1 W.he (fun hs => W.hs hb hs rfl)
  have hhbR : m'.blocks hb = mc.blocks hb := by
    obtain ⟨_, _, _, fd1, b1, off1, cnt1, hargs, hother, _⟩ := hpo
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
    obtain ⟨_, ⟨rfl, rfl⟩, _⟩ := hargs
    exact hother _ W.hb_ne_bb (by rw [herrEq]; exact W.he)
  obtain ⟨gblk', hgbm', _⟩ := hsat.cell
  have ho' : (Int64.ofInt (Int64.toInt 0 + ((76 : Nat) : Int))).toInt.toNat = 76 := by decide
  have hcellw : ∀ m4, Sem.writeVal m' gw'.gzBid (Int64.ofInt (Int64.toInt 0 + ((76 : Nat) : Int))) (.int .i32) (.int .i32 1) = some m4 →
      Sem.readVal prog.tags m4 hb hoff (.int .u32) = some (.int .u32 hv) ∧ (m4.blocks hb).isSome = true := by
    intro m4 hw
    have hmutW := memMutRange_of_writeVal_int hgbm' hw
    rw [ho'] at hmutW
    have hrd' : Sem.readVal prog.tags m' hb hoff (.int .u32) = some (.int .u32 hv) := by
      rw [readVal_congr_block_gz prog.tags hhbR]; exact hrd
    by_cases hg : hb = gw'.gzBid
    · subst hg
      have h0 := W.hgzhb rfl; subst h0
      obtain ⟨b4, hb4, _⟩ := hmutW.2.2 _ hgbm'
      refine ⟨?_, by simp [hb4]⟩
      rw [readVal_eq_of_memMutRange (tags := prog.tags) (os := os) hmutW hgbm' W.gz_ne_err (by decide)
        (Or.inr (by rw [sizeofTy_int]; decide))]
      exact hrd'
    · refine ⟨by rw [readVal_congr_block_gz prog.tags (writeVal_blocks_ne hw hg)]; exact hrd', ?_⟩
      rw [writeVal_blocks_ne hw hg, hhbR, hhbc]; rfl
  refine ⟨e, herr0 ▸ W.gz_ne_err, fun hs => ?_, heS, heV, fun old hold => ?_, hsat, hcellw, fun _ hvne m4 hw => ?_,
    HH e heV⟩
  · obtain ⟨rb, hrb⟩ := Option.isSome_iff_exists.mp (hbs hs)
    obtain ⟨rb', hrb', _⟩ := hrel.2.2.2.2.2.2.2 rb hrb
    rw [hbudeq, hrb']; rfl
  · rw [hstrR, hstrL] at hold
    obtain ⟨hnd, _, hne, sblk, hsb, hsk, _⟩ := W.step.2.2.2.2.1 _ hold
    have hsg : old ≠ gw'.gzBid := fun he => hgsn (he ▸ hold)
    have hsh : old ≠ hb := fun he => W.hs hb (he ▸ hold) rfl
    have hsbb : old ≠ bb := fun he => W.disj bb rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (he ▸ hold))))))
    have hpc : mc.blocks old = m.blocks old :=
      effD.2.2.2.2.1 old (by simp [hsb]) (fun ⟨r, hr, h1⟩ => by
          simp only [gzLoadMrD, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · exact hsg h1.symm
          · exact hsh h1.symm
          · exact hsbb h1.symm) id id hne (fun _ => hstrL)
    have hpr : m'.blocks old = mc.blocks old := by
      obtain ⟨_, _, _, fd1, b1, off1, cnt1, hargs, hother, _⟩ := hpo
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
      obtain ⟨_, ⟨rfl, rfl⟩, _⟩ := hargs
      exact hother _ hsbb (by rw [herrEq]; exact hne)
    exact ⟨sblk, by rw [hpr, hpc, hsb], by rw [hsk]; decide⟩
  · -- EAGAIN with data already read: plain return 0
    obtain ⟨eof0, heof0⟩ := W.step.2.1.eof_exists W.step.2.2.1
    have hmutW := memMutRange_of_writeVal_int hgbm' hw
    rw [ho'] at hmutW
    have effW : OSLocalEffect m' m4 os' os' [(gw'.gzBid, 76, 80)] (fun _ => False) (fun _ => False) (fun _ => False) :=
      OSLocalEffect.step_range_mem ((OSLocalEffect.refl m' os').mono (fun _ _ ⟨_, h, _⟩ => by cases h)
        (fun _ ⟨_, h, _⟩ => by cases h) (fun _ h => h) (fun _ h => h)) hmutW (by simp [hgbm']) (.head _)
        (Nat.le_refl _) (Nat.le_refl _)
    have hE1 := readField?_gz_of_osLocalEffect h effD hgb W.gz_ne_err id (fun hs => absurd hs hgsn)
      (by gz_schema_field_tac : gzStateSchema.field? "eof" = some _)
      (fun r hr hr1 => by
        simp only [gzLoadMrD, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · dsimp only; omega
        · have := W.hgzhb hr1; subst this; dsimp only; left; decide
        · exact absurd hr1 W.bb_ne_gz)
    have hE3 := readField?_gz_of_osLocalEffect h effW hgbm'
      (by rw [hpo.2.1, herrEq]; exact W.gz_ne_err) id (fun _ => rfl)
      (by gz_schema_field_tac : gzStateSchema.field? "eof" = some _)
      (fun r hr _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr; dsimp only; omega)
    have heof4 : readIntField? prog.tags m4 (.ptr gw'.gzBid 0) "gz_state" "eof" = some eof0 :=
      readIntField?_of_field_eq (hE3.trans ((readField?_congr_block prog.tags hgb').trans hE1)) heof0
    have hagf := readVal_writeVal_same_int prog.tags hgbm' hw
    exact gzLoad_post_afterRead W hw1 hw2 hw3 hrel hrd hle hpo hkeep hbudeq hw (Or.inl rfl)
      (readIntField?_gz_of_readVal h fieldLayout_gz_state_again hagf) heof4
      (fun h0 => absurd h0 hvne) (fun hne => Or.inr (W.eof2 eof0 heof0 hne))
      (fun hz hne => by rw [heof0] at hz; cases hz; exact absurd rfl hne)

end Zlib.Proof
