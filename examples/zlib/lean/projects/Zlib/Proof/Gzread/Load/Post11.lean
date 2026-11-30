import Zlib.Proof.Gzread.Load.Post10

/-! # `gz_load` obligation `done` (`Zlib.Proof.GzreadLoadPost11`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem GzStateInvBase.eof_exists {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmode : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247) :
    ∃ eof, readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "eof" = some eof := by
  rcases hinv with ⟨_, _, _, _, mode, _, _, _, _, _, _, _, _, _, _, _, _, f1, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, hmr, _⟩
  rw [hmode] at f1; cases f1
  obtain ⟨_, _, _, eof, _, _, _, he, _⟩ := hmr rfl
  exact ⟨eof, he⟩

/-- Prologue and loop together, with the `again` cell (still 0) and the buffer. -/
theorem GzLoadPreW.toLoopExit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {gw : GzWitness} {bb : BlockId} {bo : Nat} {len : BitVec 32} {hb : BlockId} {hoff : Int64} {strict : Bool}
    {m1 m2 m3 mc : Mem} {osc : OSState} {hv : BitVec 32}
    (W : GzLoadPreW prog gEnv m0 os0 m os gw bb bo len hb hoff)
    (hw1 : Sem.writeVal m gw.gzBid (Int64.ofInt (Int64.toInt 0 + 76)) (.int .i32) (.int .i32 0) = some m1)
    (hw2 : Sem.writeVal m1 os0.errnoBlk 0 (.int .i32) (.int .i32 0) = some m2)
    (hw3 : Sem.writeVal m2 hb hoff (.int .u32) (.int .u32 0) = some m3)
    (hrel : GzLoadLoopRel strict bb bo len hb hoff m3 os mc osc hv) :
    OSLocalEffect m mc os osc (gzLoadMrD gw.gzBid bb bo len hb hoff) (fun _ => False) (fun _ => False) (fun _ => False) ∧
    Sem.readVal prog.tags mc gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((76 : Nat) : Int))) (.int .i32) = some (.int .i32 0) ∧
    (∀ b0 bc, m.blocks bb = some b0 → mc.blocks bb = some bc →
      ∀ i, (∃ u : UInt8, b0.bytes i = .byte u) → ∃ u : UInt8, bc.bytes i = .byte u) := by
  obtain ⟨effP, hag3, hbb3⟩ := W.prologue hw1 hw2 hw3
  have effL := hrel.1
  have hm1 : ∀ b i, InMutRanges (gzLoadMrD gw.gzBid bb bo len hb hoff ++ gzLoadMr bb bo len hb hoff) b i →
      InMutRanges (gzLoadMrD gw.gzBid bb bo len hb hoff) b i := by
    intro b i hi
    obtain ⟨r, hr, h1, h2, h3⟩ := hi
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨r, hr, h1, h2, h3⟩
    · simp only [gzLoadMr, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, .tail _ (.tail _ (.head _)), h1, h2, h3⟩
      · exact ⟨_, .tail _ (.head _), h1, h2, h3⟩
  have hm2 : ∀ b, TouchesBlock (gzLoadMrD gw.gzBid bb bo len hb hoff ++ gzLoadMr bb bo len hb hoff) b →
      TouchesBlock (gzLoadMrD gw.gzBid bb bo len hb hoff) b := by
    intro b hi
    obtain ⟨r, hr, h1⟩ := hi
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨r, hr, h1⟩
    · simp only [gzLoadMr, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, .tail _ (.tail _ (.head _)), h1⟩
      · exact ⟨_, .tail _ (.head _), h1⟩
  refine ⟨((effP.trans effL).mono hm1 hm2
      (fun _ h => by rcases h with h | h | ⟨_, h⟩ <;> exact h) (fun _ h => by rcases h with ⟨h, _⟩ | h <;> exact h)).congr_freed
      (fun _ => ⟨fun h => by rcases h with h | ⟨h, _⟩ <;> exact h, fun h => h.elim⟩), ?_, ?_⟩
  · obtain ⟨gblk, hgb, _⟩ := W.step.2.1.2.1
    obtain ⟨gblk3, hgb3, _⟩ := blocks_meta_of_writeVal3 hw1 (W.step.1.2.2.errnoBlkEq ▸ hw2) hw3 hgb
    rw [readVal_eq_of_osLocalEffect_ranges effL hgb3 W.gz_ne_err id
      (fun hs => absurd (W.step.2.2.2.2.1 _ hs).1 (fun h' => h' (by simp [GzWitness.ownedList]))) (by decide)
      (fun r hr hr1 => ?_)]
    · exact hag3
    · simp only [gzLoadMr, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact absurd hr1 W.bb_ne_gz
      · have := W.hgzhb hr1; subst this
        left; show (0 : Int64).toInt.toNat + 4 ≤ (Int64.ofInt (Int64.toInt 0 + ((76 : Nat) : Int))).toInt.toNat; decide
  · intro b0 bc hb0 hbc i hi
    exact hrel.2.2.2.2.1 b0 bc (hbb3.trans hb0) hbc i hi

theorem gzLoad_done {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (strict : Bool) :
    ∀ m os (gw : GzWitness) bb bo len hb hoff m3 mc osc hv,
    GzLoadExitCtx (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict m os gw bb bo len hb hoff m3 mc osc hv →
    hv = len → 0 < hv.toNat →
    FrozenGzLoadPostCoh prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .ptr bb (Int64.ofNat bo), .int .u32 len, .ptr hb hoff]
      (.int .i32 0) mc osc := by
  intro m os gw bb bo len hb hoff m3 mc osc hv hctx heq hpos
  obtain ⟨hpre, hbo, _, ⟨m1, m2, hw1, hw2, hw3⟩, hrel, hrd, hle⟩ := hctx
  obtain ⟨gw', hgz, W⟩ := GzLoadPre.toW hpre hbo
  rw [← hgz] at hw1 ⊢
  obtain ⟨effD, hagc, hpresc⟩ := W.toLoopExit hw1 hw2 hw3 hrel
  obtain ⟨gblk, hgb, _⟩ := W.step.2.1.2.1
  have hgs : os.strerrorBlk ≠ some gw'.gzBid :=
    fun hs => (W.step.2.2.2.2.1 _ hs).1 (by simp [GzWitness.ownedList])
  obtain ⟨eof0, heof0⟩ := W.step.2.1.eof_exists W.step.2.2.1
  have hrangesD : ∀ r ∈ gzLoadMrD gw'.gzBid bb bo len hb hoff, r.1 = gw'.gzBid → r.2 = (76, 80) ∨ r.2 = (0, 4) := by
    intro r hr hr1
    simp only [gzLoadMrD, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact Or.inl rfl
    · have := W.hgzhb hr1; subst this; exact Or.inr rfl
    · exact absurd hr1 W.bb_ne_gz
  have heofc : readIntField? prog.tags mc (.ptr gw'.gzBid 0) "gz_state" "eof" = some eof0 :=
    readIntField?_of_field_eq (readField?_gz_of_osLocalEffect h effD hgb W.gz_ne_err id (fun hs => absurd hs hgs)
      (by gz_schema_field_tac : gzStateSchema.field? "eof" = some _)
      (fun r hr hr1 => by rcases hrangesD r hr hr1 with h1 | h1 <;> rw [h1] <;> dsimp only <;> omega)) heof0
  have F : GzLoadFin prog gEnv m0 os0 m os gw' bb bo len hb hoff mc osc hv (0 : BitVec 32).toInt eof0 :=
    ⟨W.step, W.cell, W.hpath, W.hmsg, W.he, W.hs, W.hstrm, W.hin, W.hout, W.hgzhb, W.wr, W.bo_lt, W.disj, W.gzc,
      W.disj2, W.pos1, W.sz,
      effD.mono (fun b i ⟨r, hr, h1, h2, h3⟩ => by
          simp only [gzLoadMrD, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · exact ⟨_, .head _, h1, h2, h3⟩
          · exact ⟨_, .tail _ (.tail _ (.head _)), h1, h2, h3⟩
          · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), h1, h2, h3⟩)
        (fun b ⟨r, hr, h1⟩ => by
          simp only [gzLoadMrD, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · exact ⟨_, .head _, h1⟩
          · exact ⟨_, .tail _ (.tail _ (.head _)), h1⟩
          · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), h1⟩)
        (fun _ h => h) (fun _ h => h),
      hrel.2.1, hrd, hle, hrel.2.2.2.1, hpresc, hrel.2.2.2.2.2.2.1,
      hrel.2.2.2.2.2.2.2, readIntField?_gz_of_readVal h fieldLayout_gz_state_again hagc, heofc,
      fun _ => Or.inl (by decide), fun _ _ => by decide⟩
  exact F.post (fun h0 => absurd h0 (by omega))

end Zlib.Proof
