import Zlib.Proof.Gzread.Avail.VC2

/-! # `gz_avail` body, segment 2: the `err` and `eof` early exits (`Zlib.Proof.GzreadAvailVC3`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Remaining VC of `gz_avail` once `state->err` is `Z_OK` / `Z_BUF_ERROR` and `state->eof == 0`:
the refill block and the final `return 0`. -/
def GzAvailRefillVC (prog : Prog) (strict : Bool) (contracts : ContractEnv) (gEnv : Env) (k : ContPost)
    (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∀ (bid : BlockId) (hle : m.nextBlock ≤ bid) (base : UInt64)
    (hba : base.toNat % max 1 (alignofTy prog.tags (.int .u32)) = 0)
    (hsz : max 1 (sizeofTy prog.tags (.int .u32)) < ptrDiffLimit) (hal : 0 < max 1 (alignofTy prog.tags (.int .u32))),
    (∀ e, readIntField? prog.tags m (.ptr gz 0) "gz_state" "err" = some e → e = 0 ∨ e = -5) →
    readIntField? prog.tags m (.ptr gz 0) "gz_state" "eof" = some 0 →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLoadKBlk k 1)
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzAvailStrmTy),
          ("state", .ptr gz 0, gzAvailStateTy)],
        stack := [("got", bid, .int .u32)],
        mem := allocAt m bid hle (max 1 (sizeofTy prog.tags (.int .u32))) (max 1 (alignofTy prog.tags (.int .u32)))
          .rw .stack base (fun _ => .undef) hsz hal hba,
        os := os }
      ((gzAvailBodyList strict).drop 3)

theorem gzAvail_exitMem {m : Mem} {bid : BlockId} {hle : m.nextBlock ≤ bid} {sz al : Nat} {base : UInt64}
    {hsz : sz < ptrDiffLimit} {hal : 0 < al} {hba : base.toNat % al = 0} :
    m.nextBlock ≤ ((allocAt m bid hle sz al .rw .stack base (fun _ => .undef) hsz hal hba).freeStack [bid]).nextBlock ∧
    ∀ b, ((allocAt m bid hle sz al .rw .stack base (fun _ => .undef) hsz hal hba).freeStack [bid]).blocks b = m.blocks b := by
  refine ⟨by rw [freeStack_nextBlock]; exact Nat.le_trans hle (Nat.le_succ _), fun b => ?_⟩
  by_cases hb : b = bid
  · subst hb
    rw [freeStack_blocks_mem_stack _ _ (List.mem_singleton_self _) (allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _) rfl,
      m.fresh b hle]
  · rw [freeStack_blocks_not_mem _ _ (by simpa using hb), allocAt_blocks_ne m bid hle sz al .rw .stack base _ hsz hal hba hb]

theorem gzAvail_rest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {m : Mem} {os : OSState} {gz : BlockId}
    (hp : GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0])
    (H : GzAvailRefillVC prog strict contracts gEnv
      (fnEntryPost gzreadTU_fn_gz_avail (FrozenGzAvailPostE prog gEnv m0 os0) m os [.ptr gz 0]) m os gz) :
    GzAvailRestVC prog strict contracts gEnv
      (fnEntryPost gzreadTU_fn_gz_avail (FrozenGzAvailPostE prog gEnv m0 os0) m os [.ptr gz 0]) m os gz := by
  intro bid hle base hba hsz hal
  have hp0 := hp
  obtain ⟨gw, _, hargs, hstep, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  subst hargs
  rcases hstep.2.1 with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, mode, _, _, _, _, _, _, _, _, _, err, _, _,
    f1, _, _, _, _, _, _, _, _, _, f11, _, _, _, _, _, _, _, _, _, _, _, _, hmr, _, _, _, _⟩
  have hm7 : mode = 7247 := by rw [hstep.2.2.1] at f1; cases f1; rfl
  obtain ⟨_, _, _, eof, _, _, _, heof_f, _⟩ := hmr hm7
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ := hgz_blk
  have hgzne : gw.gzBid ≠ bid := fun he => by rw [he, m.fresh bid hle] at hgzb; cases hgzb
  have hagz := allocAt_blocks_ne m bid hle _ _ .rw .stack base (fun _ => .undef) hsz hal hba hgzne
  have hok_g := gzStateLayoutOK_of_init h
  have f11' : readIntField? prog.tags (allocAt m bid hle _ _ .rw .stack base (fun _ => .undef) hsz hal hba)
      (.ptr gw.gzBid 0) "gz_state" "err" = some err := by rw [readIntField?_congr_block prog.tags hagz]; exact f11
  have heof' : readIntField? prog.tags (allocAt m bid hle _ _ .rw .stack base (fun _ => .undef) hsz hal hba)
      (.ptr gw.gzBid 0) "gz_state" "eof" = some eof := by rw [readIntField?_congr_block prog.tags hagz]; exact heof_f
  obtain ⟨he1, he2, herv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f11'
  obtain ⟨hf1, hf2, hfrv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl heof'
  have hsat := ((gzState_to_structAt_empty h ⟨gzb, hagz.trans hgzb, hgzk, hgzp, hgzs, hgza⟩
      (by rw [readField?_congr_block prog.tags hagz]; exact hpath_f)).withField
      (by gz_schema_field_tac : gzStateSchema.field? "err" = some _) herv).withField
      (by gz_schema_field_tac : gzStateSchema.field? "eof" = some _) hfrv
  have hei : (BitVec.ofInt 32 err).toInt = err := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hfi : (BitVec.ofInt 32 eof).toInt = eof := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  obtain ⟨hnb, hblks⟩ := gzAvail_exitMem (m := m) (bid := bid) (hle := hle) (hsz := hsz) (hal := hal) (hba := hba)
    (base := base)
  dsimp only [gzAvailBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzAvailCfg, gzreadTU_fn_gz_avail]
  simp only [List.contains, List.elem, Bool.false_eq_true, ↓reduceIte, String.reduceBEq, List.drop]
  rw [vcStmtListGen_cons_mk]
  refine vcStmt_if_logAnd_pure (P := decide (err ≠ 0)) (Q := decide (err ≠ -5))
    (by unfold vcExprR; gz_read h, hsat, "err"; unfold vcExprR; refine vcBinary_i32_ne ?_
        rw [hei, show (BitVec.ofInt 32 0).toInt = 0 by decide]; exact ⟨rfl, rfl⟩)
    (fun _ => by
      unfold vcExprR; gz_read h, hsat, "err"
      refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) (vcBinary_i32_ne ?_)
      rw [hei, show (BitVec.ofInt 32 (-5)).toInt = -5 by decide]; exact ⟨rfl, rfl⟩)
    (fun hP _ => by
      unfold vcStmtGen
      refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
      dsimp only [SymState.exitFn, List.map]
      exact frozenGzAvailPostE_ext hnb hblks
        (frozenGzAvailPost_id hp0 (Or.inl ⟨by decide, err, f11, of_decide_eq_true hP⟩)))
    (fun hn => ?_)
  have herrok : err = 0 ∨ err = -5 := by
    rcases hn with hn | hn
    · exact Or.inl (by simpa using hn)
    · exact Or.inr (by simpa using hn)
  by_cases he0 : eof = 0
  · subst he0
    exact H bid hle base hba hsz hal (fun e he => by rw [f11] at he; cases he; exact herrok) heof_f
  · rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
    unfold vcExprR; gz_read h, hsat, "eof"; unfold vcExprR; refine vcBinary_i32_eq ?_
    rw [hfi, show (BitVec.ofInt 32 0).toInt = 0 by decide]
    simp only [he0, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine vcBranch_int_eq_zero rfl ?_
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
    refine vcReturn_i32 ?_
    dsimp only [SymState.exitFn, List.map]
    exact frozenGzAvailPostE_ext hnb hblks (frozenGzAvailPost_id hp0 (Or.inr ⟨by decide, eof, heof_f, he0⟩))

theorem gzAvailBodyVC_of_refill {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0))
    (RS : ∀ m os (gw : GzWitness), GzAvailPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      GzAvailRefillVC prog false (gzAvailSpecs L).toContracts gEnv
        (fnEntryPost gzreadTU_fn_gz_avail (FrozenGzAvailPostE prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (RT : ∀ m os (gw : GzWitness), GzAvailPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      GzAvailRefillVC prog true (gzAvailSpecs L).toTermSpecs.toContracts gEnv
        (fnEntryPost gzreadTU_fn_gz_avail (FrozenGzAvailPostE prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid) :
    GzAvailBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) L :=
  ⟨fun m os gw hp => gzAvail_rest h hp (RS m os gw hp), fun m os gw hp hb => gzAvail_rest h hp (RT m os gw hp hb)⟩

end Zlib.Proof
