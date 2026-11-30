import Zlib.Proof.Gzwrite.Wr.Room

/-! # `gz_write`, segment 6: `if (len < state->size) { small } else { large }  return put;`
(`Zlib.Proof.GzwriteWrBranch`)

`gzww_rest6`: the branch on `len < size` and the final `return put` (`put = len`, coherent step), from the two
branch hypotheses `GzwwBranchHyp true` (small-write `for (;;)`) and `GzwwBranchHyp false` (large-write branch).  Each
branch hypothesis exits normally into `GzwwJoin`: empty stack, `put` unchanged, a coherent step from the entry
witness. -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteApi
set_option maxRecDepth 200000

/-- The `then` branch (`{ for (;;) … }`). -/
def gzwwSmall (L : Nat → Option LoopAnn) : AnnStmt :=
  match gzwwRest6 L with
  | .ifStmt _ t _ :: _ => t
  | _ => .nop

/-- The `else` branch. -/
def gzwwLarge (L : Nat → Option LoopAnn) : AnnStmt :=
  match gzwwRest6 L with
  | .ifStmt _ _ (some f) :: _ => f
  | _ => .nop

/-- The join state after either branch. -/
def GzwwJoin (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gw : GzWitness)
    (len : BitVec 64) (s : SymState) : Prop :=
  s.stack = [] ∧ ∃ (gw' : GzWitness) (b' : Val) (l' : BitVec 64) (rm rt : Val),
    s.regs = gzwwRegs gw.gzBid b' l' len rm rt ∧ FrozenGzWriteStepPost prog gEnv m0 os0 m os gw s.mem s.os gw' ∧
    (GzWriteRest prog.tags m gw.gzBid → GzWriteRest prog.tags s.mem gw.gzBid)

/-- One branch of `if (len < state->size)` (`small = true`: the `for (;;)` copy loop). -/
def GzwwBranchHyp (small : Bool) (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv)
    (L : Nat → Option LoopAnn) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (bufPtr : Val) (len : BitVec 64)
    (m2 : Mem) (os2 : OSState) (gw2 : GzWitness) (xPos : Int) (roomV : Val) (sz : Nat),
    GzWritePreT prog gEnv m0 os0 m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len] → len ≠ 0 →
    GzWriteStepPre prog gEnv m0 os0 m os gw →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m2 os2 gw2 →
    readNatField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "size" = some sz → 0 < sz →
    (if small then len.toNat < sz else sz ≤ len.toNat) →
    readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos →
    0 ≤ xPos → (len.toNat : Int) ≤ 2 ^ 63 - 1 - xPos →
    ∀ k : ContPost, k.onReturn = (fnEntryPost gzwriteTU_fn_gz_write (GzWritePostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, bufPtr, .int .u64 len]).onReturn →
    (∀ s, GzwwJoin prog gEnv m0 os0 m os gw len s → k.normal s) → GzwwTight prog.tags m2 gw.gzBid →
    (GzWriteRest prog.tags m gw.gzBid → GzWriteRest prog.tags m2 gw.gzBid) →
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k
      { regs := gzwwRegs gw.gzBid bufPtr len len roomV .undef, stack := [], mem := m2, os := os2 }
      (if small then gzwwSmall L else gzwwLarge L)

theorem gzww_vcBinary_u64_u32_lt {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec 64} {b : BitVec 32}
    {t1 t2 : CTy} (ht1 : t1.intKind? = some .u64) (ht2 : t2.intKind? = some .u32) {T F : Prop}
    (ht : a.toNat < b.toNat → T) (hf : b.toNat ≤ a.toNat → F) :
    vcBinary cfg tags m .lt (.int .u64 a) t1 (.int .u32 b) t2 (fun v _ => vcBranch v T F) := by
  have hua : IntKind.u64.usualArith IntKind.u32 = .u64 := rfl
  unfold vcBinary; rw [ht1, ht2]; dsimp only [↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, Sem.cmpOrd]
  refine ⟨trivial, ?_⟩
  have e : (BitVec.setWidth 64 b).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := b.isLt; omega)
  rw [e]
  by_cases hc : a.toNat < b.toNat
  · simp only [show decide ((a.toNat : Int) < (b.toNat : Int)) = true from by simpa using hc, ↓reduceIte]
    exact vcBranch_int_ne_zero (by decide) (ht hc)
  · simp only [show decide ((a.toNat : Int) < (b.toNat : Int)) = false from by simpa using hc,
      Bool.false_eq_true, ↓reduceIte]
    exact vcBranch_int_eq_zero rfl (hf (by omega))

theorem gzww_rest6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} (L : Nat → Option LoopAnn)
    (HS : GzwwBranchHyp true prog gEnv m0 os0 contracts L) (HL : GzwwBranchHyp false prog gEnv m0 os0 contracts L) :
    GzwwRest6Hyp prog gEnv m0 os0 contracts L := by
  intro m os gw bufPtr len k m2 os2 gw2 xPos roomV hpre hlen hstep F2 hsz2 hsk2 hpos hx0 hroom hk htight2 hR2
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have F0 := F2
  obtain ⟨⟨_, _, _, hb2, _, hinv2, _, _, _, _, _, _, _, _, _⟩, _⟩ := F0
  have hinv2' := hinv2
  rcases hinv2' with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _⟩
  rw [hb2] at hgz_blk hpath_f
  obtain ⟨sz, f3, hsz0⟩ := hsz2
  have hok_g := gzStateLayoutOK_of_init h
  have hsat1 := (gzState_to_structAt_empty h hgz_blk hpath_f).withField
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
    (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl f3).2
  have hsz_lt := readNatField?_u32_lt hok_g rfl (by gz_schema_field_tac) rfl f3
  have hsz_nat : (BitVec.ofNat IntKind.u32.bits sz).toNat = sz := Nat.mod_eq_of_lt hsz_lt
  -- the join: `return put;`
  have HJ : ∀ s, GzwwJoin prog gEnv m0 os0 m os gw len s →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k s
        [.returnStmt (some (.var "put"))] := by
    rintro ⟨r1, st1, m1, os1⟩ ⟨hst, gw', b', l', rm, rt, hr, Fj, hRj⟩
    dsimp only at hst hr Fj
    subst hst hr
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
    refine vcReturn_int (k := .u64) rfl ?_
    simp only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    dsimp only [SymState.exitFn, freeStack_nil, List.map]
    rw [hk, hfs]
    exact gzww_post_of_step (r := len) hstep Fj (Nat.le_refl _) hRj
  have HS' := HS m os gw bufPtr len m2 os2 gw2 xPos roomV sz hpre hlen hstep F2 f3 hsz0
  have HL' := HL m os gw bufPtr len m2 os2 gw2 xPos roomV sz hpre hlen hstep F2 f3 hsz0
  simp only [↓reduceIte, Bool.false_eq_true] at HS' HL'
  unfold gzwwSmall at HS'
  unfold gzwwLarge at HL'
  dsimp only [gzwwRest6, gzwwCfg, gzwriteTU_fn_gz_write, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop] at HS' HL' ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  gz_read h, hsat1, "size"
  refine gzww_vcBinary_u64_u32_lt rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact HS' (lt_of_lt_of_eq hc hsz_nat) hsk2 hpos hx0 hroom _ hk (fun s hs => HJ s hs) htight2 hR2
  · exact HL' (Nat.le_trans (Nat.le_of_eq hsz_nat.symm) hc) hsk2 hpos hx0 hroom _ hk (fun s hs => HJ s hs) htight2 hR2

end Zlib.Proof.GzwriteWr
