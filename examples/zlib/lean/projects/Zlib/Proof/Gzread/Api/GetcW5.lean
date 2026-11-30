import Zlib.Proof.Gzread.Api.GetcW3

/-! # `gzgetc`: the slow path `return gz_read(state, buf, 1) < 1 ? -1 : buf[0];` (`Zlib.Proof.GzreadApiGetcW5`) -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
  Zlib.Proof.GzreadPub
set_option maxRecDepth 200000

theorem gzra_vcBinary_u64_i32_lt {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec 64}
    {t1 : CTy} (ht1 : t1.intKind? = some .u64) {T F : Prop}
    (ht : a.toNat = 0 → T) (hf : a.toNat ≠ 0 → F) :
    vcBinary cfg tags m .lt (.int .u64 a) t1 (Sem.ofIntCast .i32 1) (.int .i32) (fun v _ => vcBranch v T F) := by
  have hua : IntKind.u64.usualArith IntKind.i32 = .u64 := rfl
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, Sem.cmpOrd]
  refine ⟨trivial, ?_⟩
  have e1 : (BitVec.ofInt 64 (a.toNat : Int)).toNat = a.toNat := by
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt a.isLt
  have e2 : (BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat = 1 := by decide
  rw [e1, e2]
  by_cases hc : a.toNat = 0
  · simp only [hc]
    refine vcBranch_int_ne_zero ?_ (ht hc)
    first
    | decide
    | (simp; decide)
  · have hlt : ¬ (((a.toNat : Nat) : Int) < ((1 : Nat) : Int)) := by omega
    first
    | (rw [decide_eq_false hlt]; exact vcBranch_int_eq_zero rfl (hf hc))
    | (simp only [decide_eq_false hlt]; exact vcBranch_int_eq_zero rfl (hf hc))
    | (simp only [hlt, decide_false]; exact vcBranch_int_eq_zero rfl (hf hc))

theorem gzra_coerce_getcRead {m : Mem} (gz b : BlockId) :
    Sem.coerceCallArgs m (gzreadTU_fn_gz_read.params.map (·.ty)) false
      [(.ptr gz 0, gzStateAnonTy.ptr), (.ptr b 0, (CTy.int .u8).ptr), (Sem.ofIntCast .i32 1, .int .i32)] =
      some [.ptr gz 0, .ptr b 0, .int .u64 1] := by
  have h1 : Sem.castVal m (.typedef "gz_statep" (.ptr gzStateAnonTy)) (.ptr gz 0) = some (.ptr gz 0) :=
    (vst_ptr (ty := .typedef "gz_statep" (.ptr gzStateAnonTy)) gz 0).castVal_self m
  have h2 : Sem.castVal m gzraVoidpTy (.ptr b 0) = some (.ptr b 0) := (vst_ptr (ty := gzraVoidpTy) b 0).castVal_self m
  have h3 : Sem.castVal m (.typedef "z_size_t" (.int .u64)) (Sem.ofIntCast .i32 1) = some (.int .u64 1) := by
    first
    | rfl
    | decide
    | (simp [Sem.castVal, CTy.unqual, IntKind.signed, Sem.ofIntCast, IntKind.bits]; done)
    | (simp [Sem.castVal, CTy.unqual, IntKind.signed, Sem.ofIntCast, IntKind.bits]; rfl)
  dsimp only [gzreadTU_fn_gz_read, Sem.coerceCallArgs, CTy.isVoid, Bool.false_eq_true, ↓reduceIte, guard,
    Nat.reduceAdd, beq_self_eq_true, List.length, List.zip, List.zipWith, List.map, List.mapM, List.mapM.loop,
    List.reverse, List.reverseAux, bind, Option.bind, pure, Pure.pure, List.take, List.drop]
  rw [h1, h2, h3]; rfl

theorem gzra_evalPtrAdd_u8_zero {tags : TypeEnv} {m : Mem} {b : BlockId} :
    Sem.evalPtrAdd zlibPointerConfig tags m (.ptr b 0) (.int .u8) 0 = some (.ptr b 0) := by
  unfold Sem.evalPtrAdd
  simp [zlibPointerConfig]

/-- A block fresh at entry is apart from the gz handle, `errno` and the `strerror` buffer. -/
theorem gzra_fresh_apart {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {gw : GzWitness} {bid : BlockId} (hle : m.nextBlock ≤ bid)
    (hpre : GzraPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0]) (hgw : GzStateInv prog.tags gEnv m gw) :
    bid ∉ gw.ownedList ∧ bid ≠ os.errnoBlk ∧ os.strerrorBlk ≠ some bid := by
  have hf := m.fresh bid hle
  obtain ⟨hlib, f, rest, hargs, hcase⟩ := hpre
  refine ⟨fun hb => ?_, fun he => ?_, fun hs => ?_⟩
  · obtain ⟨blk, h1, _⟩ := hgw.owned_heap bid hb; rw [hf] at h1; cases h1
  · obtain ⟨blk, h1, _⟩ := hlib.2.2.errnoValid; rw [← he, hf] at h1; cases h1
  · simp only [List.cons.injEq] at hargs
    obtain ⟨rfl, -⟩ := hargs
    rcases hcase with h0 | ⟨gw', _, _, _, hsv, _⟩
    · cases h0
    · obtain ⟨_, _, _, blk, h1, _⟩ := hsv bid hs; rw [hf] at h1; cases h1

theorem gzra_getc_slow {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cR : CallContract}
    (hcR : contracts "gz_read" = some cR) (hsymR : cR.sym = "gz_read") (hretR : cR.retTy = gzreadTU_fn_gz_read.retTy)
    (hptR : cR.paramTys = gzreadTU_fn_gz_read.params.map (·.ty)) (hvaR : cR.variadic = false)
    (HR : ∀ m1 os1 args, (strict = true → os1.readBudget.isSome = true) → GzReadPre prog gEnv m0 os0 m1 os1 args →
      cR.pre m1 os1 args ∧ ∀ rv m2 os2, cR.post m1 os1 args rv m2 os2 → FrozenGzReadPostCohSH prog gEnv m0 os0 m1 os1 args rv m2 os2) :
    GzraGetcSlowHyp prog gEnv m0 os0 strict contracts := by
  intro m os gw k bid hle base hba m1 gw1 hpre hgw hmode St hsub hR1 hbud hk
  unfold gzraGetcSlow gzraGetcRest
  dsimp only [gzreadTU_fn_gzgetc, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzraGetcCfg, List.drop]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_cond_mk, vcExprR_binary_mk, vcExprR_call_mk]
  unfold vcExprR
  dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
  refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_read ?_
  (try dsimp only [CTy.unqual]); rw [hcR]
  refine ⟨hsymR, hretR.symm, by rw [hptR], hvaR.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_none]
  dsimp only [List.lookup, String.reduceBEq, ↓reduceIte, vcReadHeapPlace, CTy.unqual, CTy.decay]
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [hptR, hvaR, gzra_coerce_getcRead gw.gzBid bid]
  dsimp only
  have hg1 : gw1.gzBid = gw.gzBid := St.2.2.2.1
  obtain ⟨hO, hE, hS⟩ := gzra_fresh_apart hle hpre.1 hgw
  have hbS := allocAt_blocks_eq m bid hle _ _ .rw .stack base (fun _ => .undef) (gzra_getc_sz prog.tags)
    (gzra_getc_al prog.tags) hba
  have hslot := gzrd_slot (init := fun _ => .undef) hle (gzra_getc_sz prog.tags) (gzra_getc_al prog.tags) hba
  have hfp := St.2.1.1.2.2.2.2.2.2.2.2.2.2.1
  have heq1 : m1.blocks bid = (gzraGetcSlot prog.tags m bid hle base hba).blocks bid :=
    hfp.1 bid (by rw [hbS]; rfl) (fun hbad => by
      rcases hbad with h1 | h1 | h1 | h1 | h1 | h1
      all_goals (first | exact hO h1 | exact hO (hsub _ h1) | exact h1 | exact hE h1 | exact hE h1.symm | exact hS h1 | exact hS h1.symm))
  rw [hbS] at heq1
  have hwr1 : (1 : BitVec 64).toNat = 0 ∨ Writable m1 (.ptr bid 0) (1 : BitVec 64).toNat :=
    Or.inr ⟨bid, 0, _, rfl, heq1, rfl, by
      simp only [Mem.inBounds, Bool.and_eq_true, decide_eq_true_eq]
      have h0 : (Int64.toInt 0).toNat = 0 := by decide
      have h1 : (1 : BitVec 64).toNat = 1 := rfl
      have hm := Nat.le_max_left 1 (sizeofTy prog.tags gzraBufTy)
      refine ⟨by decide, ?_⟩
      rw [h0, h1]; omega⟩
  have hdj1 : DisjointFrom (.ptr bid 0) (fun b => b ∈ gw1.ownedList ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b) :=
    fun b hb hbad => by
      simp only [PtrBlock, Option.some.injEq] at hb; subst hb
      rcases hbad with h1 | h1 | h1
      · exact hO (hsub _ h1)
      · exact hE h1
      · exact hS h1
  have hpreR : GzReadPre prog gEnv m0 os0 m1 os [.ptr gw.gzBid 0, .ptr bid 0, .int .u64 1] :=
    ⟨gw1, .ptr bid 0, 1, by rw [hg1], St.1, hwr1, hdj1⟩
  refine ⟨(HR _ _ _ hbud hpreR).1, fun rv m2 os2 hpo => ?_⟩
  have hpoSH := (HR _ _ _ hbud hpreR).2 rv m2 os2 hpo
  have hpo' := hpoSH.1
  obtain ⟨r, gw2, hrv, hrle, hinvI, hrd, hpres, hb1, hb2, F2⟩ := hpo' gw1 (.ptr bid 0) 1 (by rw [hg1]) St.1
  subst hrv
  rw [vcExprR_lit_mk]
  have hown : ∀ b ∈ gw.ownedList, ((gzraGetcSlot prog.tags m bid hle base hba).blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hgw.owned_heap b hb
    rw [hslot.agree b (fun hm => by simp only [List.mem_singleton] at hm; subst hm; exact hO hb), h1]; rfl
  have FT := gzrd_frozenStep_mono (Y := fun b => b = bid) (fun b hb => hb.elim False.elim (fun h => by
    have h2 := h.2; simp only [PtrBlock, Option.some.injEq] at h2; exact h2.symm)) (gzrd_frozenStep_trans hown St.2.1 F2)
  have hinvR := hinvI St.2.2.1
  obtain ⟨blk2, hb2m, _, _, _, hk2, _⟩ := (hpres bid 0 rfl).1 _ heq1
  have hstk : ∃ b0, m2.blocks bid = some b0 ∧ b0.kind = .stack := ⟨blk2, hb2m, hk2⟩
  have hB1 : ∀ rb, os.readBudget = some rb → ∃ rb', os2.readBudget = some rb' ∧ rb' ≤ rb := fun rb h =>
    let ⟨rb1, h1, l1⟩ := St.2.2.2.2.1 rb h; let ⟨rb2, h2, l2⟩ := hb1 rb1 h1; ⟨rb2, h2, Nat.le_trans l2 l1⟩
  have hB2 : os.readBudget.isSome = true → os2.readBudget.isSome = true := fun h => hb2 (St.2.2.2.2.2 h)
  have hrl : r.toNat ≤ 1 := hrle
  refine gzra_vcBinary_u64_i32_lt (by rw [hretR]; rfl) (fun hr0 => ?_) (fun hr0 => ?_)
  · refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
    refine vcReturn_i32 ?_
    rw [hk]
    dsimp only [SymState.exitFn, List.map, fnEntryPost]
    exact gzra_getc_retStep hslot hpre.1.1 hgw hmode FT hinvR (hpoSH.2 gw.gzBid (.ptr bid 0) 1 rfl hR1) hstk hB1 hB2 _
  · rw [vcExprR_index_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_none]
    dsimp only [List.lookup, String.reduceBEq, ↓reduceIte, vcReadHeapPlace, CTy.unqual, CTy.decay]
    rw [vcExprR_lit_mk]
    dsimp only [CTy.unqual]
    have hv0 : Sem.valAsInt? (Sem.ofIntCast .i32 0) = some (.i32, 0) := by first | rfl | decide
    rw [hv0]
    dsimp only
    rw [gzra_evalPtrAdd_u8_zero]
    dsimp only [CTy.unqual]
    obtain ⟨bb, off, blk, hpe, hbm, hin, hby⟩ := hrd.resolve_left hr0
    simp only [Val.ptr.injEq] at hpe
    obtain ⟨rfl, rfl⟩ := hpe
    have hr1 : r.toNat = 1 := Nat.le_antisymm hrl (Nat.pos_of_ne_zero hr0)
    rw [hr1] at hin
    obtain ⟨u, hu⟩ := hby 0 (by omega)
    obtain ⟨bv, hrdv⟩ := gzra_readVal_u8_of_byte (tags := prog.tags) hbm (by decide) hin hu
    refine ⟨rfl, ⟨blk, hbm⟩, fun p hp => absurd hp List.not_mem_nil, ?_⟩
    rw [hrdv]
    dsimp only
    refine vcReturn_int (k := .i32) rfl ?_
    rw [hk]
    dsimp only [SymState.exitFn, List.map, fnEntryPost]
    exact gzra_getc_retStep hslot hpre.1.1 hgw hmode FT hinvR (hpoSH.2 gw.gzBid (.ptr bid 0) 1 rfl hR1) hstk hB1 hB2 _

end Zlib.Proof.GzreadApi
