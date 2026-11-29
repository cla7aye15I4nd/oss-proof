import Zlib.Proof.GzreadApiGetcW3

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
  done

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
      cR.pre m1 os1 args ∧ ∀ rv m2 os2, cR.post m1 os1 args rv m2 os2 → FrozenGzReadPostCoh prog gEnv m0 os0 m1 os1 args rv m2 os2) :
    GzraGetcSlowHyp prog gEnv m0 os0 strict contracts := by
  intro m os gw k bid hle base hba m1 gw1 hpre hgw hmode St hsub hbud hk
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
  done

end Zlib.Proof.GzreadApi
