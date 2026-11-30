import Zlib.Proof.Deflate.Reset.KeepBlock

/-!
# `deflateResetKeep` body: `_tr_init(s); s->matches = matches;` (`Zlib.Proof.DeflateResetKeepTrInit`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

local macro "lk_simp" : tactic => `(tactic|
  simp only [List.lookup, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "set_simp" : tactic => `(tactic|
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "rd_arrow " hs:term " , " hv:term : tactic => `(tactic| (
  apply sh1_vcExprR_arrow $hs
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  focus (intro _p _hp; cases _hp)
  focus exact $hv))

local macro "wr_arrow " hs:term : tactic => `(tactic| (
  apply sh1_vcExprDiscard_assign_arrow $hs
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide))

local macro "cast_tac" : tactic => `(tactic|
  first
  | rfl
  | (simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed, IntKind.bits, valIntNum, BitVec.ofInt_ofNat,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl)
  | (simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]))

local macro "typed_tac" : tactic => `(tactic|
  (simp only [ValScalarTyped, CTy.unqual]
   first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inl trivial | exact Or.inr ⟨_, _, rfl⟩ | exact True.intro))

set_option hygiene false in
local macro "rk_eq1 " sh:term " , " fld:term : tactic => `(tactic| (
  apply RKH.vc_eq1 $sh $fld
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (first
    | (intro _ hp; cases hp; done)
    | (intro _p _hp; simp only [List.mem_singleton] at _hp; subst _hp; dsimp only; right; right
       rw [mh_off_dr hsoff0 hsoffhi (by decide), mh_off_dr hsoff0 hsoffhi (by decide)]; omega))
  focus exact hsoff0
  focus decide
  focus cast_tac
  focus typed_tac))

local macro "rk_eq2 " sh:term " , " fld:term : tactic => `(tactic| (
  apply RKH.vc_eq2 $sh $fld
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (first
    | (intro _ hp; cases hp; done)
    | (intro _p _hp; simp only [List.mem_singleton] at _hp; subst _hp; dsimp only; right; decide))
  focus decide
  focus cast_tac
  focus typed_tac))

local macro "rl_simp" : tactic => `(tactic|
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])


local macro "rl_simp" : tactic => `(tactic|
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "rl_simp" : tactic => `(tactic|
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "rl_simp" : tactic => `(tactic|
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

theorem rkSeg5_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : RKSeg5 h userExt := by
  intro m mc mA os sb soff dw v1 v2 w1 w2 w0 wv st mv kB pa hkB
  let ftr := Zlib.Proof.TreesBuild.trInitSpec h userExt
  have hsym_tr : ftr.spec.sym = "_tr_init" := ftr.sym_eq
  have hctr_tr : (deflateResetKeepSpecs h userExt).toContracts "_tr_init" = some ftr.spec.toCallContract := by
    dsimp only [deflateResetKeepSpecs]
    rw [SpecEnv.toContracts_apply, ← hsym_tr, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hsb' : sb ≠ dw.stBid := fun e => pa.sbn (e ▸ by simp [DeflateWitness.ownedList])
  have hsrw : ∃ blk, mc.blocks sb = some blk ∧ blk.perm = .rw := by
    rcases pa.tc with ⟨_, _, sblk, hp, hsblk, hperm, _⟩; cases hp; exact ⟨sblk, (pa.mu.2 sb).trans hsblk, hperm⟩
  have hstrw : ∃ blk, mc.blocks dw.stBid = some blk ∧ blk.perm = .rw := by
    obtain ⟨b0, hb0, _, hp0, _⟩ := pa.alloc.2.1.2.2.2.1; exact ⟨b0, (pa.mu.2 _).trans hb0, hp0⟩
  have hlibA := pa.rk.libGlobalsOk pa.libc hsrw hstrw
  have hheapA : HeapRwBlock mA dw.stBid 5968 8 := by
    obtain ⟨b0, hb0, hk0, hp0, hsz0, hal0⟩ := pa.alloc.2.1.2.2.2.1
    obtain ⟨b1, hb1, hm, _⟩ := pa.rk.sh.eff.2.2.2.1 dw.stBid b0 ((pa.mu.2 _).trans hb0)
      (Or.inl ⟨_, .tail _ (.head _), rfl⟩) id
    exact ⟨b1, hb1, hm.2.2.2.1.trans hk0, hm.2.2.1.trans hp0, hm.1 ▸ hsz0, hm.2.1 ▸ hal0⟩
  rw [rkBlockTail]; dsimp only [rkMatchesRegs, rkRegs]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl (by decide) (by decide) h.prog_fnProtos__tr_init ?_
  dsimp only [CTy.unqual]; rw [hctr_tr]; dsimp only [CallSpec.toCallContract]
  refine ⟨hsym_tr, ftr.retTy_eq.symm, by rw [ftr.paramTys_eq], ftr.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  rl_simp
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, CTy.decay]
  have hco : Sem.coerceCallArgs mA ftr.spec.paramTys ftr.spec.variadic
      [(.ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))] = some [.ptr dw.stBid 0] := by
    rw [ftr.paramTys_eq, ftr.variadic_eq]
    exact coerceCallArgs_singleton_scalar (Or.inr ⟨_, _, rfl⟩)
  rw [hco]; dsimp only; rw [ftr.pre_eq]
  refine ⟨⟨hlibA, .ptr dw.stBid 0, dw.stBid, rfl, rfl, hheapA, pa.rk.sh.s2.toTypedCell⟩, ?_⟩
  intro rv mB osB hpo
  rw [ftr.post_eq] at hpo
  have hrv : rv = .void := hpo.1.1
  have hosB : osB = os := hpo.1.2.1
  subst hrv hosB
  have hpo' := hpo
  obtain ⟨_, sPtrL, stL, hargsL, hspL, heffB⟩ := hpo
  have hstL : stL = dw.stBid := by
    rw [hspL] at hargsL; injection hargsL with e; injection e with e1; exact e1.symm
  subst hstL
  have hsbB : mB.blocks sb = mA.blocks sb := by
    obtain ⟨b0, hb0⟩ := pa.rk.sh.s1.blk_some
    exact heffB.2.2.1 sb (by simp [hb0]) (fun ht => touchesBlock_nil _ ht) hsb' id
  have hstmeta : PreservesBlockMeta mA mB dw.stBid := fun blk hb => by
    obtain ⟨blk', hb', hm, _⟩ := heffB.2.2.2.1 dw.stBid blk hb (Or.inr rfl) id
    exact ⟨blk', hb', hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩
  have htcB := typedCell_of_meta_dr hstmeta pa.rk.sh.s2.toTypedCell
  have hs2B : StructAt prog.tags mB dw.stBid 0 internalStateSchema true FieldVals.empty :=
    TypedCell.to_structAt_empty (internalStateLayoutOK_of_init h) htcB
  have rkB := RKH.init (os := osB) hsb' (pa.rk.sh.s1.of_blocks_eq hsbB) hs2B
  -- `s->matches = matches;`
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  wr_arrow rkB.sh.s2
  unfold vcExprR
  rl_simp
  dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  apply RKH.vc_eq2 rkB "matches"
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (intro _ hp; cases hp; done)
  focus decide
  focus exact vcPureCast_u32_self mv
  focus typed_tac
  intro mF rkF
  dsimp only
  exact hkB mB mF _ _ hpo' rkF
    (by intro x hx; simp only [List.mem_singleton] at hx; exact hx) (FieldVals.set_self _ _ _)

end Zlib.Proof
