import Zlib.Proof.Gzwrite.Comp.VC2
import Zlib.Proof.Gzwrite.Zero.Coh

/-! # `gz_zero`, segments 1-2: declarations, top-level `vcFn`, and the `gz_init` entry
(`Zlib.Proof.GzwriteZeroVC1`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzZeroBodyList (cfg : AnnConfig) : List AnnStmt :=
  match annotateCStmt cfg gzwriteTU_fn_gz_zero.body with
  | .block l => l
  | _ => []

/-- Registers after the declarations. -/
abbrev gzZeroRegs (gz : BlockId) : RegEnv :=
  [("strm", .ptr gz 136, gzwStrmTy), ("n", .undef, .int .u32), ("ret", .undef, .int .i32),
   ("first", .undef, .int .i32), ("state", .ptr gz 0, gzwStateTy)]

theorem gzZero_decl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} {contracts : ContractEnv} {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId}
    (hstk : cfg.stkVars = [])
    (H : vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) (gzwKBlk k 1)
      { regs := gzZeroRegs gz, stack := [], mem := m, os := os } ((gzZeroBodyList cfg).drop 3)) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
      (fnEntryState gzwriteTU_fn_gz_zero m os [.ptr gz 0])
      (annotateCStmt cfg gzwriteTU_fn_gz_zero.body) := by
  unfold gzZeroBodyList at H
  dsimp only [gzwriteTU_fn_gz_zero, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState] at H ⊢
  simp only [hstk, List.zip, List.zipWith, List.take, List.reverse, List.reverseAux, List.map, List.length,
    List.drop] at H ⊢
  rw [vcStmtGen_block_cons_mk]
  simp only [List.contains, List.elem, List.any, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
  rw [vcStmtListGen_cons_mk, vcStmtGen_decls_mk]
  simp only [List.map, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨of_eq_true (decl_sz_int _ _), of_eq_true (decl_al_int _ _), rfl,
    of_eq_true (decl_sz_int _ _), of_eq_true (decl_al_int _ _), rfl, ?_⟩
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  first
    | (rw [vcStmtGen_decls_mk]; simp only [List.map, vcDeclList_reg_none_mk, vcDeclList_nil_mk])
    | (rw [vcStmtGen_decl_mk]; simp only [vcDeclList_reg_none_mk, vcDeclList_nil_mk])
  refine ⟨of_eq_true (decl_sz_int _ _), of_eq_true (decl_al_int _ _), rfl, ?_⟩
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_addrOf_mk, vcExprL_paren_mk,
    vcExprL_arrow_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [fieldLayout?_gzStateAnon_of_field h (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)]
  dsimp only
  rw [vcCast_ptr]
  have hpc : vcPureCast? gzwStrmTy.stripConst (Val.ptr gz (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int)))) =
      some (Val.ptr gz (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int)))) := rfl
  rw [hpc]
  dsimp only
  refine ⟨by rw [← sizeofTy_unqual]; exact of_eq_true (decl_sz_ptr _ _),
    by rw [← alignofTy_unqual]; exact of_eq_true (decl_al_ptr _ _), rfl, by simp [ValScalarTyped, CTy.unqual], ?_⟩
  rw [vcBindVal_ptr]
  intro off' hoff'
  subst hoff'
  simp only [vcDeclList_nil_mk]
  exact H

/-- The post-declaration VC of `gz_zero`. -/
def GzZeroBodyVC (cfg : AnnConfig) (Q : Prop) {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) : Prop :=
  ∀ m os (gw : GzWitness), GzZeroPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    vcStmtListGen true prog zlibPointerConfig specs.toContracts gEnv (.int .i32)
      (gzwKBlk (fnEntryPost gzwriteTU_fn_gz_zero (GzwZeroPostCQ Q prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) 1)
      { regs := gzZeroRegs gw.gzBid, stack := [], mem := m, os := os } ((gzZeroBodyList cfg).drop 3)

theorem gz_zero_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler} (cfg : AnnConfig) (Q : Prop) (hstk : cfg.stkVars = [])
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (V : GzZeroBodyVC cfg Q (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs) :
    vcFn prog zlibPointerConfig specs gzwriteTU_fn_gz_zero
      (annotateCStmt cfg gzwriteTU_fn_gz_zero.body)
      (GzZeroPre prog gEnv m0 os0) (GzwZeroPostCQ Q prog gEnv m0 os0) := by
  rw [vcFn_nonVoid rfl rfl rfl]
  intro m os args _ _ hpre
  have hpre0 := hpre
  obtain ⟨gw, rfl, _⟩ := hpre
  rw [vcStmt_eq_vcStmtGen, show prog.fnStatics gzwriteTU_fn_gz_zero.name = [] from h.prog_fnStatics_gz_zero,
    List.nil_append, h.base.globalEnv_eq]
  exact gzZero_decl h hstk (V m os gw hpre0)

theorem gzZero_entry {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} (cfg : AnnConfig) (hjoins : ∀ i, cfg.joins i = none)
    {PI : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) PI)
    (hPI : ∀ m os args rv m1 os1, PI m os args rv m1 os1 → FrozenGzInitPostC0 prog gEnv m0 os0 m os args rv m1 os1)
    {contracts : ContractEnv} (hctr : contracts "gz_init" = some I.spec.toCallContract)
    {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId} {sz : Nat}
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true FieldVals.empty)
    (hsz : readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz)
    (hpreI : sz = 0 → GzInitPre prog gEnv m0 os0 m os [.ptr gz 0])
    (Hret : sz = 0 → ∀ rv m1 os1, PI m os [.ptr gz 0] rv m1 os1 →
      rv = .int .i32 (BitVec.ofInt 32 (-1)) → k.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m1 os1)
    (Hmain : ∀ m1 os1, ((sz ≠ 0 ∧ m1 = m ∧ os1 = os) ∨
        (sz = 0 ∧ ∃ rv, PI m os [.ptr gz 0] rv m1 os1 ∧
          rv ≠ .int .i32 (BitVec.ofInt 32 (-1)))) →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) (gzwKBlk k 1)
        { regs := gzZeroRegs gz, stack := [], mem := m1, os := os1 } ((gzZeroBodyList cfg).drop 4)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) (gzwKBlk k 1)
      { regs := gzZeroRegs gz, stack := [], mem := m, os := os } ((gzZeroBodyList cfg).drop 3) := by
  have hok_g := gzStateLayoutOK_of_init h
  have hsat1 := hsat.withField (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
    (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl hsz).2
  have hsz_lt := readNatField?_u32_lt hok_g rfl (by gz_schema_field_tac) rfl hsz
  have hsz_nat : (BitVec.ofNat 32 sz).toNat = sz := Nat.mod_eq_of_lt hsz_lt
  unfold gzZeroBodyList at Hmain ⊢
  dsimp only [gzwriteTU_fn_gz_zero, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at Hmain ⊢
  simp only [List.drop, hjoins] at Hmain ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
  gz_read h, hsat1, "size"
  rw [vcExprR_lit_mk]
  refine vcBinary_u32_lit0_eq_c hsz_nat rfl (fun hs0 => ?_) (fun hs0 => ?_)
  · subst hs0
    rw [vcExprR_binary_mk, vcExprR_call_mk]
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_init ?_
    dsimp only [CTy.unqual, fnDefSig]
    rw [hctr]
    dsimp only [CallSpec.toCallContract]
    refine ⟨I.sym_eq, I.retTy_eq.symm, by rw [I.paramTys_eq], I.variadic_eq.symm, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzZeroRegs]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, CTy.decay]
    have hco : Sem.coerceCallArgs m I.spec.paramTys I.spec.variadic [(.ptr gz 0, CTy.ptr gzStateAnonTy)] =
        some [.ptr gz 0] := by
      rw [I.paramTys_eq, I.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨gz, 0, rfl⟩)
    rw [hco]
    dsimp only
    rw [I.pre_eq]
    refine ⟨hpreI rfl, fun rv m1 os1 hpo => ?_⟩
    rw [I.post_eq] at hpo
    obtain ⟨r, hrv⟩ : ∃ r : BitVec 32, rv = .int .i32 r := by
      obtain ⟨⟨⟨_, r, _, _, hrv, _⟩, _⟩, _⟩ := hPI _ _ _ _ _ _ hpo; exact ⟨r, hrv⟩
    subst hrv
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
    rw [I.retTy_eq]
    refine vcBinary_i32_eq (a := (r : BitVec IntKind.i32.bits)) (b := BitVec.ofInt IntKind.i32.bits (-1)) ?_
    by_cases hr : r = BitVec.ofInt 32 (-1)
    · subst hr
      simp only [decide_true, ↓reduceIte]
      refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_)
      rw [vcStmtGen_returnStmt_some_mk]
      refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
      refine vcReturn_int rfl ?_
      dsimp only [gzwKBlk, SymState.exitFn, freeStack_nil]
      exact Hret rfl _ m1 os1 hpo rfl
    · have hne : decide (r.toInt = (BitVec.ofInt 32 (-1)).toInt) = false := by
        simp only [decide_eq_false_iff_not]; intro he; exact hr (BitVec.eq_of_toInt_eq he)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_)
      exact Hmain m1 os1 (Or.inr ⟨rfl, _, hpo, fun he => hr (by cases he; rfl)⟩)
  · exact vcBranch_int_eq_zero rfl (Hmain m os (Or.inl ⟨hs0, rfl, rfl⟩))

end Zlib.Proof
