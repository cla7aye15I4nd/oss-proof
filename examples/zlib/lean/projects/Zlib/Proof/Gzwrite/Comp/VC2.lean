import Zlib.Proof.Gzwrite.Comp.VC1
import Zlib.Proof.Gzwrite.Init.Tail

/-! # `gz_comp`, segment 2: top-level assembly and `if (state->size == 0 && gz_init(state) == -1) return -1;`
(`Zlib.Proof.GzwriteCompVC2`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzCompK (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gz : BlockId)
    (flush : BitVec 32) : ContPost :=
  gzwKBlk (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostW prog gEnv m0 os0) m os [.ptr gz 0, .int .i32 flush]) 2

/-- The post-declaration VC of `gz_comp`. -/
def GzCompBodyVC (cfg : AnnConfig) {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) : Prop :=
  ∀ m os (gw : GzWitness) (flush : BitVec 32), GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush] →
    GzCompRestVC cfg prog specs.toContracts gEnv
      (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostW prog gEnv m0 os0) m os [.ptr gw.gzBid 0, .int .i32 flush])
      m os gw.gzBid flush

theorem gz_comp_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler} (cfg : AnnConfig) (hstk : cfg.stkVars = [])
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (V : GzCompBodyVC cfg (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs) :
    vcFn prog zlibPointerConfig specs gzwriteTU_fn_gz_comp
      (annotateCStmt cfg gzwriteTU_fn_gz_comp.body)
      (GzCompPre prog gEnv m0 os0) (GzCompPostW prog gEnv m0 os0) := by
  rw [vcFn_nonVoid rfl rfl rfl]
  intro m os args _ _ hpre
  have hpre0 := hpre
  obtain ⟨gw, flush, rfl, _⟩ := hpre
  rw [vcStmt_eq_vcStmtGen, show prog.fnStatics gzwriteTU_fn_gz_comp.name = [] from h.prog_fnStatics_gz_comp,
    List.nil_append, h.base.globalEnv_eq]
  exact gzComp_decl h hstk (V m os gw flush hpre0)

noncomputable def gzCompSpecOfBody {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (cfg : AnnConfig) (hstk : cfg.stkVars = [])
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (V : GzCompBodyVC cfg (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostW prog gEnv m0 os0) :=
  gzCompSpecOfVC h userExt specs cfg (gz_comp_vcFn h cfg hstk specs V)

/-! ## The entry test -/

theorem vcBinary_u32_lit0_eq_c {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {sz : Nat} (hsz : (BitVec.ofNat 32 sz).toNat = sz) {t1 : CTy} (ht1 : t1.intKind? = some .u32) {T F : Prop}
    (heq : sz = 0 → T) (hne : sz ≠ 0 → F) :
    vcBinary cfg tags m .eq (.int .u32 (BitVec.ofNat 32 sz)) t1 (Sem.ofIntCast .i32 0) (.int .i32)
      (fun v _ => vcBranch v T F) := by
  have hua : IntKind.u32.usualArith IntKind.i32 = .u32 := rfl
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, hsz,
    show (BitVec.ofInt 32 0).toInt = 0 by decide, show (BitVec.ofInt 32 0).toNat = 0 by decide]
  refine ⟨trivial, ?_⟩
  by_cases hc : sz = 0
  · subst hc; simp only [Sem.cmpOrd, beq_self_eq_true, decide_true, ↓reduceIte]; exact vcBranch_int_ne_zero (by decide) (heq rfl)
  · have hne_i : ((sz : Int) == ((0 : Nat) : Int)) = false := beq_false_of_ne (by omega)
    simp only [Sem.cmpOrd, hne_i, Bool.false_eq_true]; exact vcBranch_int_eq_zero rfl (hne hc)

theorem gzComp_entry {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} (cfg : AnnConfig) (hjoins : ∀ i, cfg.joins i = none)
    {PI : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) PI)
    (hPI : ∀ m os args rv m1 os1, PI m os args rv m1 os1 → FrozenGzInitPost prog gEnv m0 os0 m os args rv m1 os1)
    {contracts : ContractEnv} (hctr : contracts "gz_init" = some I.spec.toCallContract)
    {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId} {flush : BitVec 32} {sz : Nat}
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true FieldVals.empty)
    (hsz : readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz)
    (hpreI : sz = 0 → GzInitPre prog gEnv m0 os0 m os [.ptr gz 0])
    (Hret : sz = 0 → ∀ rv m1 os1, PI m os [.ptr gz 0] rv m1 os1 →
      rv = .int .i32 (BitVec.ofInt 32 (-1)) → k.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m1 os1)
    (Hmain : ∀ m1 os1, ((sz ≠ 0 ∧ m1 = m ∧ os1 = os) ∨
        (sz = 0 ∧ ∃ rv, PI m os [.ptr gz 0] rv m1 os1 ∧
          rv ≠ .int .i32 (BitVec.ofInt 32 (-1)))) →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) (gzwKBlk k 2)
        { regs := gzCompRegs gz flush, stack := [], mem := m1, os := os1 } ((gzCompBodyList cfg).drop 4)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) (gzwKBlk k 2)
      { regs := gzCompRegs gz flush, stack := [], mem := m, os := os } ((gzCompBodyList cfg).drop 3) := by
  have hok_g := gzStateLayoutOK_of_init h
  have hsat1 := hsat.withField (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
    (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl hsz).2
  have hsz_lt := readNatField?_u32_lt hok_g rfl (by gz_schema_field_tac) rfl hsz
  have hsz_nat : (BitVec.ofNat 32 sz).toNat = sz := Nat.mod_eq_of_lt hsz_lt
  unfold gzCompBodyList at Hmain ⊢
  dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at Hmain ⊢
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
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzCompRegs]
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
      obtain ⟨⟨_, r, _, _, hrv, _⟩, _⟩ := hPI _ _ _ _ _ _ hpo; exact ⟨r, hrv⟩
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
