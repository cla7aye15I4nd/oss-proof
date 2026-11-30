import Zlib.Proof.Gzwrite.Vacate.Call

/-! # `gz_vacate`, segment 5: the `gz_comp` call statement (`Zlib.Proof.GzwriteVacateCallVC`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- VC of the `gz_vacate` body after `(void)gz_comp(state, Z_NO_FLUSH);`. -/
def GzVacateAfterVC (prog : Prog) (contracts : ContractEnv) (gEnv : Env) (k : ContPost)
    (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) (gzwKBlk k 1)
    { regs := gzVacateRegs gz, stack := [], mem := m, os := os }
    (gzVacateBodyList.drop 4)

/-- The VC after the `gz_comp` call, for every outcome allowed by `FrozenGzCompPost`. -/
def GzVacateAfterHyp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) : Prop :=
  ∀ m os (gw : GzWitness), GzVacatePre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    ∀ sz ib o availIn,
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz →
      readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) →
      readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)) →
      readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn →
      sz < o + availIn → o + availIn ≤ 2 * sz →
      ∀ rv m1 os1, FrozenGzCompPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 0] rv m1 os1 →
      GzVacateAfterVC prog specs.toContracts gEnv
        (fnEntryPost gzwriteTU_fn_gz_vacate (FrozenGzVacatePost prog gEnv m0 os0) m os [.ptr gw.gzBid 0])
        m1 os1 gw.gzBid

theorem coerceCallArgs_gz_comp {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {gEnv : Env} {m0 m : Mem}
    {os0 : OSState}
    (C : FrozenCallSpec prog cfg ext gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (FrozenGzCompPost prog gEnv m0 os0)) (gzBid : BlockId) {stateTy : CTy} :
    Sem.coerceCallArgs m C.spec.paramTys C.spec.variadic
      [(.ptr gzBid 0, stateTy), (Sem.ofIntCast .i32 0, .int .i32)] = some [.ptr gzBid 0, .int .i32 0] := by
  rw [C.paramTys_eq, C.variadic_eq]
  dsimp only [gzwriteTU_fn_gz_comp, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, valIntNum,
    Sem.ofIntCast, IntKind.signed, IntKind.bits, List.map, List.zip, List.length]
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]; rfl

theorem gzVacate_main_of_after {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (FrozenGzCompPost prog gEnv m0 os0))
    (A : GzVacateAfterHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzVacateSpecs h userExt C)) :
    GzVacateMainHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzVacateSpecs h userExt C) := by
  intro m os gw hp sz ib o availIn hsz hin hni hav hgt hle
  have hctr : (gzVacateSpecs h userExt C).toContracts "gz_comp" = some C.spec.toCallContract := rfl
  have hsym : C.spec.sym = "gz_comp" := C.sym_eq
  unfold GzVacateMainVC
  dsimp only [gzVacateBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzwriteTU_fn_gz_vacate]
  simp only [List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_cast_mk, vcExprR_cast_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_comp ?_
  dsimp only [CTy.unqual, fnDefSig]
  rw [hctr]
  dsimp only [CallSpec.toCallContract]
  refine ⟨hsym, C.retTy_eq.symm, by rw [C.paramTys_eq], C.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzVacateRegs]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [coerceCallArgs_gz_comp C gw.gzBid]
  dsimp only
  rw [C.pre_eq]
  refine ⟨gzVacate_compPre hp, ?_⟩
  intro rv m1 os1 hpo
  rw [C.post_eq] at hpo
  unfold vcCast
  simp only [vcPureCast?, CTy.unqual, CTy.isVoid, ↓reduceIte]
  exact A m os gw hp sz ib o availIn hsz hin hni hav hgt hle rv m1 os1 hpo

end Zlib.Proof
