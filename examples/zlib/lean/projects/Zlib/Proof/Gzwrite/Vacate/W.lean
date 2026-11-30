import Zlib.Proof.Gzwrite.Vacate.Move
import Zlib.Proof.Gzwrite.InvRestore
import Zlib.Proof.Gzwrite.Preds

/-! # `gz_vacate` against the corrected `gz_comp` post (`Zlib.Proof.GzwriteVacateW`)

`GzCompPostW` is the frozen `FrozenGzCompPost` plus the `in`-field preservation clause (audit item 13).
`gzVacateSpecW` is the `gz_vacate` field of `FrozenGzwriteSpecs` (frozen `GzVacatePre` / `FrozenGzVacatePost`),
closed except for the `gz_comp` spec parameter `C` (stated against `GzCompPostW`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Callee environment of `gz_vacate` with the corrected `gz_comp`. -/
noncomputable def gzVacateSpecsW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostW prog gEnv m0 os0)) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt)
  | "gz_comp" => some C.spec
  | "memmove" => some (memmoveSpec h.prog_fns_memmove fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])
  | _ => none

/-- Semantic post obligation of `gz_vacate`, against `GzCompPostW`. -/
def GzVacatePostHypW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m os (gw : GzWitness), GzVacatePre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    ∀ sz ib o availIn,
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz →
      readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) →
      readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)) →
      readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn →
      sz < o + availIn → o + availIn ≤ 2 * sz →
      ∀ rv m1 os1, GzCompPostW prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 0] rv m1 os1 →
      ∃ a q blk, GzVacateMid prog m1 gw.gzBid ib sz a q blk ∧
        (a = 0 → ∀ m2, MemMutRange m1 m2 gw.gzBid 136 144 →
          readField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib 0) →
          FrozenGzVacatePost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 0) m2 os1) ∧
        (a ≠ 0 → ∀ m2 m3 blk1, m1.nextBlock ≤ m2.nextBlock → (∀ x, x ≠ ib → m2.blocks x = m1.blocks x) →
          m2.blocks ib = some blk1 →
          BlockWrittenAt blk blk1 0 ((List.range a).map fun i => blk.bytes ((Int64.ofNat q).toInt.toNat + i)) →
          MemMutRange m2 m3 gw.gzBid 136 144 →
          readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib 0) →
          ∀ r : BitVec 32, (r = 1 ∧ sz < a) ∨ (r = 0 ∧ ¬ sz < a) →
          FrozenGzVacatePost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 r) m3 os1)

/-! ## VC wiring (copies of `GzwriteVacateCallVC` / `GzwriteVacateWire` for `GzCompPostW`) -/

theorem gzVacate_main_of_postW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostW prog gEnv m0 os0))
    (P : GzVacatePostHypW prog gEnv m0 os0) :
    GzVacateMainHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzVacateSpecsW h userExt C) := by
  intro m os gw hp sz ib o availIn hsz hin hni hav hgt hle
  have hctr : (gzVacateSpecsW h userExt C).toContracts "gz_comp" = some C.spec.toCallContract := rfl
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
  have hco : Sem.coerceCallArgs m C.spec.paramTys C.spec.variadic
      [(.ptr gw.gzBid 0, CTy.ptr gzStateAnonTy), (Sem.ofIntCast .i32 0, .int .i32)] = some [.ptr gw.gzBid 0, .int .i32 0] := by
    rw [C.paramTys_eq, C.variadic_eq]
    dsimp only [gzwriteTU_fn_gz_comp, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, valIntNum,
      Sem.ofIntCast, IntKind.signed, IntKind.bits, List.map, List.zip, List.length]
    simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]; rfl
  rw [hco]
  dsimp only
  rw [C.pre_eq]
  refine ⟨gzVacate_compPre hp, ?_⟩
  intro rv m1 os1 hpo
  rw [C.post_eq] at hpo
  unfold vcCast
  simp only [vcPureCast?, CTy.unqual, CTy.isVoid, ↓reduceIte]
  obtain ⟨a, q, blk, hmid, F0, F1⟩ := P m os gw hp sz ib o availIn hsz hin hni hav hgt hle rv m1 os1 hpo
  refine gzVacate_tail h hmid F0 (fun ha0 => ?_)
  exact gzVacate_move h (memmoveSpec h.prog_fns_memmove fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])
    rfl rfl rfl rfl rfl rfl rfl hmid ha0 (F1 ha0)

/-- `gz_vacate` from the corrected `gz_comp` spec and the semantic obligation. -/
noncomputable def gzVacateSpecOfPostW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostW prog gEnv m0 os0))
    (P : GzVacatePostHypW prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_vacate
      (GzVacatePre prog gEnv m0 os0) (FrozenGzVacatePost prog gEnv m0 os0) :=
  gzVacateSpec' h userExt (gzVacateSpecsW h userExt C) (gzVacateBodyVC_of_main h _ (gzVacate_main_of_postW h userExt C P))
where
  gzVacateSpec' (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
      (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
      (V : GzVacateBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs) :
      FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_vacate
        (GzVacatePre prog gEnv m0 os0) (FrozenGzVacatePost prog gEnv m0 os0) :=
    gzVacateSpecOfVC h userExt specs {} (gz_vacate_vcFn h specs V)

end Zlib.Proof
