import Zlib.Proof.Gzread.Api.GetcC
import Zlib.Proof.Gzread.Api.Getc1
import Zlib.Proof.Gzread.Api.Read7

/-! # `gzgetc`: declarations, `if (file == NULL) return -1; state = file;` and the common prefix
(`Zlib.Proof.GzreadApiGetcW1`)

`gzra_getc_body` reduces the body VC of `gzgetc` (stack slot `buf`) to the named tail `GzraGetcTailHyp`
(`if (state->x.have) { … } return gz_read(state, buf, 1) < 1 ? -1 : buf[0];`). -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
  Zlib.Proof.GzreadPub
set_option maxRecDepth 200000

abbrev gzraBufTy : CTy := (CTy.int .u8).array (some 1)

theorem gzra_getc_sz (tags : TypeEnv) : max 1 (sizeofTy tags gzraBufTy) < ptrDiffLimit := by
  rw [sizeofTy_array_some, sizeofTy_int, ptrDiffLimit_val]; decide

theorem gzra_getc_al (tags : TypeEnv) : 0 < max 1 (alignofTy tags gzraBufTy) := by
  rw [alignofTy_array, alignofTy_int]; decide

/-- The memory after the stack slot `buf`. -/
abbrev gzraGetcSlot (tags : TypeEnv) (m : Mem) (bid : BlockId) (hle : m.nextBlock ≤ bid) (base : UInt64)
    (hba : base.toNat % max 1 (alignofTy tags gzraBufTy) = 0) : Mem :=
  allocAt m bid hle (max 1 (sizeofTy tags gzraBufTy)) (max 1 (alignofTy tags gzraBufTy)) .rw .stack base
    (fun _ => .undef) (gzra_getc_sz tags) (gzra_getc_al tags) hba

abbrev gzraGetcStk (bid : BlockId) : Env := [("buf", bid, gzraBufTy)]

/-- Statements of the annotated `gzgetc` body after the prefix. -/
def gzraGetcRest : List AnnStmt :=
  match annotateCStmt gzraGetcCfg gzreadTU_fn_gzgetc.body with
  | .block ss => ss.drop 7
  | _ => []

/-- Named continuation: `gzgetc` after `if (state->again) gz_error(state, Z_OK, NULL);`. -/
def GzraGetcTailHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (k : ContPost) (bid : BlockId) (hle : m.nextBlock ≤ bid)
    (base : UInt64) (hba : base.toNat % max 1 (alignofTy prog.tags gzraBufTy) = 0) (m1 : Mem) (gw1 : GzWitness),
    GzraPreR prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    GzrpUSt prog gEnv m0 os0 (gzraGetcSlot prog.tags m bid hle base hba) os gw m1 os gw1 →
    (∀ b ∈ gw1.ownedList, b ∈ gw.ownedList) →
    GzReadRest prog.tags m1 gw.gzBid →
    (strict = true → os.readBudget.isSome = true) →
    k.onReturn = (fnEntryPost gzreadTU_fn_gzgetc (GzraPostR gzraRetI32 prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0]).onReturn →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzraDirRegs gw.gzBid, stack := gzraGetcStk bid, mem := m1, os := os } gzraGetcRest

/-- `return -1;` before any effect (the slot `buf` is freed by the return). -/
theorem gzra_getc_retNoop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {strict : Bool} {contracts : ContractEnv} {K' : ContPost} {r : RegEnv}
    {m : Mem} {os : OSState} {file : Val} {bid : BlockId} {hle : m.nextBlock ≤ bid} {base : UInt64}
    {hba : base.toNat % max 1 (alignofTy prog.tags gzraBufTy) = 0}
    (hK : K'.onReturn = (fun rv m' os' => GzraPostR gzraRetI32 prog gEnv m0 os0 m os [file] rv m' os')) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K'
      { regs := r, stack := gzraGetcStk bid, mem := gzraGetcSlot prog.tags m bid hle base hba, os := os }
      (.returnStmt (some (CExpr.unary UnOp.neg (CExpr.lit 1)))) := by
  rw [vcStmtGen_returnStmt_some_mk]
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  refine vcReturn_i32 ?_
  rw [hK]
  dsimp only [SymState.exitFn, List.map]
  exact ⟨gzra_post_ext (Nat.le_succ_of_le hle) (gzrd_freeStack_alloc_blocks hle _ _ hba)
    ⟨⟨_, rfl⟩, fun rb h => ⟨rb, h, Nat.le_refl _⟩, id, Or.inl ⟨OSLocalEffect.refl m os, rfl⟩⟩,
    fun _ _ hr => hr.congr_block (gzrd_freeStack_alloc_blocks hle _ _ hba _)⟩

theorem gzra_getc_body {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cE : CallContract}
    (hcE : contracts "gz_error" = some cE) (hsymE : cE.sym = "gz_error") (hretE : cE.retTy = .void)
    (hptE : cE.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hvaE : cE.variadic = false)
    (HE : ∀ m1 os1 args, (strict = true → os1.readBudget.isSome = true) → GzErrorCorePre prog gEnv m0 os0 m1 os1 args →
      cE.pre m1 os1 args ∧ ∀ rv m2 os2, cE.post m1 os1 args rv m2 os2 → GzErrorCorePost prog gEnv m0 os0 m1 os1 args rv m2 os2)
    (HT : GzraGetcTailHyp prog gEnv m0 os0 strict contracts)
    {m : Mem} {os : OSState} {file : Val}
    (hpre : GzraPreR prog gEnv m0 os0 m os [file])
    (hbud : strict = true → os.readBudget.isSome = true) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv gzreadTU_fn_gzgetc.retTy
      (fnEntryPost gzreadTU_fn_gzgetc (GzraPostR gzraRetI32 prog gEnv m0 os0) m os [file])
      (fnEntryState gzreadTU_fn_gzgetc m os [file]) (annotateCStmt gzraGetcCfg gzreadTU_fn_gzgetc.body) := by
  have hpre0 := hpre
  obtain ⟨⟨hlib, f, rest, hargs, hcase⟩, hRst⟩ := hpre
  simp only [List.cons.injEq] at hargs
  obtain ⟨rfl, rfl⟩ := hargs
  have hne : file ≠ .undef := by
    rcases hcase with rfl | ⟨_, rfl, _⟩ <;> exact fun h => Val.noConfusion h
  have HT' := HT
  unfold GzraGetcTailHyp gzraGetcRest at HT'
  dsimp only [gzreadTU_fn_gzgetc, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState,
    fnEntryPost, gzraGetcCfg] at HT' ⊢
  simp only [List.zip, List.zipWith, List.take, List.reverse, List.reverseAux, List.map, List.length] at HT' ⊢
  have e1 : List.elem "buf" ["buf"] = true := by decide
  have e2 : List.elem "state" ["buf"] = false := by decide
  simp only [List.contains, e1, e2, ↓reduceIte, Bool.false_eq_true] at HT' ⊢
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_stackDecl_mk, vcDeclList_stk_none_mk]
  refine ⟨gzra_getc_sz prog.tags, gzra_getc_al prog.tags, rfl, fun bid hle base hba => ?_⟩
  dsimp only
  simp only [vcDeclList_nil_mk]
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  simp only [vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by gz_decls, by gz_decls, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, contPost_normal_mk, vcExprR_binary_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
    decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
    vcVarCont_some, isScalarPlaceTy_typedef, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨hne, ?_⟩
  rw [vcExprR_lit_mk]
  rcases hcase with rfl | ⟨gw, rfl, hinv, hfresh, hsv, hsafe⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) ?_)
    exact gzra_getc_retNoop rfl
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
    refine gzra_assign_state rfl rfl ?_
    simp only [RegEnv.set_cons, string_beq_eq_decide, decide_true, ↓reduceIte]
    have hslot := gzrd_slot (init := fun _ => .undef) hle (gzra_getc_sz prog.tags) (gzra_getc_al prog.tags) hba
    obtain ⟨gblk, hgb, _⟩ := hinv.2.1
    have hag := hslot.agree gw.gzBid (hslot.not_mem_of_some hgb)
    refine gzra_prefix h hcE hsymE hretE hptE hvaE HE rfl rfl rfl (hslot.libGlobalsOk hlib)
      (hslot.mono_gzStateInv hinv) hfresh (hslot.osStrerrorValid hsv) (hsafe.congr_block hag rfl) hbud
      (fun K' hK => gzra_getc_retNoop hK) (fun hmode m1 gw1 St hs hR => ?_)
    have hmode0 : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 := by
      rw [← readIntField?_congr_block prog.tags hag]; exact hmode
    exact HT' m os gw _ bid hle base hba m1 gw1 hpre0 hinv hmode0 St hs (hR ((hRst gw.gzBid rfl).congr_block hag)) hbud rfl

end Zlib.Proof.GzreadApi
