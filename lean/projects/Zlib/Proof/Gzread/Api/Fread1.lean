import Zlib.Proof.Gzread.Api.Read6

/-! # `gzfread`: the body up to the common prefix (`Zlib.Proof.GzreadApiFread1`)

`gzra_fread_body`: declarations, `if (file == NULL) return 0; state = (gz_statep)file;` and the prefix
`gzra_prefix`, leaving the named tail `GzraFreadTailHyp` (from `len = nitems * size;` on). -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
  Zlib.Proof.GzreadPub
set_option maxRecDepth 200000

abbrev gzraSizeTy : CTy := .typedef "z_size_t" (.int .u64)

abbrev gzraFreadRegs (gz : BlockId) (file buf : Val) (lenV : Val) (size nitems : BitVec 64) : RegEnv :=
  [("state", .ptr gz 0, gzrdStTy), ("len", lenV, gzraSizeTy), ("file", file, gzraFileTy),
    ("nitems", .int .u64 nitems, gzraSizeTy), ("size", .int .u64 size, gzraSizeTy), ("buf", buf, gzraVoidpTy)]

abbrev gzraRetU64W : List Val → Val → Prop := fun _ rv => ∃ r : BitVec 64, rv = .int .u64 r

/-- Caller facts of `gzfread` (from its contract and the `ContractSafe` premises). -/
def GzraFreadExtra (prog : Prog) (gEnv : Env) (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ (buf : Val) (size nitems : BitVec 64) (file : Val), args = [buf, .int .u64 size, .int .u64 nitems, file] ∧
    (file = .null ∨ size.toNat * nitems.toNat = 0 ∨ size.toNat * nitems.toNat ≥ 1 <<< 64 ∨
      Writable m buf (size.toNat * nitems.toNat)) ∧
    DisjointFrom buf (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b) ∧
    (∀ gw : GzWitness, file = .ptr gw.gzBid 0 → GzStateInv prog.tags gEnv m gw →
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
      DisjointFrom buf (fun b => b ∈ gw.ownedList))

/-- Statements of the annotated `gzfread` body after the prefix. -/
def gzraFreadRest : List AnnStmt :=
  match annotateCStmt {} gzreadTU_fn_gzfread.body with
  | .block ss => ss.drop 7
  | _ => []

/-- Named continuation: `gzfread` after `if (state->again) gz_error(state, Z_OK, NULL);`. -/
def GzraFreadTailHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (buf : Val) (size nitems : BitVec 64) (gw : GzWitness) (k : ContPost) (m1 : Mem)
    (gw1 : GzWitness),
    GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    GzraFreadExtra prog gEnv m os [buf, .int .u64 size, .int .u64 nitems, .ptr gw.gzBid 0] →
    GzrpUSt prog gEnv m0 os0 m os gw m1 os gw1 → (∀ b ∈ gw1.ownedList, b ∈ gw.ownedList) →
    (GzReadRest prog.tags m gw.gzBid → GzReadRest prog.tags m1 gw.gzBid) →
    ValScalarTyped gzraVoidpTy buf →
    (strict = true → os.readBudget.isSome = true) →
    k.onReturn = (fnEntryPost gzreadTU_fn_gzfread (GzraPostWR gzraRetU64W 3 0 prog gEnv m0 os0) m os
      [buf, .int .u64 size, .int .u64 nitems, .ptr gw.gzBid 0]).onReturn →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzraSizeTy k
      { regs := gzraFreadRegs gw.gzBid (.ptr gw.gzBid 0) buf .undef size nitems, stack := [], mem := m1, os := os }
      gzraFreadRest

theorem gzra_fread_body {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cE : CallContract}
    (hcE : contracts "gz_error" = some cE) (hsymE : cE.sym = "gz_error") (hretE : cE.retTy = .void)
    (hptE : cE.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hvaE : cE.variadic = false)
    (HE : ∀ m1 os1 args, (strict = true → os1.readBudget.isSome = true) → GzErrorCorePre prog gEnv m0 os0 m1 os1 args →
      cE.pre m1 os1 args ∧ ∀ rv m2 os2, cE.post m1 os1 args rv m2 os2 → GzErrorCorePost prog gEnv m0 os0 m1 os1 args rv m2 os2)
    (HT : GzraFreadTailHyp prog gEnv m0 os0 strict contracts)
    {m : Mem} {os : OSState} {file buf : Val} {size nitems : BitVec 64}
    (hpre : GzraPreWX (GzraFreadExtra prog gEnv) 3 prog gEnv m0 os0 m os [buf, .int .u64 size, .int .u64 nitems, file])
    (hbufT : ValScalarTyped gzraVoidpTy buf) (hbud : strict = true → os.readBudget.isSome = true) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv gzreadTU_fn_gzfread.retTy
      (fnEntryPost gzreadTU_fn_gzfread (GzraPostWR gzraRetU64W 3 0 prog gEnv m0 os0) m os
        [buf, .int .u64 size, .int .u64 nitems, file])
      (fnEntryState gzreadTU_fn_gzfread m os [buf, .int .u64 size, .int .u64 nitems, file])
      (annotateCStmt {} gzreadTU_fn_gzfread.body) := by
  obtain ⟨hlib, hext, f, hf, hcase⟩ := hpre
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hf
  subst hf
  have hne : file ≠ .undef := by
    rcases hcase with rfl | ⟨_, rfl, _⟩ <;> exact fun h => Val.noConfusion h
  have HT' := HT
  unfold gzraFreadRest at HT'
  dsimp only [gzreadTU_fn_gzfread, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState,
    fnEntryPost] at HT' ⊢
  simp only [List.zip, List.zipWith, List.take, List.reverse, List.reverseAux, List.map, List.length] at HT' ⊢
  rw [vcStmtGen_block_cons_mk]
  simp only [List.contains, List.elem, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  simp only [vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by gz_decls, by gz_decls, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  simp only [vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by gz_decls, by gz_decls, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, contPost_normal_mk, vcExprR_binary_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
    decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
    vcVarCont_some, isScalarPlaceTy_typedef, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨hne, ?_⟩
  rw [vcExprR_lit_mk]
  have hret0 : ∀ (K' : ContPost) (r : RegEnv),
      K'.onReturn = (fun rv m' os' => GzraPostWR gzraRetU64W 3 0 prog gEnv m0 os0 m os
        [buf, .int .u64 size, .int .u64 nitems, file] rv m' os') →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv gzraSizeTy K'
        { regs := r, stack := [], mem := m, os := os } (.returnStmt (some (CExpr.lit 0))) := by
    intro K' r hK
    rw [vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
    refine vcReturn_int (k := .u64) rfl ?_
    rw [hK]
    simp only [SymState.exitFn_of_stack_nil]
    exact ⟨⟨⟨_, rfl⟩, fun rb h => ⟨rb, h, Nat.le_refl _⟩, id, Or.inl ⟨OSLocalEffect.refl m os, rfl⟩⟩, fun _ _ h => h⟩
  rcases hcase with rfl | ⟨gw, rfl, hinv, hfresh, hsv, hsafe⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) ?_)
    exact hret0 _ _ rfl
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
    refine gzra_assign_state rfl rfl ?_
    simp only [RegEnv.set_cons, string_beq_eq_decide, decide_true, ↓reduceIte]
    refine gzra_prefix h hcE hsymE hretE hptE hvaE HE rfl rfl rfl hlib hinv hfresh hsv hsafe hbud
      (fun K' hK => hret0 K' _ hK) (fun hmode m1 gw1 St hs hR => ?_)
    exact HT' m os buf size nitems gw _ m1 gw1 hinv hmode hext St hs hR hbufT hbud rfl

end Zlib.Proof.GzreadApi
