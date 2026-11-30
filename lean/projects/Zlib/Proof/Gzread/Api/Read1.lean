import Zlib.Proof.Gzread.Api.ReadW
import Zlib.Proof.Gzread.Api.Getc1

/-! # `gzread`: the body up to the common prefix (`Zlib.Proof.GzreadApiRead1`)

`gzra_read_body`: declarations, `if (file == NULL) return -1; state = (gz_statep)file;` and the prefix
`gzra_prefix`, leaving the named tail `GzraReadTailHyp` (from `if ((int)len < 0) …` on). -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
  Zlib.Proof.GzreadPub
set_option maxRecDepth 200000

abbrev gzraVoidpTy : CTy := .typedef "voidp" (.ptr .void)

abbrev gzraReadRegs (gz : BlockId) (file buf : Val) (len : BitVec 32) : RegEnv :=
  [("state", .ptr gz 0, gzrdStTy), ("len", .int .u32 len, .int .u32), ("buf", buf, gzraVoidpTy),
    ("file", file, gzraFileTy)]

abbrev gzraRetI32W : List Val → Val → Prop := fun _ rv => ∃ r : BitVec 32, rv = .int .i32 r

/-- `errno` facts at the entry of `gzread` (from `ZlibInv`): its cell is readable, it is a global block, and it
is not the `strerror` buffer. -/
def GzraErrnoOk (m : Mem) (os : OSState) : Prop :=
  ErrnoReadable m os ∧ (∀ eblk, m.blocks os.errnoBlk = some eblk → eblk.kind = .global) ∧
    os.strerrorBlk ≠ some os.errnoBlk

theorem gzra_errnoOk_of_inv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {v : ClientView}
    {owned : BlockSet} {m : Mem} {os : OSState} (hInv : ZlibInv prog gEnv m0 os0 v owned m os) :
    GzraErrnoOk m os := by
  refine ⟨hInv.errnoReadable, fun eblk heb => ?_, fun hs => (hInv.strerrorValid hs).2.2.1 rfl⟩
  obtain ⟨b, hb, _, _, _, hk⟩ := hInv.toBaseInv.errnoValid
  rw [hb] at heb; cases heb; exact hk

/-- Caller facts of `gzread` (from its contract and the `ContractSafe` premises). -/
def GzraReadExtra (prog : Prog) (gEnv : Env) (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ (file buf : Val) (len : BitVec 32), args = [file, buf, .int .u32 len] ∧
    (file = .null ∨ len.toNat = 0 ∨ len.toNat ≥ 1 <<< 31 ∨ Writable m buf len.toNat) ∧
    DisjointFrom buf (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b) ∧
    (∀ gw : GzWitness, file = .ptr gw.gzBid 0 → GzStateInv prog.tags gEnv m gw →
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
      DisjointFrom buf (fun b => b ∈ gw.ownedList)) ∧
    GzraErrnoOk m os

/-- Statements of the annotated `gzread` body after the prefix. -/
def gzraReadRest : List AnnStmt :=
  match annotateCStmt {} gzreadTU_fn_gzread.body with
  | .block ss => ss.drop 6
  | _ => []

/-- Named continuation: `gzread` after `if (state->again) gz_error(state, Z_OK, NULL);`. -/
def GzraReadTailHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (buf : Val) (len : BitVec 32) (gw : GzWitness) (k : ContPost) (m1 : Mem)
    (gw1 : GzWitness),
    GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    GzraReadExtra prog gEnv m os [.ptr gw.gzBid 0, buf, .int .u32 len] →
    GzrpUSt prog gEnv m0 os0 m os gw m1 os gw1 → (∀ b ∈ gw1.ownedList, b ∈ gw.ownedList) →
    (GzReadRest prog.tags m gw.gzBid → GzReadRest prog.tags m1 gw.gzBid) →
    ValScalarTyped gzraVoidpTy buf →
    (strict = true → os.readBudget.isSome = true) →
    k.onReturn = (fnEntryPost gzreadTU_fn_gzread (GzraPostWR gzraRetI32W 0 1 prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, buf, .int .u32 len]).onReturn →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzraReadRegs gw.gzBid (.ptr gw.gzBid 0) buf len, stack := [], mem := m1, os := os } gzraReadRest

theorem gzra_read_body {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cE : CallContract}
    (hcE : contracts "gz_error" = some cE) (hsymE : cE.sym = "gz_error") (hretE : cE.retTy = .void)
    (hptE : cE.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hvaE : cE.variadic = false)
    (HE : ∀ m1 os1 args, (strict = true → os1.readBudget.isSome = true) → GzErrorCorePre prog gEnv m0 os0 m1 os1 args →
      cE.pre m1 os1 args ∧ ∀ rv m2 os2, cE.post m1 os1 args rv m2 os2 → GzErrorCorePost prog gEnv m0 os0 m1 os1 args rv m2 os2)
    (HT : GzraReadTailHyp prog gEnv m0 os0 strict contracts)
    {m : Mem} {os : OSState} {file buf : Val} {len : BitVec 32}
    (hpre : GzraPreWX (GzraReadExtra prog gEnv) 0 prog gEnv m0 os0 m os [file, buf, .int .u32 len])
    (hbufT : ValScalarTyped gzraVoidpTy buf) (hbud : strict = true → os.readBudget.isSome = true) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv gzreadTU_fn_gzread.retTy
      (fnEntryPost gzreadTU_fn_gzread (GzraPostWR gzraRetI32W 0 1 prog gEnv m0 os0) m os [file, buf, .int .u32 len])
      (fnEntryState gzreadTU_fn_gzread m os [file, buf, .int .u32 len]) (annotateCStmt {} gzreadTU_fn_gzread.body) := by
  obtain ⟨hlib, hext, f, hf, hcase⟩ := hpre
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hf
  subst hf
  have hne : file ≠ .undef := by
    rcases hcase with rfl | ⟨_, rfl, _⟩ <;> exact fun h => Val.noConfusion h
  have HT' := HT
  unfold gzraReadRest at HT'
  dsimp only [gzreadTU_fn_gzread, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState,
    fnEntryPost] at HT' ⊢
  simp only [List.zip, List.zipWith, List.take, List.reverse, List.reverseAux, List.map, List.length] at HT' ⊢
  rw [vcStmtGen_block_cons_mk]
  simp only [List.contains, List.elem, Bool.false_eq_true, ↓reduceIte]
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
      K'.onReturn = (fun rv m' os' => GzraPostWR gzraRetI32W 0 1 prog gEnv m0 os0 m os [file, buf, .int .u32 len] rv m' os') →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K'
        { regs := r, stack := [], mem := m, os := os } (.returnStmt (some (CExpr.unary UnOp.neg (CExpr.lit 1)))) := by
    intro K' r hK
    rw [vcStmtGen_returnStmt_some_mk]
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
    refine vcReturn_i32 ?_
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
    exact HT' m os buf len gw _ m1 gw1 hinv hmode hext St hs hR hbufT hbud rfl

end Zlib.Proof.GzreadApi
