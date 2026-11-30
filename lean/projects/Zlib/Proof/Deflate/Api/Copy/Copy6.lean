import Zlib.Proof.Deflate.Api.Copy.Copy5

/-!
# `deflateCopy` failure path: one `TRY_FREE(source, ds->fld)` (`Zlib.Proof.DeflateApiCopy6`)
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem dcSpecs_zcf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (dcSpecs h userExt).toContracts "zcfree" = some (zcfreeCallSpec (userExt := userExt) h.base).toCallContract := by
  dsimp only [dcSpecs]
  rw [SpecEnv.toContracts_apply,
    Zlib.Proof.SpecEnv.insert_ne _ _ (by show "zcfree" ≠ "memcpy"; decide),
    ← (show (zcfreeCallSpec (userExt := userExt) h.base).sym = "zcfree" from rfl), Zlib.Proof.SpecEnv.insert_self]
  rfl

def dcTryFreeAnn (fld : String) : AnnStmt :=
  .block [.ifStmt ((CExpr.var "ds").arrow fld)
    (.expr (((CExpr.var "source").paren.arrow "zfree").paren.deref.paren.call
      [(CExpr.var "source").paren.arrow "opaque",
       CExpr.cast (CTy.typedef "voidpf" CTy.void.ptr) ((CExpr.var "ds").arrow fld).paren])) none]

def dcRegs (stBid cBid sb : BlockId) (soff : Int64) (db : BlockId) (doff : Int64) : RegEnv :=
  [("ss", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
   ("ds", .ptr cBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
   ("source", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))),
   ("dest", .ptr db doff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]

set_option maxHeartbeats 12000000 in
theorem dc_tryfree {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {k : ContPost} {r1 : AnnStmt} {rs : List AnnStmt} {mc m : Mem} {os : OSState}
    {stBid cBid sb db : BlockId} {soff doff : Int64}
    {vals : FieldVals} {fld : String} {fd : FieldDesc} {v op0 : Val} {live : List Val}
    (hsA : StructAt prog.tags m cBid 0 internalStateSchema true vals)
    (hf : internalStateSchema.field? fld = some fd) (hna : isNonAggRvalTy fd.ty = true)
    (hv : vals fld = some v) (hvv : v = .null ∨ ∃ b, v = .ptr b 0)
    (hl : DCLive mc m cBid (v :: live))
    (hzf : readField? prog.tags m (.ptr sb soff) "z_stream_s" "zfree" = some (.fnPtr "zcfree"))
    (hop : readField? prog.tags m (.ptr sb soff) "z_stream_s" "opaque" = some op0)
    (hop_ok : op0 = .null ∨ ∃ ob ooff, op0 = .ptr ob ooff)
    (hcont : ∀ m', DCLive mc m' cBid live → (∀ x, v ≠ .ptr x 0 → m'.blocks x = m.blocks x) →
      m.nextBlock ≤ m'.nextBlock →
      vcStmtListGen true prog zlibPointerConfig (dcSpecs h userExt).toContracts gEnv (.int .i32) k
        { regs := dcRegs stBid cBid sb soff db doff, stack := [], mem := m', os := os } (r1 :: rs)) :
    vcStmtListGen true prog zlibPointerConfig (dcSpecs h userExt).toContracts gEnv (.int .i32) k
      { regs := dcRegs stBid cBid sb soff db doff, stack := [], mem := m, os := os }
      (dcTryFreeAnn fld :: r1 :: rs) := by
  have hok_s := zStreamLayoutOK_of_init h
  rw [vcStmtListGen_cons_mk]
  dsimp only [dcTryFreeAnn]
  rw [vcStmtGen_block_cons_mk]
  refine vcStmtListGen_if_join (fun s' => s'.regs = dcRegs stBid cBid sb soff db doff ∧ s'.stack = [] ∧ s'.os = os ∧
    DCLive mc s'.mem cBid live ∧ (∀ x, v ≠ .ptr x 0 → s'.mem.blocks x = m.blocks x) ∧
    m.nextBlock ≤ s'.mem.nextBlock) ?_ ?_
  · refine vcExprR_arrow_var_structAt (x := "ds") (fld := fld) rfl (by decide) List.not_mem_nil rfl rfl hsA hf hna
      (fun _ hp => by cases hp) hv ?_
    rcases hvv with rfl | ⟨b, rfl⟩
    · rw [vcBranch_null]
      refine ⟨False.elim, fun _ => ⟨rfl, rfl, rfl, hl.free (Or.inl ⟨rfl, ROExt.refl _, fun _ => rfl⟩), fun _ _ => rfl, Nat.le_refl _⟩⟩
    · rw [vcBranch_ptr]
      refine ⟨fun _ => ?_, fun hc => absurd trivial hc⟩
      rw [vcStmtGen_expr_mk]
      dapi_steps
      rw [vcExprR_arrow_paren]
      refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
        (by zlib_schema_field_tac) (by decide) hzf ?_
      dsimp only [CTy.decay, CTy.unqual]
      change match (dcSpecs h userExt).toContracts "zcfree" with | none => False | some spec => _
      rw [dcSpecs_zcf]; dsimp only [CallSpec.toCallContract]
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      unfold vcCallArgs; rw [vcExprR_arrow_paren]
      refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
        (by zlib_schema_field_tac) (by decide) hop ?_
      unfold vcCallArgs; dapi_steps
      refine vcExprR_arrow_var_structAt (x := "ds") (fld := fld) rfl (by decide) List.not_mem_nil rfl rfl hsA hf hna
        (fun _ hp => by cases hp) hv ?_
      refine vcCast_of_pure (rv := .ptr b 0) (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]) ?_
      dapi_steps
      let fzcf : CallSpec prog zlibPointerConfig (zlibExt userExt) := zcfreeCallSpec h.base
      have hco_zcf : Sem.coerceCallArgs m fzcf.paramTys fzcf.variadic
          [(op0, .ptr .void), (.ptr b 0, .typedef "voidpf" (.ptr .void))] = some [op0, .ptr b 0] := by
        have hp : fzcf.paramTys = [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] := rfl
        have hv : fzcf.variadic = false := rfl
        rw [hp, hv]
        rcases hop_ok with rfl | ⟨ob, ooff, rfl⟩ <;>
          simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
      erw [hco_zcf]; dsimp only
      obtain ⟨⟨blk, hb, hbk⟩, _, _⟩ := hl.2.2.2.1 (.ptr b 0) (.head _) b rfl
      refine ⟨⟨op0, .ptr b 0, rfl, hop_ok, Or.inr ⟨b, blk, rfl, hb, hbk⟩⟩, ?_⟩
      rintro rv_f m_f os_f ⟨hos_f, _, hcf⟩
      subst os_f
      refine ⟨rfl, rfl, rfl, hl.free hcf, fun x hx => ?_, ?_⟩
      · rcases hcf with ⟨hbad, _⟩ | ⟨b', _, hpeq, _, _, _, _, hoth_f⟩
        · cases hbad
        · injection hpeq with e; subst e
          exact hoth_f x (fun e => hx (by rw [e]))
      · rcases hcf with ⟨hbad, _⟩ | ⟨b', _, hpeq, _, _, hnx, _, _⟩
        · cases hbad
        · exact hnx
  · rintro ⟨r', stk', mm', oo'⟩ ⟨hr, hstk, hoo, hl', hfr, hnx⟩
    dsimp only at hr hstk hoo hl' hfr hnx
    subst r' stk' oo'
    rw [vcStmtListGen_nil_mk]
    dsimp only
    have e : ({ regs := dcRegs stBid cBid sb soff db doff, stack := [], mem := mm', os := os } : SymState).exitBlock
        (dcRegs stBid cBid sb soff db doff).length ([] : Env).length =
        { regs := dcRegs stBid cBid sb soff db doff, stack := [], mem := mm', os := os } := by
      simp [SymState.exitBlock, dcRegs]
    rw [e]
    exact hcont mm' hl' hfr hnx

/-- `dc_tryfree` with the frame on `cBid` / `sb` and the `nextBlock` bound relative to fixed `m4` / `mc`. -/
theorem dc_tryfree2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {k : ContPost} {r1 : AnnStmt} {rs : List AnnStmt} {mc m4 m : Mem} {os : OSState}
    {stBid cBid sb db : BlockId} {soff doff : Int64}
    {vals : FieldVals} (fld : String) {v op0 : Val} {live : List Val}
    (hsA : StructAt prog.tags m4 cBid 0 internalStateSchema true vals)
    (hf : internalStateSchema.field? fld = some (dcFd fld)) (hna : isNonAggRvalTy (dcFd fld).ty = true)
    (hv : vals fld = some v) (hvv : v = .null ∨ ∃ b, v = .ptr b 0)
    (hl : DCLive mc m cBid (v :: live))
    (hmc : m.blocks cBid = m4.blocks cBid) (hms : m.blocks sb = m4.blocks sb)
    (hsbn : mc.blocks sb ≠ none) (hnb : mc.nextBlock ≤ m.nextBlock)
    (hzf : readField? prog.tags m4 (.ptr sb soff) "z_stream_s" "zfree" = some (.fnPtr "zcfree"))
    (hop : readField? prog.tags m4 (.ptr sb soff) "z_stream_s" "opaque" = some op0)
    (hop_ok : op0 = .null ∨ ∃ ob ooff, op0 = .ptr ob ooff)
    (hcont : ∀ m', DCLive mc m' cBid live → m'.blocks cBid = m4.blocks cBid → m'.blocks sb = m4.blocks sb →
      mc.nextBlock ≤ m'.nextBlock →
      vcStmtListGen true prog zlibPointerConfig (dcSpecs h userExt).toContracts gEnv (.int .i32) k
        { regs := dcRegs stBid cBid sb soff db doff, stack := [], mem := m', os := os } (r1 :: rs)) :
    vcStmtListGen true prog zlibPointerConfig (dcSpecs h userExt).toContracts gEnv (.int .i32) k
      { regs := dcRegs stBid cBid sb soff db doff, stack := [], mem := m, os := os }
      (dcTryFreeAnn fld :: r1 :: rs) := by
  refine dc_tryfree h userExt (hsA.of_blocks_eq hmc) hf hna hv hvv hl
    ((readField?_congr_block prog.tags hms).trans hzf) ((readField?_congr_block prog.tags hms).trans hop) hop_ok ?_
  intro m' hl' hfr hnx
  have hvc : ∀ x, v = .ptr x 0 → mc.blocks x = none ∧ x ≠ cBid := fun x hx =>
    ⟨(hl.2.2.2.1 v (.head _) x hx).2.1, (hl.2.2.2.1 v (.head _) x hx).2.2⟩
  refine hcont m' hl' ((hfr cBid (fun e => (hvc cBid e).2 rfl)).trans hmc)
    ((hfr sb (fun e => hsbn (hvc sb e).1)).trans hms) (Nat.le_trans hnb hnx)

end Zlib.Proof.DeflateApi
