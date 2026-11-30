import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc1
import Zlib.Proof.Gzread.Api.Direct4

/-! # `gzungetc`: the body up to the mode test (`Zlib.Proof.GzreadPubUngetc2`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

abbrev gzrpUPtrU8 : CTy := (CTy.int IntKind.u8).ptr

/-- Invariant of the move-to-end loop `while (src > state->out) *--dest = *--src;` relative to its entry
state `s0` (registers `dest`, `src` on top): `src = out + i`, `dest = out + (d0 - xs + i)`, the bytes at
`[d0 - xs + i, d0)` written, the rest of `out` and all other blocks as at the entry. In the terminating mode the
counter is `i`. -/
def gzrpUCopyInv (strict : Bool) (s0 : SymState) (n : Nat) (s : SymState) : Prop :=
  ∃ (r0 : RegEnv) (ob : BlockId) (xs d0 i : Nat),
    s0.regs = ("dest", .ptr ob (Int64.ofNat d0), gzrpUPtrU8) :: ("src", .ptr ob (Int64.ofNat xs), gzrpUPtrU8) :: r0 ∧
    (strict = true → n = i) ∧ i ≤ xs ∧ xs ≤ d0 ∧ d0 < 2 ^ 63 ∧
    s.regs = ("dest", .ptr ob (Int64.ofNat (d0 - xs + i)), gzrpUPtrU8) ::
      ("src", .ptr ob (Int64.ofNat i), gzrpUPtrU8) :: r0 ∧
    s.stack = s0.stack ∧ s.os = s0.os ∧
    MemMutRange s0.mem s.mem ob (d0 - xs + i) d0 ∧
    ∀ blk, s.mem.blocks ob = some blk → ∀ j, d0 - xs + i ≤ j → j < d0 → ∃ u : UInt8, blk.bytes j = .byte u

/-- Measure of the move-to-end loop: the offset of `src`. -/
def gzrpUCopyMeas (s : SymState) : Nat :=
  match s.regs with
  | _ :: (_, .ptr _ o, _) :: _ => o.toInt.toNat
  | _ => 0

/-- Annotation of `gzungetc` (its only loop is the move-to-end loop). -/
def gzrpUCfg (strict : Bool) : AnnConfig := { loops := fun _ => some ⟨gzrpUCopyInv strict, gzrpUCopyMeas⟩ }

def gzrpUngetcTail (strict : Bool) : List AnnStmt :=
  match annotateCStmt (gzrpUCfg strict) gzreadTU_fn_gzungetc.body with
  | .block ss => ss.drop 4
  | _ => []

abbrev gzrpURegs (gz : BlockId) (cv : Val) : RegEnv :=
  [("state", .ptr gz 0, .typedef "gz_statep" (.ptr gzStateAnonTy)),
    ("file", .ptr gz 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s"))), ("c", cv, .int .i32)]

/-- Named continuation: `gzungetc` after the mode test, for a read-mode handle. -/
def GzrpUngetcTailHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (cv : Val) (gw : GzWitness) (k : ContPost),
    (∃ cb : BitVec 32, cv = .int .i32 cb) → LibGlobalsOk prog gEnv m0 os0 m os → GzStateInv prog.tags gEnv m gw →
    HeapBlocksFreshFromLib m0 os0 gw.ownedList → OsStrerrorValid m0 m os (fun b => b ∈ gw.ownedList) →
    GzStrmMsgSafe prog.tags m os gw.gzBid →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    (strict = true → os.readBudget.isSome = true) →
    k.onReturn = (fnEntryPost gzreadTU_fn_gzungetc (GzrpUPost prog gEnv m0 os0) m os [cv, .ptr gw.gzBid 0]).onReturn →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzrpURegs gw.gzBid cv, stack := [], mem := m, os := os } (gzrpUngetcTail strict)

theorem gzrp_ungetc_body {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv}
    (HT : GzrpUngetcTailHyp prog gEnv m0 os0 strict contracts)
    {m : Mem} {os : OSState} {cv file : Val} (hcv : ∃ cb : BitVec 32, cv = .int .i32 cb)
    (hpre : GzraPre prog gEnv m0 os0 m os [file])
    (hbud : strict = true → os.readBudget.isSome = true) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv gzreadTU_fn_gzungetc.retTy
      (fnEntryPost gzreadTU_fn_gzungetc (GzrpUPost prog gEnv m0 os0) m os [cv, file])
      (fnEntryState gzreadTU_fn_gzungetc m os [cv, file]) (annotateCStmt (gzrpUCfg strict) gzreadTU_fn_gzungetc.body) := by
  obtain ⟨hlib, f, rest, hargs, hcase⟩ := hpre
  simp only [List.cons.injEq] at hargs
  obtain ⟨rfl, rfl⟩ := hargs
  dsimp only [gzreadTU_fn_gzungetc, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost,
    gzrpUCfg]
  simp only [List.zip, List.zipWith, List.take, List.reverse, List.reverseAux, List.map, List.length]
  rw [vcStmtGen_block_cons_mk]
  simp only [List.contains, List.elem, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  simp only [vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  have hne : file ≠ .undef := by
    rcases hcase with rfl | ⟨_, rfl, _⟩ <;> exact fun h => Val.noConfusion h
  refine ⟨by gz_decls, by gz_decls, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, contPost_normal_mk, vcExprR_binary_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
    decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
    vcVarCont_some, isScalarPlaceTy_typedef, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨hne, ?_⟩
  rw [vcExprR_lit_mk]
  rcases hcase with rfl | ⟨gw, rfl, hinv, hfresh, hsv, hsafe⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) ?_)
    rw [vcStmtGen_returnStmt_some_mk]
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
    simp only [SymState.exitFn_of_stack_nil]
    exact ⟨cv, .null, rfl, ⟨⟨_, rfl⟩, fun rb h => ⟨rb, h, Nat.le_refl _⟩, id, Or.inl ⟨OSLocalEffect.refl m os, rfl⟩⟩,
      fun _ _ h0 => h0⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
    gz_assign_state
    have hinv0 := hinv
    rcases hinv with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, mode, _, _, _, _, _, _, _, _, _, _, _, _,
      f1, _, _, _, _, _, _, _, _, _, _, _, _, b1, _⟩
    have hok_g := gzStateLayoutOK_of_init h
    have hsat : StructAt prog.tags m gw.gzBid 0 gzStateSchema true
        (FieldVals.empty.set "mode" (.int .i32 (BitVec.ofInt 32 mode))) :=
      (gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac)
        (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f1).2.2
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
    gz_read h, hsat, "mode"
    rw [vcExprR_lit_mk]
    refine vcBinary_i32_ne ?_
    rcases b1 with rfl | rfl
    · refine vcBranch_int_eq_zero rfl ?_
      exact HT m os cv gw _ hcv hlib hinv0 hfresh hsv hsafe f1 hbud rfl
    · refine vcBranch_int_ne_zero (by decide) ?_
      rw [vcStmtGen_returnStmt_some_mk]
      refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
      simp only [SymState.exitFn_of_stack_nil]
      exact ⟨cv, _, rfl, ⟨⟨_, rfl⟩, fun rb h => ⟨rb, h, Nat.le_refl _⟩, id, Or.inl ⟨OSLocalEffect.refl m os, rfl⟩⟩,
        fun _ _ h0 => h0⟩

end Zlib.Proof.GzreadPub
