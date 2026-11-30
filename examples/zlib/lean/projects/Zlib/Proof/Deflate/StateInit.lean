import Zlib.Proof.Deflate.WinReadHelpers

/-!
# Verified `FrozenCallSpec`s for `deflateStateCheck`, `lm_init`, and `read_buf`
(`Zlib.Proof.DeflateStateInit`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- Close a `FieldVals.set` chain lookup goal (`vals.set .. k = some v`) by evaluation. -/
macro "fv_tac" : tactic => `(tactic|
  ((simp only [FieldVals.set, string_beq_eq_decide, String.reduceEq, beq_self_eq_true,
      decide_true, decide_false, not_false_eq_true, Bool.false_eq_true, ↓reduceIte,
      BitVec.ofInt_natCast]) <;> first | rfl | assumption))

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

local macro "vc_schema_read_strm " hok:term " , " fld:term " , " hrf:term : tactic => `(tactic|
  refine vcExprR_arrow_readField?_schema $hok
    (pty := .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))
    (sty := .typedef "z_stream" (.structTy "z_stream_s"))
    (fd := (zStreamSchema.field? $fld).getD ⟨"", 0, .void, 0, 0⟩)
    rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) $hrf ?_)

/-! ## 1. `deflateStateCheck` (`vcFn` + `FrozenCallSpec`) -/

def DeflateStateCheckRet' (prog : Prog) (m : Mem) (args : List Val) (ret : Val) : Prop :=
  ∃ strmPtr, args = [strmPtr] ∧
    (((strmPtr = .null ∨
       readField? prog.tags m strmPtr "z_stream_s" "zalloc" = some .null ∨
       readField? prog.tags m strmPtr "z_stream_s" "zfree" = some .null ∨
       readField? prog.tags m strmPtr "z_stream_s" "state" = some .null) ∧ ret = .int .i32 1) ∨
     ((∃ stBid, DeflateStateCheckReady prog.tags m strmPtr stBid) ∧ ret = .int .i32 0))

private theorem wsize_mul_two_eq (wsize : Nat) (hw : wsize < 2 ^ 32) :
    BitVec.ofInt 64 ((BitVec.ofInt 64 ((2 : BitVec 64).toNat : Int) *
      BitVec.ofInt 64 ((BitVec.ofNat 32 wsize).toNat : Int)).toNat : Int) = BitVec.ofNat 64 (2 * wsize) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_mul]
  first | omega | (simp; omega)

private def deflateStateCheckAnn : AnnStmt :=
  annotateCStmt {} deflateTU_fn_deflateStateCheck.body

private theorem deflateStateCheckAnn_erase :
    deflateStateCheckAnn.erase = deflateTU_fn_deflateStateCheck.body :=
  erase_annotateCStmt {} deflateTU_fn_deflateStateCheck.body

private theorem vcExprR_status_ne_lit {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} {s : SymState} {stBid : BlockId} {status c : Int} {res : BitVec 32}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hok_d : StructLayoutOK prog.tags internalStateSchema)
    (hs_reg : s.regs.lookup "s" =
      some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hst_rf : readField? prog.tags s.mem (.ptr stBid 0) "internal_state" "status" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits status)))
    (heval : (if Sem.cmpOrd .ne (BitVec.ofInt 32 status).toInt (BitVec.ofInt 32 c).toInt
      then (1 : BitVec 32) else 0) = res)
    (hk : K (.int .i32 res) (.int .i32) s [] []) :
    vcExprR prog cfg contracts baseEnv s [] []
      (.binary .ne (.arrow (.var "s") "status") (.lit c .i32 .none .dec none)) K := by
  cases s with | mk regs stk mem os =>
  rw [vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok_d hs_reg (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hst_rf ?_
  unfold vcExprR vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
  rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
  have hvn : ∀ bv, valIntNum .i32 bv = bv.toInt := fun _ => rfl
  simp only [hvn, BitVec.ofInt_toInt]
  refine ⟨trivial, ?_⟩
  change K (.int .i32 (if Sem.cmpOrd .ne (BitVec.ofInt 32 status).toInt (BitVec.ofInt 32 c).toInt
    then (1 : BitVec 32) else 0)) (.int .i32) { regs := regs, stack := stk, mem := mem, os := os } [] []
  subst heval
  exact hk

private theorem vcExprR_logAnd_step_true {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} {s : SymState} {l r : CExpr}
    (hl : vcExprR prog cfg contracts baseEnv s [] [] l fun v1 _ s1 _ _ =>
      s1 = s ∧ ∃ P, vcTruthy v1 = some P ∧ P)
    (hr : vcExprR prog cfg contracts baseEnv s [] [] r fun v2 _ s2 _ _ =>
      s2 = s ∧ ∃ P, vcTruthy v2 = some P ∧ P) :
    vcExprR prog cfg contracts baseEnv s [] [] (.logAnd l r) fun v _ s' _ _ =>
      s' = s ∧ ∃ P, vcTruthy v = some P ∧ P :=
  vcExprR_logAnd_true_dw hl (vcExprR_mono (fun _ _ s2 _ _ ⟨hs2, P, htr, hp⟩ => by
    subst hs2; unfold vcBranch; rw [htr]
    exact ⟨fun _ => ⟨rfl, (1 : BitVec 32) ≠ 0, rfl, by decide⟩, fun hnp => False.elim (hnp hp)⟩) hr)

private theorem status_check_and_false {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} {s : SymState} {stBid : BlockId} {status : Int}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hok_d : StructLayoutOK prog.tags internalStateSchema)
    (hs_reg : s.regs.lookup "s" =
      some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hst_rf : readField? prog.tags s.mem (.ptr stBid 0) "internal_state" "status" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits status)))
    (hmem : status ∈ ([42, 57, 69, 73, 91, 103, 113, 666] : List Int))
    (hk : K (.int .i32 0) (.int .i32) s [] []) :
    vcExprR prog cfg contracts baseEnv s [] []
      (.paren (.logAnd (.logAnd (.logAnd (.logAnd (.logAnd (.logAnd (.logAnd
        (.binary .ne (.arrow (.var "s") "status") (.lit 42 .i32 .none .dec none))
        (.binary .ne (.arrow (.var "s") "status") (.lit 57 .i32 .none .dec none)))
        (.binary .ne (.arrow (.var "s") "status") (.lit 69 .i32 .none .dec none)))
        (.binary .ne (.arrow (.var "s") "status") (.lit 73 .i32 .none .dec none)))
        (.binary .ne (.arrow (.var "s") "status") (.lit 91 .i32 .none .dec none)))
        (.binary .ne (.arrow (.var "s") "status") (.lit 103 .i32 .none .dec none)))
        (.binary .ne (.arrow (.var "s") "status") (.lit 113 .i32 .none .dec none)))
        (.binary .ne (.arrow (.var "s") "status") (.lit 666 .i32 .none .dec none)))) K := by
  unfold vcExprR
  have hleaf0 := fun {c} {K'} (he : _ = (0 : BitVec 32)) (hk' : K' (.int .i32 0) (.int .i32) s [] []) =>
    vcExprR_status_ne_lit (cfg := cfg) (contracts := contracts) (baseEnv := baseEnv) (c := c) (K := K') hok_d hs_reg hst_rf he hk'
  have ht0 : ∀ {c : Int},
      (if Sem.cmpOrd .ne (BitVec.ofInt 32 status).toInt (BitVec.ofInt 32 c).toInt
        then (1 : BitVec 32) else 0) = 1 →
      vcExprR prog cfg contracts baseEnv s [] []
        (.binary .ne (.arrow (.var "s") "status") (.lit c .i32 .none .dec none))
        (fun v1 _ s1 _ _ => s1 = s ∧ ∃ P, vcTruthy v1 = some P ∧ P) := fun {c} he =>
    vcExprR_status_ne_lit (cfg := cfg) (contracts := contracts) (baseEnv := baseEnv) (c := c)
      hok_d hs_reg hst_rf he ⟨rfl, (1 : BitVec 32) ≠ 0, rfl, by decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · repeat (apply vcExprR_logAnd_false_dw)
    exact hleaf0 (by decide) ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl, ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl,
      ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl, ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl,
      ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl, ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl,
      ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl, hk⟩⟩⟩⟩⟩⟩⟩
  · iterate 6 apply vcExprR_logAnd_false_dw
    refine vcExprR_logAnd_true_dw (ht0 (by decide)) (hleaf0 (by decide) ⟨fun h => False.elim (h rfl), fun _ => ?_⟩)
    exact ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl, ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl,
      ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl, ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl,
      ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl, ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl, hk⟩⟩⟩⟩⟩⟩
  · iterate 5 apply vcExprR_logAnd_false_dw
    refine vcExprR_logAnd_true_dw (vcExprR_logAnd_step_true (ht0 (by decide)) (ht0 (by decide)))
      (hleaf0 (by decide) ⟨fun h => False.elim (h rfl), fun _ => ?_⟩)
    exact ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl, ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl,
      ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl, ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl,
      ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl, hk⟩⟩⟩⟩⟩
  · iterate 4 apply vcExprR_logAnd_false_dw
    refine vcExprR_logAnd_true_dw (vcExprR_logAnd_step_true (vcExprR_logAnd_step_true (ht0 (by decide)) (ht0 (by decide))) (ht0 (by decide)))
      (hleaf0 (by decide) ⟨fun h => False.elim (h rfl), fun _ => ?_⟩)
    exact ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl, ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl,
      ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl, ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl, hk⟩⟩⟩⟩
  · iterate 3 apply vcExprR_logAnd_false_dw
    refine vcExprR_logAnd_true_dw
      (vcExprR_logAnd_step_true (vcExprR_logAnd_step_true (vcExprR_logAnd_step_true (ht0 (by decide)) (ht0 (by decide))) (ht0 (by decide))) (ht0 (by decide)))
      (hleaf0 (by decide) ⟨fun h => False.elim (h rfl), fun _ => ?_⟩)
    exact ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl, ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl,
      ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl, hk⟩⟩⟩
  · iterate 2 apply vcExprR_logAnd_false_dw
    refine vcExprR_logAnd_true_dw
      (vcExprR_logAnd_step_true (vcExprR_logAnd_step_true (vcExprR_logAnd_step_true (vcExprR_logAnd_step_true (ht0 (by decide)) (ht0 (by decide))) (ht0 (by decide))) (ht0 (by decide))) (ht0 (by decide)))
      (hleaf0 (by decide) ⟨fun h => False.elim (h rfl), fun _ => ?_⟩)
    exact ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl, ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl, hk⟩⟩
  · apply vcExprR_logAnd_false_dw
    refine vcExprR_logAnd_true_dw
      (vcExprR_logAnd_step_true (vcExprR_logAnd_step_true (vcExprR_logAnd_step_true (vcExprR_logAnd_step_true (vcExprR_logAnd_step_true (ht0 (by decide)) (ht0 (by decide))) (ht0 (by decide))) (ht0 (by decide))) (ht0 (by decide))) (ht0 (by decide)))
      (hleaf0 (by decide) ⟨fun h => False.elim (h rfl), fun _ => ⟨(0 : BitVec 32) ≠ 0, rfl, fun h => h rfl, hk⟩⟩)
  · exact vcExprR_logAnd_true_dw
      (vcExprR_logAnd_step_true (vcExprR_logAnd_step_true (vcExprR_logAnd_step_true (vcExprR_logAnd_step_true (vcExprR_logAnd_step_true (vcExprR_logAnd_step_true (ht0 (by decide)) (ht0 (by decide))) (ht0 (by decide))) (ht0 (by decide))) (ht0 (by decide))) (ht0 (by decide))) (ht0 (by decide)))
      (hleaf0 (by decide) ⟨fun h => False.elim (h rfl), fun _ => hk⟩)

theorem deflateStateCheck_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      deflateTU_fn_deflateStateCheck deflateStateCheckAnn
      (DeflateStateCheckPre' prog gEnv m0 os0)
      (fun m os args rv m' os' =>
        MemBlocksUnchanged m m' ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
          DeflateStateCheckRet' prog m args rv) := by
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, rfl, hst_or⟩
  have hok_s := zStreamLayoutOK_of_init h
  have hok_d := internalStateLayoutOK_of_init h
  dsimp only [deflateTU_fn_deflateStateCheck, deflateStateCheckAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  rcases hst_or with rfl | ⟨sb, soff, rfl, _htc, habort_or_ready⟩
  · refine vcExprR_logOr_true (vcExprR_logOr_true ?_)
    vc_steps
    exact ⟨(1 : BitVec 32) ≠ 0, rfl, by decide, (1 : BitVec 32) ≠ 0, rfl, by decide,
      fun _ => ⟨MemUnchanged.refl m, hlib, .null, rfl, Or.inl ⟨Or.inl rfl, rfl⟩⟩,
      fun hc => False.elim (hc (by decide))⟩
  · rcases habort_or_ready with habort | ⟨stBid, hscr⟩
    · rcases habort with hza0 | ⟨⟨za, hza⟩, hzf0 | ⟨⟨zf, hzf⟩, hst0⟩⟩
      · refine vcExprR_logOr_true (vcExprR_logOr_false ?_ ?_)
        · vc_steps; exact ⟨(0 : BitVec 32) ≠ 0, rfl, fun hc => hc rfl⟩
        · rw [vcExprR_binary_mk]; vc_schema_read_strm hok_s , "zalloc" , hza0; vc_steps
          exact ⟨fun _ => ⟨(1 : BitVec 32) ≠ 0, rfl, by decide,
            fun _ => ⟨MemUnchanged.refl m, hlib, .ptr sb soff, rfl, Or.inl ⟨Or.inr (Or.inl hza0), rfl⟩⟩,
            fun hc => False.elim (hc (by decide))⟩, fun hc => False.elim (hc (by decide))⟩
      · refine vcExprR_logOr_false (vcExprR_logOr_false ?_ ?_) ?_
        · vc_steps; exact ⟨(0 : BitVec 32) ≠ 0, rfl, fun hc => hc rfl⟩
        · rw [vcExprR_binary_mk]; vc_schema_read_strm hok_s , "zalloc" , hza; vc_steps
          exact ⟨fun hc => False.elim (hc rfl), fun _ => ⟨(0 : BitVec 32) ≠ 0, rfl, fun hc => hc rfl⟩⟩
        · rw [vcExprR_binary_mk]; vc_schema_read_strm hok_s , "zfree" , hzf0; vc_steps
          exact ⟨fun _ => ⟨fun _ => ⟨MemUnchanged.refl m, hlib, .ptr sb soff, rfl,
              Or.inl ⟨Or.inr (Or.inr (Or.inl hzf0)), rfl⟩⟩,
            fun hc => False.elim (hc (by decide))⟩, fun hc => False.elim (hc (by decide))⟩
      · refine vcExprR_logOr_false (vcExprR_logOr_false ?_ ?_) ?_
        · vc_steps; exact ⟨(0 : BitVec 32) ≠ 0, rfl, fun hc => hc rfl⟩
        · rw [vcExprR_binary_mk]; vc_schema_read_strm hok_s , "zalloc" , hza; vc_steps
          exact ⟨fun hc => False.elim (hc rfl), fun _ => ⟨(0 : BitVec 32) ≠ 0, rfl, fun hc => hc rfl⟩⟩
        · rw [vcExprR_binary_mk]; vc_schema_read_strm hok_s , "zfree" , hzf; vc_steps
          refine ⟨fun hc => False.elim (hc rfl), fun _ => ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩⟩
          vc_schema_read_strm hok_s , "state" , hst0
          dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
            vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, beq_self_eq_true, ↓reduceIte, Sem.assignOpToBin?, vcBindVal]
          refine ⟨by decide, rfl, Or.inl rfl, ?_⟩
          rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
          refine vcExprR_logOr_true (vcExprR_logOr_true ?_); vc_steps
          exact ⟨(1 : BitVec 32) ≠ 0, rfl, by decide, (1 : BitVec 32) ≠ 0, rfl, by decide,
            fun _ => ⟨MemUnchanged.refl m, hlib, .ptr sb soff, rfl, Or.inl ⟨Or.inr (Or.inr (Or.inr hst0)), rfl⟩⟩,
            fun hc => False.elim (hc (by decide))⟩
    · rcases hscr with ⟨hst_f, hza_f, hzf_f, hhst, hstrm_f, status, hstatus_f, hstatus_mem⟩
      obtain ⟨_, _, hstatus_rv⟩ := readVal_i32_of_readIntField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) hstatus_f
      have hfl_status : fieldLayout? prog.tags (.structTy "internal_state") "status" = some (8, .int .i32) :=
        hok_d.fieldLayoutSome ⟨"status", 8, .int .i32, 4, 4⟩ (StructSchema.field?_mem (fld := "status") (by deflate_schema_field_tac)).1
      have hstatus_rf : readField? prog.tags m (.ptr stBid 0) "internal_state" "status" =
          some (.int .i32 (BitVec.ofInt IntKind.i32.bits status)) := by
        unfold readField?; rw [hfl_status]; simpa [bind, Option.bind] using hstatus_rv
      refine vcExprR_logOr_false (vcExprR_logOr_false ?_ ?_) ?_
      · vc_steps; exact ⟨(0 : BitVec 32) ≠ 0, rfl, fun hc => hc rfl⟩
      · rw [vcExprR_binary_mk]; vc_schema_read_strm hok_s , "zalloc" , hza_f; vc_steps
        exact ⟨fun hc => False.elim (hc rfl), fun _ => ⟨(0 : BitVec 32) ≠ 0, rfl, fun hc => hc rfl⟩⟩
      · rw [vcExprR_binary_mk]; vc_schema_read_strm hok_s , "zfree" , hzf_f; vc_steps
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩⟩
        vc_schema_read_strm hok_s , "state" , hst_f
        dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
          vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, beq_self_eq_true, ↓reduceIte, Sem.assignOpToBin?, vcBindVal]
        refine ⟨by decide, rfl, Or.inr ⟨stBid, 0, rfl⟩, ?_⟩; rintro _ rfl
        rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
        refine vcExprR_logOr_false (vcExprR_logOr_false ?_ ?_) ?_
        · vc_steps; exact ⟨(0 : BitVec 32) ≠ 0, rfl, fun hc => hc rfl⟩
        · rw [vcExprR_binary_mk]
          refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hstrm_f ?_
          vc_step; refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
          unfold vcBinary vcPtrEqBool?; dsimp only [CTy.isPtr, CTy.unqual, CTy.decay]
          simp only [Bool.true_or, Bool.true_and, show (BinOp.ne == .eq) = false from rfl,
            show (BinOp.ne == .ne) = true from rfl, beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
          exact ⟨fun hc => False.elim (hc rfl), fun _ => ⟨trivial, (0 : BitVec 32) ≠ 0, rfl, fun hc => hc rfl⟩⟩
        · refine status_check_and_false hok_d rfl hstatus_rf hstatus_mem ?_
          dsimp only [vcBranch, vcTruthy]
          refine ⟨fun hc => False.elim (hc rfl), fun _ => ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩⟩; vc_steps
          exact ⟨MemUnchanged.refl m, hlib, .ptr sb soff, rfl,
            Or.inr ⟨⟨stBid, hst_f, hza_f, hzf_f, hhst, hstrm_f, status, hstatus_f, hstatus_mem⟩, rfl⟩⟩

theorem deflateStateCheck_pre_mono {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem}
    {os0 os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateStateCheckPre' prog gEnv m0 os0 m_clean os args) :
    DeflateStateCheckPre' prog gEnv m0 os0 m os args := by
  rcases hp with ⟨hlib, strmPtr, rfl, hst_or⟩
  refine ⟨hslot.libGlobalsOk hlib, strmPtr, rfl, hst_or.imp id ?_⟩
  rintro ⟨sb, soff, rfl, htc, habort_or_ready⟩
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩
  cases hpeq
  have hsb_eq := hslot.agree sb (hslot.not_mem_of_some hsblk)
  refine ⟨sb, soff, rfl, ⟨sb, soff, sblk, rfl, hsb_eq.trans hsblk, hsperm, hsin, hsal⟩,
    habort_or_ready.imp (DeflateStreamNullAbort.congr_block hsb_eq) ?_⟩
  rintro ⟨stBid, hscr⟩
  obtain ⟨stblk, hstblk, _⟩ := hscr.2.2.2.1
  exact ⟨stBid, hscr.congr_blocks hsb_eq (hslot.agree stBid (hslot.not_mem_of_some hstblk))⟩

theorem deflateStateCheck_ret_drop {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem}
    {os0 os : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateStateCheckPre' prog gEnv m0 os0 m_clean os args)
    (hr : DeflateStateCheckRet' prog m args rv) :
    DeflateStateCheckRet' prog m_clean args rv := by
  rcases hp with ⟨_, strmPtr, rfl, hst_or⟩
  rcases hr with ⟨_, hargs, hdisj⟩
  injection hargs with heq; subst heq
  rcases hst_or with rfl | ⟨sb, soff, rfl, htc, habort_or_ready⟩
  · exact ⟨.null, rfl, hdisj.imp id fun ⟨⟨_, hbad⟩, _⟩ => by simp [DeflateStateCheckReady, readField?] at hbad⟩
  · rcases htc with ⟨_, _, sblk, hpeq, hsblk, _⟩; cases hpeq
    have hsb_eq := (hslot.agree sb (hslot.not_mem_of_some hsblk)).symm
    refine ⟨.ptr sb soff, rfl, hdisj.imp ?_ ?_⟩
    · rintro ⟨hnulls, hrv⟩; refine ⟨?_, hrv⟩
      rcases hnulls with h0 | hza | hzf | hst
      · exact Or.inl h0
      · exact Or.inr (Or.inl ((readField?_congr_block prog.tags hsb_eq).trans hza))
      · exact Or.inr (Or.inr (Or.inl ((readField?_congr_block prog.tags hsb_eq).trans hzf)))
      · exact Or.inr (Or.inr (Or.inr ((readField?_congr_block prog.tags hsb_eq).trans hst)))
    · rintro ⟨⟨stBid, hscr⟩, hrv⟩
      rcases habort_or_ready with hab | ⟨stBid0, hscr0⟩
      · exfalso; rcases hab.congr_block hsb_eq.symm with hza | ⟨_, hzf | ⟨_, hst⟩⟩
        · rw [hscr.2.1] at hza; cases hza
        · rw [hscr.2.2.1] at hzf; cases hzf
        · rw [hscr.1] at hst; cases hst
      · exact ⟨⟨stBid0, hscr0⟩, hrv⟩

/-- Verified `FrozenCallSpec` for `deflateStateCheck` matching `DeflateStateCheckPre'` / `DeflateStateCheckPost'`. -/
noncomputable def deflateStateCheckSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      deflateTU_fn_deflateStateCheck
      (DeflateStateCheckPre' prog gEnv m0 os0)
      (DeflateStateCheckPost' prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_ro_lib (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    deflateTU_fn_deflateStateCheck deflateStateCheckAnn
    (DeflateStateCheckPre' prog gEnv m0 os0)
    (DeflateStateCheckRet' prog)
    h.prog_fns_deflateStateCheck deflateStateCheckAnn_erase
    (fun p hp => by simp [deflateTU_fn_deflateStateCheck] at hp; subst hp; rfl)
    (Or.inl rfl)
    deflateStateCheck_pre_mono
    (fun hp => hp.1)
    deflateStateCheck_ret_drop
    (deflateStateCheck_vcFn h userExt)

/-! ## 2. `lm_init` (`vcFn` + `FrozenCallSpec`) -/

private def lmInitAnn : AnnStmt :=
  annotateCStmt
    { loops := fun i =>
        if i = 0 then some { inv := fun s0 n s1 => s1 = s0 ∧ n = 0, meas := fun _ => 0 }
        else none }
    deflateTU_fn_lm_init.body

private theorem lmInitAnn_erase :
    lmInitAnn.erase = deflateTU_fn_lm_init.body :=
  erase_annotateCStmt _ deflateTU_fn_lm_init.body

private def lmInitSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    (memsetSpec h.prog_fns_memset (zlibExt_memset_iff_dw userExt))

/-- Step `CLEAR_HASH(s)` (`head[hash_size - 1] = 0; memset(...); slid = 0`) inside `lm_init`. -/
private theorem lmInit_clear_hash_vc {prog : Prog} {gEnv : Env} {m0 m m_cur : Mem}
    {os0 os : OSState} {contracts : ContractEnv}
    {dw : DeflateWitness} {hsize : Nat} {hblk0 : Block}
    {vals_pre : FieldVals} {wPre : List String} {r0 : AnnStmt} {rtail : List AnnStmt}
    {retTy : CTy} {k : ContPost}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hctr_ms : contracts "memset" = some (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)).toCallContract)
    (hok_d : StructLayoutOK prog.tags internalStateSchema)
    (shb_pre : SymHeap1B prog.tags m os m_cur os dw.stBid 0 internalStateSchema vals_pre wPre)
    (hne_sh : dw.stBid ≠ dw.headBid)
    (hh_bounds : 256 ≤ hsize ∧ hsize ≤ 65536)
    (_hh_lt32 : hsize < 2 ^ IntKind.u32.bits)
    (hhb0 : m.blocks dw.headBid = some hblk0)
    (hhp0 : hblk0.perm = .rw)
    (hhsz0 : 2 * hsize ≤ hblk0.size)
    (hheven0 : hblk0.baseAddr.toNat % 2 = 0)
    (hv_hd : vals_pre "head" = some (.ptr dw.headBid 0))
    (hv_hs : vals_pre "hash_size" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits hsize)))
    (hcont : ∀ m_h2 m_sl hblk1 hblk2,
      m_cur.blocks dw.headBid = some hblk0 →
      m_h2.blocks dw.headBid = some hblk2 →
      m_h2.blocks dw.stBid = m_cur.blocks dw.stBid →
      MemMutRange m_cur m_h2 dw.headBid 0 (2 * hsize) →
      BlockWrittenAt hblk0 hblk1 (Int64.ofNat (2 * (hsize - 1))) (Mem.encodeInt .u16 0#16) →
      BlockWrittenAt hblk1 hblk2 0 (List.replicate (2 * (hsize - 1)) (.byte 0)) →
      (∀ i < hsize, Sem.readVal prog.tags m_h2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 0#16)) →
      StructAt prog.tags m_h2 dw.stBid 0 internalStateSchema true vals_pre →
      SymHeap1B prog.tags m_h2 os m_sl os dw.stBid 0 internalStateSchema
        (vals_pre.set "slid" (.int .i32 0)) ["slid"] →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv retTy k
        { regs := [("s", .ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))],
          stack := [], mem := m_sl, os := os } (r0 :: rtail)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv retTy k
      { regs := [("s", .ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))],
        stack := [], mem := m_cur, os := os }
      (.doWhileLoop
        (.block
          [.expr (.assign .eq (.index (.arrow (.var "s") "head")
             (.binary .sub (.arrow (.var "s") "hash_size") (.lit 1 .i32 .none .dec none)))
             (.lit 0 .i32 .none .dec none)),
           .expr (.call (.var "memset")
             [.paren (.arrow (.var "s") "head"),
              .lit 0 .i32 .none .dec none,
              .paren (.paren (.binary .mul
                (.cast (.int .u32) (.paren (.binary .sub (.arrow (.var "s") "hash_size") (.lit 1 .i32 .none .dec none))))
                (.sizeOfExpr (.paren (.deref (.paren (.arrow (.var "s") "head")))))))]),
           .expr (.assign .eq (.arrow (.var "s") "slid") (.lit 0 .i32 .none .dec none))])
        (.lit 0 .i32 .none .dec none)
        (fun s0 n s1 => s1 = s0 ∧ n = 0) (fun _ => 0) :: r0 :: rtail) := by
  let fmemset := memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)
  rw [vcStmtListGen_cons_mk, vcStmtGen_doWhileLoop_mk]
  refine ⟨⟨rfl, rfl⟩, fun n_do s_do ⟨hs_do, hn_do⟩ => ?_⟩
  subst hs_do hn_do
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  have hm1_hd : m_cur.blocks dw.headBid = some hblk0 :=
    (shb_pre.sh.eff_block.2.2.1 dw.headBid (by simp [hhb0]) (touchesBlock_nil _) hne_sh.symm id).trans hhb0
  have hsub1_32 : (BitVec.ofNat 32 hsize - 1#32).toNat = hsize - 1 := by
    change ((4294967296 - 1 + hsize % 4294967296) % 4294967296) = hsize - 1; omega
  have hsub1_toNat : (BitVec.ofNat IntKind.u32.bits hsize -
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt).toNat = hsize - 1 := hsub1_32
  have hadd_hd : Sem.evalPtrAdd zlibPointerConfig prog.tags m_cur (.ptr dw.headBid 0)
      (.typedef "Posf" (.typedef "Pos" (.typedef "ush" (.int .u16)))) ((hsize - 1 : Nat) : Int) =
      some (.ptr dw.headBid (Int64.ofNat (2 * (hsize - 1)))) :=
    evalPtrAdd_u16_even hm1_hd (by omega) rfl
  obtain ⟨m_h1, hblk1, hwv_h1, hmb_h1, hwa_h1, hmut_h1, _, _⟩ :=
    writeVal_u16_even_spec (tags := prog.tags) (ty := .typedef "Posf" (.typedef "Pos" (.typedef "ush" (.int .u16))))
      (k := hsize - 1) (val := 0#16) hm1_hd hhp0 hheven0 (by omega) rfl rfl
  unfold vcExprDiscard vcExprL
  refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl shb_pre.sh.sAt
    (by deflate_schema_field_tac) (by decide) (by intro _ hp; cases hp) (by exact hv_hd) ?_
  rw [vcExprR_binary_mk]
  refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl shb_pre.sh.sAt
    (by deflate_schema_field_tac) (by decide) (by intro _ hp; cases hp) (by exact hv_hs) ?_
  vc_steps
  rw [hsub1_toNat, hadd_hd]
  dsimp only
  unfold vcExprR vcAssignPlaceFinish
  dsimp only [Sem.assignOpToBin?, Sem.ofIntCast, isAggTy, CTy.unqual]
  refine ⟨⟨hblk0, hm1_hd⟩, (fun _ hp => by cases hp), ?_⟩
  refine vcCast_of_pure (rv := .int .u16 0#16)
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits, valIntNum]) ?_
  rw [hwv_h1]; dsimp only
  refine ⟨⟨0#16, rfl⟩, ?_⟩
  have hs_h1 : StructAt prog.tags m_h1 dw.stBid 0 internalStateSchema true _ :=
    shb_pre.sh.sAt.of_blocks_eq (hmut_h1.2.1 dw.stBid hne_sh)
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard; rw [vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl memset_not_global memset_not_enum h.prog_fnProtos_memset ?_
  dsimp only [CTy.unqual]; rw [hctr_ms]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs vcExprR
  refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl hs_h1
    (by deflate_schema_field_tac) (by decide) (by intro _ hp; cases hp) (by exact hv_hd) ?_
  unfold vcCallArgs; vc_steps; unfold vcCallArgs
  refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl hs_h1
    (by deflate_schema_field_tac) (by decide) (by intro _ hp; cases hp) (by exact hv_hs) ?_
  vc_steps
  have hty_head_deref : Sem.exprType? prog.tags
      (SymState.typeEnv
        { regs := [("s", .ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))]
          stack := []
          mem := m_h1
          os := os } gEnv)
      prog.fnProtos (.paren (.deref (.paren (.arrow (.var "s") "head")))) =
      some (.typedef "Posf" (.typedef "Pos" (.typedef "ush" (.int .u16)))) := by
    have hfl_hd : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) "head" =
        some (120, .ptr (.typedef "Posf" (.typedef "Pos" (.typedef "ush" (.int .u16))))) := by
      rw [← fieldLayout?_unqual]; exact hok_d.fieldLayoutSome
        ⟨"head", 120, .ptr (.typedef "Posf" (.typedef "Pos" (.typedef "ush" (.int .u16)))), 8, 8⟩
        (StructSchema.field?_mem (fld := "head") (by deflate_schema_field_tac)).1
    simp [Sem.exprType?, SymState.typeEnv, CTy.decay, CTy.unqual, hfl_hd]
  rw [hty_head_deref]; dsimp only
  have hsz_posf : sizeofTy prog.tags (.typedef "Posf" (.typedef "Pos" (.typedef "ush" (.int .u16)))) = 2 := by
    rw [← sizeofTy_unqual]; dsimp only [CTy.unqual]; rw [sizeofTy_int]; rfl
  rw [hsz_posf, hsub1_toNat]
  have hmul_sz : BitVec.ofInt IntKind.u64.bits ((hsize - 1 : Nat) : Int) * BitVec.ofNat IntKind.u64.bits 2 =
      BitVec.ofNat 64 (2 * (hsize - 1)) := by
    apply BitVec.eq_of_toNat_eq
    show (BitVec.ofInt 64 ((hsize - 1 : Nat) : Int) * BitVec.ofNat 64 2).toNat =
      (BitVec.ofNat 64 (2 * (hsize - 1))).toNat
    simp only [BitVec.ofInt_natCast, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  rw [hmul_sz]
  have hco_ms : Sem.coerceCallArgs m_h1 fmemset.paramTys fmemset.variadic
      [(.ptr dw.headBid 0, .ptr (.typedef "Posf" (.typedef "Pos" (.typedef "ush" (.int .u16))))),
       (.int .i32 0, .int .i32),
       (.int .u64 (BitVec.ofNat 64 (2 * (hsize - 1))), .int .u64)] =
      some [.ptr dw.headBid 0, .int .i32 0, .int .u64 (BitVec.ofNat 64 (2 * (hsize - 1)))] := by
    have hp_ms : fmemset.paramTys = [.ptr .void, .int .i32, .int .u64] := rfl
    have hv_ms : fmemset.variadic = false := rfl
    rw [hp_ms, hv_ms]
    have h64_id2 : BitVec.ofNat IntKind.u64.bits (BitVec.ofNat 64 (2 * (hsize - 1))).toNat =
        BitVec.ofNat 64 (2 * (hsize - 1)) := (BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed]
    exact congrArg _ h64_id2
  rw [hco_ms]; dsimp only
  have hn_ms_toNat : (BitVec.ofNat 64 (2 * (hsize - 1))).toNat = 2 * (hsize - 1) := by
    simp; omega
  have hwr_ms : Libc.validWritableRange m_h1 dw.headBid 0 (BitVec.ofNat 64 (2 * (hsize - 1))).toNat = true := by
    rw [hn_ms_toNat, validWritableRange_iff]
    refine ⟨hblk1, hmb_h1, hwa_h1.1.2.2.1.trans hhp0, inBounds_iff.mpr ⟨by decide, ?_⟩⟩
    rw [show (0 : Int64).toInt.toNat = 0 from rfl, Nat.zero_add, hwa_h1.1.1]; omega
  refine ⟨⟨dw.headBid, 0, 0, BitVec.ofNat 64 (2 * (hsize - 1)), rfl, hwr_ms⟩, ?_⟩
  intro rv_ms m_h2 os_h2 hpo_ms
  rcases hpo_ms with ⟨bd', od', c', n', hargs_ms, _, hos_ms, hnext2, hother2, hwr2⟩
  subst os_h2
  injection hargs_ms with e0 t1; injection e0 with e_bd e_od
  injection t1 with e1 t2; have e_c := eq_of_heq (Val.int.inj e1).2
  injection t2 with e2 _; have e_n := eq_of_heq (Val.int.inj e2).2
  subst bd' od' c' n'
  obtain ⟨hblk2, hmb_h2, hwa_h2⟩ := hwr2 hblk1 hmb_h1
  rw [hn_ms_toNat] at hwa_h2
  change BlockWrittenAt hblk1 hblk2 0 (List.replicate (2 * (hsize - 1)) (MemByte.byte 0)) at hwa_h2
  obtain ⟨hmut_hd, hhd_zero⟩ := clear_hash_head_zero (tags := prog.tags)
    (by omega) hhsz0 hheven0 hm1_hd hmb_h1 hmb_h2 hmut_h1 hwa_h1 hnext2 hother2 hwa_h2
  have hm_h2_st : m_h2.blocks dw.stBid = m_cur.blocks dw.stBid :=
    (hother2 dw.stBid hne_sh).trans (hmut_h1.2.1 dw.stBid hne_sh)
  have hs_h2 := shb_pre.sh.sAt.of_blocks_eq hm_h2_st
  have shb : SymHeap1B prog.tags m_h2 os m_h2 os dw.stBid 0 internalStateSchema _ [] :=
    SymHeap1B.init hs_h2
  shb_write_lhs shb
  unfold vcExprR; dsimp only [Sem.ofIntCast]
  apply shb_vc_assign_eq shb "slid"
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (intro _ hp; cases hp)
  focus rfl
  focus exact ⟨_, rfl⟩
  clear shb; intro m_sl shb
  dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk,
    SymState.exitBlock, List.length, Nat.sub_self, List.drop, List.take, List.map,
    freeStack_nil, contPost_normal_mk]
  exact ⟨fun hc => False.elim (hc rfl), fun _ =>
    hcont m_h2 m_sl hblk1 hblk2 hm1_hd hmb_h2 hm_h2_st hmut_hd hwa_h1 hwa_h2 hhd_zero hs_h2 shb⟩

private theorem lmInit_body_vc {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {wsize hsize : Nat} {level : Int} {hblk0 blk_ct : Block} {b_ct : BlockId}
    {gl ml nl mc : BitVec 16} {vals0 : FieldVals} {k : ContPost}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hctr_ms : contracts "memset" = some (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)).toCallContract)
    (hok_d : StructLayoutOK prog.tags internalStateSchema)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hready : DeflateLmInitReady' prog.tags gEnv m (.ptr sb soff) dw)
    (hsb_not : sb ∉ dw.ownedList)
    (hne_sh : dw.stBid ≠ dw.headBid)
    (r_ws : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize)
    (r_hs : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize)
    (hw_lt32 : wsize < 2 ^ IntKind.u32.bits)
    (hh_lt32 : hsize < 2 ^ IntKind.u32.bits)
    (hhs_bounds : 256 ≤ hsize ∧ hsize ≤ 65536)
    (hl0 : 0 ≤ level) (hl9 : level ≤ 9)
    (hhb0 : m.blocks dw.headBid = some hblk0) (hhp0 : hblk0.perm = .rw)
    (hhsz0 : 2 * hsize ≤ hblk0.size) (hheven0 : hblk0.baseAddr.toNat % 2 = 0)
    (hlu_ct : gEnv.lookup "configuration_table" = some (b_ct, configConstTy.array (some 10)))
    (hm0_ct : m0.blocks b_ct = some blk_ct) (hm_ct : m.blocks b_ct = some blk_ct)
    (hro_ct : blk_ct.perm = .ro) (hsz_ct : blk_ct.size = 160)
    (hrv_gl0 : Sem.readVal prog.tags m0 b_ct (Int64.ofNat (16 * level.toNat + 0)) (.int .u16) = some (.int .u16 gl))
    (hrv_ml0 : Sem.readVal prog.tags m0 b_ct (Int64.ofNat (16 * level.toNat + 2)) (.int .u16) = some (.int .u16 ml))
    (hrv_nl0 : Sem.readVal prog.tags m0 b_ct (Int64.ofNat (16 * level.toNat + 4)) (.int .u16) = some (.int .u16 nl))
    (hrv_mc0 : Sem.readVal prog.tags m0 b_ct (Int64.ofNat (16 * level.toNat + 6)) (.int .u16) = some (.int .u16 mc))
    (hgl_le : gl.toNat ≤ 32) (hml_le : ml.toNat ≤ 258)
    (hnl_le : nl.toNat ≤ 258) (hmc_le : mc.toNat ≤ 4096)
    (shb_pre : SymHeap1B prog.tags m os m os dw.stBid 0 internalStateSchema vals0 [])
    (hv_ws : vals0 "w_size" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits wsize)))
    (hv_hs : vals0 "hash_size" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits hsize)))
    (hv_hd : vals0 "head" = some (.ptr dw.headBid 0))
    (hv_lvl : vals0 "level" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits level)))
    (hk_done : ∀ m_end,
      FrozenLmInitPost' prog gEnv m0 os0 m os [.ptr dw.stBid 0] .void m_end os →
      k.normal { regs := [("s", .ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))],
                 stack := [], mem := m_end, os := os }) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv .void k
      { regs := [("s", .ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))],
        stack := [], mem := m, os := os }
      (match lmInitAnn with | .block stmts => stmts | _ => []) := by
  dsimp only [lmInitAnn, deflateTU_fn_lm_init, annotateCStmt, annotateCStmtAux, annotateCStmtListAux]
  -- 1. `s->window_size = (ulg)2L * s->w_size;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb_pre
  rw [vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_lit_mk]
  dsimp only [Sem.ofIntCast]
  refine vcCast_of_pure (rv := .int .u64 2)
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
        first | rfl | decide) ?_
  refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl shb_pre.sh.sAt
    (by deflate_schema_field_tac) (by decide) (by intro _ hp; cases hp) (by exact hv_ws) ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay]
  rw [show IntKind.u64.usualArith .u32 = .u64 from rfl]
  simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum]
  refine ⟨fun hc => absurd hc (by simp), ?_⟩
  shb_eq_step shb_pre , "window_size"
  -- 2. `CLEAR_HASH(s)`
  refine lmInit_clear_hash_vc h userExt hctr_ms hok_d shb_pre hne_sh hhs_bounds hh_lt32 hhb0 hhp0 hhsz0 hheven0
    (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact hv_hd)
    (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact hv_hs) ?_
  intro m_h2 m_sl hblk1 hblk2 hm1_hd hmb_h2 hm_h2_st hmut_hd hwa_h1 hwa_h2 hhd_zero hs_h2 shb
  have hv_lvl1 : (vals0.set "window_size"
      (Val.int .u64 (BitVec.ofInt 64 2 * BitVec.ofInt 64 ((BitVec.ofNat IntKind.u32.bits wsize).toNat : Int))))
      "level" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits level)) := by
    rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact hv_lvl
  -- 3. `s->matches = 0;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb; unfold vcExprR; dsimp only [Sem.ofIntCast]; shb_eq_step shb , "matches"
  have hct_blk_h2 : m_h2.blocks b_ct = some blk_ct := by
    have hm1_ct := shb_pre.sh.ro_block_eq_of_not_freed hm_ct hro_ct id
    have hne_ct_hd : b_ct ≠ dw.headBid := by
      intro heq; subst heq; rw [hm1_hd] at hm1_ct; cases hm1_ct; rw [hhp0] at hro_ct; cases hro_ct
    exact (hmut_hd.2.1 b_ct hne_ct_hd).trans hm1_ct
  have hrv_ml_h2 : Sem.readVal prog.tags m_h2 b_ct (Int64.ofNat (16 * level.toNat + 2)) (.int .u16) = some (.int .u16 ml) :=
    (readVal_eq_of_blocks_eq prog.tags (hct_blk_h2.trans hm0_ct.symm) _ _).trans hrv_ml0
  have hrv_gl_h2 : Sem.readVal prog.tags m_h2 b_ct (Int64.ofNat (16 * level.toNat + 0)) (.int .u16) = some (.int .u16 gl) :=
    (readVal_eq_of_blocks_eq prog.tags (hct_blk_h2.trans hm0_ct.symm) _ _).trans hrv_gl0
  have hrv_nl_h2 : Sem.readVal prog.tags m_h2 b_ct (Int64.ofNat (16 * level.toNat + 4)) (.int .u16) = some (.int .u16 nl) :=
    (readVal_eq_of_blocks_eq prog.tags (hct_blk_h2.trans hm0_ct.symm) _ _).trans hrv_nl0
  have hrv_mc_h2 : Sem.readVal prog.tags m_h2 b_ct (Int64.ofNat (16 * level.toNat + 6)) (.int .u16) = some (.int .u16 mc) :=
    (readVal_eq_of_blocks_eq prog.tags (hct_blk_h2.trans hm0_ct.symm) _ _).trans hrv_mc0
  -- 4..7: `configuration_table[s->level]` fields
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb
  refine vcExprR_config_table_u16 h hlu_ct (shb.sh.ro_block_eq_of_not_freed hct_blk_h2 hro_ct id) hsz_ct
    (by reg_lookup_tac) rfl (by reg_lookup_tac) shb.sh.sAt (by decide) rfl
    (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac), fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact hv_lvl1)
    hl0 hl9 (by deflate_schema_field_tac) (by rfl)
    (by exact (readVal_eq_of_blocks_eq prog.tags ((shb.sh.ro_block_eq_of_not_freed hct_blk_h2 hro_ct id).trans hct_blk_h2.symm) _ _).trans hrv_ml_h2) ?_
  shb_eq_step shb , "max_lazy_match"
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb
  refine vcExprR_config_table_u16 h hlu_ct (shb.sh.ro_block_eq_of_not_freed hct_blk_h2 hro_ct id) hsz_ct
    (by reg_lookup_tac) rfl (by reg_lookup_tac) shb.sh.sAt (by decide) rfl
    (by (repeat rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]); exact hv_lvl1)
    hl0 hl9 (by deflate_schema_field_tac) (by rfl)
    (by exact (readVal_eq_of_blocks_eq prog.tags ((shb.sh.ro_block_eq_of_not_freed hct_blk_h2 hro_ct id).trans hct_blk_h2.symm) _ _).trans hrv_gl_h2) ?_
  shb_eq_step shb , "good_match"
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb
  refine vcExprR_config_table_u16 h hlu_ct (shb.sh.ro_block_eq_of_not_freed hct_blk_h2 hro_ct id) hsz_ct
    (by reg_lookup_tac) rfl (by reg_lookup_tac) shb.sh.sAt (by decide) rfl
    (by (repeat rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]); exact hv_lvl1)
    hl0 hl9 (by deflate_schema_field_tac) (by rfl)
    (by exact (readVal_eq_of_blocks_eq prog.tags ((shb.sh.ro_block_eq_of_not_freed hct_blk_h2 hro_ct id).trans hct_blk_h2.symm) _ _).trans hrv_nl_h2) ?_
  shb_eq_step shb , "nice_match"
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb
  refine vcExprR_config_table_u16 h hlu_ct (shb.sh.ro_block_eq_of_not_freed hct_blk_h2 hro_ct id) hsz_ct
    (by reg_lookup_tac) rfl (by reg_lookup_tac) shb.sh.sAt (by decide) rfl
    (by (repeat rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]); exact hv_lvl1)
    hl0 hl9 (by deflate_schema_field_tac) (by rfl)
    (by exact (readVal_eq_of_blocks_eq prog.tags ((shb.sh.ro_block_eq_of_not_freed hct_blk_h2 hro_ct id).trans hct_blk_h2.symm) _ _).trans hrv_mc_h2) ?_
  shb_eq_step shb , "max_chain_length"
  -- 8..11: `strstart = 0; block_start = 0L; lookahead = 0; insert = 0;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; shb_write_lhs shb; unfold vcExprR; dsimp only [Sem.ofIntCast]; shb_eq_step shb , "strstart"
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; shb_write_lhs shb; unfold vcExprR; dsimp only [Sem.ofIntCast]; shb_eq_step shb , "block_start"
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; shb_write_lhs shb; unfold vcExprR; dsimp only [Sem.ofIntCast]; shb_eq_step shb , "lookahead"
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; shb_write_lhs shb; unfold vcExprR; dsimp only [Sem.ofIntCast]; shb_eq_step shb , "insert"
  -- 12. `s->match_length = s->prev_length = MIN_MATCH - 1;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb
  refine vcExprR_assign_arrow_var_structAt rfl shb.sh.sAt (by decide) (by decide) rfl rfl (by deflate_schema_field_tac) ?_
  rw [vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, Sem.ofIntCast]
  rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
  simp only [IntKind.signed, ↓reduceIte, IntKind.inRange, valIntNum]
  refine ⟨by decide, ?_⟩
  shb_eq_step shb , "prev_length"
  apply shb_vc_assign_eq shb "match_length"
  focus deflate_schema_field_tac
  focus rfl
  focus (first | rfl | (simp only [bv_toInt_zero, Int.zero_add]; rfl))
  focus decide
  focus (intro _p _hp; rcases _hp with _ | ⟨_, _hp⟩
         · first | (right; left; dsimp only; decide) | (right; right; dsimp only; decide)
         · cases _hp)
  focus (first | rfl | (simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed, IntKind.bits, valIntNum, BitVec.ofInt_ofNat,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl))
  focus (first | exact ⟨_, rfl⟩ | (simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩))
  clear shb; intro m_cur shb
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  -- 13..14: `s->match_available = 0; s->ins_h = 0;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; shb_write_lhs shb; unfold vcExprR; dsimp only [Sem.ofIntCast]; shb_eq_step shb , "match_available"
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]; shb_write_lhs shb; unfold vcExprR; dsimp only [Sem.ofIntCast]; shb_eq_step shb , "ins_h"
  apply hk_done
  have heff_hd := (LocalEffect.of_memMutRange (os := os) hmut_hd (by simp [hm1_hd])).range_to_block1
  have heff12 : LocalEffect m m_h2 os os [] (fun b => b = dw.stBid ∨ b = dw.headBid) (fun _ => False) (fun _ => False) :=
    LocalEffect.trans_blocks_noAlloc shb_pre.sh.eff_block heff_hd (fun _ h => Or.inl h) (fun _ h => Or.inr h)
  have heff_all := LocalEffect.trans_blocks_noAlloc heff12 shb.sh.eff_block (fun _ h => h) (fun _ h => Or.inl h)
  have hm_end_hd := shb.sh.eff_block.2.2.1 dw.headBid (by simp [hmb_h2]) (touchesBlock_nil _) hne_sh.symm id
  have hbytes_st := (shb_pre.bytesOut.of_blocks_eq hm_h2_st).trans hs_h2.blk_some shb.bytesOut
  refine lmInit_assemble_post h hlib hready hsb_not r_ws r_hs hgl_le hml_le hnl_le hmc_le
    heff_all shb.sh.sAt
    (by decide)
    hbytes_st
    (by simp only [FieldVals.set, string_beq_eq_decide, String.reduceEq, beq_self_eq_true,
          decide_false, Bool.false_eq_true, ↓reduceIte]
        exact congrArg (fun x => some (Val.int IntKind.u64 x)) (wsize_mul_two_eq wsize hw_lt32))
    (by vc_field_vals_tac)
    (by vc_field_vals_tac)
    (by fv_tac)
    (by fv_tac)
    (by fv_tac)
    (by fv_tac)
    (by vc_field_vals_tac)
    (by vc_field_vals_tac)
    (by vc_field_vals_tac)
    (by vc_field_vals_tac)
    (by vc_field_vals_tac)
    (by vc_field_vals_tac)
    (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact FieldVals.set_self _ _ _)
    (FieldVals.set_self _ _ _)
    (fun i hi => by rw [readVal_eq_of_blocks_eq prog.tags hm_end_hd]; exact hhd_zero i hi)
    (fun hblk hhb => by
      rw [hhb0] at hhb; cases hhb
      exact ⟨hblk2, hm_end_hd.trans hmb_h2, hwa_h1.1.trans hwa_h2.1⟩)

theorem lmInit_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (lmInitSpecs h userExt)
      deflateTU_fn_lm_init lmInitAnn
      (LmInitPre' prog gEnv m0 os0)
      (FrozenLmInitPost' prog gEnv m0 os0) := by
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨hlib, sPtr, strmPtr, sb, soff, dw, rfl, rfl, rfl, hready, hsb_not⟩
  have hok_d := internalStateLayoutOK_of_init h
  rcases hready.1 with ⟨hnd, hscr, _, _, _, hsc, hwin_all, _⟩
  have hne_sh : dw.stBid ≠ dw.headBid := by
    have hnd' : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hnd
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
    exact hnd'.1.2.2.1
  rcases hsc with ⟨_, _, _, level, _, _, _, _, _, r_lvl, hl0, hl9, _⟩
  rcases hwin_all with ⟨wbits, wsize, _, _, _, r_ws, _, _, hw9, hw15, hw_pow, _, _, _, _, _, _, _, _, hhash_all, _⟩
  rcases hhash_all with ⟨_, hbits, hsize, _, _, hblk0, _, _, r_hs, _, _, hh8, hh16, hhs_pow, _, _, _, _,
    r_hd, hhb0, _, hhp0, hhsz0, _, hheven0⟩
  have hhs_bounds := hsize_bounds_of_pow hh8 hh16 hhs_pow
  obtain ⟨hw_lt32, hws_rv⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_ws
  obtain ⟨hh_lt32, hhs_rv⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_hs
  obtain ⟨_, _, hlvl_rv⟩ := readVal_i32_of_readIntField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_lvl
  have hhd_rv := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) r_hd
  have hs0 := ((hscr.to_structAt_empty h).withField (fld := "w_size") (by deflate_schema_field_tac) (by exact hws_rv)
    |>.withField (fld := "hash_size") (by deflate_schema_field_tac) (by exact hhs_rv)
    |>.withField (fld := "head") (by deflate_schema_field_tac) (by exact hhd_rv)
    |>.withField (fld := "level") (by deflate_schema_field_tac) (by exact hlvl_rv))
  have shb_pre : SymHeap1B prog.tags m os m os dw.stBid 0 internalStateSchema _ [] := SymHeap1B.init hs0
  obtain ⟨b_ct, blk_ct, hlu_ct, hm0_ct, hro_ct, _, hsz_ct, _, hct_rows⟩ := h.configuration_table_prop
  have hm_ct : m.blocks b_ct = some blk_ct := libGlobals_ro_block_eq_dw h hlib hm0_ct hro_ct
  obtain ⟨gl, ml, nl, mc, _, hrv_gl0, hrv_ml0, hrv_nl0, hrv_mc0, _, _, _, _, _, _,
      hgl_le, hml_le, hnl_le, hmc_le, _⟩ := hct_rows level.toNat (by omega)
  dsimp only [deflateTU_fn_lm_init, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  have hd_ann : lmInitAnn = .block (match lmInitAnn with | .block stmts => stmts | _ => []) := rfl
  obtain ⟨a_hd, l_tl, hcons⟩ : ∃ a l, (match lmInitAnn with | .block stmts => stmts | _ => []) = a :: l :=
    ⟨_, _, rfl⟩
  rw [vcStmt_eq_vcStmtGen, hd_ann, hcons, vcStmtGen_block_cons_mk, ← hcons]
  let fmemset := memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)
  have hctr_ms : (lmInitSpecs h userExt).toContracts "memset" = some fmemset.toCallContract := by
    change Option.map CallSpec.toCallContract (Zlib.Proof.SpecEnv.insert _ fmemset fmemset.sym) = _
    rw [Zlib.Proof.SpecEnv.insert_self]; rfl
  apply lmInit_body_vc h userExt hctr_ms hok_d hlib hready hsb_not hne_sh r_ws r_hs hw_lt32 hh_lt32 hhs_bounds
    hl0 hl9 hhb0 hhp0 hhsz0 hheven0 hlu_ct hm0_ct hm_ct hro_ct hsz_ct
    hrv_gl0 hrv_ml0 hrv_nl0 hrv_mc0 hgl_le hml_le hnl_le hmc_le shb_pre
    (by vc_field_vals_tac)
    (by vc_field_vals_tac)
    (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact FieldVals.set_self _ _ _)
    (FieldVals.set_self _ _ _)
  intro m_end hpo
  exact hpo

theorem lmInit_post_ext {prog : Prog} {gEnv : Env} {m0 m m1 m2 : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenLmInitPost' prog gEnv m0 os0 m os args rv m1 os') :
    FrozenLmInitPost' prog gEnv m0 os0 m os args rv m2 os' := by
  rcases hpo with ⟨⟨hrv, hos, hlib, sPtr, strmPtr, dw, hargs, hsptr, hready, hinv,
      hunch, hma, hpl, hml, hfp, hsp, hnhl⟩, dw2, hargs2, r_hd2, heff⟩
  refine ⟨⟨hrv, hos, LibGlobalsOk.congr_blocks hblks hlib, sPtr, strmPtr, dw, hargs, hsptr, hready,
    ?_, ?_, by rw [hsptr, readIntField?_congr_block prog.tags (hblks dw.stBid), ← hsptr]; exact hma,
    by rw [hsptr, readNatField?_congr_block prog.tags (hblks dw.stBid), ← hsptr]; exact hpl,
    by rw [hsptr, readNatField?_congr_block prog.tags (hblks dw.stBid), ← hsptr]; exact hml,
    FramePreserved.congr_blocks_right hblks hfp,
    StackPostPreserved.congr_blocks_right hle hblks hsp,
    NoHeapLeak.congr_blocks_right hblks hnhl⟩,
    dw2, hargs2, r_hd2, heff.post_ext hle hblks⟩
  · obtain ⟨sb, soff, rfl⟩ := strmPtr_ptr_of_state_field hready.1.2.1.1
    exact hinv.congr_blocks (fun b _ => hblks b)
      ⟨readField?_congr_block prog.tags (hblks sb), readField?_congr_block prog.tags (hblks sb),
       readField?_congr_block prog.tags (hblks sb), readField?_congr_block prog.tags (hblks sb),
       readField?_congr_block prog.tags (hblks sb)⟩
  · intro fld hmem
    rw [hsptr, readField?_congr_block prog.tags (hblks dw.stBid), ← hsptr]
    exact hunch fld hmem

theorem lmInit_pre_mono {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem}
    {os0 os : OSState} {args : List Val} {bs : List BlockId}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hslot : StackSlotExt bs m_clean m)
    (hp : LmInitPre' prog gEnv m0 os0 m_clean os args) :
    LmInitPre' prog gEnv m0 os0 m os args := by
  rcases hp with ⟨hlib, sPtr, strmPtr, sb, soff, dw, rfl, rfl, rfl, hready, hsb_not⟩
  obtain ⟨sblk, hsblk⟩ := strm_blk_some_of_state_field h hready.1.2.1.1
  have hsb_eq := hslot.agree sb (hslot.not_mem_of_some hsblk)
  have hown_eq : ∀ b ∈ dw.ownedList, m.blocks b = m_clean.blocks b := fun b hb => by
    obtain ⟨blk, hbm, _⟩ := hready.1.owned_heap b hb
    exact hslot.agree b (hslot.not_mem_of_some hbm)
  exact ⟨hslot.libGlobalsOk hlib, _, _, sb, soff, dw, rfl, rfl, rfl,
    hready.congr_blocks hsb_eq hown_eq, hsb_not⟩

theorem lmInit_post_stack {prog : Prog} {gEnv : Env} {m0 m_clean m m' : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (_hslot : StackSlotExt bs m_clean m)
    (_hp : LmInitPre' prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenLmInitPost' prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  rcases hpo with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsp, _⟩, _⟩
  exact ⟨hsp.1, fun b _ blk hb hk => (hsp.2 b blk hb hk).1 id,
    fun b blk hb hk => (hsp.2 b blk hb hk).2⟩

theorem lmInit_post_drop {prog : Prog} {gEnv : Env} {m0 m_clean m m_after : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hslot : StackSlotExt bs m_clean m)
    (hp : LmInitPre' prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenLmInitPost' prog gEnv m0 os0 m os args rv m_after os') :
    FrozenLmInitPost' prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  have hstk := (lmInit_post_stack hslot hp hpo).2.1
  rcases hp with ⟨hlib_c, _, _, sb, soff, dw0, rfl, rfl, rfl, hready_c, hsb_not⟩
  rcases hpo with ⟨⟨hrv, hos, hlib_a, _, strmPtr, dw1, hargs1, hsptr1, hready_m, hinv_a,
      hunch_a, hma_a, hpl_a, hml_a, _, _, _⟩, dw2, hargs2, r_hd2, heff⟩
  injection hargs1 with hs1; rw [hsptr1] at hs1; injection hs1 with hst01 _
  injection hargs2 with hs2; injection hs2 with hst02 _
  obtain ⟨sblk, hsblk_c⟩ := strm_blk_some_of_state_field h hready_c.1.2.1.1
  have hsb_not_bs := hslot.not_mem_of_some hsblk_c
  have hown_eq_mc : ∀ b ∈ dw0.ownedList, m.blocks b = m_clean.blocks b := fun b hb => by
    obtain ⟨blk, hbm, _⟩ := hready_c.1.owned_heap b hb
    exact hslot.agree b (hslot.not_mem_of_some hbm)
  have hready_m0 := hready_c.congr_blocks (hslot.agree sb hsb_not_bs) hown_eq_mc
  have hdw_eq : dw0 = dw1 := DeflateWitness.unique_of_alloc hst01 hready_m0.1 hready_m.1
  subst hdw_eq hsptr1
  have hstrm_eq : strmPtr = .ptr sb soff :=
    Option.some.inj (hinv_a.1.2.2.2.2.2.2.2.1.symm.trans ((hunch_a "strm" (by str_mem_tac)).trans hready_m0.1.2.1.2.2.2.2.1))
  subst hstrm_eq
  have hhd_eq2 : dw2.headBid = dw0.headBid := by
    rcases hready_m0.1 with ⟨_, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_hd0, _⟩, _⟩, _⟩
    rw [hst02] at r_hd0
    exact (Val.ptr.inj (Option.some.inj (r_hd2.symm.trans r_hd0))).1
  have heff_d := LocalEffect.post_drop hslot heff (fun _ _ hf => False.elim hf)
  have heff_d0 : LocalEffect m_clean (dropBlks m_after bs) os os' []
      (fun b => b = dw0.stBid ∨ b = dw0.headBid) (fun _ => False) (fun _ => False) := by
    simpa [← hst02, hhd_eq2] using heff_d
  have hown_drop : ∀ b ∈ dw0.ownedList, (dropBlks m_after bs).blocks b = m_after.blocks b := fun b hb => by
    obtain ⟨blk', hb', hk', _⟩ := hinv_a.1.owned_heap b hb
    exact dropBlks_blocks_not_mem m_after bs (hslot.drop_blocks_eq_of_nonStack hstk hb' (by rw [hk']; decide)).1
  have hsb_drop : (dropBlks m_after bs).blocks sb = m_after.blocks sb := dropBlks_blocks_not_mem m_after bs hsb_not_bs
  have hst_not_bs : dw0.stBid ∉ bs := by
    obtain ⟨blk, hbm, _⟩ := hready_c.1.owned_heap dw0.stBid (by simp [DeflateWitness.ownedList]); exact hslot.not_mem_of_some hbm
  have hinv_d : DeflateStateInv' prog.tags gEnv (dropBlks m_after bs) (.ptr sb soff) dw0 :=
    hinv_a.congr_blocks hown_drop
      ⟨readField?_congr_block prog.tags hsb_drop, readField?_congr_block prog.tags hsb_drop,
       readField?_congr_block prog.tags hsb_drop, readField?_congr_block prog.tags hsb_drop,
       readField?_congr_block prog.tags hsb_drop⟩
  refine ⟨⟨hrv, hos, hslot.drop_libGlobalsOk hlib_c hlib_a, .ptr dw0.stBid 0, .ptr sb soff, dw0, rfl, rfl, hready_c, hinv_d,
    fun fld hmem => by
      rw [readField?_congr_block prog.tags (hown_drop dw0.stBid (by simp [DeflateWitness.ownedList])),
          hunch_a fld hmem, readField?_congr_block prog.tags (hslot.agree dw0.stBid hst_not_bs)],
    by rw [readIntField?_congr_block prog.tags (hown_drop dw0.stBid (by simp [DeflateWitness.ownedList]))]; exact hma_a,
    by rw [readNatField?_congr_block prog.tags (hown_drop dw0.stBid (by simp [DeflateWitness.ownedList]))]; exact hpl_a,
    by rw [readNatField?_congr_block prog.tags (hown_drop dw0.stBid (by simp [DeflateWitness.ownedList]))]; exact hml_a,
    LocalEffect.to_framePreserved heff_d0 (fun _ _ hna => ⟨touchesBlock_nil _, hna, id⟩) (fun _ _ _ => id),
    ⟨heff_d0.1, fun b blk hb hk => by
      have hnm : ¬ (b = dw0.stBid ∨ b = dw0.headBid) := by
        rintro (rfl | rfl)
        · obtain ⟨blk0, hb0, hk0, _⟩ := hready_c.1.owned_heap dw0.stBid (by simp [DeflateWitness.ownedList])
          rw [hb] at hb0; cases hb0; rw [hk] at hk0; cases hk0
        · obtain ⟨blk0, hb0, hk0, _⟩ := hready_c.1.owned_heap dw0.headBid (by simp [DeflateWitness.ownedList])
          rw [hb] at hb0; cases hb0; rw [hk] at hk0; cases hk0
      have heq := heff_d0.2.2.1 b (by simp [hb]) (touchesBlock_nil b) hnm id
      exact ⟨fun _ => heq.trans hb, ⟨blk, heq.trans hb, hk⟩⟩⟩,
    LocalEffect.to_noHeapLeak heff_d0 (fun _ hf => False.elim hf)⟩,
    dw2, by rw [← hst02], by rw [← readField?_congr_block prog.tags (hslot.agree dw2.stBid (hst02 ▸ hst_not_bs))]; exact r_hd2, heff_d⟩

/-- Verified `FrozenCallSpec` for `lm_init` matching `LmInitPre'` / `FrozenLmInitPost'`. -/
noncomputable def lmInitSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      deflateTU_fn_lm_init
      (LmInitPre' prog gEnv m0 os0)
      (FrozenLmInitPost' prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local (lmInitSpecs h userExt)
    deflateTU_fn_lm_init lmInitAnn
    (LmInitPre' prog gEnv m0 os0)
    (FrozenLmInitPost' prog gEnv m0 os0)
    h.prog_fns_lm_init lmInitAnn_erase
    (fun p hp => by simp [deflateTU_fn_lm_init] at hp; subst hp; rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hpo => hpo.1.1⟩)
    lmInit_post_ext
    (lmInit_pre_mono h)
    lmInit_post_stack
    (lmInit_post_drop h)
    (lmInit_vcFn h userExt)

/-! ## 3. `read_buf` (`vcFn` + `FrozenCallSpec`) -/

theorem readBuf_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (readBufSpecs h userExt)
      deflateTU_fn_read_buf readBufAnn
      (ReadBufPre' prog gEnv m0 os0)
      (FrozenReadBufPost' prog gEnv m0 os0) := by
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, bufPtr, size, sb, soff, dw, nextIn, availIn,
    rfl, rfl, htc, hwin, ⟨ti, r_ti⟩, hsb_not, r_ni, r_ai, hin_or, hbuf_or⟩
  have hok_s := zStreamLayoutOK_of_init h
  have hok_d := internalStateLayoutOK_of_init h
  have r_st := hwin.1.2.2.1
  obtain ⟨adler, r_ad⟩ := hwin.1.2.2.2.2.2.2.1
  rcases hwin.1.2.2.2.2.2.2.2.2.2.1 with ⟨wrap, r_wrap, _, _⟩
  obtain ⟨hai_lt32, hai_rv⟩ := readVal_u32_of_readNatField?_schema hok_s rfl (by deflate_schema_field_tac) (by rfl) r_ai
  obtain ⟨_, hti_rv⟩ := readVal_u64_of_readNatField?_dw hok_s rfl (by deflate_schema_field_tac) (by rfl) r_ti
  obtain ⟨_, had_rv⟩ := readVal_u64_of_readNatField?_dw hok_s rfl (by deflate_schema_field_tac) (by rfl) r_ad
  have hni_rv := readVal_of_readField?_schema hok_s rfl (by deflate_schema_field_tac) r_ni
  have hst_rv := readVal_of_readField?_schema hok_s rfl (by deflate_schema_field_tac) r_st
  obtain ⟨_, _, hwrap_rv⟩ := readVal_i32_of_readIntField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_wrap
  have hfl_wrap : fieldLayout? prog.tags (.structTy "internal_state") "wrap" = some (48, .int .i32) :=
    hok_d.fieldLayoutSome ⟨"wrap", 48, .int .i32, 4, 4⟩
      (StructSchema.field?_mem (fld := "wrap") (by deflate_schema_field_tac)).1
  have hwrap_rf : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "wrap" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits wrap)) := by
    unfold readField?; rw [hfl_wrap]; simpa [bind, Option.bind] using hwrap_rv
  have hs0 := ((typedCell_to_structAt_zStream h htc).withField (fld := "avail_in") (by deflate_schema_field_tac) (by exact hai_rv)
    |>.withField (fld := "total_in") (by deflate_schema_field_tac) (by exact hti_rv)
    |>.withField (fld := "adler") (by deflate_schema_field_tac) (by exact had_rv)
    |>.withField (fld := "next_in") (by deflate_schema_field_tac) (by exact hni_rv)
    |>.withField (fld := "state") (by deflate_schema_field_tac) (by exact hst_rv))
  have sh : SymHeap1 prog.tags m os m os sb soff zStreamSchema _ [] := SymHeap1.init hs0
  dsimp only [deflateTU_fn_read_buf, readBufAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  -- 1. `unsigned len = strm->avail_in;`
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  sh1_read_fld sh
  refine vcCast_of_pure (rv := .int .u32 (BitVec.ofNat IntKind.u32.bits availIn))
    (by simp only [vcPureCast?, CTy.stripConst, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.ofIntCast,
          IntKind.signed, IntKind.bits, valIntNum, Bool.false_eq_true, ↓reduceIte,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hai_lt32, BitVec.ofInt_natCast]) ?_
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val, list_lookup_nil]
  refine ⟨by decide, by decide, trivial, ⟨_, rfl⟩, fun v0 hv0 => ?_⟩
  subst hv0
  rw [vcDeclList_nil_mk, contPost_normal_mk]
  -- 2. `if (len > size) len = size;`
  let lenN := min availIn size.toNat
  let r : BitVec IntKind.u32.bits := BitVec.ofNat IntKind.u32.bits lenN
  have hr_nat : r.toNat = lenN := by dsimp only [r, lenN, IntKind.bits]; simp; omega
  refine vcStmtListGen_if_reg_none "len" (size.toNat < availIn)
    (vt := .int .u32 size) (vf := .int .u32 (BitVec.ofNat IntKind.u32.bits availIn)) (ty := .int .u32) rfl ?_ ?_ ?_
  · rw [vcExprR_binary_mk]; vc_steps
    have hai_nat : (BitVec.ofNat IntKind.u32.bits availIn).toNat = availIn := by
      simp [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hai_lt32]
    unfold vcTruthy; simp only [hai_nat]
    by_cases hgt : size.toNat < availIn
    · have hc : decide ((availIn : Int) > (size.toNat : Int)) = true := decide_eq_true (by omega)
      rw [hc]; simp only [↓reduceIte, Option.some.injEq]
      exact propext ⟨fun _ => hgt, fun _ => by decide⟩
    · have hc : decide ((availIn : Int) > (size.toNat : Int)) = false := decide_eq_false (by omega)
      rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      exact propext ⟨fun h0 => False.elim (h0 rfl), fun hp => False.elim (hgt hp)⟩
  · intro _
    rw [vcStmtGen_expr_mk]; vc_steps
    exact ⟨⟨size, rfl⟩, rfl⟩
  have hite_r : (if size.toNat < availIn then Val.int .u32 size
      else Val.int .u32 (BitVec.ofNat IntKind.u32.bits availIn)) = Val.int .u32 r := by
    by_cases hgt : size.toNat < availIn
    · simp only [hgt, ↓reduceIte]; congr 1
      dsimp only [r, lenN]; rw [Nat.min_eq_right (by omega), BitVec.ofNat_toNat]; exact (BitVec.setWidth_eq size).symm
    · simp only [hgt, ↓reduceIte]; congr 1
      dsimp only [r, lenN]; rw [Nat.min_eq_left (by omega)]
  rw [hite_r]
  simp only [RegEnv.set_cons, string_beq_eq_decide, decide_true, ↓reduceIte]
  -- 3. `if (len == 0) return 0;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  unfold vcExprR
  dsimp only [List.lookup, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay, Sem.ofIntCast]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  have hvn_u32 : ∀ bv, valIntNum .u32 bv = (bv.toNat : Int) := fun _ => rfl
  refine ⟨trivial, ?_⟩
  have hA : valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 r)) = (lenN : Int) := by
    rw [hvn_u32, hvn_u32, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, hr_nat]
  have hB : valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0))) = 0 := by
    decide
  by_cases hlen0 : lenN = 0
  · have hcmp0 : Sem.cmpOrd .eq
        (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 r)))
        (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0)))) = true := by
      rw [hA, hB]; simp [Sem.cmpOrd, hlen0]
    unfold vcBranch vcTruthy; simp only [hcmp0, ↓reduceIte]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcStmtGen_returnStmt_some_mk]; unfold vcExprR
    dsimp only [Sem.ofIntCast, CTy.isVoid]
    simp only [CTy.unqual, Bool.false_eq_true, ↓reduceIte]
    refine vcCast_of_pure (rv := .int .u32 0) ?_ ?_
    · simp [vcPureCast?, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
    exact readBuf_zero_post hlib hwin r_ni r_ai hlen0
  · have hlen_pos : 0 < lenN := Nat.pos_of_ne_zero hlen0
    have hcmp0 : Sem.cmpOrd .eq
        (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 r)))
        (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0)))) = false := by
      rw [hA, hB]; simp [Sem.cmpOrd, hlen0]
    unfold vcBranch vcTruthy; simp only [hcmp0, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    have hai_pos : availIn ≠ 0 := by dsimp [lenN] at hlen_pos; omega
    have hsz_pos : size.toNat ≠ 0 := by dsimp [lenN] at hlen_pos; omega
    rcases hin_or with hbad | ⟨⟨ib, ioff, iblk, rfl, hib0, hin_i0, hbytes_i0⟩, hdisj_in⟩
    · exact False.elim (hai_pos hbad)
    rcases hbuf_or with hbad | hbad | ⟨⟨bb, boff, bblk, rfl, hbb0, hbperm0, hin_b0⟩, hdisj_buf, hne_ptr⟩
    · exact False.elim (hsz_pos hbad)
    · exact False.elim (hai_pos hbad)
    let fmemcpy := memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)
    let fadler := adler32_vcTermSpec (ext := zlibExt userExt) h.base
    let fcrc := crc32ProtoCallSpec (ext := zlibExt userExt) h.base
    have hsym_cr : fcrc.sym = "crc32" := rfl
    have hsym_ad : fadler.sym = "adler32" := rfl
    have hctr_mc : (readBufSpecs h userExt).toContracts "memcpy" = some fmemcpy.toCallContract := by
      change Option.map CallSpec.toCallContract (Zlib.Proof.SpecEnv.insert _ fcrc "memcpy") = _
      rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_cr]; str_ne_tac)]
      change Option.map CallSpec.toCallContract (Zlib.Proof.SpecEnv.insert _ fadler "memcpy") = _
      rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_ad]; str_ne_tac)]
      change Option.map CallSpec.toCallContract (Zlib.Proof.SpecEnv.insert _ fmemcpy fmemcpy.sym) = _
      rw [Zlib.Proof.SpecEnv.insert_self]; rfl
    have hctr_ad : (readBufSpecs h userExt).toContracts "adler32" = some fadler.toCallContract := by
      change Option.map CallSpec.toCallContract (Zlib.Proof.SpecEnv.insert _ fcrc "adler32") = _
      rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_cr]; str_ne_tac)]
      change Option.map CallSpec.toCallContract (Zlib.Proof.SpecEnv.insert _ fadler fadler.sym) = _
      rw [Zlib.Proof.SpecEnv.insert_self]; rfl
    have hctr_cr : (readBufSpecs h userExt).toContracts "crc32" = some fcrc.toCallContract := by
      change Option.map CallSpec.toCallContract (Zlib.Proof.SpecEnv.insert _ fcrc fcrc.sym) = _
      rw [Zlib.Proof.SpecEnv.insert_self]; rfl
    apply readBuf_pos_vc h userExt hctr_mc hctr_ad hctr_cr hok_d hlib htc hwin hsb_not r_ni r_ai hai_lt32
      hib0 hin_i0 hbytes_i0 hbb0 hbperm0 hin_b0
      (hdisj_buf bb rfl)
      (fun e => hne_ptr (by simp [PtrBlock, e]))
      (fun e => hdisj_in ib rfl (Or.inl e))
      rfl hlen_pos hr_nat hwrap_rf sh
      (by vc_field_vals_tac)
      (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact FieldVals.set_self _ _ _)
      (by vc_field_vals_tac)
      (by vc_field_vals_tac)
      (FieldVals.set_self _ _ _)
    exact fun _ => id

theorem readBuf_post_ext {prog : Prog} {gEnv : Env} {m0 m m1 m2 : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenReadBufPost' prog gEnv m0 os0 m os args rv m1 os') :
    FrozenReadBufPost' prog gEnv m0 os0 m os args rv m2 os' := by
  rcases hpo with ⟨⟨hos, hlib, strmPtr, bufPtr, size, sb, soff, dw, nextIn, nextIn', availIn, availIn', r,
      hargs, hsp_eq, hwin, hwin', hsi_imp, hacc_imp, hunch_s, hunch_d, r_ni, r_ai, r_ni', r_ai',
      hrv, hr_nat, hai_eq, hz_ni, hpos_ni, hpres_sb, hfp, hsp, hnhl, hti_imp⟩,
      sb2, soff2, buf2, sz2, ai2, mr, mb, hargs2, r_ai2, heff, hmut_ok⟩
  subst hsp_eq
  refine ⟨⟨hos, LibGlobalsOk.congr_blocks hblks hlib, .ptr sb soff, bufPtr, size, sb, soff, dw,
    nextIn, nextIn', availIn, availIn', r, hargs, rfl, hwin,
    hwin'.congr_blocks (hblks sb) (fun b _ => hblks b),
    fun hsi => (hsi_imp hsi).congr_blocks (fun b _ => hblks b)
      ⟨readField?_congr_block prog.tags (hblks sb), readField?_congr_block prog.tags (hblks sb),
       readField?_congr_block prog.tags (hblks sb), readField?_congr_block prog.tags (hblks sb),
       readField?_congr_block prog.tags (hblks sb)⟩,
    fun hacc => (hacc_imp hacc).congr_block (hblks sb),
    fun fld hm => (readField?_congr_block prog.tags (hblks sb)).trans (hunch_s fld hm),
    fun fld => (readField?_congr_block prog.tags (hblks dw.stBid)).trans (hunch_d fld),
    r_ni, r_ai,
    (readField?_congr_block prog.tags (hblks sb)).trans r_ni',
    (readNatField?_congr_block prog.tags (hblks sb)).trans r_ai',
    hrv, hr_nat, hai_eq, hz_ni,
    fun hp => by
      obtain ⟨ib, ioff, bb, boff, e1, e2, e3, hrd_ni, hrd_buf, hpres_bb⟩ := hpos_ni hp
      refine ⟨ib, ioff, bb, boff, e1, e2, e3, hrd_ni.imp id ?_, ?_,
        PreservesOutsideRange.congr_blocks_right hblks hpres_bb⟩
      · rintro ⟨b', o', blk', hp', hb', hin', hby'⟩
        exact ⟨b', o', blk', hp', (hblks b').trans hb', hin', hby'⟩
      · rcases hrd_buf with ⟨b', o', blk', hp', hb', hin', hby'⟩
        exact ⟨b', o', blk', hp', (hblks b').trans hb', hin', hby'⟩,
    PreservesOutsideRange.congr_blocks_right hblks hpres_sb,
    FramePreserved.congr_blocks_right hblks hfp,
    StackPostPreserved.congr_blocks_right hle hblks hsp,
    NoHeapLeak.congr_blocks_right hblks hnhl,
    fun ht => let ⟨t, h⟩ := hti_imp ht; ⟨t, (readNatField?_congr_block prog.tags (hblks sb)).trans h⟩⟩,
    sb2, soff2, buf2, sz2, ai2, mr, mb, hargs2, r_ai2, heff.post_ext hle hblks, hmut_ok⟩

theorem readBuf_pre_mono {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem}
    {os0 os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : ReadBufPre' prog gEnv m0 os0 m_clean os args) :
    ReadBufPre' prog gEnv m0 os0 m os args := by
  rcases hp with ⟨hlib, strmPtr, bufPtr, size, sb, soff, dw, nextIn, availIn,
    rfl, rfl, htc, hwin, ⟨ti, r_ti⟩, hsb_not, r_ni, r_ai, hin_or, hbuf_or⟩
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
  have hsb_some : (m_clean.blocks sb).isSome = true := by simp [hsblk]
  have hsb_eq := hslot.agree sb (hslot.not_mem_of_some hsblk)
  have hown_eq : ∀ b ∈ dw.ownedList, m.blocks b = m_clean.blocks b := fun b hb => by
    obtain ⟨blk, hbm, _⟩ := hwin.1.owned_heap b hb
    exact hslot.agree b (hslot.not_mem_of_some hbm)
  refine ⟨hslot.libGlobalsOk hlib, _, bufPtr, size, sb, soff, dw, nextIn, availIn,
    rfl, rfl, ⟨sb, soff, sblk, rfl, hsb_eq.trans hsblk, hsperm, hsin, hsal⟩,
    hwin.congr_blocks hsb_eq hown_eq,
    ⟨ti, hslot.readNatField?_of_some hsb_some r_ti⟩, hsb_not,
    hslot.readField?_of_some hsb_some r_ni,
    hslot.readNatField?_of_some hsb_some r_ai,
    hin_or.imp id (fun ⟨hr, hd⟩ => ⟨hslot.readable hr, hd⟩),
    hbuf_or.imp id (fun h2 => h2.imp id (fun ⟨hw, hd, hne⟩ => ⟨hslot.writable hw, hd, hne⟩))⟩

theorem readBuf_post_stack {prog : Prog} {gEnv : Env} {m0 m_clean m m' : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : ReadBufPre' prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenReadBufPost' prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  rcases hp with ⟨_, _, buf0, sz0, sb0, soff0, _, _, ai0, rfl, rfl, htc0, _, _, _, _, r_ai0, _, hbuf_or⟩
  rcases hpo with ⟨⟨_, _, _, bufPtr, size, sb, soff, _, _, _, availIn, _, r,
      hargs, hsp_eq, _, _, _, _, _, _, _, r_ai_m, _, _, _, hr_nat, _, _, _, _, _, hsp, _⟩, _⟩
  subst hsp_eq
  injection hargs with e1 t1; injection e1 with esb esoff; subst esb esoff
  injection t1 with ebuf t2; subst ebuf
  injection t2 with e2 _; injection e2 with _ esz; subst esz
  rcases htc0 with ⟨_, _, sblk0, hps, hsblk0, _⟩; cases hps
  have hai_eq : availIn = ai0 :=
    Option.some.inj (r_ai_m.symm.trans (hslot.readNatField?_of_some (by simp [hsblk0]) r_ai0))
  subst hai_eq
  refine ⟨hsp.1, fun b hb_bs blk hbm hk => (hsp.2 b blk hbm hk).1 ?_,
    fun b blk hbm hk => (hsp.2 b blk hbm hk).2⟩
  rintro (rfl | ⟨hr_pos, hpb⟩)
  · exact hslot.not_mem_of_some hsblk0 hb_bs
  · rw [hr_nat] at hr_pos
    rcases hbuf_or with hz | hz | ⟨⟨bb, boff, bblk, hbuf_eq, hbblk, _⟩, _⟩
    · exact absurd hr_pos (by rw [hz]; omega)
    · exact absurd hr_pos (by rw [hz]; omega)
    · subst hbuf_eq
      dsimp only [PtrBlock] at hpb
      injection hpb with hbb_eq; subst hbb_eq
      exact hslot.not_mem_of_some hbblk hb_bs

theorem readBuf_post_drop {prog : Prog} {gEnv : Env} {m0 m_clean m m_after : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : ReadBufPre' prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenReadBufPost' prog gEnv m0 os0 m os args rv m_after os') :
    FrozenReadBufPost' prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  have hstk := (readBuf_post_stack hslot hp hpo).2.1
  rcases hp with ⟨hlib_c, _, buf0, sz0, sb0, soff0, dw0, nextIn0, ai0,
    rfl, rfl, htc0, hwin_c, _, _, r_ni0, r_ai0, hin_or0, hbuf_or0⟩
  rcases hpo with ⟨⟨hos, hlib_a, _, bufPtr, size, sb, soff, dw, nextIn, nextIn', availIn, availIn', r,
      hargs, hsp_eq, hwin_m, hwin_a, hsi_imp, hacc_imp, hunch_s, hunch_d, r_ni_m, r_ai_m, r_ni', r_ai',
      hrv, hr_nat, hai_eq, hz_ni, hpos_ni, hpres_sb, _, _, _, hti_imp⟩,
      sb2, soff2, buf2, sz2, ai2, mr, mb, hargs2, r_ai2, heff, hmut_ok⟩
  subst hsp_eq
  injection hargs with e1 t1; injection e1 with esb esoff; injection t1 with ebuf t2
  injection t2 with e2 _; injection e2 with _ esz
  injection hargs2 with e3 t3; injection e3 with esb2 esoff2; injection t3 with ebuf2 t4
  injection t4 with e4 _; injection e4 with _ esz2
  subst sb0 soff0 buf0 sz0 sb2 soff2 buf2 sz2
  rcases htc0 with ⟨_, _, sblk0, hps, hsblk0, _⟩; cases hps
  have hsb_not_bs := hslot.not_mem_of_some hsblk0
  have hsb_eq_mc := hslot.agree sb hsb_not_bs
  have hsb_drop : (dropBlks m_after bs).blocks sb = m_after.blocks sb := dropBlks_blocks_not_mem m_after bs hsb_not_bs
  have hown_eq_mc : ∀ b ∈ dw0.ownedList, m.blocks b = m_clean.blocks b := fun b hb => by
    obtain ⟨blk, hbm, _⟩ := hwin_c.1.owned_heap b hb; exact hslot.agree b (hslot.not_mem_of_some hbm)
  have hwin_m0 := hwin_c.congr_blocks hsb_eq_mc hown_eq_mc
  have hst_eq0 : dw0.stBid = dw.stBid := (Val.ptr.inj (Option.some.inj (hwin_m0.1.2.2.1.symm.trans hwin_m.1.2.2.1))).1
  have hdw_eq : dw = dw0 := by
    rcases hwin_m0.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hw0, hp0, _⟩
    rcases hwin_m.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hw1, hp1, _⟩
    rcases hw0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, r_w0, _, r_p0, _, _, _, hh0, _⟩
    rcases hw1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, r_w1, _, r_p1, _, _, _, hh1, _⟩
    rcases hh0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_h0, _⟩
    rcases hh1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_h1, _⟩
    rcases hp0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_b0, _⟩
    rcases hp1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_b1, _⟩
    rw [hst_eq0] at r_w0 r_p0 r_h0 r_b0
    have ew : dw0.winBid = dw.winBid := (Val.ptr.inj (Option.some.inj (r_w0.symm.trans r_w1))).1
    have ep : dw0.prevBid = dw.prevBid := (Val.ptr.inj (Option.some.inj (r_p0.symm.trans r_p1))).1
    have eh : dw0.headBid = dw.headBid := (Val.ptr.inj (Option.some.inj (r_h0.symm.trans r_h1))).1
    have eb : dw0.pbufBid = dw.pbufBid := (Val.ptr.inj (Option.some.inj (r_b0.symm.trans r_b1))).1
    cases dw; cases dw0; dsimp only at hst_eq0 ew ep eh eb; subst hst_eq0 ew ep eh eb; rfl
  subst hdw_eq
  have hni_eq : nextIn = nextIn0 := Option.some.inj (r_ni_m.symm.trans (hslot.readField?_of_some (by simp [hsblk0]) r_ni0))
  have hai_eq0 : availIn = ai0 := Option.some.inj (r_ai_m.symm.trans (hslot.readNatField?_of_some (by simp [hsblk0]) r_ai0))
  have hai2_eq : ai2 = ai0 := Option.some.inj (r_ai2.symm.trans (hslot.readNatField?_of_some (by simp [hsblk0]) r_ai0))
  subst nextIn0 ai2 ai0
  have hown_drop : ∀ b ∈ dw.ownedList, (dropBlks m_after bs).blocks b = m_after.blocks b := fun b hb => by
    obtain ⟨blk', hb', hk', _⟩ := hwin_a.1.owned_heap b hb
    exact dropBlks_blocks_not_mem m_after bs (hslot.drop_blocks_eq_of_nonStack hstk hb' (by rw [hk']; decide)).1
  have hst_not_bs : dw.stBid ∉ bs := by
    obtain ⟨blk, hbm, _⟩ := hwin_c.1.owned_heap dw.stBid (by simp [DeflateWitness.ownedList]); exact hslot.not_mem_of_some hbm
  have heff_d := LocalEffect.post_drop hslot heff (fun _ _ hf => False.elim hf)
  have hmut_sub : ∀ b, (TouchesBlock mr b ∨ mb b) → b = sb ∨ (r.toNat > 0 ∧ PtrBlock bufPtr = some b) := fun b htm => by
    rw [hr_nat]; exact hmut_ok b htm
  refine ⟨⟨hos, hslot.drop_libGlobalsOk hlib_c hlib_a, .ptr sb soff, bufPtr, size, sb, soff, dw,
    nextIn, nextIn', availIn, availIn', r, rfl, rfl, hwin_c,
    hwin_a.congr_blocks hsb_drop hown_drop,
    fun hsi_c => (hsi_imp (hsi_c.congr_blocks hown_eq_mc
      ⟨readField?_congr_block prog.tags hsb_eq_mc, readField?_congr_block prog.tags hsb_eq_mc,
       readField?_congr_block prog.tags hsb_eq_mc, readField?_congr_block prog.tags hsb_eq_mc,
       readField?_congr_block prog.tags hsb_eq_mc⟩)).congr_blocks hown_drop
      ⟨readField?_congr_block prog.tags hsb_drop, readField?_congr_block prog.tags hsb_drop,
       readField?_congr_block prog.tags hsb_drop, readField?_congr_block prog.tags hsb_drop,
       readField?_congr_block prog.tags hsb_drop⟩,
    fun hacc_c => (hacc_imp (hacc_c.congr_block hsb_eq_mc)).congr_block hsb_drop,
    fun fld hm => by
      rw [readField?_congr_block prog.tags hsb_drop, hunch_s fld hm,
          readField?_congr_block prog.tags hsb_eq_mc],
    fun fld => by
      rw [readField?_congr_block prog.tags (hown_drop dw.stBid (by simp [DeflateWitness.ownedList])),
          hunch_d fld, readField?_congr_block prog.tags (hslot.agree dw.stBid hst_not_bs)],
    r_ni0, r_ai0,
    (readField?_congr_block prog.tags hsb_drop).trans r_ni',
    (readNatField?_congr_block prog.tags hsb_drop).trans r_ai',
    hrv, hr_nat, hai_eq, hz_ni,
    fun hpos => by
      obtain ⟨ib, ioff, bb, boff, e1, e2, e3, hrd_ni, hrd_buf, hpres_bb⟩ := hpos_ni hpos
      subst e1 e2
      have hpos_min : min availIn size.toNat > 0 := by omega
      rcases hin_or0 with hz | ⟨⟨_, _, iblk, hpi, hib_c, _⟩, _⟩; · omega
      cases hpi
      rcases hbuf_or0 with hz | hz | ⟨⟨_, _, bblk, hpb, hbb_c, _⟩, _⟩
      · omega
      · omega
      cases hpb
      have hib_not_bs := hslot.not_mem_of_some hib_c
      have hbb_not_bs := hslot.not_mem_of_some hbb_c
      refine ⟨ib, ioff, bb, boff, rfl, rfl, e3, hrd_ni.imp id ?_, ?_,
        hslot.drop_preservesOutsideRange hbb_not_bs hpres_bb⟩
      · rintro ⟨b', o', blk', hp', hb', hin', hby'⟩
        rw [e3] at hp'; cases hp'
        exact ⟨ib, _, blk', e3, (dropBlks_blocks_not_mem m_after bs hib_not_bs).trans hb', hin', hby'⟩
      · rcases hrd_buf with ⟨b', o', blk', hp', hb', hin', hby'⟩
        cases hp'
        exact ⟨bb, boff, blk', rfl, (dropBlks_blocks_not_mem m_after bs hbb_not_bs).trans hb', hin', hby'⟩,
    hslot.drop_preservesOutsideRange hsb_not_bs hpres_sb,
    LocalEffect.to_framePreserved heff_d
      (fun b _ hna => ⟨fun ht => hna (hmut_sub b (Or.inl ht)), fun hm => hna (hmut_sub b (Or.inr hm)), id⟩)
      (fun _ _ _ => id),
    LocalEffect.to_stackPostPreserved heff_d hmut_sub,
    LocalEffect.to_noHeapLeak heff_d (fun _ hf => False.elim hf),
    fun ht => let ⟨t, h⟩ := hti_imp (let ⟨t0, h0⟩ := ht; ⟨t0, (readNatField?_congr_block prog.tags hsb_eq_mc).trans h0⟩);
      ⟨t, (readNatField?_congr_block prog.tags hsb_drop).trans h⟩⟩,
    sb, soff, bufPtr, size, availIn, mr, mb, rfl, r_ai0, heff_d, hmut_ok⟩

/-- Verified `FrozenCallSpec` for `read_buf` matching `ReadBufPre'` / `FrozenReadBufPost'`. -/
noncomputable def readBufSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      deflateTU_fn_read_buf
      (ReadBufPre' prog gEnv m0 os0)
      (FrozenReadBufPost' prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local (readBufSpecs h userExt)
    deflateTU_fn_read_buf readBufAnn
    (ReadBufPre' prog gEnv m0 os0)
    (FrozenReadBufPost' prog gEnv m0 os0)
    h.prog_fns_read_buf readBufAnn_erase
    (fun p hp => by simp [deflateTU_fn_read_buf] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inl rfl)
    readBuf_post_ext
    readBuf_pre_mono
    readBuf_post_stack
    readBuf_post_drop
    (readBuf_vcFn h userExt)

end Zlib.Proof
