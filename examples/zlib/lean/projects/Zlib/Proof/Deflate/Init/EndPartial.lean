import Zlib.Proof.Deflate.Init.End

/-!
# `deflateEnd` on a partially allocated state (`Zlib.Proof.DeflateInitEndPartial`)

Spec `fend` used on the `deflateInit2_` failure path: the state block passes `deflateStateCheck`,
and each of `pending_buf` / `head` / `prev` / `window` is either `Z_NULL` or a distinct heap block.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

local macro "rd_strm " hs:term : tactic => `(tactic| (
  apply sh1_vcExprR_arrow $hs
  focus reg_lookup_tac
  focus decide
  focus exact List.not_mem_nil
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  focus (intro _p _hp; cases _hp)
  focus (simp only [dendV1]; vc_field_vals_tac)))

local macro "symheap_write_null1 " sh:ident " , " fld:term " , " fd:term : tactic => `(tactic| (
  try (unfold vcExprR; dsimp only)
  refine SymHeap1.vc_assign_eq_by_mem $sh
      (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? $fld = some $fd)).1
      rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
      (fun _ hp => by cases hp) (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]) (Or.inl rfl) ?_
  dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro _ $sh))


def optPtr : Option BlockId → Val
  | none => .null
  | some b => .ptr b 0

/-- Block facts for the optional buffers of a partially allocated state. -/
def DEndPartialBlocks (m : Mem) (sb st : BlockId) (opb ohd opv owin : Option BlockId) : Prop :=
  (∀ o ∈ [opb, ohd, opv, owin], ∀ b, o = some b →
    ∃ blk, m.blocks b = some blk ∧ blk.kind = .heap ∧ sb ≠ b ∧ st ≠ b) ∧
  (∀ b, opb = some b → ohd ≠ some b ∧ opv ≠ some b ∧ owin ≠ some b) ∧
  (∀ b, ohd = some b → opv ≠ some b ∧ owin ≠ some b) ∧
  (∀ b, opv = some b → owin ≠ some b)

def DeflateEndPartialPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ sb soff st opb ohd opv owin, args = [.ptr sb soff] ∧
    TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s") ∧
    DeflateStateCheckReady prog.tags m (.ptr sb soff) st ∧ sb ≠ st ∧
    (∃ op, readField? prog.tags m (.ptr sb soff) "z_stream_s" "opaque" = some op ∧
      (op = .null ∨ ∃ ob ooff, op = .ptr ob ooff)) ∧
    readField? prog.tags m (.ptr st 0) "internal_state" "pending_buf" = some (optPtr opb) ∧
    readField? prog.tags m (.ptr st 0) "internal_state" "head" = some (optPtr ohd) ∧
    readField? prog.tags m (.ptr st 0) "internal_state" "prev" = some (optPtr opv) ∧
    readField? prog.tags m (.ptr st 0) "internal_state" "window" = some (optPtr owin) ∧
    DEndPartialBlocks m sb st opb ohd opv owin

def DeflateEndPartialPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ sb soff st opb ohd opv owin r, args = [.ptr sb soff] ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr st 0) ∧
    readField? prog.tags m (.ptr st 0) "internal_state" "pending_buf" = some (optPtr opb) ∧
    readField? prog.tags m (.ptr st 0) "internal_state" "head" = some (optPtr ohd) ∧
    readField? prog.tags m (.ptr st 0) "internal_state" "prev" = some (optPtr opv) ∧
    readField? prog.tags m (.ptr st 0) "internal_state" "window" = some (optPtr owin) ∧
    ret = .int .i32 r ∧ (r.toInt = 0 ∨ r.toInt = -3) ∧
    readField? prog.tags m' (.ptr sb soff) "z_stream_s" "state" = some .null ∧
    LocalEffect m m' os os' [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] (fun _ => False) (fun _ => False)
      (fun b => b = st ∨ opb = some b ∨ ohd = some b ∨ opv = some b ∨ owin = some b) ∧
    (∀ fld, fld ≠ "state" →
      readField? prog.tags m' (.ptr sb soff) "z_stream_s" fld = readField? prog.tags m (.ptr sb soff) "z_stream_s" fld)

/-- `TRY_FREE(strm, strm->state->fld)` when the field is `Z_NULL`. -/
theorem dend_tryFreeNull {prog : Prog} {gEnv : Env}
    {contracts : ContractEnv} {retTy : CTy} {k : ContPost}
    {mI mc : Mem} {osI os : OSState} {sb st : BlockId} {soff : Int64} {op0 : Val}
    {v2 : FieldVals} {fr : BlockId → Prop} {fld : String} {fd : FieldDesc}
    {regs : RegEnv} {r1 : AnnStmt} {rest : List AnnStmt}
    (sh : SymHeap2 prog.tags mI osI mc os sb soff zStreamSchema (dendV1 st op0) []
      st 0 internalStateSchema v2 [] fr)
    (hregs : regs = [("status", .int .i32 stv, .int .i32), ("strm", .ptr sb soff, dendStrmTy)])
    (hf : internalStateSchema.field? fld = some fd)
    (hfty : ∃ t, fd.ty = .ptr t)
    (hv2 : v2 fld = some .null)
    (hcont : vcStmtListGen true prog zlibPointerConfig contracts gEnv retTy k
        { regs := regs, stack := [], mem := mc, os := os } (r1 :: rest)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv retTy k
      { regs := regs, stack := [], mem := mc, os := os } (dendFree fld :: r1 :: rest) := by
  subst hregs
  obtain ⟨t, ht⟩ := hfty
  rw [vcStmtListGen_cons_mk, dendFree, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk,
    vcStmtGen_ifStmt_none_mk]
  refine dend_arrow2 sh.s1 sh.s2 (by reg_lookup_tac) (by decide) List.not_mem_nil rfl
    (by simp [dendV1, FieldVals.set]) hf (by rw [ht]; rfl) hv2 ?_
  unfold vcBranch vcTruthy
  dsimp only
  refine ⟨fun hc => False.elim (by first | exact hc (by decide) | exact hc.elim | simp at hc), fun _ => ?_⟩
  (try vc_steps)
  exact hcont

/-- `TRY_FREE(strm, strm->state->fld)` for an optional buffer. -/
theorem dend_tryFreeOpt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {contracts : ContractEnv} {retTy : CTy} {k : ContPost}
    {mI mc : Mem} {osI os : OSState} {sb st : BlockId} {soff : Int64} {op0 : Val}
    {v2 : FieldVals} {fr : BlockId → Prop} {fld : String} {fd : FieldDesc} {o : Option BlockId}
    {regs : RegEnv} {r1 : AnnStmt} {rest : List AnnStmt}
    (hctr_zcf : contracts "zcfree" = some (zcfreeCallSpec (userExt := userExt) h.base).toCallContract)
    (sh : SymHeap2 prog.tags mI osI mc os sb soff zStreamSchema (dendV1 st op0) []
      st 0 internalStateSchema v2 [] fr)
    (hop_ok : op0 = .null ∨ ∃ ob ooff, op0 = .ptr ob ooff)
    (hregs : regs = [("status", .int .i32 stv, .int .i32), ("strm", .ptr sb soff, dendStrmTy)])
    (hf : internalStateSchema.field? fld = some fd)
    (hfty : ∃ t, fd.ty = .ptr t)
    (hv2 : v2 fld = some (optPtr o))
    (hblk : ∀ b, o = some b → ∃ blkI, mI.blocks b = some blkI ∧ blkI.kind = .heap ∧ sb ≠ b ∧ st ≠ b ∧ ¬ fr b)
    (hcont : ∀ m', SymHeap2 prog.tags mI osI m' os sb soff zStreamSchema (dendV1 st op0) []
        st 0 internalStateSchema v2 [] (fun x => fr x ∨ o = some x) →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv retTy k
        { regs := regs, stack := [], mem := m', os := os } (r1 :: rest)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv retTy k
      { regs := regs, stack := [], mem := mc, os := os } (dendFree fld :: r1 :: rest) := by
  cases o with
  | none =>
    have e : (fun x => fr x ∨ (none : Option BlockId) = some x) = fr :=
      funext fun x => propext ⟨fun h' => h'.elim id (fun h'' => by cases h''), Or.inl⟩
    exact dend_tryFreeNull sh hregs hf hfty hv2 (hcont mc (by rw [e]; exact sh))
  | some b =>
    obtain ⟨blkI, hbI, hkI, hne1, hne2, hnf⟩ := hblk b rfl
    have hbc := dend_blk sh hbI hne1 hne2 hnf
    have e : (fun x => fr x ∨ x = b) = (fun x => fr x ∨ some b = some x) :=
      funext fun x => propext ⟨fun h' => h'.imp id (fun h'' => by rw [h'']),
        fun h' => h'.imp id (fun h'' => (Option.some.inj h'').symm)⟩
    exact dend_tryFree h userExt hctr_zcf sh hop_ok hregs hf hfty hv2 hbI hkI hbc hkI hne1 hne2
      (fun m' sh' => hcont m' (by rw [← e]; exact sh'))

theorem deflateEndPartial_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (deflateEndSpecs h userExt)
      deflateTU_fn_deflateEnd deflateEndAnn
      (DeflateEndPartialPre prog gEnv m0 os0) (DeflateEndPartialPost prog gEnv m0 os0) := by
  let fchk := deflateStateCheckSpec h userExt
  let fzcf : CallSpec prog zlibPointerConfig (zlibExt userExt) := zcfreeCallSpec h.base
  have hsym_chk : fchk.spec.sym = "deflateStateCheck" := fchk.sym_eq
  have hsym_zcf : fzcf.sym = "zcfree" := rfl
  have hctr_zcf : (deflateEndSpecs h userExt).toContracts "zcfree" = some fzcf.toCallContract := by
    dsimp only [deflateEndSpecs]; rw [SpecEnv.toContracts_apply, ← hsym_zcf, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_chk : (deflateEndSpecs h userExt).toContracts "deflateStateCheck" =
      some fchk.spec.toCallContract := by
    dsimp only [deflateEndSpecs]
    rw [SpecEnv.toContracts_apply,
      Zlib.Proof.SpecEnv.insert_ne _ _ (by show "deflateStateCheck" ≠ fzcf.sym; rw [hsym_zcf]; decide),
      ← hsym_chk, Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, sb, soff, st, opb, ohd, opv, owin, rfl, htc, hscr, hsb', ⟨op0, hopF, hop_ok⟩,
    hpbF, hhdF, hpvF, hwnF, hblks⟩
  dsimp only [deflateTU_fn_deflateEnd, deflateEndAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [h.prog_fnStatics_deflateEnd, List.nil_append, h.globalEnv_eq]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  show vcStmtListGen _ _ _ _ _ _ _ _ _
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl (by decide) (by decide)
    h.prog_fnProtos_deflateStateCheck ?_
  dsimp only [CTy.unqual]; rw [hctr_chk]; dsimp only [CallSpec.toCallContract]
  refine ⟨hsym_chk, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
  vc_steps
  have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
      [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
    rw [fchk.paramTys_eq, fchk.variadic_eq]
    exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
  rw [hco]; dsimp only; rw [fchk.pre_eq]
  refine ⟨⟨hlib, .ptr sb soff, rfl, Or.inr ⟨sb, soff, rfl, htc, Or.inr ⟨st, hscr⟩⟩⟩, ?_⟩
  intro rv0 mc osc hpo0
  rw [fchk.post_eq] at hpo0
  rcases hpo0 with ⟨hmu, rfl, hlibc, strm', hargs', hdisj⟩
  injection hargs' with e; subst e
  have hrv0 : rv0 = .int .i32 0 := by
    rcases hdisj with ⟨hbad, _⟩ | ⟨_, hr⟩
    · exfalso
      rcases hbad with h0 | h0 | h0 | h0
      · cases h0
      · rw [hscr.2.1] at h0; cases h0
      · rw [hscr.2.2.1] at h0; cases h0
      · rw [hscr.1] at h0; cases h0
    · exact hr
  subst hrv0
  unfold vcBranch vcTruthy
  dsimp only
  refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
  have hok_s := zStreamLayoutOK_of_init h
  have hok_d := internalStateLayoutOK_of_init h
  have hstF := hscr.1
  have hzfF := hscr.2.2.1
  have hstH := hscr.2.2.2.1
  obtain ⟨status, hstatF, hstatMem⟩ := hscr.2.2.2.2.2
  have hs1 := (((typedCell_to_structAt_zStream h htc).withField (fld := "state") (by deflate_schema_field_tac)
    (readVal_of_readField?_schema hok_s rfl (by deflate_schema_field_tac) hstF)).withField (fld := "zfree")
    (by deflate_schema_field_tac) (readVal_of_readField?_schema hok_s rfl (by deflate_schema_field_tac) hzfF)).withField
    (fld := "opaque") (by deflate_schema_field_tac) (readVal_of_readField?_schema hok_s rfl (by deflate_schema_field_tac) hopF)
  obtain ⟨_, _, hstat_rv⟩ := readVal_i32_of_readIntField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) hstatF
  have hs2 := (((((DeflateStateCheckReady.to_structAt_empty h hscr).withField (fld := "status")
    (by deflate_schema_field_tac) (by exact hstat_rv)).withField (fld := "pending_buf") (by deflate_schema_field_tac)
    (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) hpbF)).withField (fld := "head")
    (by deflate_schema_field_tac) (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) hhdF)).withField
    (fld := "prev") (by deflate_schema_field_tac) (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) hpvF)).withField
    (fld := "window") (by deflate_schema_field_tac) (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) hwnF)
  have sh0 := (SymHeap2.init (os := osc) hsb' hs1 hs2).step_roExt (MemUnchanged.roExt hmu)
  refine dend_arrow2 sh0.s1 sh0.s2 (by reg_lookup_tac) (by decide) List.not_mem_nil rfl
    (by simp [FieldVals.set]) (by deflate_schema_field_tac) (by decide) (by vc_field_vals_tac) ?_
  refine ⟨List.not_mem_nil, ?_⟩
  dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, CTy.decay,
    vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, Sem.assignOpToBin?, vcBindVal]
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  rw [show vcPureCast? (CTy.int IntKind.i32) (Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits status)) =
    some (Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits status)) from by
      simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum,
        dend_ofInt_bmod]]
  dsimp only
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | trivial, ?_⟩
  intro bv' hbv'; subst hbv'
  obtain ⟨hbk, d1, d2, d3⟩ := hblks
  have hb_pb := hbk opb (by simp)
  have hb_hd := hbk ohd (by simp)
  have hb_pv := hbk opv (by simp)
  have hb_wn := hbk owin (by simp)
  refine dend_tryFreeOpt h userExt hctr_zcf sh0 hop_ok rfl (by deflate_schema_field_tac) (by exact ⟨_, rfl⟩)
    (by vc_field_vals_tac) (fun b hb => by
      obtain ⟨blk, h1, h2, h3, h4⟩ := hb_pb b hb
      exact ⟨blk, h1, h2, h3, h4, id⟩) (fun m1 sh1 => ?_)
  refine dend_tryFreeOpt h userExt hctr_zcf sh1 hop_ok rfl (by deflate_schema_field_tac) (by exact ⟨_, rfl⟩)
    (by vc_field_vals_tac) (fun b hb => by
      obtain ⟨blk, h1, h2, h3, h4⟩ := hb_hd b hb
      refine ⟨blk, h1, h2, h3, h4, ?_⟩
      rintro (h' | h')
      · exact h'
      · exact (d1 b h').1 hb) (fun m2 sh2 => ?_)
  refine dend_tryFreeOpt h userExt hctr_zcf sh2 hop_ok rfl (by deflate_schema_field_tac) (by exact ⟨_, rfl⟩)
    (by vc_field_vals_tac) (fun b hb => by
      obtain ⟨blk, h1, h2, h3, h4⟩ := hb_pv b hb
      refine ⟨blk, h1, h2, h3, h4, ?_⟩
      rintro ((h' | h') | h')
      · exact h'
      · exact (d1 b h').2.1 hb
      · exact (d2 b h').1 hb) (fun m3 sh3 => ?_)
  refine dend_tryFreeOpt h userExt hctr_zcf sh3 hop_ok rfl (by deflate_schema_field_tac) (by exact ⟨_, rfl⟩)
    (by vc_field_vals_tac) (fun b hb => by
      obtain ⟨blk, h1, h2, h3, h4⟩ := hb_wn b hb
      refine ⟨blk, h1, h2, h3, h4, ?_⟩
      rintro (((h' | h') | h') | h')
      · exact h'
      · exact (d1 b h').2.2 hb
      · exact (d2 b h').2 hb
      · exact d3 b h' hb) (fun m4 sh4 => ?_)
  obtain ⟨stblk, hstb, hstk, _⟩ := hstH
  obtain ⟨stblk4, hstb4, hmeta4, _⟩ := sh4.eff.2.2.2.1 st stblk hstb
    (Or.inl ⟨_, .tail _ (.head _), rfl⟩) sh4.notFreed2
  have hstk4 : stblk4.kind = .heap := hmeta4.2.2.2.1.trans hstk
  -- `ZFREE(strm, strm->state);`
  vc_steps
  rw [vcExprR_arrow_paren]
  rd_strm sh4.s1
  dsimp only [CTy.decay, CTy.unqual]
  change match (deflateEndSpecs h userExt).toContracts "zcfree" with | none => False | some spec => _
  rw [hctr_zcf]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs; rw [vcExprR_arrow_paren]
  rd_strm sh4.s1
  unfold vcCallArgs; vc_step
  rd_strm sh4.s1
  vc_steps
  have hco_zcf : Sem.coerceCallArgs m4 fzcf.paramTys fzcf.variadic
      [(op0, .ptr .void), (.ptr st 0, .typedef "voidpf" (.ptr .void))] = some [op0, .ptr st 0] := by
    have hp_zcf : fzcf.paramTys = [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] := rfl
    have hv_zcf : fzcf.variadic = false := rfl
    rw [hp_zcf, hv_zcf]
    rcases hop_ok with rfl | ⟨ob, ooff, rfl⟩ <;>
      simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  erw [hco_zcf]; dsimp only
  refine ⟨⟨op0, .ptr st 0, rfl, hop_ok, Or.inr ⟨st, stblk4, rfl, hstb4, hstk4⟩⟩, ?_⟩
  intro rv_z m5 os_z hpo_z
  rcases hpo_z with ⟨hos_z, _, hzc⟩; subst os_z
  rcases hzc with ⟨hbad, _⟩ | ⟨st', _, hpeq, _, _, hnext5, hnone5, hoth5⟩
  · cases hbad
  injection hpeq with h1 _; subst h1
  have heffA := sh4.eff_range1_block2.step_freeHeap hstb hstk hstb4 hnext5 hnone5 hoth5
  have hs5 := sh4.s1.of_blocks_eq (hoth5 sb hsb')
  have sh5 := SymHeap1.init (os := osc) hs5
  (try vc_unfold_to_loop); symheap_write; vc_steps
  symheap_write_null1 sh5 , "state" , ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩
  vc_steps
  have heff_tot := dend_le_norm (mr' := [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)])
    (fr' := fun b => b = st ∨ opb = some b ∨ ohd = some b ∨ opv = some b ∨ owin = some b)
    (heffA.trans sh5.eff)
    (by rintro b (rfl | h' | ⟨_, h'⟩)
        · exact Or.inl (Or.inr rfl)
        · exact h'.elim
        · exact h'.1.elim)
    (fun b h' => by rcases h' with ⟨⟨h', _⟩, _⟩ | h' <;> exact h')
    (fun b i ⟨r, hr, h'⟩ => ⟨r, by rcases List.mem_append.mp hr with h'' | h'' <;> exact h'', h'⟩)
    (fun b ⟨r, hr, h'⟩ => ⟨r, by rcases List.mem_append.mp hr with h'' | h'' <;> exact h'', h'⟩)
    (fun b => ⟨fun h' => by
        rcases h' with (((((h' | h') | h') | h') | h') | h') | ⟨h', _⟩ <;> first | exact h'.elim | simp [h'],
      fun h' => by rcases h' with h' | h' | h' | h' | h' <;> simp [h']⟩)
  have hlib' := LibGlobalsOk.of_localEffect_heaps hlib heff_tot (fun _ hb => False.elim hb)
      (fun r hr => by
        rcases List.mem_singleton.mp hr with rfl
        rcases htc with ⟨_, _, sblk0, hpt, hsb0, hsp0, _, _⟩; cases hpt
        exact ⟨sblk0, hsb0, hsp0⟩)
  have hnull := sh5.sAt.readField?_eq (fld := "state") (v := .null) rfl (by deflate_schema_field_tac)
    (by simp [FieldVals.set])
  have tr4 : ∀ fld, readField? prog.tags m4 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := by
    intro fld; unfold readField?
    cases hfl : fieldLayout? prog.tags (.structTy "z_stream_s") fld with
    | none => rfl
    | some p =>
      dsimp only [bind, Option.bind]
      exact sh4.readVal_unchanged1 (zStreamSchemaComplete_of_init h) hfl List.not_mem_nil
  have hfldE := fun fld (hne : fld ≠ "state") =>
    (sh5.readField?_unchanged (zStreamSchemaComplete_of_init h) rfl (by simp [hne])).trans
      ((readField?_congr_block prog.tags (hoth5 sb hsb')).trans (tr4 fld))
  exact ⟨fun _ => ⟨⟨by decide, by decide⟩, rfl, hlib', sb, soff, st, opb, ohd, opv, owin, _, rfl, hstF, hpbF,
      hhdF, hpvF, hwnF, rfl, Or.inr (by decide), hnull, heff_tot, hfldE⟩,
    fun _ => ⟨rfl, hlib', sb, soff, st, opb, ohd, opv, owin, _, rfl, hstF, hpbF, hhdF, hpvF, hwnF, rfl,
      Or.inl (by decide), hnull, heff_tot, hfldE⟩⟩

theorem DEndPartialBlocks.congr {m m' : Mem} {sb st : BlockId} {opb ohd opv owin : Option BlockId}
    (hb : ∀ b blk, m.blocks b = some blk → blk.kind = .heap → m'.blocks b = m.blocks b)
    (h : DEndPartialBlocks m sb st opb ohd opv owin) : DEndPartialBlocks m' sb st opb ohd opv owin := by
  refine ⟨fun o ho b hob => ?_, h.2⟩
  obtain ⟨blk, h1, h2, h3, h4⟩ := h.1 o ho b hob
  exact ⟨blk, (hb b blk h1 h2).trans h1, h2, h3, h4⟩

/-- `fend`: `FrozenCallSpec` for `deflateEnd` on a partially allocated state. -/
noncomputable def deflateEndPartialSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateEnd
      (DeflateEndPartialPre prog gEnv m0 os0) (DeflateEndPartialPost prog gEnv m0 os0) := by
  refine FrozenCallSpec.of_vcFn_localEffect (deflateEndSpecs h userExt)
    deflateTU_fn_deflateEnd deflateEndAnn
    (DeflateEndPartialPre prog gEnv m0 os0) (DeflateEndPartialPost prog gEnv m0 os0)
    h.prog_fns_deflateEnd deflateEndAnn_erase
    (fun p hp => by simp [deflateTU_fn_deflateEnd] at hp; subst hp; rfl)
    (Or.inl rfl) ?heff ?ext ?mono ?drop (deflateEndPartial_vcFn h userExt)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot
      ⟨_, sb_c, soff_c, _, _, _, _, _, rfl, htc, _⟩ ⟨_, _, sb, soff, _, _, _, _, _, _, hargF, _, _, _, _, _, _, _, _, heff, _⟩
    injection hargF with e2; injection e2 with e2a e2b; subst sb soff
    rcases htc with ⟨_, _, sblk0, hps, hsblk0, _⟩; cases hps
    refine ⟨_, _, _, _, heff, fun x hx => ⟨fun ht => ?_, id⟩⟩
    rcases ht with ⟨r, hr, hrb⟩; simp only [List.mem_singleton] at hr; subst hr
    dsimp only at hrb; subst hrb; exact hslot.not_mem_of_some hsblk0 hx
  case ext =>
    rintro m0' m1 m2 os0' os' args rv hle hblks
      ⟨hos, hlib, sb, soff, st, opb, ohd, opv, owin, r, ha, h1, h2, h3, h4, h5, hret, hr, hnull, heff, hfld⟩
    exact ⟨hos, LibGlobalsOk.congr_blocks hblks hlib, sb, soff, st, opb, ohd, opv, owin, r, ha, h1, h2, h3, h4, h5,
      hret, hr, (readField?_congr_block prog.tags (hblks sb)).trans hnull, heff.post_ext hle hblks,
      fun fld hne => (readField?_congr_block prog.tags (hblks sb)).trans (hfld fld hne)⟩
  case mono =>
    rintro m_clean m os args bs hslot
      ⟨hlib, sb, soff, st, opb, ohd, opv, owin, rfl, htc, hscr, hne, ⟨op, hop, hop_ok⟩, h1, h2, h3, h4, hblks⟩
    rcases htc with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
    have hsb_eq := hslot.agree sb (hslot.not_mem_of_some hsblk)
    obtain ⟨stblk, hstblk, _⟩ := hscr.2.2.2.1
    have hst_eq := hslot.agree st (hslot.not_mem_of_some hstblk)
    have hheap : ∀ b blk, m_clean.blocks b = some blk → blk.kind = .heap → m.blocks b = m_clean.blocks b :=
      fun b _ hb _ => hslot.agree b (hslot.not_mem_of_some hb)
    exact ⟨hslot.libGlobalsOk hlib, sb, soff, st, opb, ohd, opv, owin, rfl,
      ⟨sb, soff, sblk, rfl, hsb_eq.trans hsblk, hsperm, hsin, hsal⟩,
      hscr.congr_blocks hsb_eq hst_eq, hne,
      ⟨op, (readField?_congr_block prog.tags hsb_eq).trans hop, hop_ok⟩,
      (readField?_congr_block prog.tags hst_eq).trans h1, (readField?_congr_block prog.tags hst_eq).trans h2,
      (readField?_congr_block prog.tags hst_eq).trans h3, (readField?_congr_block prog.tags hst_eq).trans h4,
      hblks.congr hheap⟩
  case drop =>
    rintro m_clean m m_after os os' args rv bs hslot hstk
      ⟨hlib_c, sb_c, soff_c, st_c, _, _, _, _, rfl, htc, hscr, _⟩
      ⟨hos, hlib_a, sb, soff, st, opb, ohd, opv, owin, r, ha, h1, h2, h3, h4, h5, hret, hr, hnull, heff, hfld⟩
    injection ha with e2; injection e2 with e2a e2b; subst sb soff
    rcases htc with ⟨_, _, sblk, hpeq, hsblk, _⟩; cases hpeq
    have hsb_not := hslot.not_mem_of_some hsblk
    have hsb_eq := hslot.agree sb_c hsb_not
    have hst_c := (readField?_congr_block prog.tags hsb_eq).symm.trans h1
    have hst_eq : st = st_c := by
      have := hst_c.symm.trans hscr.1; injection this with hp; injection hp
    subst hst_eq
    obtain ⟨stblk, hstblk, _⟩ := hscr.2.2.2.1
    have hst_ag := hslot.agree st (hslot.not_mem_of_some hstblk)
    have hfr_not : ∀ b ∈ bs, ¬ (b = st ∨ opb = some b ∨ ohd = some b ∨ opv = some b ∨ owin = some b) :=
      fun b hb hf => by
        obtain ⟨blk, hbm, hbk, _⟩ := heff.2.2.2.2.1 b hf
        obtain ⟨sbk, hsbk, hsk⟩ := hslot.is_stack _ hb
        rw [hbm] at hsbk; cases hsbk; rw [hbk] at hsk; cases hsk
    exact ⟨hos, hslot.drop_libGlobalsOk hlib_c (hos ▸ hlib_a), sb_c, soff_c, st, opb, ohd, opv, owin, r, rfl,
      hst_c, (readField?_congr_block prog.tags hst_ag).symm.trans h2,
      (readField?_congr_block prog.tags hst_ag).symm.trans h3,
      (readField?_congr_block prog.tags hst_ag).symm.trans h4,
      (readField?_congr_block prog.tags hst_ag).symm.trans h5, hret, hr,
      (readField?_congr_block prog.tags (dropBlks_blocks_not_mem m_after bs hsb_not)).trans hnull,
      LocalEffect.post_drop hslot heff (fun b hb hf => hfr_not b hb hf),
      fun fld hne => (readField?_congr_block prog.tags (dropBlks_blocks_not_mem m_after bs hsb_not)).trans
        ((hfld fld hne).trans (readField?_congr_block prog.tags hsb_eq))⟩

end Zlib.Proof
