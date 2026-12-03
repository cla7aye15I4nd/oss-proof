import Zlib.Proof.Inflate.Dict
import Zlib.Proof.Inflate.SyncCopy
import Zlib.Proof.Inflate.Copy

/-!
# Safety & Bounded-Termination Proofs for Inflate Core & Export Bundle
(`Zlib.Proof.InflateCore`)

Provides:
1. `inflateEnd_frozenSpec` & `inflateEnd_safe`
2. `inflateInit2_frozenSpec` & `inflateInit2__safe`
3. `inflateInit_frozenSpec` & `inflateInit__safe`
4. `frozenInflateInternalSpecs` + all 12 non-`inflate()` `*_safe` theorems and 4 export `FrozenCallSpec`s
-/

namespace Zlib.Proof.InflateCore

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inflate Zlib.Proof
  Zlib.Proof.InflateReset Zlib.Proof.InflateInit Zlib.Proof.InflateAux
  Zlib.Proof.InflateDict Zlib.Proof.InflateSyncCopy Zlib.Proof.InflateCopy

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

private abbrev BV32 := BitVec IntKind.i32.bits
private abbrev BVU32 := BitVec IntKind.u32.bits
private abbrev BV64 := BitVec IntKind.u64.bits

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

local macro "vc_decl_state" : tactic => `(tactic| (
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩))

set_option hygiene false in
local macro "symheap_arrow_rhs1 " sh:ident " , " fld:term " , " fd:term " , " val:term : tactic => `(tactic| (
  first
  | refine SymHeap1.vc_assign_eq_by_mem $sh (cv := $val)
      (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? $fld = some $fd)).1
      rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
      (fun _ hp => by cases hp)
      (by dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast]; try simp only [Bool.false_eq_true, ↓reduceIte, bv_ofInt_valIntNum]; try first | rfl | decide)
      (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl trivial | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  | refine SymHeap1.vc_assign_eq_by_mem $sh (cv := $val)
      (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? $fld = some $fd)).1
      rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
      (fun _ hp => by cases hp)
      (by dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast]; try simp only [Bool.false_eq_true, ↓reduceIte, bv_ofInt_valIntNum]; try first | rfl | decide)
      (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl trivial | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  | refine SymHeap2.vc_assign_eq1_by_mem $sh (cv := $val)
      (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? $fld = some $fd)).1
      rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
      (fun _ hp => by cases hp)
      (by dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast]; try simp only [Bool.false_eq_true, ↓reduceIte, bv_ofInt_valIntNum]; try first | rfl | decide)
      (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl trivial | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro m_cur $sh))

set_option hygiene false in
local macro "symheap_arrow_rhs2 " sh:ident " , " fld:term " , " fd:term " , " val:term : tactic => `(tactic| (
  refine SymHeap2.vc_assign_eq2_by_mem $sh (cv := $val)
    (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? $fld = some $fd)).1
    rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
    (fun _ hp => by cases hp)
    (by dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast]; try simp only [Bool.false_eq_true, ↓reduceIte, bv_ofInt_valIntNum]; try first | rfl | decide)
    (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl trivial | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro m_cur $sh))

private theorem _root_.C99.Proof.LocalEffect.to_preservesOutsideRange1
    {m m' : Mem} {os os' : OSState} {sb : BlockId} {soff : Int64} {len : Nat}
    {alloced freed : BlockId → Prop}
    (hge0 : 0 ≤ soff.toInt)
    (heff : LocalEffect m m' os os' [(sb, soff.toInt.toNat, soff.toInt.toNat + len)]
      (fun _ => False) alloced freed)
    (hnf : ¬ freed sb := by intro h; exact False.elim h) :
    PreservesOutsideRange m m' sb soff len :=
  LocalEffect.to_preservesOutsideRange heff id hnf (fun i hin => by
    rcases hin with ⟨r, hr, _, hlo, hhi⟩
    rcases List.mem_singleton.mp hr with rfl
    dsimp only at hlo hhi; omega)

private theorem _root_.C99.Proof.LocalEffect.to_roExt_empty {m m' : Mem} {os : OSState}
    (heff : LocalEffect m m' os os [] (fun _ => False) (fun _ => False) (fun _ => False)) :
    ROExt m m' := by
  refine ⟨heff.1, fun b hlt => ?_, fun b blk hge hs => ?_⟩
  · cases hm : m.blocks b with
    | none =>
      cases hm' : m'.blocks b with
      | none => rfl
      | some blk' => exact absurd hlt (Nat.not_lt.mpr (heff.2.2.2.2.2 b blk' hm hm').1)
    | some blk => exact (heff.2.2.1 b (by simp [hm]) (touchesBlock_nil b) id id).trans hm
  · obtain ⟨_, _, hor⟩ := heff.2.2.2.2.2 b blk (m.fresh b hge) hs
    exact hor.elim id (fun hf => False.elim hf.1)

/-! ## 1. `inflateEnd` (`FrozenCallSpec` and `ContractSafe`) -/

def InflateEndCorePre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr, args = [strmPtr] ∧
    (strmPtr = .null ∨
     ∃ sb soff iw, strmPtr = .ptr sb soff ∧
       TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
       InflateStateInv prog.tags gEnv m strmPtr iw ∧
       sb ∉ iw.ownedList ∧ HeapBlocksFreshFromLib m0 os0 iw.ownedList)

def InflateEndCorePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr r, args = [strmPtr] ∧ ret = .int .i32 r ∧
    ((strmPtr = .null ∧ r.toInt = -2 ∧ MemBlocksUnchanged m m') ∨
     (∃ sb soff iw, strmPtr = .ptr sb soff ∧ r = 0 ∧
       InflateStateInv prog.tags gEnv m strmPtr iw ∧
       (∀ b ∈ iw.ownedList, m'.blocks b = none) ∧
       readField? prog.tags m' strmPtr "z_stream_s" "state" = some .null ∧
       PreservesOutsideRange m m' sb soff 112 ∧
       FramePreserved m m' (fun b => b = sb ∨ b ∈ iw.ownedList) ∧
       StackPostPreserved m m' (fun b => PtrBlock strmPtr = some b) ∧
       NoHeapLeak m m' (fun _ => False) ∧
       LocalEffect m m' os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
         (fun _ => False) (fun _ => False) (fun b => b ∈ iw.ownedList)))

private def inflateEndAnn : AnnStmt :=
  annotateCStmt {} inflateTU_fn_inflateEnd.body

private theorem inflateEndAnn_erase :
    inflateEndAnn.erase = inflateTU_fn_inflateEnd.body :=
  erase_annotateCStmt {} inflateTU_fn_inflateEnd.body

private noncomputable def inflateEndSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      (inflateStateCheckSpec h userExt).spec)
    (zcfreeCallSpec h.base)

theorem inflateEndCore_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (inflateEndSpecs h userExt)
      inflateTU_fn_inflateEnd inflateEndAnn
      (InflateEndCorePre prog gEnv m0 os0) (InflateEndCorePost prog gEnv m0 os0) := by
  let fchk := inflateStateCheckSpec h userExt
  let fzcf : CallSpec prog zlibPointerConfig (zlibExt userExt) := zcfreeCallSpec h.base
  have hsym_chk : fchk.spec.sym = "inflateStateCheck" := fchk.sym_eq
  have hsym_zcf : fzcf.sym = "zcfree" := rfl
  have hctr_zcf : (inflateEndSpecs h userExt).toContracts "zcfree" = some fzcf.toCallContract := by
    dsimp only [inflateEndSpecs]; rw [SpecEnv.toContracts_apply, ← hsym_zcf, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_chk : (inflateEndSpecs h userExt).toContracts "inflateStateCheck" =
      some fchk.spec.toCallContract := by
    dsimp only [inflateEndSpecs]
    rw [SpecEnv.toContracts_apply,
      Zlib.Proof.SpecEnv.insert_ne _ _ (by show "inflateStateCheck" ≠ fzcf.sym; rw [hsym_zcf]; decide),
      ← hsym_chk, Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, rfl, hst_or⟩
  dsimp only [inflateTU_fn_inflateEnd, inflateEndAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  vc_decl_state
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflateStateCheck ?_
  dsimp only [CTy.unqual]
  change match (inflateEndSpecs h userExt).toContracts "inflateStateCheck" with | none => False | some spec => _
  rw [hctr_chk]; dsimp only [CallSpec.toCallContract]
  refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm,
    congrArg (List.map CTy.unqual) fchk.paramTys_eq.symm, fchk.variadic_eq.symm, ?_⟩
  vc_steps
  rcases hst_or with rfl | ⟨sb, soff, iw, rfl, htc, hiw, hsb_not_own, hfresh⟩
  · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.null, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.null] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inl rfl)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨nofun, ⟨hlib, .null, rfl, Or.inl rfl⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, hos_chk, hlib', _, hargs', hdisj⟩; subst os_chk
    injection hargs' with hp'; subst hp'
    have hrv1 : rv_chk = .int .i32 1 := by
      rcases hdisj with ⟨_, hr⟩ | ⟨⟨_, hbad⟩, _⟩
      · exact hr
      · simp [InflateStateInv, readField?] at hbad
    subst hrv1
    exact ⟨fun _ => ⟨⟨by decide, by decide⟩, rfl, hlib', .null, BitVec.ofInt 32 (-2), rfl, rfl,
      Or.inl ⟨rfl, by decide, hmu⟩⟩, fun hc => False.elim (hc (by decide))⟩
  · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨nofun, ⟨hlib, .ptr sb soff, rfl, Or.inr ⟨iw, hiw⟩⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, hos_chk, hlib', _, hargs', hdisj⟩; subst os_chk
    injection hargs' with hp'; subst hp'
    have hrv0 : rv_chk = .int .i32 0 := by
      rcases hdisj with ⟨hbad, _⟩ | ⟨_, hr⟩
      · cases hbad
      · exact hr
    subst hrv0
    refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
    have hok_s := zStreamLayoutOK_of_init h
    have hok_i := inflateStateLayoutOK_of_init h
    have hne_sb_st : sb ≠ iw.stBid := fun heq => hsb_not_own (heq ▸ by simp [InflateWitness.ownedList])
    obtain ⟨op0, hs_op, hop_ok⟩ := hiw.2.2.2.2.2.1
    obtain ⟨stblk0, hstb0, hstk0, _⟩ := hiw.1
    let winVal0 : Val := match iw.win? with | none => .null | some wb => .ptr wb 0
    have hwin0_f : readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "window" = some winVal0 := by
      rcases hiw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwm⟩
      cases hw : iw.win? with
      | none => simp only [winVal0, hw] at hwm ⊢; exact hwm.1
      | some wb => simp only [winVal0, hw] at hwm ⊢; exact hwm.2.2.1
    have sh_s := (((SymHeap1.init (os := os) (TypedCell.to_structAt_empty hok_s htc)).withField
      (fld := "state") (by zlib_schema_field_tac)
      (readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac) hiw.2.2.1)).withField
      (fld := "zfree") (by zlib_schema_field_tac)
      (readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac) hiw.2.2.2.2.1)).withField
      (fld := "opaque") (by zlib_schema_field_tac)
      (readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac) hs_op) |>.step_roExt (MemUnchanged.roExt hmu)
    -- `state = (struct inflate_state FAR *)strm->state;`
    symheap_read
    dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
      vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, Sem.assignOpToBin?, vcBindVal]
    simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by decide, by first | trivial | rfl, Or.inr ⟨iw.stBid, 0, rfl⟩, ?_⟩
    rintro _ rfl
    try refine ⟨nofun, ?_⟩
    let regs_end : List (String × Val × CTy) :=
      [("state", .ptr iw.stBid 0, .ptr (.structTy "inflate_state")),
       ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]
    let vals_s_init : FieldVals :=
      ((FieldVals.empty.set "state" (.ptr iw.stBid 0)).set "zfree" (.fnPtr "zcfree")).set "opaque" op0
    -- Join after `if (state->window != Z_NULL) ZFREE(strm, state->window);`
    refine vcStmtListGen_if_join
      (fun s' =>
        s'.regs = regs_end ∧ s'.stack = [] ∧ s'.os = os ∧
        s'.mem.blocks iw.stBid = some stblk0 ∧
        (∀ wb, iw.win? = some wb → s'.mem.blocks wb = none) ∧
        StructAt prog.tags s'.mem sb soff zStreamSchema true vals_s_init ∧
        LocalEffect m s'.mem os os [] (fun _ => False) (fun _ => False) (fun b => iw.win? = some b)) ?_ ?_
    · rw [vcExprR_binary_mk]
      refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
        (by zlib_schema_field_tac) (by decide)
        ((readField?_congr_block prog.tags (hmu.2 iw.stBid)).trans hwin0_f) ?_
      cases hwin_opt : iw.win? with
      | none =>
        have hwin0_null : winVal0 = .null := by simp [winVal0, hwin_opt]
        rw [hwin0_null]; vc_steps
        refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
        (try vc_unfold_to_loop); (try dsimp only [kJoinOf, SymState.exitBlock, RegEnv.set, regs_end])
        repeat refine ⟨rfl, ?_⟩
        exact ⟨
          (hmu.2 iw.stBid).trans hstb0, (fun _ h => by cases h),
          sh_s.sAt, le_widen (LocalEffect.of_roExt (MemUnchanged.roExt hmu))
            (fun _ h => by cases h) (fun _ h => h) (fun _ h => h) (fun _ => ⟨False.elim, fun h => by cases h⟩)⟩
      | some wb =>
        have hwin0_ptr : winVal0 = .ptr wb 0 := by simp [winVal0, hwin_opt]
        rw [hwin0_ptr]; vc_steps
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        rcases hiw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwm⟩
        rw [hwin_opt] at hwm
        rcases hwm with ⟨_, _, _, wblk, hmwb, hwk, _⟩
        have hne_wb_st : wb ≠ iw.stBid := hiw.2.1 wb hwin_opt
        have hne_wb_sb : wb ≠ sb := fun heq => hsb_not_own (heq ▸ by simp [InflateWitness.ownedList, hwin_opt])
        try dsimp only [kJoinOf]
        (try vc_steps)
        rw [vcExprR_arrow_paren]; symheap_read
        dsimp only [CTy.decay, CTy.unqual]
        change match (inflateEndSpecs h userExt).toContracts "zcfree" with | none => False | some spec => _
        rw [hctr_zcf]; dsimp only [CallSpec.toCallContract]
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        unfold vcCallArgs; rw [vcExprR_arrow_paren]; symheap_read
        unfold vcCallArgs; vc_step
        refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
          (by zlib_schema_field_tac) (by decide)
          ((readField?_congr_block prog.tags (hmu.2 iw.stBid)).trans hwin0_f) ?_
        rw [hwin0_ptr]; vc_steps
        have hco_zcf : Sem.coerceCallArgs m_chk fzcf.paramTys fzcf.variadic
            [(op0, .ptr .void), (.ptr wb 0, .typedef "voidpf" (.ptr .void))] = some [op0, .ptr wb 0] := by
          have hp_zcf : fzcf.paramTys = [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] := rfl
          have hv_zcf : fzcf.variadic = false := rfl
          rw [hp_zcf, hv_zcf]
          rcases hop_ok with rfl | ⟨ob, ooff, rfl⟩ <;>
            simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
        erw [hco_zcf]; dsimp only
        refine ⟨⟨op0, .ptr wb 0, rfl, hop_ok, Or.inr ⟨wb, wblk, rfl, (hmu.2 wb).trans hmwb, hwk⟩⟩, ?_⟩
        intro rv_z m_z os_z hpo_z
        rcases hpo_z with ⟨hos_z, _, hzc⟩; subst os_z
        rcases hzc with ⟨hbad, _⟩ | ⟨wb', _, hpeq, _, _, hnext_z, hnone_z, hoth_z⟩
        · cases hbad
        injection hpeq with h1 _; subst h1
        have heff_w : LocalEffect m m_z os os [] (fun _ => False) (fun _ => False) (fun b => iw.win? = some b) := by
          refine ⟨Nat.le_trans hmu.1 hnext_z, rfl, ?_,
            (fun _ _ _ h _ => by rcases h with h | h; exact False.elim (touchesBlock_nil _ h); exact False.elim h),
            (fun b hb => by
              rw [hwin_opt] at hb; injection hb with h1; subst h1
              exact ⟨wblk, hmwb, hwk, hnone_z⟩),
            fun b bx hnm hsz => by
              by_cases hbw : b = wb
              · subst hbw; rw [hnone_z] at hsz; cases hsz
              · rw [hoth_z b hbw, hmu.2 b, hnm] at hsz; cases hsz⟩
          intro b _ _ _ hnf
          have hne : b ≠ wb := fun heq => hnf (by simp [hwin_opt, heq])
          exact (hoth_z b hne).trans (hmu.2 b)
        (try vc_unfold_to_loop); (try dsimp only [kJoinOf, SymState.exitBlock, RegEnv.set, regs_end])
        repeat refine ⟨rfl, ?_⟩
        exact ⟨
          (hoth_z iw.stBid hne_wb_st.symm).trans ((hmu.2 iw.stBid).trans hstb0),
          (fun wb1 hw1 => by injection hw1 with h1; subst h1; exact hnone_z),
          sh_s.sAt.congr_blocks (hoth_z sb hne_wb_sb.symm), by simpa [hwin_opt] using heff_w⟩
    · -- Continuation: `ZFREE(strm, strm->state); strm->state = Z_NULL; return Z_OK;`
      rintro ⟨regs1, stk1, m1, os1⟩ ⟨hregs1, hstk1, hos1, hst1, hwn1, hs1, heff1⟩
      dsimp only [vals_s_init] at hregs1 hstk1 hos1 hst1 hwn1 hs1 heff1
      rw [hregs1, hstk1, hos1]; dsimp only [regs_end]
      have sh1 := SymHeap1.init (os := os) hs1
      vc_steps
      rw [vcExprR_arrow_paren]; symheap_read
      dsimp only [CTy.decay, CTy.unqual]
      change match (inflateEndSpecs h userExt).toContracts "zcfree" with | none => False | some spec => _
      rw [hctr_zcf]; dsimp only [CallSpec.toCallContract]
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      unfold vcCallArgs; rw [vcExprR_arrow_paren]; symheap_read
      unfold vcCallArgs; vc_step; symheap_read; vc_steps
      have hco_zcf2 : Sem.coerceCallArgs m1 fzcf.paramTys fzcf.variadic
          [(op0, .ptr .void), (.ptr iw.stBid 0, .typedef "voidpf" (.ptr .void))] = some [op0, .ptr iw.stBid 0] := by
        have hp_zcf : fzcf.paramTys = [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] := rfl
        have hv_zcf : fzcf.variadic = false := rfl
        rw [hp_zcf, hv_zcf]
        rcases hop_ok with rfl | ⟨ob, ooff, rfl⟩ <;>
          simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
      erw [hco_zcf2]; dsimp only
      refine ⟨⟨op0, .ptr iw.stBid 0, rfl, hop_ok, Or.inr ⟨iw.stBid, stblk0, rfl, hst1, hstk0⟩⟩, ?_⟩
      intro rv_z2 m2 os2 hpo_z2
      rcases hpo_z2 with ⟨hos_z2, _, hzc2⟩; subst os2
      rcases hzc2 with ⟨hbad, _⟩ | ⟨st', _, hpeq, _, _, hnext_z2, hnone_z2, hoth_z2⟩
      · cases hbad
      injection hpeq with h1 _; subst h1
      have hs2 : StructAt prog.tags m2 sb soff zStreamSchema true vals_s_init :=
        hs1.congr_blocks (hoth_z2 sb hne_sb_st)
      have sh2 := SymHeap1.init (os := os) hs2
      -- `strm->state = Z_NULL; return Z_OK;`
      (try vc_unfold_to_loop); symheap_write; vc_steps
      symheap_write_null1 sh2 , "state" , ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩
      let sh3 := sh2
      let m3 := sh3.mem
      vc_steps
      have heff12 : LocalEffect m m2 os os [] (fun _ => False) (fun _ => False) (fun b => b ∈ iw.ownedList) := by
        rcases heff1 with ⟨hn1, _, hp1, _, hfr1, hal1⟩
        refine ⟨Nat.le_trans hn1 hnext_z2, rfl, ?_,
          (fun _ _ _ h _ => by rcases h with h | h; exact False.elim (touchesBlock_nil _ h); exact False.elim h),
          fun b hb => ?_, fun b bx hnm hs2' => ?_⟩
        · intro b hs _ _ hnf
          have hne_st : b ≠ iw.stBid := fun heq => hnf (heq ▸ by simp [InflateWitness.ownedList])
          have hnf1 : ¬ iw.win? = some b := fun hw => hnf (by simp [InflateWitness.ownedList, hw])
          exact (hoth_z2 b hne_st).trans (hp1 b hs (touchesBlock_nil b) id hnf1)
        · simp only [InflateWitness.ownedList, List.mem_cons] at hb
          rcases hb with rfl | hwm
          · exact ⟨stblk0, hstb0, hstk0, hnone_z2⟩
          · cases hw : iw.win? with
            | none => simp [hw] at hwm
            | some wb =>
              rw [hw] at hwm; simp only [Option.toList_some, List.mem_singleton] at hwm; subst b
              obtain ⟨wblk, hmwb, hwk, hnone_w1⟩ := hfr1 wb hw
              exact ⟨wblk, hmwb, hwk, (hoth_z2 wb (hiw.2.1 wb hw)).trans hnone_w1⟩
        · by_cases hbst : b = iw.stBid
          · subst hbst; rw [hnone_z2] at hs2'; cases hs2'
          · rw [hoth_z2 b hbst] at hs2'
            obtain ⟨hg, hlt, hdisj⟩ := hal1 b bx hnm hs2'
            exact ⟨hg, Nat.lt_of_lt_of_le hlt hnext_z2, hdisj⟩
      have heff_tot : LocalEffect m m3 os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
          (fun _ => False) (fun _ => False) (fun b => b ∈ iw.ownedList) := by
        have hr := heff12.trans sh3.eff
        rcases hr with ⟨hn, _, hp, hm, hfr, hal⟩
        refine ⟨hn, rfl, ?_, ?_, ?_, ?_⟩
        · intro x hs hnt _ hnf
          exact hp x hs (by simpa [zStreamSchema] using hnt) (by rintro (h | h | ⟨_, h⟩) <;> exact False.elim h)
            (by rintro (h | ⟨h, _⟩); exact hnf h; exact False.elim h)
        · intro x bx hbx htm hnf
          obtain ⟨bx', hbx', hmeta, hbytes⟩ := hm x bx hbx
            (htm.imp (fun h => by simpa [zStreamSchema] using h) (fun h => False.elim h))
            (by rintro (h | ⟨h, _⟩); exact hnf h; exact False.elim h)
          exact ⟨bx', hbx', hmeta, fun _ i hni => hbytes
            (by rintro (h | h | ⟨_, h⟩) <;> exact False.elim h) i (by simpa [zStreamSchema] using hni)⟩
        · intro x hfx
          exact hfr x (Or.inl hfx)
        · intro x bx hnx hs3'
          obtain ⟨hg, hlt, hdisj⟩ := hal x bx hnx hs3'
          exact ⟨hg, hlt, hdisj.imp id fun ⟨ha, _⟩ => by rcases ha with ⟨h, _⟩ | h <;> exact False.elim h⟩
      have hlib' : LibGlobalsOk prog gEnv m0 os0 m3 os := by
        rcases htc with ⟨_, _, sblk0, hpt, hsb0, hsp0, _, _⟩; cases hpt
        refine LibGlobalsOk.of_localEffect_heaps_rw hlib heff_tot (fun _ hb => False.elim hb)
          (fun r hr => by rcases List.mem_singleton.mp hr with rfl; exact ⟨sblk0, hsb0, hsp0⟩)
      have hsoff_ge0 : 0 ≤ soff.toInt := by
        rcases htc with ⟨_, _, _, hpt, _, _, hin0, _⟩; cases hpt; exact (inBounds_iff.mp hin0).1
      have hsp_st : StackPostPreserved m m3 (fun b => PtrBlock (.ptr sb soff) = some b) := by
        refine ⟨heff_tot.1, fun b blk hbm hk => ?_⟩
        have hnf : b ∉ iw.ownedList := fun hm => by
          obtain ⟨_, hhb, hhk, _⟩ := hiw.owned_heap b hm; rw [hbm] at hhb; cases hhb; rw [hk] at hhk; cases hhk
        refine ⟨fun hne => heff_tot.2.2.1 b (by simp [hbm])
            (by rintro ⟨r, hr, hrb⟩; rcases List.mem_singleton.mp hr with rfl; dsimp only at hrb; exact hne (by simp [PtrBlock, hrb])) id hnf |>.trans hbm, ?_⟩
        by_cases hxb : b = sb
        · subst b
          obtain ⟨blk', hbm', hmeta, _⟩ := heff_tot.2.2.2.1 sb blk hbm (Or.inl ⟨_, .head _, rfl⟩) hnf
          exact ⟨blk', hbm', hmeta.2.2.2.1.trans hk⟩
        · exact ⟨blk, (heff_tot.2.2.1 b (by simp [hbm])
            (by rintro ⟨r, hr, hrb⟩; rcases List.mem_singleton.mp hr with rfl; dsimp only at hrb; exact hxb hrb.symm) id hnf).trans hbm, hk⟩
      exact ⟨rfl, hlib', .ptr sb soff, 0, rfl, rfl, Or.inr ⟨sb, soff, iw, rfl, rfl, hiw,
        fun b hb => (heff_tot.2.2.2.2.1 b hb).choose_spec.2.2,
        sh3.sAt.readField?_eq (fld := "state") (v := .null),
        LocalEffect.to_preservesOutsideRange1 hsoff_ge0 heff_tot hsb_not_own,
        LocalEffect.to_framePreserved heff_tot
          (fun b _ hna => ⟨by rintro ⟨r, hr, hrb⟩; rcases List.mem_singleton.mp hr with rfl; dsimp only at hrb; exact hna (Or.inl hrb.symm),
            id, fun hf => hna (Or.inr hf)⟩)
          (fun _ _ _ => id),
        hsp_st, LocalEffect.to_noHeapLeak heff_tot (fun _ h => False.elim h), heff_tot⟩⟩

noncomputable def inflateEndCoreSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateEnd
      (InflateEndCorePre prog gEnv m0 os0) (InflateEndCorePost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (inflateEndSpecs h userExt)
    inflateTU_fn_inflateEnd inflateEndAnn
    (InflateEndCorePre prog gEnv m0 os0) (InflateEndCorePost prog gEnv m0 os0)
    h.prog_fns_inflateEnd inflateEndAnn_erase
    (fun p hp => by simp [inflateTU_fn_inflateEnd] at hp; subst hp; rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, sp0, rfl, hpre_or⟩ ⟨hos, _, sp1, r, hargs1, _, hpost_or⟩
      injection hargs1 with ha1; subst ha1 hos
      rcases hpost_or with ⟨rfl, _, hmu⟩ | ⟨sb, so, iw, rfl, _, _, _, _, _, _, _, _, heff⟩
      · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False),
          LocalEffect.of_roExt (MemUnchanged.roExt hmu), fun x _ => ⟨touchesBlock_nil x, id⟩⟩
      · rcases hpre_or with hbad | ⟨sb0, so0, iw0, hpt, ⟨_, _, sblk0, hpt2, hsb0, _⟩, _⟩
        · cases hbad
        injection hpt with h1 h2; subst h1 h2; cases hpt2
        refine ⟨_, _, _, _, heff, fun x hx => ⟨?_, id⟩⟩
        rintro ⟨r, hr, hrx⟩; simp at hr; subst hr; rw [← hrx] at hx; exact hslot.not_mem_of_some hsb0 hx)
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks ⟨hos, hlib, sp, r, hargs, hret, hdisj⟩
      exact ⟨hos, LibGlobalsOk.congr_blocks hblks hlib, sp, r, hargs, hret, hdisj.imp
        (fun ⟨h1, h2, hmu⟩ => ⟨h1, h2, ⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩⟩)
        (fun ⟨sb, so, iw, hsp, hr0, hiw, hnone, hst, hpor, hfp, hsp_st, hnhl, heff⟩ => by
          subst hsp
          exact ⟨sb, so, iw, rfl, hr0, hiw, fun b hb => (hblks b).trans (hnone b hb),
            (readField?_congr_block prog.tags (hblks sb)).trans hst,
            PreservesOutsideRange.congr_blocks_right hblks hpor,
            FramePreserved.congr_blocks_right hblks hfp,
            StackPostPreserved.congr_blocks_right hle hblks hsp_st,
            NoHeapLeak.congr_blocks_right hblks hnhl, heff.post_ext hle hblks⟩)⟩)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, sp, rfl, hor⟩
      refine ⟨hslot.libGlobalsOk hlib, sp, rfl, hor.imp id fun ⟨sb, so, iw, hsp, htc, hiw, hnot, hfr⟩ => by
        subst hsp
        rcases htc with ⟨_, _, sblk0, hpt, hsb0, hp0, hin0, hal0⟩; cases hpt
        exact ⟨sb, so, iw, rfl, ⟨sb, so, sblk0, rfl, hslot.blocks_eq_of_some hsb0, hp0, hin0, hal0⟩,
          hslot.inflateStateInv (by simp [hsb0]) hiw, hnot, hfr⟩⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot _
        ⟨hlib_c, sp0, rfl, hpre_or⟩ ⟨hos_a, hlib_a, sp1, r, hargs1, hret, hpost_or⟩
      subst os'
      injection hargs1 with ha1; subst ha1
      refine ⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, sp0, r, rfl, hret, ?_⟩
      rcases hpost_or with ⟨rfl, hrm2, hmu⟩ | ⟨sb, so, iw, rfl, hr0, hiw_m, hnone, hst, hpor, _, _, hnhl, heff⟩
      · exact Or.inl ⟨rfl, hrm2, hslot.drop_memBlocksUnchanged hmu⟩
      · rcases hpre_or with hbad | ⟨sb0, so0, iw0, hpt, ⟨_, _, sblk0, hpt2, hsb0, _⟩, hiw0, _⟩
        · cases hbad
        injection hpt with h1 h2; subst h1 h2; cases hpt2
        have hnot_sb := hslot.not_mem_of_some hsb0
        have hiw_eq : iw = iw0 := hiw_m.toPreReset.unique (hslot.inflateStateInv (by simp [hsb0]) hiw0).toPreReset
        subst iw
        have hdsb := dropBlks_blocks_not_mem m_after bs hnot_sb
        have heff_d := heff.post_drop hslot (fun b hb hf =>
          hslot.not_mem_of_some (hiw0.owned_heap b hf).choose_spec.1 hb)
        have hsp_st_d : StackPostPreserved m_clean (dropBlks m_after bs) (fun b => PtrBlock (.ptr sb so) = some b) := by
          refine ⟨heff_d.1, fun b blk hbm hk => ?_⟩
          have hnf : b ∉ iw0.ownedList := fun hm => by
            obtain ⟨_, hhb, hhk, _⟩ := hiw0.owned_heap b hm; rw [hbm] at hhb; cases hhb; rw [hk] at hhk; cases hhk
          refine ⟨fun hne => heff_d.2.2.1 b (by simp [hbm])
              (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; dsimp only at hrb; exact hne (by simp [PtrBlock, hrb])) id hnf |>.trans hbm, ?_⟩
          by_cases hxb : b = sb
          · subst b
            obtain ⟨blk', hbm', hmeta, _⟩ := heff_d.2.2.2.1 sb blk hbm (Or.inl ⟨_, .head _, rfl⟩) hnf
            exact ⟨blk', hbm', hmeta.2.2.2.1.trans hk⟩
          · exact ⟨blk, (heff_d.2.2.1 b (by simp [hbm])
              (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hxb hrb.symm) id hnf).trans hbm, hk⟩
        exact Or.inr ⟨sb, so, iw0, rfl, hr0, hiw0,
          fun b hb => (dropBlks_blocks_not_mem m_after bs (hslot.not_mem_of_some (hiw0.owned_heap b hb).choose_spec.1)).trans (hnone b hb),
          (readField?_congr_block prog.tags hdsb).trans hst,
          hslot.drop_preservesOutsideRange hnot_sb hpor,
          LocalEffect.to_framePreserved heff_d
            (fun b _ hna => ⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hna (Or.inl hrb.symm),
              id, fun hf => hna (Or.inr hf)⟩) (fun _ _ _ => id),
          hsp_st_d, hslot.drop_noHeapLeak hnhl, heff_d⟩)
    (inflateEndCore_vcFn h userExt)

/-- Frozen export spec for `inflateEnd` matching `FrozenInflateExportSpecs.inflateEnd`! -/
noncomputable def inflateEnd_frozenSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateEnd
      (InflateEndPre prog gEnv m0 os0) (FrozenInflateEndPost prog gEnv m0 os0) :=
  (inflateEndCoreSpec h userExt).adapt
    (Pre2 := InflateEndPre prog gEnv m0 os0) (Post2 := FrozenInflateEndPost prog gEnv m0 os0)
    (fun _ _ _ ⟨hlib, sp, sb, so, iw, hargs, hsp, htc, hiw, hnot, hfr⟩ =>
      ⟨hlib, sp, hargs, Or.inr ⟨sb, so, iw, hsp, htc, hiw, hnot, hfr⟩⟩)
    (fun m os args rv m' os' ⟨_, sp0, sb0, so0, iw0, hargs0, hsp0, _, hiw0, _, _⟩
        ⟨hos, hlib', sp1, r, hargs1, hret, hpost_or⟩ => by
      subst hos hsp0; rw [hargs0] at hargs1; injection hargs1 with ha1; subst ha1
      rcases hpost_or with ⟨hbad, _⟩ | ⟨sb, so, iw, hpt, rfl, hiw_m, hnone, hst, hpor, hfp, hsp_st, hnhl, heff⟩
      · cases hbad
      injection hpt with h1 h2; subst h1 h2
      have hiw_eq : iw = iw0 := hiw_m.toPreReset.unique hiw0.toPreReset; subst iw
      exact ⟨⟨hret, rfl, hlib', .ptr sb0 so0, sb0, so0, iw0, hargs0, rfl, hiw0, hnone, hst, hpor, hfp, hsp_st, hnhl⟩,
        sb0, so0, iw0, hargs0, hiw0, heff⟩)
    (fun hslot ⟨hlib, sp, sb, so, iw, hargs, hsp, htc, hiw, hnot, hfr⟩ => by
      subst hsp hargs
      rcases htc with ⟨_, _, sblk0, hpt, hsb0, hp0, hin0, hal0⟩; cases hpt
      exact ⟨hslot.libGlobalsOk hlib, .ptr sb so, sb, so, iw, rfl, rfl,
        ⟨sb, so, sblk0, rfl, hslot.blocks_eq_of_some hsb0, hp0, hin0, hal0⟩,
        hslot.inflateStateInv (by simp [hsb0]) hiw, hnot, hfr⟩)
    (fun hslot ⟨_, sp0, sb0, so0, _, hargs0, hsp0, htc0, _, _, _⟩
        ⟨⟨_, _, _, sp, sb, so, _, hargs, hsp, _, _, _, _, _, hsp_st, _⟩, _⟩ => by
      subst hsp0 hsp hargs0
      injection hargs with hpt; injection hpt with h1 h2; subst h1 h2
      rcases htc0 with ⟨_, _, sblk0, hp2, hsb0, _⟩; cases hp2
      exact ⟨hsp_st.1,
        fun b hb blk hbm hk => (hsp_st.2 b blk hbm hk).1
          (by simp only [PtrBlock, Option.some.injEq]; intro heq; exact hslot.not_mem_of_some hsb0 (heq ▸ hb)),
        fun b blk hbm hk => (hsp_st.2 b blk hbm hk).2⟩)
    (fun {m_clean m m_after os os' args rv bs} hslot _
        ⟨hlib_c, sp0, sb0, so0, iw0, hargs0, hsp0, htc0, hiw0, _, _⟩
        ⟨⟨hret, hos, hlib_a, sp, sb, so, iw, hargs, hsp, hiw_m, hnone, hst, hpor, _, _, hnhl⟩,
         sb1, so1, iw1, hargs1, hiw1, heff⟩ => by
      subst hos hsp0 hsp hargs0
      injection hargs with hpt; injection hpt with h1 h2; subst h1 h2
      injection hargs1 with hpt1; injection hpt1 with h1 h2; subst h1 h2
      rcases htc0 with ⟨_, _, sblk0, hp2, hsb0, _⟩; cases hp2
      have hnot_sb := hslot.not_mem_of_some hsb0
      have hiw_m0 := hslot.inflateStateInv (by simp [hsb0]) hiw0
      have hiw_eq : iw = iw0 := hiw_m.toPreReset.unique hiw_m0.toPreReset; subst iw
      have hiw1_eq : iw1 = iw0 := hiw1.toPreReset.unique hiw_m0.toPreReset; subst iw1
      have hdsb := dropBlks_blocks_not_mem m_after bs hnot_sb
      have heff_d := heff.post_drop hslot (fun b hb hf =>
        hslot.not_mem_of_some (hiw0.owned_heap b hf).choose_spec.1 hb)
      have hsp_st_d : StackPostPreserved m_clean (dropBlks m_after bs) (fun b => PtrBlock (.ptr sb0 so0) = some b) := by
        refine ⟨heff_d.1, fun b blk hbm hk => ?_⟩
        have hnf : b ∉ iw0.ownedList := fun hm => by
          obtain ⟨_, hhb, hhk, _⟩ := hiw0.owned_heap b hm; rw [hbm] at hhb; cases hhb; rw [hk] at hhk; cases hhk
        refine ⟨fun hne => heff_d.2.2.1 b (by simp [hbm])
            (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; dsimp only at hrb; exact hne (by simp [PtrBlock, hrb])) id hnf |>.trans hbm, ?_⟩
        by_cases hxb : b = sb0
        · subst b
          obtain ⟨blk', hbm', hmeta, _⟩ := heff_d.2.2.2.1 sb0 blk hbm (Or.inl ⟨_, .head _, rfl⟩) hnf
          exact ⟨blk', hbm', hmeta.2.2.2.1.trans hk⟩
        · exact ⟨blk, (heff_d.2.2.1 b (by simp [hbm])
            (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hxb hrb.symm) id hnf).trans hbm, hk⟩
      exact ⟨⟨hret, rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, .ptr sb0 so0, sb0, so0, iw0, rfl, rfl, hiw0,
        fun b hb => (dropBlks_blocks_not_mem m_after bs (hslot.not_mem_of_some (hiw0.owned_heap b hb).choose_spec.1)).trans (hnone b hb),
        (readField?_congr_block prog.tags hdsb).trans hst,
        hslot.drop_preservesOutsideRange hnot_sb hpor,
        LocalEffect.to_framePreserved heff_d
          (fun b _ hna => ⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hna (Or.inl hrb.symm),
            id, fun hf => hna (Or.inr hf)⟩) (fun _ _ _ => id),
        hsp_st_d, hslot.drop_noHeapLeak hnhl⟩,
        sb0, so0, iw0, rfl, hiw0, heff_d⟩)

/-- End-to-end public API safety (`ContractSafe`) for `Zlib.Inflate.inflateEnd_contract`! -/
theorem inflateEnd_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Inflate.inflateEnd_contract := by
  refine (inflateEndCoreSpec h userExt).to_contractSafe_inv
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_inflateEnd rfl
    (fun p hp => by simp [inflateTU_fn_inflateEnd] at hp; subst hp; simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hInv hcp hawt => by
      obtain ⟨strm, rfl, _⟩ := argsWellTyped_1 hawt
      refine ⟨hInv.toLibGlobalsOk, strm, rfl, ?_⟩
      rcases hcp with rfl | ⟨⟨sb, so, rfl, hhas⟩, htc, hdisj⟩
      · exact Or.inl rfl
      · obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, hnot_sb, hsw_own, hfr⟩ := hInv.lookup_stream hhas
        cases sw with
        | deflate _ | inflateBack _ => cases hk
        | inflate iw => exact Or.inr ⟨sb, so, iw, rfl, htc, hsw_inv, fun hm => hnot_sb (hsw_own sb hm), hfr⟩)
    (fun v owned m os args ret m' os' hInv hcp hawt hpo => ?_)
  obtain ⟨strm, rfl, _⟩ := argsWellTyped_1 hawt
  rcases hpo with ⟨hos_eq, _, strm1, r, hargs1, rfl, hpost_or⟩
  subst os'
  injection hargs1 with ha1; subst ha1
  rcases hpost_or with ⟨rfl, hrm2, hmu⟩ | ⟨sb, so, iw, rfl, rfl, hiw, _, _, _, _, _, _, heff⟩
  · have hrm2_bv : r = BitVec.ofInt 32 (-2) :=
      BitVec.eq_of_toInt_eq (by dsimp only [IntKind.bits] at *; rw [hrm2]; decide)
    subst hrm2_bv
    refine ⟨.int .i32 _, C99.Proof.castVal_int_self m' .i32 _,
      [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect (LocalEffect.of_roExt (MemUnchanged.roExt hmu)),
      (fun b _ htm => by rcases htm with h | h | h; exact False.elim (touchesBlock_nil b h); exact False.elim h; exact False.elim h),
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho),
      by simp [Zlib.Inflate.inflateEnd_contract]; exact fun empty b hb => (hInv.empty_owned empty b hb).elim,
      hInv.roExt (MemUnchanged.roExt hmu),
      fun _ => ⟨(fun _ h => by cases h), (fun _ h => h.elim), (fun _ h => h.elim)⟩⟩
  · rcases hcp with hbad | ⟨⟨sb', so', hzp, hhas⟩, htc0, hdisj0⟩
    · cases hbad
    injection hzp with h1 h2; subst h1 h2
    have hsb_not_own : ¬ owned sb := hdisj0 sb rfl
    have hso0 : 0 ≤ so.toInt := by
      rcases htc0 with ⟨_, _, _, hpt, _, _, hin, _⟩; cases hpt; exact (inBounds_iff.mp hin).1
    obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, _, hsw_own, _⟩ := hInv.lookup_stream hhas
    cases sw with
    | deflate _ | inflateBack _ => cases hk
    | inflate iw0 =>
      have := hiw.toPreReset.unique hsw_inv.toPreReset; subst this
      have heff0 : LocalEffect m m' os os [(sb, so.toInt.toNat, so.toInt.toNat + 112)] (fun _ => False) (fun _ => False) (fun b => b ∈ iw.ownedList) := by
        simpa using heff
      obtain ⟨owned', _, retained, hownf, hInv'⟩ := ZlibInv.remove_inflate_stream hInv hhas htc0 hsb_not_own hiw heff0
      have released : ReleasedOnLastClose owned m' (v.removeStream (.ptr sb so)) :=
        fun empty b hb => (retained b hb).resolve_right (hInv'.empty_owned empty b)
      refine ⟨.int .i32 0, C99.Proof.castVal_int_self m' .i32 0,
        [(sb, so.toInt.toNat, so.toInt.toNat + 112)], (fun _ => False), (fun _ => False), (fun b => b ∈ iw.ownedList),
        owned', v.removeStream (.ptr sb so),
        LocalEffect.to_osLocalEffect heff0,
        (fun b _ htm => by
          rcases htm with ⟨rg, hrg, hrb⟩ | h | hf
          · simp at hrg; subst hrg; subst hrb; exact Or.inr (Or.inr (Or.inl ⟨.ptr sb so, .head _, rfl⟩))
          · exact False.elim h
          · exact Or.inl (hsw_own b hf)),
        (fun _ h => False.elim h), hownf,
        ⟨rfl, released⟩, hInv',
        fun _ => ⟨fun rg hrg => by simp only [List.mem_singleton] at hrg; subst hrg; exact Or.inl ⟨sb, so, rfl, hso0, rfl, rfl, rfl⟩,
          (fun _ h => h.elim),
          fun b hb => hsw_own b hb⟩⟩


/-! ## 2. `inflateInit2_` (`FrozenCallSpec` and `ContractSafe`) -/

/-- Strong postcondition for `inflateInit2_` (implies both `FrozenInflateInit2PostBase` and `StreamInitPost`). -/
def InflateInit2CorePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenInflateInit2PostBase prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ strmPtr wb streamSz verPtr r,
    args = [strmPtr, .int .i32 wb, verPtr, .int .i32 streamSz] →
    ret = .int .i32 r →
    ((r.toInt = 0 ∧ ∃ sb soff iw, strmPtr = .ptr sb soff ∧
        readNatField? prog.tags m' strmPtr "z_stream_s" "total_in" = some 0 ∧
        readNatField? prog.tags m' strmPtr "z_stream_s" "total_out" = some 0 ∧
        iw.win? = none ∧ InflateStateInv prog.tags gEnv m' strmPtr iw ∧
        LocalEffect m m' os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
          (fun _ => False) (fun b => b = iw.stBid) (fun _ => False)) ∨
     (r.toInt ≠ 0 ∧
        (strmPtr = .null → LocalEffect m m' os os [] (fun _ => False) (fun _ => False) (fun _ => False)) ∧
        (∀ sb soff, strmPtr = .ptr sb soff →
          LocalEffect m m' os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
            (fun _ => False) (fun _ => False) (fun _ => False) ∧
          (∀ fld, fld ∉ (["msg", "zalloc", "zfree", "opaque", "state"] : List String) →
            readField? prog.tags m' strmPtr "z_stream_s" fld = readField? prog.tags m strmPtr "z_stream_s" fld) ∧
          (readField? prog.tags m' strmPtr "z_stream_s" "state" =
              readField? prog.tags m strmPtr "z_stream_s" "state" ∨
            readField? prog.tags m' strmPtr "z_stream_s" "state" = some .null))))

private def inflateInit2Ann : AnnStmt :=
  annotateCStmt {} inflateTU_fn_inflateInit2_.body

private theorem inflateInit2Ann_erase :
    inflateInit2Ann.erase = inflateTU_fn_inflateInit2_.body :=
  erase_annotateCStmt {} inflateTU_fn_inflateInit2_.body

private noncomputable def inflateInit2Specs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
      (Zlib.Proof.SpecEnv.insert
        (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
          (zcallocCallSpec h.base))
        (zcfreeCallSpec h.base))
      (memsetSpec h.prog_fns_memset (zlibExt_memset_iff userExt)))
    (inflateReset2CoreSpec h userExt).spec

/-- Reading byte 0 of a valid `CString` (`m.strlenAt vb voff = some len`) always succeeds. -/
private theorem readVal_i8_of_strlenAt {tags : TypeEnv} {m : Mem} {vb : BlockId} {voff : Int64} {len : Nat}
    (hstr : m.strlenAt vb voff = some len) :
    ∃ bv : BitVec IntKind.i8.bits, Sem.readVal tags m vb voff (.int .i8) = some (.int .i8 bv) := by
  unfold Mem.strlenAt at hstr
  cases hblk : m.blocks vb with
  | none => simp [hblk] at hstr
  | some blk =>
    simp only [hblk, bind, Option.bind, guard] at hstr
    split at hstr
    · cases hstr
    · rename_i hgd
      have hge0 : 0 ≤ voff.toInt := Classical.byContradiction fun hneg => by
        rw [decide_eq_false hneg, Bool.false_and] at hgd; cases hgd
      dsimp only at hstr
      unfold Mem.strlenAt.go at hstr
      split at hstr
      · rename_i hlt_sz
        have hbyte0 : ∃ u : UInt8, blk.bytes voff.toInt.toNat = .byte u := by
          cases hby : blk.bytes voff.toInt.toNat with
          | byte u => exact ⟨u, rfl⟩
          | undef | ptrFrag _ _ _ | fnFrag _ _ => rw [hby] at hstr; cases hstr
        obtain ⟨u, hu⟩ := hbyte0
        have hin : Mem.inBounds blk voff IntKind.i8.bytes = true := by
          show Mem.inBounds blk voff 1 = true; rw [inBounds_iff]; omega
        have hal : Mem.isAligned blk voff IntKind.i8.align = true :=
          isAligned_iff.mpr ⟨hge0, by decide, Nat.mod_one _⟩
        have hrb : m.readBytes vb voff IntKind.i8.bytes = some [.byte u] := by
          unfold Mem.readBytes; dsimp only [bind, Option.bind]
          rw [hblk]; dsimp only; rw [hin]; simp only [guard_true]
          have hfn1 : (List.range IntKind.i8.bytes).map (fun i => blk.bytes (voff.toInt.toNat + i)) =
              [blk.bytes voff.toInt.toNat] := rfl
          rw [hfn1, hu]; rfl
        have hgd1 : (guard ([MemByte.byte u].length == IntKind.i8.bytes) : Option Unit) = some () := rfl
        unfold Sem.readVal; dsimp only [CTy.unqual, CTy.intKind?, bind, Option.bind]
        rw [hblk]; dsimp only [bind, Option.bind]; rw [hal]; simp only [guard_true]
        rw [hrb]; (try dsimp only [bind, Option.bind])
        unfold Mem.decodeInt; rw [hgd1]; dsimp only [bind, Option.bind, pure, Pure.pure, Mem.decodeInt.go]
        exact ⟨_, rfl⟩
      · cases hstr

private theorem strm_blk_of_or {tags : TypeEnv} {m : Mem} {strmPtr : Val} {Q : BlockId → Int64 → Prop}
    (h : strmPtr = .null ∨ ∃ sb soff, strmPtr = .ptr sb soff ∧
      TypedCell tags m strmPtr (.structTy "z_stream_s") ∧ Q sb soff) :
    ∀ sb soff, strmPtr = .ptr sb soff → ∃ blk, m.blocks sb = some blk := by
  rintro sb soff rfl
  rcases h with h0 | ⟨_, _, hp1, ⟨_, _, sblk, hp2, hsb, _⟩, _⟩
  · cases h0
  · cases hp1; cases hp2; exact ⟨sblk, hsb⟩

/-- Build `InflateInit2CorePost` for an error return after pure `ROExt m m'` (e.g. `Z_VERSION_ERROR`, `Z_STREAM_ERROR`). -/
private theorem inflateInit2_fail_of_roExt
    {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os : OSState}
    {strmPtr verPtr : Val} {wb streamSz r : BV32}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hro : ROExt m m') (hne0 : r.toInt ≠ 0)
    (hsb : ∀ sb soff, strmPtr = .ptr sb soff → ∃ blk, m.blocks sb = some blk) :
    InflateInit2CorePost prog gEnv m0 os0 m os [strmPtr, .int .i32 wb, verPtr, .int .i32 streamSz]
      (.int .i32 r) m' os := by
  have heff := LocalEffect.of_roExt (os := os) hro
  refine ⟨⟨⟨rfl, hlib.roExt hro, strmPtr, wb, streamSz, verPtr, r, rfl, rfl,
    LocalEffect.to_stackPostPreserved heff (fun _ h => by rcases h with h | h; exact False.elim (touchesBlock_nil _ h); exact False.elim h),
    Or.inr ⟨hne0, (fun _ _ _ => PreservesOutsideRange.of_roExt hro),
      LocalEffect.to_framePreserved heff (fun _ _ _ => ⟨touchesBlock_nil _, id, id⟩) (fun _ _ _ => id),
      NoHeapLeak.of_roExt hro⟩⟩,
    strmPtr, [], (fun _ => False), (fun _ => False), rfl, heff,
    (fun _ h => by rcases h with h | h; exact False.elim (touchesBlock_nil _ h); exact False.elim h),
    fun _ h => False.elim h⟩,
    fun sp _ _ _ r' hargs hret => by
      injection hargs with hs _; subst hs; injection hret with _ hr; subst hr
      have hkeep : ∀ sb soff, strmPtr = .ptr sb soff → ∀ fld,
          readField? prog.tags m' strmPtr "z_stream_s" fld = readField? prog.tags m strmPtr "z_stream_s" fld := by
        intro sb soff hp fld; subst hp
        obtain ⟨blk, hb⟩ := hsb sb soff rfl
        exact readField?_congr_block _ (hro.2.1 sb (m.lt_nextBlock_of_some hb))
      exact Or.inr ⟨hne0, fun _ => heff, fun sb soff hp =>
        ⟨le_widen heff (fun _ h => by cases h), fun fld _ => hkeep sb soff hp fld,
          Or.inl (hkeep sb soff hp "state")⟩⟩⟩

/-- Reading any `u32` or `u64` field from a zeroed 8328-byte aligned `inflate_state` block yields `some 0`. -/
private theorem readNatField?_zeroed_inflate
    {tags : TypeEnv} {m : Mem} {stBid : BlockId} {blk : Block} {fld : String} {fd : FieldDesc}
    (hok_i : StructLayoutOK tags inflateStateSchema)
    (hb : m.blocks stBid = some blk)
    (hsz : 8328 ≤ blk.size) (hal : blk.baseAddr.toNat % 8 = 0)
    (hzero : ∀ i < 8328, blk.bytes i = .byte 0)
    (hfd : inflateStateSchema.field? fld = some fd)
    (hkind : fd.ty.unqual = .int .u32 ∨ fd.ty.unqual = .int .u64) :
    readNatField? tags m (.ptr stBid 0) "inflate_state" fld = some 0 := by
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hfd
  have hfl : fieldLayout? tags (.structTy "inflate_state") fld = some (fd.off, fd.ty) := by
    rw [← hname]; exact hok_i.fieldLayoutSome fd hmem
  have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hfd_in := hok_i.fieldInBounds fd hmem; dsimp only [inflateStateSchema] at hfd_in
  have hfd_sz := hok_i.fieldSizeEq fd hmem
  have hfd_al := hok_i.fieldAlignDiv fd hmem
  have h0 : (0 : Int64).toInt = 0 := by decide
  have hoff_i : (Int64.ofInt ((0 : Int64).toInt + (fd.off : Int))).toInt = (fd.off : Int) := by
    rw [h0, Int.zero_add]; exact int64_ofInt_toInt (by omega) (by omega)
  have hoff_n : (Int64.ofInt ((0 : Int64).toInt + (fd.off : Int))).toInt.toNat = fd.off := by omega
  unfold readNatField? readField?
  rw [hfl]; dsimp only [bind, Option.bind]
  unfold Sem.readVal
  rcases hkind with hu32 | hu64
  · rw [hu32]
    have hfd_sz4 : fd.sz = 4 := by rw [← hfd_sz, ← sizeofTy_unqual, hu32, sizeofTy_int]; decide
    have hfd_al4 : fd.align = 4 := by
      have := hok_i.fieldAlignEq fd hmem; rw [← this, ← alignofTy_unqual, hu32, alignofTy_int]; decide
    have hdiv4 : fd.off % 4 = 0 := Nat.mod_eq_zero_of_dvd (hfd_al4 ▸ hfd_al.2)
    have hal4 : Mem.isAligned blk (Int64.ofInt ((0 : Int64).toInt + (fd.off : Int))) IntKind.u32.align = true := by
      show Mem.isAligned blk _ 4 = true; rw [isAligned_iff, hoff_i]; exact ⟨by omega, by decide, by omega⟩
    have hin4 : Mem.inBounds blk (Int64.ofInt ((0 : Int64).toInt + (fd.off : Int))) IntKind.u32.bytes = true := by
      show Mem.inBounds blk _ 4 = true; rw [inBounds_iff, hoff_i]; omega
    have hrb4 : m.readBytes stBid (Int64.ofInt ((0 : Int64).toInt + (fd.off : Int))) IntKind.u32.bytes =
        some (List.replicate 4 (.byte 0)) := by
      unfold Mem.readBytes; dsimp only [bind, Option.bind]
      rw [hb]; dsimp only; rw [hin4]; simp only [guard_true]
      change some (List.map _ (List.range 4)) = some _; congr 1
      exact List.ext_getElem (by simp) fun i hi _ => by
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate, hoff_n]
        exact hzero (fd.off + i) (by simp at hi; omega)
    dsimp only [CTy.unqual, CTy.intKind?, bind, Option.bind]
    rw [hb]; dsimp only [bind, Option.bind]
    rw [hal4]; simp only [guard_true]; rw [hrb4]; decide
  · rw [hu64]
    have hfd_sz8 : fd.sz = 8 := by rw [← hfd_sz, ← sizeofTy_unqual, hu64, sizeofTy_int]; decide
    have hfd_al8 : fd.align = 8 := by
      have := hok_i.fieldAlignEq fd hmem; rw [← this, ← alignofTy_unqual, hu64, alignofTy_int]; decide
    have hdiv8 : fd.off % 8 = 0 := Nat.mod_eq_zero_of_dvd (hfd_al8 ▸ hfd_al.2)
    have hal8 : Mem.isAligned blk (Int64.ofInt ((0 : Int64).toInt + (fd.off : Int))) IntKind.u64.align = true := by
      show Mem.isAligned blk _ 8 = true; rw [isAligned_iff, hoff_i]; exact ⟨by omega, by decide, by omega⟩
    have hin8 : Mem.inBounds blk (Int64.ofInt ((0 : Int64).toInt + (fd.off : Int))) IntKind.u64.bytes = true := by
      show Mem.inBounds blk _ 8 = true; rw [inBounds_iff, hoff_i]; omega
    have hrb8 : m.readBytes stBid (Int64.ofInt ((0 : Int64).toInt + (fd.off : Int))) IntKind.u64.bytes =
        some (List.replicate 8 (.byte 0)) := by
      unfold Mem.readBytes; dsimp only [bind, Option.bind]
      rw [hb]; dsimp only; rw [hin8]; simp only [guard_true]
      change some (List.map _ (List.range 8)) = some _; congr 1
      exact List.ext_getElem (by simp) fun i hi _ => by
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate, hoff_n]
        exact hzero (fd.off + i) (by simp at hi; omega)
    dsimp only [CTy.unqual, CTy.intKind?, bind, Option.bind]
    rw [hb]; dsimp only [bind, Option.bind]
    rw [hal8]; simp only [guard_true]; rw [hrb8]; decide

theorem inflateInit2_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (inflateInit2Specs h userExt)
      inflateTU_fn_inflateInit2_ inflateInit2Ann
      (InflateInit2Pre prog gEnv m0 os0) (InflateInit2CorePost prog gEnv m0 os0) := by
  let fzca : CallSpec prog zlibPointerConfig (zlibExt userExt) := zcallocCallSpec h.base
  let fzcf : CallSpec prog zlibPointerConfig (zlibExt userExt) := zcfreeCallSpec h.base
  let fms : CallSpec prog zlibPointerConfig (zlibExt userExt) :=
    memsetSpec h.prog_fns_memset (zlibExt_memset_iff userExt)
  let fr2_f := inflateReset2CoreSpec h userExt
  let fr2 := fr2_f.spec
  have hsym_r2 : fr2.sym = "inflateReset2" := fr2_f.sym_eq
  have hctr_r2 : (inflateInit2Specs h userExt).toContracts "inflateReset2" = some fr2.toCallContract := by
    dsimp only [inflateInit2Specs]; rw [SpecEnv.toContracts_apply, ← hsym_r2, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_ms : (inflateInit2Specs h userExt).toContracts "memset" = some fms.toCallContract := by
    dsimp only [inflateInit2Specs]
    rw [SpecEnv.toContracts_apply,
        Zlib.Proof.SpecEnv.insert_ne _ _ (by show "memset" ≠ fr2.sym; rw [hsym_r2]; decide),
        ← (show fms.sym = "memset" from rfl), Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_zcf : (inflateInit2Specs h userExt).toContracts "zcfree" = some fzcf.toCallContract := by
    dsimp only [inflateInit2Specs]
    rw [SpecEnv.toContracts_apply,
        Zlib.Proof.SpecEnv.insert_ne _ _ (by show "zcfree" ≠ fr2.sym; rw [hsym_r2]; decide),
        Zlib.Proof.SpecEnv.insert_ne _ _ (by show "zcfree" ≠ fms.sym; rw [show fms.sym = "memset" from rfl]; decide),
        ← (show fzcf.sym = "zcfree" from rfl), Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_zca : (inflateInit2Specs h userExt).toContracts "zcalloc" = some fzca.toCallContract := by
    dsimp only [inflateInit2Specs]
    rw [SpecEnv.toContracts_apply,
        Zlib.Proof.SpecEnv.insert_ne _ _ (by show "zcalloc" ≠ fr2.sym; rw [hsym_r2]; decide),
        Zlib.Proof.SpecEnv.insert_ne _ _ (by show "zcalloc" ≠ fms.sym; rw [show fms.sym = "memset" from rfl]; decide),
        Zlib.Proof.SpecEnv.insert_ne _ _ (by show "zcalloc" ≠ fzcf.sym; rw [show fzcf.sym = "zcfree" from rfl]; decide),
        ← (show fzca.sym = "zcalloc" from rfl), Zlib.Proof.SpecEnv.insert_self]; rfl
  have hok_s := zStreamLayoutOK_of_init h
  have hok_i := inflateStateLayoutOK_of_init h
  have hcomp_s := zStreamSchemaComplete_of_init h
  have hcomp_i := inflateStateSchemaComplete_of_init h
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, wb, streamSz, verPtr, rfl, hver_opt, hst_or⟩
  -- Unfold declarations: `int ret; struct inflate_state FAR *state;`
  dsimp only [inflateTU_fn_inflateInit2_, inflateInit2Ann, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  -- 1. `if (version == Z_NULL || version[0] != ZLIB_VERSION[0] || stream_size != (int)(sizeof(z_stream))) return Z_VERSION_ERROR;`
  vc_step
  rcases hver_opt with rfl | ⟨vb, voff, vlen, rfl, hvstr⟩
  · -- `version == Z_NULL`: returns `Z_VERSION_ERROR` (`-6`)
    vc_steps
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    vc_steps
    exact ⟨⟨by decide, by decide⟩, inflateInit2_fail_of_roExt hlib (ROExt.refl m) (by decide)
      (strm_blk_of_or hst_or)⟩
  · -- `version = .ptr vb voff`
    vc_steps
    refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
    -- Evaluate `version[0] != ZLIB_VERSION[0]`
    obtain ⟨bv0, hru0⟩ := readVal_i8_of_strlenAt (tags := prog.tags) hvstr
    (try rw [vcExprR_binary_mk]); (try rw [vcExprR_index_mk]); vc_steps
    have hadd0_v : evalPtrAdd zlibPointerConfig prog.tags m (.ptr vb voff) (.const_ (.int .i8)) 0 = some (.ptr vb voff) := by
      simp [evalPtrAdd, zlibPointerConfig]
    rw [hadd0_v]; dsimp only [vcReadHeapPlace]
    have hvb_some : ∃ blk, m.blocks vb = some blk := by
      unfold Mem.strlenAt at hvstr
      cases hb : m.blocks vb with
      | none => simp [hb] at hvstr
      | some blk => exact ⟨blk, rfl⟩
    have hru0' : Sem.readVal prog.tags m vb voff (.const_ (.int .i8)) = some (.int .i8 bv0) := by
      simpa [Sem.readVal, CTy.unqual] using hru0
    rw [hru0']
    (try refine ⟨by decide, ?_⟩); (try refine ⟨hvb_some, ?_⟩); vc_steps
    -- `ZLIB_VERSION[0]` allocates a fresh `.ro .global` string block `sBid` (`ROExt m m_str`)
    (try rw [vcExprR_index_mk]); (try rw [vcExprR_strLit_mk]); (try unfold vcStrLit)
    have hsz_zv : "1.4.0.1-motley".utf8ByteSize + 1 < ptrDiffLimit := by decide
    refine ⟨hsz_zv, fun sBid hle_s base_s => ?_⟩
    let m_str : Mem := allocAt m sBid hle_s ("1.4.0.1-motley".utf8ByteSize + 1) 1 .ro .global base_s
      (fun i => .byte (("1.4.0.1-motley".toUTF8[i]?).getD 0)) hsz_zv (by decide) (Nat.mod_one _)
    have hro_str : ROExt m m_str := by
      refine ⟨Nat.le_trans hle_s (Nat.le_succ _),
        fun b hb => allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hle_s)),
        fun b blk hge hs => ?_⟩
      by_cases hbq : b = sBid
      · subst hbq; rw [allocAt_blocks_eq] at hs; cases hs; exact ⟨rfl, rfl⟩
      · rw [allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hbq, m.fresh b hge] at hs; cases hs
    have hrv_zv0 : Sem.readVal prog.tags m_str sBid 0 (.const_ (.int .i8)) =
        some (.int .i8 (BitVec.ofNat IntKind.i8.bits 49)) := by
      let blk_s : Block := ⟨"1.4.0.1-motley".utf8ByteSize + 1, 1, .ro, .global, base_s,
          fun i => .byte (("1.4.0.1-motley".toUTF8[i]?).getD 0), hsz_zv, by decide, Nat.mod_one _⟩
      have hsb_eq : m_str.blocks sBid = some blk_s := allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _
      have hal1 : Mem.isAligned blk_s 0 IntKind.i8.align = true :=
        isAligned_iff.mpr ⟨by decide, by decide, Nat.mod_one _⟩
      have hin1 : Mem.inBounds blk_s 0 IntKind.i8.bytes = true := by
        show Mem.inBounds blk_s 0 1 = true; rw [inBounds_iff]; dsimp only [blk_s]; decide
      have hrb1 : m_str.readBytes sBid 0 IntKind.i8.bytes = some [.byte 49] := by
        unfold Mem.readBytes; dsimp only [bind, Option.bind]
        rw [hsb_eq]; dsimp only; rw [hin1]; simp only [guard_true]; dsimp only [blk_s]; decide
      unfold Sem.readVal; dsimp only [CTy.unqual, CTy.intKind?, bind, Option.bind]
      rw [hsb_eq]; dsimp only [bind, Option.bind]; rw [hal1]; simp only [guard_true]
      rw [hrb1]; decide
    vc_steps
    have hadd0_s : evalPtrAdd zlibPointerConfig prog.tags m_str (.ptr sBid 0) (.const_ (.int .i8)) 0 = some (.ptr sBid 0) := by
      simp [evalPtrAdd, zlibPointerConfig]
    rw [hadd0_s]; dsimp only [vcReadHeapPlace]; rw [hrv_zv0]
    (try refine ⟨by decide, ?_⟩); (try refine ⟨⟨_, allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _⟩, ?_⟩); vc_steps
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · -- `version[0] != '1'`: returns `Z_VERSION_ERROR` (`-6`)
      vc_steps
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      vc_steps
      exact ⟨⟨by decide, by decide⟩, inflateInit2_fail_of_roExt hlib hro_str (by decide)
        (strm_blk_of_or hst_or)⟩
    · -- `version[0] == '1'`: check `stream_size != (int)(sizeof(z_stream))`
      vc_steps
      refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
      (try rw [vcExprR_binary_mk]); vc_steps
      (try rw [vcExprR_cast_mk]); repeat rw [vcExprR_paren_mk]
      (try rw [vcExprR_sizeOfTy_mk])
      have hsz_zs : sizeofTy prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) = 112 := by
        rw [← sizeofTy_unqual]; exact hok_s.sizeEq
      rw [hsz_zs]; vc_steps
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · -- `stream_size != 112`: returns `Z_VERSION_ERROR` (`-6`)
        vc_steps
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        vc_steps
        exact ⟨⟨by decide, by decide⟩, inflateInit2_fail_of_roExt hlib hro_str (by decide)
          (strm_blk_of_or hst_or)⟩
      · -- `stream_size == 112`: pass version check!
        vc_steps
        refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
        -- 2. `if (strm == Z_NULL) return Z_STREAM_ERROR;`
        vc_step; (try rw [vcExprR_binary_mk])
        rcases hst_or with rfl | ⟨sb, soff, rfl, htc, hm0_sb, hsb_ne_err, ⟨za0, hza0, hza0_ok⟩, ⟨zf0, hzf0, hzf0_ok⟩⟩
        · -- `strm == Z_NULL`: returns `Z_STREAM_ERROR` (`-2`)
          vc_steps
          refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
          vc_steps
          exact ⟨⟨by decide, by decide⟩, inflateInit2_fail_of_roExt hlib hro_str (by decide)
            (fun _ _ h => by cases h)⟩
        · -- Valid `strm = .ptr sb soff`
          vc_steps
          refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
          have hsoff_ge0 : 0 ≤ soff.toInt := by
            rcases htc with ⟨_, _, _, hp, _, _, hin, _⟩; cases hp; exact (inBounds_iff.mp hin).1
          have hlib_str : LibGlobalsOk prog gEnv m0 os0 m_str os := hlib.roExt hro_str
          have htc_str : TypedCell prog.tags m_str (.ptr sb soff) (.structTy "z_stream_s") := by
            rcases htc with ⟨_, _, sblk, hp, hsb, h1, h2, h3⟩; cases hp
            exact ⟨sb, soff, sblk, rfl, (hro_str.2.1 sb (m.lt_nextBlock_of_some hsb)).trans hsb, h1, h2, h3⟩
          have hsb_eq_str : m_str.blocks sb = m.blocks sb := by
            rcases htc with ⟨_, _, sblk, hp, hsb, _⟩; cases hp
            exact hro_str.2.1 sb (m.lt_nextBlock_of_some hsb)
          have hza_rv := readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac)
            ((readField?_congr_block prog.tags hsb_eq_str).trans hza0)
          have hzf_rv := readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac)
            ((readField?_congr_block prog.tags hsb_eq_str).trans hzf0)
          have sh0 := ((SymHeap1.init (os := os) (typedCell_to_structAt_zStream h htc_str)).withField
            (fld := "zalloc") (by zlib_schema_field_tac) hza_rv).withField
            (fld := "zfree") (by zlib_schema_field_tac) hzf_rv
          -- 3. `strm->msg = Z_NULL;`
          (try vc_unfold_to_loop); symheap_write; vc_steps
          symheap_write_null1 sh0 , "msg" , ⟨"msg", 48, .ptr (.const_ (.int .i8)), 8, 8⟩
          rename_i _ sh0
          -- 4. `if (strm->zalloc == (alloc_func)0) { strm->zalloc = zcalloc; strm->opaque = (voidpf)0; }`
          have hgz_zca : gEnv.lookup "zcalloc" = none := h.base.gEnv_lookup_none "zcalloc" (by decide)
          have hec_zca : Sem.enumConst? prog.tags "zcalloc" = none := by
            rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)
          have hgz_zcf : gEnv.lookup "zcfree" = none := h.base.gEnv_lookup_none "zcfree" (by decide)
          have hec_zcf : Sem.enumConst? prog.tags "zcfree" = none := by
            rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)
          let P_za : SymState → Prop := fun s' =>
            s'.stack = [] ∧ s'.os = os ∧
            s'.regs = [("state", .undef, .ptr (.structTy "inflate_state")),
              ("ret", .undef, .int .i32),
              ("stream_size", .int .i32 streamSz, .int .i32),
              ("version", .ptr vb voff, .ptr (.const_ (.int .i8))),
              ("windowBits", .int .i32 wb, .int .i32),
              ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))] ∧
            ∃ op1, (op1 = .null ∨ ∃ ob ooff, op1 = .ptr ob ooff) ∧
              SymHeap1 prog.tags m_str os s'.mem os sb soff zStreamSchema
                ((((FieldVals.empty.set "zalloc" (.fnPtr "zcalloc")).set "zfree" zf0).set
                  "msg" .null).set "opaque" op1)
                ["opaque", "zalloc", "msg"] (fun _ => False)
          refine vcStmtListGen_if_join P_za ?_ ?_
          · rw [vcExprR_binary_mk]; symheap_read; vc_steps
            rcases hza0_ok with rfl | ⟨rfl, op0, hop0, hop0_ok⟩
            · -- `zalloc == null`
              refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
              try dsimp only [kJoinOf]
              (try vc_unfold_to_loop); symheap_write; rw [vcExprR_var_mk]
              simp only [RegEnv.lookup_cons, RegEnv.lookup_nil, string_beq_eq_decide, String.reduceEq, decide_false,
                Bool.false_eq_true, ↓reduceIte, vcVarCont_none,
                hgz_zca, hec_zca, h.prog_fnProtos_zcalloc]
              symheap_arrow_rhs1 sh0 , "zalloc" ,
                ⟨"zalloc", 64, .typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
                  [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)] false), 8, 8⟩ ,
                (.fnPtr "zcalloc")
              (try vc_unfold_to_loop); symheap_write; vc_steps
              symheap_write_null1 sh0 , "opaque" , ⟨"opaque", 80, .typedef "voidpf" (.ptr .void), 8, 8⟩
              rename_i _ sh0
              try dsimp only [SymState.exitBlock]
              refine ⟨rfl, rfl, rfl, .null, Or.inl rfl, sh0.congr_vals (by
                intro f v _ hv; simp only [FieldVals.set] at hv ⊢
                by_cases h1 : f.name = "opaque"; · simp [h1] at hv ⊢; exact hv
                by_cases h2 : f.name = "msg"; · simp [h2] at hv ⊢; exact hv
                by_cases h3 : f.name = "zfree"; · simp [h3] at hv ⊢; exact hv
                by_cases h4 : f.name = "zalloc"; · simp [h4] at hv ⊢; exact hv
                simp [h1, h2, h3, h4, FieldVals.empty] at hv)⟩
            · -- `zalloc == .fnPtr "zcalloc"`, `opaque == op0`
              refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
              have hop0_rv := readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac)
                ((sh0.readField?_unchanged hcomp_s rfl (by decide)).trans
                  ((readField?_congr_block prog.tags hsb_eq_str).trans hop0))
              have sh0_op := sh0.withField (fld := "opaque") (by zlib_schema_field_tac) hop0_rv
              refine ⟨rfl, rfl, rfl, op0, hop0_ok, (sh0_op.congr_vals (by
                intro f v _ hv; simp only [FieldVals.set] at hv ⊢
                by_cases h1 : f.name = "opaque"; · simp [h1] at hv ⊢; exact hv
                by_cases h2 : f.name = "msg"; · simp [h2] at hv ⊢; exact hv
                by_cases h3 : f.name = "zfree"; · simp [h3] at hv ⊢; exact hv
                by_cases h4 : f.name = "zalloc"; · simp [h4] at hv ⊢; exact hv
                simp [h1, h2, h3, h4, FieldVals.empty] at hv)).widen_written
                (w2 := ["opaque", "zalloc", "msg"]) (fun _ hk => by simp at hk ⊢; exact Or.inr (Or.inr hk))⟩
          · -- 5. `if (strm->zfree == (free_func)0) strm->zfree = zcfree;`
            rintro ⟨regs_za, stk_za, m_za, os_za⟩ ⟨hstk_za, hos_za, hregs_za, op1, hop1_ok, sh_za⟩
            dsimp only at hstk_za hos_za hregs_za sh_za
            subst regs_za stk_za os_za
            let P_zf : SymState → Prop := fun s' =>
              s'.stack = [] ∧ s'.os = os ∧
              s'.regs = [("state", .undef, .ptr (.structTy "inflate_state")),
                ("ret", .undef, .int .i32),
                ("stream_size", .int .i32 streamSz, .int .i32),
                ("version", .ptr vb voff, .ptr (.const_ (.int .i8))),
                ("windowBits", .int .i32 wb, .int .i32),
                ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))] ∧
              SymHeap1 prog.tags m_str os s'.mem os sb soff zStreamSchema
                ((((FieldVals.empty.set "zalloc" (.fnPtr "zcalloc")).set "zfree" (.fnPtr "zcfree")).set
                  "msg" .null).set "opaque" op1)
                ["zfree", "opaque", "zalloc", "msg"] (fun _ => False)
            refine vcStmtListGen_if_join P_zf ?_ ?_
            · rw [vcExprR_binary_mk]; symheap_read; vc_steps
              rcases hzf0_ok with rfl | rfl
              · refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
                try dsimp only [kJoinOf]
                (try vc_unfold_to_loop); symheap_write; rw [vcExprR_var_mk]
                simp only [RegEnv.lookup_cons, RegEnv.lookup_nil, string_beq_eq_decide, String.reduceEq, decide_false,
                  Bool.false_eq_true, ↓reduceIte, vcVarCont_none,
                  hgz_zcf, hec_zcf, h.prog_fnProtos_zcfree]
                symheap_arrow_rhs1 sh_za , "zfree" ,
                  ⟨"zfree", 72, .typedef "free_func" (.fnPtr .void
                    [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false), 8, 8⟩ ,
                  (.fnPtr "zcfree")
                refine ⟨rfl, rfl, rfl, sh_za.congr_vals (by
                  intro f v _ hv; simp only [FieldVals.set] at hv ⊢
                  by_cases h1 : f.name = "zfree"; · simp [h1] at hv ⊢; exact hv
                  by_cases h2 : f.name = "opaque"; · simp [h2] at hv ⊢; exact hv
                  by_cases h3 : f.name = "msg"; · simp [h3] at hv ⊢; exact hv
                  by_cases h4 : f.name = "zalloc"; · simp [h4] at hv ⊢; exact hv
                  simp [h1, h2, h3, h4, FieldVals.empty] at hv)⟩
              · refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
                refine ⟨rfl, rfl, rfl, sh_za.widen_written (w2 := ["zfree", "opaque", "zalloc", "msg"])
                  (fun _ hk => .tail _ hk)⟩
            · -- 6. `state = (struct inflate_state FAR *)ZALLOC(strm, 1, sizeof(struct inflate_state));`
              rintro ⟨regs_zf, stk_zf, m_zf, os_zf⟩ ⟨hstk_zf, hos_zf, hregs_zf, sh_zf⟩
              dsimp only at hstk_zf hos_zf hregs_zf sh_zf
              subst regs_zf stk_zf os_zf
              vc_step
              dsimp only [vcDiscardAssignVarCont, Sem.assignOpToBin?]
              rw [vcExprR_cast_mk, vcExprR_call_mk]
              unfold vcExprR; unfold vcExprR; unfold vcExprR
              rw [vcExprR_arrow_paren]; symheap_read
              dsimp only [CTy.decay, CTy.unqual]
              change match (inflateInit2Specs h userExt).toContracts "zcalloc" with | none => False | some spec => _
              rw [hctr_zca]; dsimp only [CallSpec.toCallContract]
              refine ⟨rfl, rfl, rfl, rfl, ?_⟩
              unfold vcCallArgs; rw [vcExprR_arrow_paren]; symheap_read
              have hsz_is : sizeofTy prog.tags (.structTy "inflate_state") = 8328 := hok_i.sizeEq
              vc_steps; rw [hsz_is]
              have hco_zca : Sem.coerceCallArgs m_zf fzca.paramTys fzca.variadic
                  [(op1, .ptr .void), (.int .i32 1, .int .i32), (.int .u64 8328, .int .u64)] =
                  some [op1, .int .u32 1, .int .u32 8328] := by
                have hp : fzca.paramTys = [.typedef "voidpf" (.ptr .void), .int .u32, .int .u32] := rfl
                have hv : fzca.variadic = false := rfl
                rw [hp, hv]
                rcases hop1_ok with rfl | ⟨ob, ooff, rfl⟩ <;>
                  (simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits]; try decide)
              erw [hco_zca]; dsimp only
              refine ⟨⟨op1, 1, 8328, rfl, hop1_ok⟩, ?_⟩
              rintro rv_ca m_ca os_ca ⟨hos_ca, hca_post⟩; subst os_ca
              have heff_m_zf : LocalEffect m m_zf os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
                  (fun _ => False) (fun _ => False) (fun _ => False) :=
                (le_widen (LocalEffect.of_roExt hro_str) (fun _ h => by cases h)).trans_same sh_zf.eff
              rcases hca_post with ⟨rfl, hro_ca, hblks_ca⟩ |
                ⟨stBid, stBlk, rfl, hst_none, hst_ge, hnext_ca, hst_some, hst_k, hst_p, hst_sz, hst_al, hst_ba16, _, _, hoth_ca⟩
              · -- OOM: `state == Z_NULL`, `return Z_MEM_ERROR;` (`-4`)
                vc_steps; refine ⟨Or.inl rfl, ?_⟩; (try vc_bind); vc_steps
                refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
                vc_steps
                have heff_oom : LocalEffect m m_ca os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
                    (fun _ => False) (fun _ => False) (fun _ => False) :=
                  heff_m_zf.step_roExt_gen hro_ca
                have hlib_oom : LibGlobalsOk prog gEnv m0 os0 m_ca os :=
                  (sh_zf.libGlobalsOk hlib_str).roExt hro_ca
                refine ⟨⟨by decide, by decide⟩, ⟨⟨rfl, hlib_oom, .ptr sb soff, wb, streamSz, .ptr vb voff, BitVec.ofInt 32 (-4), rfl, rfl,
                  LocalEffect.to_stackPostPreserved heff_oom (fun x hx => by
                    rcases hx with ⟨r, hr, hrx⟩ | hf
                    · simp at hr; subst hr; dsimp only at hrx; simp [PtrBlock, hrx]
                    · exact False.elim hf),
                  Or.inr ⟨by decide, (fun sb' soff' hpt => by
                    injection hpt with h1 h2; subst h1 h2
                    exact LocalEffect.to_preservesOutsideRange1 hsoff_ge0 heff_oom),
                    LocalEffect.to_framePreserved heff_oom
                      (fun b _ hna => ⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; dsimp only at hrb; exact hna (by simp [PtrBlock, hrb]), id, id⟩)
                      (fun _ _ _ => id),
                    LocalEffect.to_noHeapLeak heff_oom (fun _ h => False.elim h)⟩⟩,
                  .ptr sb soff, [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)], (fun _ => False), (fun _ => False),
                  rfl, heff_oom,
                  (fun b hb => by rcases hb with ⟨r, hr, hrb⟩ | hf; simp at hr; subst hr; dsimp only at hrb; simp [PtrBlock, hrb]; exact False.elim hf),
                  fun _ h => False.elim h⟩,
                  fun sp _ _ _ r' hargs hret => by
                    injection hargs with hs _; subst hs; injection hret with _ hr; subst hr
                    have hsb_lt : sb < m.nextBlock := by
                      rcases htc with ⟨_, _, sblk, hp, hsb, _⟩; cases hp; exact m.lt_nextBlock_of_some hsb
                    have hkeep : ∀ fld, fld ∉ (["zalloc", "zfree", "msg", "opaque"] : List String) →
                        readField? prog.tags m_ca (.ptr sb soff) "z_stream_s" fld =
                          readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun fld hnf =>
                      (readField?_congr_block _ (hro_ca.2.1 sb (Nat.lt_of_lt_of_le hsb_lt heff_m_zf.1))).trans
                        ((sh_zf.readField?_unchanged (fld := fld) hcomp_s rfl (by
                          intro h; apply hnf; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
                          rcases h with h | h | h | h <;> simp [h])).trans
                          (readField?_congr_block _ hsb_eq_str))
                    exact Or.inr ⟨by decide, (fun hbad => by cases hbad), fun sb' so' hpt => by
                      injection hpt with h1 h2; subst h1 h2
                      refine ⟨heff_oom, fun fld hnf => hkeep fld ?_, Or.inl (hkeep "state" (by decide))⟩
                      intro h; apply hnf; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
                      rcases h with h | h | h | h <;> simp [h]⟩⟩
              · -- Allocated `stBid`! `if (state == Z_NULL)` is FALSE
                vc_steps; refine ⟨Or.inr ⟨stBid, 0, rfl⟩, ?_⟩; (try vc_bind); vc_steps
                refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
                have hst_sz8328 : 8328 ≤ stBlk.size := by rw [hst_sz]; decide
                have hst_al8 : 8 ≤ stBlk.align := by omega
                have hst_none_m : m.blocks stBid = none := m.fresh stBid (Nat.le_trans heff_m_zf.1 hst_ge)
                obtain ⟨hst_none_m0_b, hst_ne_err⟩ := m0_fresh_of_m_none_copy hlib hst_none_m
                have hst_ne_sb : stBid ≠ sb := by
                  intro heq; subst heq; rcases htc with ⟨_, _, sblk, hp, hsb, _⟩; cases hp
                  rw [hsb] at hst_none_m; cases hst_none_m
                -- 7. `zmemzero(state, sizeof(struct inflate_state));` -> `memset(.ptr stBid 0, 0, 8328)`
                (try rw [vcStmtListGen_cons_mk]); (try rw [vcStmtGen_expr_mk]); (try rw [vcExprDiscard_call_mk]); (try rw [vcExprR_call_mk])
                first
                | refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_memset ?_
                | (rw [h.base.gEnv_lookup_none "memset" (by decide),
                     (show Sem.enumConst? prog.tags "memset" = none by rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)),
                     h.prog_fnProtos_memset]; dsimp only)
                try dsimp only [CTy.unqual]
                try change match (inflateInit2Specs h userExt).toContracts "memset" with | none => False | some spec => _
                rw [hctr_ms]; dsimp only [CallSpec.toCallContract]
                refine ⟨rfl, rfl, rfl, rfl, ?_⟩
                (try vc_steps); rw [hsz_is]
                have hco_ms : Sem.coerceCallArgs m_ca fms.paramTys fms.variadic
                    [(.ptr stBid 0, .ptr (.structTy "inflate_state")), (.int .i32 0, .int .i32), (.int .u64 8328, .int .u64)] =
                    some [.ptr stBid 0, .int .i32 0, .int .u64 8328] := by
                  have hp : fms.paramTys = [.ptr .void, .int .i32, .int .u64] := rfl
                  have hv : fms.variadic = false := rfl
                  rw [hp, hv]; simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits]; try decide
                erw [hco_ms]; dsimp only
                have hms_pre : MemsetPre m_ca os [.ptr stBid 0, .int .i32 0, .int .u64 8328] := by
                  refine ⟨stBid, 0, 0, 8328, rfl, validWritableRange_iff.mpr ⟨stBlk, hst_some, hst_p, ?_⟩⟩
                  have h1 : (0 : Int64).toInt = 0 := by decide
                  have h2 : (0 : Int64).toInt.toNat + (8328 : BitVec 64).toNat = 8328 := by decide
                  rw [inBounds_iff, h2, h1]; exact ⟨by omega, hst_sz8328⟩
                refine ⟨hms_pre, ?_⟩
                rintro rv_ms m_ms os_ms ⟨bd_ms, od_ms, c_ms, n_ms, hargs_ms, _, hos_ms, hnext_ms, hoth_ms, hwr_ms⟩
                subst os_ms
                injection hargs_ms with ha1 ha23; injection ha1 with hbd hod; subst hbd hod
                injection ha23 with ha2 ha3; injection ha2 with _ hc; subst hc
                injection ha3 with ha3'; injection ha3' with _ hn; subst hn
                obtain ⟨stBlk_z, hst_z, hwa_z⟩ := hwr_ms stBlk hst_some
                have hst_z_zero : ∀ i < 8328, stBlk_z.bytes i = .byte 0 := by
                  intro i hi
                  have hw := hwa_z.written i (by simp; exact hi)
                  have h0 : (0 : Int64).toInt.toNat = 0 := by decide
                  rw [h0, Nat.zero_add] at hw; rw [hw, List.getElem_replicate]; rfl
                -- Combine `LocalEffect m m_ms` (`alloced = (· = stBid)`)
                have heff_ca : LocalEffect m_zf m_ca os os [] (fun _ => False) (fun b => b = stBid) (fun _ => False) :=
                  ⟨by rw [hnext_ca]; exact Nat.le_succ_of_le hst_ge, rfl, fun b _ _ _ _ => hoth_ca b (by intro heq; subst heq; simp [hst_none] at *),
                    (fun _ _ _ htm _ => by rcases htm with h | h; exact False.elim (touchesBlock_nil _ h); exact False.elim h),
                    fun _ h => False.elim h,
                    fun b blk hn hs => by
                      by_cases hbq : b = stBid
                      · subst hbq; rw [hst_some] at hs; cases hs
                        exact ⟨hst_ge, m_ca.lt_nextBlock_of_some hst_some, Or.inr ⟨rfl, hst_k, hst_p⟩⟩
                      · rw [hoth_ca b hbq, hn] at hs; cases hs⟩
                have heff_ms : LocalEffect m_ca m_ms os os [] (fun b => b = stBid) (fun _ => False) (fun _ => False) :=
                  ⟨hnext_ms, rfl, fun b _ _ hnm _ => hoth_ms b hnm,
                    (fun b blk hbm htm _ => by
                      rcases htm with h | rfl
                      · exact False.elim (touchesBlock_nil _ h)
                      · rw [hst_some] at hbm; cases hbm
                        exact ⟨stBlk_z, hst_z, hwa_z.meta, fun hnm _ _ => False.elim (hnm rfl)⟩),
                    fun _ h => False.elim h,
                    fun b blk hn hs => by
                      by_cases hbq : b = stBid
                      · subst hbq; rw [hst_some] at hn; cases hn
                      · rw [hoth_ms b hbq, hn] at hs; cases hs⟩
                have heff_m_ms : LocalEffect m m_ms os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
                    (fun _ => False) (fun b => b = stBid) (fun _ => False) := by
                  have h1 := heff_m_zf.trans heff_ca
                  have h2 := h1.trans heff_ms
                  refine ⟨h2.1, rfl, ?_, ?_, fun _ h => False.elim h, ?_⟩
                  · intro b hsb_s hnt _ _
                    have hne : b ≠ stBid := fun heq => by subst heq; simp [hst_none_m] at hsb_s
                    exact h2.2.2.1 b hsb_s (by simpa using hnt) (by simp [hne]) (by simp)
                  · intro b blk hbm htm _
                    have hne : b ≠ stBid := fun heq => by subst heq; rw [hbm] at hst_none_m; cases hst_none_m
                    obtain ⟨blk', hbm', hmeta, hbytes⟩ := h2.2.2.2.1 b blk hbm (Or.inl (by simpa using htm)) (by simp)
                    exact ⟨blk', hbm', hmeta, fun _ i hi => hbytes (by simp [hne]) i (by simpa using hi)⟩
                  · intro b blk hn hs
                    obtain ⟨hge, hlt, hor⟩ := h2.2.2.2.2.2 b blk hn hs
                    refine ⟨hge, hlt, hor.imp id (fun h => by simpa using h)⟩
                -- Build `SymHeap2` on `(sb, stBid)` at `m_ms`!
                have hsb_ms_eq : m_ms.blocks sb = m_zf.blocks sb :=
                  (hoth_ms sb hst_ne_sb.symm).trans (hoth_ca sb hst_ne_sb.symm)
                have hst_hrw_ms : HeapRwBlock m_ms stBid 8328 8 :=
                  ⟨stBlk_z, hst_z, hwa_z.meta.2.2.2.1.trans hst_k, hwa_z.meta.2.2.1.trans hst_p,
                    hwa_z.meta.1 ▸ hst_sz8328, hwa_z.meta.2.1 ▸ hst_al8⟩
                have hst_al_base : stBlk_z.baseAddr.toNat % 8 = 0 := by
                  rw [hwa_z.meta.2.2.2.2]; omega
                have hst_sa_ms : StructAt prog.tags m_ms stBid 0 inflateStateSchema true FieldVals.empty :=
                  HeapRwBlock.to_structAt_of_aligned hok_i hst_hrw_ms (fun blk hb => by
                    rw [hst_z] at hb; cases hb; rw [isAligned_iff, show (0 : Int64).toInt = 0 by decide]
                    exact ⟨by omega, by decide, by dsimp only [inflateStateSchema]; omega⟩)
                have hsb_sa_ms : StructAt prog.tags m_ms sb soff zStreamSchema true
                    ((((FieldVals.empty.set "zalloc" (.fnPtr "zcalloc")).set "zfree" (.fnPtr "zcfree")).set
                      "msg" .null).set "opaque" op1) :=
                  sh_zf.sAt.congr_blocks hsb_ms_eq
                have sh2 := SymHeap2.init (os := os) hst_ne_sb.symm hsb_sa_ms hst_sa_ms
                -- 8. `strm->state = (struct internal_state FAR *)state; state->strm = strm; state->window = Z_NULL; state->mode = HEAD;`
                (try vc_unfold_to_loop); symheap_write; vc_steps
                symheap_arrow_rhs1 sh2 , "state" , ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩ , (.ptr stBid 0)
                (try vc_unfold_to_loop); symheap_write; vc_steps
                symheap_arrow_rhs2 sh2 , "strm" ,
                  ⟨"strm", 0, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))), 8, 8⟩ , (.ptr sb soff)
                (try vc_unfold_to_loop); symheap_write; vc_steps
                symheap_write_null2 sh2 , "window" , ⟨"window", 88, .ptr (.int .u8), 8, 8⟩
                rename_i _ sh2
                (try vc_unfold_to_loop); symheap_write
                refine vcExprR_var_enum h.base rfl rfl (by decide) enumConst_HEAD ?_
                symheap_arrow_rhs2 sh2 , "mode" , ⟨"mode", 8, .typedef "inflate_mode" (.int .u32), 4, 4⟩ ,
                  (.int .u32 (BitVec.ofInt 32 16180))
                -- Establish `InflateStateReset2Ready` at `sh2.mem`!
                have hzero_rd : ∀ fld fd, fld ∉ (["mode", "window", "strm"] : List String) →
                    inflateStateSchema.field? fld = some fd →
                    (fd.ty.unqual = .int .u32 ∨ fd.ty.unqual = .int .u64) →
                    readNatField? prog.tags sh2.mem (.ptr stBid 0) "inflate_state" fld = some 0 := by
                  intro fld fd hnf hfd hk
                  unfold readNatField?
                  rw [sh2.readField?_unchanged2 hcomp_i rfl hnf]
                  exact readNatField?_zeroed_inflate hok_i hst_z (hwa_z.meta.1 ▸ hst_sz8328) hst_al_base hst_z_zero hfd hk
                have hst_hrw2 : HeapRwBlock sh2.mem stBid 8328 8 := by
                  obtain ⟨st', hst', hmeta, _⟩ := sh2.eff.2.2.2.1 stBid stBlk_z hst_z (Or.inl ⟨_, .tail _ (.head _), rfl⟩) id
                  exact ⟨st', hst', hmeta.2.2.2.1.trans (hwa_z.meta.2.2.2.1.trans hst_k),
                    hmeta.2.2.1.trans (hwa_z.meta.2.2.1.trans hst_p), hmeta.1 ▸ (hwa_z.meta.1 ▸ hst_sz8328),
                    hmeta.2.1 ▸ (hwa_z.meta.2.1 ▸ hst_al8)⟩
                let iw0 : InflateWitness := ⟨stBid, none⟩
                have hiw0_r2 : InflateStateReset2Ready prog.tags gEnv sh2.mem (.ptr sb soff) iw0 := by
                  refine ⟨hst_hrw2, (fun _ h => by cases h),
                    sh2.s1.readField?_eq (fld := "state") (v := .ptr stBid 0),
                    sh2.s1.readField?_eq (fld := "zalloc") (v := .fnPtr "zcalloc"),
                    sh2.s1.readField?_eq (fld := "zfree") (v := .fnPtr "zcfree"),
                    ⟨op1, sh2.s1.readField?_eq (fld := "opaque") (v := op1), hop1_ok⟩,
                    sh2.s2.readField?_eq (fld := "strm") (v := .ptr sb soff),
                    ⟨16180, sh2.s2.readNatField?_u32 (fld := "mode") (bv := BitVec.ofInt 32 16180) (hn := by decide), by omega, by omega⟩,
                    ⟨0, hzero_rd "check" _ (by decide) (by zlib_schema_field_tac) (Or.inr rfl)⟩,
                    ⟨0, hzero_rd "wbits" _ (by decide) (by zlib_schema_field_tac) (Or.inl rfl),
                      sh2.s2.readField?_eq (fld := "window") (v := .null)⟩,
                    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      hzero_rd "length" _ (by decide) (by zlib_schema_field_tac) (Or.inl rfl),
                      hzero_rd "offset" _ (by decide) (by zlib_schema_field_tac) (Or.inl rfl),
                      hzero_rd "extra" _ (by decide) (by zlib_schema_field_tac) (Or.inl rfl),
                      hzero_rd "lenbits" _ (by decide) (by zlib_schema_field_tac) (Or.inl rfl),
                      hzero_rd "distbits" _ (by decide) (by zlib_schema_field_tac) (Or.inl rfl),
                      hzero_rd "ncode" _ (by decide) (by zlib_schema_field_tac) (Or.inl rfl),
                      hzero_rd "nlen" _ (by decide) (by zlib_schema_field_tac) (Or.inl rfl),
                      hzero_rd "ndist" _ (by decide) (by zlib_schema_field_tac) (Or.inl rfl),
                      hzero_rd "have" _ (by decide) (by zlib_schema_field_tac) (Or.inl rfl),
                      hzero_rd "was" _ (by decide) (by zlib_schema_field_tac) (Or.inl rfl)⟩⟩
                have heff_m_sh2 : LocalEffect m sh2.mem os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
                    (fun _ => False) (fun b => b = stBid) (fun _ => False) := by
                  have htr := heff_m_ms.trans (le_widen sh2.eff
                    (mr2 := [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)])
                    (mb2 := fun b => b = stBid) (a2 := fun _ => False) (f2 := fun _ => False)
                    (hmb := fun _ h => False.elim h)
                    (fun r hr => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                      rcases hr with rfl | rfl; exact Or.inl (.head _); exact Or.inr rfl))
                  refine ⟨htr.1, rfl, ?_, ?_, fun _ h => False.elim h, ?_⟩
                  · intro b hsb_s hnt _ _
                    have hne : b ≠ stBid := fun heq => by subst heq; simp [hst_none_m] at hsb_s
                    exact htr.2.2.1 b hsb_s (by rintro ⟨r, hr, hrb⟩; exact hnt ⟨r, (List.mem_append.mp hr).elim id id, hrb⟩)
                      (by simp [hne]) (by simp)
                  · intro b blk hbm htm _
                    have hne : b ≠ stBid := fun heq => by subst heq; rw [hbm] at hst_none_m; cases hst_none_m
                    obtain ⟨blk', hbm', hmeta, hbytes⟩ := htr.2.2.2.1 b blk hbm
                      (Or.inl (by rcases htm with ⟨r, hr, hrb⟩ | hf; exact ⟨r, List.mem_append.mpr (Or.inl hr), hrb⟩; exact hf.elim)) (by simp)
                    exact ⟨blk', hbm', hmeta, fun _ i hi => hbytes (by simp [hne]) i
                      (by rintro ⟨r, hr, hrest⟩; exact hi ⟨r, (List.mem_append.mp hr).elim id id, hrest⟩)⟩
                  · intro b blk hn hs
                    obtain ⟨hge, hlt, hor⟩ := htr.2.2.2.2.2 b blk hn hs
                    exact ⟨hge, hlt, hor.imp id (fun h => by simpa using h)⟩
                have hlib_sh2 : LibGlobalsOk prog gEnv m0 os0 sh2.mem os :=
                  LocalEffect.to_libGlobalsOk hlib heff_m_sh2 (fun b hm0b _ => ⟨(by
                    rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; rw [← hrb] at hm0b; dsimp only at hm0b; rw [Option.isNone_iff_eq_none.mp hm0_sb] at hm0b; cases hm0b),
                    id, id⟩)
                -- 9. `ret = inflateReset2(strm, windowBits);`
                rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
                simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false,
                  beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, vcDiscardAssignVarCont_some]
                rw [vcExprR_call_mk]
                refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflateReset2 ?_
                dsimp only [CTy.unqual]
                change match (inflateInit2Specs h userExt).toContracts "inflateReset2" with | none => False | some spec => _
                rw [hctr_r2]; dsimp only [CallSpec.toCallContract]
                refine ⟨fr2_f.sym_eq.symm, fr2_f.retTy_eq.symm,
                  congrArg (List.map CTy.unqual) fr2_f.paramTys_eq.symm, fr2_f.variadic_eq.symm, ?_⟩
                rw [(inflateReset2CoreSpec h userExt).paramTys_eq, (inflateReset2CoreSpec h userExt).variadic_eq,
                  (inflateReset2CoreSpec h userExt).pre_eq, (inflateReset2CoreSpec h userExt).post_eq]
                vc_steps
                have hco_r2 : Sem.coerceCallArgs sh2.mem (inflateTU_fn_inflateReset2.params.map (·.ty)) inflateTU_fn_inflateReset2.variadic
                    [(.ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))),
                     (.int .i32 wb, .int .i32)] = some [.ptr sb soff, .int .i32 wb] := by
                  simp [inflateTU_fn_inflateReset2, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits]
                  exact congrArg (Val.int .i32) BitVec.ofInt_toInt
                erw [hco_r2]; dsimp only
                have hfresh0 : HeapBlocksFreshFromLib m0 os0 iw0.ownedList := fun b hb => by
                  simp [iw0, InflateWitness.ownedList] at hb; subst hb
                  exact ⟨hst_none_m0_b, hst_ne_err⟩
                refine ⟨⟨hlib_sh2, .ptr sb soff, wb, rfl,
                  Or.inr ⟨sb, soff, iw0, rfl, sh2.s1.toTypedCell, hiw0_r2,
                    by simp [iw0, InflateWitness.ownedList, hst_ne_sb.symm], hfresh0⟩⟩, ?_⟩
                rintro rv_r2 m_r2 os_r2 ⟨hos_r2, hlib_r2, strm_r2, wb_r2, r_r2, hargs_r2, rfl, hpost_r2⟩
                subst os_r2
                injection hargs_r2 with ha1 ha2; subst ha1; cases ha2
                rcases hpost_r2 with ⟨hbad, _⟩ | ⟨sb_r, so_r, iw_r, hpt_r, hiw_r, _, hres_r2⟩
                · cases hbad
                injection hpt_r with h1 h2; subst h1 h2
                have := hiw_r.unique hiw0_r2; subst this
                -- Bind `ret = r_r2`
                vc_steps; refine ⟨⟨_, rfl⟩, ?_⟩; (try vc_bind); vc_steps
                -- 10. `if (ret != Z_OK) { ZFREE(strm, state); strm->state = Z_NULL; } return ret;`
                rcases hres_r2 with
                  ⟨hr0, iw', freed_r2, hsteq', hwd', hfr_r2, hiw', _, htin', htout', hacc', hsacc', hsacc_pos',
                    h5f', hmode', hbits', _, hhd', hmsg', _, _, _, heff_r2⟩ | ⟨hrm2, hmu_r2⟩
                · -- `ret == 0`: skip `if (ret != Z_OK)` and return `0`!
                  have hr0_bv : r_r2 = 0 := BitVec.eq_of_toInt_eq hr0
                  subst hr0_bv
                  refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
                  vc_steps
                  have hwin'_none : iw'.win? = none := by
                    rcases hwd' with hw | ⟨hw, _⟩ <;> exact hw
                  have hfr_false : ∀ b, ¬ freed_r2 b := fun b hf => by
                    have := (hfr_r2 b hf).1; simp [iw0] at this
                  have heff_all : LocalEffect m m_r2 os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
                      (fun _ => False) (fun b => b = stBid) (fun _ => False) := by
                    have htr := heff_m_sh2.trans (le_widen heff_r2
                      (mr2 := [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)])
                      (mb2 := fun b => b = stBid) (a2 := fun _ => False) (f2 := fun _ => False)
                      (fun _ hr => Or.inl hr)
                      (fun b hb => by simpa [iw0, InflateWitness.ownedList] using hb)
                      (fun _ h => h)
                      (fun b => ⟨fun hb => False.elim (hfr_false b hb), False.elim⟩))
                    refine ⟨htr.1, rfl, ?_, ?_, fun _ h => False.elim h, ?_⟩
                    · intro b hsb_s hnt _ _
                      have hne : b ≠ stBid := fun heq => by subst heq; simp [hst_none_m] at hsb_s
                      exact htr.2.2.1 b hsb_s (by rintro ⟨r, hr, hrb⟩; exact hnt ⟨r, (List.mem_append.mp hr).elim id id, hrb⟩)
                        (by simp [hne]) (by simp)
                    · intro b blk hbm htm _
                      have hne : b ≠ stBid := fun heq => by subst heq; rw [hbm] at hst_none_m; cases hst_none_m
                      obtain ⟨blk', hbm', hmeta, hbytes⟩ := htr.2.2.2.1 b blk hbm
                        (Or.inl (by rcases htm with ⟨r, hr, hrb⟩ | hf; exact ⟨r, List.mem_append.mpr (Or.inl hr), hrb⟩; exact hf.elim)) (by simp)
                      exact ⟨blk', hbm', hmeta, fun _ i hi => hbytes (by simp [hne]) i
                        (by rintro ⟨r, hr, hrest⟩; exact hi ⟨r, (List.mem_append.mp hr).elim id id, hrest⟩)⟩
                    · intro b blk hn hs
                      obtain ⟨hge, hlt, hor⟩ := htr.2.2.2.2.2 b blk hn hs
                      exact ⟨hge, hlt, hor.imp id (fun h => by simpa using h)⟩
                  have h4f_m : ∀ fld ∈ (["next_in", "avail_in", "next_out", "avail_out"] : List String),
                      readField? prog.tags m_r2 (.ptr sb soff) "z_stream_s" fld =
                        readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := by
                    intro fld hf
                    have h1 := h5f' fld (List.mem_cons_of_mem "state" hf)
                    have h2 := sh2.readField?_unchanged1 (fld := fld) hcomp_s rfl (by intro h; simp at h; subst h; simp at hf)
                    have h3 := readField?_congr_block prog.tags (off := soff) (st := "z_stream_s") (fld := fld) hsb_ms_eq
                    have h4 := sh_zf.readField?_unchanged (fld := fld) hcomp_s rfl (by
                      intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                      rcases h with rfl | rfl | rfl | rfl <;> simp at hf)
                    have h5 := readField?_congr_block prog.tags (off := soff) (st := "z_stream_s") (fld := fld) hsb_eq_str
                    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
                  have hsacc_m : StreamAccumulatorsInit prog.tags m (.ptr sb soff) →
                      StreamAccumulatorsInit prog.tags m_r2 (.ptr sb soff) := by
                    have hf_eq : ∀ fld ∈ (["total_in", "total_out", "adler", "data_type"] : List String),
                        readField? prog.tags sh2.mem (.ptr sb soff) "z_stream_s" fld =
                          readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := by
                      intro fld hf
                      have h2 := sh2.readField?_unchanged1 (fld := fld) hcomp_s rfl (by intro h; simp at h; subst h; simp at hf)
                      have h3 := readField?_congr_block prog.tags (off := soff) (st := "z_stream_s") (fld := fld) hsb_ms_eq
                      have h4 := sh_zf.readField?_unchanged (fld := fld) hcomp_s rfl (by
                        intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                        rcases h with rfl | rfl | rfl | rfl <;> simp at hf)
                      have h5 := readField?_congr_block prog.tags (off := soff) (st := "z_stream_s") (fld := fld) hsb_eq_str
                      exact h2.trans (h3.trans (h4.trans h5))
                    rintro ⟨⟨tin, htin⟩, ⟨tout, htout⟩, ⟨ad, had⟩, ⟨dt, hdt⟩⟩
                    exact hsacc'
                      ⟨⟨tin, by unfold readNatField? at htin ⊢; rw [hf_eq "total_in" (by decide)]; exact htin⟩,
                       ⟨tout, by unfold readNatField? at htout ⊢; rw [hf_eq "total_out" (by decide)]; exact htout⟩,
                       ⟨ad, by unfold readNatField? at had ⊢; rw [hf_eq "adler" (by decide)]; exact had⟩,
                       ⟨dt, by unfold readIntField? at hdt ⊢; rw [hf_eq "data_type" (by decide)]; exact hdt⟩⟩
                  refine ⟨⟨⟨rfl, hlib_r2, .ptr sb soff, wb, streamSz, .ptr vb voff, 0, rfl, rfl,
                    LocalEffect.to_stackPostPreserved heff_all (fun x hx => by
                      rcases hx with ⟨r, hr, hrx⟩ | hf; simp at hr; subst hr; dsimp only at hrx; simp [PtrBlock, hrx]; exact False.elim hf),
                    Or.inl ⟨rfl, sb, soff, iw', rfl, hwin'_none, (by rw [hsteq']; simp [iw0, hst_none_m]), hsteq' ▸ hst_ne_sb,
                      hsteq' ▸ hst_none_m0_b, hsteq' ▸ hst_ne_err, hiw', hacc', hsacc_m, hsacc_pos',
                      h4f_m, hmode', hbits', hhd', hmsg',
                      LocalEffect.to_preservesOutsideRange1 hsoff_ge0 heff_all,
                      LocalEffect.to_framePreserved heff_all
                        (fun b _ hna => ⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hna (Or.inl hrb.symm), id, id⟩)
                        (fun b _ hna ha => hna (Or.inr (hsteq' ▸ ha))),
                      LocalEffect.to_noHeapLeak heff_all (fun b ha => hsteq' ▸ ha)⟩⟩,
                    .ptr sb soff, [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)], (fun _ => False), (fun b => b = stBid),
                    rfl, heff_all,
                    (fun b hb => by rcases hb with ⟨r, hr, hrb⟩ | hf; simp at hr; subst hr; dsimp only at hrb; simp [PtrBlock, hrb]; exact False.elim hf),
                    fun b ha => by rw [show b = stBid from ha]; exact ⟨by simp [hst_none_m], hst_none_m0_b, hst_ne_err, sb, soff, iw', rfl, hiw', hsteq'.symm⟩⟩,
                    fun sp _ _ _ r' hargs hret => by
                      injection hargs with ha _; subst ha; injection hret with _ hr; subst hr
                      exact Or.inl ⟨rfl, sb, soff, iw', rfl, htin', htout', hwin'_none, hiw', hsteq' ▸ heff_all⟩⟩
                · -- `ret == -2`: `ZFREE(strm, state); strm->state = Z_NULL; return ret;`
                  have hr_ne0 : r_r2.toInt ≠ 0 := by omega
                  (try simp only [ne_eq])
                  refine ⟨fun _ => ?_, fun hc => False.elim (hc (by simp [IntKind.bits] <;> exact hr_ne0))⟩
                  -- `ZFREE(strm, state);`
                  (try vc_steps)
                  rw [vcExprR_arrow_paren]
                  have hsh2_r2 := sh2.step_roExt (MemUnchanged.roExt hmu_r2)
                  symheap_read
                  dsimp only [CTy.decay, CTy.unqual]
                  change match (inflateInit2Specs h userExt).toContracts "zcfree" with | none => False | some spec => _
                  rw [hctr_zcf]; dsimp only [CallSpec.toCallContract]
                  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
                  unfold vcCallArgs; rw [vcExprR_arrow_paren]; symheap_read
                  unfold vcCallArgs; vc_steps
                  have hco_zcf : Sem.coerceCallArgs m_r2 fzcf.paramTys fzcf.variadic
                      [(op1, .ptr .void), (.ptr stBid 0, .typedef "voidpf" (.ptr .void))] =
                      some [op1, .ptr stBid 0] := by
                    have hp : fzcf.paramTys = [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] := rfl
                    have hv : fzcf.variadic = false := rfl
                    rw [hp, hv]
                    rcases hop1_ok with rfl | ⟨ob, ooff, rfl⟩ <;>
                      simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
                  erw [hco_zcf]; dsimp only
                  obtain ⟨st_b2, hst_b2, hst_k2, _⟩ := hst_hrw2
                  refine ⟨⟨op1, .ptr stBid 0, rfl, hop1_ok, Or.inr ⟨stBid, st_b2, rfl, (hmu_r2.2 stBid).trans hst_b2, hst_k2⟩⟩, ?_⟩
                  rintro rv_f m_f os_f ⟨hos_f, _, hcf_post⟩; subst os_f
                  rcases hcf_post with ⟨hbad, _⟩ | ⟨stBid', _, hpeq, _, _, hnext_f, hnone_f, hoth_f⟩
                  · cases hbad
                  injection hpeq with h1 _; subst stBid'
                  -- `strm->state = Z_NULL; return ret;`
                  have sh_f := (SymHeap1.init (os := os) (hsh2_r2.s1.congr_blocks (hoth_f sb hst_ne_sb.symm)))
                  (try vc_unfold_to_loop); symheap_write; vc_steps
                  symheap_write_null1 sh_f , "state" , ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩
                  rename_i _ sh_f
                  vc_steps
                  -- Since `m.blocks stBid = none` AND `sh_f.mem.blocks stBid = none`, `LocalEffect m sh_f.mem` has `alloced = False, freed = False`!
                  have hnone_fin : sh_f.mem.blocks stBid = none := by
                    cases hs : sh_f.mem.blocks stBid with
                    | none => rfl
                    | some blk =>
                      exfalso
                      obtain ⟨hge_f, _, hor⟩ := sh_f.eff.2.2.2.2.2 stBid blk hnone_f hs
                      rcases hor with ⟨_, _⟩ | hf
                      · have hlt_f : stBid < m_f.nextBlock := Nat.lt_of_lt_of_le (m_r2.lt_nextBlock_of_some ((hmu_r2.2 stBid).trans hst_b2)) hnext_f
                        exact absurd hge_f (Nat.not_le_of_lt hlt_f)
                      · exact False.elim hf.1
                  have heff_fail : LocalEffect m sh_f.mem os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
                      (fun _ => False) (fun _ => False) (fun _ => False) := by
                    have heff_m_r2 := heff_m_sh2.step_roExt_gen (MemUnchanged.roExt hmu_r2)
                    have heff_f : LocalEffect m_r2 m_f os os [] (fun _ => False) (fun _ => False) (fun b => b = stBid) :=
                      ⟨hnext_f, rfl, fun b _ _ _ hnf => hoth_f b hnf,
                        (fun _ _ _ htm _ => by rcases htm with h | h; exact False.elim (touchesBlock_nil _ h); exact False.elim h),
                        (fun b hb => by rw [show b = stBid from hb]; exact ⟨st_b2, (hmu_r2.2 stBid).trans hst_b2, hst_k2, hnone_f⟩),
                        fun b blk hn hs => by
                          by_cases hbq : b = stBid
                          · subst hbq; rw [hnone_f] at hs; cases hs
                          · rw [hoth_f b hbq, hn] at hs; cases hs⟩
                    have htr := (heff_m_r2.trans heff_f).trans sh_f.eff
                    refine ⟨htr.1, rfl, ?_, ?_, fun _ h => False.elim h, ?_⟩
                    · intro b hsb_s hnt _ _
                      have hne : b ≠ stBid := fun heq => by subst heq; simp [hst_none_m] at hsb_s
                      exact htr.2.2.1 b hsb_s (by rintro ⟨r, hr, hrb⟩; simp at hr; rcases hr with rfl | rfl <;> exact hnt ⟨_, .head _, hrb⟩)
                        (by simp [hne] <;> exact fun _ => hne) (by simp [hne] <;> exact fun _ => hne)
                    · intro b blk hbm htm _
                      have hne : b ≠ stBid := fun heq => by subst heq; rw [hbm] at hst_none_m; cases hst_none_m
                      obtain ⟨blk', hbm', hmeta, hbytes⟩ := htr.2.2.2.1 b blk hbm
                        (by rcases htm with ⟨r, hr, hrb⟩ | h; exact Or.inl ⟨r, by simp at hr; subst hr; exact .head _, hrb⟩; exact False.elim h)
                        (by simp [hne] <;> exact fun _ => hne)
                      exact ⟨blk', hbm', hmeta, fun _ i hi => hbytes (by simp [hne] <;> exact fun _ => hne) i (by
                        rintro ⟨r, hr, hrb, hlo, hhi⟩; simp at hr
                        rcases hr with rfl | rfl <;> exact hi ⟨_, .head _, hrb, hlo, hhi⟩)⟩
                    · intro b blk hn hs
                      obtain ⟨hge, hlt, hor⟩ := htr.2.2.2.2.2 b blk hn hs
                      refine ⟨hge, hlt, hor.imp id (fun ha => by
                        exfalso; simp at ha; try (rcases ha with ⟨⟨h1, h2⟩, _⟩; exact h2 h1))⟩
                  have hlib_fail : LibGlobalsOk prog gEnv m0 os0 sh_f.mem os :=
                    LocalEffect.to_libGlobalsOk hlib heff_fail (fun b hm0b _ => ⟨(by
                      rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; rw [← hrb] at hm0b; dsimp only at hm0b; rw [Option.isNone_iff_eq_none.mp hm0_sb] at hm0b; cases hm0b), id, id⟩)
                  refine ⟨⟨⟨rfl, hlib_fail, .ptr sb soff, wb, streamSz, .ptr vb voff, r_r2, rfl, rfl,
                    LocalEffect.to_stackPostPreserved heff_fail (fun x hx => by
                      rcases hx with ⟨r, hr, hrx⟩ | hf; simp at hr; subst hr; dsimp only at hrx; simp [PtrBlock, hrx]; exact False.elim hf),
                    Or.inr ⟨hr_ne0, (fun sb' soff' hpt => by
                      injection hpt with h1 h2; subst h1 h2; exact LocalEffect.to_preservesOutsideRange1 hsoff_ge0 heff_fail),
                      LocalEffect.to_framePreserved heff_fail
                        (fun b _ hna => ⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; dsimp only at hrb; exact hna (by simp [PtrBlock, hrb]), id, id⟩)
                        (fun _ _ _ => id),
                      LocalEffect.to_noHeapLeak heff_fail (fun _ h => False.elim h)⟩⟩,
                    .ptr sb soff, [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)], (fun _ => False), (fun _ => False),
                    rfl, heff_fail,
                    (fun b hb => by rcases hb with ⟨r, hr, hrb⟩ | hf; simp at hr; subst hr; dsimp only at hrb; simp [PtrBlock, hrb]; exact False.elim hf),
                    fun _ h => False.elim h⟩,
                    fun sp _ _ _ r' hargs hret => by
                      injection hargs with hs _; subst hs; injection hret with _ hr; subst hr
                      have hkeep : ∀ fld, fld ∉ (["msg", "zalloc", "zfree", "opaque", "state"] : List String) →
                          readField? prog.tags sh_f.mem (.ptr sb soff) "z_stream_s" fld =
                            readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun fld hnf =>
                        (sh_f.readField?_unchanged (fld := fld) hcomp_s rfl (by
                          intro h; apply hnf; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
                          rcases h with h | h | h | h <;> simp_all)).trans
                        ((readField?_congr_block _ (hoth_f sb hst_ne_sb.symm)).trans
                        ((readField?_congr_block _ (hmu_r2.2 sb)).trans
                        ((sh2.readField?_unchanged1 (fld := fld) hcomp_s rfl (by
                          intro h; apply hnf; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
                          rcases h with h | h | h | h <;> simp_all)).trans
                        ((readField?_congr_block _ hsb_ms_eq).trans
                        ((sh_zf.readField?_unchanged (fld := fld) hcomp_s rfl (by
                          intro h; apply hnf; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
                          rcases h with h | h | h | h <;> simp [h])).trans
                          (readField?_congr_block _ hsb_eq_str))))))
                      exact Or.inr ⟨hr_ne0, (fun hbad => by cases hbad), fun sb' so' hpt => by
                        injection hpt with h1 h2; subst h1 h2
                        exact ⟨heff_fail, hkeep, Or.inr sh_f.sAt.readField?_eq⟩⟩⟩

private theorem inflateInit2Pre_stack_ext {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem} {os0 os : OSState}
    {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hpre : InflateInit2Pre prog gEnv m0 os0 m_clean os args) :
    InflateInit2Pre prog gEnv m0 os0 m os args := by
  rcases hpre with ⟨hlib, strm, wb, ss, ver, rfl, hver, hst⟩
  refine ⟨hslot.libGlobalsOk hlib, strm, wb, ss, ver, rfl,
    hver.imp id (fun ⟨vb, voff, len, hpt, hstr⟩ => ⟨vb, voff, len, hpt, hslot.strlenAt hstr⟩),
    hst.imp id fun ⟨sb, so, hpt, ⟨_, _, sblk, hp2, hsb, h1, h2, h3⟩, hm0_sb, hne_e, ⟨za, hza, hza_ok⟩, ⟨zf, hzf, hzf_ok⟩⟩ => by
      subst hpt; cases hp2
      have hsb_eq := hslot.blocks_eq_of_some hsb
      have hsb_ag : m.blocks sb = m_clean.blocks sb := hsb_eq.trans hsb.symm
      exact ⟨sb, so, rfl, ⟨sb, so, sblk, rfl, hsb_eq, h1, h2, h3⟩, hm0_sb, hne_e,
        ⟨za, (readField?_congr_block prog.tags hsb_ag).trans hza,
          hza_ok.imp id fun ⟨hfn, op, hop, hop_ok⟩ =>
            ⟨hfn, op, (readField?_congr_block prog.tags hsb_ag).trans hop, hop_ok⟩⟩,
        ⟨zf, (readField?_congr_block prog.tags hsb_ag).trans hzf, hzf_ok⟩⟩⟩

private theorem frozenInflateInit2Post_stack_drop {prog : Prog} {gEnv : Env} {m0 m_clean m m_after : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m_after.blocks b = some blk)
    (hpre : InflateInit2Pre prog gEnv m0 os0 m_clean os args)
    (hpost : FrozenInflateInit2PostBase prog gEnv m0 os0 m os args rv m_after os') :
    FrozenInflateInit2PostBase prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  rcases hpre with ⟨hlib_c, strm0, wb0, ss0, ver0, rfl, _, hst0⟩
  rcases hpost with ⟨⟨hos_a, hlib_a, strm1, wb1, ss1, ver1, r, hargs1, hret, hsp, hor⟩, strm2, mr, mb, alloced, hhd, heff, htouch, hall⟩
  subst os'
  injection hargs1 with ha1 ha234; injection ha234 with ha2 ha34; injection ha34 with ha3 ha4
  subst ha1; cases ha2; subst ha3; cases ha4
  simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
  have heff_d := heff.post_drop hslot (fun _ _ h => False.elim h)
  have hsp_d : StackPostPreserved m_clean (dropBlks m_after bs) (fun b => PtrBlock strm0 = some b) :=
    LocalEffect.to_stackPostPreserved heff_d (fun b hb => by
      rcases hb with ht | hm; exact htouch b (Or.inl ht); exact htouch b (Or.inr hm))
  refine ⟨⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, strm0, wb0, ss0, ver0, r, rfl, hret, hsp_d, ?_⟩,
    strm0, mr, mb, alloced, rfl, heff_d, htouch, ?_⟩
  · rcases hor with ⟨hr0, sb, so, iw, rfl, hw0, hnm, hne, hm0n, hne_e, hiw_a, hacc_a, hsacc_a, hsacc_pos_a,
        h4f_a, hmode_a, hbits_a, hhd_a, hmsg_a, hpor_a, _, hnhl_a⟩ | ⟨hne0, hpor_a, _, hnhl_a⟩
    · rcases hst0 with hbad | ⟨sb', so', hpt, ⟨_, _, sblk0, hp2, hsb0, _⟩, _⟩
      · cases hbad
      injection hpt with h1 h2; subst h1 h2; cases hp2
      have hnot_sb := hslot.not_mem_of_some hsb0
      have hdsb := dropBlks_blocks_not_mem m_after bs hnot_sb
      have hnot_st : iw.stBid ∉ bs := fun hm => by
        obtain ⟨_, hst_m, _⟩ := hslot.is_stack iw.stBid hm
        rw [hst_m] at hnm; simp at hnm
      have hdst := dropBlks_blocks_not_mem m_after bs hnot_st
      have hnm_c : (m_clean.blocks iw.stBid).isNone = true := by
        rw [← hslot.agree iw.stBid hnot_st]; exact hnm
      exact Or.inl ⟨hr0, sb, so, iw, rfl, hw0, hnm_c, hne, hm0n, hne_e,
        hslot.drop_inflateStateInv hstk hnot_sb hiw_a,
        fun wrap hwr => InflateAccumulatorsInit.congr_block hdsb
          (hacc_a wrap ((readIntField?_congr_block prog.tags hdst).symm.trans hwr)),
        fun hs0 => StreamAccumulatorsInit.congr_block hdsb
          (hsacc_a (StreamAccumulatorsInit.congr_block (hslot.agree sb hnot_sb) hs0)),
        fun hwb0 => StreamAccumulatorsInit.congr_block hdsb (hsacc_pos_a hwb0),
        fun fld hm => (readField?_congr_block prog.tags hdsb).trans
          ((h4f_a fld hm).trans (readField?_congr_block prog.tags (hslot.agree sb hnot_sb))),
        (readNatField?_congr_block prog.tags hdst).trans hmode_a,
        (readNatField?_congr_block prog.tags hdst).trans hbits_a,
        (readField?_congr_block prog.tags hdst).trans hhd_a,
        (readField?_congr_block prog.tags hdsb).trans hmsg_a,
        hslot.drop_preservesOutsideRange hnot_sb hpor_a,
        LocalEffect.to_framePreserved heff_d
          (fun b _ hna => ⟨fun ht => hna (Or.inl (by have := htouch b (Or.inl ht); simp [PtrBlock] at this; exact this.symm)),
            fun hm => hna (Or.inl (by have := htouch b (Or.inr hm); simp [PtrBlock] at this; exact this.symm)), id⟩)
          (fun b _ hna ha => by
            obtain ⟨_, _, _, sb1, so1, iw1, hpt1, hiw1, hb1⟩ := hall b ha
            injection hpt1 with h1 h2; subst h1 h2
            have := hiw1.toPreReset.unique hiw_a.toPreReset; subst this
            exact hna (Or.inr hb1)),
        hslot.drop_noHeapLeak hnhl_a⟩
    · refine Or.inr ⟨hne0, fun sb so hpt => by
        subst hpt
        rcases hst0 with hbad | ⟨sb', so', hpt2, ⟨_, _, sblk0, hp2, hsb0, _⟩, _⟩
        · cases hbad
        injection hpt2 with h1 h2; subst h1 h2; cases hp2
        exact hslot.drop_preservesOutsideRange (hslot.not_mem_of_some hsb0) (hpor_a sb so rfl),
        LocalEffect.to_framePreserved heff_d
          (fun b _ hna => ⟨fun ht => hna (htouch b (Or.inl ht)), fun hm => hna (htouch b (Or.inr hm)), id⟩)
          (fun b _ _ ha => by
            obtain ⟨hnm, _, _, _, _, iw1, _, hiw1, rfl⟩ := hall b ha
            obtain ⟨st_b, hst_b, hstk_b, _⟩ := hiw1.1
            rcases hnhl_a iw1.stBid st_b hst_b hstk_b with his | hf
            · rw [Option.isNone_iff_eq_none.mp hnm] at his; cases his
            · exact False.elim hf),
        hslot.drop_noHeapLeak hnhl_a⟩
  · intro b ha
    obtain ⟨hnm, hm0n, hne_e, sb, so, iw, rfl, hiw_a, hb_eq⟩ := hall b ha
    rcases hst0 with hbad | ⟨sb', so', hpt, ⟨_, _, sblk0, hp2, hsb0, _⟩, _⟩
    · cases hbad
    injection hpt with h1 h2; subst h1 h2; cases hp2
    have hnot_b : b ∉ bs := fun hm => by
      obtain ⟨_, hb_m, _⟩ := hslot.is_stack b hm; rw [hb_m] at hnm; simp at hnm
    exact ⟨by rw [← hslot.agree b hnot_b]; exact hnm, hm0n, hne_e, sb, so, iw, rfl,
      hslot.drop_inflateStateInv hstk (hslot.not_mem_of_some hsb0) hiw_a, hb_eq⟩

noncomputable def inflateInit2_CoreSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (InflateInit2CorePost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (inflateInit2Specs h userExt)
    inflateTU_fn_inflateInit2_ inflateInit2Ann
    (InflateInit2Pre prog gEnv m0 os0) (InflateInit2CorePost prog gEnv m0 os0)
    h.prog_fns_inflateInit2_ inflateInit2Ann_erase
    (fun p hp => by simp [inflateTU_fn_inflateInit2_] at hp; rcases hp with rfl | rfl | rfl | rfl <;> rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, strm0, wb0, ss0, ver0, rfl, _, hst0⟩ ⟨⟨_, strm1, mr, mb, alloced, hhd, heff, htouch, _⟩, _⟩
      simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
      refine ⟨mr, mb, alloced, (fun _ => False), heff, fun x hx => ⟨?_, ?_⟩⟩
      · intro ht; have hpb := htouch x (Or.inl ht)
        rcases hst0 with rfl | ⟨sb, so, rfl, ⟨_, _, sblk, hp, hsb, _⟩, _⟩
        · simp [PtrBlock] at hpb
        · cases hp; simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; exact hslot.not_mem_of_some hsb hx
      · intro hm; have hpb := htouch x (Or.inr hm)
        rcases hst0 with rfl | ⟨sb, so, rfl, ⟨_, _, sblk, hp, hsb, _⟩, _⟩
        · simp [PtrBlock] at hpb
        · cases hp; simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; exact hslot.not_mem_of_some hsb hx)
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks
        ⟨⟨⟨hos, hlib, strm, wb, ss, ver, r, hargs, hret, hsp, hor⟩, strm1, mr, mb, alloced, hhd, heff, htouch, hall⟩, htot⟩
      subst hos
      refine ⟨⟨⟨rfl, LibGlobalsOk.congr_blocks hblks hlib, strm, wb, ss, ver, r, hargs, hret,
        StackPostPreserved.congr_blocks_right hle hblks hsp,
        hor.imp
          (fun ⟨hr0, sb, so, iw, hsp0, hw0, hnm, hne, hm0n, hne_e, hiw, hacc, hsacc, hsacc_pos,
              h4f, hmode0, hbits0, hhd0, hmsg0, hpor, hfp, hnhl⟩ => by
            subst hsp0
            exact ⟨hr0, sb, so, iw, rfl, hw0, hnm, hne, hm0n, hne_e,
              InflateStateInv.congr_all_blocks hblks hiw,
              fun wrap hwr => InflateAccumulatorsInit.congr_block (hblks sb)
                (hacc wrap ((readIntField?_congr_block prog.tags (hblks iw.stBid)).symm.trans hwr)),
              fun hs0 => StreamAccumulatorsInit.congr_block (hblks sb) (hsacc hs0),
              fun hwb0 => StreamAccumulatorsInit.congr_block (hblks sb) (hsacc_pos hwb0),
              fun fld hm => (readField?_congr_block prog.tags (hblks sb)).trans (h4f fld hm),
              (readNatField?_congr_block prog.tags (hblks iw.stBid)).trans hmode0,
              (readNatField?_congr_block prog.tags (hblks iw.stBid)).trans hbits0,
              (readField?_congr_block prog.tags (hblks iw.stBid)).trans hhd0,
              (readField?_congr_block prog.tags (hblks sb)).trans hmsg0,
              PreservesOutsideRange.congr_blocks_right hblks hpor,
              FramePreserved.congr_blocks_right hblks hfp,
              NoHeapLeak.congr_blocks_right hblks hnhl⟩)
          (fun ⟨hne0, hpor, hfp, hnhl⟩ =>
            ⟨hne0, fun sb so hsp => PreservesOutsideRange.congr_blocks_right hblks (hpor sb so hsp),
              FramePreserved.congr_blocks_right hblks hfp,
              NoHeapLeak.congr_blocks_right hblks hnhl⟩)⟩,
        strm1, mr, mb, alloced, hhd, heff.post_ext hle hblks, htouch,
        fun b ha => by
          obtain ⟨c1, c2, c3, sb, so, iw, hsp0, hiw, hb_eq⟩ := hall b ha
          rw [hsp0] at hiw ⊢
          exact ⟨c1, c2, c3, sb, so, iw, rfl, InflateStateInv.congr_all_blocks hblks hiw, hb_eq⟩⟩,
        fun sp wb' ss' ver' r' ha1 hr1 =>
          (htot sp wb' ss' ver' r' ha1 hr1).imp
            (fun ⟨hr0, sb, so, iw, hsp0, ht1, ht2, hw0, hiw, heff0⟩ => by
              subst hsp0
              exact ⟨hr0, sb, so, iw, rfl,
                (readNatField?_congr_block prog.tags (hblks sb)).trans ht1,
                (readNatField?_congr_block prog.tags (hblks sb)).trans ht2,
                hw0, InflateStateInv.congr_all_blocks hblks hiw,
                heff0.post_ext hle hblks⟩)
            (fun ⟨hne0, hnull, hptr⟩ =>
              ⟨hne0, fun hn => (hnull hn).post_ext hle hblks,
                fun sb so hp => by
                  obtain ⟨h1, h2, h3⟩ := hptr sb so hp; subst hp
                  refine ⟨h1.post_ext hle hblks, fun fld hf => ?_, ?_⟩
                  · rw [readField?_congr_block _ (hblks sb)]; exact h2 fld hf
                  · rw [readField?_congr_block _ (hblks sb)]; exact h3⟩)⟩)
    (fun hslot hpre => inflateInit2Pre_stack_ext hslot hpre)
    (by
      rintro m_clean m m_after os os' args rv bs hslot hstk hpre ⟨hfroz, htot⟩
      have hfd := frozenInflateInit2Post_stack_drop hslot hstk hpre hfroz
      rcases hpre with ⟨_, strm0, wb0, ss0, ver0, rfl, _, hst0⟩
      have hos_eq : os' = os := hfroz.1.1; subst hos_eq
      refine ⟨hfd, fun sp wb' ss' ver' r' ha1 hr1 => ?_⟩
      injection ha1 with h1 h234; injection h234 with h2 h34; injection h34 with h3 h4
      subst h1; cases h2; subst h3; cases h4
      exact (htot strm0 wb0 ss0 ver0 r' rfl hr1).imp
        (fun ⟨hr0, sb, so, iw, hsp0, ht1, ht2, hw0, hiw_a, heff0⟩ => by
          subst hsp0
          rcases hst0 with hbad | ⟨sb', so', hpt, ⟨_, _, sblk0, hp2, hsb0, _⟩, _⟩
          · cases hbad
          injection hpt with h1 h2; subst h1 h2; cases hp2
          have hnot_sb := hslot.not_mem_of_some hsb0
          have hdsb := dropBlks_blocks_not_mem m_after bs hnot_sb
          exact ⟨hr0, sb, so, iw, rfl,
            (readNatField?_congr_block prog.tags hdsb).trans ht1,
            (readNatField?_congr_block prog.tags hdsb).trans ht2,
            hw0, hslot.drop_inflateStateInv hstk hnot_sb hiw_a,
            heff0.post_drop hslot (fun _ _ h => False.elim h)⟩)
        (fun ⟨hne0, hnull, hptr⟩ =>
          ⟨hne0, fun hn => (hnull hn).post_drop hslot (fun _ _ h => False.elim h),
            fun sb so hp => by
              obtain ⟨h1, h2, h3⟩ := hptr sb so hp
              subst hp
              rcases hst0 with hbad | ⟨sb', so', hpt, ⟨_, _, sblk0, hp2, hsb0, _⟩, _⟩
              · cases hbad
              injection hpt with e1 e2; subst e1 e2; cases hp2
              have hnot_sb := hslot.not_mem_of_some hsb0
              have hdsb := dropBlks_blocks_not_mem m_after bs hnot_sb
              have hcl : ∀ fld, readField? prog.tags m_clean (.ptr sb so) "z_stream_s" fld =
                  readField? prog.tags m (.ptr sb so) "z_stream_s" fld := fun fld => by
                first
                  | exact readField?_congr_block _ (hslot.agree sb hnot_sb)
                  | exact readField?_congr_block _ (hslot.agree sb hnot_sb).symm
              refine ⟨h1.post_drop hslot (fun _ _ h => False.elim h), fun fld hf => ?_, ?_⟩
              · rw [readField?_congr_block _ hdsb]; (try rw [hcl]); exact h2 fld hf
              · rw [readField?_congr_block _ hdsb]; (try rw [hcl]); exact h3⟩))
    (inflateInit2_vcFn h userExt)

/-- Frozen export spec for `inflateInit2_` matching `FrozenInflateExportSpecs.inflateInit2_`! -/
noncomputable def inflateInit2_frozenSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (FrozenInflateInit2Post prog gEnv m0 os0) :=
  (inflateInit2_CoreSpec h userExt).adapt
    (Pre2 := InflateInit2Pre prog gEnv m0 os0) (Post2 := FrozenInflateInit2Post prog gEnv m0 os0)
    (fun _ _ _ hp => hp)
    (fun _ _ _ _ _ _ _ hpo => ⟨hpo.1, fun sp rest r hargs hret hne => by
      obtain ⟨_, _, _, wb, ss, ver, _, hargs', _⟩ := hpo.1.1
      rw [hargs] at hargs'
      injection hargs' with e1 e2; subst e1
      rcases hpo.2 sp wb ss ver r (by rw [hargs, e2]) hret with ⟨hr0, _⟩ | ⟨_, _, hptr⟩
      · exact absurd hr0 hne
      · cases sp with
        | ptr sb soff => exact (hptr sb soff rfl).2
        | _ => exact ⟨fun _ _ => rfl, Or.inl rfl⟩⟩)
    (fun hslot hpre => inflateInit2Pre_stack_ext hslot hpre)
    (fun hslot ⟨_, strm0, _, _, _, hargs0, _, hst0⟩ ⟨⟨⟨_, _, strm, _, _, _, _, hargs, _, hsp, _⟩, _⟩, _⟩ => by
      rw [hargs0] at hargs; injection hargs with h1 _; subst h1
      refine ⟨hsp.1, fun b hb blk hbm hk => (hsp.2 b blk hbm hk).1 ?_, fun b blk hbm hk => (hsp.2 b blk hbm hk).2⟩
      rcases hst0 with rfl | ⟨sb, so, rfl, ⟨_, _, sblk, hp, hsb, _⟩, _⟩
      · simp [PtrBlock]
      · cases hp; simp only [PtrBlock, Option.some.injEq]; intro heq; exact hslot.not_mem_of_some hsb (heq ▸ hb))
    (fun hslot hstk hpre hpost => ⟨frozenInflateInit2Post_stack_drop hslot hstk hpre hpost.1,
      fun sp rest r hargs hret hne => by
        obtain ⟨h2, h3⟩ := hpost.2 sp rest r hargs hret hne
        cases sp with
        | ptr sb so =>
          rcases hpre with ⟨_, strm0, _, _, _, hargs0, _, hst0⟩
          rw [hargs0] at hargs; injection hargs with e1 _; subst e1
          rcases hst0 with hbad | ⟨sb', so', hpt, ⟨_, _, sblk0, hp2, hsb0, _⟩, _⟩
          · cases hbad
          injection hpt with e1 e2; subst e1 e2; cases hp2
          have hnot_sb := hslot.not_mem_of_some hsb0
          have hcl := fun (fld : String) => readField?_congr_block prog.tags (st := "z_stream_s") (fld := fld)
            (off := so) (hslot.agree sb hnot_sb)
          refine ⟨fun fld hf => ?_, ?_⟩
          · rw [readField?_congr_block _ (dropBlks_blocks_not_mem _ _ hnot_sb), ← hcl]; exact h2 fld hf
          · rw [readField?_congr_block _ (dropBlks_blocks_not_mem _ _ hnot_sb), ← hcl]; exact h3
        | _ => exact ⟨fun _ _ => rfl, Or.inl rfl⟩⟩)

/-- End-to-end public API safety (`ContractSafe`) for `Zlib.Inflate.inflateInit2__contract`! -/
theorem inflateInit2__safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Inflate.inflateInit2__contract := by
  refine (inflateInit2_CoreSpec h userExt).to_contractSafe_inv
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_inflateInit2_ rfl
    (fun p hp => by simp [inflateTU_fn_inflateInit2_] at hp; rcases hp with rfl | rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hInv hcp hawt => by
      obtain ⟨strm, wb, ver, ss, rfl, _, ⟨wbBv, rfl⟩, _, ⟨ssBv, rfl⟩⟩ := argsWellTyped_4 hawt
      rcases hcp with ⟨hisr, hver⟩
      refine ⟨hInv.toLibGlobalsOk, strm, wbBv, ssBv, ver, rfl, hver, hisr.imp id ?_⟩
      rintro ⟨htc, _, _, hza, hzf⟩
      rcases id htc with ⟨sb, so, _, rfl, _⟩
      obtain ⟨hm0_none, hne_err⟩ := zStream_cell_fresh_m0 h hInv htc
      exact ⟨sb, so, rfl, htc, hm0_none, hne_err, ⟨.null, hza, Or.inl rfl⟩, ⟨.null, hzf, Or.inl rfl⟩⟩)
    (fun v owned m os args ret m' os' hInv hcp hawt hpo => ?_)
  obtain ⟨strm, wb, ver, ss, rfl, _, ⟨wbBv, rfl⟩, _, ⟨ssBv, rfl⟩⟩ := argsWellTyped_4 hawt
  rcases hpo with ⟨⟨⟨hos_eq, _, strm1, wb1, ss1, ver1, r, hargs1, rfl, _, hor⟩, _⟩, htot⟩
  subst os'
  injection hargs1 with ha1 ha234; injection ha234 with ha2 ha34; injection ha34 with ha3 ha4
  subst ha1; cases ha2; subst ha3; cases ha4
  rcases htot strm wbBv ssBv ver r rfl rfl with
    ⟨hr0, sb, so, iw, rfl, htin, htout, hw0, hiw, heff0⟩ | ⟨hne0, hnull_eff, hptr_eff⟩
  · -- Success (`r.toInt = 0`)
    rcases hor with ⟨_, sb', so', iw', hpt, hw0', hnm, hne_sb, hm0n, hne_err, hiw', _, _, _, h4f, _, _, hhd_st, _, _, _, _⟩ | ⟨hbad, _⟩
    · injection hpt with h1 h2; subst h1 h2
      have hiw_eq : iw' = iw := hiw'.toPreReset.unique hiw.toPreReset; subst iw'
      have hr0_bv : r = 0 := BitVec.eq_of_toInt_eq (by dsimp only [IntKind.bits] at *; rw [hr0]; rfl)
      subst hr0_bv
      rcases hcp.1 with hbad | ⟨htc0, hdisj0, hsep_st, _, _⟩
      · cases hbad
      have hsb_not_own : ¬ owned sb := hdisj0 sb rfl
      have hso0 : 0 ≤ so.toInt := by
        rcases htc0 with ⟨_, _, _, hpt, _, _, hin, _⟩; cases hpt; exact (inBounds_iff.mp hin).1
      have hown_eq : ∀ b, b ∈ iw.ownedList ↔ b = iw.stBid := fun b => by simp [InflateWitness.ownedList, hw0]
      have heff_iw : LocalEffect m m' os os [(sb, so.toInt.toNat, so.toInt.toNat + 112)] (fun _ => False) (fun b => b ∈ iw.ownedList) (fun _ => False) := by
        simpa [hown_eq] using heff0
      have hiw_fresh : ∀ b ∈ iw.ownedList, (m.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧
          b ≠ os0.errnoBlk ∧ b ≠ sb := by
        intro b hb; rw [hown_eq] at hb; subst hb; exact ⟨hnm, hm0n, hne_err, hne_sb⟩
      have hsep112 : ∀ key k, (key, k) ∈ v.streams → SeparatedSlices (.ptr sb so) 112 (.ptr key.1 key.2) 112 := by
        intro key k hmem
        have hs := hsep_st (key, k) hmem
        have hsz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init h).sizeEq
        simpa only [hsz] using hs
      obtain ⟨owned', hown_iff, hownf, hInv'⟩ :=
        ZlibInv.add_inflate_stream hInv hsep112 htc0 hsb_not_own hiw hiw_fresh heff_iw
      -- Establish `StreamInitPost`
      have htc' : TypedCell prog.tags m' (.ptr sb so) (.structTy "z_stream_s") := by
        rcases htc0 with ⟨_, _, sblk0, hp, hsb0, hp0, hin0, hal0⟩; cases hp
        obtain ⟨sblk', hsb', hmeta, _⟩ := heff_iw.2.2.2.1 sb sblk0 hsb0 (Or.inl ⟨_, .head _, rfl⟩) id
        exact ⟨sb, so, sblk', rfl, hsb', hmeta.2.2.1.trans hp0,
          by simpa [Mem.inBounds, hmeta.1] using hin0, by simpa [Mem.isAligned, hmeta.2.2.2.2] using hal0⟩
      obtain ⟨stblk', hst', hstk', _⟩ := hiw.1
      have hwsize0 : readNatField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "wsize" = some 0 := by
        rcases hiw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, ws, _, _, _, _, _, _, _, hws, _, _, _, _, _, _, _, _, _, _, hwm⟩
        rw [hw0] at hwm; rw [hwm.2.1] at hws; exact hws
      have hsip : StreamInitPost prog.tags m m' (.ptr sb so) false :=
        ⟨htc', htin, htout, h4f, iw.stBid, stblk', hnm, hst', hstk', hiw.2.2.1, hhd_st, hwsize0⟩
      refine ⟨.int .i32 0, C99.Proof.castVal_int_self m' .i32 0,
        [(sb, so.toInt.toNat, so.toInt.toNat + 112)], (fun _ => False), (fun b => b ∈ iw.ownedList), (fun _ => False),
        owned', v.addStream (.ptr sb so) .inflate,
        LocalEffect.to_osLocalEffect heff_iw,
        (fun b _ htm => by
          rcases htm with ⟨rg, hrg, hrb⟩ | h | h
          · simp at hrg; subst hrg; subst hrb; exact Or.inr (Or.inr (Or.inl ⟨.ptr sb so, .head _, rfl⟩))
          · exact False.elim h
          · exact False.elim h),
        (fun b ha => (hown_iff b).mpr (Or.inr ha)), hownf,
        by simp only [Zlib.Inflate.inflateInit2__contract, show (Int32.ofBitVec (0 : BV32) == 0) = true from rfl, ↓reduceIte]
           exact ⟨trivial, Or.inr hsip⟩,
        hInv',
        fun _ => ⟨fun rg hrg => by simp only [List.mem_singleton] at hrg; subst hrg; exact Or.inl ⟨sb, so, rfl, hso0, rfl, rfl, rfl⟩,
          (fun _ h => h.elim), (fun _ h => h.elim)⟩⟩
    · exact absurd hr0 hbad
  · -- Failure (`r.toInt ≠ 0`)
    have hr_ne0 : Int32.ofBitVec r ≠ 0 := fun h0 => hne0 (by
      have hbv0 : r = 0 := congrArg Int32.toBitVec h0
      dsimp only [IntKind.bits] at *; rw [hbv0]; rfl)
    have hr_beq : (Int32.ofBitVec r == 0) = false := beq_false_of_ne hr_ne0
    rcases hcp.1 with rfl | ⟨htc0, hdisj0, hsep_st, _, _⟩
    · have heff_n := hnull_eff rfl
      refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
        [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
        LocalEffect.to_osLocalEffect heff_n,
        (fun b _ htm => by rcases htm with h | h | h; exact False.elim (touchesBlock_nil b h); exact False.elim h; exact False.elim h),
        (fun _ h => False.elim h), (fun _ ho => Or.inl ho),
        by simp only [Zlib.Inflate.inflateInit2__contract, hr_beq, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, Or.inl hr_ne0⟩,
        hInv.roExt (LocalEffect.to_roExt_empty heff_n),
        fun _ => ⟨(fun _ h => by cases h), (fun _ h => h.elim), (fun _ h => h.elim)⟩⟩
    · obtain ⟨sb, so, sblk0, rfl, hsb0, hp0, hin0, _⟩ := htc0
      have hso0 : 0 ≤ so.toInt := (inBounds_iff.mp hin0).1
      have heff_p : LocalEffect m m' os os [(sb, so.toInt.toNat, so.toInt.toNat + 112)] (fun _ => False) (fun _ => False) (fun _ => False) := by
        simpa using (hptr_eff sb so rfl).1
      have hsb_ne_e := hInv.ne_errno_of_zstream ⟨sb, so, sblk0, rfl, hsb0, hp0, hin0, ‹_›⟩
      have hnd_v : StreamsDisjoint v := by rcases hInv with ⟨_, _, _, _, _, _, _, _, hnd, _⟩; exact hnd
      have hInv' : ZlibInv prog gEnv m0 os0 v owned m' os :=
        ZlibInv.mut_user_ranges (hmr_err := (errno_fp_single (mb := fun _ => False) hsb_ne_e id).1) hInv heff_p
          (fun rg hrg => by simp at hrg; subst hrg; exact ⟨sblk0, hsb0, hp0⟩)
          (fun b hb => by rcases hb with ⟨rg, hrg, hrb⟩; simp at hrg; subst hrg; subst hrb; exact hdisj0 sb rfl)
          (fun key k hbk => Or.inr (by
            have hsz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init h).sizeEq
            have hsep : SeparatedSlices (.ptr sb so) 112 (.ptr key.1 key.2) 112 := by
              simpa only [hsz] using hsep_st (key, k) hbk
            have hko0 : 0 ≤ key.2.toInt := hnd_v.2.1 (key, k) hbk
            obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp (hInv.stream_blk_some hbk)
            obtain ⟨blk', hblk', hmeta, hbytes⟩ := OSLocalEffect.block_bytes_eq_on_range
              (LocalEffect.to_osLocalEffect heff_p) hblk
              (lo := key.2.toInt.toNat) (hi := key.2.toInt.toNat + 112)
              (fun rg hrg hrb => by
                simp only [List.mem_singleton] at hrg; subst hrg; dsimp only at hrb ⊢
                simp only [SeparatedSlices, DisjointByteRanges] at hsep
                rcases hsep with h1 | h1 | h1 | h1 | h1
                · omega
                · omega
                · exact False.elim (h1 hrb)
                · exact Or.inl (by omega)
                · exact Or.inr (by omega))
              id id (hInv.stream_ne_errno hbk) (fun _ => rfl)
            exact readField?_zstream_protected_eq (zStreamLayoutOK_of_init h) hblk hblk' hmeta hko0 hbytes))
          (fun _ h => False.elim h)
      refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
        [(sb, so.toInt.toNat, so.toInt.toNat + 112)], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
        LocalEffect.to_osLocalEffect heff_p,
        (fun b _ htm => by
          rcases htm with ⟨rg, hrg, hrb⟩ | h | h
          · simp at hrg; subst hrg; subst hrb; exact Or.inr (Or.inr (Or.inl ⟨.ptr sb so, .head _, rfl⟩))
          · exact False.elim h
          · exact False.elim h),
        (fun _ h => False.elim h), (fun _ ho => Or.inl ho),
        by simp only [Zlib.Inflate.inflateInit2__contract, hr_beq, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, Or.inl hr_ne0⟩,
        hInv',
        fun _ => ⟨fun rg hrg => by simp only [List.mem_singleton] at hrg; subst hrg; exact Or.inl ⟨sb, so, rfl, hso0, rfl, rfl, rfl⟩,
          (fun _ h => h.elim), (fun _ h => h.elim)⟩⟩

/-! ## 3. `inflateInit_` (`FrozenCallSpec` and `ContractSafe`) -/

def InflateInitCorePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenInflateInitPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ strmPtr verPtr streamSz r,
    args = [strmPtr, verPtr, .int .i32 streamSz] →
    ret = .int .i32 r →
    ((r.toInt = 0 ∧ ∃ sb soff iw, strmPtr = .ptr sb soff ∧
        readNatField? prog.tags m' strmPtr "z_stream_s" "total_in" = some 0 ∧
        readNatField? prog.tags m' strmPtr "z_stream_s" "total_out" = some 0 ∧
        iw.win? = none ∧ InflateStateInv prog.tags gEnv m' strmPtr iw ∧
        LocalEffect m m' os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
          (fun _ => False) (fun b => b = iw.stBid) (fun _ => False)) ∨
     (r.toInt ≠ 0 ∧
        (strmPtr = .null → LocalEffect m m' os os [] (fun _ => False) (fun _ => False) (fun _ => False)) ∧
        (∀ sb soff, strmPtr = .ptr sb soff →
          LocalEffect m m' os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
            (fun _ => False) (fun _ => False) (fun _ => False))))

private def inflateInitAnn : AnnStmt :=
  annotateCStmt {} inflateTU_fn_inflateInit_.body

private theorem inflateInitAnn_erase :
    inflateInitAnn.erase = inflateTU_fn_inflateInit_.body :=
  erase_annotateCStmt {} inflateTU_fn_inflateInit_.body

private noncomputable def inflateInitSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    (inflateInit2_CoreSpec h userExt).spec

theorem inflateInit_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (inflateInitSpecs h userExt)
      inflateTU_fn_inflateInit_ inflateInitAnn
      (InflateInitPre prog gEnv m0 os0) (InflateInitCorePost prog gEnv m0 os0) := by
  let fi2_f := inflateInit2_CoreSpec h userExt
  let fi2 := fi2_f.spec
  have hsym_i2 : fi2.sym = "inflateInit2_" := fi2_f.sym_eq
  have hctr_i2 : (inflateInitSpecs h userExt).toContracts "inflateInit2_" = some fi2.toCallContract := by
    dsimp only [inflateInitSpecs]; rw [SpecEnv.toContracts_apply, ← hsym_i2, Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, verPtr, streamSz, rfl, hver, hst⟩
  dsimp only [inflateTU_fn_inflateInit_, inflateInitAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk]
  unfold vcStmtListGen
  rw [vcStmtGen_returnStmt_some_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflateInit2_ ?_
  dsimp only [CTy.unqual]
  change match (inflateInitSpecs h userExt).toContracts "inflateInit2_" with | none => False | some spec => _
  rw [hctr_i2]; dsimp only [CallSpec.toCallContract]
  refine ⟨fi2_f.sym_eq.symm, fi2_f.retTy_eq.symm,
    congrArg (List.map CTy.unqual) fi2_f.paramTys_eq.symm, fi2_f.variadic_eq.symm, ?_⟩
  rw [(inflateInit2_CoreSpec h userExt).paramTys_eq, (inflateInit2_CoreSpec h userExt).variadic_eq,
    (inflateInit2_CoreSpec h userExt).pre_eq, (inflateInit2_CoreSpec h userExt).post_eq]
  vc_steps
  have hco_i2 : Sem.coerceCallArgs m (inflateTU_fn_inflateInit2_.params.map (·.ty)) inflateTU_fn_inflateInit2_.variadic
      [(strmPtr, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))),
       (.int .i32 15, .int .i32),
       (verPtr, .ptr (.const_ (.int .i8))),
       (.int .i32 streamSz, .int .i32)] =
      some [strmPtr, .int .i32 15, verPtr, .int .i32 streamSz] := by
    dsimp only [BV32, IntKind.bits] at streamSz
    rcases hst with rfl | ⟨_, _, rfl, _⟩ <;> rcases hver with rfl | ⟨_, _, _, rfl, _⟩ <;>
      (simp [inflateTU_fn_inflateInit2_, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt]; try decide)
  have hst_nu : strmPtr ≠ .undef := by rcases hst with rfl | ⟨_, _, rfl, _⟩ <;> nofun
  have hver_nu : verPtr ≠ .undef := by rcases hver with rfl | ⟨_, _, _, rfl, _⟩ <;> nofun
  simp only [hst_nu, hver_nu, ne_eq, not_false_eq_true, true_and]
  erw [hco_i2]; dsimp only
  refine ⟨⟨hlib, strmPtr, 15, streamSz, verPtr, rfl, hver, hst⟩, ?_⟩
  rintro rv m' os' ⟨⟨⟨hos', hlib', strm1, wb1, ss1, ver1, r, hargs1, rfl, hsp, hor⟩, strm2, mr, mb, alloced, hhd, heff, htouch, hall⟩, htot⟩
  subst os'
  injection hargs1 with ha1 ha234; injection ha234 with ha2 ha34; injection ha34 with ha3 ha4
  subst ha1; cases ha2; subst ha3; cases ha4
  simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
  vc_steps
  exact ⟨⟨⟨rfl, hlib', strmPtr, verPtr, streamSz, r, rfl, rfl, hsp,
      hor.imp
        (fun ⟨hr0, sb, so, iw, hsp0, hw0, hnm, hne, hm0n, hne_e, hiw, hacc, _, hsacc_pos,
            h4f, _, _, hhd0, hmsg0, hpor, hfp, hnhl⟩ =>
          ⟨hr0, sb, so, iw, hsp0, hw0, hnm, hne, hm0n, hne_e, hiw, hacc,
            hsacc_pos (by decide), h4f, hhd0, hmsg0, hpor, hfp, hnhl⟩)
        id⟩,
    strmPtr, mr, mb, alloced, rfl, heff, htouch, hall⟩,
    fun sp vp ss' r' ha1 hr1 => by
      injection ha1 with h1 h23; injection h23 with h2 h3; subst h1 h2; cases h3
      exact (htot strmPtr 15 streamSz verPtr r' rfl hr1).imp id
        (fun ⟨a, b, c⟩ => ⟨a, b, fun sb so hp => (c sb so hp).1⟩)⟩

private theorem inflateInitPre_stack_ext {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem} {os0 os : OSState}
    {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hpre : InflateInitPre prog gEnv m0 os0 m_clean os args) :
    InflateInitPre prog gEnv m0 os0 m os args := by
  rcases hpre with ⟨hlib, strm, ver, ss, rfl, hver, hst⟩
  refine ⟨hslot.libGlobalsOk hlib, strm, ver, ss, rfl,
    hver.imp id (fun ⟨vb, voff, len, hpt, hstr⟩ => ⟨vb, voff, len, hpt, hslot.strlenAt hstr⟩),
    hst.imp id fun ⟨sb, so, hpt, ⟨_, _, sblk, hp2, hsb, h1, h2, h3⟩, hm0_sb, hne_e, ⟨za, hza, hza_ok⟩, ⟨zf, hzf, hzf_ok⟩⟩ => by
      subst hpt; cases hp2
      have hsb_eq := hslot.blocks_eq_of_some hsb
      have hsb_ag : m.blocks sb = m_clean.blocks sb := hsb_eq.trans hsb.symm
      exact ⟨sb, so, rfl, ⟨sb, so, sblk, rfl, hsb_eq, h1, h2, h3⟩, hm0_sb, hne_e,
        ⟨za, (readField?_congr_block prog.tags hsb_ag).trans hza,
          hza_ok.imp id fun ⟨hfn, op, hop, hop_ok⟩ =>
            ⟨hfn, op, (readField?_congr_block prog.tags hsb_ag).trans hop, hop_ok⟩⟩,
        ⟨zf, (readField?_congr_block prog.tags hsb_ag).trans hzf, hzf_ok⟩⟩⟩

private theorem frozenInflateInitPost_stack_drop {prog : Prog} {gEnv : Env} {m0 m_clean m m_after : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m_after.blocks b = some blk)
    (hpre : InflateInitPre prog gEnv m0 os0 m_clean os args)
    (hpost : FrozenInflateInitPost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenInflateInitPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  rcases hpre with ⟨hlib_c, strm0, ver0, ss0, rfl, _, hst0⟩
  rcases hpost with ⟨⟨hos_a, hlib_a, strm1, ver1, ss1, r, hargs1, hret, hsp, hor⟩, strm2, mr, mb, alloced, hhd, heff, htouch, hall⟩
  subst os'
  injection hargs1 with ha1 ha23; injection ha23 with ha2 ha3
  subst ha1 ha2; cases ha3
  simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
  have heff_d := heff.post_drop hslot (fun _ _ h => False.elim h)
  have hsp_d : StackPostPreserved m_clean (dropBlks m_after bs) (fun b => PtrBlock strm0 = some b) :=
    LocalEffect.to_stackPostPreserved heff_d (fun b hb => by
      rcases hb with ht | hm; exact htouch b (Or.inl ht); exact htouch b (Or.inr hm))
  refine ⟨⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, strm0, ver0, ss0, r, rfl, hret, hsp_d, ?_⟩,
    strm0, mr, mb, alloced, rfl, heff_d, htouch, ?_⟩
  · rcases hor with ⟨hr0, sb, so, iw, rfl, hw0, hnm, hne, hm0n, hne_e, hiw_a, hacc_a, hsacc_a, h4f_a, hhd_a, hmsg_a,
        hpor_a, _, hnhl_a⟩ | ⟨hne0, hpor_a, _, hnhl_a⟩
    · rcases hst0 with hbad | ⟨sb', so', hpt, ⟨_, _, sblk0, hp2, hsb0, _⟩, _⟩
      · cases hbad
      injection hpt with h1 h2; subst h1 h2; cases hp2
      have hnot_sb := hslot.not_mem_of_some hsb0
      have hdsb := dropBlks_blocks_not_mem m_after bs hnot_sb
      have hnot_st : iw.stBid ∉ bs := fun hm => by
        obtain ⟨_, hst_m, _⟩ := hslot.is_stack iw.stBid hm; rw [hst_m] at hnm; simp at hnm
      have hdst := dropBlks_blocks_not_mem m_after bs hnot_st
      exact Or.inl ⟨hr0, sb, so, iw, rfl, hw0, (by rw [← hslot.agree iw.stBid hnot_st]; exact hnm), hne, hm0n, hne_e,
        hslot.drop_inflateStateInv hstk hnot_sb hiw_a,
        fun wrap hwr => InflateAccumulatorsInit.congr_block hdsb
          (hacc_a wrap ((readIntField?_congr_block prog.tags hdst).symm.trans hwr)),
        StreamAccumulatorsInit.congr_block hdsb hsacc_a,
        fun fld hm => (readField?_congr_block prog.tags hdsb).trans
          ((h4f_a fld hm).trans (readField?_congr_block prog.tags (hslot.agree sb hnot_sb))),
        (readField?_congr_block prog.tags hdst).trans hhd_a,
        (readField?_congr_block prog.tags hdsb).trans hmsg_a,
        hslot.drop_preservesOutsideRange hnot_sb hpor_a,
        LocalEffect.to_framePreserved heff_d
          (fun b _ hna => ⟨fun ht => hna (Or.inl (by have := htouch b (Or.inl ht); simp [PtrBlock] at this; exact this.symm)),
            fun hm => hna (Or.inl (by have := htouch b (Or.inr hm); simp [PtrBlock] at this; exact this.symm)), id⟩)
          (fun b _ hna ha => by
            obtain ⟨_, _, _, sb1, so1, iw1, hpt1, hiw1, hb1⟩ := hall b ha
            injection hpt1 with h1 h2; subst h1 h2
            have := hiw1.toPreReset.unique hiw_a.toPreReset; subst this
            exact hna (Or.inr hb1)),
        hslot.drop_noHeapLeak hnhl_a⟩
    · refine Or.inr ⟨hne0, fun sb so hpt => by
        subst hpt
        rcases hst0 with hbad | ⟨sb', so', hpt2, ⟨_, _, sblk0, hp2, hsb0, _⟩, _⟩
        · cases hbad
        injection hpt2 with h1 h2; subst h1 h2; cases hp2
        exact hslot.drop_preservesOutsideRange (hslot.not_mem_of_some hsb0) (hpor_a sb so rfl),
        LocalEffect.to_framePreserved heff_d
          (fun b _ hna => ⟨fun ht => hna (htouch b (Or.inl ht)), fun hm => hna (htouch b (Or.inr hm)), id⟩)
          (fun b _ _ ha => by
            obtain ⟨hnm, _, _, _, _, iw1, _, hiw1, rfl⟩ := hall b ha
            obtain ⟨st_b, hst_b, hstk_b, _⟩ := hiw1.1
            rcases hnhl_a iw1.stBid st_b hst_b hstk_b with his | hf
            · rw [Option.isNone_iff_eq_none.mp hnm] at his; cases his
            · exact False.elim hf),
        hslot.drop_noHeapLeak hnhl_a⟩
  · intro b ha
    obtain ⟨hnm, hm0n, hne_e, sb, so, iw, rfl, hiw_a, hb_eq⟩ := hall b ha
    rcases hst0 with hbad | ⟨sb', so', hpt, ⟨_, _, sblk0, hp2, hsb0, _⟩, _⟩
    · cases hbad
    injection hpt with h1 h2; subst h1 h2; cases hp2
    have hnot_b : b ∉ bs := fun hm => by
      obtain ⟨_, hb_m, _⟩ := hslot.is_stack b hm; rw [hb_m] at hnm; simp at hnm
    exact ⟨by rw [← hslot.agree b hnot_b]; exact hnm, hm0n, hne_e, sb, so, iw, rfl,
      hslot.drop_inflateStateInv hstk (hslot.not_mem_of_some hsb0) hiw_a, hb_eq⟩

noncomputable def inflateInit_CoreSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateInit_
      (InflateInitPre prog gEnv m0 os0) (InflateInitCorePost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (inflateInitSpecs h userExt)
    inflateTU_fn_inflateInit_ inflateInitAnn
    (InflateInitPre prog gEnv m0 os0) (InflateInitCorePost prog gEnv m0 os0)
    h.prog_fns_inflateInit_ inflateInitAnn_erase
    (fun p hp => by simp [inflateTU_fn_inflateInit_] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, strm0, ver0, ss0, rfl, _, hst0⟩ ⟨⟨_, strm1, mr, mb, alloced, hhd, heff, htouch, _⟩, _⟩
      simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
      refine ⟨mr, mb, alloced, (fun _ => False), heff, fun x hx => ⟨?_, ?_⟩⟩
      · intro ht; have hpb := htouch x (Or.inl ht)
        rcases hst0 with rfl | ⟨sb, so, rfl, ⟨_, _, sblk, hp, hsb, _⟩, _⟩
        · simp [PtrBlock] at hpb
        · cases hp; simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; exact hslot.not_mem_of_some hsb hx
      · intro hm; have hpb := htouch x (Or.inr hm)
        rcases hst0 with rfl | ⟨sb, so, rfl, ⟨_, _, sblk, hp, hsb, _⟩, _⟩
        · simp [PtrBlock] at hpb
        · cases hp; simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; exact hslot.not_mem_of_some hsb hx)
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks
        ⟨⟨⟨hos, hlib, strm, ver, ss, r, hargs, hret, hsp, hor⟩, strm1, mr, mb, alloced, hhd, heff, htouch, hall⟩, htot⟩
      subst hos
      refine ⟨⟨⟨rfl, LibGlobalsOk.congr_blocks hblks hlib, strm, ver, ss, r, hargs, hret,
        StackPostPreserved.congr_blocks_right hle hblks hsp,
        hor.imp
          (fun ⟨hr0, sb, so, iw, hsp0, hw0, hnm, hne, hm0n, hne_e, hiw, hacc, hsacc, h4f, hhd0, hmsg0, hpor, hfp, hnhl⟩ => by
            subst hsp0
            exact ⟨hr0, sb, so, iw, rfl, hw0, hnm, hne, hm0n, hne_e,
              InflateStateInv.congr_all_blocks hblks hiw,
              fun wrap hwr => InflateAccumulatorsInit.congr_block (hblks sb)
                (hacc wrap ((readIntField?_congr_block prog.tags (hblks iw.stBid)).symm.trans hwr)),
              StreamAccumulatorsInit.congr_block (hblks sb) hsacc,
              fun fld hm => (readField?_congr_block prog.tags (hblks sb)).trans (h4f fld hm),
              (readField?_congr_block prog.tags (hblks iw.stBid)).trans hhd0,
              (readField?_congr_block prog.tags (hblks sb)).trans hmsg0,
              PreservesOutsideRange.congr_blocks_right hblks hpor,
              FramePreserved.congr_blocks_right hblks hfp,
              NoHeapLeak.congr_blocks_right hblks hnhl⟩)
          (fun ⟨hne0, hpor, hfp, hnhl⟩ =>
            ⟨hne0, fun sb so hsp => PreservesOutsideRange.congr_blocks_right hblks (hpor sb so hsp),
              FramePreserved.congr_blocks_right hblks hfp,
              NoHeapLeak.congr_blocks_right hblks hnhl⟩)⟩,
        strm1, mr, mb, alloced, hhd, heff.post_ext hle hblks, htouch,
        fun b ha => by
          obtain ⟨c1, c2, c3, sb, so, iw, hsp0, hiw, hb_eq⟩ := hall b ha
          rw [hsp0] at hiw ⊢
          exact ⟨c1, c2, c3, sb, so, iw, rfl, InflateStateInv.congr_all_blocks hblks hiw, hb_eq⟩⟩,
        fun sp vp ss' r' ha1 hr1 =>
          (htot sp vp ss' r' ha1 hr1).imp
            (fun ⟨hr0, sb, so, iw, hsp0, ht1, ht2, hw0, hiw, heff0⟩ => by
              subst hsp0
              exact ⟨hr0, sb, so, iw, rfl,
                (readNatField?_congr_block prog.tags (hblks sb)).trans ht1,
                (readNatField?_congr_block prog.tags (hblks sb)).trans ht2,
                hw0, InflateStateInv.congr_all_blocks hblks hiw,
                heff0.post_ext hle hblks⟩)
            (fun ⟨hne0, hnull, hptr⟩ =>
              ⟨hne0, fun hn => (hnull hn).post_ext hle hblks,
                fun sb so hp => (hptr sb so hp).post_ext hle hblks⟩)⟩)
    (fun hslot hpre => inflateInitPre_stack_ext hslot hpre)
    (by
      rintro m_clean m m_after os os' args rv bs hslot hstk hpre ⟨hfroz, htot⟩
      have hfd := frozenInflateInitPost_stack_drop hslot hstk hpre hfroz
      rcases hpre with ⟨_, strm0, ver0, ss0, rfl, _, hst0⟩
      have hos_eq : os' = os := hfroz.1.1; subst hos_eq
      refine ⟨hfd, fun sp vp ss' r' ha1 hr1 => ?_⟩
      injection ha1 with h1 h23; injection h23 with h2 h3; subst h1 h2; cases h3
      exact (htot strm0 ver0 ss0 r' rfl hr1).imp
        (fun ⟨hr0, sb, so, iw, hsp0, ht1, ht2, hw0, hiw_a, heff0⟩ => by
          subst hsp0
          rcases hst0 with hbad | ⟨sb', so', hpt, ⟨_, _, sblk0, hp2, hsb0, _⟩, _⟩
          · cases hbad
          injection hpt with h1 h2; subst h1 h2; cases hp2
          have hnot_sb := hslot.not_mem_of_some hsb0
          have hdsb := dropBlks_blocks_not_mem m_after bs hnot_sb
          exact ⟨hr0, sb, so, iw, rfl,
            (readNatField?_congr_block prog.tags hdsb).trans ht1,
            (readNatField?_congr_block prog.tags hdsb).trans ht2,
            hw0, hslot.drop_inflateStateInv hstk hnot_sb hiw_a,
            heff0.post_drop hslot (fun _ _ h => False.elim h)⟩)
        (fun ⟨hne0, hnull, hptr⟩ =>
          ⟨hne0, fun hn => (hnull hn).post_drop hslot (fun _ _ h => False.elim h),
            fun sb so hp => (hptr sb so hp).post_drop hslot (fun _ _ h => False.elim h)⟩))
    (inflateInit_vcFn h userExt)

/-- Frozen export spec for `inflateInit_` matching `FrozenInflateExportSpecs.inflateInit_`! -/
noncomputable def inflateInit_frozenSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateInit_
      (InflateInitPre prog gEnv m0 os0) (FrozenInflateInitPost prog gEnv m0 os0) :=
  (inflateInit_CoreSpec h userExt).adapt
    (Pre2 := InflateInitPre prog gEnv m0 os0) (Post2 := FrozenInflateInitPost prog gEnv m0 os0)
    (fun _ _ _ hp => hp)
    (fun _ _ _ _ _ _ _ hpo => hpo.1)
    (fun hslot hpre => inflateInitPre_stack_ext hslot hpre)
    (fun hslot ⟨_, strm0, _, _, hargs0, _, hst0⟩ ⟨⟨_, _, strm, _, _, _, hargs, _, hsp, _⟩, _⟩ => by
      rw [hargs0] at hargs; injection hargs with h1 _; subst h1
      refine ⟨hsp.1, fun b hb blk hbm hk => (hsp.2 b blk hbm hk).1 ?_, fun b blk hbm hk => (hsp.2 b blk hbm hk).2⟩
      rcases hst0 with rfl | ⟨sb, so, rfl, ⟨_, _, sblk, hp, hsb, _⟩, _⟩
      · simp [PtrBlock]
      · cases hp; simp only [PtrBlock, Option.some.injEq]; intro heq; exact hslot.not_mem_of_some hsb (heq ▸ hb))
    (fun hslot hstk hpre hpost => frozenInflateInitPost_stack_drop hslot hstk hpre hpost)

/-- End-to-end public API safety (`ContractSafe`) for `Zlib.Inflate.inflateInit__contract`! -/
theorem inflateInit__safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Inflate.inflateInit__contract := by
  refine (inflateInit_CoreSpec h userExt).to_contractSafe_inv
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_inflateInit_ rfl
    (fun p hp => by simp [inflateTU_fn_inflateInit_] at hp; rcases hp with rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hInv hcp hawt => by
      obtain ⟨strm, ver, ss, rfl, _, _, ⟨ssBv, rfl⟩⟩ := argsWellTyped_3 hawt
      rcases hcp with ⟨hisr, hver⟩
      refine ⟨hInv.toLibGlobalsOk, strm, ver, ssBv, rfl, hver, hisr.imp id ?_⟩
      rintro ⟨htc, _, _, hza, hzf⟩
      rcases id htc with ⟨sb, so, _, rfl, _⟩
      obtain ⟨hm0_none, hne_err⟩ := zStream_cell_fresh_m0 h hInv htc
      exact ⟨sb, so, rfl, htc, hm0_none, hne_err, ⟨.null, hza, Or.inl rfl⟩, ⟨.null, hzf, Or.inl rfl⟩⟩)
    (fun v owned m os args ret m' os' hInv hcp hawt hpo => ?_)
  obtain ⟨strm, ver, ss, rfl, _, _, ⟨ssBv, rfl⟩⟩ := argsWellTyped_3 hawt
  rcases hpo with ⟨⟨⟨hos_eq, _, strm1, ver1, ss1, r, hargs1, rfl, _, hor⟩, _⟩, htot⟩
  subst os'
  injection hargs1 with ha1 ha23; injection ha23 with ha2 ha3
  subst ha1 ha2; cases ha3
  rcases htot strm ver ssBv r rfl rfl with
    ⟨hr0, sb, so, iw, rfl, htin, htout, hw0, hiw, heff0⟩ | ⟨hne0, hnull_eff, hptr_eff⟩
  · rcases hor with ⟨_, sb', so', iw', hpt, hw0', hnm, hne_sb, hm0n, hne_err, hiw', _, _, h4f, hhd_st, _, _, _, _⟩ | ⟨hbad, _⟩
    · injection hpt with h1 h2; subst h1 h2
      have hiw_eq : iw' = iw := hiw'.toPreReset.unique hiw.toPreReset; subst iw'
      have hr0_bv : r = 0 := BitVec.eq_of_toInt_eq (by dsimp only [IntKind.bits] at *; rw [hr0]; rfl)
      subst hr0_bv
      rcases hcp.1 with hbad | ⟨htc0, hdisj0, hsep_st, _, _⟩
      · cases hbad
      have hsb_not_own : ¬ owned sb := hdisj0 sb rfl
      have hso0 : 0 ≤ so.toInt := by
        rcases htc0 with ⟨_, _, _, hpt, _, _, hin, _⟩; cases hpt; exact (inBounds_iff.mp hin).1
      have hown_eq : ∀ b, b ∈ iw.ownedList ↔ b = iw.stBid := fun b => by simp [InflateWitness.ownedList, hw0]
      have heff_iw : LocalEffect m m' os os [(sb, so.toInt.toNat, so.toInt.toNat + 112)] (fun _ => False) (fun b => b ∈ iw.ownedList) (fun _ => False) := by
        simpa [hown_eq] using heff0
      have hiw_fresh : ∀ b ∈ iw.ownedList, (m.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧
          b ≠ os0.errnoBlk ∧ b ≠ sb := by
        intro b hb; rw [hown_eq] at hb; subst hb; exact ⟨hnm, hm0n, hne_err, hne_sb⟩
      have hsep112 : ∀ key k, (key, k) ∈ v.streams → SeparatedSlices (.ptr sb so) 112 (.ptr key.1 key.2) 112 := by
        intro key k hmem
        have hs := hsep_st (key, k) hmem
        have hsz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init h).sizeEq
        simpa only [hsz] using hs
      obtain ⟨owned', hown_iff, hownf, hInv'⟩ :=
        ZlibInv.add_inflate_stream hInv hsep112 htc0 hsb_not_own hiw hiw_fresh heff_iw
      have htc' : TypedCell prog.tags m' (.ptr sb so) (.structTy "z_stream_s") := by
        rcases htc0 with ⟨_, _, sblk0, hp, hsb0, hp0, hin0, hal0⟩; cases hp
        obtain ⟨sblk', hsb', hmeta, _⟩ := heff_iw.2.2.2.1 sb sblk0 hsb0 (Or.inl ⟨_, .head _, rfl⟩) id
        exact ⟨sb, so, sblk', rfl, hsb', hmeta.2.2.1.trans hp0,
          by simpa [Mem.inBounds, hmeta.1] using hin0, by simpa [Mem.isAligned, hmeta.2.2.2.2] using hal0⟩
      obtain ⟨stblk', hst', hstk', _⟩ := hiw.1
      have hwsize0 : readNatField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "wsize" = some 0 := by
        rcases hiw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, ws, _, _, _, _, _, _, _, hws, _, _, _, _, _, _, _, _, _, _, hwm⟩
        rw [hw0] at hwm; rw [hwm.2.1] at hws; exact hws
      have hsip : StreamInitPost prog.tags m m' (.ptr sb so) false :=
        ⟨htc', htin, htout, h4f, iw.stBid, stblk', hnm, hst', hstk', hiw.2.2.1, hhd_st, hwsize0⟩
      refine ⟨.int .i32 0, C99.Proof.castVal_int_self m' .i32 0,
        [(sb, so.toInt.toNat, so.toInt.toNat + 112)], (fun _ => False), (fun b => b ∈ iw.ownedList), (fun _ => False),
        owned', v.addStream (.ptr sb so) .inflate,
        LocalEffect.to_osLocalEffect heff_iw,
        (fun b _ htm => by
          rcases htm with ⟨rg, hrg, hrb⟩ | h | h
          · simp at hrg; subst hrg; subst hrb; exact Or.inr (Or.inr (Or.inl ⟨.ptr sb so, .head _, rfl⟩))
          · exact False.elim h
          · exact False.elim h),
        (fun b ha => (hown_iff b).mpr (Or.inr ha)), hownf,
        by simp only [Zlib.Inflate.inflateInit__contract, show (Int32.ofBitVec (0 : BV32) == 0) = true from rfl, ↓reduceIte]
           exact ⟨trivial, Or.inr hsip⟩,
        hInv',
        fun _ => ⟨fun rg hrg => by simp only [List.mem_singleton] at hrg; subst hrg; exact Or.inl ⟨sb, so, rfl, hso0, rfl, rfl, rfl⟩,
          (fun _ h => h.elim), (fun _ h => h.elim)⟩⟩
    · exact absurd hr0 hbad
  · have hr_ne0 : Int32.ofBitVec r ≠ 0 := fun h0 => hne0 (by
      have hbv0 : r = 0 := congrArg Int32.toBitVec h0
      dsimp only [IntKind.bits] at *; rw [hbv0]; rfl)
    have hr_beq : (Int32.ofBitVec r == 0) = false := beq_false_of_ne hr_ne0
    rcases hcp.1 with rfl | ⟨htc0, hdisj0, hsep_st, _, _⟩
    · have heff_n := hnull_eff rfl
      refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
        [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
        LocalEffect.to_osLocalEffect heff_n,
        (fun b _ htm => by rcases htm with h | h | h; exact False.elim (touchesBlock_nil b h); exact False.elim h; exact False.elim h),
        (fun _ h => False.elim h), (fun _ ho => Or.inl ho),
        by simp only [Zlib.Inflate.inflateInit__contract, hr_beq, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, Or.inl hr_ne0⟩,
        hInv.roExt (LocalEffect.to_roExt_empty heff_n),
        fun _ => ⟨(fun _ h => by cases h), (fun _ h => h.elim), (fun _ h => h.elim)⟩⟩
    · obtain ⟨sb, so, sblk0, rfl, hsb0, hp0, hin0, _⟩ := htc0
      have hso0 : 0 ≤ so.toInt := (inBounds_iff.mp hin0).1
      have heff_p : LocalEffect m m' os os [(sb, so.toInt.toNat, so.toInt.toNat + 112)] (fun _ => False) (fun _ => False) (fun _ => False) := by
        simpa using hptr_eff sb so rfl
      have hsb_ne_e := hInv.ne_errno_of_zstream ⟨sb, so, sblk0, rfl, hsb0, hp0, hin0, ‹_›⟩
      have hnd_v : StreamsDisjoint v := by rcases hInv with ⟨_, _, _, _, _, _, _, _, hnd, _⟩; exact hnd
      have hInv' : ZlibInv prog gEnv m0 os0 v owned m' os :=
        ZlibInv.mut_user_ranges (hmr_err := (errno_fp_single (mb := fun _ => False) hsb_ne_e id).1) hInv heff_p
          (fun rg hrg => by simp at hrg; subst hrg; exact ⟨sblk0, hsb0, hp0⟩)
          (fun b hb => by rcases hb with ⟨rg, hrg, hrb⟩; simp at hrg; subst hrg; subst hrb; exact hdisj0 sb rfl)
          (fun key k hbk => Or.inr (by
            have hsz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init h).sizeEq
            have hsep : SeparatedSlices (.ptr sb so) 112 (.ptr key.1 key.2) 112 := by
              simpa only [hsz] using hsep_st (key, k) hbk
            have hko0 : 0 ≤ key.2.toInt := hnd_v.2.1 (key, k) hbk
            obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp (hInv.stream_blk_some hbk)
            obtain ⟨blk', hblk', hmeta, hbytes⟩ := OSLocalEffect.block_bytes_eq_on_range
              (LocalEffect.to_osLocalEffect heff_p) hblk
              (lo := key.2.toInt.toNat) (hi := key.2.toInt.toNat + 112)
              (fun rg hrg hrb => by
                simp only [List.mem_singleton] at hrg; subst hrg; dsimp only at hrb ⊢
                simp only [SeparatedSlices, DisjointByteRanges] at hsep
                rcases hsep with h1 | h1 | h1 | h1 | h1
                · omega
                · omega
                · exact False.elim (h1 hrb)
                · exact Or.inl (by omega)
                · exact Or.inr (by omega))
              id id (hInv.stream_ne_errno hbk) (fun _ => rfl)
            exact readField?_zstream_protected_eq (zStreamLayoutOK_of_init h) hblk hblk' hmeta hko0 hbytes))
          (fun _ h => False.elim h)
      refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
        [(sb, so.toInt.toNat, so.toInt.toNat + 112)], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
        LocalEffect.to_osLocalEffect heff_p,
        (fun b _ htm => by
          rcases htm with ⟨rg, hrg, hrb⟩ | h | h
          · simp at hrg; subst hrg; subst hrb; exact Or.inr (Or.inr (Or.inl ⟨.ptr sb so, .head _, rfl⟩))
          · exact False.elim h
          · exact False.elim h),
        (fun _ h => False.elim h), (fun _ ho => Or.inl ho),
        by simp only [Zlib.Inflate.inflateInit__contract, hr_beq, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, Or.inl hr_ne0⟩,
        hInv',
        fun _ => ⟨fun rg hrg => by simp only [List.mem_singleton] at hrg; subst hrg; exact Or.inl ⟨sb, so, rfl, hso0, rfl, rfl, rfl⟩,
          (fun _ h => h.elim), (fun _ h => h.elim)⟩⟩


/-! ## 4. `FrozenInflateInternalSpecs` Bundle & All Non-`inflate()` Re-Exports -/

/-- Bundle `FrozenInflateInternalSpecs` (M2A internal helper specs for `InflateMain`). -/
noncomputable def frozenInflateInternalSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenInflateInternalSpecs prog gEnv m0 os0 userExt where
  inflateStateCheck := Zlib.Proof.InflateReset.inflateStateCheckSpec h userExt
  inflateResetKeep := Zlib.Proof.InflateReset.inflateResetKeepSpec h userExt
  inflateReset2 := Zlib.Proof.InflateInit.inflateReset2_frozenSpec h userExt
  updatewindow := Zlib.Proof.InflateDict.updatewindow_frozenSpec h userExt
  syncsearch := Zlib.Proof.InflateAux.syncsearch_frozenSpec h userExt

noncomputable abbrev frozenInflateCoreSpecs := @frozenInflateInternalSpecs

-- Export `FrozenCallSpec` re-exports (for `FrozenInflateExportSpecs`)
noncomputable abbrev inflateReset_exportSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :=
  Zlib.Proof.InflateInit.inflateReset_frozenSpec h userExt

noncomputable abbrev inflateInit2_exportSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :=
  inflateInit2_frozenSpec h userExt

noncomputable abbrev inflateInit_exportSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :=
  inflateInit_frozenSpec h userExt

noncomputable abbrev inflateEnd_exportSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :=
  inflateEnd_frozenSpec h userExt

-- Internal helper `FrozenCallSpec` re-exports:
export Zlib.Proof.InflateReset (inflateStateCheckSpec inflateResetKeepSpec)
export Zlib.Proof.InflateInit (inflateReset2_frozenSpec inflateReset_frozenSpec)
export Zlib.Proof.InflateDict (updatewindow_frozenSpec)
export Zlib.Proof.InflateAux (syncsearch_frozenSpec)

-- All 12 non-`inflate()` public `ContractSafe` theorems in `Zlib.Proof.InflateCore`:
-- (`inflateEnd_safe`, `inflateInit2__safe`, `inflateInit__safe` are defined above)
export Zlib.Proof.InflateReset (inflateReset_safe)
export Zlib.Proof.InflateInit (inflateReset2_safe)
export Zlib.Proof.InflateAux (inflateGetDictionary_safe)
export Zlib.Proof.InflateDict (inflateSetDictionary_safe inflateMark_safe)
export Zlib.Proof.InflateSyncCopy (inflateSync_safe inflatePrime_safe)
export Zlib.Proof.InflateCopy (inflateGetHeader_safe inflateCopy_safe)

end Zlib.Proof.InflateCore
