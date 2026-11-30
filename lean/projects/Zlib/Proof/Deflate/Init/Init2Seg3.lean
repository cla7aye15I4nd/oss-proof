import Zlib.Proof.Deflate.Init.Init2Seg2
import Zlib.Proof.Deflate.Init.Init2FP
import Zlib.Proof.Inflate.Copy

/-!
# `deflateInit2_` segment 3a (`Zlib.Proof.DeflateInit2Seg3`): the state `zcalloc`, its `NULL`
check and `zmemzero`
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

local macro "set_simp_r" : tactic => `(tactic|
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "cast_r" : tactic => `(tactic|
  first
  | rfl
  | (simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum,
      dend_ofInt_bmod]))

local macro "symheap_write_null1 " sh:ident " , " fld:term " , " fd:term : tactic => `(tactic| (
  try (unfold vcExprR; dsimp only)
  first
  | refine SymHeap1.vc_assign_eq_by_mem $sh
      (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? $fld = some $fd)).1
      rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
      (fun _ hp => by cases hp) (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]) (Or.inl rfl) ?_
  | refine SymHeap2.vc_assign_eq1_by_mem $sh
      (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? $fld = some $fd)).1
      rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
      (fun _ hp => by cases hp) (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]) (Or.inl rfl) ?_
  dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro _ $sh))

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



/-- Registers once `s` holds the state block. -/
def di2Regs3 (sb : BlockId) (soff : Int64) (lv me wb ml st ss : BitVec IntKind.i32.bits)
    (vb : BlockId) (voff : Int64) (wr : BitVec IntKind.i32.bits) (stBid : BlockId) : RegEnv :=
  [("wrap", Val.int IntKind.i32 wr, CTy.int IntKind.i32),
   ("s", Val.ptr stBid 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
   ("stream_size", Val.int IntKind.i32 ss, CTy.int IntKind.i32),
   ("version", Val.ptr vb voff, (CTy.int IntKind.i8).const_.ptr),
   ("strategy", Val.int IntKind.i32 st, CTy.int IntKind.i32),
   ("memLevel", Val.int IntKind.i32 ml, CTy.int IntKind.i32),
   ("windowBits", Val.int IntKind.i32 wb, CTy.int IntKind.i32),
   ("method", Val.int IntKind.i32 me, CTy.int IntKind.i32),
   ("level", Val.int IntKind.i32 lv, CTy.int IntKind.i32),
   ("strm", Val.ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)]

/-- Named hypothesis (segments 3b–6): the body after `zmemzero(s, sizeof(deflate_state))`. -/
def DI2Tail4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (m m2 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (lv me wb ml st ss : BitVec IntKind.i32.bits)
    (vb : BlockId) (voff : Int64) (vlen : Nat) (op1 : Val) (lv' wb' wr : BitVec IntKind.i32.bits)
    (stBid : BlockId) (stBlk : Block),
    LibGlobalsOk prog gEnv m0 os0 m os →
    m.strlenAt vb voff = some vlen →
    TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s") →
    (m0.blocks sb).isNone = true → sb ≠ os0.errnoBlk →
    (op1 = .null ∨ ∃ ob ooff, op1 = .ptr ob ooff) →
    StructAt prog.tags m2 sb soff zStreamSchema true (di2Vals2 (.fnPtr "zcfree") op1) →
    LocalEffect m m2 os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun _ => False) (fun b => b = stBid) (fun _ => False) →
    DI2FP prog.tags m m2 sb soff →
    (m.blocks stBid).isNone = true → (m0.blocks stBid).isNone = true → stBid ≠ os0.errnoBlk → stBid ≠ sb →
    m2.blocks stBid = some stBlk → stBlk.kind = .heap → stBlk.perm = .rw → 5968 ≤ stBlk.size →
    8 ≤ stBlk.align → stBlk.baseAddr.toNat % 8 = 0 → (∀ i < 5968, stBlk.bytes i = .byte 0) →
    1 ≤ ml.toInt → ml.toInt ≤ 9 → me.toInt = 8 → 9 ≤ wb'.toInt → wb'.toInt ≤ 15 →
    0 ≤ lv'.toInt → lv'.toInt ≤ 9 → 0 ≤ st.toInt → st.toInt ≤ 4 →
    wr.toInt = (if wb.toInt < 0 then 0 else if wb.toInt > 15 then 2 else 1) →
    vcStmtListGen true prog zlibPointerConfig
      (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts
      (prog.fnStatics "deflateInit2_" ++ prog.globalEnv) (.int .i32)
      (di2KB prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 me, .int .i32 wb,
        .int .i32 ml, .int .i32 st, .ptr vb voff, .int .i32 ss])
      { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid,
        stack := [], mem := m2, os := os }
      ((((di2Stmts.drop 5).drop 3).drop 4).drop 3)

theorem di2Tail3_of_tail4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (ht4 : DI2Tail4 h userExt) :
    DI2Tail3 h userExt := by
  intro m m1 os sb soff lv me wb ml st ss vb voff vlen op1 lv' wb' wr hlib hvstr htc hm0_sb hsb_ne hop1 sh1
    c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  have heff1 : LocalEffect m m1 os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun _ => False) (fun _ => False) (fun _ => False) := sh1.eff
  have hfld1 : ∀ fld, fld ∉ (["msg", "zalloc", "zfree", "opaque", "state"] : List String) →
      readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld = readField? prog.tags m (.ptr sb soff) "z_stream_s" fld :=
    fun fld hf => sh1.readField?_unchanged (zStreamSchemaComplete_of_init h) rfl (fun hm => hf (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl <;> simp))
  have hst1 : readField? prog.tags m1 (.ptr sb soff) "z_stream_s" "state" =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" :=
    sh1.readField?_unchanged (zStreamSchemaComplete_of_init h) rfl (by decide)
  have hok_d := internalStateLayoutOK_of_init h
  have hsz_ds : sizeofTy prog.tags (.typedef "deflate_state" (.structTy "internal_state")) = 5968 := by
    rw [← sizeofTy_unqual]; exact hok_d.sizeEq
  let fzca : CallSpec prog zlibPointerConfig (zlibExt userExt) := zcallocCallSpec h.base
  let fms : CallSpec prog zlibPointerConfig (zlibExt userExt) :=
    memsetSpec h.prog_fns_memset (zlibExt_memset_iff_dw userExt)
  have hsym_r : (deflateResetSpec h userExt).spec.sym = "deflateReset" := (deflateResetSpec h userExt).sym_eq
  have hsym_e : (deflateEndPartialSpec h userExt).spec.sym = "deflateEnd" := (deflateEndPartialSpec h userExt).sym_eq
  have hctr_ms : (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts "memset" =
      some fms.toCallContract := by
    dsimp only [deflateInit2Specs]
    rw [SpecEnv.toContracts_apply,
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_r]; decide),
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_e]; decide),
      ← (show fms.sym = "memset" from rfl), Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_zca : (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts "zcalloc" =
      some fzca.toCallContract := by
    dsimp only [deflateInit2Specs]
    rw [SpecEnv.toContracts_apply,
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_r]; decide),
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_e]; decide),
      Zlib.Proof.SpecEnv.insert_ne _ _ (by show "zcalloc" ≠ fms.sym; rw [show fms.sym = "memset" from rfl]; decide),
      Zlib.Proof.SpecEnv.insert_ne _ _ (by show "zcalloc" ≠ "zcfree"; decide),
      ← (show fzca.sym = "zcalloc" from rfl), Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [(List.take_append_drop 3 (((di2Stmts.drop 5).drop 3).drop 4)).symm]
  refine vcStmtListGen_append (J := fun s' => ∃ stBid stBlk m2,
      StructAt prog.tags m2 sb soff zStreamSchema true (di2Vals2 (.fnPtr "zcfree") op1) ∧
      LocalEffect m m2 os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
        (fun _ => False) (fun b => b = stBid) (fun _ => False) ∧ DI2FP prog.tags m m2 sb soff ∧
      (m.blocks stBid).isNone = true ∧ (m0.blocks stBid).isNone = true ∧ stBid ≠ os0.errnoBlk ∧ stBid ≠ sb ∧
      m2.blocks stBid = some stBlk ∧ stBlk.kind = .heap ∧ stBlk.perm = .rw ∧ 5968 ≤ stBlk.size ∧
      8 ≤ stBlk.align ∧ stBlk.baseAddr.toNat % 8 = 0 ∧ (∀ i < 5968, stBlk.bytes i = .byte 0) ∧
      s' = { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid,
             stack := [], mem := m2, os := os })
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  rotate_left
  · rintro s' ⟨stBid, stBlk, m2, hsa, heff, hfq, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, rfl⟩
    exact ht4 m m2 os sb soff lv me wb ml st ss vb voff vlen op1 lv' wb' wr stBid stBlk hlib hvstr htc hm0_sb
      hsb_ne hop1 hsa heff hfq d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  dsimp only [di2Stmts, deflateInit2Ann, deflateTU_fn_deflateInit2_, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.take, List.drop]
  obtain ⟨b_mv, blk_mv, hstat, _⟩ := h.deflateInit2_statics_prop
  rw [hstat, h.globalEnv_eq]
  simp only [di2Regs2]
  -- `s = (deflate_state *)ZALLOC(strm, 1, sizeof(deflate_state));`
  vc_step
  dsimp only [vcDiscardAssignVarCont, Sem.assignOpToBin?]
  rw [vcExprR_cast_mk, vcExprR_call_mk]
  unfold vcExprR; unfold vcExprR; unfold vcExprR
  rw [vcExprR_arrow_paren]; symheap_read
  dsimp only [CTy.decay, CTy.unqual]
  change match (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts "zcalloc" with
    | none => False | some spec => _
  rw [hctr_zca]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs; rw [vcExprR_arrow_paren]; symheap_read
  vc_steps; rw [hsz_ds]
  have hco_zca : Sem.coerceCallArgs m1 fzca.paramTys fzca.variadic
      [(op1, .ptr .void), (.int .i32 (BitVec.ofInt IntKind.i32.bits 1), .int .i32), (.int .u64 5968, .int .u64)] =
      some [op1, .int .u32 1, .int .u32 5968] := by
    have hp : fzca.paramTys = [.typedef "voidpf" (.ptr .void), .int .u32, .int .u32] := rfl
    have hv : fzca.variadic = false := rfl
    rw [hp, hv]
    rcases hop1 with rfl | ⟨ob, ooff, rfl⟩ <;>
      (simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed,
        IntKind.bits]; try decide)
  erw [hco_zca]; dsimp only
  refine ⟨⟨op1, 1, 5968, rfl, hop1⟩, ?_⟩
  rintro rv_ca m_ca os_ca ⟨hos_ca, hca_post⟩; subst os_ca
  rcases hca_post with ⟨rfl, hro_ca, hblks_ca⟩ |
    ⟨stBid, stBlk, rfl, hst_none, hst_ge, hnext_ca, hst_some, hst_k, hst_p, hst_sz, hst_al, hst_ba16, _, _, hoth_ca⟩
  · vc_steps
    refine ⟨Or.inl rfl, fun _ => ⟨⟨by decide, by decide⟩,
      di2_fail_of_le hlib htc (heff1.step_roExt_gen hro_ca) (by decide)
        (fun fld hf => (readField?_congr_block prog.tags (by
            obtain ⟨b1, hb1⟩ := sh1.sAt.blk_some; exact hro_ca.2.1 sb (mem_lt_nextBlock hb1))).trans (hfld1 fld hf))
        (Or.inl ((readField?_congr_block prog.tags (by
            obtain ⟨b1, hb1⟩ := sh1.sAt.blk_some; exact hro_ca.2.1 sb (mem_lt_nextBlock hb1))).trans hst1))⟩,
      fun hc => False.elim (hc (by simp [IntKind.bits]))⟩
  · vc_steps
    refine ⟨Or.inr ⟨stBid, 0, rfl⟩, fun hc => False.elim (hc rfl), fun _ => ?_⟩
    have hst_sz5968 : 5968 ≤ stBlk.size := by rw [hst_sz]; decide
    have hst_al8 : 8 ≤ stBlk.align := by omega
    have hst_none_m : m.blocks stBid = none := m.fresh stBid (Nat.le_trans heff1.1 hst_ge)
    obtain ⟨hst_none_m0_b, hst_ne_err⟩ := Zlib.Proof.InflateCopy.m0_fresh_of_m_none_copy hlib hst_none_m
    have hst_ne_sb : stBid ≠ sb := by
      intro heq; subst heq; rcases htc with ⟨_, _, sblk, hp, hsb, _⟩; cases hp
      rw [hsb] at hst_none_m; cases hst_none_m
    try simp only [List.lookup, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true, ↓reduceIte]
    try rw [h.base.gEnv_lookup_none "memset" (by decide)]
    try rw [(show Sem.enumConst? prog.tags "memset" = none by
      rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide))]
    try rw [h.prog_fnProtos_memset]
    try dsimp only
    try dsimp only [CTy.unqual]
    try change match (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts "memset" with
      | none => False | some spec => _
    rw [hctr_ms]; dsimp only [CallSpec.toCallContract]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    (try vc_steps); (try rw [hsz_ds])
    have hco_ms : Sem.coerceCallArgs m_ca fms.paramTys fms.variadic
        [(.ptr stBid 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr), (.int .i32 0, .int .i32),
          (.int .u64 5968, .int .u64)] =
        some [.ptr stBid 0, .int .i32 0, .int .u64 5968] := by
      have hp : fms.paramTys = [.ptr .void, .int .i32, .int .u64] := rfl
      have hv : fms.variadic = false := rfl
      rw [hp, hv]; simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
        IntKind.signed, IntKind.bits]; try decide
    erw [hco_ms]; dsimp only
    have hms_pre : MemsetPre m_ca os [.ptr stBid 0, .int .i32 0, .int .u64 5968] := by
      refine ⟨stBid, 0, 0, 5968, rfl, validWritableRange_iff.mpr ⟨stBlk, hst_some, hst_p, ?_⟩⟩
      have h1 : (0 : Int64).toInt = 0 := by decide
      have h2 : (0 : Int64).toInt.toNat + (5968 : BitVec 64).toNat = 5968 := by decide
      rw [inBounds_iff, h2, h1]; exact ⟨by omega, hst_sz5968⟩
    refine ⟨hms_pre, ?_⟩
    rintro rv_ms m_ms os_ms ⟨bd_ms, od_ms, c_ms, n_ms, hargs_ms, _, hos_ms, hnext_ms, hoth_ms, hwr_ms⟩
    subst os_ms
    injection hargs_ms with ha1 ha23; injection ha1 with hbd hod; subst hbd hod
    injection ha23 with ha2 ha3; injection ha2 with _ hc; subst hc
    injection ha3 with ha3'; injection ha3' with _ hn; subst hn
    obtain ⟨stBlk_z, hst_z, hwa_z⟩ := hwr_ms stBlk hst_some
    have hst_z_zero : ∀ i < 5968, stBlk_z.bytes i = .byte 0 := by
      intro i hi
      have hw := hwa_z.written i (by rw [List.length_replicate]; exact Nat.lt_of_lt_of_eq hi rfl)
      have h0 : (0 : Int64).toInt.toNat = 0 := by decide
      rw [h0, Nat.zero_add] at hw; rw [hw, List.getElem_replicate]; rfl
    have heff_ca : LocalEffect m1 m_ca os os [] (fun _ => False) (fun b => b = stBid) (fun _ => False) :=
      ⟨by rw [hnext_ca]; exact Nat.le_succ_of_le hst_ge, rfl,
        fun b _ _ _ _ => hoth_ca b (by intro heq; subst heq; simp [hst_none] at *),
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
      have h1 := heff1.trans heff_ca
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
    have hsb_ms_eq : m_ms.blocks sb = m1.blocks sb :=
      (hoth_ms sb hst_ne_sb.symm).trans (hoth_ca sb hst_ne_sb.symm)
    vc_steps
    exact ⟨stBid, stBlk_z, m_ms, sh1.sAt.congr_blocks hsb_ms_eq, heff_m_ms,
      (DI2FP.of_sh1 sh1 (zStreamSchemaComplete_of_init h) (by decide)).trans (DI2FP.of_block hsb_ms_eq), by simp [hst_none_m], hst_none_m0_b,
      hst_ne_err, hst_ne_sb, hst_z, hwa_z.meta.2.2.2.1.trans hst_k, hwa_z.meta.2.2.1.trans hst_p,
      hwa_z.meta.1 ▸ hst_sz5968, hwa_z.meta.2.1 ▸ hst_al8, by rw [hwa_z.meta.2.2.2.2]; omega, hst_z_zero, rfl⟩

end Zlib.Proof
