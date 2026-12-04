import Zlib.Code.«inflate.c»
import Zlib.Proof.Core.SymHeapBridge

/-!
# Safety & Bounded-Termination Proofs for `inflateStateCheck`, `inflateResetKeep`, `inflateReset`
(`Zlib.Proof.InflateReset`)
-/

namespace Zlib.Proof.InflateReset

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inflate Zlib.Proof

set_option maxRecDepth 200000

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
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val, contPost_normal_mk]
  refine ⟨by decide, by decide, rfl, ?_⟩))

local macro "vc_schema_read_strm " hok:term " , " fld:term " , " hrf:term : tactic => `(tactic|
  refine vcExprR_arrow_readField?_schema $hok
    (pty := .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))
    (sty := .typedef "z_stream" (.structTy "z_stream_s"))
    (fd := (zStreamSchema.field? $fld).getD ⟨"", 0, .void, 0, 0⟩)
    rfl (by decide) (by decide) rfl rfl rfl (by zlib_schema_field_tac) (by decide) $hrf ?_)

local macro "vc_schema_read_state " hok:term " , " fd:term " , " hrf:term : tactic => `(tactic|
  refine vcExprR_arrow_readField?_schema $hok
    (pty := .ptr (.structTy "inflate_state"))
    (sty := .structTy "inflate_state")
    (fd := $fd)
    rfl (by decide) (by decide) rfl rfl rfl (by zlib_schema_field_tac) (by decide) $hrf ?_)

local macro "symheap_write_null1 " sh:ident " , " fld:term " , " fd:term : tactic => `(tactic| (
  refine SymHeap2.vc_assign_eq1_by_mem $sh
    (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? $fld = some $fd)).1
    rfl rfl (by decide) (fun _ hp => by cases hp) rfl (Or.inl rfl) ?_
  dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro m_null $sh))

local macro "symheap_write_null2 " sh:ident " , " fld:term " , " fd:term : tactic => `(tactic| (
  refine SymHeap2.vc_assign_eq2_by_mem $sh
    (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? $fld = some $fd)).1
    rfl (by simp only [bv_toInt_zero, Int.zero_add]) (by decide)
    (fun _ hp => by cases hp) rfl (Or.inl rfl) ?_
  dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro m_cur $sh))

/-! ## 1. Pre-Reset Invariant (`InflateStatePreResetInv`)

In `inflateReset`, `state->wbits` is updated to `state->reqbits` (which may be `0` when
`reqwrap ≠ 0`) before tail-calling `inflateResetKeep(strm)`, which resets `state->mode = HEAD`
(`16180`), `lencode = distcode = next = state->codes`, `sane = 1`, `back = -1`, `bits = 0`,
and `head = Z_NULL`. Factoring `InflateStatePreResetInv` lets `inflateStateCheck` and
`inflateResetKeep` accept pre-reset states and establish full `InflateStateInv` at exit. -/

def InflateStatePreResetInv (tags : TypeEnv) (_gEnv : Env) (m : Mem)
    (strmPtr : Val) (iw : InflateWitness) : Prop :=
  HeapRwBlock m iw.stBid 8328 8 ∧
  (∀ wb, iw.win? = some wb → wb ≠ iw.stBid) ∧
  readField? tags m strmPtr "z_stream_s" "state" = some (.ptr iw.stBid 0) ∧
  readField? tags m strmPtr "z_stream_s" "zalloc" = some (.fnPtr "zcalloc") ∧
  readField? tags m strmPtr "z_stream_s" "zfree" = some (.fnPtr "zcfree") ∧
  (∃ op, readField? tags m strmPtr "z_stream_s" "opaque" = some op ∧
    (op = .null ∨ ∃ ob ooff, op = .ptr ob ooff)) ∧
  let st : Val := .ptr iw.stBid 0
  readField? tags m st "inflate_state" "strm" = some strmPtr ∧
  (∃ mode, readNatField? tags m st "inflate_state" "mode" = some mode ∧
    16180 ≤ mode ∧ mode ≤ 16211) ∧
  (∃ wrap, readIntField? tags m st "inflate_state" "wrap" = some wrap ∧
    0 ≤ wrap ∧ wrap ≤ 7 ∧ wrap ≠ 4) ∧
  (∃ reqwrap, readIntField? tags m st "inflate_state" "reqwrap" = some reqwrap ∧
    0 ≤ reqwrap ∧ reqwrap ≤ 7 ∧ reqwrap ≠ 4) ∧
  (∃ check, readNatField? tags m st "inflate_state" "check" = some check) ∧
  (∃ reqbits wbits wsize whave wnext wrap reqwrap,
    readNatField? tags m st "inflate_state" "reqbits" = some reqbits ∧
    readNatField? tags m st "inflate_state" "wbits" = some wbits ∧
    readNatField? tags m st "inflate_state" "wsize" = some wsize ∧
    readNatField? tags m st "inflate_state" "whave" = some whave ∧
    readNatField? tags m st "inflate_state" "wnext" = some wnext ∧
    readIntField? tags m st "inflate_state" "wrap" = some wrap ∧
    readIntField? tags m st "inflate_state" "reqwrap" = some reqwrap ∧
    (reqbits = 0 ∨ (8 ≤ reqbits ∧ reqbits ≤ 15)) ∧
    (wbits = 0 ∨ (8 ≤ wbits ∧ wbits ≤ 15)) ∧
    (reqwrap = 0 → 8 ≤ reqbits) ∧
    (wrap = 0 → 8 ≤ wbits) ∧
    match iw.win? with
    | none =>
      readField? tags m st "inflate_state" "window" = some .null ∧
      wsize = 0 ∧ whave = 0 ∧ wnext = 0
    | some wb =>
      8 ≤ wbits ∧ wbits ≤ 15 ∧
      readField? tags m st "inflate_state" "window" = some (.ptr wb 0) ∧
      ∃ wblk, m.blocks wb = some wblk ∧ wblk.kind = .heap ∧ wblk.perm = .rw ∧
        2 ^ wbits ≤ wblk.size ∧ 1 ≤ wblk.align ∧
        ((wsize = 0 ∧ whave = 0 ∧ wnext = 0) ∨
         (wsize = 2 ^ wbits ∧ whave ≤ wsize ∧ wnext < wsize ∧
           (whave < wsize → wnext = whave) ∧
           ∀ j < whave, ∃ u : UInt8, wblk.bytes j = .byte u))) ∧
  (∃ length_ offset_ extra lenbits distbits ncode nlen ndist have_ was,
    readNatField? tags m st "inflate_state" "length" = some length_ ∧
    readNatField? tags m st "inflate_state" "offset" = some offset_ ∧
    readNatField? tags m st "inflate_state" "extra" = some extra ∧
    readNatField? tags m st "inflate_state" "lenbits" = some lenbits ∧
    readNatField? tags m st "inflate_state" "distbits" = some distbits ∧
    readNatField? tags m st "inflate_state" "ncode" = some ncode ∧
    readNatField? tags m st "inflate_state" "nlen" = some nlen ∧
    readNatField? tags m st "inflate_state" "ndist" = some ndist ∧
    readNatField? tags m st "inflate_state" "have" = some have_ ∧
    readNatField? tags m st "inflate_state" "was" = some was)

theorem _root_.Zlib.Proof.InflateStateInv.toPreReset {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {strmPtr : Val} {iw : InflateWitness}
    (h : InflateStateInv tags gEnv m strmPtr iw) :
    InflateStatePreResetInv tags gEnv m strmPtr iw := by
  rcases h with ⟨hh, hdisj, hst, hza, hzf, hop, hstrm, hmode, _, hwrap, hreqw,
    _, _, _, hck, _, _, hwin, hsc, _, _, _⟩
  rcases hwin with ⟨rb, wb, ws, wh, wn, wr, rwr, _,
    hrb, hwb, hws, hwh, hwn, hwr, hrwr, _, hrb_b, hwb_b, hrw_b, hw_b, _, hmatch⟩
  rcases hsc with ⟨_, _, le, off, ex, lb, db, nc, nl, nd, hv, _, _, was,
    _, _, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, _, _, _, _, h14⟩
  exact ⟨hh, hdisj, hst, hza, hzf, hop, hstrm, hmode.imp (fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩), hwrap, hreqw, hck,
    ⟨rb, wb, ws, wh, wn, wr, rwr, hrb, hwb, hws, hwh, hwn, hwr, hrwr,
      hrb_b, hwb_b, hrw_b, hw_b, hmatch⟩,
    ⟨le, off, ex, lb, db, nc, nl, nd, hv, was, h3, h4, h5, h6, h7, h8, h9, h10, h11, h14⟩⟩

theorem InflateStatePreResetInv.unique {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {strmPtr : Val} {iw1 iw2 : InflateWitness}
    (h1 : InflateStatePreResetInv tags gEnv m strmPtr iw1)
    (h2 : InflateStatePreResetInv tags gEnv m strmPtr iw2) :
    iw1 = iw2 := by
  have hst : some (Val.ptr iw1.stBid 0) = some (Val.ptr iw2.stBid 0) := h1.2.2.1.symm.trans h2.2.2.1
  injection hst with hp; injection hp with hbid _
  have hwin : iw1.win? = iw2.win? := by
    rcases h1 with ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm1⟩, _⟩
    rcases h2 with ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm2⟩, _⟩
    rw [hbid] at hm1
    cases hw1 : iw1.win? with
    | none =>
      cases hw2 : iw2.win? with
      | none => rfl
      | some _ => simp only [hw1] at hm1; simp only [hw2] at hm2; cases hm1.1.symm.trans hm2.2.2.1
    | some _ =>
      cases hw2 : iw2.win? with
      | none => simp only [hw1] at hm1; simp only [hw2] at hm2; cases hm1.2.2.1.symm.trans hm2.1
      | some _ =>
        simp only [hw1] at hm1; simp only [hw2] at hm2
        have heq := hm1.2.2.1.symm.trans hm2.2.2.1
        injection heq with hp2; injection hp2 with hweq _; rw [hweq]
  cases iw1; cases iw2; dsimp only at hbid hwin; subst hbid hwin; rfl

theorem InflateStatePreResetInv.congr_blocks {tags : TypeEnv} {gEnv : Env}
    {m1 m2 : Mem} {sb : BlockId} {soff : Int64} {iw : InflateWitness}
    (hsb : m2.blocks sb = m1.blocks sb)
    (hpres : ∀ b ∈ iw.ownedList, m2.blocks b = m1.blocks b)
    (h : InflateStatePreResetInv tags gEnv m1 (.ptr sb soff) iw) :
    InflateStatePreResetInv tags gEnv m2 (.ptr sb soff) iw := by
  have hst : m2.blocks iw.stBid = m1.blocks iw.stBid :=
    hpres iw.stBid (by simp [InflateWitness.ownedList])
  rcases h with ⟨hh, hdisj, hs1, hs2, hs3, hop, hstrm, hmode, hwrap, hreqw, hck, hwin, hsc⟩
  refine ⟨hh.congr_blocks hst, hdisj,
    (readField?_congr_block tags hsb).trans hs1,
    (readField?_congr_block tags hsb).trans hs2,
    (readField?_congr_block tags hsb).trans hs3,
    by simpa [readField?_congr_block tags hsb] using hop,
    (readField?_congr_block tags hst).trans hstrm,
    by simpa [readNatField?_congr_block tags hst] using hmode,
    by simpa [readIntField?_congr_block tags hst] using hwrap,
    by simpa [readIntField?_congr_block tags hst] using hreqw,
    by simpa [readNatField?_congr_block tags hst] using hck,
    ?_, ?_⟩
  · rcases hwin with ⟨rb, wb, ws, wh, wn, wr, rwr,
      hrb, hwb, hws, hwh, hwn, hwr, hrwr, c1, c2, c3, c4, hmatch⟩
    refine ⟨rb, wb, ws, wh, wn, wr, rwr,
      (readNatField?_congr_block tags hst).trans hrb,
      (readNatField?_congr_block tags hst).trans hwb,
      (readNatField?_congr_block tags hst).trans hws,
      (readNatField?_congr_block tags hst).trans hwh,
      (readNatField?_congr_block tags hst).trans hwn,
      (readIntField?_congr_block tags hst).trans hwr,
      (readIntField?_congr_block tags hst).trans hrwr,
      c1, c2, c3, c4, ?_⟩
    cases hw_eq : iw.win? with
    | none =>
      rw [hw_eq] at hmatch
      simpa [hw_eq, readField?_congr_block tags hst] using hmatch
    | some winb =>
      rw [hw_eq] at hmatch
      have hwin_blk : m2.blocks winb = m1.blocks winb :=
        hpres winb (by simp [InflateWitness.ownedList, hw_eq])
      rcases hmatch with ⟨b1, b2, hwf, wblk, hmb, rest⟩
      exact ⟨b1, b2, (readField?_congr_block tags hst).trans hwf, wblk, hwin_blk ▸ hmb, rest⟩
  · rcases hsc with ⟨le, off, ex, lb, db, nc, nl, nd, hv, was, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩
    refine ⟨le, off, ex, lb, db, nc, nl, nd, hv, was, ?_⟩
    simp only [readNatField?_congr_block tags hst]
    exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩

theorem InflateStatePreResetInv.owned_heap {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {strmPtr : Val} {iw : InflateWitness} (h : InflateStatePreResetInv tags gEnv m strmPtr iw) :
    ∀ x ∈ iw.ownedList, ∃ blk, m.blocks x = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw := by
  rcases h with ⟨⟨stblk, hst, hstk, hstp, _⟩, _, _, _, _, _, _, _, _, _, _, hwin, _⟩
  intro x hx
  simp only [InflateWitness.ownedList, List.mem_cons] at hx
  rcases hx with rfl | hwm
  · exact ⟨stblk, hst, hstk, hstp⟩
  · cases hw' : iw.win? with
    | none => simp [hw'] at hwm
    | some wb =>
      rw [hw'] at hwm
      simp only [Option.toList_some, List.mem_singleton] at hwm
      subst hwm
      rcases hwin with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmatch⟩
      rw [hw'] at hmatch
      rcases hmatch with ⟨_, _, _, wblk, hmwb, hwk, hwp, _⟩
      exact ⟨wblk, hmwb, hwk, hwp⟩

theorem InflateStatePreResetInv.to_structAt_empty {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {strmPtr : Val} {iw : InflateWitness}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hinv : InflateStatePreResetInv prog.tags gEnv m strmPtr iw) :
    StructAt prog.tags m iw.stBid 0 inflateStateSchema true FieldVals.empty := by
  have hok := inflateStateLayoutOK_of_init h
  have hrf_strm : readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "strm" = some strmPtr :=
    hinv.2.2.2.2.2.2.1
  unfold readField? at hrf_strm
  rw [h.prog_tags_eq, fieldLayout_inflate_state_strm, ← h.prog_tags_eq] at hrf_strm
  simp only [Int.ofNat_zero, bind, Option.bind] at hrf_strm
  have hrd_ptr : Sem.readVal prog.tags m iw.stBid 0
      (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))) = some strmPtr := by
    simpa [Sem.readVal, CTy.unqual] using hrf_strm
  exact HeapRwBlock.to_structAt_of_aligned hok hinv.1
    (fun blk hb => isAligned_8_of_readVal_ptr hb hrd_ptr)

/-! ## 2. `inflateStateCheck` (`vcFn` + `FrozenCallSpec`) -/

def InflateStateCheckCorePre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr, args = [strmPtr] ∧
    (strmPtr = .null ∨ ∃ iw, InflateStatePreResetInv prog.tags gEnv m strmPtr iw)

def InflateStateCheckCoreRet (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (ret : Val) : Prop :=
  ∃ strmPtr, args = [strmPtr] ∧
    ((strmPtr = .null ∧ ret = .int .i32 1) ∨
     ((∃ iw, InflateStatePreResetInv prog.tags gEnv m strmPtr iw) ∧ ret = .int .i32 0))

private def inflateStateCheckAnn : AnnStmt :=
  annotateCStmt {} inflateTU_fn_inflateStateCheck.body

private theorem inflateStateCheckAnn_erase :
    inflateStateCheckAnn.erase = inflateTU_fn_inflateStateCheck.body :=
  erase_annotateCStmt {} inflateTU_fn_inflateStateCheck.body

theorem inflateStateCheck_core_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      inflateTU_fn_inflateStateCheck inflateStateCheckAnn
      (InflateStateCheckCorePre prog gEnv m0 os0)
      (fun m os args rv m' os' =>
        MemBlocksUnchanged m m' ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
          InflateStateCheckCoreRet prog gEnv m args rv) := by
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, rfl, hst_or⟩
  have hok_s := zStreamLayoutOK_of_init h
  have hok_i := inflateStateLayoutOK_of_init h
  dsimp only [inflateTU_fn_inflateStateCheck, inflateStateCheckAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  vc_decl_state
  rcases hst_or with rfl | ⟨iw, hiw⟩
  · -- `strm == Z_NULL` -> short-circuits `||` and returns `1`
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
    refine vcExprR_logOr_true (vcExprR_logOr_true ?_)
    vc_steps
    exact ⟨(1 : BitVec 32) ≠ 0, rfl, by decide, (1 : BitVec 32) ≠ 0, rfl, by decide,
      fun _ => ⟨MemUnchanged.refl m, hlib, .null, rfl, Or.inl ⟨rfl, rfl⟩⟩,
      fun hc => False.elim (hc (by decide))⟩
  · -- Live `InflateStatePreResetInv` -> both `if` checks are false, returns `0`
    have hst_f := hiw.2.2.1
    cases strmPtr with
    | f32 _ | f64 _ | undef | «void» | «int» _ _ | null | fnPtr _ | vaList _ => simp [readField?] at hst_f
    | ptr sb soff =>
      obtain ⟨mode, hmode_f, hmode_lo, hmode_hi⟩ := hiw.2.2.2.2.2.2.2.1
      obtain ⟨hmode_lt32, hmode_rv⟩ := readVal_u32_of_readNatField?_schema hok_i rfl
        (by zlib_schema_field_tac) rfl hmode_f
      have hmode_rf : readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "mode" =
          some (.int .u32 (BitVec.ofNat IntKind.u32.bits mode)) := by
        unfold readField?
        rw [h.prog_tags_eq, fieldLayout_inflate_state_mode, ← h.prog_tags_eq]
        exact hmode_rv
      rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
      refine vcExprR_logOr_false (vcExprR_logOr_false ?_ ?_) ?_
      · vc_steps; exact ⟨(0 : BitVec 32) ≠ 0, rfl, fun hc => hc rfl⟩
      · rw [vcExprR_binary_mk]
        vc_schema_read_strm hok_s , "zalloc" , hiw.2.2.2.1
        vc_steps
        exact ⟨fun hc => False.elim (hc rfl), fun _ => ⟨(0 : BitVec 32) ≠ 0, rfl, fun hc => hc rfl⟩⟩
      · rw [vcExprR_binary_mk]
        vc_schema_read_strm hok_s , "zfree" , hiw.2.2.2.2.1
        vc_steps
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩⟩
        vc_schema_read_strm hok_s , "state" , hst_f
        dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
          vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, beq_self_eq_true, ↓reduceIte,
          Sem.assignOpToBin?, vcBindVal]
        refine ⟨by decide, rfl, Or.inr ⟨iw.stBid, 0, rfl⟩, ?_⟩
        rintro _ rfl
        rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
        refine vcExprR_logOr_false (vcExprR_logOr_false (vcExprR_logOr_false ?_ ?_) ?_) ?_
        · vc_steps; exact ⟨(0 : BitVec 32) ≠ 0, rfl, fun hc => hc rfl⟩
        · rw [vcExprR_binary_mk]
          vc_schema_read_state hok_i ,
            ⟨"strm", 0, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))), 8, 8⟩ ,
            hiw.2.2.2.2.2.2.1
          vc_step
          refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
          unfold vcBinary vcPtrEqBool?
          dsimp only [CTy.isPtr, CTy.unqual, CTy.decay]
          simp only [Bool.true_or, Bool.true_and,
            show (BinOp.ne == .eq) = false from rfl, show (BinOp.ne == .ne) = true from rfl,
            beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
          exact ⟨fun hc => False.elim (hc rfl),
            fun _ => ⟨trivial, (0 : BitVec 32) ≠ 0, rfl, fun hc => hc rfl⟩⟩
        · rw [vcExprR_binary_mk]
          vc_schema_read_state hok_i ,
            ⟨"mode", 8, .typedef "inflate_mode" (.int .u32), 4, 4⟩ , hmode_rf
          refine vcExprR_var_enum h.base rfl rfl (by decide) enumConst_HEAD ?_
          unfold vcBinary vcIntBinOp
          dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, IntKind.signed, IntKind.bits]
          rw [show IntKind.usualArith .u32 .i32 = .u32 from rfl]
          dsimp only [IntKind.signed, IntKind.bits, valIntNum]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hlt_f : Sem.cmpOrd .lt
              ((BitVec.ofInt 32 ((BitVec.ofNat 32 mode).toNat : Int)).toNat : Int)
              ((BitVec.ofInt 32 (BitVec.ofInt 32 16180).toInt).toNat : Int) = false := by
            simp only [Sem.cmpOrd, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hmode_lt32, decide_eq_false_iff_not]
            have hhead_v : ((BitVec.ofInt 32 (BitVec.ofInt 32 16180).toInt).toNat : Int) = 16180 := by decide
            rw [hhead_v]; omega
          rw [hlt_f]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, fun hc => False.elim (hc rfl),
            fun _ => ⟨trivial, (0 : BitVec 32) ≠ 0, rfl, fun hc => hc rfl⟩⟩
        · rw [vcExprR_binary_mk]
          vc_schema_read_state hok_i ,
            ⟨"mode", 8, .typedef "inflate_mode" (.int .u32), 4, 4⟩ , hmode_rf
          refine vcExprR_var_enum h.base rfl rfl (by decide) enumConst_SYNC ?_
          unfold vcBinary vcIntBinOp
          dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, IntKind.signed, IntKind.bits]
          rw [show IntKind.usualArith .u32 .i32 = .u32 from rfl]
          dsimp only [IntKind.signed, IntKind.bits, valIntNum]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hgt_f : Sem.cmpOrd .gt
              ((BitVec.ofInt 32 ((BitVec.ofNat 32 mode).toNat : Int)).toNat : Int)
              ((BitVec.ofInt 32 (BitVec.ofInt 32 16211).toInt).toNat : Int) = false := by
            simp only [Sem.cmpOrd, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hmode_lt32, decide_eq_false_iff_not]
            have hsync_v : ((BitVec.ofInt 32 (BitVec.ofInt 32 16211).toInt).toNat : Int) = 16211 := by decide
            rw [hsync_v]; omega
          rw [hgt_f]
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨trivial, fun hc => False.elim (hc rfl), fun _ => ?_⟩
          dsimp only [vcBranch, vcTruthy]
          refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
          vc_steps
          exact ⟨MemUnchanged.refl m, hlib, .ptr sb soff, rfl, Or.inr ⟨⟨iw, hiw⟩, rfl⟩⟩

noncomputable def inflateStateCheckCoreSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateStateCheck
      (InflateStateCheckCorePre prog gEnv m0 os0)
      (fun m os args rv m' os' =>
        MemBlocksUnchanged m m' ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
          InflateStateCheckCoreRet prog gEnv m args rv) :=
  FrozenCallSpec.of_vcFn_ro_lib (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    inflateTU_fn_inflateStateCheck inflateStateCheckAnn
    (InflateStateCheckCorePre prog gEnv m0 os0)
    (InflateStateCheckCoreRet prog gEnv)
    h.prog_fns_inflateStateCheck inflateStateCheckAnn_erase
    (fun p hp => by simp [inflateTU_fn_inflateStateCheck] at hp; subst hp; rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, strmPtr, rfl, hst⟩
      refine ⟨hslot.libGlobalsOk hlib, strmPtr, rfl, hst.imp id fun ⟨iw, hiw⟩ => ⟨iw, ?_⟩⟩
      have hst_f := hiw.2.2.1
      cases strmPtr with
      | f32 _ | f64 _ | undef | «void» | «int» _ _ | null | fnPtr _ | vaList _ => simp [readField?] at hst_f
      | ptr sb soff =>
        obtain ⟨sblk, hsblk⟩ : ∃ blk, m_clean.blocks sb = some blk := by
          cases hb : m_clean.blocks sb with
          | some blk => exact ⟨blk, rfl⟩
          | none =>
            exfalso; unfold readField? Sem.readVal Mem.readBytes at hst_f
            rw [h.prog_tags_eq, fieldLayout_z_stream_s_state] at hst_f
            simp [hb, CTy.unqual] at hst_f
        exact hiw.congr_blocks (hslot.agree sb (hslot.not_mem_of_some hsblk))
          (fun b hb => hslot.agree b (hslot.not_mem_of_some (hiw.owned_heap b hb).choose_spec.1)))
    (fun hp => hp.1)
    (by
      rintro m_clean m os args rv bs _ ⟨_, strmPtr, rfl, hst_c⟩ ⟨_, hargs, hdisj⟩
      injection hargs with hp; subst hp
      refine ⟨strmPtr, rfl, hdisj.imp id fun ⟨_, hret⟩ => ?_⟩
      rcases hst_c with rfl | hpre_iw
      · exfalso; rcases hdisj with ⟨_, hr⟩ | ⟨⟨_, hiw⟩, _⟩
        · rw [hr] at hret; cases hret
        · simp [InflateStatePreResetInv, readField?] at hiw
      · exact ⟨hpre_iw, hret⟩)
    (inflateStateCheck_core_vcFn h userExt)

/-- Exact `FrozenSpecs.lean` `inflateStateCheck` specification (`InflateStateCheckPre` / `InflateStateCheckPost`). -/
theorem inflateStateCheck_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      inflateTU_fn_inflateStateCheck inflateStateCheckAnn
      (InflateStateCheckPre prog gEnv m0 os0) (InflateStateCheckPost prog gEnv m0 os0) := by
  rintro m os args hlen hvt ⟨hlib, strmPtr, rfl, hst⟩
  have hpre_c : InflateStateCheckCorePre prog gEnv m0 os0 m os [strmPtr] :=
    ⟨hlib, strmPtr, rfl, hst.imp id fun ⟨iw, hiw⟩ => ⟨iw, hiw.toPreReset⟩⟩
  have hc := inflateStateCheck_core_vcFn h userExt m os [strmPtr] hlen hvt hpre_c
  rw [vcStmt_eq_vcStmtGen] at hc ⊢
  refine vcStmtGen_mono ?_ hc
  have himp : ∀ rv m' os',
      (MemBlocksUnchanged m m' ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
        InflateStateCheckCoreRet prog gEnv m [strmPtr] rv) →
      InflateStateCheckPost prog gEnv m0 os0 m os [strmPtr] rv m' os' := by
    rintro rv m' os' ⟨hmu, hos, hlib', _, hargs, hdisj⟩
    injection hargs with hp; subst hp
    refine ⟨hmu, hos, hlib', strmPtr, rfl, hdisj.imp id fun ⟨_, hret⟩ => ?_⟩
    rcases hst with rfl | hiw
    · exfalso; rcases hdisj with ⟨_, hr⟩ | ⟨⟨_, hbad⟩, _⟩
      · rw [hr] at hret; cases hret
      · simp [InflateStatePreResetInv, readField?] at hbad
    · exact ⟨hiw, hret⟩
  refine ⟨fun s' hp => by
      dsimp only [fnEntryPost, inflateTU_fn_inflateStateCheck, CTy.isVoid] at hp ⊢
      exact himp _ _ _ hp,
    fun _ hp => hp, fun _ hp => hp, himp, fun _ _ hp => hp⟩

noncomputable def inflateStateCheckSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateStateCheck
      (InflateStateCheckPre prog gEnv m0 os0) (InflateStateCheckPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_ro_lib (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    inflateTU_fn_inflateStateCheck inflateStateCheckAnn
    (InflateStateCheckPre prog gEnv m0 os0)
    (fun m args ret => ∃ strmPtr, args = [strmPtr] ∧
      ((strmPtr = .null ∧ ret = .int .i32 1) ∨
       ((∃ iw, InflateStateInv prog.tags gEnv m strmPtr iw) ∧ ret = .int .i32 0)))
    h.prog_fns_inflateStateCheck inflateStateCheckAnn_erase
    (fun p hp => by simp [inflateTU_fn_inflateStateCheck] at hp; subst hp; rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, strmPtr, rfl, hst⟩
      refine ⟨hslot.libGlobalsOk hlib, strmPtr, rfl, hst.imp id fun ⟨iw, hiw⟩ => ⟨iw, ?_⟩⟩
      have hst_f := hiw.2.2.1
      cases strmPtr with
      | f32 _ | f64 _ | undef | «void» | «int» _ _ | null | fnPtr _ | vaList _ => simp [readField?] at hst_f
      | ptr sb soff =>
        have hsb_some : (m_clean.blocks sb).isSome = true := by
          cases hb : m_clean.blocks sb with
          | some _ => rfl
          | none =>
            exfalso; unfold readField? Sem.readVal Mem.readBytes at hst_f
            rw [h.prog_tags_eq, fieldLayout_z_stream_s_state] at hst_f
            simp [hb, CTy.unqual] at hst_f
        exact hslot.inflateStateInv hsb_some hiw)
    (fun hp => hp.1)
    (by
      rintro m_clean m os args rv bs _ ⟨_, strmPtr, rfl, hst_c⟩ ⟨_, hargs, hdisj⟩
      injection hargs with hp; subst hp
      refine ⟨strmPtr, rfl, hdisj.imp id fun ⟨_, hret⟩ => ?_⟩
      rcases hst_c with rfl | hiw
      · exfalso; rcases hdisj with ⟨_, hr⟩ | ⟨⟨_, hbad⟩, _⟩
        · rw [hr] at hret; cases hret
        · simp [InflateStateInv, readField?] at hbad
      · exact ⟨hiw, hret⟩)
    (inflateStateCheck_vcFn h userExt)

/-! ## 3. `inflateResetKeep` (`vcFn` + `FrozenCallSpec`) -/

def InflateResetKeepCorePre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr sb soff iw, args = [strmPtr] ∧ strmPtr = .ptr sb soff ∧
    TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
    InflateStatePreResetInv prog.tags gEnv m strmPtr iw ∧
    sb ∉ iw.ownedList ∧ HeapBlocksFreshFromLib m0 os0 iw.ownedList

def inflateResetKeepWrittenState : List String :=
  ["back", "sane", "lencode", "distcode", "next", "bits", "hold",
   "head", "dmax", "flags", "havedict", "last", "mode", "total"]

def InflateResetKeepCorePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .int .i32 0 ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr sb soff iw, args = [strmPtr] ∧ strmPtr = .ptr sb soff ∧
    InflateStatePreResetInv prog.tags gEnv m strmPtr iw ∧
    InflateStateInv prog.tags gEnv m' strmPtr iw ∧
    TypedCell prog.tags m' strmPtr (.structTy "z_stream_s") ∧
    readNatField? prog.tags m' strmPtr "z_stream_s" "total_in" = some 0 ∧
    readNatField? prog.tags m' strmPtr "z_stream_s" "total_out" = some 0 ∧
    (∀ wrap, readIntField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "wrap" = some wrap →
      InflateAccumulatorsInit prog.tags m' strmPtr wrap) ∧
    (StreamAccumulatorsInit prog.tags m strmPtr →
      StreamAccumulatorsInit prog.tags m' strmPtr) ∧
    (∀ fld, fld ∈ (["state", "next_in", "avail_in", "next_out", "avail_out"] : List String) →
      readField? prog.tags m' strmPtr "z_stream_s" fld =
        readField? prog.tags m strmPtr "z_stream_s" fld) ∧
    (∀ fld, fld ∉ inflateResetKeepWrittenState →
      readField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" fld =
        readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld) ∧
    readNatField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "mode" = some 16180 ∧
    readNatField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "bits" = some 0 ∧
    readIntField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "last" = some 0 ∧
    readField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "head" = some .null ∧
    readField? prog.tags m' strmPtr "z_stream_s" "msg" = some .null ∧
    PreservesOutsideRange m m' sb soff 112 ∧
    FramePreserved m m' (fun b => b = sb ∨ b = iw.stBid) ∧
    StackPostPreserved m m' (fun b => PtrBlock strmPtr = some b) ∧
    NoHeapLeak m m' (fun _ => False) ∧
    LocalEffect m m' os os' [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun b => b = iw.stBid) (fun _ => False) (fun _ => False)

private def inflateResetKeepAnn : AnnStmt :=
  annotateCStmt {} inflateTU_fn_inflateResetKeep.body

private theorem inflateResetKeepAnn_erase :
    inflateResetKeepAnn.erase = inflateTU_fn_inflateResetKeep.body :=
  erase_annotateCStmt {} inflateTU_fn_inflateResetKeep.body

theorem inflateResetKeep_core_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    let fchk := inflateStateCheckCoreSpec h userExt
    vcFn prog zlibPointerConfig
      (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) fchk.spec)
      inflateTU_fn_inflateResetKeep inflateResetKeepAnn
      (InflateResetKeepCorePre prog gEnv m0 os0)
      (InflateResetKeepCorePost prog gEnv m0 os0) := by
  intro fchk
  have hctr_chk :
      (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) fchk.spec).toContracts
        "inflateStateCheck" = some fchk.spec.toCallContract := by
    rw [SpecEnv.toContracts_apply, ← show fchk.spec.sym = "inflateStateCheck" from fchk.sym_eq,
      Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, _, sb, soff, iw, rfl, rfl, htc, hiw, hsb_not_own, _⟩
  have hne_sb_st : sb ≠ iw.stBid :=
    fun heq => hsb_not_own (heq ▸ by simp [InflateWitness.ownedList])
  have hok_s := zStreamLayoutOK_of_init h
  have hok_i := inflateStateLayoutOK_of_init h
  have hcomp_i := inflateStateSchemaComplete_of_init h
  obtain ⟨wrap0, hwrap_f, hwrap_lo, hwrap_hi, hwrap_ne4⟩ := hiw.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, hwrap_rv⟩ := readVal_i32_of_readIntField?_schema hok_i rfl
    (by zlib_schema_field_tac) rfl hwrap_f
  have hrd_state := readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac) hiw.2.2.1
  have sh0 := SymHeap2.init (os := os) hne_sb_st
    (TypedCell.to_structAt_empty hok_s htc) (hiw.to_structAt_empty h)
  have sh := (sh0.withField1 (fld := "state") (by zlib_schema_field_tac) hrd_state).withField2
    (fld := "wrap") (by zlib_schema_field_tac) hwrap_rv
  clear sh0
  dsimp only [inflateTU_fn_inflateResetKeep, inflateResetKeepAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  vc_decl_state
  -- 1. `if (inflateStateCheck(strm)) return Z_STREAM_ERROR;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  rw [vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflateStateCheck ?_
  dsimp only [CTy.unqual]; rw [hctr_chk]; dsimp only [CallSpec.toCallContract]
  refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
  vc_steps
  have hco_chk : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
      [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
    rw [fchk.paramTys_eq, fchk.variadic_eq]
    exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
  rw [hco_chk]; dsimp only; rw [fchk.pre_eq]
  refine ⟨⟨hlib, .ptr sb soff, rfl, Or.inr ⟨iw, hiw⟩⟩, ?_⟩
  intro rv_chk m_chk os_chk hpo_chk
  rw [fchk.post_eq] at hpo_chk
  rcases hpo_chk with ⟨hmu_chk, hos_chk, _, strm', hargs', hchk_disj⟩
  subst os_chk
  injection hargs' with hp'; subst hp'
  have hrv0 : rv_chk = .int .i32 0 := by
    rcases hchk_disj with ⟨hbad, _⟩ | ⟨_, hr⟩
    · cases hbad
    · exact hr
  subst hrv0
  have sh := sh.step_roExt (MemUnchanged.roExt hmu_chk)
  refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
  -- 2. `state = (struct inflate_state FAR *)strm->state;`
  symheap_read; vc_steps
  refine ⟨Or.inr ⟨iw.stBid, 0, rfl⟩, ?_⟩
  have hsz_s : 0 ≤ soff.toInt ∧ soff.toInt + 112 < 2 ^ 63 := by
    obtain ⟨h0, blk, _, hsz⟩ := StructAt.inBounds sh.s1
    have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
    change soff.toInt.toNat + 112 ≤ blk.size at hsz; omega
  -- 3. `strm->total_in = strm->total_out = state->total = 0;`
  symheap_write; symheap_write; symheap_write
  vc_step; symheap_write
  change vcAssignPlaceFinish _ _ _ _ _ _ _ _ _ (.int .u64 0) _ _; symheap_write
  change vcAssignPlaceFinish _ _ _ _ _ _ _ _ _ (.int .u64 0) _ _
  refine SymHeap2.vc_assign_eq1_by_mem sh (.tail _ (.tail _ (.head _))) rfl rfl (by decide)
    (by
      rintro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · right
        dsimp only
        rw [int64_ofInt_toInt (by omega) (by omega), int64_ofInt_toInt (by omega) (by omega)]
        omega
      · exact Or.inl hne_sb_st.symm)
    rfl ⟨0, rfl⟩ ?_
  dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  clear m_chk sh; intro m_chk sh
  -- 4. `strm->msg = Z_NULL;` & `strm->data_type = 0;`
  vc_step; symheap_write; vc_step; symheap_write_null1 sh , "msg" , ⟨"msg", 48, .ptr (.const_ (.int .i8)), 8, 8⟩
  vc_step; symheap_write; vc_step; symheap_write
  -- 5. `if (state->wrap) strm->adler = state->wrap & 1;` — join via `vcStmtListGen_if_join`!
  let wrapBv : BV32 := BitVec.ofInt IntKind.i32.bits wrap0
  let adlerBv : BV64 := BitVec.ofInt IntKind.u64.bits (BitVec.ofInt 32 wrap0 &&& 1#32).toInt
  let vals1_pre : FieldVals :=
    ((((FieldVals.empty.set "state" (.ptr iw.stBid 0)).set "total_out" (.int .u64 0)).set
      "total_in" (.int .u64 0)).set "msg" .null).set "data_type" (.int .i32 0)
  let vals1_post : FieldVals :=
    if wrap0 ≠ 0 then vals1_pre.set "adler" (.int .u64 adlerBv) else vals1_pre
  let w1_post : List String :=
    if wrap0 ≠ 0 then ["adler", "data_type", "msg", "total_in", "total_out"]
    else ["data_type", "msg", "total_in", "total_out"]
  let vals2_pre : FieldVals :=
    (FieldVals.empty.set "wrap" (.int .i32 wrapBv)).set "total" (.int .u64 0)
  let regs_st : List (String × Val × CTy) :=
    [("state", .ptr iw.stBid 0, .ptr (.structTy "inflate_state")),
     ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]
  have hwrap_toInt : wrapBv.toInt = wrap0 := by
    simp only [wrapBv, IntKind.bits, BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hwrap_nz_iff : wrapBv ≠ 0 ↔ wrap0 ≠ 0 := by
    constructor
    · intro hnz heq; apply hnz; apply BitVec.eq_of_toInt_eq; simpa [heq] using hwrap_toInt
    · intro hnz heq; apply hnz; rw [← hwrap_toInt, heq]; rfl
  refine vcStmtListGen_if_join
    (fun s' =>
      s'.regs = regs_st ∧ s'.stack = [] ∧ s'.os = os ∧
      SymHeap2 prog.tags m os s'.mem os
        sb soff zStreamSchema vals1_post w1_post
        iw.stBid 0 inflateStateSchema vals2_pre ["total"]
        (fun _ => False)) ?_ ?_
  · symheap_read
    unfold vcBranch vcTruthy
    dsimp only
    refine ⟨fun htr => ?_, fun hfl => ?_⟩
    · have hw_nz : wrap0 ≠ 0 := hwrap_nz_iff.mp htr
      dsimp only [kJoinOf]
      vc_step; symheap_write; rw [vcExprR_binary_mk]; symheap_read; vc_steps; symheap_write
      refine ⟨rfl, rfl, rfl, ?_⟩
      dsimp only [vals1_post, w1_post]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hw_nz), ite_eq_left_of_eq_true _ _ (eq_true hw_nz)]
      exact sh
    · have hw_z : ¬ wrap0 ≠ 0 := fun hnz => hfl (hwrap_nz_iff.mpr hnz)
      refine ⟨rfl, rfl, rfl, ?_⟩
      dsimp only [vals1_post, w1_post]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hw_z), ite_eq_right_of_eq_false _ _ (eq_false hw_z)]
      exact sh
  · -- Continuation proved ONCE for all 11 remaining statements!
    rintro ⟨regs', stk', m_cur, os'⟩ ⟨rfl, rfl, hos', sh⟩
    dsimp only at hos' sh
    subst os'
    vc_step; symheap_write
    refine vcExprR_var_enum h.base rfl rfl (by decide) enumConst_HEAD ?_
    symheap_write
    vc_step; symheap_write; vc_step; symheap_write
    vc_step; symheap_write; vc_step; symheap_write
    vc_step; symheap_write; vc_step; refine ⟨⟨by decide, by decide⟩, ?_⟩; symheap_write
    vc_step; symheap_write; vc_step; symheap_write
    vc_step; symheap_write; vc_step
    symheap_write_null2 sh , "head" , ⟨"head", 56, .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s"))), 8, 8⟩
    vc_step; symheap_write; vc_step; symheap_write
    vc_step; symheap_write; vc_step; symheap_write
    -- `state->lencode = state->distcode = state->next = state->codes;`
    have h0_zero : (0 : Int64).toInt = 0 := rfl
    vc_step; symheap_write; symheap_write; symheap_write
    symheap_read
    symheap_write; symheap_write
    refine SymHeap2.vc_assign_eq2_by_mem sh
      (StructSchema.field?_mem (by zlib_schema_field_tac :
        inflateStateSchema.field? "lencode" = some ⟨"lencode", 120, .ptr codeConstTy, 8, 8⟩)).1
      rfl rfl (by decide)
      (by
        rintro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;>
          (right; dsimp only; rw [int64_ofInt_toInt (by omega) (by omega), int64_ofInt_toInt (by omega) (by omega)]; omega))
      rfl (Or.inr ⟨_, _, rfl⟩) ?_
    dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
    intro m_cur sh
    vc_step; symheap_write; vc_step; symheap_write
    vc_step; symheap_write; vc_step; refine ⟨⟨by decide, by decide⟩, ?_⟩; symheap_write
    vc_steps
    try dsimp only [SymState.exitBlock, SymState.exitFn]
    have hheap_st : ∃ blk2, m.blocks iw.stBid = some blk2 ∧ blk2.kind = .heap := by
      rcases hiw.1 with ⟨blk2, hb2, hk2, _⟩; exact ⟨blk2, hb2, hk2⟩
    have hst_blk_meta : HeapRwBlock m_cur iw.stBid 8328 8 := by
      rcases hiw.1 with ⟨blk2, hb2, hk2, hp2, hsz2, hal2⟩
      obtain ⟨blk2', hb2', hmeta, _⟩ := sh.eff.2.2.2.1 iw.stBid blk2 hb2
        (Or.inl ⟨(iw.stBid, 0, 8328), .tail _ (.head _), rfl⟩) sh.notFreed2
      exact ⟨blk2', hb2', hmeta.2.2.2.1.trans hk2, hmeta.2.2.1.trans hp2,
        hmeta.1 ▸ hsz2, hmeta.2.1 ▸ hal2⟩
    have hoth_st : ∀ fld, fld ∉ inflateResetKeepWrittenState →
        readField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" fld =
          readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld :=
      fun fld hnot => sh.readField?_unchanged2 hcomp_i rfl
        (by simp [inflateResetKeepWrittenState] at hnot; simp [hnot])
    have hoth_nat : ∀ fld, fld ∉ inflateResetKeepWrittenState →
        readNatField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" fld =
          readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld := by
      intro fld hnot; unfold readNatField?; rw [hoth_st fld hnot]
    have hoth_int : ∀ fld, fld ∉ inflateResetKeepWrittenState →
        readIntField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" fld =
          readIntField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld := by
      intro fld hnot; unfold readIntField?; rw [hoth_st fld hnot]
    have hmode_new : readNatField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "mode" = some 16180 :=
      sh.s2.readNatField?_u32
    have hbits_new : readNatField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "bits" = some 0 :=
      sh.s2.readNatField?_u32
    have hlast_new : readIntField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "last" = some 0 :=
      sh.s2.readIntField?_i32
    have hhead_new : readField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "head" = some .null :=
      sh.s2.readField?_eq
    have hs1_unch : ∀ fld (fd : FieldDesc), zStreamSchema.field? fld = some fd →
        fld ∉ (["adler", "data_type", "msg", "total_in", "total_out"] : List String) →
        readField? prog.tags m_cur (.ptr sb soff) "z_stream_s" fld =
          readField? prog.tags m (.ptr sb soff) "z_stream_s" fld :=
      fun fld fd hf hnw => sh.readField?_unchanged1_of_field rfl hf
        (by dsimp only [w1_post]; split <;> simp_all)
    have hiw' : InflateStateInv prog.tags gEnv m_cur (.ptr sb soff) iw := by
      rcases hiw with ⟨_, hdisj_w, hs_st, hs_za, hs_zf, ⟨op, hs_op, hop_ok⟩,
        hstrm, _, _, hreqw, hck, hwin, hsc⟩
      refine ⟨hst_blk_meta, hdisj_w,
        (hs1_unch "state" _ (by zlib_schema_field_tac) (by decide)).trans hs_st,
        (hs1_unch "zalloc" _ (by zlib_schema_field_tac) (by decide)).trans hs_za,
        (hs1_unch "zfree" _ (by zlib_schema_field_tac) (by decide)).trans hs_zf,
        ⟨op, (hs1_unch "opaque" _ (by zlib_schema_field_tac) (by decide)).trans hs_op, hop_ok⟩,
        (hoth_st "strm" (by decide)).trans hstrm,
        ⟨16180, hmode_new, by omega, by omega, fun _ => hlast_new⟩,
        ⟨0, sh.s2.readIntField?_i32⟩,
        ⟨wrap0, (hoth_int "wrap" (by decide)).trans hwrap_f, hwrap_lo, hwrap_hi, hwrap_ne4⟩,
        by simpa [hoth_int "reqwrap" (by decide)] using hreqw,
        ⟨0, sh.s2.readIntField?_i32⟩,
        ⟨-1, sh.s2.readIntField?_i32⟩,
        ⟨32768, sh.s2.readNatField?_u32⟩,
        by simpa [hoth_nat "check" (by decide)] using hck,
        ⟨0, sh.s2.readNatField?_u64⟩,
        ⟨.null, hhead_new, Or.inl rfl⟩,
        ?_, ?_,
        ⟨0, by decide, by simpa using (sh.s2.readField?_eq (fld := "next") :
          readField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "next" = some (.ptr iw.stBid 1384))⟩,
        ⟨.ptr iw.stBid 1384, .ptr iw.stBid 1384, sh.s2.readField?_eq, sh.s2.readField?_eq,
          Or.inl ⟨rfl, 0, rfl, by decide⟩⟩,
        ?_⟩
      · rcases hwin with ⟨rb, wb, ws, wh, wn, wr, rwr,
          hrb, hwb, hws, hwh, hwn, hwr, hrwr, c1, c2, c3, c4, hmatch⟩
        refine ⟨rb, wb, ws, wh, wn, wr, rwr, 16180,
          (hoth_nat "reqbits" (by decide)).trans hrb,
          (hoth_nat "wbits" (by decide)).trans hwb,
          (hoth_nat "wsize" (by decide)).trans hws,
          (hoth_nat "whave" (by decide)).trans hwh,
          (hoth_nat "wnext" (by decide)).trans hwn,
          (hoth_int "wrap" (by decide)).trans hwr,
          (hoth_int "reqwrap" (by decide)).trans hrwr,
          hmode_new, c1, c2, c3, c4, (fun hbad => by omega), ?_⟩
        cases hw_eq : iw.win? with
        | none =>
          rw [hw_eq] at hmatch
          exact ⟨(hoth_st "window" (by decide)).trans hmatch.1, hmatch.2⟩
        | some winb =>
          rw [hw_eq] at hmatch
          rcases hmatch with ⟨b1, b2, hwf, wblk, hmb, rest⟩
          have hne1 : winb ≠ sb :=
            fun heq => hsb_not_own (heq ▸ by simp [InflateWitness.ownedList, hw_eq])
          have hne2 : winb ≠ iw.stBid := hdisj_w winb hw_eq
          have hnt : ¬ TouchesBlock
              [(sb, soff.toInt.toNat, soff.toInt.toNat + 112), (iw.stBid, 0, 8328)] winb := by
            rintro ⟨r, hr, hrb'⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact hne1 hrb'.symm
            · exact hne2 hrb'.symm
          have hwin_eq := sh.eff.2.2.1 winb (by simp [hmb]) hnt id id
          exact ⟨b1, b2, (hoth_st "window" (by decide)).trans hwf, wblk, hwin_eq.trans hmb, rest⟩
      · rcases hsc with ⟨le, off, ex, lb, db, nc, nl, nd, hv, was,
          r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩
        exact ⟨0, 0, le, off, ex, lb, db, nc, nl, nd, hv, 1, -1, was,
          sh.s2.readNatField?_u64, sh.s2.readNatField?_u32, by decide,
          (hoth_nat "length" (by decide)).trans r1,
          (hoth_nat "offset" (by decide)).trans r2,
          (hoth_nat "extra" (by decide)).trans r3,
          (hoth_nat "lenbits" (by decide)).trans r4,
          (hoth_nat "distbits" (by decide)).trans r5,
          (hoth_nat "ncode" (by decide)).trans r6,
          (hoth_nat "nlen" (by decide)).trans r7,
          (hoth_nat "ndist" (by decide)).trans r8,
          (hoth_nat "have" (by decide)).trans r9,
          sh.s2.readIntField?_i32, rfl,
          sh.s2.readIntField?_i32, by decide, by decide,
          (hoth_nat "was" (by decide)).trans r10⟩
      · intro md hmd
        rw [hmode_new] at hmd; injection hmd with hmd
        exact ⟨by omega, by omega, by omega⟩
    have hstrm_post :
        readNatField? prog.tags m_cur (.ptr sb soff) "z_stream_s" "total_in" = some 0 ∧
        readNatField? prog.tags m_cur (.ptr sb soff) "z_stream_s" "total_out" = some 0 ∧
        readField? prog.tags m_cur (.ptr sb soff) "z_stream_s" "msg" = some .null ∧
        (StreamAccumulatorsInit prog.tags m (.ptr sb soff) →
          StreamAccumulatorsInit prog.tags m_cur (.ptr sb soff)) ∧
        (∀ wrap, readIntField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "wrap" = some wrap →
          InflateAccumulatorsInit prog.tags m_cur (.ptr sb soff) wrap) := by
      have hw_cur : readIntField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "wrap" = some wrap0 :=
        (hoth_int "wrap" (by decide)).trans hwrap_f
      by_cases hw : wrap0 ≠ 0
      · dsimp only [vals1_post, w1_post] at sh
        rw [ite_eq_left_of_eq_true _ _ (eq_true hw), ite_eq_left_of_eq_true _ _ (eq_true hw)] at sh
        refine ⟨sh.s1.readNatField?_u64, sh.s1.readNatField?_u64, sh.s1.readField?_eq,
          fun _ => ⟨⟨0, sh.s1.readNatField?_u64⟩, ⟨0, sh.s1.readNatField?_u64⟩,
            ⟨_, sh.s1.readNatField?_u64 (n := adlerBv.toNat) (hn := rfl)⟩,
            ⟨0, sh.s1.readIntField?_i32⟩⟩,
          fun wrap _ => ?_⟩
        exact ⟨⟨0, sh.s1.readNatField?_u64⟩, ⟨0, sh.s1.readNatField?_u64⟩,
          Or.inr ⟨_, sh.s1.readNatField?_u64 (n := adlerBv.toNat) (hn := rfl)⟩,
          ⟨0, sh.s1.readIntField?_i32⟩⟩
      · dsimp only [vals1_post, w1_post] at sh
        rw [ite_eq_right_of_eq_false _ _ (eq_false hw), ite_eq_right_of_eq_false _ _ (eq_false hw)] at sh
        have hw0 : wrap0 = 0 := Classical.not_not.mp hw
        have hadler_unch : readField? prog.tags m_cur (.ptr sb soff) "z_stream_s" "adler" =
            readField? prog.tags m (.ptr sb soff) "z_stream_s" "adler" :=
          sh.readField?_unchanged1_of_field rfl (by zlib_schema_field_tac) (by decide)
        refine ⟨sh.s1.readNatField?_u64, sh.s1.readNatField?_u64, sh.s1.readField?_eq,
          fun hacc0 => ⟨⟨0, sh.s1.readNatField?_u64⟩, ⟨0, sh.s1.readNatField?_u64⟩,
            by rcases hacc0.2.2.1 with ⟨ad, had⟩; exact ⟨ad, by unfold readNatField? at had ⊢; rwa [hadler_unch]⟩,
            ⟨0, sh.s1.readIntField?_i32⟩⟩,
          fun wrap hwr => ?_⟩
        rw [hw_cur] at hwr; injection hwr with hwr
        exact ⟨⟨0, sh.s1.readNatField?_u64⟩, ⟨0, sh.s1.readNatField?_u64⟩,
          Or.inl (hwr.symm.trans hw0),
          ⟨0, sh.s1.readIntField?_i32⟩⟩
    exact ⟨rfl, rfl, sh.libGlobalsOk hlib, .ptr sb soff, sb, soff, iw, rfl, rfl, hiw, hiw',
      sh.s1.toTypedCell, hstrm_post.1, hstrm_post.2.1, hstrm_post.2.2.2.2, hstrm_post.2.2.2.1,
      (fun fld hmem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
          exact hs1_unch _ _ (by zlib_schema_field_tac) (by decide)),
      hoth_st, hmode_new, hbits_new, hlast_new, hhead_new, hstrm_post.2.2.1,
      sh.preservesOutsideRange1, sh.framePreserved,
      sh.stackPostPreserved1_of_heap2 hheap_st, sh.noHeapLeak, sh.eff_range1_block2⟩

private theorem typedCell_congr_blocks {tags : TypeEnv} {m1 m2 : Mem} {sb : BlockId} {soff : Int64} {ty : CTy}
    (hblks : ∀ b, m2.blocks b = m1.blocks b) (htc : TypedCell tags m1 (.ptr sb soff) ty) :
    TypedCell tags m2 (.ptr sb soff) ty := by
  rcases htc with ⟨_, _, blk, hpt, hb, hp, hin, hal⟩
  cases hpt
  exact ⟨sb, soff, blk, rfl, (hblks sb).trans hb, hp, hin, hal⟩

noncomputable def inflateResetKeepCoreSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateResetKeep
      (InflateResetKeepCorePre prog gEnv m0 os0)
      (InflateResetKeepCorePost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect
    (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      (inflateStateCheckCoreSpec h userExt).spec)
    inflateTU_fn_inflateResetKeep inflateResetKeepAnn
    (InflateResetKeepCorePre prog gEnv m0 os0)
    (InflateResetKeepCorePost prog gEnv m0 os0)
    h.prog_fns_inflateResetKeep inflateResetKeepAnn_erase
    (fun p hp => by simp [inflateTU_fn_inflateResetKeep] at hp; subst hp; rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, _, sb0, so0, iw0, rfl, rfl, ⟨_, _, sblk0, hpt, hsb0, _⟩, hiw0, _⟩
        ⟨_, _, _, _, sb, so, iw, hargs, hsp, hiw_m, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heff⟩
      subst hsp; injection hpt with h1 h2; subst h1 h2
      injection hargs with hp; injection hp with h1 h2; subst h1 h2
      have hst0 := hiw0.2.2.1
      have hst_m := hiw_m.2.2.1
      rw [readField?_congr_block prog.tags (hslot.agree sb0 (hslot.not_mem_of_some hsb0)), hst0] at hst_m
      injection hst_m with hp2; injection hp2 with hbid_eq _
      obtain ⟨stblk0, hstb0, _⟩ := hiw0.1
      refine ⟨_, _, _, _, heff, fun x hx => ⟨?_, ?_⟩⟩
      · rintro ⟨r, hr, hrx⟩; simp at hr; subst hr
        rw [← hrx] at hx; exact hslot.not_mem_of_some hsb0 hx
      · intro heq; rw [heq, ← hbid_eq] at hx
        exact hslot.not_mem_of_some hstb0 hx)
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks
        ⟨rfl, rfl, hlib, _, sb, so, iw, rfl, rfl, hiw, hiw', htc', htin, htout, hacc, hsacc, h5f, hoth,
          hmode, hbits, hlast, hhead, hmsg, hpor, hfp, hsp, hnhl, heff⟩
      exact ⟨rfl, rfl, LibGlobalsOk.congr_blocks hblks hlib, _, sb, so, iw, rfl, rfl, hiw,
        InflateStateInv.congr_all_blocks hblks hiw',
        typedCell_congr_blocks hblks htc',
        (readNatField?_congr_block prog.tags (hblks sb)).trans htin,
        (readNatField?_congr_block prog.tags (hblks sb)).trans htout,
        fun wrap hwr => InflateAccumulatorsInit.congr_block (hblks sb)
          (hacc wrap ((readIntField?_congr_block prog.tags (hblks iw.stBid)).symm.trans hwr)),
        fun hs0 => StreamAccumulatorsInit.congr_block (hblks sb) (hsacc hs0),
        fun fld hm => (readField?_congr_block prog.tags (hblks sb)).trans (h5f fld hm),
        fun fld hn => (readField?_congr_block prog.tags (hblks iw.stBid)).trans (hoth fld hn),
        (readNatField?_congr_block prog.tags (hblks iw.stBid)).trans hmode,
        (readNatField?_congr_block prog.tags (hblks iw.stBid)).trans hbits,
        (readIntField?_congr_block prog.tags (hblks iw.stBid)).trans hlast,
        (readField?_congr_block prog.tags (hblks iw.stBid)).trans hhead,
        (readField?_congr_block prog.tags (hblks sb)).trans hmsg,
        PreservesOutsideRange.congr_blocks_right hblks hpor,
        FramePreserved.congr_blocks_right hblks hfp,
        StackPostPreserved.congr_blocks_right hle hblks hsp,
        NoHeapLeak.congr_blocks_right hblks hnhl,
        heff.post_ext hle hblks⟩)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, _, sb, so, iw, rfl, rfl, htc, hiw, hsb_not, hfresh⟩
      rcases htc with ⟨_, _, sblk0, hpt, hsb0, hp0, hin0, hal0⟩
      cases hpt
      exact ⟨hslot.libGlobalsOk hlib, _, sb, so, iw, rfl, rfl,
        ⟨sb, so, sblk0, rfl, hslot.blocks_eq_of_some hsb0, hp0, hin0, hal0⟩,
        hiw.congr_blocks (hslot.agree sb (hslot.not_mem_of_some hsb0))
          (fun b hb => hslot.agree b (hslot.not_mem_of_some (hiw.owned_heap b hb).choose_spec.1)),
        hsb_not, hfresh⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot hstk
        ⟨hlib_c, _, sb0, so0, iw0, rfl, rfl, ⟨_, _, sblk0, hpt, hsb0, _⟩, hiw0, _⟩
        ⟨rfl, rfl, hlib_a, _, sb, so, iw, hargs, hsp, hiw_m, hiw'_a, htc_a, htin, htout,
          hacc, hsacc, h5f, hoth, hmode, hbits, hlast, hhead, hmsg, hpor, _, _, hnhl, heff⟩
      subst hsp; injection hpt with h1 h2; subst h1 h2
      injection hargs with hp; injection hp with h1 h2; subst h1 h2
      have hnot_sb := hslot.not_mem_of_some hsb0
      have hiw0_m : InflateStatePreResetInv prog.tags gEnv m (.ptr sb0 so0) iw0 :=
        hiw0.congr_blocks (hslot.agree sb0 hnot_sb)
          (fun b hb => hslot.agree b (hslot.not_mem_of_some (hiw0.owned_heap b hb).choose_spec.1))
      have hiw_eq : iw = iw0 := hiw_m.unique hiw0_m
      subst iw
      obtain ⟨stblk0, hstb0, hstk0, _⟩ := hiw0.1
      have hnot_st := hslot.not_mem_of_some hstb0
      have hdsb := dropBlks_blocks_not_mem m_after bs hnot_sb
      have hdst := dropBlks_blocks_not_mem m_after bs hnot_st
      have heff_d := heff.post_drop hslot (fun _ _ => id)
      have htc_d : TypedCell prog.tags (dropBlks m_after bs) (.ptr sb0 so0) (.structTy "z_stream_s") := by
        rcases htc_a with ⟨_, _, sblk_a, hpt_a, hsb_a, hp_a, hin_a, hal_a⟩
        cases hpt_a
        exact ⟨sb0, so0, sblk_a, rfl, hdsb.trans hsb_a, hp_a, hin_a, hal_a⟩
      refine ⟨rfl, rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, _, sb0, so0, iw0, rfl, rfl, hiw0,
        hslot.drop_inflateStateInv hstk hnot_sb hiw'_a, htc_d,
        (readNatField?_congr_block prog.tags hdsb).trans htin,
        (readNatField?_congr_block prog.tags hdsb).trans htout,
        fun wrap hwr => InflateAccumulatorsInit.congr_block hdsb
          (hacc wrap ((readIntField?_congr_block prog.tags hdst).symm.trans hwr)),
        fun hs0 => StreamAccumulatorsInit.congr_block hdsb
          (hsacc (StreamAccumulatorsInit.congr_block (hslot.agree sb0 hnot_sb) hs0)),
        fun fld hm => (readField?_congr_block prog.tags hdsb).trans
          ((h5f fld hm).trans (readField?_congr_block prog.tags (hslot.agree sb0 hnot_sb))),
        fun fld hn => (readField?_congr_block prog.tags hdst).trans
          ((hoth fld hn).trans (readField?_congr_block prog.tags (hslot.agree iw0.stBid hnot_st))),
        (readNatField?_congr_block prog.tags hdst).trans hmode,
        (readNatField?_congr_block prog.tags hdst).trans hbits,
        (readIntField?_congr_block prog.tags hdst).trans hlast,
        (readField?_congr_block prog.tags hdst).trans hhead,
        (readField?_congr_block prog.tags hdsb).trans hmsg,
        hslot.drop_preservesOutsideRange hnot_sb hpor,
        LocalEffect.to_framePreserved heff_d
          (fun b _ hna => ⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hna (Or.inl hrb.symm),
            fun h2 => hna (Or.inr h2), id⟩)
          (fun _ _ _ => id),
        LocalEffect.to_stackPostPreserved_range1_heap2 heff_d ⟨stblk0, hstb0, hstk0⟩,
        hslot.drop_noHeapLeak hnhl,
        heff_d⟩)
    (inflateResetKeep_core_vcFn h userExt)

/-- Exact `FrozenSpecs.lean` `inflateResetKeep` specification
(`InflateResetKeepPre` / `FrozenInflateResetKeepPost`). -/
theorem inflateResetKeep_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig
      (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
        (inflateStateCheckCoreSpec h userExt).spec)
      inflateTU_fn_inflateResetKeep inflateResetKeepAnn
      (InflateResetKeepPre prog gEnv m0 os0) (FrozenInflateResetKeepPost prog gEnv m0 os0) := by
  rintro m os args hlen hvt ⟨hlib, _, sb0, so0, iw0, rfl, rfl, htc, hiw0, hsb_not, hfresh⟩
  have hpre_c : InflateResetKeepCorePre prog gEnv m0 os0 m os [.ptr sb0 so0] :=
    ⟨hlib, _, sb0, so0, iw0, rfl, rfl, htc, hiw0.toPreReset, hsb_not, hfresh⟩
  have hc := inflateResetKeep_core_vcFn h userExt m os [.ptr sb0 so0] hlen hvt hpre_c
  rw [vcStmt_eq_vcStmtGen] at hc ⊢
  refine vcStmtGen_mono ?_ hc
  have himp : ∀ rv m' os',
      InflateResetKeepCorePost prog gEnv m0 os0 m os [.ptr sb0 so0] rv m' os' →
      FrozenInflateResetKeepPost prog gEnv m0 os0 m os [.ptr sb0 so0] rv m' os' := by
    rintro rv m' os' ⟨rfl, rfl, hlib', _, sb, so, iw, hargs, hsp, hiw_pre, hiw', _, _, _,
      hacc, hsacc, h5f, _, hmode, hbits, hlast, hhead, hmsg, hpor, hfp, hsp_st, hnhl, heff⟩
    subst hsp; injection hargs with hp; injection hp with h1 h2; subst h1 h2
    have hiw_eq : iw = iw0 := hiw_pre.unique hiw0.toPreReset
    subst iw
    exact ⟨⟨rfl, rfl, hlib', _, sb0, so0, iw0, rfl, rfl, hiw0, hiw', hacc, hsacc,
      fun fld hm => h5f fld (List.mem_cons_of_mem _ hm),
      hmode, hbits, hlast, hhead, hmsg, hpor, hfp, hsp_st, hnhl⟩,
      sb0, so0, iw0, rfl, hiw0, heff⟩
  refine ⟨fun s' hp => by
      dsimp only [fnEntryPost, inflateTU_fn_inflateResetKeep, CTy.isVoid] at hp ⊢
      exact himp _ _ _ hp,
    fun _ hp => hp, fun _ hp => hp, himp, fun _ _ hp => hp⟩

noncomputable def inflateResetKeepSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateResetKeep
      (InflateResetKeepPre prog gEnv m0 os0) (FrozenInflateResetKeepPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect
    (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      (inflateStateCheckCoreSpec h userExt).spec)
    inflateTU_fn_inflateResetKeep inflateResetKeepAnn
    (InflateResetKeepPre prog gEnv m0 os0) (FrozenInflateResetKeepPost prog gEnv m0 os0)
    h.prog_fns_inflateResetKeep inflateResetKeepAnn_erase
    (fun p hp => by simp [inflateTU_fn_inflateResetKeep] at hp; subst hp; rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, _, sb0, so0, iw0, rfl, rfl, ⟨_, _, sblk0, hpt, hsb0, _⟩, hiw0, _⟩
        ⟨_, sb, so, iw, hargs, hiw_m, heff⟩
      injection hpt with h1 h2; subst h1 h2
      injection hargs with hp; injection hp with h1 h2; subst h1 h2
      have hst_m := hiw_m.2.2.1
      rw [readField?_congr_block prog.tags (hslot.agree sb0 (hslot.not_mem_of_some hsb0)), hiw0.2.2.1] at hst_m
      injection hst_m with hp2; injection hp2 with hbid_eq _
      obtain ⟨stblk0, hstb0, _⟩ := hiw0.1
      refine ⟨_, _, _, _, heff, fun x hx => ⟨?_, ?_⟩⟩
      · rintro ⟨r, hr, hrx⟩; simp at hr; subst hr; rw [← hrx] at hx; exact hslot.not_mem_of_some hsb0 hx
      · intro heq; rw [heq, ← hbid_eq] at hx; exact hslot.not_mem_of_some hstb0 hx)
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks
        ⟨⟨rfl, rfl, hlib, _, sb, so, iw, rfl, rfl, hiw, hiw', hacc, hsacc, h4f, hmode, hbits, hlast, hhead, hmsg,
          hpor, hfp, hsp, hnhl⟩, sb2, so2, iw2, hargs2, hiw2, heff⟩
      exact ⟨⟨rfl, rfl, LibGlobalsOk.congr_blocks hblks hlib, _, sb, so, iw, rfl, rfl, hiw,
        InflateStateInv.congr_all_blocks hblks hiw',
        fun wrap hwr => InflateAccumulatorsInit.congr_block (hblks sb)
          (hacc wrap ((readIntField?_congr_block prog.tags (hblks iw.stBid)).symm.trans hwr)),
        fun hs0 => StreamAccumulatorsInit.congr_block (hblks sb) (hsacc hs0),
        fun fld hm => (readField?_congr_block prog.tags (hblks sb)).trans (h4f fld hm),
        (readNatField?_congr_block prog.tags (hblks iw.stBid)).trans hmode,
        (readNatField?_congr_block prog.tags (hblks iw.stBid)).trans hbits,
        (readIntField?_congr_block prog.tags (hblks iw.stBid)).trans hlast,
        (readField?_congr_block prog.tags (hblks iw.stBid)).trans hhead,
        (readField?_congr_block prog.tags (hblks sb)).trans hmsg,
        PreservesOutsideRange.congr_blocks_right hblks hpor,
        FramePreserved.congr_blocks_right hblks hfp,
        StackPostPreserved.congr_blocks_right hle hblks hsp,
        NoHeapLeak.congr_blocks_right hblks hnhl⟩,
        sb2, so2, iw2, hargs2, hiw2, heff.post_ext hle hblks⟩)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, _, sb, so, iw, rfl, rfl, htc, hiw, hsb_not, hfresh⟩
      rcases htc with ⟨_, _, sblk0, hpt, hsb0, hp0, hin0, hal0⟩
      cases hpt
      exact ⟨hslot.libGlobalsOk hlib, _, sb, so, iw, rfl, rfl,
        ⟨sb, so, sblk0, rfl, hslot.blocks_eq_of_some hsb0, hp0, hin0, hal0⟩,
        hslot.inflateStateInv (by simp [hsb0]) hiw, hsb_not, hfresh⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot hstk
        ⟨hlib_c, _, sb0, so0, iw0, rfl, rfl, ⟨_, _, sblk0, hpt, hsb0, _⟩, hiw0, _⟩
        ⟨⟨rfl, rfl, hlib_a, _, sb, so, iw, hargs, hsp, hiw_m, hiw'_a, hacc, hsacc, h4f,
          hmode, hbits, hlast, hhead, hmsg, hpor, _, _, hnhl⟩, sb2, so2, iw2, hargs2, hiw2_m, heff⟩
      subst hsp; injection hpt with h1 h2; subst h1 h2
      injection hargs with hp; injection hp with h1 h2; subst h1 h2
      injection hargs2 with hp2; injection hp2 with h1 h2; subst h1 h2
      have hnot_sb := hslot.not_mem_of_some hsb0
      have hiw0_m := hslot.inflateStateInv (by simp [hsb0]) hiw0
      have h1 : iw = iw0 := hiw_m.toPreReset.unique hiw0_m.toPreReset
      have h2 : iw2 = iw0 := hiw2_m.toPreReset.unique hiw0_m.toPreReset
      subst iw iw2
      obtain ⟨stblk0, hstb0, hstk0, _⟩ := hiw0.1
      have hnot_st := hslot.not_mem_of_some hstb0
      have hdsb := dropBlks_blocks_not_mem m_after bs hnot_sb
      have hdst := dropBlks_blocks_not_mem m_after bs hnot_st
      have heff_d := heff.post_drop hslot (fun _ _ => id)
      exact ⟨⟨rfl, rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, _, sb0, so0, iw0, rfl, rfl, hiw0,
        hslot.drop_inflateStateInv hstk hnot_sb hiw'_a,
        fun wrap hwr => InflateAccumulatorsInit.congr_block hdsb
          (hacc wrap ((readIntField?_congr_block prog.tags hdst).symm.trans hwr)),
        fun hs0 => StreamAccumulatorsInit.congr_block hdsb
          (hsacc (StreamAccumulatorsInit.congr_block (hslot.agree sb0 hnot_sb) hs0)),
        fun fld hm => (readField?_congr_block prog.tags hdsb).trans
          ((h4f fld hm).trans (readField?_congr_block prog.tags (hslot.agree sb0 hnot_sb))),
        (readNatField?_congr_block prog.tags hdst).trans hmode,
        (readNatField?_congr_block prog.tags hdst).trans hbits,
        (readIntField?_congr_block prog.tags hdst).trans hlast,
        (readField?_congr_block prog.tags hdst).trans hhead,
        (readField?_congr_block prog.tags hdsb).trans hmsg,
        hslot.drop_preservesOutsideRange hnot_sb hpor,
        LocalEffect.to_framePreserved heff_d
          (fun b _ hna => ⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hna (Or.inl hrb.symm),
            fun h2 => hna (Or.inr h2), id⟩)
          (fun _ _ _ => id),
        LocalEffect.to_stackPostPreserved_range1_heap2 heff_d ⟨stblk0, hstb0, hstk0⟩,
        hslot.drop_noHeapLeak hnhl⟩,
        sb0, so0, iw0, rfl, hiw0, heff_d⟩)
    (inflateResetKeep_vcFn h userExt)

/-! ## 4. `inflateReset` (`vcFn`, `FrozenCallSpec`, and End-to-End `ContractSafe`) -/

def InflateResetGenPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr, args = [strmPtr] ∧
    (strmPtr = .null ∨
     ∃ sb soff iw, strmPtr = .ptr sb soff ∧
       TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
       InflateStateInv prog.tags gEnv m strmPtr iw ∧
       sb ∉ iw.ownedList ∧ HeapBlocksFreshFromLib m0 os0 iw.ownedList)

def FrozenInflateResetGenPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr, args = [strmPtr] ∧
    ((strmPtr = .null ∧ ret = .int .i32 (BitVec.ofInt IntKind.i32.bits (-2)) ∧ MemBlocksUnchanged m m') ∨
     (∃ sb soff iw iw' freed,
       strmPtr = .ptr sb soff ∧ ret = .int .i32 0 ∧
       InflateStateInv prog.tags gEnv m strmPtr iw ∧
       InflateStateInv prog.tags gEnv m' strmPtr iw' ∧
       iw'.stBid = iw.stBid ∧
       (∀ b ∈ iw'.ownedList, b ∈ iw.ownedList) ∧
       (∀ b, freed b → b ∈ iw.ownedList) ∧
       ((iw'.win? = iw.win? ∧ ∀ b, ¬ freed b) ∨
        (iw'.win? = none ∧ (∀ w, iw.win? = some w → m'.blocks w = none) ∧
          (∀ b, freed b → iw.win? = some b))) ∧
       TypedCell prog.tags m' strmPtr (.structTy "z_stream_s") ∧
       readNatField? prog.tags m' strmPtr "z_stream_s" "total_in" = some 0 ∧
       readNatField? prog.tags m' strmPtr "z_stream_s" "total_out" = some 0 ∧
       (∀ wrap, readIntField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "wrap" = some wrap →
         InflateAccumulatorsInit prog.tags m' strmPtr wrap) ∧
       (StreamAccumulatorsInit prog.tags m strmPtr →
         StreamAccumulatorsInit prog.tags m' strmPtr) ∧
       (∀ fld, fld ∈ (["state", "next_in", "avail_in", "next_out", "avail_out"] : List String) →
         readField? prog.tags m' strmPtr "z_stream_s" fld =
           readField? prog.tags m strmPtr "z_stream_s" fld) ∧
       readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "mode" = some 16180 ∧
       readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "bits" = some 0 ∧
       readIntField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "last" = some 0 ∧
       readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "wsize" = some 0 ∧
       readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "whave" = some 0 ∧
       readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "wnext" = some 0 ∧
       readField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "head" = some .null ∧
       readField? prog.tags m' strmPtr "z_stream_s" "msg" = some .null ∧
       PreservesOutsideRange m m' sb soff 112 ∧
       FramePreserved m m' (fun b => b = sb ∨ b ∈ iw.ownedList) ∧
       StackPostPreserved m m' (fun b => PtrBlock strmPtr = some b) ∧
       NoHeapLeak m m' (fun _ => False) ∧
       LocalEffect m m' os os' [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
         (fun b => b = iw.stBid) (fun _ => False) freed))

private def inflateResetAnn : AnnStmt :=
  annotateCStmt {} inflateTU_fn_inflateReset.body

private theorem inflateResetAnn_erase :
    inflateResetAnn.erase = inflateTU_fn_inflateReset.body :=
  erase_annotateCStmt {} inflateTU_fn_inflateReset.body

private noncomputable def inflateResetSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
      (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
        (inflateStateCheckCoreSpec h userExt).spec)
      (zcfreeCallSpec h.base))
    (inflateResetKeepCoreSpec h userExt).spec

theorem inflateReset_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (inflateResetSpecs h userExt)
      inflateTU_fn_inflateReset inflateResetAnn
      (InflateResetGenPre prog gEnv m0 os0) (FrozenInflateResetGenPost prog gEnv m0 os0) := by
  let fchk := inflateStateCheckCoreSpec h userExt
  let fzcf : CallSpec prog zlibPointerConfig (zlibExt userExt) := zcfreeCallSpec h.base
  let fkeep := inflateResetKeepCoreSpec h userExt
  have hsym_chk : fchk.spec.sym = "inflateStateCheck" := fchk.sym_eq
  have hsym_zcf : fzcf.sym = "zcfree" := rfl
  have hsym_keep : fkeep.spec.sym = "inflateResetKeep" := fkeep.sym_eq
  have hctr_keep : (inflateResetSpecs h userExt).toContracts "inflateResetKeep" =
      some fkeep.spec.toCallContract := by
    dsimp only [inflateResetSpecs]
    rw [SpecEnv.toContracts_apply, ← hsym_keep, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_zcf : (inflateResetSpecs h userExt).toContracts "zcfree" =
      some fzcf.toCallContract := by
    dsimp only [inflateResetSpecs]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_keep]; decide),
      ← hsym_zcf, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_chk : (inflateResetSpecs h userExt).toContracts "inflateStateCheck" =
      some fchk.spec.toCallContract := by
    dsimp only [inflateResetSpecs]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_keep]; decide),
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_zcf]; decide),
      ← hsym_chk, Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, rfl, hst_or⟩
  dsimp only [inflateTU_fn_inflateReset, inflateResetAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  vc_decl_state
  rcases hst_or with rfl | ⟨sb, soff, iw, rfl, htc, hiw, hsb_not_own, hfresh⟩
  · -- Branch 1: `strm == Z_NULL` -> `inflateStateCheck` returns `1`, returns `Z_STREAM_ERROR` (`-2`)
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
    rw [vcExprR_call_mk]
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflateStateCheck ?_
    dsimp only [CTy.unqual]; rw [hctr_chk]; dsimp only [CallSpec.toCallContract]
    refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
    vc_steps
    have hco_null : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.null, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.null] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]
      exact coerceCallArgs_singleton_scalar (Or.inl rfl)
    rw [hco_null]; dsimp only; rw [fchk.pre_eq]
    refine ⟨⟨hlib, .null, rfl, Or.inl rfl⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu_chk, rfl, hlib_chk, strm', hargs', hchk_disj⟩
    injection hargs' with hp'; subst hp'
    have hrv1 : rv_chk = .int .i32 1 := by
      rcases hchk_disj with ⟨_, hr⟩ | ⟨⟨_, hbad⟩, _⟩
      · exact hr
      · simp [InflateStatePreResetInv, readField?] at hbad
    subst hrv1
    exact ⟨fun _ => ⟨⟨by decide, by decide⟩, rfl, hlib_chk, .null, rfl, Or.inl ⟨rfl, rfl, hmu_chk⟩⟩,
      fun hc => False.elim (hc (by decide))⟩
  · -- Branch 2: live `InflateStateInv` on `strm = .ptr sb soff`
    have hne_sb_st : sb ≠ iw.stBid :=
      fun heq => hsb_not_own (heq ▸ by simp [InflateWitness.ownedList])
    have hok_s := zStreamLayoutOK_of_init h
    have hok_i := inflateStateLayoutOK_of_init h
    have hcomp_i := inflateStateSchemaComplete_of_init h
    have hiw_pre := hiw.toPreReset
    -- Extract `opaque`, `reqwrap0`, `reqbits0`, `wbits0`, and `window` for `SymHeap2`
    rcases hiw_pre with ⟨_, hdisj_w, hs_st, hs_za, hs_zf, ⟨op0, hs_op, hop_ok⟩,
      hstrm, hmode0, _, ⟨reqwrap0, hreqw_f, hreqw_lo, hreqw_hi, hreqw_ne4⟩, hck0,
      ⟨reqbits0, wbits0, wsize0, whave0, wnext0, wrap0_w, reqwrap0_w,
        hreqb_f, hwbits_f, _, _, _, _, hreqw_f2, hreqb_ok, hwbits_ok, hreqw0_imp, _, hwin_match⟩,
      hsc0⟩
    rw [hreqw_f] at hreqw_f2; injection hreqw_f2 with hrw_eq; subst hrw_eq
    obtain ⟨hreqb_lt32, hreqb_rv⟩ := readVal_u32_of_readNatField?_schema hok_i rfl
      (by zlib_schema_field_tac) rfl hreqb_f
    obtain ⟨hwbits_lt32, hwbits_rv⟩ := readVal_u32_of_readNatField?_schema hok_i rfl
      (by zlib_schema_field_tac) rfl hwbits_f
    obtain ⟨_, _, hreqw_rv⟩ := readVal_i32_of_readIntField?_schema hok_i rfl
      (by zlib_schema_field_tac) rfl hreqw_f
    let winVal0 : Val := match iw.win? with | none => .null | some wb => .ptr wb 0
    have hwin_f : readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "window" = some winVal0 := by
      cases hw : iw.win? with
      | none => simp only [winVal0, hw] at hwin_match ⊢; exact hwin_match.1
      | some wb => simp only [winVal0, hw] at hwin_match ⊢; exact hwin_match.2.2.1
    have hwin_rv := readVal_of_readField?_schema hok_i rfl (by zlib_schema_field_tac) hwin_f
    have hrd_state := readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac) hs_st
    have hrd_zfree := readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac) hs_zf
    have hrd_op := readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac) hs_op
    have sh0 := SymHeap2.init (os := os) hne_sb_st
      (TypedCell.to_structAt_empty hok_s htc) (hiw.toPreReset.to_structAt_empty h)
    have sh := ((((((sh0.withField1 (fld := "state") (by zlib_schema_field_tac) hrd_state).withField1
      (fld := "zfree") (by zlib_schema_field_tac) hrd_zfree).withField1
      (fld := "opaque") (by zlib_schema_field_tac) hrd_op).withField2
      (fld := "reqwrap") (by zlib_schema_field_tac) hreqw_rv).withField2
      (fld := "reqbits") (by zlib_schema_field_tac) hreqb_rv).withField2
      (fld := "wbits") (by zlib_schema_field_tac) hwbits_rv).withField2
      (fld := "window") (by zlib_schema_field_tac) hwin_rv
    clear sh0
    -- 1. `if (inflateStateCheck(strm)) return Z_STREAM_ERROR;` -> `0`
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
    rw [vcExprR_call_mk]
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflateStateCheck ?_
    dsimp only [CTy.unqual]; rw [hctr_chk]; dsimp only [CallSpec.toCallContract]
    refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
    vc_steps
    have hco_chk : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]
      exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
    rw [hco_chk]; dsimp only; rw [fchk.pre_eq]
    refine ⟨⟨hlib, .ptr sb soff, rfl, Or.inr ⟨iw, hiw.toPreReset⟩⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu_chk, hos_chk, _, strm', hargs', hchk_disj⟩
    subst os_chk
    injection hargs' with hp'; subst hp'
    have hrv0 : rv_chk = .int .i32 0 := by
      rcases hchk_disj with ⟨hbad, _⟩ | ⟨_, hr⟩
      · cases hbad
      · exact hr
    subst hrv0
    have sh := sh.step_roExt (MemUnchanged.roExt hmu_chk)
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    -- 2. `state = (struct inflate_state FAR *)strm->state;`
    symheap_read
    dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
      vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, beq_self_eq_true, ↓reduceIte,
      Sem.assignOpToBin?, vcBindVal]
    refine ⟨by decide, rfl, Or.inr ⟨iw.stBid, 0, rfl⟩, ?_⟩
    rintro _ rfl
    -- 3. `if (state->wbits != state->reqbits) { ... }` — join via `vcStmtListGen_if_join`!
    let reqbBv : BVU32 := BitVec.ofNat IntKind.u32.bits reqbits0
    let wbitsBv : BVU32 := BitVec.ofNat IntKind.u32.bits wbits0
    let reqwBv : BV32 := BitVec.ofInt IntKind.i32.bits reqwrap0
    let winVal1 : Val := if wbits0 ≠ reqbits0 then .null else winVal0
    let freed1 : BlockId → Prop := fun x => wbits0 ≠ reqbits0 ∧ iw.win? = some x
    let vals1_init : FieldVals :=
      ((FieldVals.empty.set "state" (.ptr iw.stBid 0)).set "zfree" (.fnPtr "zcfree")).set "opaque" op0
    let vals2_join : FieldVals :=
      (((FieldVals.empty.set "reqwrap" (.int .i32 reqwBv)).set
        "reqbits" (.int .u32 reqbBv)).set
        "wbits" (.int .u32 reqbBv)).set "window" winVal1
    let regs_st : List (String × Val × CTy) :=
      [("state", .ptr iw.stBid 0, .ptr (.structTy "inflate_state")),
       ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]
    have hwbits_toNat : wbitsBv.toNat = wbits0 :=
      by simp [wbitsBv, IntKind.bits, Nat.mod_eq_of_lt hwbits_lt32]
    have hreqb_toNat : reqbBv.toNat = reqbits0 :=
      by simp [reqbBv, IntKind.bits, Nat.mod_eq_of_lt hreqb_lt32]
    have hreqb_cast : BitVec.ofInt 32 ((reqbits0 : Int) % 4294967296) = reqbBv := by
      have h1 : (reqbits0 : Int) % 4294967296 = (reqbits0 : Int) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [h1, BitVec.ofInt_natCast]; rfl
    refine vcStmtListGen_if_join
      (fun s' =>
        s'.regs = regs_st ∧ s'.stack = [] ∧ s'.os = os ∧
        SymHeap2 prog.tags m os s'.mem os
          sb soff zStreamSchema vals1_init []
          iw.stBid 0 inflateStateSchema vals2_join ["wbits", "window"]
          freed1) ?_ ?_
    · -- Condition `state->wbits != state->reqbits`
      rw [vcExprR_binary_mk]
      symheap_read; symheap_read
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.decay, CTy.intKind?, CTy.unqual]
      rw [show IntKind.usualArith .u32 .u32 = .u32 from rfl]
      dsimp only [IntKind.signed, IntKind.bits, Sem.ofIntCast, valIntNum]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcmp_eq : Sem.cmpOrd .ne
          ((BitVec.ofInt 32 ((BitVec.ofNat 32 wbits0).toNat : Int)).toNat : Int)
          ((BitVec.ofInt 32 ((BitVec.ofNat 32 reqbits0).toNat : Int)).toNat : Int) =
          decide (wbits0 ≠ reqbits0) := by
        simp only [Sem.cmpOrd, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hwbits_lt32, Nat.mod_eq_of_lt hreqb_lt32]
        by_cases hq : wbits0 = reqbits0 <;> simp [hq, bne_iff_ne, Int.ofNat_inj]
      refine ⟨trivial, ?_⟩
      rw [hcmp_eq]
      unfold vcBranch vcTruthy
      dsimp only
      refine ⟨fun htr => ?_, fun hfl => ?_⟩
      · have hwne : wbits0 ≠ reqbits0 := by
          by_cases hq : wbits0 = reqbits0
          · simp [hq] at htr
          · exact hq
        dsimp only [kJoinOf]
        -- Step block `{ if (state->window != Z_NULL) { ZFREE(...); state->window = Z_NULL; } state->wbits = state->reqbits; }`
        vc_step
        -- Split on `iw.win?` for `if (state->window != Z_NULL)`
        cases hwin_opt : iw.win? with
        | none =>
          have hwin0_null : winVal0 = .null := by simp [winVal0, hwin_opt]
          vc_step; symheap_read
          rw [hwin0_null]
          vc_steps
          refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
          -- `state->wbits = state->reqbits;`
          symheap_write; symheap_read; symheap_write; vc_step
          try dsimp only [SymState.exitBlock]
          have sh' := ((sh.congr_vals (fun _ _ _ hv => hv) (vals2' := vals2_join) (by
            intro f v _ hv
            simp only [vals2_join, winVal1, hwin0_null, ite_self, FieldVals.set] at hv ⊢
            by_cases h1 : f.name = "window"
            · simp [h1] at hv ⊢; exact hv
            · by_cases h2 : f.name = "wbits"
              · simp [h2, hreqb_cast] at hv ⊢; exact hv
              · by_cases h3 : f.name = "reqbits"
                · simp [h3] at hv ⊢; exact hv
                · by_cases h4 : f.name = "reqwrap"
                  · simp [h4] at hv ⊢; exact hv
                  · simp [h1, h2, h3, h4, FieldVals.empty] at hv)).widen_written
            (w1' := []) (w2' := ["wbits", "window"])
            (fun _ hk => hk) (by intro k hk; simp at hk ⊢; exact Or.inl hk)).widen_freed (freed2 := freed1)
            (fun x => ⟨False.elim, fun ⟨_, hbad⟩ => by simp [hwin_opt] at hbad⟩)
          exact ⟨rfl, sh'⟩
        | some wb =>
          have hwin0_ptr : winVal0 = .ptr wb 0 := by simp [winVal0, hwin_opt]
          have hwin_m := hwin_match
          simp only [hwin_opt] at hwin_m
          rcases hwin_m with ⟨_, _, _, wblk, hm_wb, hwk_wb, _, _⟩
          have hne_sb_wb : sb ≠ wb :=
            fun heq => hsb_not_own (heq ▸ by simp [InflateWitness.ownedList, hwin_opt])
          have hne_st_wb : iw.stBid ≠ wb := (hdisj_w wb hwin_opt).symm
          have hwb_cur : m_chk.blocks wb = some wblk := by
            have hnt : ¬ TouchesBlock
                [(sb, soff.toInt.toNat, soff.toInt.toNat + 112), (iw.stBid, 0, 8328)] wb := by
              rintro ⟨r, hr, hrb⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact hne_sb_wb hrb
              · exact hne_st_wb hrb
            exact (sh.eff.2.2.1 wb (by simp [hm_wb]) hnt id id).trans hm_wb
          vc_step; symheap_read
          rw [hwin0_ptr]
          vc_steps
          -- `ZFREE(strm, state->window);` = `(*((strm)->zfree))((strm)->opaque, (voidpf)(state->window));`
          refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
          rw [vcExprR_arrow_paren]
          symheap_read
          dsimp only [CTy.decay, CTy.unqual]
          change match (inflateResetSpecs h userExt).toContracts "zcfree" with
            | none => False
            | some spec => _
          rw [hctr_zcf]
          dsimp only [CallSpec.toCallContract]
          refine ⟨rfl, rfl, rfl, rfl, ?_⟩
          unfold vcCallArgs
          rw [vcExprR_arrow_paren]
          symheap_read
          unfold vcCallArgs
          vc_step; symheap_read
          rw [hwin0_ptr]
          vc_steps
          have hco_zcf : Sem.coerceCallArgs m_chk fzcf.paramTys fzcf.variadic
              [(op0, .ptr .void), (.ptr wb 0, .typedef "voidpf" (.ptr .void))] =
              some [op0, .ptr wb 0] := by
            have hp_zcf : fzcf.paramTys = [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] := rfl
            have hv_zcf : fzcf.variadic = false := rfl
            rw [hp_zcf, hv_zcf]
            rcases hop_ok with rfl | ⟨ob, ooff, rfl⟩ <;>
              simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
          rw [hco_zcf]; dsimp only
          have hpre_zcf : fzcf.pre m_chk os [op0, .ptr wb 0] :=
            ⟨op0, .ptr wb 0, rfl, hop_ok, Or.inr ⟨wb, wblk, rfl, hwb_cur, hwk_wb⟩⟩
          refine ⟨hpre_zcf, ?_⟩
          intro rv_zcf m_zcf os_zcf hpo_zcf
          rcases hpo_zcf with ⟨rfl, ⟨_, hzc_post⟩⟩
          rcases hzc_post with ⟨hbad, _⟩ | ⟨wb', _, hpeq, _, _, hnext_zcf, hnone_zcf, hoth_zcf⟩
          · cases hbad
          injection hpeq with hwb_eq _; subst hwb_eq
          have sh := (sh.step_freeHeap hne_sb_wb hne_st_wb hm_wb hwk_wb hwb_cur
            hnext_zcf hnone_zcf hoth_zcf).widen_freed (freed2 := freed1)
            (by intro x; simp only [freed1, hwne, hwin_opt, Option.some.injEq, ne_eq, not_false_eq_true, true_and, false_or]; exact eq_comm)
          -- `state->window = Z_NULL;`
          vc_step; symheap_write; vc_step
          symheap_write_null2 sh , "window" , ⟨"window", 88, .ptr (.int .u8), 8, 8⟩
          -- `state->wbits = state->reqbits;`
          vc_step; symheap_write; symheap_read; symheap_write; vc_steps
          try dsimp only [SymState.exitBlock]
          refine ⟨rfl, ?_⟩
          exact (sh.congr_vals (fun _ _ _ hv => hv) (vals2' := vals2_join) (by
            intro f v _ hv
            simp only [vals2_join, winVal1, hwne, ne_eq, not_false_eq_true, ↓reduceIte, FieldVals.set] at hv ⊢
            by_cases h1 : f.name = "window"
            · simp [h1] at hv ⊢; exact hv
            · by_cases h2 : f.name = "wbits"
              · simp [h2, hreqb_cast] at hv ⊢; exact hv
              · by_cases h3 : f.name = "reqbits"
                · simp [h3] at hv ⊢; exact hv
                · by_cases h4 : f.name = "reqwrap"
                  · simp [h4] at hv ⊢; exact hv
                  · simp [h1, h2, h3, h4, FieldVals.empty] at hv)).widen_written
            (w1' := []) (w2' := ["wbits", "window"])
            (fun _ hk => hk) (fun _ hk => hk)
      · -- Else (`wbits0 = reqbits0`): window untouched, `wbitsBv = reqbBv`, `freed1 = False`
        have hweq : wbits0 = reqbits0 := by
          by_cases hq : wbits0 = reqbits0
          · exact hq
          · exfalso; apply hfl; simp [hq, IntKind.bits]
        have hnwne : ¬ wbits0 ≠ reqbits0 := fun hne => hne hweq
        refine ⟨rfl, trivial, trivial, ?_⟩
        exact ((sh.congr_vals (fun _ _ _ hv => hv) (vals2' := vals2_join) (by
          intro f v _ hv
          simp only [vals2_join, winVal1, hweq, ne_eq, not_true_eq_false, ↓reduceIte,
            reqbBv, reqwBv, FieldVals.set] at hv ⊢
          by_cases h1 : f.name = "window"
          · simp [h1] at hv ⊢; exact hv
          · by_cases h2 : f.name = "wbits"
            · simp [h2] at hv ⊢; exact hv
            · by_cases h3 : f.name = "reqbits"
              · simp [h3] at hv ⊢; exact hv
              · by_cases h4 : f.name = "reqwrap"
                · simp [h4] at hv ⊢; exact hv
                · simp [h1, h2, h3, h4, FieldVals.empty] at hv)).widen_written
          (w1' := []) (w2' := ["wbits", "window"])
          (fun _ hk => hk) (by intro k hk; cases hk)).widen_freed
          (fun x => ⟨False.elim, fun ⟨hbad, _⟩ => hnwne hbad⟩)
    · -- Continuation after `if (state->wbits != state->reqbits)` — proved ONCE!
      rintro ⟨regs', stk', m_cur, os'⟩ ⟨rfl, rfl, hos', sh⟩
      dsimp only at hos' sh
      subst os'
      -- `state->wrap = state->reqwrap; state->wsize = 0; state->whave = 0; state->wnext = 0;`
      vc_step; symheap_write; symheap_read; symheap_write
      vc_step; symheap_write; vc_step; symheap_write
      vc_step; symheap_write; vc_step; symheap_write
      vc_step; symheap_write; vc_step; symheap_write
      -- Build `iw'` and prove `InflateStatePreResetInv prog.tags gEnv m_cur (.ptr sb soff) iw'`
      let iw' : InflateWitness :=
        if wbits0 ≠ reqbits0 then { stBid := iw.stBid, win? := none } else iw
      have hiw'_st : iw'.stBid = iw.stBid := by
        dsimp only [iw']
        split <;> rfl
      have hiw'_sub : ∀ b ∈ iw'.ownedList, b ∈ iw.ownedList := by
        intro b hb
        dsimp only [iw'] at hb
        split at hb
        · simp [InflateWitness.ownedList] at hb ⊢; exact Or.inl hb
        · exact hb
      have hfr1_own : ∀ b, freed1 b → b ∈ iw.ownedList := by
        rintro b ⟨_, hwb⟩; simp [InflateWitness.ownedList, hwb]
      have hoth_st1 : ∀ fld, fld ∉ (["wnext", "whave", "wsize", "wrap", "wbits", "window"] : List String) →
          readField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" fld =
            readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld :=
        fun fld hnot => sh.readField?_unchanged2 hcomp_i rfl hnot
      have hoth_nat1 : ∀ fld, fld ∉ (["wnext", "whave", "wsize", "wrap", "wbits", "window"] : List String) →
          readNatField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" fld =
            readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld := by
        intro fld hnot; unfold readNatField?; rw [hoth_st1 fld hnot]
      have hoth_int1 : ∀ fld, fld ∉ (["wnext", "whave", "wsize", "wrap", "wbits", "window"] : List String) →
          readIntField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" fld =
            readIntField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld := by
        intro fld hnot; unfold readIntField?; rw [hoth_st1 fld hnot]
      have hs1_unch1 : ∀ fld (fd : FieldDesc), zStreamSchema.field? fld = some fd →
          readField? prog.tags m_cur (.ptr sb soff) "z_stream_s" fld =
            readField? prog.tags m (.ptr sb soff) "z_stream_s" fld :=
        fun fld fd hf => sh.readField?_unchanged1_of_field rfl hf (by simp)
      have hst_blk_cur : HeapRwBlock m_cur iw'.stBid 8328 8 := by
        rw [hiw'_st]
        rcases hiw.1 with ⟨blk2, hb2, hk2, hp2, hsz2, hal2⟩
        obtain ⟨blk2', hb2', hmeta, _⟩ := sh.eff.2.2.2.1 iw.stBid blk2 hb2
          (Or.inl ⟨(iw.stBid, 0, 8328), .tail _ (.head _), rfl⟩) sh.notFreed2
        exact ⟨blk2', hb2', hmeta.2.2.2.1.trans hk2, hmeta.2.2.1.trans hp2,
          hmeta.1 ▸ hsz2, hmeta.2.1 ▸ hal2⟩
      have hreqw_toInt : reqwBv.toInt = reqwrap0 := by
        simp only [reqwBv, IntKind.bits, BitVec.toInt_ofInt]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      have hwrap_cur : readIntField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "wrap" = some reqwrap0 :=
        sh.s2.readIntField?_i32 (bv := BitVec.ofInt 32 reqwBv.toInt)
          (hz := by rw [hreqw_toInt, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega))
      have hwbits_cur : readNatField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "wbits" = some reqbits0 :=
        sh.s2.readNatField?_u32 (hn := hreqb_toNat)
      have hwsize_cur : readNatField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "wsize" = some 0 :=
        sh.s2.readNatField?_u32
      have hwhave_cur : readNatField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "whave" = some 0 :=
        sh.s2.readNatField?_u32
      have hwnext_cur : readNatField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "wnext" = some 0 :=
        sh.s2.readNatField?_u32
      have hpre_keep : InflateStatePreResetInv prog.tags gEnv m_cur (.ptr sb soff) iw' := by
        refine ⟨hst_blk_cur, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro wb hwb
          rw [hiw'_st]
          dsimp only [iw'] at hwb
          split at hwb
          · cases hwb
          · exact hdisj_w wb hwb
        · rw [hiw'_st]; exact (hs1_unch1 "state" _ (by zlib_schema_field_tac)).trans hs_st
        · exact (hs1_unch1 "zalloc" _ (by zlib_schema_field_tac)).trans hs_za
        · exact (hs1_unch1 "zfree" _ (by zlib_schema_field_tac)).trans hs_zf
        · exact ⟨op0, (hs1_unch1 "opaque" _ (by zlib_schema_field_tac)).trans hs_op, hop_ok⟩
        · rw [hiw'_st]; exact (hoth_st1 "strm" (by decide)).trans hstrm
        · rw [hiw'_st]; simpa [hoth_nat1 "mode" (by decide)] using hmode0
        · rw [hiw'_st]; exact ⟨reqwrap0, hwrap_cur, hreqw_lo, hreqw_hi, hreqw_ne4⟩
        · rw [hiw'_st]; exact ⟨reqwrap0, (hoth_int1 "reqwrap" (by decide)).trans hreqw_f,
            hreqw_lo, hreqw_hi, hreqw_ne4⟩
        · rw [hiw'_st]; simpa [hoth_nat1 "check" (by decide)] using hck0
        · rw [hiw'_st]
          refine ⟨reqbits0, reqbits0, 0, 0, 0, reqwrap0, reqwrap0,
            (hoth_nat1 "reqbits" (by decide)).trans hreqb_f, hwbits_cur,
            hwsize_cur, hwhave_cur, hwnext_cur, hwrap_cur,
            (hoth_int1 "reqwrap" (by decide)).trans hreqw_f,
            hreqb_ok, hreqb_ok, hreqw0_imp, hreqw0_imp, ?_⟩
          by_cases hq : wbits0 ≠ reqbits0
          · dsimp only [iw']; rw [ite_eq_left_of_eq_true _ _ (eq_true hq)]; dsimp only
            have hwin_cur : readField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "window" = some .null := by
              have h := sh.s2.readField?_eq (fld := "window") (v := winVal1)
              dsimp only [winVal1] at h; rw [ite_eq_left_of_eq_true _ _ (eq_true hq)] at h; exact h
            exact ⟨hwin_cur, rfl, rfl, rfl⟩
          · have hweq : wbits0 = reqbits0 := Classical.not_not.mp hq
            dsimp only [iw']; rw [ite_eq_right_of_eq_false _ _ (eq_false hq)]
            have hwin_cur : readField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "window" = some winVal0 := by
              have h := sh.s2.readField?_eq (fld := "window") (v := winVal1)
              dsimp only [winVal1] at h; rw [ite_eq_right_of_eq_false _ _ (eq_false hq)] at h; exact h
            cases hw : iw.win? with
            | none =>
              exact ⟨by simpa [winVal0, hw] using hwin_cur, rfl, rfl, rfl⟩
            | some wb =>
              rw [hw] at hwin_match
              rcases hwin_match with ⟨b1, b2, _, wblk, hm_wb, hwk, hwp, hwsz, hwal, _⟩
              have hne1 : wb ≠ sb :=
                fun heq => hsb_not_own (heq ▸ by simp [InflateWitness.ownedList, hw])
              have hne2 : wb ≠ iw.stBid := hdisj_w wb hw
              have hnt : ¬ TouchesBlock
                  [(sb, soff.toInt.toNat, soff.toInt.toNat + 112), (iw.stBid, 0, 8328)] wb := by
                rintro ⟨r, hr, hrb⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl
                · exact hne1 hrb.symm
                · exact hne2 hrb.symm
              have hwb_eq := sh.eff.2.2.1 wb (by simp [hm_wb]) hnt id (by simp [freed1, hq])
              exact ⟨hweq ▸ b1, hweq ▸ b2, by simpa [winVal0, hw] using hwin_cur,
                wblk, hwb_eq.trans hm_wb, hwk, hwp, hweq ▸ hwsz, hwal, Or.inl ⟨rfl, rfl, rfl⟩⟩
        · rw [hiw'_st]
          rcases hsc0 with ⟨le, off, ex, lb, db, nc, nl, nd, hv, was,
            r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩
          exact ⟨le, off, ex, lb, db, nc, nl, nd, hv, was,
            (hoth_nat1 "length" (by decide)).trans r1,
            (hoth_nat1 "offset" (by decide)).trans r2,
            (hoth_nat1 "extra" (by decide)).trans r3,
            (hoth_nat1 "lenbits" (by decide)).trans r4,
            (hoth_nat1 "distbits" (by decide)).trans r5,
            (hoth_nat1 "ncode" (by decide)).trans r6,
            (hoth_nat1 "nlen" (by decide)).trans r7,
            (hoth_nat1 "ndist" (by decide)).trans r8,
            (hoth_nat1 "have" (by decide)).trans r9,
            (hoth_nat1 "was" (by decide)).trans r10⟩
      -- Step `return inflateResetKeep(strm);`
      rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_call_mk]
      refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflateResetKeep ?_
      dsimp only [CTy.unqual]; rw [hctr_keep]; dsimp only [CallSpec.toCallContract]
      refine ⟨fkeep.sym_eq.symm, fkeep.retTy_eq.symm, by rw [fkeep.paramTys_eq], fkeep.variadic_eq.symm, ?_⟩
      dsimp only [regs_st]
      vc_steps
      have hco_keep : Sem.coerceCallArgs m_cur fkeep.spec.paramTys fkeep.spec.variadic
          [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
        rw [fkeep.paramTys_eq, fkeep.variadic_eq]
        exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
      rw [hco_keep]; dsimp only; rw [fkeep.pre_eq]
      refine ⟨⟨sh.libGlobalsOk hlib, .ptr sb soff, sb, soff, iw', rfl, rfl,
        sh.s1.toTypedCell, hpre_keep,
        fun hm => hsb_not_own (hiw'_sub sb hm),
        fun b hb => hfresh b (hiw'_sub b hb)⟩, ?_⟩
      intro rv_k m' os_k hpo_k
      rw [fkeep.post_eq] at hpo_k
      rcases hpo_k with ⟨rfl, hos_k, hlib', _, sb_k, so_k, iw_k, hargs_k, hsp_k,
        hiw_k_pre, hiw_k', htc', htin', htout', hacc', hsacc', h5f', hoth_k,
        hmode', hbits', hlast', hhead', hmsg', _, _, _, _, heff_k⟩
      subst os_k
      subst hsp_k; injection hargs_k with hp_k; injection hp_k with h1 h2; subst h1 h2
      -- Unify `iw_k = iw'`
      have hiw_k_eq : iw_k = iw' := hiw_k_pre.unique hpre_keep
      subst iw_k
      vc_steps
      -- Compose `sh.eff_range1_block2` (`m → m_cur`) with `heff_k` (`m_cur → m'`)!
      have heff_k' : LocalEffect m_cur m' os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
          (fun b => b = iw.stBid) (fun _ => False) (fun _ => False) := by
        simpa [hiw'_st] using heff_k
      have heff_tot : LocalEffect m m' os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
          (fun b => b = iw.stBid) (fun _ => False) freed1 :=
        (sh.eff_range1_block2).trans_range1_block2 heff_k'
      have hoth_k_nat : ∀ fld, fld ∉ inflateResetKeepWrittenState →
          readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" fld =
            readNatField? prog.tags m_cur (.ptr iw'.stBid 0) "inflate_state" fld := by
        intro fld hn; unfold readNatField?; rw [hoth_k fld hn]
      have hsacc_tot : StreamAccumulatorsInit prog.tags m (.ptr sb soff) →
          StreamAccumulatorsInit prog.tags m' (.ptr sb soff) := by
        intro hs0
        apply hsacc'
        rcases hs0 with ⟨⟨ti, hti⟩, ⟨to_, hto⟩, ⟨ad, had⟩, ⟨dt, hdt⟩⟩
        refine ⟨⟨ti, ?_⟩, ⟨to_, ?_⟩, ⟨ad, ?_⟩, ⟨dt, ?_⟩⟩
        · unfold readNatField? at hti ⊢; rwa [hs1_unch1 "total_in" _ (by zlib_schema_field_tac)]
        · unfold readNatField? at hto ⊢; rwa [hs1_unch1 "total_out" _ (by zlib_schema_field_tac)]
        · unfold readNatField? at had ⊢; rwa [hs1_unch1 "adler" _ (by zlib_schema_field_tac)]
        · unfold readIntField? at hdt ⊢; rwa [hs1_unch1 "data_type" _ (by zlib_schema_field_tac)]
      have hwin_disj :
          (iw'.win? = iw.win? ∧ ∀ b, ¬ freed1 b) ∨
          (iw'.win? = none ∧ (∀ w, iw.win? = some w → m'.blocks w = none) ∧
            (∀ b, freed1 b → iw.win? = some b)) := by
        by_cases hq : wbits0 ≠ reqbits0
        · right
          refine ⟨by simp [iw', hq],
            fun w hw => let ⟨_, _, _, hnone⟩ := heff_tot.2.2.2.2.1 w ⟨hq, hw⟩; hnone,
            fun b hb => hb.2⟩
        · left
          have hweq : wbits0 = reqbits0 := Classical.not_not.mp hq
          exact ⟨by simp [iw', hweq], fun b hb => hq hb.1⟩
      obtain ⟨stblk0, hstb0, hstk0, _⟩ := hiw.1
      have h0_so : 0 ≤ soff.toInt := (StructAt.inBounds sh.s1).1
      refine ⟨rfl, hlib', .ptr sb soff, rfl, Or.inr ⟨sb, soff, iw, iw', freed1, rfl, rfl,
        hiw, hiw_k', hiw'_st, hiw'_sub, hfr1_own, hwin_disj, htc', htin', htout', hacc', hsacc_tot,
        (fun fld hm => (h5f' fld hm).trans (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl <;>
            exact hs1_unch1 _ _ (by zlib_schema_field_tac))),
        hmode', hbits', hlast',
        (hoth_k_nat "wsize" (by decide)).trans (hiw'_st ▸ hwsize_cur),
        (hoth_k_nat "whave" (by decide)).trans (hiw'_st ▸ hwhave_cur),
        (hoth_k_nat "wnext" (by decide)).trans (hiw'_st ▸ hwnext_cur),
        hhead', hmsg',
        LocalEffect.to_preservesOutsideRange heff_tot hne_sb_st
          (fun hf => hsb_not_own (hfr1_own sb hf))
          (fun i hin => by
            rcases hin with ⟨r, hr, hrb, hlo, hhi⟩
            simp only [List.mem_singleton] at hr; subst hr; dsimp only at hlo hhi; omega),
        LocalEffect.to_framePreserved heff_tot
          (fun b _ hna => ⟨by rintro ⟨r, hr, hrb⟩; simp only [List.mem_singleton] at hr; subst hr; exact hna (Or.inl hrb.symm),
            fun h2 => hna (Or.inr (h2 ▸ by simp [InflateWitness.ownedList])),
            fun hf => hna (Or.inr (hfr1_own b hf))⟩)
          (fun _ _ _ => id),
        LocalEffect.to_stackPostPreserved_range1_heap2 heff_tot ⟨stblk0, hstb0, hstk0⟩,
        LocalEffect.to_noHeapLeak heff_tot (fun _ hf => False.elim hf),
        heff_tot⟩⟩

noncomputable def inflateResetSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateReset
      (InflateResetGenPre prog gEnv m0 os0) (FrozenInflateResetGenPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (inflateResetSpecs h userExt)
    inflateTU_fn_inflateReset inflateResetAnn
    (InflateResetGenPre prog gEnv m0 os0) (FrozenInflateResetGenPost prog gEnv m0 os0)
    h.prog_fns_inflateReset inflateResetAnn_erase
    (fun p hp => by simp [inflateTU_fn_inflateReset] at hp; subst hp; rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, strm0, rfl, hpre_or⟩ ⟨hos, _, strm1, hargs1, hpost_or⟩
      injection hargs1 with hp; subst hp; subst hos
      rcases hpost_or with ⟨rfl, _, hmu⟩ |
        ⟨sb, so, iw, _, freed, rfl, _, hiw_m, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heff⟩
      · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False),
          LocalEffect.of_roExt (MemUnchanged.roExt hmu),
          fun x _ => ⟨touchesBlock_nil x, id⟩⟩
      · rcases hpre_or with hbad | ⟨sb0, so0, iw0, hpt, ⟨_, _, sblk0, hpt2, hsb0, _⟩, hiw0, _⟩
        · cases hbad
        injection hpt with h1 h2; subst h1 h2; cases hpt2
        have hst_m := hiw_m.2.2.1
        rw [readField?_congr_block prog.tags (hslot.agree sb (hslot.not_mem_of_some hsb0)), hiw0.2.2.1] at hst_m
        injection hst_m with hp2; injection hp2 with hbid_eq _
        obtain ⟨stblk0, hstb0, _⟩ := hiw0.1
        refine ⟨_, _, _, _, heff, fun x hx => ⟨?_, ?_⟩⟩
        · rintro ⟨r, hr, hrx⟩; simp at hr; subst hr; rw [← hrx] at hx; exact hslot.not_mem_of_some hsb0 hx
        · intro heq; rw [heq, ← hbid_eq] at hx; exact hslot.not_mem_of_some hstb0 hx)
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks ⟨hos, hlib, strmPtr, hargs, hdisj⟩
      refine ⟨hos, LibGlobalsOk.congr_blocks hblks hlib, strmPtr, hargs, hdisj.imp
        (fun ⟨h1, h2, hmu⟩ => ⟨h1, h2, ⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩⟩)
        (fun ⟨sb, so, iw, iw', freed, hsp, hr, hiw, hiw', hsteq, hsub, hfr, hwd,
          htc, htin, htout, hacc, hsacc, h5f, hmode, hbits, hlast, hwz, hwh, hwn, hhd, hmsg, hpor, hfp, hsp_st, hnhl, heff⟩ => by
          subst hsp
          exact ⟨sb, so, iw, iw', freed, rfl, hr, hiw,
            InflateStateInv.congr_all_blocks hblks hiw', hsteq, hsub, hfr,
            hwd.imp id (fun ⟨h1, h2, h3⟩ => ⟨h1, fun w hw => (hblks w).trans (h2 w hw), h3⟩),
            typedCell_congr_blocks hblks htc,
            (readNatField?_congr_block prog.tags (hblks sb)).trans htin,
            (readNatField?_congr_block prog.tags (hblks sb)).trans htout,
            fun wrap hwr => InflateAccumulatorsInit.congr_block (hblks sb)
              (hacc wrap ((readIntField?_congr_block prog.tags (hblks iw'.stBid)).symm.trans hwr)),
            fun hs0 => StreamAccumulatorsInit.congr_block (hblks sb) (hsacc hs0),
            fun fld hm => (readField?_congr_block prog.tags (hblks sb)).trans (h5f fld hm),
            (readNatField?_congr_block prog.tags (hblks iw'.stBid)).trans hmode,
            (readNatField?_congr_block prog.tags (hblks iw'.stBid)).trans hbits,
            (readIntField?_congr_block prog.tags (hblks iw'.stBid)).trans hlast,
            (readNatField?_congr_block prog.tags (hblks iw'.stBid)).trans hwz,
            (readNatField?_congr_block prog.tags (hblks iw'.stBid)).trans hwh,
            (readNatField?_congr_block prog.tags (hblks iw'.stBid)).trans hwn,
            (readField?_congr_block prog.tags (hblks iw'.stBid)).trans hhd,
            (readField?_congr_block prog.tags (hblks sb)).trans hmsg,
            PreservesOutsideRange.congr_blocks_right hblks hpor,
            FramePreserved.congr_blocks_right hblks hfp,
            StackPostPreserved.congr_blocks_right hle hblks hsp_st,
            NoHeapLeak.congr_blocks_right hblks hnhl,
            heff.post_ext hle hblks⟩)⟩)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, strmPtr, rfl, hor⟩
      exact ⟨hslot.libGlobalsOk hlib, strmPtr, rfl, hor.imp id fun ⟨sb, so, iw, hsp, htc, hiw, hnot, hfr⟩ => by
        subst hsp
        rcases htc with ⟨_, _, sblk0, hpt, hsb0, hp0, hin0, hal0⟩
        cases hpt
        exact ⟨sb, so, iw, rfl,
          ⟨sb, so, sblk0, rfl, hslot.blocks_eq_of_some hsb0, hp0, hin0, hal0⟩,
          hslot.inflateStateInv (by simp [hsb0]) hiw, hnot, hfr⟩⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot hstk
        ⟨hlib_c, strm0, rfl, hpre_or⟩ ⟨rfl, hlib_a, strm1, hargs1, hpost_or⟩
      injection hargs1 with hp; subst hp
      refine ⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, strm0, rfl, ?_⟩
      rcases hpost_or with ⟨rfl, rfl, hmu⟩ |
        ⟨sb, so, iw, iw', freed, rfl, rfl, hiw_m, hiw'_a, hsteq, hsub, hfr, hwd,
          htc_a, htin, htout, hacc, hsacc, h5f, hmode, hbits, hlast, hwz, hwh, hwn, hhd, hmsg, hpor, _, _, hnhl, heff⟩
      · exact Or.inl ⟨rfl, rfl, hslot.drop_memBlocksUnchanged hmu⟩
      · rcases hpre_or with hbad | ⟨sb0, so0, iw0, hpt, ⟨_, _, sblk0, hpt2, hsb0, _⟩, hiw0, _⟩
        · cases hbad
        injection hpt with h1 h2; subst h1 h2; cases hpt2
        have hnot_sb := hslot.not_mem_of_some hsb0
        have hiw0_m := hslot.inflateStateInv (by simp [hsb0]) hiw0
        have hiw_eq : iw = iw0 := hiw_m.toPreReset.unique hiw0_m.toPreReset
        subst iw
        obtain ⟨stblk0, hstb0, hstk0, _⟩ := hiw0.1
        have hnot_st : iw'.stBid ∉ bs := hsteq ▸ hslot.not_mem_of_some hstb0
        have hdsb := dropBlks_blocks_not_mem m_after bs hnot_sb
        have hdst := dropBlks_blocks_not_mem m_after bs hnot_st
        have heff_d := heff.post_drop hslot (fun b hb hf =>
          hslot.not_mem_of_some (hiw0.owned_heap b (hfr b hf)).choose_spec.1 hb)
        have htc_d : TypedCell prog.tags (dropBlks m_after bs) (.ptr sb so) (.structTy "z_stream_s") := by
          rcases htc_a with ⟨_, _, sblk_a, hpt_a, hsb_a, hp_a, hin_a, hal_a⟩
          cases hpt_a
          exact ⟨sb, so, sblk_a, rfl, hdsb.trans hsb_a, hp_a, hin_a, hal_a⟩
        exact Or.inr ⟨sb, so, iw0, iw', freed, rfl, rfl, hiw0,
          hslot.drop_inflateStateInv hstk hnot_sb hiw'_a, hsteq, hsub, hfr,
          hwd.imp id (fun ⟨h1, h2, h3⟩ => ⟨h1, fun w hw => by
            have hnw : w ∉ bs := hslot.not_mem_of_some
              (hiw0.owned_heap w (by simp [InflateWitness.ownedList, hw])).choose_spec.1
            exact (dropBlks_blocks_not_mem m_after bs hnw).trans (h2 w hw), h3⟩),
          htc_d,
          (readNatField?_congr_block prog.tags hdsb).trans htin,
          (readNatField?_congr_block prog.tags hdsb).trans htout,
          fun wrap hwr => InflateAccumulatorsInit.congr_block hdsb
            (hacc wrap ((readIntField?_congr_block prog.tags hdst).symm.trans hwr)),
          fun hs0 => StreamAccumulatorsInit.congr_block hdsb
            (hsacc (StreamAccumulatorsInit.congr_block (hslot.agree sb hnot_sb) hs0)),
          fun fld hm => (readField?_congr_block prog.tags hdsb).trans
            ((h5f fld hm).trans (readField?_congr_block prog.tags (hslot.agree sb hnot_sb))),
          (readNatField?_congr_block prog.tags hdst).trans hmode,
          (readNatField?_congr_block prog.tags hdst).trans hbits,
          (readIntField?_congr_block prog.tags hdst).trans hlast,
          (readNatField?_congr_block prog.tags hdst).trans hwz,
          (readNatField?_congr_block prog.tags hdst).trans hwh,
          (readNatField?_congr_block prog.tags hdst).trans hwn,
          (readField?_congr_block prog.tags hdst).trans hhd,
          (readField?_congr_block prog.tags hdsb).trans hmsg,
          hslot.drop_preservesOutsideRange hnot_sb hpor,
          LocalEffect.to_framePreserved heff_d
            (fun b _ hna => ⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hna (Or.inl hrb.symm),
              fun h2 => hna (Or.inr (h2 ▸ by simp [InflateWitness.ownedList])),
              fun hf => hna (Or.inr (hfr b hf))⟩)
            (fun _ _ _ => id),
          LocalEffect.to_stackPostPreserved_range1_heap2 heff_d ⟨stblk0, hstb0, hstk0⟩,
          hslot.drop_noHeapLeak hnhl,
          heff_d⟩)
    (inflateReset_vcFn h userExt)

theorem inflateReset_export_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (inflateResetSpecs h userExt)
      inflateTU_fn_inflateReset inflateResetAnn
      (InflateResetPre prog gEnv m0 os0) (FrozenInflateResetPost prog gEnv m0 os0) := by
  rintro m os args hlen hvt ⟨hlib, _, sb0, so0, iw0, rfl, rfl, htc, hiw0, hsb_not, hfresh⟩
  have hpre_g : InflateResetGenPre prog gEnv m0 os0 m os [.ptr sb0 so0] :=
    ⟨hlib, .ptr sb0 so0, rfl, Or.inr ⟨sb0, so0, iw0, rfl, htc, hiw0, hsb_not, hfresh⟩⟩
  have hg := inflateReset_vcFn h userExt m os [.ptr sb0 so0] hlen hvt hpre_g
  rw [vcStmt_eq_vcStmtGen] at hg ⊢
  refine vcStmtGen_mono ?_ hg
  have himp : ∀ rv m' os',
      FrozenInflateResetGenPost prog gEnv m0 os0 m os [.ptr sb0 so0] rv m' os' →
      FrozenInflateResetPost prog gEnv m0 os0 m os [.ptr sb0 so0] rv m' os' := by
    rintro rv m' os' ⟨rfl, hlib', strmPtr, hargs, hor⟩
    injection hargs with hp; subst hp
    rcases hor with ⟨hbad, _⟩ |
      ⟨sb, so, iw, iw', freed, hsp, rfl, hiw, hiw', hsteq, _, _, hwd, _, htin, htout,
        hacc, hsacc, h5f, hmode, hbits, hlast, hwz, hwh, hwn, hhd, hmsg, hpor, hfp, hsp_st, hnhl, heff⟩
    · cases hbad
    injection hsp with h1 h2; subst h1 h2
    have hiw_eq : iw = iw0 := hiw.toPreReset.unique hiw0.toPreReset
    subst iw
    have hwin_post : iw'.win? = iw0.win? ∨ (iw'.win? = none ∧ ∀ w, iw0.win? = some w → m'.blocks w = none) :=
      hwd.imp (·.1) (fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩)
    have hfr_post : ∀ b, freed b → iw0.win? = some b ∧ iw'.win? = none := by
      intro b hfb
      rcases hwd with ⟨_, hnf⟩ | ⟨h1, _, h3⟩
      · exact False.elim (hnf b hfb)
      · exact ⟨h3 b hfb, h1⟩
    have hnhl' : NoHeapLeak m m' (fun b => b ∈ iw'.ownedList) :=
      fun b blk hsome hk => (hnhl b blk hsome hk).imp id False.elim
    exact ⟨⟨rfl, rfl, hlib', .ptr sb0 so0, sb0, so0, iw0, iw', rfl, rfl, hiw0, hsteq, hwin_post,
      hiw', htin, htout, hacc, hsacc,
      fun fld hm => h5f fld (List.mem_cons_of_mem _ hm),
      hmode, hbits, hlast, hwz, hwh, hwn, hhd, hmsg, hpor, hfp, hsp_st, hnhl'⟩,
      sb0, so0, iw0, iw', freed, rfl, hiw0, hsteq, hwin_post, hfr_post, heff⟩
  refine ⟨fun s' hp => by
      dsimp only [fnEntryPost, inflateTU_fn_inflateReset, CTy.isVoid] at hp ⊢
      exact himp _ _ _ hp,
    fun _ hp => hp, fun _ hp => hp, himp, fun _ _ hp => hp⟩

/-- Exact `FrozenInflateExportSpecs.inflateReset` instance (`InflateResetPre` / `FrozenInflateResetPost`). -/
noncomputable def inflateResetExportSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateReset
      (InflateResetPre prog gEnv m0 os0) (FrozenInflateResetPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (inflateResetSpecs h userExt)
    inflateTU_fn_inflateReset inflateResetAnn
    (InflateResetPre prog gEnv m0 os0) (FrozenInflateResetPost prog gEnv m0 os0)
    h.prog_fns_inflateReset inflateResetAnn_erase
    (fun p hp => by simp [inflateTU_fn_inflateReset] at hp; subst hp; rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, _, sb0, so0, iw0, rfl, rfl, ⟨_, _, sblk0, hpt, hsb0, _⟩, hiw0, _⟩
        ⟨_, sb, so, iw, _, freed, hargs, hiw_m, _, _, _, heff⟩
      injection hpt with h1 h2; subst h1 h2
      injection hargs with hp; injection hp with h1 h2; subst h1 h2
      have hst_m := hiw_m.2.2.1
      rw [readField?_congr_block prog.tags (hslot.agree sb0 (hslot.not_mem_of_some hsb0)), hiw0.2.2.1] at hst_m
      injection hst_m with hp2; injection hp2 with hbid_eq _
      obtain ⟨stblk0, hstb0, _⟩ := hiw0.1
      refine ⟨_, _, _, _, heff, fun x hx => ⟨?_, ?_⟩⟩
      · rintro ⟨r, hr, hrx⟩; simp at hr; subst hr; rw [← hrx] at hx; exact hslot.not_mem_of_some hsb0 hx
      · intro heq; rw [heq, ← hbid_eq] at hx; exact hslot.not_mem_of_some hstb0 hx)
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks
        ⟨⟨rfl, rfl, hlib, _, sb, so, iw, iw', rfl, rfl, hiw, hsteq, hwp, hiw', htin, htout,
          hacc, hsacc, h4f, hmode, hbits, hlast, hwz, hwh, hwn, hhd, hmsg, hpor, hfp, hsp_st, hnhl⟩,
         sb2, so2, iw2, iw2', freed, hargs2, hiw2, hsteq2, hwp2, hfr2, heff⟩
      exact ⟨⟨rfl, rfl, LibGlobalsOk.congr_blocks hblks hlib, _, sb, so, iw, iw', rfl, rfl, hiw, hsteq,
        hwp.imp id (fun ⟨h1, h2⟩ => ⟨h1, fun w hw => (hblks w).trans (h2 w hw)⟩),
        InflateStateInv.congr_all_blocks hblks hiw',
        (readNatField?_congr_block prog.tags (hblks sb)).trans htin,
        (readNatField?_congr_block prog.tags (hblks sb)).trans htout,
        fun wrap hwr => InflateAccumulatorsInit.congr_block (hblks sb)
          (hacc wrap ((readIntField?_congr_block prog.tags (hblks iw'.stBid)).symm.trans hwr)),
        fun hs0 => StreamAccumulatorsInit.congr_block (hblks sb) (hsacc hs0),
        fun fld hm => (readField?_congr_block prog.tags (hblks sb)).trans (h4f fld hm),
        (readNatField?_congr_block prog.tags (hblks iw'.stBid)).trans hmode,
        (readNatField?_congr_block prog.tags (hblks iw'.stBid)).trans hbits,
        (readIntField?_congr_block prog.tags (hblks iw'.stBid)).trans hlast,
        (readNatField?_congr_block prog.tags (hblks iw'.stBid)).trans hwz,
        (readNatField?_congr_block prog.tags (hblks iw'.stBid)).trans hwh,
        (readNatField?_congr_block prog.tags (hblks iw'.stBid)).trans hwn,
        (readField?_congr_block prog.tags (hblks iw'.stBid)).trans hhd,
        (readField?_congr_block prog.tags (hblks sb)).trans hmsg,
        PreservesOutsideRange.congr_blocks_right hblks hpor,
        FramePreserved.congr_blocks_right hblks hfp,
        StackPostPreserved.congr_blocks_right hle hblks hsp_st,
        NoHeapLeak.congr_blocks_right hblks hnhl⟩,
        sb2, so2, iw2, iw2', freed, hargs2, hiw2, hsteq2,
        hwp2.imp id (fun ⟨h1, h2⟩ => ⟨h1, fun w hw => (hblks w).trans (h2 w hw)⟩),
        hfr2, heff.post_ext hle hblks⟩)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, _, sb, so, iw, rfl, rfl, htc, hiw, hsb_not, hfresh⟩
      rcases htc with ⟨_, _, sblk0, hpt, hsb0, hp0, hin0, hal0⟩
      cases hpt
      exact ⟨hslot.libGlobalsOk hlib, _, sb, so, iw, rfl, rfl,
        ⟨sb, so, sblk0, rfl, hslot.blocks_eq_of_some hsb0, hp0, hin0, hal0⟩,
        hslot.inflateStateInv (by simp [hsb0]) hiw, hsb_not, hfresh⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot hstk
        ⟨hlib_c, _, sb0, so0, iw0, rfl, rfl, ⟨_, _, sblk0, hpt, hsb0, _⟩, hiw0, _⟩
        ⟨⟨rfl, rfl, hlib_a, _, sb, so, iw, iw', hargs, hsp, hiw_m, hsteq, hwp, hiw'_a,
          htin, htout, hacc, hsacc, h4f, hmode, hbits, hlast, hwz, hwh, hwn, hhd, hmsg, hpor, _, _, hnhl⟩,
         sb2, so2, iw2, iw2', freed, hargs2, hiw2_m, hsteq2, hwp2, hfr2, heff⟩
      subst hsp; injection hpt with h1 h2; subst h1 h2
      injection hargs with hp; injection hp with h1 h2; subst h1 h2
      injection hargs2 with hp2; injection hp2 with h1 h2; subst h1 h2
      have hnot_sb := hslot.not_mem_of_some hsb0
      have hiw0_m := hslot.inflateStateInv (by simp [hsb0]) hiw0
      have h1 : iw = iw0 := hiw_m.toPreReset.unique hiw0_m.toPreReset
      have h2 : iw2 = iw0 := hiw2_m.toPreReset.unique hiw0_m.toPreReset
      subst iw iw2
      obtain ⟨stblk0, hstb0, hstk0, _⟩ := hiw0.1
      have hnot_st : iw'.stBid ∉ bs := hsteq ▸ hslot.not_mem_of_some hstb0
      have hdsb := dropBlks_blocks_not_mem m_after bs hnot_sb
      have hdst := dropBlks_blocks_not_mem m_after bs hnot_st
      have heff_d := heff.post_drop hslot (fun b hb hf =>
        hslot.not_mem_of_some (hiw0.owned_heap b (by simp [InflateWitness.ownedList, (hfr2 b hf).1])).choose_spec.1 hb)
      have hwp_d : iw'.win? = iw0.win? ∨ (iw'.win? = none ∧ ∀ w, iw0.win? = some w → (dropBlks m_after bs).blocks w = none) :=
        hwp.imp id (fun ⟨hn, h2⟩ => ⟨hn, fun w hw => by
          have hnw : w ∉ bs := hslot.not_mem_of_some
            (hiw0.owned_heap w (by simp [InflateWitness.ownedList, hw])).choose_spec.1
          exact (dropBlks_blocks_not_mem m_after bs hnw).trans (h2 w hw)⟩)
      have hwp2_d : iw2'.win? = iw0.win? ∨ (iw2'.win? = none ∧ ∀ w, iw0.win? = some w → (dropBlks m_after bs).blocks w = none) :=
        hwp2.imp id (fun ⟨hn, h2⟩ => ⟨hn, fun w hw => by
          have hnw : w ∉ bs := hslot.not_mem_of_some
            (hiw0.owned_heap w (by simp [InflateWitness.ownedList, hw])).choose_spec.1
          exact (dropBlks_blocks_not_mem m_after bs hnw).trans (h2 w hw)⟩)
      exact ⟨⟨rfl, rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, _, sb0, so0, iw0, iw', rfl, rfl, hiw0,
        hsteq, hwp_d, hslot.drop_inflateStateInv hstk hnot_sb hiw'_a,
        (readNatField?_congr_block prog.tags hdsb).trans htin,
        (readNatField?_congr_block prog.tags hdsb).trans htout,
        fun wrap hwr => InflateAccumulatorsInit.congr_block hdsb
          (hacc wrap ((readIntField?_congr_block prog.tags hdst).symm.trans hwr)),
        fun hs0 => StreamAccumulatorsInit.congr_block hdsb
          (hsacc (StreamAccumulatorsInit.congr_block (hslot.agree sb0 hnot_sb) hs0)),
        fun fld hm => (readField?_congr_block prog.tags hdsb).trans
          ((h4f fld hm).trans (readField?_congr_block prog.tags (hslot.agree sb0 hnot_sb))),
        (readNatField?_congr_block prog.tags hdst).trans hmode,
        (readNatField?_congr_block prog.tags hdst).trans hbits,
        (readIntField?_congr_block prog.tags hdst).trans hlast,
        (readNatField?_congr_block prog.tags hdst).trans hwz,
        (readNatField?_congr_block prog.tags hdst).trans hwh,
        (readNatField?_congr_block prog.tags hdst).trans hwn,
        (readField?_congr_block prog.tags hdst).trans hhd,
        (readField?_congr_block prog.tags hdsb).trans hmsg,
        hslot.drop_preservesOutsideRange hnot_sb hpor,
        LocalEffect.to_framePreserved heff_d
          (fun b _ hna => ⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hna (Or.inl hrb.symm),
            fun h2 => hna (Or.inr (h2 ▸ by simp [InflateWitness.ownedList])),
            fun hf => hna (Or.inr (by simp [InflateWitness.ownedList, (hfr2 b hf).1]))⟩)
          (fun _ _ _ => id),
        LocalEffect.to_stackPostPreserved_range1_heap2 heff_d ⟨stblk0, hstb0, hstk0⟩,
        hslot.drop_noHeapLeak hnhl⟩,
        sb0, so0, iw0, iw2', freed, rfl, hiw0, hsteq2, hwp2_d, hfr2, heff_d⟩)
    (inflateReset_export_vcFn h userExt)

/-- End-to-end public API safety (`ContractSafe`) for `Zlib.Inflate.inflateReset_contract`
directly against the unified whole-library invariant `ZlibInv`! -/
theorem inflateReset_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Inflate.inflateReset_contract := by
  refine (inflateResetSpec h userExt).to_contractSafe_inv
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_inflateReset rfl
    (fun p hp => by simp [inflateTU_fn_inflateReset] at hp; subst hp; simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hInv hcp hawt => by
      obtain ⟨strm, rfl, _⟩ := argsWellTyped_1 hawt
      refine ⟨hInv.toLibGlobalsOk, strm, rfl, ?_⟩
      rcases hcp with rfl | ⟨⟨sb, so, rfl, hhas⟩, htc, hdisj⟩
      · exact Or.inl rfl
      · obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hkind, hsw_inv, hnot_sb, hsw_own, hfresh⟩ :=
          hInv.lookup_stream hhas
        cases sw with
        | deflate _ | inflateBack _ => cases hkind
        | inflate iw =>
          exact Or.inr ⟨sb, so, iw, rfl, htc, hsw_inv,
            fun hm => hnot_sb (hsw_own sb hm), hfresh⟩)
    (fun v owned m os args ret m' os' hInv hcp hawt hpo => ?_)
  obtain ⟨strm, rfl, _⟩ := argsWellTyped_1 hawt
  rcases hpo with ⟨hos_eq, _, strm1, hargs1, hpost_or⟩
  subst os'
  injection hargs1 with hp; subst hp
  rcases hpost_or with ⟨rfl, rfl, hmu⟩ |
    ⟨sb, so, iw, iw', freed, rfl, rfl, hiw, hiw', hsteq, hsub, hfr, hwd,
      htc', htin', htout', _, _, h5f, _, _, _, hwz, _, _, hhd, _, _, _, _, _, heff⟩
  · -- `strm == Z_NULL` -> returns `-2 ≠ 0`, `MemBlocksUnchanged`
    let r_err : BV32 := BitVec.ofInt IntKind.i32.bits (-2)
    refine ⟨.int .i32 r_err, C99.Proof.castVal_int_self m' .i32 r_err,
      [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect (LocalEffect.of_roExt (MemUnchanged.roExt hmu)),
      (fun b _ htm => by
        rcases htm with ht | hf | hf
        · exact False.elim (touchesBlock_nil b ht)
        · exact False.elim hf
        · exact False.elim hf),
      (fun _ hf => False.elim hf),
      ownershipStep_same,
      by simp only [Zlib.Inflate.inflateReset_contract, r_err]; exact ⟨trivial, Or.inl (by decide)⟩,
      hInv.roExt (MemUnchanged.roExt hmu),
      fun _ => ⟨(fun _ h => by cases h), (fun _ h => h.elim), (fun _ h => h.elim)⟩⟩
  · -- Live `STREAM_INFLATE` stream reset -> returns `0`, `StreamResetPost` + `ZlibInv`!
    rcases hcp with hbad | ⟨⟨sb', so', hzp, hhas⟩, htc0, hdisj0⟩
    · cases hbad
    injection hzp with h1 h2; subst h1 h2
    have hsb_not_own : ¬ owned sb := hdisj0 sb rfl
    have hso0 : 0 ≤ so.toInt := by
      rcases htc0 with ⟨_, _, _, hpt, _, _, hin, _⟩; cases hpt; exact (inBounds_iff.mp hin).1
    obtain ⟨_, _, sw0, _, _, _, _, _, _, _, _, hk0, hsw0_inv, _, hsw0_own, _⟩ :=
      hInv.lookup_stream hhas
    have hiw_own : ∀ b ∈ iw.ownedList, owned b := by
      cases sw0 with
      | deflate _ | inflateBack _ => cases hk0
      | inflate iw0 =>
        dsimp only [StreamStateInv] at hsw0_inv
        have hiw_eq : iw = iw0 :=
          (InflateStateInv.toPreReset hiw).unique (InflateStateInv.toPreReset hsw0_inv)
        subst iw
        exact hsw0_own
    have heff0 : LocalEffect m m' os os [(sb, so.toInt.toNat, so.toInt.toNat + 112)] (fun b => b = iw.stBid) (fun _ => False) freed := by
      simpa using heff
    have retained := inflate_owned_retained (gone := fun b => m'.blocks b = none) hsteq
      (fun w hw => hwd.elim (fun h => Or.inr (h.1.trans hw)) (fun h => Or.inl (h.2.1 w hw)))
    obtain ⟨owned', _, hownf, hInv'⟩ :=
      ZlibInv.update_inflate_stream hInv hhas htc0 hsb_not_own
        hiw.2.2.1 hiw hiw' hsteq hsub hfr retained heff0
    have hne_sb_st : sb ≠ iw'.stBid :=
      fun heq => hsb_not_own (hiw_own sb (heq ▸ hsteq.symm ▸ by simp [InflateWitness.ownedList]))
    have hsrp : StreamResetPost prog.tags m m' (.ptr sb so) false :=
      ⟨htc', htin', htout', h5f, iw'.stBid,
        by simp [PtrBlock, hne_sb_st],
        hiw'.2.2.1,
        ⟨hhd, hwz⟩⟩
    refine ⟨.int .i32 0, C99.Proof.castVal_int_self m' .i32 0,
      [(sb, so.toInt.toNat, so.toInt.toNat + 112)], (fun b => b = iw.stBid), (fun _ => False), freed, owned', v,
      LocalEffect.to_osLocalEffect heff0,
      (fun b _ htm => by
        rcases htm with ⟨r, hr, hrb⟩ | rfl | hfb
        · simp at hr; subst hr; subst hrb
          exact Or.inr (Or.inr (Or.inl ⟨.ptr sb so, .head _, rfl⟩))
        · exact Or.inl (hiw_own iw.stBid (by simp [InflateWitness.ownedList]))
        · exact Or.inl (hiw_own b (hfr b hfb))),
      (fun _ hf => False.elim hf),
      hownf,
      by simp [Zlib.Inflate.inflateReset_contract]; exact Or.inr hsrp,
      hInv',
      fun _ => ⟨fun rg hrg => by simp only [List.mem_singleton] at hrg; subst hrg; exact Or.inl ⟨sb, so, rfl, hso0, rfl, rfl, rfl⟩,
        fun b hb => Or.inl (hb ▸ hiw_own iw.stBid (by simp [InflateWitness.ownedList])),
        fun b hb => hiw_own b (hfr b hb)⟩⟩

end Zlib.Proof.InflateReset
