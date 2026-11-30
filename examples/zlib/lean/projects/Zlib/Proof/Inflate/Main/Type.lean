import Zlib.Proof.Inflate.Main.Term

/-!
# `Zlib.Proof.InflateMainType` — Building Blocks of the `TYPE` / `TYPEDO` Cases

* `vc_set_mode_named`: `state->mode = NAME;` for the mode names used by TYPE/TYPEDO/STORED.
* `vc_if_last`: `if (state->last) { BYTEBITS(); state->mode = CHECK; break; }` (item 70).
* `vc_if_flush_goto`: `if (flush == Z_BLOCK || flush == Z_TREES) goto inf_leave;` (item 68).
* `vc_set_last` (item 72, via `vc_st_set_e` + `vc_bits_reg`), `vc_set_mode_mut` /
  `vc_set_mode_named_mut` (mode stores exporting `MemMutRange … 8 12`, needed by
  `InflateStateInv.of_mode`), `vc_msg_bad_nobreak` (TYPE `default:` arm).
* `ifTypedoAnn` (+ `erase_ifTypedoAnn` by `rfl`): annotated TYPEDO list with the `NEEDBITS(3)`
  loop annotation; `ifTypeInnerSwitch` (+ `erase_ifTypeInnerSwitch`), `ifInner_tgt0..3`,
  `vc_typedo_switch` (arms 0/2/3 proved; arm 1 = `hfixed`).

Proved at list level: `vc_typedo` (items 70..76) and `vc_type` (68..), with the `inflate_fixed`
arm as the obligation `IfTypeFixedArm` (now proved in `InflateMainFixed.if_fixed_arm` from the
contract-entry hypothesis `IfHasContract … inflate_fixed …`) and posts handed to the caller
(`IfSwOut`). Loop-step lifting: `InflateMainTypeStep.if_step_typedo` / `if_step_type` (proved).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (u8ConstPtrTy strmParamTy infStatePtrTy exitBlock_same_len annotateInfbackListAux
  vcStmtGen_doWhileZero)

set_option maxRecDepth 200000

theorem ifCtx_baseEnv_lookup_none (ctx : IfCtx) (x : String) (hx : x ≠ "order")
    (hg : ctx.gEnv.lookup x = none) : ctx.baseEnv.lookup x = none := by
  simp only [IfCtx.baseEnv, List.cons_append, List.nil_append]
  rw [lookup_cons_ne _ hx]
  exact hg

/-- `state->mode = NAME;` for the named modes of TYPE/TYPEDO/STORED/COPY. -/
theorem vc_set_mode_named {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {name : String} {mv : Nat}
    (hname : (name = "CHECK" ∧ mv = 16206) ∨ (name = "STORED" ∧ mv = 16193) ∨
      (name = "TABLE" ∧ mv = 16196) ∨ (name = "LEN_" ∧ mv = 16199) ∨ (name = "BAD" ∧ mv = 16209) ∨
      (name = "TYPEDO" ∧ mv = 16192))
    (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s',
      IfCore ctx rv { sf with mode := BitVec.ofNat 32 mv } sv s' →
      s'.os = s.os →
      (∀ b, b ≠ ctx.iw.stBid → s'.mem.blocks b = s.mem.blocks b) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") "mode") (.var name))) := by
  rcases hname with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact vc_set_mode hc rfl rfl
      (ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_CHECK) (by decide) hk
  · exact vc_set_mode hc rfl rfl
      (ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_STORED) (by decide) hk
  · exact vc_set_mode hc rfl rfl
      (ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_TABLE) (by decide) hk
  · exact vc_set_mode hc rfl rfl
      (ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_LEN_) (by decide) hk
  · exact vc_set_mode hc rfl rfl
      (ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_BAD) (by decide) hk
  · exact vc_set_mode hc rfl rfl
      (ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_TYPEDO) (by decide) hk

/-- `vc_set_mode` exporting the written range `state[8, 12)`. -/
theorem vc_set_mode_mut {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {name : String} {mv : Nat}
    (hc : IfCore ctx rv sf sv s)
    (hlu_r : (mkIfRegs ctx rv).lookup name = none)
    (hlu_s : ctx.stkEnv.lookup name = none)
    (hlu_g : ctx.baseEnv.lookup name = none)
    (henum : Sem.enumConst? ctx.prog.tags name = some (mv : Int))
    (_hmv : mv < 2 ^ 31)
    (hk : ∀ s',
      IfCore ctx rv { sf with mode := BitVec.ofNat 32 mv } sv s' →
      s'.os = s.os →
      s'.regs = s.regs → s'.stack = s.stack →
      MemMutRange s.mem s'.mem ctx.iw.stBid 8 (8 + 4) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") "mode") (.var name))) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl_mode : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "mode" =
      some (8, .typedef "inflate_mode" (.int .u32)) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "mode" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_mode]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_var_mk, hlu_r, vcVarCont_none]
  rw [hlu_s, hlu_g, henum]
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?, vcCast, vcPureCast?, CTy.unqual,
    CTy.isVoid, CTy.intKind?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum,
    Sem.ofIntCast]
  have h8 : Int64.ofInt ((0 : Int64).toInt + (8 : Nat)) = 8 := rfl
  rw [h8]
  have hbv : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (mv : Int)).toInt =
      BitVec.ofNat 32 mv := by
    change BitVec.ofInt 32 (BitVec.ofInt 32 (mv : Int)).toInt = BitVec.ofNat 32 mv
    rw [BitVec.ofInt_toInt, BitVec.ofInt_natCast]
  rw [hbv]
  have hmeta := hc.base.st_meta
  obtain ⟨stblk2, hstb2, _⟩ := id hmeta
  have hsz_m : sizeofTy ctx.prog.tags (.typedef "inflate_mode" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have hal_m : alignofTy ctx.prog.tags (.typedef "inflate_mode" (.int .u32)) = 4 := by
    rw [← alignofTy_unqual]; exact alignofTy_int _ _
  obtain ⟨m3, hwr_mode, hrd_mode, hmut_mode⟩ :=
    writeVal_st_scalar (m := m) hmeta 8 (.typedef "inflate_mode" (.int .u32))
      (.int .u32 (BitVec.ofNat 32 mv)) (by rw [hsz_m]; decide)
      ⟨2, by rw [hal_m]⟩ (by rw [hal_m]) rfl ⟨_, rfl⟩
  rw [hsz_m] at hmut_mode
  refine ⟨⟨stblk2, hstb2⟩, (fun _ hp => by cases hp), ⟨_, rfl⟩, ?_⟩
  change Sem.writeVal m ctx.iw.stBid 8 (.typedef "inflate_mode" (.int .u32))
    (.int .u32 (BitVec.ofNat 32 mv)) = some m3 at hwr_mode
  rw [hwr_mode]
  try dsimp only
  have hrd_u32 : Sem.readVal ctx.prog.tags m3 ctx.iw.stBid (Int64.ofNat 8) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 mv)) := by
    simpa [Sem.readVal, CTy.unqual] using hrd_mode
  have hsf3 : IfStateAt ctx m3 { sf with mode := BitVec.ofNat 32 mv } :=
    IfStateAt.write1 (sf' := { sf with mode := BitVec.ofNat 32 mv }) (off := 8) (sz := 4)
      hc.state_at hmeta hmut_mode hrd_u32
      (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
  have hc3 := hc.step_st_mut hmut_mode hsf3
  exact hk _ hc3 rfl rfl rfl hmut_mode

/-- `vc_set_mode_named` exporting the written range. -/
theorem vc_set_mode_named_mut {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {name : String} {mv : Nat}
    (hname : (name = "CHECK" ∧ mv = 16206) ∨ (name = "STORED" ∧ mv = 16193) ∨
      (name = "TABLE" ∧ mv = 16196) ∨ (name = "LEN_" ∧ mv = 16199) ∨ (name = "BAD" ∧ mv = 16209) ∨
      (name = "TYPEDO" ∧ mv = 16192))
    (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s',
      IfCore ctx rv { sf with mode := BitVec.ofNat 32 mv } sv s' →
      s'.os = s.os → s'.regs = s.regs → s'.stack = s.stack →
      MemMutRange s.mem s'.mem ctx.iw.stBid 8 (8 + 4) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") "mode") (.var name))) := by
  have hb : ∀ x, x ≠ "order" → x ∉ allGlobalVarNames → ctx.baseEnv.lookup x = none :=
    fun x hx hg => ifCtx_baseEnv_lookup_none ctx x hx (ctx.h.base.gEnv_lookup_none x hg)
  rcases hname with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact vc_set_mode_mut hc rfl rfl (hb _ (by decide) (by decide))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_CHECK) (by decide) hk
  · exact vc_set_mode_mut hc rfl rfl (hb _ (by decide) (by decide))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_STORED) (by decide) hk
  · exact vc_set_mode_mut hc rfl rfl (hb _ (by decide) (by decide))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_TABLE) (by decide) hk
  · exact vc_set_mode_mut hc rfl rfl (hb _ (by decide) (by decide))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_LEN_) (by decide) hk
  · exact vc_set_mode_mut hc rfl rfl (hb _ (by decide) (by decide))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_BAD) (by decide) hk
  · exact vc_set_mode_mut hc rfl rfl (hb _ (by decide) (by decide))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_TYPEDO) (by decide) hk

/-- `if (state->last) { BYTEBITS(); state->mode = CHECK; break; }` -/
theorem vc_if_last {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {sfx0 sfx1 sfx2 : LitSuffix} {lb0 lb1 lb2 : LitRadix} {raw0 raw1 raw2 : Option String}
    (hc : IfCore ctx rv sf sv s)
    (hbrk : sf.last ≠ 0 → ∀ s',
      IfCore ctx { rv with hold := rv.hold / 2 ^ (rv.bits % 8), bits := rv.bits - rv.bits % 8 }
        { sf with mode := BitVec.ofNat 32 16206 } sv s' →
      s'.os = s.os → MemMutRange s.mem s'.mem ctx.iw.stBid 8 (8 + 4) → k.onBreak s')
    (hnorm : sf.last = 0 → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt (.arrow (.var "state") "last")
        (.block [
          .doWhileLoop
            (.block [
              .expr (.assign .shrEq (.var "hold") (.binary .bitAnd (.var "bits") (.lit 7 .i32 sfx1 lb1 raw1))),
              .expr (.assign .subEq (.var "bits") (.binary .bitAnd (.var "bits") (.lit 7 .i32 sfx2 lb2 raw2))) ])
            (.lit 0 .i32 sfx0 lb0 raw0)
            (fun s0 _ s1 => s1 = s0) (fun _ => 0),
          .expr (.assign .eq (.arrow (.var "state") "mode") (.var "CHECK")),
          .breakStmt ])
        none) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl_last : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "last" =
      some (12, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "last" = some _)
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_last]
  unfold vcReadHeapPlace
  try dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have h12 : Int64.ofInt ((0 : Int64).toInt + (12 : Nat)) = Int64.ofNat 12 := rfl
  have hrd : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 12) (.int .i32) =
      some (.int .i32 sf.last) :=
    hc.state_at (12, 4, .int .i32, fun sf => .int .i32 sf.last) (by simp [ifFieldTable])
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  rw [h12, hrd]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · have hl1 : sf.last ≠ 0 := fun h => hne (by rw [h]; rfl)
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
    refine vc_bytebits hc (fun s1 hc1 hm1 hos1 => ?_)
    rcases s1 with ⟨regs1, stk1, m1, os1⟩
    have hr1 := hc1.regs_eq
    have hs1 := hc1.stack_eq
    simp only at hr1 hs1 hm1 hos1
    subst hr1 hs1 hm1 hos1
    try dsimp only
    rw [vcStmtListGen_cons_mk]
    refine vc_set_mode_named_mut (Or.inl ⟨rfl, rfl⟩) hc1 (fun s2 hc2 hos2 _ _ hmut2 => ?_)
    rcases s2 with ⟨regs2, stk2, m2, os2⟩
    have hr2 := hc2.regs_eq
    have hs2 := hc2.stack_eq
    simp only at hr2 hs2 hos2
    subst hr2 hs2 hos2
    try dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
    try dsimp only
    rw [exitBlock_same_len (by rfl) (by rfl)]
    exact hbrk hl1 _ hc2 rfl hmut2
  · have hl0 : sf.last = 0 := by
      by_cases h : sf.last = 0
      · exact h
      · exact absurd h heq
    exact hnorm hl0

theorem vc_st_set_e {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf sf' : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {fld : String} {e : CExpr} {foff sz al : Nat} {fty vty : CTy} {v cv : Val}
    (hc : IfCore ctx rv sf sv s)
    (hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (foff, fty))
    (hagg : isAggTy fty = false)
    (he : ∀ (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop),
      K v vty s [] [] → vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] e K)
    (hcast : ∀ (m : Mem) (K : Val → CTy → Prop), vcCast m fty v K = K cv fty)
    (hvt : ValScalarTyped fty cv) (hnc : fty.isConst = false)
    (hsz : sizeofTy ctx.prog.tags fty = sz) (hal : alignofTy ctx.prog.tags fty = al)
    (hal8 : al ∣ 8) (hoff_al : foff % al = 0) (hfit : foff + sz ≤ 8328)
    (hsame : ∀ e ∈ ifFieldTable, (e.1 + e.2.1 ≤ foff ∨ foff + sz ≤ e.1) → e.2.2.2 sf' = e.2.2.2 sf)
    (hnew : ∀ e ∈ ifFieldTable, ¬ (e.1 + e.2.1 ≤ foff ∨ foff + sz ≤ e.1) →
      e.1 = foff ∧ e.2.2.1 = fty ∧ e.2.2.2 sf' = cv)
    (hk : ∀ s', IfCore ctx rv sf' sv s' → s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s'.os = s.os → MemMutRange s.mem s'.mem ctx.iw.stBid foff (foff + sz) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") fld) e)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  simp only [hagg, Bool.false_eq_true, ↓reduceIte]
  refine he _ ?_
  have hmeta := hc.base.st_meta
  obtain ⟨stblk, hstb, _⟩ := id hmeta
  have h0 : Int64.ofInt ((0 : Int64).toInt + (foff : Int)) = Int64.ofNat foff := by
    have : (0 : Int64).toInt = 0 := rfl
    rw [this, Int.zero_add]; rfl
  rw [h0]
  obtain ⟨m2, hwr, hrd, hmut⟩ := writeVal_st_scalar (m := m) hmeta foff fty cv
    (by rw [hsz]; exact hfit) (by rw [hal]; exact hal8) (by rw [hal]; exact hoff_al) hnc hvt
  rw [hsz] at hmut
  have hsa := IfStateAt.write1 (sf' := sf') (off := foff) (sz := sz)
    hc.state_at hmeta hmut hrd hsame hnew
  have hc2 := hc.step_st_mut hmut hsa
  unfold vcAssignPlaceFinish
  refine ⟨⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  try dsimp only [Sem.assignOpToBin?]
  rw [hcast]
  refine ⟨hvt, ?_⟩
  rw [hwr]
  try dsimp only
  exact hk _ hc2 rfl rfl rfl hmut


/-- `state->last = BITS(1);` -/
theorem vc_set_last {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {sfx1 sfx2 sfx3 : LitSuffix} {lb1 lb2 lb3 : LitRadix} {raw1 raw2 raw3 : Option String}
    (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s', IfCore ctx rv { sf with last := BitVec.ofInt 32 ((rv.hold % 2 ^ 1 : Nat) : Int) } sv s' →
      s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv → s'.os = s.os →
      MemMutRange s.mem s'.mem ctx.iw.stBid 12 (12 + 4) → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") "last")
        (.paren (.binary .bitAnd
          (.cast (.int .u32) (.var "hold"))
          (.paren (.binary .sub
            (.paren (.binary .shl (.lit 1 .u32 sfx1 lb1 raw1) (.paren (.lit 1 .i32 sfx3 lb3 raw3))))
            (.lit 1 .i32 sfx2 lb2 raw2))))))) := by
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "last" = some (12, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "last" = some _)
  have hlu_h : s.regs.lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := by rw [hc.regs_eq]; rfl
  have hcast : ∀ (m : Mem) (K : Val → CTy → Prop),
      vcCast m (.int .i32) (.int .u32 (BitVec.ofNat 32 (rv.hold % 2 ^ 1))) K =
        K (.int .i32 (BitVec.ofInt 32 ((rv.hold % 2 ^ 1 : Nat) : Int))) (.int .i32) := by
    intro m K
    have hv : valIntNum .u32 (BitVec.ofNat 32 (rv.hold % 2 ^ 1)) =
        ((rv.hold % 2 ^ 1 : Nat) : Int) := by
      change ((BitVec.ofNat 32 (rv.hold % 2 ^ 1)).toNat : Int) = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold vcCast vcPureCast?
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast]
    have key : ∀ a b : Int, a = b →
        K (.int .i32 (BitVec.ofInt 32 a)) (.int .i32) = K (.int .i32 (BitVec.ofInt 32 b)) (.int .i32) := by
      intro a b h; rw [h]
    exact key _ _ hv
  refine vc_st_set_e (sf' := { sf with last := BitVec.ofInt 32 ((rv.hold % 2 ^ 1 : Nat) : Int) })
    (sz := 4) (al := 4) hc hfl rfl
    (fun K hK => vc_bits_reg (ctx := ctx) (n := 1) (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 1)
      hlu_h hc.hold_lt (by decide) (by decide) List.not_mem_nil
      (fun K' hK' => by rcases s with ⟨_, _, _, _⟩; rw [vcExprR_lit_mk]; exact hK') hK)
    hcast ⟨_, rfl⟩ rfl (sizeofTy_int _ _) (alignofTy_int _ _) ⟨2, rfl⟩ (by decide) (by decide)
    (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
    (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
    hk

/-- `if (flush == Z_BLOCK || flush == Z_TREES) goto inf_leave;` -/
theorem vc_if_flush_goto {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {a1 b1 : LitSuffix} {a2 b2 : LitRadix} {a3 b3 : Option String}
    (hc : IfCore ctx rv sf sv s)
    (hg : (ctx.flush.toInt = 5 ∨ ctx.flush.toInt = 6) → k.onGoto "inf_leave" s)
    (hn : ¬ (ctx.flush.toInt = 5 ∨ ctx.flush.toInt = 6) → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt (.logOr (.binary .eq (.var "flush") (.lit 5 .i32 a1 a2 a3))
          (.binary .eq (.var "flush") (.lit 6 .i32 b1 b2 b3)))
        (.gotoStmt "inf_leave") none) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hlu : (mkIfRegs ctx rv).lookup "flush" = some (.int .i32 ctx.flush, .int .i32) := rfl
  have h5 : (BitVec.ofInt IntKind.i32.bits 5).toInt = 5 := by decide
  have h6 : (BitVec.ofInt IntKind.i32.bits 6).toInt = 6 := by decide
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_logOr_mk, vcExprR_binary_mk, vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  try dsimp only [CTy.decay, Sem.ofIntCast]
  erw [Zlib.Proof.Infback.vcBinary_eq_i32_i32]
  refine ⟨trivial, ?_⟩
  rw [h5]
  unfold vcBranch vcTruthy
  try dsimp only
  split
  · rename_i h5c
    have hf5 := h5c
    simp only [Sem.cmpOrd, decide_eq_true_eq, beq_iff_eq] at hf5
    refine ⟨fun _ => ⟨fun _ => ?_, fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩
    rw [vcStmtGen_gotoStmt_mk]; exact hg (Or.inl hf5)
  · rename_i h5c
    have hf5 := h5c
    simp only [Sem.cmpOrd, decide_eq_true_eq, beq_iff_eq] at hf5
    refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
    rw [vcExprR_binary_mk, vcExprR_var_mk, hlu, vcVarCont_some]
    refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    try dsimp only [CTy.decay, Sem.ofIntCast]
    erw [Zlib.Proof.Infback.vcBinary_eq_i32_i32]
    refine ⟨trivial, ?_⟩
    rw [h6]
    try dsimp only
    split
    · rename_i h6c
      have hf6 := h6c
      simp only [Sem.cmpOrd, decide_eq_true_eq, beq_iff_eq] at hf6
      refine ⟨fun _ => ⟨fun _ => ?_, fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩
      rw [vcStmtGen_gotoStmt_mk]; exact hg (Or.inr hf6)
    · rename_i h6c
      have hf6 := h6c
      simp only [Sem.cmpOrd, decide_eq_true_eq, beq_iff_eq] at hf6
      refine ⟨fun h => absurd rfl h, fun _ => ⟨fun h => absurd rfl h, fun _ => ?_⟩⟩
      exact hn (fun h => h.elim hf5 hf6)


/-! ## `NEEDBITS` with `have` monotonicity -/

/-- Loop invariant of `while (bits < (unsigned)(n)) PULLBYTE();` relative to the entry state `s0`. -/
def ifNeedbitsInv2 (ctx : IfCtx) (strict : Bool) (nValFn : SymState → Nat)
    (s0 : SymState) (m_iter : Nat) (s1 : SymState) : Prop :=
  ∃ rv0 rv1 sf sv,
    nValFn s0 ≤ 32 ∧
    IfCore ctx rv0 sf sv s0 ∧ IfCore ctx rv1 sf sv s1 ∧
    (strict = true → m_iter = 32 - rv1.bits) ∧
    NbAgree rv0 rv1 ∧ rv1.have_ ≤ rv0.have_ ∧ rv1.bits ≤ max rv0.bits (nValFn s0 + 7) ∧
    s1.mem = s0.mem ∧ s1.os = s0.os

/-- `NEEDBITS(e)` (`do { while (bits < (unsigned)(e)) PULLBYTE(); } while (0);`) for any
side-effect-free integer expression `e` evaluating to `nValFn s ≤ 32`.  Out of input it reaches
`inf_leave` with `have = 0` and `bits < n`. -/
theorem vc_needbits2 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {e : CExpr} {nValFn : SymState → Nat} {ik : IntKind} {nbv : BitVec ik.bits}
    {sfx0 sfx1 sfx2 sfx3 : LitSuffix} {lb0 lb1 lb2 lb3 : LitRadix}
    {raw0 raw1 raw2 raw3 : Option String}
    (hc : IfCore ctx rv sf sv s)
    (hn_le : nValFn s ≤ 32)
    (hnbv : valIntNum ik nbv = (nValFn s : Int))
    (he : ∀ (rv1 : IfRegs) (s1 : SymState)
        (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop),
      IfCore ctx rv1 sf sv s1 → s1.mem = s.mem → s1.os = s.os →
      K (.int ik nbv) (.int ik) s1 [] [] →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s1 [] [] e K)
    (hg : ∀ rv' s', IfCore ctx rv' sf sv s' → rv'.have_ = 0 → rv'.bits < nValFn s →
      NbAgree rv rv' → s'.mem = s.mem → s'.os = s.os → k.onGoto "inf_leave" s')
    (hk : ∀ rv' s', IfCore ctx rv' sf sv s' → nValFn s ≤ rv'.bits →
      rv'.bits ≤ max rv.bits (nValFn s + 7) → NbAgree rv rv' → rv'.have_ ≤ rv.have_ →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.doWhileLoop
        (.block [
          .whileLoop
            (.binary .lt (.var "bits") (.cast (.int .u32) (.paren e)))
            (ifPullbyteAnn sfx0 sfx1 sfx2 lb0 lb1 lb2 raw0 raw1 raw2)
            (ifNeedbitsInv2 ctx strict nValFn) ifNeedbitsMeas ])
        (.lit 0 .i32 sfx3 lb3 raw3)
        (fun s0 _ s1 => s1 = s0) (fun _ => 0)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  let s0 : SymState := { regs := mkIfRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os }
  let nVal := nValFn s0
  change nVal ≤ 32 at hn_le
  change valIntNum ik nbv = (nVal : Int) at hnbv
  refine vcStmtGen_doWhileZero (fun _ => rfl) ?_
  rw [vcStmtListGen_singleton_mk, vcStmtGen_whileLoop_mk]
  refine ⟨?_, fun m_iter s1 hinv => ?_⟩
  · have hmeas0 := ifNeedbitsMeas_eq (ctx := ctx) (stk := ctx.stkEnv) (m := m) (os := os) hc.bits_le
    cases strict
    · exact ⟨rv, rv, sf, sv, hn_le, hc, hc, (fun h => Bool.noConfusion h),
        NbAgree.refl rv, Nat.le_refl _, Nat.le_max_left _ _, rfl, rfl⟩
    · simp only [↓reduceIte, hmeas0]
      exact ⟨rv, rv, sf, sv, hn_le, hc, hc, (fun _ => rfl),
        NbAgree.refl rv, Nat.le_refl _, Nat.le_max_left _ _, rfl, rfl⟩
  · have hinv' : ifNeedbitsInv2 ctx strict nValFn s0 m_iter s1 := by
      cases strict
      · have h' : m_iter = 0 ∧ ifNeedbitsInv2 ctx false nValFn s0 0 s1 := hinv
        obtain ⟨h0, h⟩ := h'; subst h0; exact h
      · exact hinv
    rcases hinv' with ⟨rv0, rv1, sf1, sv1, _, hc0, hc1, hm_eq, hagree, hhv1, hbits_max, hmem1, hos1⟩
    have hrv0 : rv0 = rv := IfCore.regs_unique hc0 hc
    subst rv0
    have hsa : IfStateAt ctx s1.mem sf := by rw [hmem1]; exact hc.state_at
    have hstk : IfStkAt ctx s1.mem sv := by rw [hmem1]; exact hc.stk_at
    have hc1' : IfCore ctx rv1 sf sv s1 := { hc1 with state_at := hsa, stk_at := hstk }
    clear hc1
    rcases s1 with ⟨regs1, stk1, m1, os1⟩
    have hr1 : regs1 = mkIfRegs ctx rv1 := hc1'.regs_eq
    have hs1 : stk1 = ctx.stkEnv := hc1'.stack_eq
    subst hr1 hs1
    change m1 = m at hmem1
    change os1 = os at hos1
    subst m1 os1
    rw [vcExprR_binary_mk, vcExprR_var_mk]
    have hlu_b1 : (mkIfRegs ctx rv1).lookup "bits" =
        some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv1.bits), .int .u32) := rfl
    rw [hlu_b1, vcVarCont_some]
    refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
    rw [vcExprR_cast_mk, vcExprR_paren_mk]
    refine he rv1 _ _ hc1' rfl rfl ?_
    have hcast_n : vcCast m (.int .u32) (.int ik nbv) =
        fun K => K (.int .u32 (BitVec.ofNat IntKind.u32.bits nVal)) (.int .u32) := by
      funext K
      unfold vcCast vcPureCast?
      simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast]
      rw [hnbv, BitVec.ofInt_natCast]
    try dsimp only [CTy.decay]
    rw [hcast_n]
    try dsimp only
    rw [Zlib.Proof.Infback.vcBinary_lt_u32_u32]
    have hb1_tn : (BitVec.ofNat IntKind.u32.bits rv1.bits).toNat = rv1.bits := by
      change (BitVec.ofNat 32 rv1.bits).toNat = rv1.bits
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hc1'.bits_le; omega)]
    have hn_tn : (BitVec.ofNat IntKind.u32.bits nVal).toNat = nVal := by
      change (BitVec.ofNat 32 nVal).toNat = nVal
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hb1_tn, hn_tn]
    refine ⟨trivial, ?_⟩
    unfold vcBranch vcTruthy
    try dsimp only
    refine ⟨fun h_lt => ?_, fun h_ge => ?_⟩
    · have hbits_lt_n : rv1.bits < nVal := by
        by_cases hlt : rv1.bits < nVal
        · exact hlt
        · revert h_lt; simp [Sem.cmpOrd, hlt]
      refine vc_pullbyte hc1' (by omega)
        (fun h0 => ⟨rfl, rfl, rfl, hg rv1 _ hc1' h0 hbits_lt_n hagree rfl rfl⟩)
        (fun byte nx2 s2 hpos _ hc2 hmem2 hos2 => ?_)
      rcases s2 with ⟨regs2, stk2, m2, os2⟩
      have hr2 : regs2 = mkIfRegs ctx (pullRegs rv1 byte nx2) := hc2.regs_eq
      have hs2 : stk2 = ctx.stkEnv := hc2.stack_eq
      subst hr2 hs2
      change m2 = m at hmem2
      change os2 = os at hos2
      subst m2 os2
      have hmeas_s2 := ifNeedbitsMeas_eq (ctx := ctx) (stk := ctx.stkEnv) (m := m) (os := os)
        hc2.bits_le
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hagree
      have hagree2 : NbAgree rv (pullRegs rv1 byte nx2) :=
        ⟨a1, a2, a3, a4, a5, a6, a7, a8, by unfold pullRegs; dsimp only; omega⟩
      have hbits_step : (pullRegs rv1 byte nx2).bits ≤ max rv.bits (nVal + 7) :=
        Nat.le_trans (by unfold pullRegs; dsimp only; omega) (Nat.le_max_right _ _)
      have hhv2 : (pullRegs rv1 byte nx2).have_ ≤ rv.have_ := by unfold pullRegs; dsimp only; omega
      cases strict
      · exact ⟨rv, _, sf, sv, hn_le, hc, hc2, (fun h => Bool.noConfusion h),
          hagree2, hhv2, hbits_step, rfl, rfl⟩
      · simp only [↓reduceIte, hmeas_s2, hm_eq rfl]
        refine ⟨by unfold pullRegs; dsimp only; omega, rv, _, sf, sv, hn_le, hc, hc2, (fun _ => rfl),
          hagree2, hhv2, hbits_step, rfl, rfl⟩
    · have hn_le_bits : nVal ≤ rv1.bits := by
        by_cases hlt : rv1.bits < nVal
        · revert h_ge; simp [Sem.cmpOrd, hlt, IntKind.bits]
        · omega
      exact ⟨rfl, rfl, hk rv1 _ hc1' hn_le_bits hbits_max hagree hhv1 rfl rfl⟩

/-! ## TYPEDO annotated target list (loop annotation for `NEEDBITS(3)`) -/

/-- Annotated TYPEDO body (switch items 70..): `ifAnnCfg0` everywhere except the `NEEDBITS(3)`
loop at item 71, which carries `ifNeedbitsInv` / `ifNeedbitsMeas` (consumed by `vc_needbits`). -/
def ifTypedoAnn (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  (annotateInfbackListAux ifAnnCfg0 0 0 [ifSwitchList[70]!]).1 ++
  [ .doWhileLoop
      (.block [
        .whileLoop
          (.binary .lt (.var "bits") (.cast (.int .u32) (.paren (.lit 3))))
          (ifPullbyteAnn .none .none .none .dec .dec .dec none none none)
          (ifNeedbitsInv2 ctx strict (fun _ => 3)) ifNeedbitsMeas ])
      (.lit 0)
      (fun s0 _ s1 => s1 = s0) (fun _ => 0) ] ++
  (annotateInfbackListAux ifAnnCfg0 0 0 (ifSwitchList.drop 72)).1

theorem erase_ifTypedoAnn (ctx : IfCtx) (strict : Bool) :
    AnnStmt.eraseList (ifTypedoAnn ctx strict) = ifSwitchList.drop 70 := by
  rfl

private theorem allocAt_roExt_T (m : Mem) (bid : BlockId) (hle : m.nextBlock ≤ bid)
    (sz al : Nat) (base : UInt64) (init : Nat → MemByte)
    (hsz : sz < ptrDiffLimit) (hal : al > 0) (hba : base.toNat % al = 0) :
    ROExt m (allocAt m bid hle sz al .ro .global base init hsz hal hba) := by
  refine ⟨by rw [allocAt_nextBlock]; exact Nat.le_trans hle (Nat.le_succ bid),
    fun b hb => allocAt_blocks_ne m bid hle sz al .ro .global base init hsz hal hba
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hle)),
    fun b blk hge hs => ?_⟩
  by_cases heq : b = bid
  · subst heq; rw [allocAt_blocks_eq] at hs; injection hs with hblk; subst hblk; exact ⟨rfl, rfl⟩
  · rw [allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ heq, m.fresh b hge] at hs; cases hs

/-- Memory chain of `strm->msg = "..."; state->mode = BAD;`: literal allocation, the `msg` store,
the `mode` store. -/
def IfBadChain (ctx : IfCtx) (m m' : Mem) : Prop :=
  ∃ m1 m2, ROExt m m1 ∧
    MemMutRange m1 m2 ctx.sb (ctx.soff.toInt.toNat + 48) (ctx.soff.toInt.toNat + 48 + 8) ∧
    MemMutRange m2 m' ctx.iw.stBid 8 (8 + 4)

/-- `strm->msg = "..."; state->mode = BAD;` without a trailing `break` (TYPE's `default:` arm). -/
theorem vc_msg_bad_nobreak {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {str : String}
    (hsz_str : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hc : IfCore ctx rv sf sv s)
    (hk_brk : ∀ s' bid,
      IfCore ctx rv { sf with mode := BitVec.ofNat 32 M_BAD } sv s' →
      s'.os = s.os → s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s.mem.blocks bid = none → ctx.mIn.blocks bid = none →
      readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) →
      (∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) →
      IfBadChain ctx s.mem s'.mem → CString s'.mem (.ptr bid 0) →
      k.normal s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      [ .expr (.assign .eq (.arrow (.var "strm") "msg")
          (.cast (.ptr (.const_ (.int .i8))) (.strLit str))),
        .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")) ] := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_strm : (mkIfRegs ctx rv).lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy) := rfl
  rw [hlu_strm]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl_msg : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "msg" =
      some (48, .ptr (.const_ (.int .i8))) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "msg" = some _)
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_msg]
  try dsimp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_cast_mk, vcExprR_strLit_mk]
  unfold vcStrLit
  refine ⟨hsz_str, fun bid hle base => ?_⟩
  let m1 := allocAt m bid hle (str.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz_str (by decide) (Nat.mod_one _)
  have hro1 : ROExt m m1 := allocAt_roExt_T m bid hle _ 1 base _ hsz_str (by decide) (Nat.mod_one _)
  have hc1 := hc.step_roExt hro1
  try dsimp only [vcCast, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, vcAssignPlaceFinish,
    Sem.assignOpToBin?]
  obtain ⟨sblk1, hsb1, hsp1, h0, hsize, hal1⟩ := hc1.strm_bounds
  have hsz := sblk1.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have ho48 : (Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int))).toInt = ctx.soff.toInt + 48 :=
    int64_ofInt_toInt (by omega) (by omega)
  have hsz_p : sizeofTy ctx.prog.tags (.ptr (.const_ (.int .i8))) = 8 := sizeofTy_ptr _ _
  have hal_p : alignofTy ctx.prog.tags (.ptr (.const_ (.int .i8))) = 8 := by
    unfold alignofTy alignofAux; rfl
  have hin48 : Mem.inBounds sblk1 (Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int)))
      (sizeofTy ctx.prog.tags (.ptr (.const_ (.int .i8)))) = true := by
    rw [inBounds_iff, ho48, hsz_p]; omega
  have hal48 : Mem.isAligned sblk1 (Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int)))
      (alignofTy ctx.prog.tags (.ptr (.const_ (.int .i8)))) = true := by
    rw [hal_p]
    unfold Mem.isAligned at hal1 ⊢
    rw [ho48]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal1 ⊢
    omega
  obtain ⟨m2, hwr_msg, hrd_msg, hmut_msg⟩ :=
    Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
      (off := Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int))) (ty := .ptr (.const_ (.int .i8)))
      (v := .ptr bid 0) hsb1 hsp1 hin48 hal48 rfl (Or.inr ⟨bid, 0, rfl⟩)
  have htn48 : (Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int))).toInt.toNat =
      ctx.soff.toInt.toNat + 48 := by rw [ho48]; omega
  rw [htn48, hsz_p] at hmut_msg
  have hc2 := hc1.step_sb_mut hmut_msg (by omega) (by omega) (Or.inl (by omega))
  refine ⟨⟨sblk1, hsb1⟩, (fun _ hp => by cases hp), Or.inr ⟨bid, 0, rfl⟩, ?_⟩
  rw [hwr_msg]
  try dsimp only
  have hlu_bad_r : (mkIfRegs ctx rv).lookup "BAD" = none := rfl
  have hlu_bad_s : ctx.stkEnv.lookup "BAD" = none := rfl
  have hlu_bad_g : ctx.baseEnv.lookup "BAD" = none := by
    simp only [IfCtx.baseEnv, List.cons_append, List.nil_append]
    rw [lookup_cons_ne _ (by decide)]
    exact ctx.h.base.gEnv_lookup_none "BAD" (by decide)
  have henum_bad : Sem.enumConst? ctx.prog.tags "BAD" = some ((M_BAD : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_BAD
  rw [vcStmtListGen_singleton_mk]
  refine vc_set_mode_mut hc2 hlu_bad_r hlu_bad_s hlu_bad_g henum_bad (by decide)
    (fun s3 hc3 hos3 _ _ hmut3 => ?_)
  have hblk3 : ∀ b, b ≠ ctx.iw.stBid → s3.mem.blocks b = m2.blocks b := fun b hb => hmut3.2.1 b hb
  rcases s3 with ⟨regs3, stk3, m3, os3⟩
  have hr3 : regs3 = mkIfRegs ctx rv := hc3.regs_eq
  have hs3 : stk3 = ctx.stkEnv := hc3.stack_eq
  subst hr3 hs3
  try dsimp only
  have hbid_m : m.blocks bid = none := m.fresh bid hle
  have hbid_in : ctx.mIn.blocks bid = none :=
    ctx.mIn.fresh bid (Nat.le_trans hc.frame.next_le hle)
  obtain ⟨stblk0, hstb0, _⟩ := hc.base.st_meta
  obtain ⟨sblk0, hsb0, _⟩ := hc.strm_bounds
  have hbid_st : bid ≠ ctx.iw.stBid := by
    intro h; rw [h] at hbid_m; change m.blocks ctx.iw.stBid = none at hbid_m
    rw [hbid_m] at hstb0; cases hstb0
  have hbid_sb : bid ≠ ctx.sb := by
    intro h; rw [h] at hbid_m; change m.blocks ctx.sb = none at hbid_m
    rw [hbid_m] at hsb0; cases hsb0
  have hm3_bid : m3.blocks bid = m2.blocks bid := hblk3 bid hbid_st
  have hm2_bid : m2.blocks bid = m1.blocks bid := hmut_msg.2.1 bid hbid_sb
  have hrd_msg3 : readField? ctx.prog.tags m3 ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) := by
    have hsb3 : m3.blocks ctx.sb = m2.blocks ctx.sb := hblk3 _ ctx.sb_ne_st
    rw [show ctx.strm = .ptr ctx.sb ctx.soff from rfl, readField?_congr_block _ hsb3]
    rw [show (Val.ptr ctx.sb ctx.soff) = ctx.strm from rfl, readField?_strm_eq]
    exact hrd_msg
  have hb3 : m3.blocks bid = some ⟨str.utf8ByteSize + 1, 1, .ro, .global, base,
      fun i => .byte ((str.toUTF8[i]?).getD 0), hsz_str, by decide, Nat.mod_one _⟩ := by
    rw [hm3_bid, hm2_bid]; exact allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨len, hlen⟩ := ifm_strlen_of_zero hb3 (fun i _ => ⟨_, rfl⟩)
    ⟨str.utf8ByteSize, Nat.lt_succ_self _, by simp⟩
  exact hk_brk _ bid hc3 hos3 rfl rfl hbid_m hbid_in hrd_msg3 ⟨_, hb3, rfl, rfl⟩
    ⟨m1, m2, hro1, hmut_msg, hmut3⟩ ⟨bid, 0, len, rfl, hlen⟩


/-! ## Inner `switch (BITS(2))` of TYPEDO (item 74) -/

def ifSetMode (name : String) : CExpr := .assign .eq (.arrow (.var "state") "mode") (.var name)

def ifDropbits2Ann : AnnStmt :=
  .doWhileLoop
    (.block [
      .expr (.assign .shrEq (.var "hold") (.paren (.lit 2))),
      .expr (.assign .subEq (.var "bits") (.cast (.int .u32) (.paren (.lit 2)))) ])
    (.lit 0) (fun s0 _ s1 => s1 = s0) (fun _ => 0)

def ifInnerList : List AnnStmt :=
  [ .caseStmt 0 .nop, .expr (ifSetMode "STORED"), .breakStmt,
    .caseStmt 1 .nop, .expr (.call (.var "inflate_fixed") [.var "state"]),
    .expr (ifSetMode "LEN_"),
    .ifStmt (.binary .eq (.var "flush") (.lit 6))
      (.block [ifDropbits2Ann, .gotoStmt "inf_leave"]) none,
    .breakStmt,
    .caseStmt 2 .nop, .expr (ifSetMode "TABLE"), .breakStmt,
    .defaultStmt .nop,
    .expr (.assign .eq (.arrow (.var "strm") "msg")
      (.cast (.ptr (.const_ (.int .i8))) (.strLit "invalid block type"))),
    .expr (ifSetMode "BAD") ]

def ifBitsE (e : CExpr) : CExpr :=
  .paren (.binary .bitAnd (.cast (.int .u32) (.var "hold"))
    (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 .U) (.paren e))) (.lit 1))))

def ifTypeInnerSwitch : AnnStmt := .switchStmt (ifBitsE (.lit 2)) (.block ifInnerList)

theorem erase_ifTypeInnerSwitch : ifTypeInnerSwitch.erase = ifSwitchList[74]! := rfl

/-- Inner-switch target for `case 1:`. -/
def ifTypeFixedTgt : AnnStmt := .block (.nop :: ifInnerList.drop 4)

theorem ifInner_tgt0 : AnnStmt.findSwitchAnnTarget ((0 : Nat) : Int) (.block ifInnerList) =
    some (.block (.nop :: ifInnerList.drop 1)) := rfl
theorem ifInner_tgt1 : AnnStmt.findSwitchAnnTarget ((1 : Nat) : Int) (.block ifInnerList) =
    some ifTypeFixedTgt := rfl
theorem ifInner_tgt2 : AnnStmt.findSwitchAnnTarget ((2 : Nat) : Int) (.block ifInnerList) =
    some (.block (.nop :: ifInnerList.drop 9)) := rfl
theorem ifInner_tgt3 : AnnStmt.findSwitchAnnTarget ((3 : Nat) : Int) (.block ifInnerList) =
    some (.block (.nop :: ifInnerList.drop 12)) := rfl


/-- Inner `switch (BITS(2))`: arms 0 / 2 / 3 here; arm 1 (`inflate_fixed`) is `hfixed`. -/
theorem vc_typedo_switch {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s)
    (hfixed : rv.hold % 4 = 1 →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32)
        { k with onBreak := k.normal } s ifTypeFixedTgt)
    (hk : ∀ mv s', ((mv = 16193 ∧ rv.hold % 4 = 0) ∨ (mv = 16196 ∧ rv.hold % 4 = 2)) →
      IfCore ctx rv { sf with mode := BitVec.ofNat 32 mv } sv s' → s'.os = s.os →
      s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      MemMutRange s.mem s'.mem ctx.iw.stBid 8 (8 + 4) → k.normal s')
    (hbad : rv.hold % 4 = 3 → ∀ s' bid,
      IfCore ctx rv { sf with mode := BitVec.ofNat 32 M_BAD } sv s' →
      s'.os = s.os → s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s.mem.blocks bid = none → ctx.mIn.blocks bid = none →
      readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) →
      (∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) →
      IfBadChain ctx s.mem s'.mem → CString s'.mem (.ptr bid 0) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      ifTypeInnerSwitch := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hlu_h : (mkIfRegs ctx rv).lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := rfl
  refine vcStmtGen_switch_dispatch ?_
  refine vc_bits_reg (ctx := ctx) (n := 2) (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 2)
    hlu_h hc.hold_lt (by decide) (by decide) List.not_mem_nil
    (fun K' hK' => by rw [vcExprR_lit_mk]; exact hK') ?_
  refine ⟨.u32, ((rv.hold % 4 : Nat) : Int), ?_, ?_⟩
  · have h4 : rv.hold % 2 ^ 2 < 2 ^ 32 := by omega
    simp only [Sem.valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq, true_and]
    change ((BitVec.ofNat 32 (rv.hold % 2 ^ 2)).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4]
  · have hcase : rv.hold % 4 = 0 ∨ rv.hold % 4 = 1 ∨ rv.hold % 4 = 2 ∨ rv.hold % 4 = 3 := by omega
    rcases hcase with h | h | h | h
    · rw [h, ifInner_tgt0]
      try dsimp only
      simp only [ifInnerList, List.drop_succ_cons, List.drop_zero]
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_nop_mk]
      try dsimp only
      rw [vcStmtListGen_cons_mk]
      refine vc_set_mode_named_mut (Or.inr (Or.inl ⟨rfl, rfl⟩)) hc
        (fun s2 hc2 hos2 hr2 hs2 hmut2 => ?_)
      rcases s2 with ⟨regs2, stk2, m2, os2⟩
      simp only at hr2 hs2 hos2
      subst hr2 hs2 hos2
      try dsimp only
      rw [vcStmtListGen_cons_mk, vcStmtGen_breakStmt_mk]
      try dsimp only
      rw [exitBlock_same_len (by rfl) (by rfl)]
      exact hk _ _ (Or.inl ⟨rfl, h⟩) hc2 rfl rfl rfl hmut2
    · rw [h, ifInner_tgt1]
      exact hfixed h
    · rw [h, ifInner_tgt2]
      try dsimp only
      simp only [ifInnerList, List.drop_succ_cons, List.drop_zero]
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_nop_mk]
      try dsimp only
      rw [vcStmtListGen_cons_mk]
      refine vc_set_mode_named_mut (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hc
        (fun s2 hc2 hos2 hr2 hs2 hmut2 => ?_)
      rcases s2 with ⟨regs2, stk2, m2, os2⟩
      simp only at hr2 hs2 hos2
      subst hr2 hs2 hos2
      try dsimp only
      rw [vcStmtListGen_cons_mk, vcStmtGen_breakStmt_mk]
      try dsimp only
      rw [exitBlock_same_len (by rfl) (by rfl)]
      exact hk _ _ (Or.inr ⟨rfl, h⟩) hc2 rfl rfl rfl hmut2
    · rw [h, ifInner_tgt3]
      try dsimp only
      simp only [ifInnerList, List.drop_succ_cons, List.drop_zero]
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_nop_mk]
      try dsimp only
      refine vc_msg_bad_nobreak (by decide) hc
        (fun s3 bid hc3 hos3 hr3 hs3 hb1 hb2 hb3 hb4 hb5 hb6 => ?_)
      show k.normal _
      rw [exitBlock_same_len (by rw [hr3]) (by rw [hs3])]
      exact hbad h s3 bid hc3 hos3 hr3 hs3 hb1 hb2 hb3 hb4 hb5 hb6


/-! ## TYPEDO: switch + `DROPBITS(2); break;` -/

/-- Flat state after `inflate_fixed(state); state->mode = LEN_;`. -/
def fixedFields (sf : IfFields) (lc dc : Val) (lb db : BitVec 32) : IfFields :=
  { sf with lencode := lc, distcode := dc, lenbits := lb, distbits := db, mode := BitVec.ofNat 32 16199 }

/-- What the `inflate_fixed` arm must deliver (named obligation, see hand-off item 5). -/
def IfFixedOut (ctx : IfCtx) (m m' : Mem) (sf' : IfFields) : Prop :=
  sf'.mode = BitVec.ofNat 32 16199 ∧
  (InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw →
    InflateStateInv ctx.prog.tags ctx.gEnv m' ctx.strm ctx.iw) ∧
  (IfMsgOk ctx m → IfMsgOk ctx m') ∧
  (∀ b, b ≠ ctx.iw.stBid → (m.blocks b).isSome = true → m'.blocks b = m.blocks b)

/-- **Open obligation**: the `case 1:` arm (`inflate_fixed(state); state->mode = LEN_;
if (flush == Z_TREES) { DROPBITS(2); goto inf_leave; } break;`). -/
def IfTypeFixedArm (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) : Prop :=
  ∀ (rv : IfRegs) (sf : IfFields) (sv : IfStkVals) (s : SymState) (k : ContPost),
    IfCore ctx rv sf sv s → rv.hold % 4 = 1 → 2 ≤ rv.bits →
    (sf.mode.toNat = 16191 ∨ sf.mode.toNat = 16192) →
    (∀ sf' s', IfCore ctx rv sf' sv s' → s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s'.os = s.os → IfFixedOut ctx s.mem s'.mem sf' →
      (∃ lc dc lb db, sf' = fixedFields sf lc dc lb db) → k.onBreak s') →
    (∀ sf' s', IfCore ctx { rv with hold := rv.hold / 2 ^ 2, bits := rv.bits - 2 } sf' sv s' →
      s'.os = s.os → ctx.flush.toInt = 6 → IfFixedOut ctx s.mem s'.mem sf' →
      (∃ lc dc lb db, sf' = fixedFields sf lc dc lb db) → k.onGoto "inf_leave" s') →
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s ifTypeFixedTgt

/-- Outcome of the inner switch for the state passed on to `DROPBITS(2); break;`. -/
def IfSwOut (ctx : IfCtx) (rv : IfRegs) (sf : IfFields) (m m' : Mem) (sf' : IfFields) : Prop :=
  (∃ mv, ((mv = 16193 ∧ rv.hold % 4 = 0) ∨ (mv = 16196 ∧ rv.hold % 4 = 2)) ∧
    sf' = { sf with mode := BitVec.ofNat 32 mv } ∧ MemMutRange m m' ctx.iw.stBid 8 (8 + 4)) ∨
  (rv.hold % 4 = 3 ∧ sf' = { sf with mode := BitVec.ofNat 32 M_BAD } ∧
    ∃ bid, m.blocks bid = none ∧ ctx.mIn.blocks bid = none ∧
      readField? ctx.prog.tags m' ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) ∧
      (∃ blk, m'.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) ∧
      IfBadChain ctx m m' ∧ CString m' (.ptr bid 0)) ∨
  (rv.hold % 4 = 1 ∧ IfFixedOut ctx m m' sf' ∧
    ∃ lc dc lb db, sf' = fixedFields sf lc dc lb db)

theorem vcStmtListGen_break_cons {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {tl : List AnnStmt}
    (h : k.onBreak { regs := r, stack := stk, mem := m, os := os }) :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k
      { regs := r, stack := stk, mem := m, os := os } (.breakStmt :: tl) := by
  cases tl with
  | nil => rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]; exact h
  | cons hd tl => rw [vcStmtListGen_cons_mk, vcStmtGen_breakStmt_mk]; exact h

/-- Items 74..76: `switch (BITS(2)) {…} DROPBITS(2); break;` -/
theorem vc_typedo_sw_tail {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {a75 : AnnStmt} {a76 : AnnStmt} {tl : List AnnStmt}
    (h75 : a75 = ifDropbits2Ann) (h76 : a76 = .breakStmt)
    (htl1 : AnnStmt.findGotoAnnList "inf_leave" (ifDropbits2Ann :: .breakStmt :: tl) = none)
    (htl2 : AnnStmt.annHasLabelList "inf_leave" (ifDropbits2Ann :: .breakStmt :: tl) = false)
    (hc : IfCore ctx rv sf sv s) (hb2 : 2 ≤ rv.bits)
    (hmd : sf.mode.toNat = 16191 ∨ sf.mode.toNat = 16192)
    (hfix : IfTypeFixedArm ctx strict contracts)
    (hgt : ∀ sf' s', IfCore ctx { rv with hold := rv.hold / 2 ^ 2, bits := rv.bits - 2 } sf' sv s' →
      s'.os = s.os → ctx.flush.toInt = 6 → rv.hold % 4 = 1 → IfFixedOut ctx s.mem s'.mem sf' →
      (∃ lc dc lb db, sf' = fixedFields sf lc dc lb db) → k.onGoto "inf_leave" s')
    (hbrk : ∀ sf' s', IfCore ctx { rv with hold := rv.hold / 2 ^ 2, bits := rv.bits - 2 } sf' sv s' →
      s'.os = s.os → IfSwOut ctx rv sf s.mem s'.mem sf' → k.onBreak s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifTypeInnerSwitch :: a75 :: a76 :: tl) := by
  subst h75 h76
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  -- the tail `DROPBITS(2); break;` from any switch outcome
  have htail : ∀ sf' s', IfCore ctx rv sf' sv s' → s'.regs = mkIfRegs ctx rv →
      s'.stack = ctx.stkEnv → s'.os = os → IfSwOut ctx rv sf m s'.mem sf' →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s'
        (ifDropbits2Ann :: .breakStmt :: tl) := by
    intro sf' s' hc' hr hs ho hout
    rcases s' with ⟨r', st', m', os'⟩
    simp only at hr hs ho
    subst hr hs ho
    rw [vcStmtListGen_cons_mk]
    refine vc_dropbits_expr (n := 2) (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 2) hc' hb2
      (by decide) (fun s0 K _ _ _ _ hK => by rcases s0 with ⟨_, _, _, _⟩; rw [vcExprR_lit_mk]; exact hK)
      (fun s2 hc2 hm2 ho2 => ?_)
    rcases s2 with ⟨r2, st2, m2, os2⟩
    have hr2 := hc2.regs_eq
    have hs2 := hc2.stack_eq
    simp only at hr2 hs2 hm2 ho2
    subst hr2 hs2 hm2 ho2
    try dsimp only
    exact vcStmtListGen_break_cons (hbrk sf' _ hc2 rfl hout)
  rw [vcStmtListGen_cons_mk]
  refine vc_typedo_switch hc
    (fun h1 => hfix rv sf sv _ _ hc h1 hb2 hmd
      (fun sf' s' hc' hr hs ho hfo hsf => htail sf' s' hc' hr hs ho (Or.inr (Or.inr ⟨h1, hfo, hsf⟩)))
      (fun sf' s' hc' ho h6 hfo hsf => by
        try dsimp only
        split
        · rename_i heq; rw [htl1] at heq; cases heq
        · exact ⟨htl2, hgt sf' s' hc' ho h6 h1 hfo hsf⟩))
    (fun mv s' hmv hc' ho hr hs hmut => htail _ s' hc' hr hs ho (Or.inl ⟨mv, hmv, rfl, hmut⟩))
    (fun h3 s' bid hc' ho hr hs hb1 hb2' hb3 hb4 hb5 hb6 =>
      htail _ s' hc' hr hs ho (Or.inr (Or.inl ⟨h3, rfl, bid, hb1, hb2', hb3, hb4, hb5, hb6⟩)))


/-- The TYPEDO case body (items 70..76). -/
theorem vc_typedo {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s)
    (hmd : sf.mode.toNat = 16191 ∨ sf.mode.toNat = 16192)
    (hfix : IfTypeFixedArm ctx strict contracts)
    (hlastBrk : sf.last ≠ 0 → ∀ s',
      IfCore ctx { rv with hold := rv.hold / 2 ^ (rv.bits % 8), bits := rv.bits - rv.bits % 8 }
        { sf with mode := BitVec.ofNat 32 16206 } sv s' →
      s'.os = s.os → MemMutRange s.mem s'.mem ctx.iw.stBid 8 (8 + 4) → k.onBreak s')
    (hgN : ∀ rv' s', IfCore ctx rv' sf sv s' → rv'.have_ = 0 → rv'.bits < 3 →
      NbAgree rv rv' → s'.mem = s.mem → s'.os = s.os → k.onGoto "inf_leave" s')
    (hgtF : sf.last = 0 → ∀ (rv1 : IfRegs) (sf' : IfFields) (s' : SymState),
      NbAgree rv rv1 → rv1.have_ ≤ rv.have_ → 3 ≤ rv1.bits →
      IfCore ctx { rv1 with hold := rv1.hold / 2 ^ 1 / 2 ^ 2, bits := rv1.bits - 1 - 2 } sf' sv s' →
      s'.os = s.os → ctx.flush.toInt = 6 →
      (∃ m1, MemMutRange s.mem m1 ctx.iw.stBid 12 (12 + 4) ∧
        (∃ v, readIntField? ctx.prog.tags m1 (.ptr ctx.iw.stBid 0) "inflate_state" "last" = some v) ∧
        IfFixedOut ctx m1 s'.mem sf' ∧
        ∃ lc dc lb db, sf' = fixedFields
          { sf with last := BitVec.ofInt 32 ((rv1.hold % 2 ^ 1 : Nat) : Int) } lc dc lb db) →
      k.onGoto "inf_leave" s')
    (hbrk : sf.last = 0 → ∀ (rv1 : IfRegs) (sf' : IfFields) (s' : SymState),
      NbAgree rv rv1 → rv1.have_ ≤ rv.have_ → 3 ≤ rv1.bits → rv1.bits ≤ max rv.bits (3 + 7) →
      IfCore ctx { rv1 with hold := rv1.hold / 2 ^ 1 / 2 ^ 2, bits := rv1.bits - 1 - 2 } sf' sv s' →
      s'.os = s.os →
      (∃ m1, MemMutRange s.mem m1 ctx.iw.stBid 12 (12 + 4) ∧
        (∃ v, readIntField? ctx.prog.tags m1 (.ptr ctx.iw.stBid 0) "inflate_state" "last" = some v) ∧
        IfSwOut ctx { rv1 with hold := rv1.hold / 2 ^ 1, bits := rv1.bits - 1 }
          { sf with last := BitVec.ofInt 32 ((rv1.hold % 2 ^ 1 : Nat) : Int) } m1 s'.mem sf') →
      k.onBreak s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifTypedoAnn ctx strict) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  show vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _
    (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _)
  rw [vcStmtListGen_cons_mk]
  refine vc_if_last hc (fun hl s' hc' ho hb => hlastBrk hl s' hc' ho hb) (fun hl0 => ?_)
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_needbits2 (nValFn := fun _ => 3) (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 3)
    hc (by decide) (by decide)
    (fun rv1 s1 K _ _ _ hK => by rcases s1 with ⟨_, _, _, _⟩; rw [vcExprR_lit_mk]; exact hK)
    (fun rv' s' hc' h0 hb hag hm ho => ⟨rfl, hgN rv' s' hc' h0 hb hag hm ho⟩)
    (fun rv1 s1 hc1 hn hmax hag hhv hm1 ho1 => ?_)
  rcases s1 with ⟨r1, st1, m1, os1⟩
  have hr1 := hc1.regs_eq
  have hs1 := hc1.stack_eq
  simp only at hr1 hs1 hm1 ho1
  subst hr1 hs1 hm1 ho1
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_set_last hc1 (fun s2 hc2 hr2 hs2 ho2 hmut2 => ?_)
  rcases s2 with ⟨r2, st2, m2, os2⟩
  simp only at hr2 hs2 ho2
  subst hr2 hs2 ho2
  have hlast2 : ∃ v, readIntField? ctx.prog.tags m2 (.ptr ctx.iw.stBid 0) "inflate_state" "last" = some v := by
    have hrd : Sem.readVal ctx.prog.tags m2 ctx.iw.stBid (Int64.ofNat 12) (.int .i32) =
        some (.int .i32 (BitVec.ofInt 32 ((rv1.hold % 2 ^ 1 : Nat) : Int))) :=
      hc2.state_at (12, 4, .int .i32, fun sf => .int .i32 sf.last) (by simp [ifFieldTable])
    refine ⟨(BitVec.ofInt 32 ((rv1.hold % 2 ^ 1 : Nat) : Int)).toInt, ?_⟩
    unfold readIntField?
    rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl, readField?_state_eq (ctx := ctx) (fld := "last")]
    rw [hrd]; rfl
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_dropbits_expr (n := 1) (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 1) hc2
    (by change 3 ≤ rv1.bits at hn; omega) (by decide)
    (fun s0 K _ _ _ _ hK => by rcases s0 with ⟨_, _, _, _⟩; rw [vcExprR_lit_mk]; exact hK)
    (fun s3 hc3 hm3 ho3 => ?_)
  rcases s3 with ⟨r3, st3, m3, os3⟩
  have hr3 := hc3.regs_eq
  have hs3 := hc3.stack_eq
  simp only at hr3 hs3 hm3 ho3
  subst hr3 hs3 hm3 ho3
  try dsimp only
  exact vc_typedo_sw_tail rfl rfl rfl rfl hc3 (by change 3 ≤ rv1.bits at hn; dsimp only; omega) hmd hfix
    (fun sf' s' hc' ho h6 _ hfo hsf => hgtF hl0 rv1 sf' s' hag hhv hn hc' ho h6 ⟨_, hmut2, hlast2, hfo, hsf⟩)
    (fun sf' s' hc' ho hout => hbrk hl0 rv1 sf' s' hag hhv hn hmax hc' ho ⟨_, hmut2, hlast2, hout⟩)


/-- Annotated TYPE target list (items 68..): flush test, `case TYPEDO:`, then `ifTypedoAnn`. -/
def ifTypeAnn (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  (annotateInfbackListAux ifAnnCfg0 0 0 [ifSwitchList[68]!, ifSwitchList[69]!]).1 ++
    ifTypedoAnn ctx strict

theorem erase_ifTypeAnn (ctx : IfCtx) (strict : Bool) :
    AnnStmt.eraseList (ifTypeAnn ctx strict) = ifSwitchList.drop 68 := by
  rfl

/-- The TYPE case body (items 68..76): `if (flush == Z_BLOCK || flush == Z_TREES) goto inf_leave;`
then TYPEDO. -/
theorem vc_type {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s)
    (hfl : (ctx.flush.toInt = 5 ∨ ctx.flush.toInt = 6) → k.onGoto "inf_leave" s)
    (hdo : ¬ (ctx.flush.toInt = 5 ∨ ctx.flush.toInt = 6) →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
        (ifTypedoAnn ctx strict)) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifTypeAnn ctx strict) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  show vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _
    (_ :: _ :: _ :: _)
  rw [vcStmtListGen_cons_mk]
  refine vc_if_flush_goto hc (fun h => ⟨rfl, hfl h⟩) (fun hn => ?_)
  try dsimp only
  show vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _
    (AnnStmt.caseStmt 16192 .nop :: _ :: _)
  rw [vcStmtListGen_cons_mk, vcStmtGen_caseStmt_mk, vcStmtGen_nop_mk]
  try dsimp only
  exact hdo hn

end Zlib.Proof.InflateMain
