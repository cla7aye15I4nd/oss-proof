import Zlib.Proof.Infback.Modes.Table.Table16

/-!
# `Zlib.Proof.InfbackModesTable17` — `TableDecodeW` from the loop-body obligation; the final
assembled `TABLE` case theorem `vc_table_case_final`

## Hand-off notes (superseded)

Current hand-off notes live in `InfbackModesTable29.lean`. `vc_table_case_final` (this file) still
takes `InflateTableFootprint ctx` (now proved: `inflateTableFootprint_holds`, Table5) and
`TableDecodeBodyW ctx strict` (now reduced to `RepTailVC` via `tableDecodeBodyW_of`, Table24, and
`tableRepeatArmVC_of`, Table25). `DecSt` carries `bits ≤ 22`.

Files: Table (piece 1), Table2 (code-length codes), Table3 (`if (ret)`, DONE/BAD/default),
Table4 (`IbCore.step_table`, generic range-based rebuild), Table5 (footprint, `IbStateAt.after_table_*`),
Table6/7 (CODES call; `tableCodesCallW_of`), Table8 (assembly with obligations), Table9/10
(generic `inflate_table` pre/post), Table11 (generic call VC), Table12–15 (piece 4,
`tableTailW_of`), Table16/17 (decode-loop structure, final theorem).
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_vcBinary_int_ty {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp}
    {k1 k2 : IntKind} {bv1 : BitVec k1.bits} {bv2 : BitVec k2.bits} {t1 t2 : CTy} {K : Val → CTy → Prop}
    (h1 : t1.intKind? = some k1) (h2 : t2.intKind? = some k2)
    (h : (vcIntBinOp op k1 bv1 k2 bv2).1 ∧
      K (vcIntBinOp op k1 bv1 k2 bv2).2.1 (vcIntBinOp op k1 bv1 k2 bv2).2.2) :
    vcBinary cfg tags m op (.int k1 bv1) t1 (.int k2 bv2) t2 K := by
  unfold vcBinary; rw [h1, h2]; exact h

theorem ib_findInStmts_cons_none {lbl : String} {e : Env} {b : List BlockId} {rk : Cont}
    {x : CStmt} {xs : List CStmt}
    (hx : ∀ k, Sem.findInStmt lbl e b x k = none) (hxs : Sem.findInStmts lbl e b rk xs = none) :
    Sem.findInStmts lbl e b rk (x :: xs) = none := by
  unfold Sem.findInStmts
  simp only [hx, hxs]

def ibModeBadCheckA : AnnStmt :=
  .ifStmt (.binary .eq (.arrow (.var "state") "mode") (.var "BAD")) .breakStmt none

/-- `if (state->mode == BAD) break;` -/
theorem vc_mode_bad_check {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv s) (hmode : sf.mode = MODE_TABLE ∨ sf.mode = MODE_BAD)
    (hbrkK : sf.mode = MODE_BAD → k.onBreak s) (hok : sf.mode = MODE_TABLE → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s ibModeBadCheckA := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ibModeBadCheckA
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  have hfl_mode : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "mode" =
      some (8, .typedef "inflate_mode" (.int .u32)) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "mode" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_mode]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have h8 : Int64.ofInt ((0 : Int64).toInt + (8 : Nat)) = 8 := rfl
  have hrd : Sem.readVal ctx.prog.tags m ctx.ibw.stBid 8 (.typedef "inflate_mode" (.int .u32)) =
      some (.int .u32 (BitVec.ofNat 32 sf.mode)) := by
    simpa [Sem.readVal, CTy.unqual] using hc.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨stblk, hstb, _⟩ := hc.ibw_inv.1
  rw [h8, hrd]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  try dsimp only
  rw [vcExprR_var_mk]
  have hlu_b : (mkIbRegs ctx rv).lookup "BAD" = none := rfl
  have hlu_bs : ctx.stkEnv.lookup "BAD" = none := rfl
  have hlu_bb : ctx.baseEnv.lookup "BAD" = none :=
    ib_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide))
  have hen : Sem.enumConst? ctx.prog.tags "BAD" = some (MODE_BAD : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_BAD
  rw [hlu_b, vcVarCont_none]
  try dsimp only
  rw [hlu_bs]
  try dsimp only
  rw [hlu_bb]
  try dsimp only
  rw [hen]
  try dsimp only
  refine ib_vcBinary_int_ty rfl rfl ⟨trivial, ?_⟩
  refine ⟨fun hne => ?_, fun hz => ?_⟩
  · rcases hmode with h | h
    · exfalso; apply hne; rw [h]; decide
    · rw [vcStmtGen_breakStmt_mk]; exact hbrkK h
  · rcases hmode with h | h
    · exact hok h
    · exfalso; apply hz; rw [h]; decide

/-- `TableDecodeW` from the loop-body obligation. -/
theorem tableDecodeW_of {ctx : IbCtx} {strict : Bool} (hdecb : TableDecodeBodyW ctx strict) :
    TableDecodeW ctx strict := by
  intro W hm Q outer kp k cur s env blks m n M rv sf sv rest hrest hk hr hc hmo q1 q2 q3 q4 hb hme hMn
    hlc hlb1 hlb2 hpre hg hbrk hnext
  rw [ibSwitchList_decode]
  have hnaB : ¬ isActiveMode MODE_BAD := by decide
  let N1 := sf.nlen
  let N2 := sf.ndist
  -- `state->have = 0;`
  refine wpMode_cons_stmt hm ctx.inSpecs (.expr (.assign .eq (.arrow (.var "state") "have") (.lit 0)))
    _ (fun s' => DecSt ctx strict M N1 N2 rv { sf with shave := 0 } sv s')
    (fun lbl e b rk => ib_findInStmts_cons_none (fun _ => rfl)
      (ib_findInStmts_cons_none (fun _ => rfl) (hrest lbl e b rk))) hk hr ?_ ?_
  · obtain ⟨stblk0, hstb0, _, _, hsz0, _, _⟩ := st_block_meta_of_ibw hc.ibw_inv
    rcases s with ⟨regs, stk, mm, os⟩
    obtain ⟨m3, hwr, hc3, _, hmut3⟩ := ib_write_state_u32 (sf' := { sf with shave := 0 }) 156 0 hc
      (by decide) (by decide) (by decide)
      (fun m' hmut hrd => IbStateAt.set_shave hc.ibw_inv hc.state_at hmut hrd (by decide)) rfl
    obtain ⟨stblk3, hstb3, _, _, hsz3, _, hba3⟩ := st_block_meta_of_ibw hc3.ibw_inv
    obtain ⟨used, hpct⟩ := hpre
    refine vc_set_state_lit hc (ib_fl_u32 ctx "have" 156 (by zlib_schema_field_tac)) rfl hwr
      ⟨hc3, hmo, rfl, rfl, by omega, Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero _), hlc, hlb1, hlb2,
        ⟨used, ?_⟩, hme⟩
    have hpct' := hpct
    rw [hlc] at hpct' ⊢
    have hu : used ≤ 1732 := hpct'.1.2.2.2.1
    exact ib_pct_transport (toff := 1384) (m1 := mm) hstb3 hsz3 hba3 (by decide) (by decide) (by omega)
      (fun o ty h1 h2 => ib_st_readVal_pres_mut hmut3 hstb0 hsz0 o ty (by omega) (by omega)) hpct'
  rintro cur1 s1 env1 blks1 m1 hr1 hst1
  -- decode loop
  let meas : SymState → Nat := fun s' =>
    N1 + N2 - (readNatField? ctx.prog.tags s'.mem (.ptr ctx.ibw.stBid 0) "inflate_state" "have").getD 0
  have hN316 : N1 + N2 ≤ 316 := by show sf.nlen + sf.ndist ≤ 316; omega
  have hmeas : ∀ rv' sf' sv' s', IbCore ctx strict rv' sf' sv' s' → sf'.shave ≤ N1 + N2 →
      meas s' = N1 + N2 - sf'.shave :=
    fun rv' sf' sv' s' hc' hle => by
      show N1 + N2 - _ = _; rw [hc'.readNat_shave (by omega)]; rfl
  let Inv : Nat → SymState → Prop := fun n' s' => ∃ rv' sf' sv', DecSt ctx strict M N1 N2 rv' sf' sv' s' ∧
    (strict = true → n' = N1 + N2 - sf'.shave)
  let BodyPre : Nat → SymState → Prop := fun n' s' => ∃ rv' sf' sv', DecSt ctx strict M N1 N2 rv' sf' sv' s' ∧
    sf'.shave < N1 + N2 ∧ (strict = true → n' = N1 + N2 - sf'.shave)
  refine wpMode_cons_while hm ibDecodeCond ibDecodeBody (ibModeBadCheck :: rest) (DecExit ctx strict M N1 N2)
    Inv BodyPre meas (fun _ _ _ _ => rfl)
    (fun lbl e b rk => ib_findInStmts_cons_none (fun _ => rfl) (hrest lbl e b rk)) hk hr1 ?_ ?_ ?_ ?_
  · cases strict
    · exact ⟨_, _, _, hst1, fun h => Bool.noConfusion h⟩
    · exact ⟨_, _, _, hst1, fun _ => hmeas _ _ _ _ hst1.1 hst1.2.2.2.2.2.1⟩
  · intro n' s2 hinv
    have hinv' : Inv n' s2 := by
      cases strict
      · rw [hinv.1]; exact hinv.2
      · exact hinv
    obtain ⟨rv2, sf2, sv2, hst2, hn2⟩ := hinv'
    have hst2' := hst2
    obtain ⟨hc2, _, hN1, hN2, _, hle2, _⟩ := hst2'
    refine vc_decode_cond hc2 (by rw [hN1]; exact q2) (by rw [hN2]; exact q4) (by rw [hN1, hN2]; exact hle2)
      (fun hlt => ⟨rv2, sf2, sv2, hst2, by rw [hN1, hN2] at hlt; exact hlt, hn2⟩)
      (fun hge => ⟨rv2, sf2, sv2, Or.inl ⟨hst2, by rw [hN1, hN2] at hge; omega⟩⟩)
  · intro W' hm' n' kpB cur2 s2 env2 blks2 m2 hnorm hbrkE _ hgoto hkB hr2 hpre2
    obtain ⟨rv2, sf2, sv2, hst2, hlt2, hn2⟩ := hpre2
    refine hdecb hm' hkB hr2 hst2 hlt2 (by show sf.nlen + sf.ndist ≤ 316; omega) (fun rv' sf' sv' s' hst' hgt => ?_)
      (fun s' hex => by rw [hbrkE]; exact hex) (fun s_g hgl => by rw [hgoto]; exact hg s_g hgl)
    rw [hnorm]
    have hmeas' := hmeas _ _ _ _ hst'.1 hst'.2.2.2.2.2.1
    have hle' := hst'.2.2.2.2.2.1
    cases strict
    · exact ⟨_, _, _, hst', fun h => Bool.noConfusion h⟩
    · refine ⟨?_, ⟨_, _, _, hst', fun _ => hmeas'⟩⟩
      rw [hmeas', hn2 rfl]; omega
  · rintro cur3 s3 env3 blks3 m3 hr3 hex
    obtain ⟨rv3, sf3, sv3, hcase⟩ := hex
    have hc3 : IbCore ctx strict rv3 sf3 sv3 s3 := by
      rcases hcase with ⟨h, _⟩ | ⟨h, _⟩
      · exact h.1
      · exact h
    have hmo3 : sf3.mode = MODE_TABLE ∨ sf3.mode = MODE_BAD := by
      rcases hcase with ⟨h, _⟩ | ⟨_, h, _⟩
      · exact Or.inl h.2.1
      · exact Or.inr h
    refine wpMode_cons_stmt hm ctx.inSpecs ibModeBadCheckA rest
      (fun s' => s' = s3 ∧ sf3.mode = MODE_TABLE) hrest hk hr3
      (vc_mode_bad_check hc3 hmo3 ?_ (fun h => ⟨rfl, h⟩)) ?_
    · intro hbad3
      refine hbrk s3 (fun hs => ?_) ⟨rv3, sf3, sv3, hc3, fun _ => rfl, fun hact => ?_, fun h => ?_⟩
      · rw [hc3.ibMeas_eq]; simp only [hbad3, hnaB, ↓reduceIte]; have := hMn hs; omega
      · rw [hbad3] at hact; exact absurd hact hnaB
      · rw [hbad3] at h; cases h
    · rintro cur4 s4 env4 blks4 m4 hr4 ⟨hs4, hmo4⟩
      rw [hs4]
      rcases hcase with ⟨h, hfull⟩ | ⟨_, h, _⟩
      · obtain ⟨hc', _, hN1, hN2, hb', _, hl', _, _, _, _, hme'⟩ := h
        exact hnext rv3 sf3 sv3 s3 cur4 env4 blks4 m4 (hs4 ▸ hr4) hc' hmo4 (by rw [hN1]; exact q1)
          (by rw [hN1]; exact q2) (by rw [hN2]; exact q3) (by rw [hN2]; exact q4) hb' hme'
          (hl'.mono (fun i hi => by rw [hfull, ← hN1, ← hN2] at *; exact hi))
      · rw [h] at hmo4; cases hmo4

/-- The assembled `TABLE` case: the only remaining hypotheses are the footprint strengthening
`InflateTableFootprint` and the decode-loop body obligation `TableDecodeBodyW`. -/
theorem vc_table_case_final {ctx : IbCtx} {strict : Bool}
    (hfp : InflateTableFootprint ctx) (hdecb : TableDecodeBodyW ctx strict)
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {n : Nat}
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hinv : IbLoopInv ctx strict n s)
    (hmode : readNatField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" "mode" =
      some MODE_TABLE)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g)
    (hbrk : ∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      kp.onBreak s')
    (hlen : ∀ rv' sf' sv' s' cur' env' blks' m',
      Refines ctx.prog.tags ctx.baseEnv cur' outer s' env' blks' m' →
      IbCore ctx strict rv' sf' sv' s' → sf'.mode = MODE_LEN → IbLenTables ctx s'.mem sf' →
      rv'.bits ≤ 7 → (strict = true → infbackProgMeas s'.os rv'.have_ rv'.bits + 14 < n) →
      W Q (.running (.stmt .nop) env' blks' m' s'.os (.stmts (ibSwitchList.drop 48) k))) :
    W Q (.running (.stmt .nop) env blks m s.os (.stmts (ibSwitchList.drop 18) k)) :=
  vc_table_case_W' hfp (tableDecodeW_of hdecb) hm hk hr hinv hmode hg hbrk hlen

end Zlib.Proof.Infback
