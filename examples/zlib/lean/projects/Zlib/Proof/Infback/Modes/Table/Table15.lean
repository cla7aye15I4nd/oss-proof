import Zlib.Proof.Infback.Modes.Table.Table14

/-!
# `Zlib.Proof.InfbackModesTable15` — piece 4, first half, and `TableTailW`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

def ibTA38 : AnnStmt := .expr (.assign .eq (.arrow (.var "state") "next") (.arrow (.var "state") "codes"))
def ibTA39 : AnnStmt := .expr (.assign .eq (.arrow (.var "state") "lencode")
  (.cast (.ptr codeConstTy) (.paren (.arrow (.var "state") "next"))))
def ibTA40 : AnnStmt := .expr (.assign .eq (.arrow (.var "state") "lenbits") (.lit 10))
def ibLensCallE : CExpr :=
  .assign .eq (.var "ret") (.call (.var "inflate_table")
    [.var "LENS", .arrow (.var "state") "lens", .arrow (.var "state") "nlen",
     .addrOf (.paren (.arrow (.var "state") "next")), .addrOf (.paren (.arrow (.var "state") "lenbits")),
     .arrow (.var "state") "work"])

def ibTailA : List AnnStmt :=
  [ ibLens256Check, ibTA38, ibTA39, ibTA40, .expr ibLensCallE, ibTableRetCheck "invalid literal/lengths set" ]

theorem ibSwitchList_tail : (ibSwitchList.drop 37).take 11 = AnnStmt.eraseList (ibTailA ++ ibTailB) := rfl

theorem tableTailW_of {ctx : IbCtx} {strict : Bool} (hfp : InflateTableFootprint ctx) :
    TableTailW ctx strict := by
  intro W hm Q outer kp k cur s env blks m n M rv sf sv rest hrest hk hr hc hmo q1 q2 q3 q4 hb hme hMn hl
    hg hbrk hnext
  have hnaB : ¬ isActiveMode MODE_BAD := by decide
  have hbadb : ∀ rv' sf' sv' s', IbCore ctx strict rv' sf' sv' s' → sf'.mode = MODE_BAD →
      kp.onBreak s' := fun rv' sf' sv' s' hc' hm' => hbrk s'
    (fun hs => by rw [hc'.ibMeas_eq, hm']; simp only [hnaB, ↓reduceIte]; have := hMn hs; omega)
    ⟨rv', sf', sv', hc', fun _ => rfl, fun hact => absurd (hm' ▸ hact) hnaB,
      fun h => by rw [hm'] at h; cases h⟩
  let P : Nat → Prop := fun i => i < sf.nlen + sf.ndist
  have hfl_codes : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "codes" =
      some (1384, .array codeCTy (some 1732)) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "codes" = some _)
  have hfl_next : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "next" =
      some (160, .ptr codeCTy) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "next" = some _)
  have hfl_lc : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "lencode" =
      some (120, .ptr codeConstTy) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "lencode" = some _)
  let pc : Val := .ptr ctx.ibw.stBid (Int64.ofInt ((0 : Int64).toInt + (1384 : Nat)))
  -- `if (state->lens[256] == 0) ...`
  refine wpMode_cons_stmt hm ctx.inSpecs ibLens256Check _
    (fun s' => IbCore ctx strict rv sf sv s' ∧ s'.mem = s.mem ∧ s'.os = s.os)
    (ib_nolbl_append hrest ((ibTailA ++ ibTailB).drop 1) (fun _ => rfl)) hk hr
    (vc_lens256_check hc (hl.mono (fun i hi => by subst hi; show 256 < sf.nlen + sf.ndist; omega))
      (fun s' hc' _ => hbadb _ _ _ _ hc' rfl) ⟨hc, rfl, rfl⟩) ?_
  rintro cur1 s1 env1 blks1 m1 hr1 ⟨hc1, hm1, hos1⟩
  have hl1 : LensOk ctx s1.mem P 15 := by rw [hm1]; exact hl
  -- `state->next = state->codes;`
  refine wpMode_cons_stmt hm ctx.inSpecs ibTA38 _
    (fun s' => IbCore ctx strict rv { sf with snext := pc } sv s' ∧ s'.os = s.os ∧ LensOk ctx s'.mem P 15)
    (ib_nolbl_append hrest ((ibTailA ++ ibTailB).drop 2) (fun _ => rfl)) hk hr1 ?_ ?_
  · rcases s1 with ⟨regs, stk, mm, os⟩
    obtain ⟨m4, hwr, hc4, _, hmut4⟩ := ib_write_state_ptr (sf' := { sf with snext := pc }) 160 codeCTy pc
      hc1 (by decide) (by decide) (by decide) (Or.inr ⟨_, _, rfl⟩)
      (fun m' hmut hrd => IbStateAt.set_snext hc1.ibw_inv hc1.state_at hmut hrd (Or.inr ⟨_, _, rfl⟩)) rfl
    exact vc_set_state_ptr hc1 hfl_next rfl
      (fun K mv hmv hK => ib_read_state_arr hc1 hfl_codes hmv hK) hwr
      ⟨hc4, hos1, hl1.mut hc1.ibw_inv hmut4 (by decide)⟩
  rintro cur2 s2 env2 blks2 m2 hr2 ⟨hc2, hos2, hl2⟩
  -- `state->lencode = (code const *)(state->next);`
  refine wpMode_cons_stmt hm ctx.inSpecs ibTA39 _
    (fun s' => IbCore ctx strict rv { sf with snext := pc, lencode := pc } sv s' ∧ s'.os = s.os ∧
      LensOk ctx s'.mem P 15)
    (ib_nolbl_append hrest ((ibTailA ++ ibTailB).drop 3) (fun _ => rfl)) hk hr2 ?_ ?_
  · rcases s2 with ⟨regs, stk, mm, os⟩
    obtain ⟨m5, hwr, hc5, _, hmut5⟩ := ib_write_state_ptr (sf' := { sf with snext := pc, lencode := pc })
      120 codeConstTy pc hc2 (by decide) (by decide) (by decide) (Or.inr ⟨_, _, rfl⟩)
      (fun m' hmut hrd => IbStateAt.set_lencode hc2.ibw_inv hc2.state_at hmut hrd (Or.inr ⟨_, _, rfl⟩)) rfl
    have hrd160 : Sem.readVal ctx.prog.tags mm ctx.ibw.stBid (Int64.ofInt ((0 : Int64).toInt + (160 : Nat)))
        (.ptr codeCTy) = some pc := hc2.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          (fun h => by cases h)
    refine vc_set_state_ptr (pty := .ptr codeConstTy) hc2 hfl_lc rfl (fun K mv hmv hK => ?_) hwr
      ⟨hc5, hos2, hl2.mut hc2.ibw_inv hmut5 (by decide)⟩
    rw [vcExprR_cast_mk, vcExprR_paren_mk]
    refine ib_read_state_ptrf hc2 hfl_next hrd160 hmv rfl ?_
    unfold vcCast vcPureCast?
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
    exact hK
  rintro cur3 s3 env3 blks3 m3 hr3 ⟨hc3, hos3, hl3⟩
  -- `state->lenbits = LENBITS;`
  let sf3 : IbFields := { sf with snext := pc, lencode := pc, lenbits := 10 }
  refine wpMode_cons_stmt hm ctx.inSpecs ibTA40 _
    (fun s' => IbCore ctx strict rv sf3 sv s' ∧ s'.os = s.os ∧ LensOk ctx s'.mem P 15)
    (ib_nolbl_append hrest ((ibTailA ++ ibTailB).drop 4) (fun _ => rfl)) hk hr3 ?_ ?_
  · rcases s3 with ⟨regs, stk, mm, os⟩
    obtain ⟨m6, hwr, hc6, _, hmut6⟩ := ib_write_state_u32 (sf' := sf3) 136 10 hc3 (by decide) (by decide)
      (by decide) (fun m' hmut hrd => IbStateAt.set_lenbits hc3.ibw_inv hc3.state_at hmut hrd (by decide)) rfl
    exact vc_set_state_lit hc3 (ib_fl_u32 ctx "lenbits" 136 (by zlib_schema_field_tac)) rfl hwr
      ⟨hc6, hos3, hl3.mut hc3.ibw_inv hmut6 (by decide)⟩
  rintro cur4 s4 env4 blks4 m4 hr4 ⟨hc4, hos4, hl4⟩
  -- `ret = inflate_table(LENS, state->lens, state->nlen, ...);`
  obtain ⟨stblk4, hstb4, _, _, hsz4, _, _⟩ := st_block_meta_of_ibw hc4.ibw_inv
  obtain ⟨_, _, _, _, _, _, _, _, _, hb10, _, _, _, _, _, _, _, _, _, _, _, _, _, r9, _, _,
    r12, _, _, r15⟩ := hc4.state_at
  have hb10 : sf.nlen < 2 ^ 32 := by omega
  have hrdT4 : Sem.readVal ctx.prog.tags s4.mem ctx.ibw.stBid (Int64.ofNat 160) huffCodeCTy.ptr =
      some (.ptr ctx.ibw.stBid (Int64.ofNat 1384)) := by
    rw [ib_readVal_ptr_ty _ _ _ _ _ codeCTy]; exact r15 (fun h => by cases h)
  have hrdB4 : Sem.readVal ctx.prog.tags s4.mem ctx.ibw.stBid (Int64.ofNat 136) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 10)) := r9 (show (10 : Nat) < 2 ^ 32 by decide)
  have hreadsL : ∀ i < sf.nlen, ∃ v : BitVec 16,
      Sem.readVal ctx.prog.tags s4.mem ctx.ibw.stBid (Int64.ofNat (168 + 2 * i)) (.int .u16) =
        some (.int .u16 v) ∧ v.toNat ≤ (if 1 = 0 then 7 else 15) := fun i hi => by
    obtain ⟨_, v, hv, hvb⟩ := hl4 i (by dsimp only [P]; omega)
    exact ⟨v, hv, by simpa using hvb⟩
  have hpreL := ib_table_pre hc4 1 168 sf.nlen 136 10 1384 1732 (by decide)
    ⟨fun h => absurd h (by decide), fun _ => ⟨by omega, q2⟩, fun h => absurd h (by decide)⟩
    ⟨fun h => absurd h (by decide), fun _ => by decide, fun h => absurd h (by decide)⟩
    (by decide) (by decide) (by decide) (by omega) (by decide) (Or.inl rfl) hreadsL hrdT4 hrdB4
    (by decide) (by decide) (by decide) (by decide)
  refine wpMode_cons_stmt hm ctx.inSpecs (.expr ibLensCallE) _
    (fun s' => ∃ (r : BitVec 32) (L : Nat) (v : Val),
      IbCore ctx strict { rv with ret := .int .i32 r } { sf3 with snext := v, lenbits := L } sv s' ∧
      s'.os = s.os ∧ LensOk ctx s'.mem P 15 ∧
      (r = 0 → 1 ≤ L ∧ L ≤ 15 ∧ ∃ used, v = .ptr ctx.ibw.stBid (Int64.ofNat (1384 + 4 * used)) ∧
        2 ^ L ≤ used ∧ (1 = 1 → used ≤ 1332) ∧ (1 = 2 → used ≤ 400) ∧
        PrefixCodeTable ctx.prog.tags s'.mem (.ptr ctx.ibw.stBid (Int64.ofNat 1384)) L used (decide (1 = 2))))
    (ib_nolbl_append hrest ((ibTailA ++ ibTailB).drop 5) (fun _ => rfl)) hk hr4 ?_ ?_
  · rcases s4 with ⟨regs, stk, mm, os⟩
    have hregs0 : regs = mkIbRegs ctx rv := hc4.regs_eq
    have hstk0 : stk = ctx.stkEnv := hc4.stack_eq
    subst hregs0 hstk0
    refine vc_table_call_gen (en := "LENS") (ev := 1) hc4 rfl rfl
      (ib_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_LENS) (by decide) (by omega)
      (fun K mv hmv hK => ib_read_state_arr hc4
        (ib_fl_arr ctx "lens" 168 640 (.int .u16) 320 2 (by zlib_schema_field_tac)) hmv hK)
      (fun K mv hmv hK => ib_read_state_u32 hc4 (ib_fl_u32 ctx "nlen" 148 (by zlib_schema_field_tac))
        (r12 (show sf.nlen < 2 ^ 32 by omega)) hmv rfl hK)
      (ib_fl_u32 ctx "lenbits" 136 (by zlib_schema_field_tac)) rfl hpreL
      (fun rv' m' os' hpo => ?_)
    obtain ⟨r, L, v, hrv, hos', hc', heff, hsucc⟩ :=
      ib_table_post_len hfp hc4 (by decide) hpreL hrdT4 hrdB4 (by decide) (by decide) (by decide) (by decide) hpo
    subst hos'
    refine ⟨r, hrv, r, L, v, hc'.with_regs _ (Or.inl ⟨_, rfl⟩) hc'.len_ty hc'.from_ty hc'.copy_ty
      hc'.bits_le hc'.hold_lt hc'.have_lt hc'.in_buf hc'.win_ok, hos4,
      hl4.of_table heff hstb4 hsz4 (by decide) (by decide), hsucc⟩
  rintro cur5 s5 env5 blks5 m5 hr5 ⟨r, L, v, hc5, hos5, hl5, hsucc⟩
  -- `if (ret) { ...; break; }`
  refine wpMode_cons_stmt hm ctx.inSpecs (ibTableRetCheck "invalid literal/lengths set") _
    (fun s' => IbCore ctx strict { rv with ret := .int .i32 r } { sf3 with snext := v, lenbits := L } sv s' ∧
      s'.mem = s5.mem ∧ s'.os = s5.os ∧ r = 0)
    (ib_nolbl_append hrest ibTailB (fun _ => rfl)) hk hr5
    (vc_table_ret_check (by decide) hc5 rfl (fun s' hc' _ => hbadb _ _ _ _ hc' rfl)
      (fun h0 => ⟨hc5, rfl, rfl, h0⟩)) ?_
  rintro cur6 s6 env6 blks6 m6 hr6 ⟨hc6, hm6, hos6, h0⟩
  obtain ⟨hL1, _, usedL, hv, hLu, hu, _, hpct⟩ := hsucc h0
  exact tbl_tail_B hfp hm hrest hk hr6 hc6 hmo q1 q2 q3 q4 hb
    (fun hs => by rw [hos6, hos5]; exact hme hs) hMn (by rw [hm6]; exact hl5) rfl hv rfl hL1 hLu (hu rfl)
    (by rw [hm6]; exact hpct) hg hbrk hnext

/-- The `TABLE` case with only the piece-3 obligation and the footprint hypothesis open. -/
theorem vc_table_case_W' {ctx : IbCtx} {strict : Bool}
    (hfp : InflateTableFootprint ctx) (hdec : TableDecodeW ctx strict)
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
  vc_table_case_W hfp hdec (tableTailW_of hfp) hm hk hr hinv hmode hg hbrk hlen

end Zlib.Proof.Infback
