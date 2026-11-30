import Zlib.Proof.Infback.Modes.Table.Table13

/-!
# `Zlib.Proof.InfbackModesTable14` — piece 4, second half: `distcode`, `distbits`,
`inflate_table(DISTS, ...)`, its error arm, `state->mode = LEN`, and `IbLenTables`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- `LensOk` survives an `inflate_table` footprint (it never touches `lens`). -/
theorem LensOk.of_table {ctx : IbCtx} {m m' : Mem} {os : OSState} {P : Nat → Prop} {bound bo toff : Nat}
    {stblk : Block} (hl : LensOk ctx m P bound)
    (heff : LocalEffect m m' os os (ibTableRanges ctx bo toff) (fun _ => False) (fun _ => False) (fun _ => False))
    (hstb : m.blocks ctx.ibw.stBid = some stblk) (hsz : 8328 ≤ stblk.size)
    (hbo : bo + 4 ≤ 168) (htoff : 808 ≤ toff) : LensOk ctx m' P bound := by
  intro i hi
  obtain ⟨hlt, w, hw, hwb⟩ := hl i hi
  refine ⟨hlt, w, ?_, hwb⟩
  rw [ib_st_readVal_pres heff (ibTableRanges_touch ctx bo toff) hstb hsz _ (.int .u16)
    (by rw [sizeofTy_int]; change _ + 2 ≤ _; omega) ?_]
  · exact hw
  · intro r hr _
    simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [sizeofTy_int]; change _ ∨ _ + 2 ≤ _
    rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega

def ibDistsCallE : CExpr :=
  .assign .eq (.var "ret") (.call (.var "inflate_table")
    [.var "DISTS", .binary .add (.arrow (.var "state") "lens") (.arrow (.var "state") "nlen"),
     .arrow (.var "state") "ndist", .addrOf (.paren (.arrow (.var "state") "next")),
     .addrOf (.paren (.arrow (.var "state") "distbits")), .arrow (.var "state") "work"])

def ibTB43 : AnnStmt := .expr (.assign .eq (.arrow (.var "state") "distcode")
  (.cast (.ptr codeConstTy) (.paren (.arrow (.var "state") "next"))))
def ibTB44 : AnnStmt := .expr (.assign .eq (.arrow (.var "state") "distbits") (.lit 8))

def ibTailB : List AnnStmt :=
  [ ibTB43, ibTB44, .expr ibDistsCallE, ibTableRetCheck "invalid distances set", .expr (ibSetMode "LEN") ]

theorem ibSwitchList_tailB : (ibSwitchList.drop 43).take 5 = AnnStmt.eraseList ibTailB := rfl

/-- Second half of piece 4 (raw `ibSwitchList[43..47]`). -/
theorem tbl_tail_B {ctx : IbCtx} {strict : Bool} (hfp : InflateTableFootprint ctx)
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {n M : Nat}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {rest : List CStmt} {L usedL : Nat}
    (hrest : ∀ lbl e b rk, Sem.findInStmts lbl e b rk rest = none)
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hc : IbCore ctx strict rv sf sv s) (_hmo : sf.mode = MODE_TABLE)
    (q1 : 257 ≤ sf.nlen) (q2 : sf.nlen ≤ 286) (q3 : 1 ≤ sf.ndist) (q4 : sf.ndist ≤ 30) (hb : rv.bits ≤ 7)
    (hme : strict = true → infbackProgMeas s.os rv.have_ rv.bits ≤ M) (hMn : strict = true → M + 14 < n)
    (hl : LensOk ctx s.mem (fun i => i < sf.nlen + sf.ndist) 15)
    (hlc : sf.lencode = .ptr ctx.ibw.stBid (Int64.ofInt ((0 : Int64).toInt + (1384 : Nat))))
    (hsn : sf.snext = .ptr ctx.ibw.stBid (Int64.ofNat (1384 + 4 * usedL)))
    (hlb : sf.lenbits = L) (hL1 : 1 ≤ L) (hLu : 2 ^ L ≤ usedL) (hu : usedL ≤ 1332)
    (hpct : PrefixCodeTable ctx.prog.tags s.mem (.ptr ctx.ibw.stBid (Int64.ofNat 1384)) L usedL false)
    (_hg : ∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g)
    (hbrk : ∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      kp.onBreak s')
    (hnext : ∀ rv' sf' sv' s' cur' env' blks' m',
      Refines ctx.prog.tags ctx.baseEnv cur' outer s' env' blks' m' →
      IbCore ctx strict rv' sf' sv' s' → sf'.mode = MODE_LEN → IbLenTables ctx s'.mem sf' →
      rv'.bits ≤ 7 → (strict = true → infbackProgMeas s'.os rv'.have_ rv'.bits ≤ M) →
      W Q (.running (.stmt .nop) env' blks' m' s'.os (.stmts rest k))) :
    W Q (.running (.stmt .nop) env blks m s.os (.stmts (AnnStmt.eraseList ibTailB ++ rest) k)) := by
  have hnaB : ¬ isActiveMode MODE_BAD := by decide
  have hbadb : ∀ rv' sf' sv' s', IbCore ctx strict rv' sf' sv' s' → sf'.mode = MODE_BAD →
      kp.onBreak s' := fun rv' sf' sv' s' hc' hm' => hbrk s'
    (fun hs => by rw [hc'.ibMeas_eq, hm']; simp only [hnaB, ↓reduceIte]; have := hMn hs; omega)
    ⟨rv', sf', sv', hc', fun _ => rfl, fun hact => absurd (hm' ▸ hact) hnaB,
      fun h => by rw [hm'] at h; cases h⟩
  let toffD := 1384 + 4 * usedL
  have htoffD : toffD = 1384 + 4 * usedL := rfl
  let vL : Val := .ptr ctx.ibw.stBid (Int64.ofNat toffD)
  have hfl_next : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "next" =
      some (160, .ptr codeCTy) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "next" = some _)
  have hfl_dc : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "distcode" =
      some (128, .ptr codeConstTy) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "distcode" = some _)
  -- `state->distcode = (code const *)(state->next);`
  refine wpMode_cons_stmt hm ctx.inSpecs ibTB43 _
    (fun s' => ∃ m5, s'.mem = m5 ∧ IbCore ctx strict rv { sf with distcode := vL } sv s' ∧ s'.os = s.os ∧
      MemMutRange s.mem m5 ctx.ibw.stBid 128 136)
    (ib_nolbl_append hrest (ibTailB.drop 1) (fun _ => rfl)) hk hr ?_ ?_
  · rcases s with ⟨regs, stk, mm, os⟩
    obtain ⟨m5, hwr, hc5, _, hmut5⟩ := ib_write_state_ptr (sf' := { sf with distcode := vL })
      128 codeConstTy vL hc (by decide) (by decide) (by decide) (Or.inr ⟨_, _, rfl⟩)
      (fun m' hmut hrd => IbStateAt.set_distcode hc.ibw_inv hc.state_at hmut hrd (Or.inr ⟨_, _, rfl⟩)) rfl
    have hrd160 : Sem.readVal ctx.prog.tags mm ctx.ibw.stBid (Int64.ofInt ((0 : Int64).toInt + (160 : Nat)))
        (.ptr codeCTy) = some vL := by
      have h15 := hc.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [hsn] at h15; exact h15 (fun h => Val.noConfusion h)
    refine vc_set_state_ptr (pty := .ptr codeConstTy) hc hfl_dc rfl (fun K mv hmv hK => ?_) hwr
      ⟨m5, rfl, hc5, rfl, hmut5⟩
    rw [vcExprR_cast_mk, vcExprR_paren_mk]
    refine ib_read_state_ptrf hc hfl_next hrd160 hmv rfl ?_
    unfold vcCast vcPureCast?
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
    exact hK
  rintro cur5 s5 env5 blks5 m5' hr5 ⟨m5, hm5, hc5, hos5, hmut5⟩
  obtain ⟨stblk0, hstb0, _, _, hsz0, _, _⟩ := st_block_meta_of_ibw hc.ibw_inv
  -- `state->distbits = 8;`
  let sf6 : IbFields := { sf with distcode := vL, distbits := 8 }
  refine wpMode_cons_stmt hm ctx.inSpecs ibTB44 _
    (fun s' => ∃ m6, s'.mem = m6 ∧ IbCore ctx strict rv sf6 sv s' ∧ s'.os = s.os ∧
      MemMutRange s5.mem m6 ctx.ibw.stBid 140 144)
    (ib_nolbl_append hrest (ibTailB.drop 2) (fun _ => rfl)) hk hr5 ?_ ?_
  · rcases s5 with ⟨regs, stk, mm, os⟩
    obtain ⟨m6, hwr, hc6, _, hmut6⟩ := ib_write_state_u32 (sf' := sf6) 140 8 hc5
      (by decide) (by decide) (by decide)
      (fun m' hmut hrd => IbStateAt.set_distbits hc5.ibw_inv hc5.state_at hmut hrd (by decide)) rfl
    exact vc_set_state_lit hc5 (ib_fl_u32 ctx "distbits" 140 (by zlib_schema_field_tac)) rfl hwr
      ⟨m6, rfl, hc6, hos5, hmut6⟩
  rintro cur6 s6 env6 blks6 m6' hr6 ⟨m6, hm6, hc6, hos6, hmut6⟩
  obtain ⟨stblk5, hstb5, _, _, hsz5, _, _⟩ := st_block_meta_of_ibw hc5.ibw_inv
  obtain ⟨stblk6, hstb6, _, _, hsz6, _, _⟩ := st_block_meta_of_ibw hc6.ibw_inv
  have hl5 : LensOk ctx s5.mem (fun i => i < sf.nlen + sf.ndist) 15 := by
    rw [hm5]; exact hl.mut hc.ibw_inv hmut5 (by decide)
  have hl6 : LensOk ctx s6.mem (fun i => i < sf.nlen + sf.ndist) 15 := by
    rw [hm6]; exact hl5.mut hc5.ibw_inv hmut6 (by decide)
  -- `ret = inflate_table(DISTS, state->lens + state->nlen, state->ndist, ...);`
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hb11, _, _, _, _, _, _, _, _, _, _, _, _, _, r10, _, _,
    r13, _, r15⟩ := hc6.state_at
  have hb11 : sf.ndist < 2 ^ 32 := by omega
  have hrdT6 : Sem.readVal ctx.prog.tags s6.mem ctx.ibw.stBid (Int64.ofNat 160) huffCodeCTy.ptr =
      some (.ptr ctx.ibw.stBid (Int64.ofNat toffD)) := by
    rw [ib_readVal_ptr_ty _ _ _ _ _ codeCTy]
    have h15 := r15 (by rw [show sf6.snext = _ from hsn]; exact fun h => by cases h)
    rw [show sf6.snext = _ from hsn] at h15; exact h15
  have hrdB6 : Sem.readVal ctx.prog.tags s6.mem ctx.ibw.stBid (Int64.ofNat 140) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 8)) := r10 (show (8 : Nat) < 2 ^ 32 by decide)
  have hreadsD : ∀ i < sf.ndist, ∃ v : BitVec 16,
      Sem.readVal ctx.prog.tags s6.mem ctx.ibw.stBid (Int64.ofNat (168 + 2 * sf.nlen + 2 * i)) (.int .u16) =
        some (.int .u16 v) ∧ v.toNat ≤ (if 2 = 0 then 7 else 15) := fun i hi => by
    obtain ⟨_, v, hv, hvb⟩ := hl6 (sf.nlen + i) (by dsimp only; omega)
    refine ⟨v, ?_, by simpa using hvb⟩
    rw [show 168 + 2 * sf.nlen + 2 * i = 168 + 2 * (sf.nlen + i) by omega]; exact hv
  have hpreD := ib_table_pre hc6 2 (168 + 2 * sf.nlen) sf.ndist 140 8 toffD 400 (by decide)
    ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨q3, by omega⟩⟩
    ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => by decide⟩
    (by decide) (by decide) (by omega) (by omega) (by omega) (Or.inr rfl) hreadsD hrdT6 hrdB6
    (by omega) (by omega) (by decide) (by omega)
  refine wpMode_cons_stmt hm ctx.inSpecs (.expr ibDistsCallE) _
    (fun s' => ∃ (r : BitVec 32) (D : Nat) (v : Val),
      IbCore ctx strict { rv with ret := .int .i32 r } { sf6 with snext := v, distbits := D } sv s' ∧
      s'.os = s.os ∧
      LocalEffect s6.mem s'.mem s6.os s6.os (ibTableRanges ctx 140 toffD) (fun _ => False) (fun _ => False)
        (fun _ => False) ∧
      (r = 0 → 1 ≤ D ∧ D ≤ 15 ∧ ∃ usedD, v = .ptr ctx.ibw.stBid (Int64.ofNat (toffD + 4 * usedD)) ∧
        2 ^ D ≤ usedD ∧ (2 = 1 → usedD ≤ 1332) ∧ (2 = 2 → usedD ≤ 400) ∧
        PrefixCodeTable ctx.prog.tags s'.mem (.ptr ctx.ibw.stBid (Int64.ofNat toffD)) D usedD (decide (2 = 2))))
    (ib_nolbl_append hrest (ibTailB.drop 3) (fun _ => rfl)) hk hr6 ?_ ?_
  · rcases s6 with ⟨regs, stk, mm, os⟩
    have hregs0 : regs = mkIbRegs ctx rv := hc6.regs_eq
    have hstk0 : stk = ctx.stkEnv := hc6.stack_eq
    subst hregs0 hstk0
    refine vc_table_call_gen (en := "DISTS") (ev := 2) hc6 rfl rfl
      (ib_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_DISTS) (by decide) (by omega)
      (fun K mv hmv hK => ib_lens_plus_nlen_expr hc6 hmv (by show sf.nlen ≤ 320; omega) hK)
      (fun K mv hmv hK => ib_read_state_u32 hc6 (ib_fl_u32 ctx "ndist" 152 (by zlib_schema_field_tac))
        (r13 (show sf.ndist < 2 ^ 32 by omega)) hmv rfl hK)
      (ib_fl_u32 ctx "distbits" 140 (by zlib_schema_field_tac)) rfl hpreD
      (fun rv' m' os' hpo => ?_)
    obtain ⟨r, D, v, hrv, hos', hc', heff, hsucc⟩ :=
      ib_table_post_dist hfp hc6 (by decide) hpreD hrdT6 hrdB6 (by decide) (by omega) (by omega)
        (by change _ + 4 * 400 ≤ 8312; omega) hpo
    subst hos'
    refine ⟨r, hrv, r, D, v, hc'.with_regs _ (Or.inl ⟨_, rfl⟩) hc'.len_ty hc'.from_ty hc'.copy_ty
      hc'.bits_le hc'.hold_lt hc'.have_lt hc'.in_buf hc'.win_ok, hos6, heff, hsucc⟩
  rintro cur7 s7 env7 blks7 m7' hr7 ⟨r, D, v, hc7, hos7, heffD, hsuccD⟩
  -- `if (ret) { ...; break; }`
  refine wpMode_cons_stmt hm ctx.inSpecs (ibTableRetCheck "invalid distances set") _
    (fun s' => IbCore ctx strict { rv with ret := .int .i32 r } { sf6 with snext := v, distbits := D } sv s' ∧
      s'.mem = s7.mem ∧ s'.os = s7.os ∧ r = 0)
    (ib_nolbl_append hrest (ibTailB.drop 4) (fun _ => rfl)) hk hr7
    (vc_table_ret_check (by decide) hc7 rfl (fun s' hc' _ => hbadb _ _ _ _ hc' rfl)
      (fun h0 => ⟨hc7, rfl, rfl, h0⟩)) ?_
  rintro cur8 s8 env8 blks8 m8' hr8 ⟨hc8, hm8, hos8, h0⟩
  obtain ⟨hD1, hD15, usedD, hv, hDu, _, hud, hpctD⟩ := hsuccD h0
  -- `state->mode = LEN;`
  refine wpMode_cons_stmt hm ctx.inSpecs (.expr (ibSetMode "LEN")) rest
    (fun s' => IbCore ctx strict { rv with ret := .int .i32 r }
        { ({ sf6 with snext := v, distbits := D } : IbFields) with mode := MODE_LEN } sv s' ∧
      s'.os = s8.os ∧ MemMutRange s8.mem s'.mem ctx.ibw.stBid 8 12)
    hrest hk hr8
    (vc_set_mode_mut hc8 rfl rfl
      (ib_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_LEN) (by decide)
      (fun s' hc' hos hmut => ⟨hc', hos, hmut⟩)) ?_
  rintro cur9 s9 env9 blks9 m9 hr9 ⟨hc9, hos9, hmut9⟩
  obtain ⟨stblk7, hstb7, _, _, hsz7, _, _⟩ := st_block_meta_of_ibw hc7.ibw_inv
  obtain ⟨stblk8, hstb8, _, _, hsz8, _, _⟩ := st_block_meta_of_ibw hc8.ibw_inv
  obtain ⟨stblk9, hstb9, _, _, hsz9, _, hba9⟩ := st_block_meta_of_ibw hc9.ibw_inv
  have hud' : usedD ≤ 400 := hud rfl
  have hL10 : L ≤ 10 := ib_pow_bound hLu (by omega)
  have hD8 : D ≤ 8 := ib_pow_bound hDu (by omega)
  have hdisD : ∀ (o : Nat) (ty : CTy), 1384 ≤ o → o + sizeofTy ctx.prog.tags ty ≤ toffD →
      ∀ r ∈ ibTableRanges ctx 140 toffD, r.1 = ctx.ibw.stBid → r.2.2 ≤ o ∨ o + sizeofTy ctx.prog.tags ty ≤ r.2.1 := by
    intro o ty h1 h2 r hr _
    simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  have hdisj : ∀ o, DisjointFrom (.ptr ctx.ibw.stBid o) (fun b => b = ctx.ibw.winBid) := fun o b hb' => by
    simp only [PtrBlock, Option.some.injEq] at hb'
    subst hb'; exact fun h => ctx.blocks_disj.2.2 h.symm
  have hpctL : PrefixCodeTable ctx.prog.tags s9.mem (.ptr ctx.ibw.stBid (Int64.ofNat 1384)) L usedL false := by
    refine ib_pct_transport (m1 := s.mem) hstb9 hsz9 hba9 (by decide) (by decide) (by omega)
      (fun o ty h1 h2 => ?_) hpct
    rw [ib_st_readVal_pres_mut hmut9 hstb8 hsz8 o ty (by omega) (by omega), hm8,
      ib_st_readVal_pres heffD (ibTableRanges_touch ctx 140 toffD) hstb6 hsz6 o ty (by omega)
        (hdisD o ty h1 (by omega)),
      hm6, ib_st_readVal_pres_mut hmut6 hstb5 hsz5 o ty (by omega) (by omega), hm5,
      ib_st_readVal_pres_mut hmut5 hstb0 hsz0 o ty (by omega) (by omega)]
  have hpctD' : PrefixCodeTable ctx.prog.tags s9.mem vL D usedD true := by
    refine ib_pct_transport (m1 := s7.mem) hstb9 hsz9 hba9 (by omega) (by omega) (by omega)
      (fun o ty h1 h2 => ?_) hpctD
    rw [ib_st_readVal_pres_mut hmut9 hstb8 hsz8 o ty (by omega) (by omega), hm8]
  let sf8 : IbFields := { ({ sf6 with snext := v, distbits := D } : IbFields) with mode := MODE_LEN }
  have e1 : sf8.lencode = .ptr ctx.ibw.stBid (Int64.ofNat 1384) := hlc
  have e2 : sf8.lenbits = L := hlb
  have e3 : sf8.distcode = vL := rfl
  have e4 : sf8.distbits = D := rfl
  have hIb : IbLenTables ctx s9.mem sf8 := by
    refine ⟨by rw [e2]; exact hL1, by rw [e2]; exact hL10, by rw [e4]; exact hD1, by rw [e4]; exact hD8,
      ⟨usedL, hu, by rw [e1]; exact hdisj _, Or.inl ⟨0, by rw [e1], by omega⟩, by rw [e1, e2]; exact hpctL⟩,
      ⟨usedD, hud', by rw [e3]; exact hdisj _, Or.inl ⟨usedL, by rw [e3], by omega⟩,
        by rw [e3, e4]; exact hpctD'⟩⟩
  exact hnext _ _ _ _ cur9 env9 blks9 m9 hr9 hc9 rfl hIb hb
    (fun hs => by rw [hos9, hos8, hos7]; exact hme hs)

end Zlib.Proof.Infback
