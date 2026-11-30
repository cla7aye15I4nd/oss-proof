import Zlib.Proof.Gzlib.SeekCopy

/-! # `gzseek64` Rewind & Overflow-Guard Tails (`Zlib.Proof.GzlibSeekRew`)
Isolates `gzseek64_tail6_vc` and `gzseek64_tail10_vc` so `GzlibSeek` stays well under memory limits. -/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzlib Zlib.Proof.GzlibCore

set_option maxRecDepth 200000

theorem vcStmtListGen_cons_noGoto {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy}
    {k : ContPost} {s : SymState} {hd hd2 : AnnStmt} {tl : List AnnStmt}
    (hnl1 : ∀ lbl, AnnStmt.annHasLabelList lbl [hd] = false := by intro _; rfl)
    (hnl2 : ∀ lbl, AnnStmt.annHasLabelList lbl (hd2 :: tl) = false := by intro _; rfl)
    (h1 : vcStmtGen strict prog cfg contracts baseEnv retTy
      { k with normal := fun s1 => vcStmtListGen strict prog cfg contracts baseEnv retTy k s1 (hd2 :: tl) } s hd) :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k s (hd :: hd2 :: tl) :=
  vcStmtListGen_split1 _ hnl1 hnl2 h1 (fun _ hs => hs)

macro "gz_cons" : tactic => `(tactic| refine vcStmtListGen_cons_noGoto (by intro _; rfl) (by intro _; rfl) ?_)

theorem vcStmt_if_logAnd_none {strict : Bool} {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy}
    {kNorm kb kc : SymState → Prop} {kr : Val → Mem → OSState → Prop} {kg : String → SymState → Prop}
    {s : SymState} {l r : CExpr} {t : AnnStmt} {P Q : Bool}
    (hl : vcExprR prog cfg contracts baseEnv s [] [] l (fun v _ s1 _ _ => v = .int .i32 (if P then 1 else 0) ∧ s1 = s))
    (hr : P = true → vcExprR prog cfg contracts baseEnv s [] [] r (fun v _ s1 _ _ => v = .int .i32 (if Q then 1 else 0) ∧ s1 = s))
    (ht : P = true → Q = true → vcStmtGen strict prog cfg contracts baseEnv retTy { normal := kNorm, onBreak := kb, onContinue := kc, onReturn := kr, onGoto := kg } s t)
    (hf : (P = false ∨ Q = false) → kNorm s) :
    vcStmtGen strict prog cfg contracts baseEnv retTy { normal := kNorm, onBreak := kb, onContinue := kc, onReturn := kr, onGoto := kg } s (.ifStmt (.logAnd l r) t none) :=
  vcStmt_if_logAnd_pure hl hr ht hf

set_option hygiene false in
local macro "seek_omega" : tactic => `(tactic| (
  try clear hk; try clear specs; try clear hlu_rw; try clear hret_m1_ro
  try clear hhow_f; try clear hhow_opt; try clear hsat; try clear hsx
  try clear hinv0; try clear hgz_blk; try clear hmr; try clear hfresh; try clear hlib
  try clear hok_g; try clear hok_x; try clear hxp_b; try clear h
  try dsimp only [IntKind.bits] at *
  omega))

def gzseek64Tail10 : List AnnStmt :=
  match annotateCStmt {} gzlibTU_fn_gzseek64.body with
  | .block ss => ss.drop 9
  | _ => []

theorem gzseek64_tail6_vc {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {gw : GzWitness} {off0 pos0 pos1 : BitVec 64} {wh0 : BitVec 32} {k : ContPost}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hinv0 : GzStateInv prog.tags gEnv m gw)
    (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList)
    (hpos1_lo : 0 ≤ pos1.toInt) (hpos1_hi : pos1.toInt ≤ 2 ^ 63 - 1)
    (hg3 : ∀ xPos : Int, readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos → xPos < 0 → pos1.toInt ≤ (2 ^ 63 - 1 : Int) + xPos)
    (hk : k.onReturn = (fnEntryPost gzlibTU_fn_gzseek64 (GzFileMutPost prog gEnv (fun v => ∃ r : BitVec 64, v = .int .i64 r)) m os [.ptr gw.gzBid 0, .int .i64 off0, .int .i32 wh0]).onReturn) :
    vcStmtListGen true prog zlibPointerConfig (gzseek64Specs h userExt).toContracts prog.globalEnv
      (.typedef "z_off64_t" (.int .i64)) k
      { regs := RegEnv.set [("state", .ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)), ("pos", .int .i64 pos0, .typedef "z_off64_t" (.int .i64)),
          ("ret", .undef, .typedef "z_off64_t" (.int .i64)), ("n", .undef, .int .u32), ("whence", .int .i32 wh0, .int .i32),
          ("offset", .int .i64 off0, .typedef "z_off64_t" (.int .i64)), ("file", .ptr gw.gzBid 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))] "pos" (.int .i64 pos1) (.typedef "z_off64_t" (.int .i64)),
        stack := [], mem := m, os := os } gzseek64Tail6 := by
  dsimp only [gzseek64Tail6, gzlibTU_fn_gzseek64, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.reverse, List.reverseAux, List.drop]
  let specs := gzseek64Specs h userExt
  have hlu_rw : specs.toContracts "gzrewind" = some (gzrewindSpec h userExt).spec.toCallContract := by
    have h1 : specs "gzrewind" = some (gzrewindSpec h userExt).spec := (gzrewindSpec h userExt).insert_lookup _
    simp [SpecEnv.toContracts, h1]
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hgz_inv := hinv0
  rcases hgz_inv with ⟨-, hgz_blk, ⟨_, -, -, hpath_f⟩, -, mode, _, _, _, _, _, _, _, _, _, _, xHave, xPos,
    f1, -, -, -, -, -, -, -, -, -, -, f12, f13, b1, -, -, -, -, -, -, -, -, -, hmr, -, -, -, -⟩
  have hok_g := gzStateLayoutOK_of_init h; have hok_x := gzFileLayoutOK_of_init h
  have hsat : StructAt prog.tags m gw.gzBid 0 gzStateSchema true (FieldVals.empty.set "mode" (.int .i32 (BitVec.ofInt 32 mode))) :=
    (gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f1).2.2
  have hsx : StructAt prog.tags m gw.gzBid 0 gzFileSchema true ((FieldVals.empty.set "have" (.int .u32 (BitVec.ofNat 32 xHave))).set "pos" (.int .i64 (BitVec.ofInt 64 xPos))) :=
    ((by simpa using gzState_x_member hsat hok_x : StructAt prog.tags m gw.gzBid 0 gzFileSchema true FieldVals.empty).withField
      (by gz_schema_field_tac) (readVal_u32_of_readNatField?_schema hok_x rfl (by gz_schema_field_tac) rfl f12).2).withField
      (by gz_schema_field_tac) (readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13).2.2
  have hmi : (BitVec.ofInt 32 mode).toInt = mode := by rcases b1 with rfl | rfl <;> decide
  obtain ⟨hxp_lo, hxp_hi, -⟩ := readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13
  have hpi : (BitVec.ofInt 64 xPos).toInt = xPos := by rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by seek_omega) (by seek_omega)
  have hgz_ne_err : gw.gzBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.gzBid (by simp [GzWitness.ownedList])).2
  have hret_m1_ro : ∀ {r1 : RegEnv} {k1 : ContPost} (m1 : Mem) (os1 : OSState),
      OSLocalEffect m m1 os os1 [] (fun _ => False) (fun _ => False) (fun _ => False) → os1.strerrorBlk = os.strerrorBlk →
      (hk1 : k1.onReturn = k.onReturn := by rfl) →
      vcStmtGen true prog zlibPointerConfig specs.toContracts prog.globalEnv (.typedef "z_off64_t" (.int .i64))
        k1 { regs := r1, stack := [], mem := m1, os := os1 } (.returnStmt (some (.unary .neg (.lit 1)))) := fun m1 os1 he1 hs1 hk1 => by
    unfold vcStmtGen; refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32_to_i64 rfl ?_)
    dsimp only [SymState.exitFn, List.map]; rw [hk1, hk, hfs]; exact ⟨⟨_, rfl⟩, hs1, Or.inl he1⟩
  have hhow_opt : mode = 7247 → ∃ how : Int, readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "how" = some how := fun hr => let ⟨_, hw, _, _, _, hh, _⟩ := hmr hr; ⟨hw, hh⟩
  let Q_cp : Bool := if hmr_eq : mode = 7247 then decide ((hhow_opt hmr_eq).choose = 1) else false
  gz_cons
  refine vcStmt_if_logAnd_none (P := decide (mode = 7247)) (Q := Q_cp)
    (by unfold vcExprR; gz_read h, hsat, "mode"; unfold vcExprR; refine vcBinary_i32_eq ?_; rw [hmi, show (BitVec.ofInt 32 7247).toInt = 7247 by decide]; exact ⟨rfl, rfl⟩)
    (fun hPt => by
      have hmr_eq : mode = 7247 := by simpa using hPt
      have hhow_f := (hhow_opt hmr_eq).choose_spec; let how := (hhow_opt hmr_eq).choose
      have hsat_h := hsat.withField (by gz_schema_field_tac : gzStateSchema.field? "how" = some _) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hhow_f).2.2
      have hhi : (BitVec.ofInt 32 how).toInt = how := by obtain ⟨h1, h2, _⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hhow_f; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
      unfold vcExprR; gz_read h, hsat_h, "how"; unfold vcExprR; refine vcBinary_i32_eq ?_; rw [hhi, show (BitVec.ofInt 32 1).toInt = 1 by decide]; refine ⟨?_, rfl⟩; dsimp only [Q_cp, how]; simp [hmr_eq])
    (fun hPt _ => by
      have hmr_eq : mode = 7247 := by simpa using hPt
      exact gzseek64_copy_body_vc h userExt hlib hinv0 hfresh (hmr_eq ▸ f1) hpos1_lo hpos1_hi hg3 hk)
    (fun _ => by
      refine vcStmtListGen_split1 (gzseek64AfterRewindInv prog gEnv m0 m os0 os gw off0 pos0 pos1 wh0) (by intro _; rfl) (by intro _; rfl) ?_ ?_
      · unfold vcStmtGen; unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.set, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
        refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
        refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
        refine vcBinary_i64_cmp (Or.inr (Or.inr (Or.inl rfl))) rfl rfl ?_; rw [hpi]; simp only [Sem.cmpOrd]
        by_cases hlt_xp : pos1.toInt < xPos
        · simp only [hlt_xp, decide_true, ↓reduceIte]; apply vcBranch_int_ne_zero (by decide)
          unfold vcStmtGen; gz_cons; unfold vcStmtGen; unfold vcExprR; gz_read h, hsat, "mode"; unfold vcExprR; refine vcBinary_i32_ne ?_
          rw [hmi, show (BitVec.ofInt 32 7247).toInt = 7247 by decide]
          rcases b1 with rfl | rfl
          · simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]; apply vcBranch_int_eq_zero rfl
            rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; unfold vcExprR; unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.set, RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
            refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gzrewind ?_; try dsimp only [CTy.unqual]; rw [hlu_rw]
            refine ⟨(gzrewindSpec h userExt).sym_eq, (gzrewindSpec h userExt).retTy_eq.symm, by rw [(gzrewindSpec h userExt).paramTys_eq], (gzrewindSpec h userExt).variadic_eq.symm, ?_⟩
            unfold vcCallArgs; unfold vcExprR; dsimp only [RegEnv.set, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩; unfold vcCallArgs
            change match Sem.coerceCallArgs m (gzrewindSpec h userExt).spec.paramTys (gzrewindSpec h userExt).spec.variadic
                [(.ptr gw.gzBid 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))] with
              | some coerced => _ | none => False
            have hco_rw : Sem.coerceCallArgs m (gzrewindSpec h userExt).spec.paramTys (gzrewindSpec h userExt).spec.variadic [(.ptr gw.gzBid 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))] = some [.ptr gw.gzBid 0] := by
              rw [(gzrewindSpec h userExt).paramTys_eq, (gzrewindSpec h userExt).variadic_eq]; rfl
            rw [hco_rw, (gzrewindSpec h userExt).pre_eq, (gzrewindSpec h userExt).post_eq]
            refine ⟨⟨hlib, .ptr gw.gzBid 0, [], rfl, rfl, Or.inr ⟨gw, rfl, hinv0, hfresh⟩⟩, fun rv_rw m1 os1 ⟨⟨r_rw, hr_rw⟩, hstr1, hdisj1⟩ => ?_⟩
            subst hr_rw; refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcBinary_i32_eq ?_)
            rcases hdisj1 with ⟨hm1_eq, heff1⟩ | ⟨h0_eq, gb1, fr1, hargs1, heff1, hall1⟩
            · injection hm1_eq with _ hr1; subst hr1
              apply vcBranch_int_ne_zero (by decide); exact hret_m1_ro m1 os1 heff1 hstr1
            · injection h0_eq with _ hr0; subst hr0; injection hargs1 with hpe _; injection hpe with hgb1; subst hgb1
              apply vcBranch_int_eq_zero (by decide)
              obtain ⟨hinv1, hfr1, hpos1_r, hhave1_r, _, _, hsafe1⟩ := hall1 gw rfl hinv0
              have hlib1 : LibGlobalsOk prog gEnv m0 os0 m1 os1 := OSLocalEffect.to_libGlobalsOk hlib heff1 (fun b hm0b _ => ⟨touchesBlock_nil b,
                fun heq => by subst heq; have hn0 := (hfresh gw.gzBid (by simp [GzWitness.ownedList])).1; cases hm0 : m0.blocks gw.gzBid <;> simp [hm0] at hm0b hn0,
                fun hf => by have hm := (hfr1 b).mp hf; have hn0 := (hfresh b (by simp [GzWitness.ownedList, hm])).1; cases hm0 : m0.blocks b <;> simp [hm0] at hm0b hn0, fun _ => hstr1⟩) (fun _ => hstr1)
              try dsimp only; rw [exitBlock_same_len]
              have heff1' : OSLocalEffect m m1 os os1 [] (fun b => true = true ∧ b = gw.gzBid) (fun _ => False) (fun b => true = true ∧ gw.msg? = some b) :=
                (heff1.mono (fun _ _ hc => hc) (fun _ hc => hc) (fun _ hb => ⟨rfl, hb⟩) (fun _ hc => hc)).congr_freed
                  fun b => ⟨fun hf => ⟨rfl, (hfr1 b).mp hf⟩, fun ⟨_, hm⟩ => (hfr1 b).mpr hm⟩
              exact ⟨rfl, hstr1, true, 0, 0, rfl, hinv1, hlib1, heff1', hhave1_r, hpos1_r, by seek_omega, by seek_omega, hsafe1⟩
          · apply vcBranch_int_ne_zero (by decide); exact hret_m1_ro m os (OSLocalEffect.refl m os) rfl
        · simp only [hlt_xp, decide_false, Bool.false_eq_true, ↓reduceIte]; apply vcBranch_int_eq_zero rfl
          have heff0' : OSLocalEffect m m os os [] (fun b => false = true ∧ b = gw.gzBid) (fun _ => False) (fun b => false = true ∧ gw.msg? = some b) :=
            ((OSLocalEffect.refl m os).mono (fun _ _ hc => hc) (fun _ hc => hc) (fun _ hc => False.elim hc) (fun _ hc => hc)).congr_freed
              fun _ => ⟨False.elim, fun ⟨hc, _⟩ => Bool.noConfusion hc⟩
          exact ⟨rfl, rfl, false, xHave, xPos, rfl, hinv0, hlib, heff0', f12, f13, by seek_omega, by by_cases hx : xPos < 0; (have := hg3 xPos f13 hx; seek_omega); seek_omega, id, id⟩
      · exact gzseek64_tail4_vc h userExt hinv0 hfresh hgz_ne_err hpos1_hi hk)

theorem gzseek64_tail10_vc {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {gw : GzWitness} {off0 pos0 : BitVec 64} {wh0 : BitVec 32} {k : ContPost}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hinv0 : GzStateInv prog.tags gEnv m gw)
    (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList)
    (hpos0_lo : -2 ^ 32 < pos0.toInt) (hpos0_hi : pos0.toInt ≤ 2 ^ 63 - 1)
    (hk : k.onReturn = (fnEntryPost gzlibTU_fn_gzseek64 (GzFileMutPost prog gEnv (fun v => ∃ r : BitVec 64, v = .int .i64 r)) m os [.ptr gw.gzBid 0, .int .i64 off0, .int .i32 wh0]).onReturn) :
    vcStmtListGen true prog zlibPointerConfig (gzseek64Specs h userExt).toContracts prog.globalEnv
      (.typedef "z_off64_t" (.int .i64)) k
      { regs := [("state", .ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)), ("pos", .int .i64 pos0, .typedef "z_off64_t" (.int .i64)),
          ("ret", .undef, .typedef "z_off64_t" (.int .i64)), ("n", .undef, .int .u32), ("whence", .int .i32 wh0, .int .i32),
          ("offset", .int .i64 off0, .typedef "z_off64_t" (.int .i64)), ("file", .ptr gw.gzBid 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))],
        stack := [], mem := m, os := os } gzseek64Tail10 := by
  dsimp only [gzseek64Tail10, gzlibTU_fn_gzseek64, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.reverse, List.reverseAux, List.drop]
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hgz_inv := hinv0
  rcases hgz_inv with ⟨-, hgz_blk, ⟨_, -, -, hpath_f⟩, -,
    _, _, _, _, _, _, _, _, _, _, _, xHave, xPos, -, -, -, -, -, -, -, -, -, -, -, f12, f13,
    -, -, -, -, -, -, -, b8, b9, -, -, -, -, -, -⟩
  change xPos + (xHave : Int) ≤ 2 ^ 63 - 1 at b9
  have hok_g := gzStateLayoutOK_of_init h; have hok_x := gzFileLayoutOK_of_init h
  have hsat := gzState_to_structAt_empty h hgz_blk hpath_f
  have hsx : StructAt prog.tags m gw.gzBid 0 gzFileSchema true ((FieldVals.empty.set "have" (.int .u32 (BitVec.ofNat 32 xHave))).set "pos" (.int .i64 (BitVec.ofInt 64 xPos))) :=
    ((by simpa using gzState_x_member hsat hok_x : StructAt prog.tags m gw.gzBid 0 gzFileSchema true FieldVals.empty).withField
      (by gz_schema_field_tac) (readVal_u32_of_readNatField?_schema hok_x rfl (by gz_schema_field_tac) rfl f12).2).withField
      (by gz_schema_field_tac) (readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13).2.2
  obtain ⟨hxp_lo, hxp_hi, -⟩ := readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13
  have hpi : (BitVec.ofInt 64 xPos).toInt = xPos := by rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by seek_omega) (by seek_omega)
  have hret_m1_ro : ∀ {r1 : RegEnv} {k1 : ContPost} (m1 : Mem) (os1 : OSState),
      OSLocalEffect m m1 os os1 [] (fun _ => False) (fun _ => False) (fun _ => False) → os1.strerrorBlk = os.strerrorBlk →
      (hk1 : k1.onReturn = k.onReturn := by rfl) →
      vcStmtGen true prog zlibPointerConfig (gzseek64Specs h userExt).toContracts prog.globalEnv (.typedef "z_off64_t" (.int .i64))
        k1 { regs := r1, stack := [], mem := m1, os := os1 } (.returnStmt (some (.unary .neg (.lit 1)))) := fun m1 os1 he1 hs1 hk1 => by
    unfold vcStmtGen; refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32_to_i64 rfl ?_)
    dsimp only [SymState.exitFn, List.map]; rw [hk1, hk, hfs]; exact ⟨⟨_, rfl⟩, hs1, Or.inl he1⟩
  -- 5. `if (pos > 0 && offset > GZ_OFF_MAX - pos) return -1;`
  gz_cons
  refine vcStmt_if_logAnd_none (P := decide (0 < pos0.toInt)) (Q := decide ((2 ^ 63 - 1 : Int) - pos0.toInt < off0.toInt))
    (by unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
        unfold vcExprR; refine vcBinary_i64_i32_cmp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) rfl rfl ?_
        refine ⟨?_, rfl⟩; simp only [IntKind.bits, show (BitVec.ofInt 32 0).toInt = 0 by decide, Sem.cmpOrd])
    (fun hp_t => by
      have hp_pos : 0 < pos0.toInt := by simpa using hp_t
      unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
      unfold vcExprR; refine vcExprR_gz_off_max ?_; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
      have hmax_i : (BitVec.ofInt 64 (2 ^ 63 - 1)).toInt = 2 ^ 63 - 1 := by decide
      refine vcBinary_i64_sub rfl rfl (by unfold IntKind.inRange IntKind.minVal IntKind.maxVal; rw [hmax_i]; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; seek_omega) ?_
      refine vcBinary_i64_cmp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) rfl rfl ?_
      have hsub_i : (BitVec.ofInt 64 (2 ^ 63 - 1) - pos0).toInt = (2 ^ 63 - 1 : Int) - pos0.toInt := by
        rw [BitVec.toInt_sub, hmax_i]; exact Int.bmod_eq_of_le (by seek_omega) (by seek_omega)
      rw [hsub_i]; simp only [Sem.cmpOrd, show (off0.toInt > (2 ^ 63 - 1 : Int) - pos0.toInt) ↔ ((2 ^ 63 - 1 : Int) - pos0.toInt < off0.toInt) by seek_omega]; (first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, trivial⟩ | exact ⟨trivial, rfl⟩ | exact ⟨trivial, trivial⟩))
    (fun _ _ => hret_m1_ro m os (OSLocalEffect.refl m os) rfl) (fun hguard1 => ?_)
  have hg1 : pos0.toInt > 0 → off0.toInt ≤ (2 ^ 63 - 1 : Int) - pos0.toInt := fun hp => by
    rcases hguard1 with hf | hf; exact False.elim ((by simpa using hf : ¬ 0 < pos0.toInt) hp); have := of_decide_eq_false hf; seek_omega
  -- 6. `if (offset < -pos) return -1;`
  gz_cons; unfold vcStmtGen; unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩; unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  have hp64 : IntKind.i64.promote = .i64 := rfl
  unfold vcUnary; dsimp only [CTy.intKind?, CTy.unqual, vcIntUnOp, valIntNum, Sem.ofIntCast]; rw [hp64]; simp only [IntKind.signed, IntKind.bits, ↓reduceIte]
  refine ⟨fun _ => by unfold IntKind.inRange IntKind.minVal IntKind.maxVal; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; seek_omega, ?_⟩
  refine vcBinary_i64_cmp (Or.inr (Or.inr (Or.inl rfl))) rfl rfl ?_
  have hneg_i : (BitVec.ofInt 64 (-pos0.toInt)).toInt = -pos0.toInt := by rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by seek_omega) (by seek_omega)
  rw [hneg_i]; simp only [Sem.cmpOrd]
  by_cases hg2 : off0.toInt < -pos0.toInt
  · simp only [hg2, decide_true, ↓reduceIte]; apply vcBranch_int_ne_zero (by decide); exact hret_m1_ro m os (OSLocalEffect.refl m os) rfl
  · simp only [hg2, decide_false, Bool.false_eq_true, ↓reduceIte]; apply vcBranch_int_eq_zero rfl; try dsimp only
    have hoff0_hi : off0.toInt < 2 ^ 63 := @BitVec.toInt_lt 64 off0
    have hpos1_lo_sum : 0 ≤ pos0.toInt + off0.toInt := by seek_omega
    have hpos1_hi_sum : pos0.toInt + off0.toInt ≤ 2 ^ 63 - 1 := by by_cases hp : pos0.toInt > 0; (have := hg1 hp; seek_omega); seek_omega
    -- 7. `pos += offset;`
    gz_cons; unfold vcStmtGen; unfold vcExprDiscard; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, Sem.assignOpToBin?, ite_bool_true, ite_bool_false, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, by decide, rfl, rfl, Val.noConfusion, ?_⟩
    refine vcBinary_i64_addsub (Or.inl rfl) rfl rfl (by unfold IntKind.inRange IntKind.minVal IntKind.maxVal; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; seek_omega) ?_
    simp only [↓reduceIte]; refine vcCast_i64 rfl ⟨vst_int _, vcBindVal_i64 fun pos1 hpos1 => ?_⟩; try dsimp only
    have hpos1_i : pos1.toInt = pos0.toInt + off0.toInt := by
      rw [hpos1, BitVec.toInt_add]; exact Int.bmod_eq_of_le (by seek_omega) (by seek_omega)
    -- 8. `if (state->x.pos < 0 && pos > GZ_OFF_MAX + state->x.pos) return -1;`
    gz_cons
    refine vcStmt_if_logAnd_none (P := decide (xPos < 0)) (Q := decide ((2 ^ 63 - 1 : Int) + xPos < pos1.toInt))
      (by unfold vcExprR; refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
          unfold vcExprR; refine vcBinary_i64_i32_cmp (Or.inr (Or.inr (Or.inl rfl))) rfl rfl ?_
          simp only [IntKind.bits, hpi, show (BitVec.ofInt 32 0).toInt = 0 by decide, Sem.cmpOrd]; (first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, trivial⟩ | exact ⟨trivial, rfl⟩ | exact ⟨trivial, trivial⟩))
      (fun hxp_neg => by
        have hxn : xPos < 0 := by simpa using hxp_neg
        unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.set, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
        unfold vcExprR; refine vcExprR_gz_off_max ?_
        refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
        have hmax_i : (BitVec.ofInt 64 (2 ^ 63 - 1)).toInt = 2 ^ 63 - 1 := by decide
        refine vcBinary_i64_addsub (Or.inl rfl) rfl rfl (by unfold IntKind.inRange IntKind.minVal IntKind.maxVal; rw [hmax_i, hpi]; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; seek_omega) ?_
        refine vcBinary_i64_cmp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) rfl rfl ?_
        simp only [↓reduceIte]
        have hadd_i : (BitVec.ofInt 64 (2 ^ 63 - 1) + BitVec.ofInt 64 xPos).toInt = (2 ^ 63 - 1 : Int) + xPos := by
          rw [BitVec.toInt_add, hmax_i, hpi]; exact Int.bmod_eq_of_le (by seek_omega) (by seek_omega)
        rw [hadd_i]; simp only [Sem.cmpOrd, show (pos1.toInt > (2 ^ 63 - 1 : Int) + xPos) ↔ ((2 ^ 63 - 1 : Int) + xPos < pos1.toInt) by seek_omega]; (first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, trivial⟩ | exact ⟨trivial, rfl⟩ | exact ⟨trivial, trivial⟩))
      (fun _ _ => hret_m1_ro m os (OSLocalEffect.refl m os) rfl) (fun hg3_or => ?_)
    have hg3 : ∀ xp : Int, readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xp → xp < 0 → pos1.toInt ≤ (2 ^ 63 - 1 : Int) + xp := fun xp hxp hxn => by
      rw [f13] at hxp; cases hxp
      rcases hg3_or with hf | hf; exact False.elim ((by simpa using hf : ¬ xPos < 0) hxn); have := of_decide_eq_false hf; seek_omega
    exact gzseek64_tail6_vc h userExt hlib hinv0 hfresh (by seek_omega) (by seek_omega) hg3 hk

end Zlib.Proof
