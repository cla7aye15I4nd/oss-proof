import Zlib.Proof.Gzread.Load.VC6

/-! # `gz_load` loop rule, proof (`Zlib.Proof.GzreadLoadVC7`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem inBounds_ofNat {blk : Block} {a n : Nat} (h : a + n ≤ blk.size) (ha : a < 2 ^ 63) :
    Mem.inBounds blk (Int64.ofNat a) n = true := by
  have hi : (Int64.ofNat a).toInt = (a : Int) := by
    change (BitVec.ofNat 64 a).toInt = (a : Int)
    rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  simp only [Mem.inBounds, hi, Int.toNat_natCast, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, h⟩

theorem gzLoad_loop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {k : ContPost} {c : CallContract}
    {m3 : Mem} {os3 : OSState} {gz bb : BlockId} {bo : Nat} {len : BitVec 32} {hb : BlockId} {hoff : Int64}
    {fdv : BitVec 32} {gblk bblk3 : Block}
    (hfd3 : Sem.readVal prog.tags m3 gz (Int64.ofInt (Int64.toInt 0 + ((28 : Nat) : Int))) (.int .i32) = some (.int .i32 fdv))
    (hgz3 : m3.blocks gz = some gblk) (hgze : gz ≠ os3.errnoBlk) (hgzs : os3.strerrorBlk ≠ some gz)
    (hbb3 : m3.blocks bb = some bblk3) (hbbrw : bblk3.perm = .rw) (hbbsz : bo + len.toNat ≤ bblk3.size)
    (hbbe : bb ≠ os3.errnoBlk) (hbbs : os3.strerrorBlk ≠ some bb) (hgzbb : gz ≠ bb)
    (hcell3 : TypedCell prog.tags m3 (.ptr hb hoff) (.int .u32)) (hhbe : hb ≠ os3.errnoBlk)
    (hhbs : os3.strerrorBlk ≠ some hb) (hhbb : hb ≠ bb) (hgzhb : hb = gz → hoff = 0)
    (herr3 : ValidErrno m3 os3) (herrs : os3.strerrorBlk ≠ some os3.errnoBlk) (hrd3 : Sem.readVal prog.tags m3 hb hoff (.int .u32) = some (.int .u32 0))
    (hbo : bo + len.toNat < 2 ^ 63) (hstrict : strict = true → os3.readBudget.isSome = true)
    (hc : contracts "read" = some c) (hsym : c.sym = "read") (hret : c.retTy = .int .i64)
    (hpt : c.paramTys = [.int .i32, .ptr .void, .int .u64]) (hva : c.variadic = false)
    (hcpre : ∀ m os args, ReadPre m os args → (strict = true → os.readBudget.isSome = true) → c.pre m os args)
    (hpost : c.post = ReadPost)
    (Hbrk : ∀ mc osc hv gv v m' os', GzLoadLoopRel strict bb bo len hb hoff m3 os3 mc osc hv →
      Sem.readVal prog.tags mc hb hoff (.int .u32) = some (.int .u32 hv) → hv.toNat ≤ len.toNat →
      gv.toNat = min (len - hv).toNat (2 ^ 30) →
      ReadPost mc osc [.int .i32 fdv, .ptr bb (Int64.ofNat (bo + hv.toNat)), .int .u64 (BitVec.ofInt 64 (gv.toNat : Int))]
        (.int .i64 v) m' os' →
      (BitVec.ofInt 32 v.toInt).toInt ≤ 0 →
      k.normal (SymState.mk (gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff (.int .u32 gv)
        (.int .i32 (BitVec.ofInt 32 v.toInt))) [] m' os'))
    (Hdone : ∀ mc osc hv gv rv, GzLoadLoopRel strict bb bo len hb hoff m3 os3 mc osc hv →
      Sem.readVal prog.tags mc hb hoff (.int .u32) = some (.int .u32 hv) → hv = len → 0 < hv.toNat → 0 < rv.toInt →
      k.normal (SymState.mk (gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff (.int .u32 gv) (.int .i32 rv)) [] mc osc)) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      (SymState.mk (gzLoadRegs1 gz (.ptr bb (Int64.ofNat bo)) len hb hoff) [] m3 os3)
      (gzLoadLoopStmt (gzLoadInv6 prog.tags strict) (gzLoadMeas prog.tags)) := by
  simp only [gzLoadLoopStmt, gzLoadBodyList, gzLoadCfg, gzreadTU_fn_gz_load, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.drop, List.headD, List.contains, List.elem, List.any, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_doWhileLoop_mk]
  have hmeas0 := gzLoadMeas_eq1 (gz := gz) (bb := bb) (bo := bo) (len := len) (osc := os3) hrd3
  have hinit : ∀ n', (strict = true → len.toNat - 0 ≤ n') →
      gzLoadInv6 prog.tags strict (SymState.mk (gzLoadRegs1 gz (.ptr bb (Int64.ofNat bo)) len hb hoff) [] m3 os3) n'
        (SymState.mk (gzLoadRegs1 gz (.ptr bb (Int64.ofNat bo)) len hb hoff) [] m3 os3) := fun n' hn' =>
    ⟨gz, bb, bo, len, hb, hoff, .undef, .undef, 0, rfl, hbo, rfl, rfl, hrd3, Nat.zero_le _,
      gzLoadLoopRel_init hstrict, hn'⟩
  refine ⟨?_, fun n s1 hn => ?_⟩
  · split
    · rw [hmeas0]; exact hinit _ (fun _ => Nat.le_of_eq rfl)
    · exact hinit 0 (fun hs => by rename_i hs'; exact absurd hs hs')
  have hn' : gzLoadInv6 prog.tags strict (SymState.mk (gzLoadRegs1 gz (.ptr bb (Int64.ofNat bo)) len hb hoff) [] m3 os3) n s1 ∧
      (strict = false → n = 0) := by
    split at hn
    · rename_i hs; exact ⟨hn, fun hf => by rw [hs] at hf; cases hf⟩
    · obtain ⟨rfl, h2⟩ := hn; exact ⟨h2, fun _ => rfl⟩
  obtain ⟨⟨gz', bb', bo', len', hb', hoff', gv0, rv0, hv, hreg, hbo', hregs1, hstk1, hrd, hle, hrel, hmeas⟩, hn0⟩ := hn'
  obtain ⟨rfl, rfl, hbo_eq, rfl, rfl, rfl⟩ := gzLoadRegs1_inj hreg.symm
  have hbo_eq' : bo = bo' := gzr_int64_ofNat_inj_lt (by omega) (by omega) hbo_eq.symm
  subst hbo_eq'
  obtain ⟨r1, st1, mc, osc⟩ := s1
  dsimp only at hregs1 hstk1 hrd hrel
  subst hregs1 hstk1
  have hrel0 := hrel
  obtain ⟨heff, _, hstc, _⟩ := hrel0
  have herrEq : osc.errnoBlk = os3.errnoBlk := heff.2.1
  obtain ⟨gblkc, hgzc, _⟩ := OSLocalEffect.some_of_some heff hgz3 hgze hgzs
  obtain ⟨bblkc, hbbc, hbbm⟩ := OSLocalEffect.some_of_some heff hbb3 hbbe hbbs
  obtain ⟨hb1, ho1, hblk3, hp1, hhb3, _⟩ := hcell3
  cases hp1
  obtain ⟨hblkc, hhbc, hhbm⟩ := OSLocalEffect.some_of_some heff hhb3 hhbe hhbs
  have hcellc := typedCell_of_metaEq (⟨hb', hoff', hblk3, rfl, hhb3, by assumption⟩ : TypedCell prog.tags m3 (.ptr hb' hoff') (.int .u32)) hhb3 hhbc hhbm
  obtain ⟨eblk3, he3, hep3, hek3, hes3⟩ := herr3
  obtain ⟨eblkc, hec, hem, _⟩ := heff.2.2.2.2.2.2.1 eblk3 he3 id (fun h => absurd h herrs)
  have herrc : ValidErrno mc osc := ⟨eblkc, by rw [herrEq]; exact hec, hem.2.2.1.trans hep3,
    by rw [hem.2.2.2.1]; exact hek3, by rw [hem.1]; exact hes3⟩
  have hfdc : Sem.readVal prog.tags mc gz' (Int64.ofInt (Int64.toInt 0 + ((28 : Nat) : Int))) (.int .i32) =
      some (.int .i32 fdv) := by
    rw [readVal_eq_of_osLocalEffect_ranges heff hgz3 hgze id (fun h => absurd h hgzs) (by decide)
      (fun r hr hr1 => ?_)]
    · exact hfd3
    · simp only [gzLoadMr, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact absurd hr1.symm hgzbb
      · left; have := hgzhb hr1; subst this
        show (0 : Int64).toInt.toNat + 4 ≤ (Int64.ofInt (Int64.toInt 0 + ((28 : Nat) : Int))).toInt.toNat
        decide
  intro afterBody
  rw [vcStmtGen_block_cons_mk]
  refine gzLoad_body_read (inv := gzLoadInv6 prog.tags strict) (meas := gzLoadMeas prog.tags) h hrd
    (by simp [hhbc]) hfdc (by simp [hgzc]) hbbc (by rw [hbbm.1]; exact hbbsz) hle hc hsym hret hpt hva
    (fun gv hgv => hcpre _ _ _ (readPre_of_writable herrc hbbc (hbbm.2.2.1.trans hbbrw)
      (inBounds_ofNat (by rw [hbbm.1, bv64_ofInt_u32_toNat]; have := gz_load_get_toNat hle; omega) (by omega)))
      hstc) hpost (fun gv hgv v m' os' hpo => ?_)
  obtain ⟨hhv', hcell', hhbeq⟩ := gzLoad_after_read (tags := prog.tags) hpo hhbb (by rw [herrEq]; exact hhbe) hrd hcellc
  refine gzLoad_body_tail (inv := gzLoadInv6 prog.tags strict) (meas := gzLoadMeas prog.tags) hhv' hcell'
    (fun hle0 => ?_) (fun hpos m'' hw => ?_)
  · dsimp only
    rw [exitBlock_same_len]
    exact Hbrk mc osc hv gv v m' os' hrel hrd hle hgv hpo hle0
  · dsimp only [afterBody]
    rw [exitBlock_same_len]
    have hhbm' : m'.blocks hb' = some hblkc := hhbeq.trans hhbc
    obtain ⟨hrel', hlt', hle'⟩ := gzLoadLoopRel_step hrel hle hgv hbo' (by rw [herrEq]; exact hbbe) hhbb ⟨_, hbbc⟩
      ⟨_, by rw [herrEq]; exact hec⟩ (by simp [hhbm']) hpo hpos hw
    have hrd' := readVal_writeVal_same_int prog.tags hhbm' hw
    have hhb'' : (m''.blocks hb').isSome = true := by
      obtain ⟨_, hb'', _⟩ := (memMutRange_of_writeVal_int hhbm' hw).2.2 hblkc hhbm'
      simp [hb'']
    refine gzLoad_cond (Kt := fun s3 => if strict = true then
        gzLoadMeas prog.tags s3 < n ∧ gzLoadInv6 prog.tags strict
          (SymState.mk (gzLoadRegs1 gz' (.ptr bb' (Int64.ofNat bo)) len' hb' hoff') [] m3 os3) (gzLoadMeas prog.tags s3) s3
      else gzLoadInv6 prog.tags strict
          (SymState.mk (gzLoadRegs1 gz' (.ptr bb' (Int64.ofNat bo)) len' hb' hoff') [] m3 os3) 0 s3)
      (Kf := k.normal) hrd' hhb'' (fun hlt => ?_) (fun hnlt => ?_)
    · have hm := gzLoadMeas_eq (gz := gz') (bb := bb') (bo := bo) (len := len') (gv := .int .u32 gv)
        (rv := .int .i32 (BitVec.ofInt 32 v.toInt)) (osc := os') hrd'
      have hinv' : ∀ n', (strict = true → len'.toNat - (hv + BitVec.ofInt 32 v.toInt).toNat ≤ n') →
          gzLoadInv6 prog.tags strict (SymState.mk (gzLoadRegs1 gz' (.ptr bb' (Int64.ofNat bo)) len' hb' hoff') [] m3 os3) n'
            (SymState.mk (gzLoadRegsL gz' (.ptr bb' (Int64.ofNat bo)) len' hb' hoff' (.int .u32 gv)
              (.int .i32 (BitVec.ofInt 32 v.toInt))) [] m'' os') := fun n' hn' =>
        ⟨gz', bb', bo, len', hb', hoff', .int .u32 gv, .int .i32 (BitVec.ofInt 32 v.toInt), hv + BitVec.ofInt 32 v.toInt,
          rfl, hbo', rfl, rfl, hrd', hle', hrel', hn'⟩
      split
      · rename_i hs; rw [hm]; exact ⟨by have := hmeas hs; omega, hinv' _ (fun _ => Nat.le_refl _)⟩
      · rename_i hs; exact hinv' 0 (fun h => absurd h hs)
    · have heq : hv + BitVec.ofInt 32 v.toInt = len' := BitVec.eq_of_toNat_eq (by omega)
      exact Hdone m'' os' _ gv _ hrel' hrd' heq (by omega) hpos

end Zlib.Proof
