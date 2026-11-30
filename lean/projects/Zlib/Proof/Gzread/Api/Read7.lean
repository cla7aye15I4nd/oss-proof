import Zlib.Proof.Gzread.Api.Read6
import Zlib.Proof.Gzread.ErrPost
import Zlib.Proof.Gzread.Load.VC14

/-! # `gz_error(state, Z_ERRNO, zstrerror())` as a `GZ_READ` step (`Zlib.Proof.GzreadApiRead7`)

## Hand-off: finding R16 (where `errno` is read)
* `gzread` reads `errno` only in its tail (`Zlib/Code/gzread.c.lean` `gzread`, the block
  `if (len == 0) { …; if (state->again) { gz_error(state, Z_ERRNO, zstrerror()); return -1; } }`,
  `zstrerror()` = `strerror(errno)`); `gz_read` itself never reads `errno`.
* `gz_load` (l. 20–48) writes `errno = 0` (l. 25) before reading and reads `BLOCKED(errno)` (l. 37) right after a
  failing `read()`; the libc `read` model writes `errno` with an `int` on failure (`C99/Libc.lean` `writeErrno`), so
  that read needs no invariant.
* The `gzread` read is NOT always preceded by a failing `read()` in the same call: `state->again` is set by `gz_load`
  (l. 38) and is cleared only by the next `gz_load` (l. 24) — `gz_error` (`Zlib/Code/gzlib.c.lean`) and `gzread`'s prefix
  `if (state->again) gz_error(state, Z_OK, NULL)` do not clear it. E.g. after an `EAGAIN` in one call,
  `gzread(file, buf, 0)` returns from `gz_read` at its `if (len == 0) return 0;` without any I/O and reaches
  `zstrerror()` with `errno` last written before the previous call returned (by the library or the client).
  So the readability of `errno` is an invariant item (`ErrnoReadable`, last conjunct of `ZlibInv`), not a consequence
  of the `read` contract. `gzra_read_again` takes it at the entry of `gzread` (`GzraErrnoOk`, from `ZlibInv`) and
  carries it across the `gz_read` step, whose footprint (the handle's blocks and the user buffer) excludes `errno`. -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

theorem gzra_errnoErr_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {mX : Mem} {osX : OSState} {gw : GzWitness} {e : BitVec 32} {sb : BlockId} {m'' m3 : Mem} {os'' os3 : OSState}
    {rv2 : Val}
    (hst : GzReadStepPre prog gEnv m0 os0 mX osX gw)
    (hsafe : StrmMsgSafe prog.tags mX osX gw.gzBid)
    (hS : StrerrorPost mX osX [.int .i32 e] (.ptr sb 0) m'' os'')
    (hG : GzErrorCorePost prog gEnv m0 os0 m'' os'' [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0]
      rv2 m3 os3) :
    ∃ nm, os3 = os'' ∧ os''.readBudget = osX.readBudget ∧
      FrozenGzReadStepPost prog gEnv m0 os0 mX osX gw (fun _ => False) m3 os'' { gw with msg? := nm } ∧
      readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" "pos" =
        readIntField? prog.tags mX (.ptr gw.gzBid 0) "gzFile_s" "pos" ∧
      readNatField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" "have" =
        readNatField? prog.tags mX (.ptr gw.gzBid 0) "gzFile_s" "have" := by
  obtain ⟨hlibX, hinvX, hmodeX, hfreshX, hstrvX, _⟩ := hst
  have E2 := OSLocalEffect.of_strerrorPost hS
  obtain ⟨hinv'', hlib'', hstrv'', hotherS, hos'', hsbN, hsbge, hnb, ⟨sblk, hsbm, hsbk, hsbp⟩, _⟩ :=
    gzErr_strerror h hlibX hinvX hstrvX hsafe hS
  obtain ⟨gzb, hgzb, hgzk, _⟩ := hinvX.2.1
  have gz_mem : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hgzold : ∀ old, osX.strerrorBlk = some old → gw.gzBid ≠ old := fun old ho he => (hstrvX old ho).1 (he ▸ gz_mem)
  have hgzsb : gw.gzBid ≠ sb := fun he => by rw [he, hsbN] at hgzb; cases hgzb
  have hgz'' : m''.blocks gw.gzBid = mX.blocks gw.gzBid := hotherS _ hgzsb hgzold
  have hmode'' : readIntField? prog.tags m'' (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 :=
    readIntField?_of_field_eq (readField?_congr_block prog.tags hgz'') hmodeX
  obtain ⟨nm, hos3, heffG, hinv3, hnmF, _, hpG, hpS, hpX⟩ :=
    gzErr_after_gzError h hlib'' hinv'' hfreshX hmode'' (by decide) hG
  subst os3
  have hstr'' : os''.strerrorBlk = some sb := by rw [hos'']
  have hbud'' : os''.readBudget = osX.readBudget := by rw [hos'']
  have herr'' : os''.errnoBlk = osX.errnoBlk := by rw [hos'']
  have hnd := hinvX.1
  have hgz_nf : ¬ gw.msg? = some gw.gzBid := fun hm => by
    simp only [GzWitness.ownedList] at hnd; rw [hm] at hnd
    simp only [Option.toList_some, List.cons_append] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp)
  have hkeep : ∀ b, (mX.blocks b).isSome = true → b ≠ gw.gzBid → gw.msg? ≠ some b →
      (∀ old, osX.strerrorBlk = some old → b ≠ old) → b ≠ osX.errnoBlk → m3.blocks b = mX.blocks b := by
    intro b hs hg hm ho he
    have hsb : b ≠ sb := fun hh => by rw [hh, hsbN] at hs; cases hs
    have h1 := hotherS b hsb ho
    rw [← h1]
    exact heffG.2.2.2.2.1 b (by rw [h1]; exact hs) (fun ⟨r, hr, hr1⟩ => by
      simp only [List.mem_singleton] at hr; subst hr; exact hg hr1.symm) id hm (by rw [herr'']; exact he) (fun _ => rfl)
  have E := E2.trans heffG
  have hmsgmem : ∀ b, gw.msg? = some b → b ∈ gw.ownedList := fun b hm => by simp [GzWitness.ownedList, hm]
  have hmsgm : ∀ b, gw.msg? = some b → (mX.blocks b).isSome = true := fun b hm => by
    obtain ⟨blk, hblk, _⟩ := hinvX.owned_heap b (hmsgmem b hm); simp [hblk]
  have hsub : ∀ x, x ∈ ({ gw with msg? := none } : GzWitness).ownedList → x ∈ gw.ownedList :=
    fun x hx => (gw_mem_of_none (nm := gw.msg?) hx : x ∈ gw.ownedList)
  have hnm_mem : ∀ b, nm = some b → b ∈ ({ gw with msg? := nm } : GzWitness).ownedList := fun b hn => by
    subst hn; exact (gw_perm_set_msg gw b).mem_iff.mpr (by simp)
  have hnm_none : ∀ b, nm = some b → (m''.blocks b).isNone = true := fun b hn => by subst hn; exact hnmF.1
  have hnm_notin : ∀ b, nm = some b → b ∉ gw.ownedList := fun b hn hmem => by
    obtain ⟨blk, hblk, _⟩ := hinv''.owned_heap b hmem
    have := hnm_none b hn; rw [hblk] at this; cases this
  have hnone_of_ge : ∀ b, mX.nextBlock ≤ b → mX.blocks b = none := fun b hle => by
    cases hm : mX.blocks b with
    | none => rfl
    | some blk => exact absurd (Nat.lt_of_lt_of_le (mem_lt_nextBlock hm) hle) (Nat.lt_irrefl _)
  have hnm_m : ∀ b, nm = some b → (mX.blocks b).isNone = true := fun b hn => by
    obtain ⟨blk3, hb3, _⟩ := hinv3.owned_heap b (hnm_mem b hn)
    have hn'' := hnm_none b hn
    have hge := (heffG.2.2.2.2.2.2.2.2.2 b blk3 (Option.isNone_iff_eq_none.mp hn'') hb3).1
    rw [hnone_of_ge b (Nat.le_trans hnb hge)]; rfl
  have hm0none : ∀ b ∈ gw.ownedList, (m0.blocks b).isSome = true → False := fun b hb hs => by
    have := (hfreshX b hb).1; rw [Option.isNone_iff_eq_none] at this; rw [this] at hs; cases hs
  have hlib3 := OSLocalEffect.to_libGlobalsOk hlib'' heffG
    (fun b hm0 _ => ⟨fun ⟨r, hr, hr1⟩ => by
        simp only [List.mem_singleton] at hr; subst hr; exact hm0none b (hr1 ▸ gz_mem) hm0,
      id, fun hm => hm0none b (hmsgmem b hm) hm0, fun _ => rfl⟩) (fun _ => rfl)
  have hsp3 : StackPostPreserved mX m3 (fun _ => False) := ⟨Nat.le_trans hnb heffG.1, fun b blk hbm hk => by
    have heq : m3.blocks b = mX.blocks b := hkeep b (by simp [hbm])
      (fun he => by subst he; rw [hgzb] at hbm; cases hbm; rw [hgzk] at hk; cases hk)
      (fun hm => by
        obtain ⟨mblk, hmb, hmk, _⟩ := hinvX.owned_heap b (hmsgmem b hm)
        rw [hbm] at hmb; cases hmb; rw [hmk] at hk; cases hk)
      (fun old ho he => by
        subst he; obtain ⟨_, _, _, oblk, hob, hok, _⟩ := hstrvX _ ho
        rw [hbm] at hob; cases hob; rw [hok] at hk; cases hk)
      (fun he => by
        obtain ⟨eblk, heb, _, _, _, hek⟩ := hlibX.2.2.errnoValid
        rw [← he, hbm] at heb; cases heb; rw [hek] at hk; cases hk)
    exact ⟨fun _ => heq.trans hbm, blk, heq.trans hbm, hk⟩⟩
  have hsafe3 : GzStrmMsgSafe prog.tags m3 os'' gw.gzBid := by
    have H := GzStrmMsgSafe.of_fresh (m := mX) (m' := mX) hinvX rfl hstr'' hsbN
    intro size hs hpos hmd old ho mb hmb
    have hs' := readNatField?_of_field_eq
      ((hpG "size" _ (by gz_schema_field_tac) (by decide)).trans (readField?_congr_block prog.tags hgz'')).symm hs
    have hmd' := readIntField?_of_field_eq
      ((hpG "mode" _ (by gz_schema_field_tac) (by decide)).trans (readField?_congr_block prog.tags hgz'')).symm hmd
    rw [hpS "msg" _ (by gz_schema_field_tac), readField?_congr_block prog.tags hgz''] at hmb
    exact H size hs' hpos hmd' old ho mb hmb
  have STEP : GzReadStepPost prog gEnv m0 os0 mX osX gw (fun _ => False) m3 os'' { gw with msg? := nm } := by
    refine ⟨hlib3, herr'', rfl, rfl, hinv3,
      readIntField?_of_field_eq (hpG "mode" _ (by gz_schema_field_tac) (by decide)) hmode'',
      fun b hb => (gw_mem_set_msg hb).elim (fun h1 => hfreshX b (hsub b h1)) (fun h1 => by
        subst h1; exact ⟨hnmF.2.1, hnmF.2.2⟩),
      fun b hb hnb' => (gw_mem_set_msg hb).elim (fun h1 => absurd (hsub b h1) hnb') (fun h1 => hnm_m b h1),
      fun b hb => ?_, fun b hb => ?_, ?_,
      ⟨hsp3.1, fun b blk hbm hk => ⟨fun hn => (hsp3.2 b blk hbm hk).1 hn, (hsp3.2 b blk hbm hk).2⟩⟩,
      OSLocalEffect.to_noHeapLeak E (fun b ha => by
        rcases ha with ⟨h, _⟩ | h
        · exact h.elim
        · exact hnm_mem b h), hsafe3⟩
    · rw [hstr''] at hb; cases hb
      obtain ⟨hnotin, hm0, hne, blk, hblk, hk, hp⟩ := hstrv'' sb hstr''
      have h3 : m3.blocks sb = m''.blocks sb :=
        heffG.2.2.2.2.1 sb (by simp [hblk]) (fun ⟨r, hr, hr1⟩ => by
            simp only [List.mem_singleton] at hr; subst hr; exact hgzsb hr1)
          id (fun hm => hnotin (hmsgmem sb hm)) hne (fun _ => rfl)
      refine ⟨fun hmem => (gw_mem_set_msg hmem).elim (fun h1 => hnotin (hsub sb h1)) (fun h1 => by
        have := hnm_none sb h1; rw [hblk] at this; cases this), hm0, hne, blk, h3.trans hblk, hk, hp⟩
    · rw [hstr''] at hb; cases hb
      exact Or.inr (by rw [hnone_of_ge _ hsbge]; rfl)
    · refine OSLocalEffect.to_framePreserved E (fun b _ hna => ⟨fun ⟨r, hr, hr1⟩ => ?_, fun h => by
          rcases h with h | h | ⟨_, h⟩ <;> exact h, fun h => by
          rcases h with h | ⟨hm, _⟩
          · exact h
          · exact hna (Or.inl (hmsgmem b hm)), fun he => hna (Or.inr (Or.inr (Or.inr (Or.inl he)))),
          fun hs => absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs))))) hna⟩)
        (fun b _ hna ha => by
          rcases ha with ⟨h, _⟩ | h
          · exact h
          · exact hna (Or.inr (Or.inl (hnm_mem b h))))
      rcases List.mem_append.mp hr with hr | hr
      · cases hr
      · simp only [List.mem_singleton] at hr; subst hr; exact hna (Or.inl (hr1 ▸ gz_mem))
  refine ⟨nm, rfl, hbud'', ⟨STEP, [] ++ [(gw.gzBid, 120, 136)],
    fun b => False ∨ False ∨ ((mX.blocks b).isNone = true ∧ False), ?eff, ?foot⟩, ?_, ?_⟩
  case eff =>
    exact (E.mono (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun b ha => by
        rcases ha with ⟨h, _⟩ | h
        · exact h.elim
        · exact ⟨hnm_mem b h, hnm_notin b h⟩)).congr_freed (fun b => ⟨fun h => by
        rcases h with h | ⟨hm, _⟩
        · exact h.elim
        · exact ⟨hmsgmem b hm, fun hmem => (gw_mem_set_msg hmem).elim (fun h1 => gw_msg_not_mem_none hnd hm h1)
            (fun h1 => hnm_notin b h1 (hmsgmem b hm))⟩, fun ⟨hmem, hnot⟩ => by
        rcases gw_mem_cases hmem with h1 | h1
        · exact absurd (gw_mem_of_none h1) hnot
        · exact Or.inr ⟨h1, hmsgm b h1⟩⟩)
  case foot =>
    intro b hb2
    rcases hb2 with ⟨r, hr, hr1⟩ | hmb
    · rcases List.mem_append.mp hr with hr | hr
      · cases hr
      · simp only [List.mem_singleton] at hr; subst hr; exact Or.inl (hr1 ▸ gz_mem)
    · rcases hmb with h | h | ⟨_, h⟩ <;> exact h.elim
  · unfold readIntField?
    rw [hpX "pos" (by simp), readField?_congr_block prog.tags hgz'']
  · unfold readNatField?
    rw [hpX "have" (by simp), readField?_congr_block prog.tags hgz'']

end Zlib.Proof.GzreadApi

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
  Zlib.Proof.GzreadPub
set_option maxRecDepth 200000

/-- The statement `gz_error(state, -1, strerror(errno));` with the `gzread` registers. -/
theorem gzra_errno_stmt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {retTy : CTy} {K : ContPost} {c2 c3 : CallContract}
    {gz : BlockId} {file buf : Val} {lv : BitVec 32} {mc : Mem} {osc : OSState} {e : BitVec 32}
    (hc2 : contracts "gz_error" = some c2) (hsym2 : c2.sym = "gz_error") (hret2 : c2.retTy = .void)
    (hpt2 : c2.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva2 : c2.variadic = false)
    (hc3 : contracts "strerror" = some c3) (hsym3 : c3.sym = "strerror") (hret3 : c3.retTy = .ptr (.int .i8))
    (hpt3 : c3.paramTys = [.int .i32]) (hva3 : c3.variadic = false)
    (hpre3 : StrerrorPre mc osc [.int .i32 e] → c3.pre mc osc [.int .i32 e]) (hpost3 : c3.post = StrerrorPost)
    (hblk : (mc.blocks os0.errnoBlk).isSome = true)
    (hrd : Sem.readVal prog.tags mc os0.errnoBlk 0 (.int .i32) = some (.int .i32 e))
    (hold : ∀ old, osc.strerrorBlk = some old → ∃ sblk, mc.blocks old = some sblk ∧ sblk.kind ≠ .stack)
    (H : ∀ sb m' os', StrerrorPost mc osc [.int .i32 e] (.ptr sb 0) m' os' →
      c2.pre m' os' [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] ∧
      ∀ rv2 m'' os'', c2.post m' os' [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] rv2 m'' os'' →
        K.normal { regs := gzraReadRegs gz file buf lv, stack := [], mem := m'', os := os'' }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv retTy K
      { regs := gzraReadRegs gz file buf lv, stack := [], mem := mc, os := osc }
      (.expr ((CExpr.var "gz_error").call
        [CExpr.var "state", (CExpr.unary UnOp.neg (CExpr.lit 1)).paren, (CExpr.var "strerror").call [CExpr.var "errno"]])) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_error ?_
  simp only [CTy.unqual]
  rw [hc2]
  refine ⟨hsym2, by rw [hret2]; rfl, by rw [hpt2], by rw [hva2]; rfl, ?_⟩
  unfold vcCallArgs
  unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
  unfold vcCallArgs
  refine vcExprR_call_strerror_errno' h hc3 hsym3 hret3 hpt3 hva3 hpre3 hpost3 rfl rfl rfl rfl hblk
    (fun _ hp => by cases hp) hrd hold fun rv m' os' hpo => ?_
  have hpo0 := hpo
  obtain ⟨_, sb, _, _, hrv, _⟩ := hpo
  subst hrv
  unfold vcCallArgs
  simp only [List.nil_append, List.cons_append, CTy.decay]
  rw [hpt2, hva2]; erw [coerceCallArgs_gz_error_ptr]
  dsimp only
  obtain ⟨hp2, hk2⟩ := H sb m' os' hpo0
  exact ⟨hp2, fun rv2 m'' os'' hpo2 => hk2 rv2 m'' os'' hpo2⟩

theorem gzra_read_again {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cE c3 : CallContract}
    (hcE : contracts "gz_error" = some cE) (hsymE : cE.sym = "gz_error") (hretE : cE.retTy = .void)
    (hptE : cE.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hvaE : cE.variadic = false)
    (HE : ∀ m1 os1 args, (strict = true → os1.readBudget.isSome = true) → GzErrorCorePre prog gEnv m0 os0 m1 os1 args →
      cE.pre m1 os1 args ∧ ∀ rv m2 os2, cE.post m1 os1 args rv m2 os2 → GzErrorCorePost prog gEnv m0 os0 m1 os1 args rv m2 os2)
    (hc3 : contracts "strerror" = some c3) (hsym3 : c3.sym = "strerror") (hret3 : c3.retTy = .ptr (.int .i8))
    (hpt3 : c3.paramTys = [.int .i32]) (hva3 : c3.variadic = false)
    (HS3 : ∀ m1 os1 args, (strict = true → os1.readBudget.isSome = true) → StrerrorPre m1 os1 args → c3.pre m1 os1 args)
    (hpost3 : c3.post = StrerrorPost) :
    GzraReadAgainHyp prog gEnv m0 os0 strict contracts := by
  intro m os buf len gw k m2 os2 gw2 lv hgw hEO hdjB hmode St ⟨ag, hag, ha0⟩ hbud hk
  have hg2 : gw2.gzBid = gw.gzBid := St.2.2.2.1
  have hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hgw.owned_heap b hb; rw [h1]; rfl
  have hst := St.1
  obtain ⟨hlibX, hinvX, hmodeX, hfreshX, hstrvX, hgzms⟩ := hst
  -- `strm.msg` is not the current `strerror` buffer (the state has `size > 0` since `again ≠ 0`)
  have hsafe : StrmMsgSafe prog.tags m2 os2 gw2.gzBid := by
    intro old ho mb hmb
    have hiv := hinvX
    obtain ⟨_, _, _, _, _, _, size, _, _, _, _, _, _, _, _, _, _, _, _, f3, _⟩ := hiv
    rcases Nat.eq_zero_or_pos size with hz | hpos
    · subst hz
      have := (gzrp_inv_size0 hinvX hmodeX f3).2.2
      rw [hg2, hag] at this; cases this; exact absurd rfl ha0
    · exact hgzms size f3 hpos hmodeX old ho mb hmb
  -- `errno` stays readable across the `gz_read` step: it is outside the step's footprint
  have hEr2 : ErrnoReadable m2 os2 := by
    obtain ⟨_, ⟨_, mr, mb, heffS, hbndS⟩, _⟩ := St
    obtain ⟨hER, hkd, hse0⟩ := hEO
    have hnoE : ¬ (os.errnoBlk ∈ gw.ownedList ∨ os.errnoBlk ∈ gw2.ownedList ∨
        gzraBufSet m [.ptr gw.gzBid 0, buf, .int .u32 len] 1 os.errnoBlk) := by
      rintro (h1 | h2 | h3)
      · obtain ⟨blk, hb, hk, _⟩ := hgw.owned_heap _ h1
        rw [hkd blk hb] at hk; cases hk
      · exact (hfreshX _ h2).2 (heffS.2.1.symm.trans hlibX.2.2.errnoBlkEq)
      · exact hdjB _ (by simpa using h3.1) (Or.inl rfl)
    exact ErrnoReadable.of_osLocalEffect hER heffS (fun ht => hnoE (hbndS _ (Or.inl ht)))
      (fun hm => hnoE (hbndS _ (Or.inr hm))) (fun hf => hnoE (Or.inl hf.1)) (fun h => absurd h hse0)
  obtain ⟨e, hrd⟩ : ∃ e : BitVec 32, Sem.readVal prog.tags m2 os0.errnoBlk 0 (.int .i32) = some (.int .i32 e) := by
    obtain ⟨eblk, heb, hsz, hal, _⟩ := hlibX.2.2.errnoValid
    obtain ⟨e, hrd⟩ := ErrnoReadable.readVal (tags := prog.tags) hEr2 heb hsz hal
    rw [hlibX.2.2.errnoBlkEq] at hrd
    exact ⟨e, hrd⟩
  have herr : os2.errnoBlk = os0.errnoBlk := hlibX.2.2.errnoBlkEq
  have hblk : (m2.blocks os0.errnoBlk).isSome = true := by
    obtain ⟨eblk, heb, _⟩ := hlibX.2.2.errnoValid; rw [← herr, heb]; rfl
  have hold : ∀ old, os2.strerrorBlk = some old → ∃ sblk, m2.blocks old = some sblk ∧ sblk.kind ≠ .stack :=
    fun old ho => by
      obtain ⟨_, _, _, oblk, hob, hok, _⟩ := hstrvX old ho
      exact ⟨oblk, hob, by rw [hok]; decide⟩
  unfold gzraReadAgainBlk gzraReadZeroTail gzraReadRest
  dsimp only [gzreadTU_fn_gzread, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.drop]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine gzra_errno_stmt h hcE hsymE hretE hptE hvaE hc3 hsym3 hret3 hpt3 hva3 (HS3 _ _ _ hbud) hpost3 hblk hrd hold
    (fun sb m' os' hS => ?_)
  have hpreE : GzErrorCorePre prog gEnv m0 os0 m' os' [.ptr gw2.gzBid 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] :=
    gzErr_corePre hlibX hinvX hfreshX hstrvX hS
  rw [hg2] at hpreE
  have hbud' : strict = true → os'.readBudget.isSome = true := fun hs => by
    obtain ⟨_, _, _, _, _, hos, _⟩ := hS
    rw [hos]; exact hbud hs
  obtain ⟨hp2, hk2⟩ := HE _ _ _ hbud' hpreE
  refine ⟨hp2, fun rv2 m'' os'' hpo2 => ?_⟩
  have hpoE := hk2 rv2 m'' os'' hpo2
  rw [← hg2] at hpoE
  obtain ⟨nm, hos3, hbudE, F, hp, hh⟩ := gzra_errnoErr_step h St.1 hsafe hS hpoE
  subst hos3
  have St3 := gzra_rdSt_step hown St F (GzStateInvBase.tighten St.2.2.1 F.1.2.2.2.2.1 hp hh)
    (fun rb h => ⟨rb, by rw [hbudE]; exact h, Nat.le_refl _⟩) (fun h => by rw [hbudE]; exact h)
    (by
      rw [← hg2]
      obtain ⟨gb2, hgb2, _⟩ := hinvX.owned_heap gw2.gzBid (by simp [GzWitness.ownedList])
      obtain ⟨_, sbid, _, _, _, hos', _, _, hnone, _, _, _, _, _, _, _, _, _, hkeep⟩ := hS
      have hSb : m'.blocks gw2.gzBid = m2.blocks gw2.gzBid := hkeep _ (fun he => by rw [he, hnone] at hgb2; cases hgb2)
        (fun old ho he => (hstrvX old ho).1 (by rw [← he]; simp [GzWitness.ownedList]))
      refine gzra_rest_gzErrorVia h (by rw [hgb2]; rfl) hSb ?_ hpoE F.1.2.2.2.2.1 F.1.2.2.1
      rw [hos']; show gw2.gzBid ≠ os2.errnoBlk
      rw [hlibX.2.2.errnoBlkEq]; exact (hfreshX gw2.gzBid (by simp [GzWitness.ownedList])).2)
  dsimp only
  rw [vcStmtListGen_singleton_mk]
  exact gzra_read_retNeg1 hgw hmode St3 hk

/-- **`gzread` is safe**, from the closed `gz_read` spec and W10. -/
theorem gzra_gzread_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → StreamsApartStrerror v os)
    (R : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCohSH prog gEnv m0 os0)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzread_contract := by
  have FE := gzra_safeFacts (gz_errorCoreSpec h userExt).toSafeSpec
  exact gzra_gzread_safeA h hW10 R
    (gzra_read_again h rfl (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
      (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq
      (fun m1 os1 args _ hp => FE m1 os1 args hp) rfl rfl rfl rfl rfl (fun _ _ _ _ hp => hp) rfl)
    (gzra_read_again h (cE := (gz_errorCoreSpec h userExt).toSafeSpec.spec.toTermSpec.toCallContract) rfl
      (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
      (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq
      (fun m1 os1 args hb hp => ⟨⟨hb rfl, (FE m1 os1 args hp).1⟩, (FE m1 os1 args hp).2⟩)
      rfl rfl rfl rfl rfl (fun _ _ _ hb hp => ⟨hb rfl, hp⟩) rfl)

end Zlib.Proof.GzreadApi
