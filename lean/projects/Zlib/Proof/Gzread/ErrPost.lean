import Zlib.Proof.Gzread.ErrInv2

/-! # `gz_load` error exit: `FrozenGzLoadPost` with return `-1` (`Zlib.Proof.GzreadErrPost`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gw_perm_set_msg (gw : GzWitness) (y : BlockId) :
    (({ gw with msg? := some y } : GzWitness).ownedList).Perm (y :: ({ gw with msg? := none } : GzWitness).ownedList) := by
  dsimp only [GzWitness.ownedList]
  simp only [Option.toList_some, Option.toList_none, List.nil_append, List.cons_append]
  exact ((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)

theorem gw_mem_set_msg {gw : GzWitness} {nm : Option BlockId} {x : BlockId}
    (hx : x ∈ ({ gw with msg? := nm } : GzWitness).ownedList) :
    x ∈ ({ gw with msg? := none } : GzWitness).ownedList ∨ nm = some x := by
  cases nm with
  | none => exact Or.inl hx
  | some y =>
    rcases List.mem_cons.mp ((gw_perm_set_msg gw y).mem_iff.mp hx) with h | h
    · exact Or.inr (by rw [h])
    · exact Or.inl h

theorem gw_mem_of_none {gw : GzWitness} {nm : Option BlockId} {x : BlockId}
    (hx : x ∈ ({ gw with msg? := none } : GzWitness).ownedList) : x ∈ ({ gw with msg? := nm } : GzWitness).ownedList := by
  cases nm with
  | none => exact hx
  | some y => exact (gw_perm_set_msg gw y).mem_iff.mpr (List.mem_cons_of_mem _ hx)

theorem gw_mem_cases {gw : GzWitness} {x : BlockId} (hx : x ∈ gw.ownedList) :
    x ∈ ({ gw with msg? := none } : GzWitness).ownedList ∨ gw.msg? = some x :=
  gw_mem_set_msg (nm := gw.msg?) (by exact hx)

theorem gw_msg_not_mem_none {gw : GzWitness} {b : BlockId} (hnd : gw.ownedList.Nodup) (hm : gw.msg? = some b) :
    b ∉ ({ gw with msg? := none } : GzWitness).ownedList := by
  have hp := gw_perm_set_msg gw b
  have he : ({ gw with msg? := some b } : GzWitness) = gw := by cases gw; simp only at hm; subst hm; rfl
  rw [he] at hp
  exact (List.nodup_cons.mp (hp.nodup_iff.mp hnd)).1

theorem gzErr_post {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} {bb : BlockId} {bo : Nat} {len : BitVec 32} {hb : BlockId} {hoff : Int64}
    {mX : Mem} {osX : OSState} {hv : BitVec 32} {again' eof' : Int} {e : BitVec 32} {sb : BlockId}
    {m'' m3 : Mem} {os'' os3 : OSState} {rv2 : Val}
    (F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mX osX hv again' eof')
    (hsafe : StrmMsgSafe prog.tags mX osX gw.gzBid)
    (hS : StrerrorPost mX osX [.int .i32 e] (.ptr sb 0) m'' os'')
    (hG : GzErrorCorePost prog gEnv m0 os0 m'' os'' [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0]
      rv2 m3 os3) :
    FrozenGzLoadPostCoh prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .ptr bb (Int64.ofNat bo), .int .u32 len, .ptr hb hoff]
      (.int .i32 (BitVec.ofInt 32 (-1))) m3 os3 := by
  have M := F.mid
  obtain ⟨hlibX, herrX, _, _, hinvX, hmodeX, hfreshX, _, hstrvX, _, _, hspX, hnhX⟩ := M.step
  have E2 := OSLocalEffect.of_strerrorPost hS
  obtain ⟨hinv'', hlib'', hstrv'', hotherS, hos'', hsbN, hsbge, hnb, ⟨sblk, hsbm, hsbk, hsbp⟩, _⟩ :=
    gzErr_strerror h hlibX hinvX hstrvX hsafe hS
  obtain ⟨gzb, hgzb, hgzk, _⟩ := hinvX.2.1
  have hgzold : ∀ old, osX.strerrorBlk = some old → gw.gzBid ≠ old := fun old ho he => (hstrvX old ho).1 (he ▸ F.gz_mem)
  have hgzsb : gw.gzBid ≠ sb := fun he => by rw [he, hsbN] at hgzb; cases hgzb
  have hgz'' : m''.blocks gw.gzBid = mX.blocks gw.gzBid := hotherS _ hgzsb hgzold
  have hmode'' : readIntField? prog.tags m'' (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 :=
    readIntField?_of_field_eq (readField?_congr_block prog.tags hgz'') hmodeX
  obtain ⟨nm, hos3, heffG, hinv3, hnmF, herr3, hpG, hpS, hpX⟩ :=
    gzErr_after_gzError h hlib'' hinv'' hfreshX hmode'' (by decide) hG
  subst os3
  have hosXerr : osX.errnoBlk = os.errnoBlk := F.eff.2.1
  have hosXstr : osX.strerrorBlk = os.strerrorBlk := F.str
  have herr'' : os''.errnoBlk = osX.errnoBlk := by rw [hos'']
  have hstr'' : os''.strerrorBlk = some sb := by rw [hos'']
  have hbud'' : os''.readBudget = osX.readBudget := by rw [hos'']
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
  -- the `hb` cell and the buffer block
  obtain ⟨hb1, ho1, hblk1, hp1, hhb1, _⟩ := F.cell
  cases hp1
  obtain ⟨hblkc, hhbc, _⟩ := OSLocalEffect.some_of_some F.eff hhb1 F.he (fun hs => F.hs hb hs rfl)
  have hbbe : bb ≠ os.errnoBlk := fun he => F.disj bb rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he)))))
  have hbbs : os.strerrorBlk ≠ some bb := fun hs => F.disj bb rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hs)))))
  obtain ⟨b1, o1, bblk, hp2, hbbm, _⟩ := F.wr
  cases hp2
  obtain ⟨bblkc, hbbc, _⟩ := OSLocalEffect.some_of_some F.eff hbbm hbbe hbbs
  have hbb3 : m3.blocks bb = mX.blocks bb :=
    hkeep bb (by simp [hbbc]) F.bb_ne_gz (fun hm => F.disj bb rfl (Or.inr (Or.inr (Or.inl hm))))
      (fun old ho he => hbbs (by rw [← hosXstr, he]; exact ho)) (by rw [hosXerr]; exact hbbe)
  have hgzE : gw.gzBid ≠ os''.errnoBlk := by rw [herr'', hosXerr]; exact F.gz_ne_err
  have hrd3 : Sem.readVal prog.tags m3 hb hoff (.int .u32) = some (.int .u32 hv) := by
    by_cases hg : hb = gw.gzBid
    · subst hg
      have h0 := F.hgzhb rfl; subst h0
      rw [readVal_eq_of_osLocalEffect_ranges (off := 0) (ty := .int .u32) heffG (hgz''.trans hgzb) hgzE hgz_nf (fun _ => rfl) (by decide)
        (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; rw [sizeofTy_int]; decide),
        readVal_congr_block_gz prog.tags hgz'']
      exact M.rd
    · rw [readVal_congr_block_gz prog.tags (hkeep hb (by simp [hhbc]) hg (fun hm => F.hmsg hb hm rfl)
        (fun old ho he => F.hs old (by rw [← hosXstr]; exact ho) he) (by rw [hosXerr]; exact F.he))]
      exact M.rd
  -- composite effect and witness bookkeeping
  have E12 : OSLocalEffect m m'' os os'' (GzLoadFin.mrE gw.gzBid bb bo len hb hoff) (fun _ => False) (fun _ => False)
      (fun _ => False) :=
    OSLocalEffect.trans_clean (a' := fun _ => False) M.eff E2 (fun _ _ hf => hf) (fun _ h => h.elim id id)
  have E := E12.trans heffG
  have hmsgmem : ∀ b, gw.msg? = some b → b ∈ gw.ownedList := fun b hm => by simp [GzWitness.ownedList, hm]
  have hmsgm : ∀ b, gw.msg? = some b → (m.blocks b).isSome = true := fun b hm => by
    obtain ⟨blk, hblk, _⟩ := F.step.2.1.owned_heap b (hmsgmem b hm); simp [hblk]
  have hsub : ∀ x, x ∈ ({ gw with msg? := none } : GzWitness).ownedList → x ∈ gw.ownedList :=
    fun x hx => (gw_mem_of_none (nm := gw.msg?) hx : x ∈ gw.ownedList)
  have hnm_mem : ∀ b, nm = some b → b ∈ ({ gw with msg? := nm } : GzWitness).ownedList := fun b hn => by
    subst hn; exact (gw_perm_set_msg gw b).mem_iff.mpr (by simp)
  have hnm_none : ∀ b, nm = some b → (m''.blocks b).isNone = true := fun b hn => by subst hn; exact hnmF.1
  have hnm_notin : ∀ b, nm = some b → b ∉ gw.ownedList := fun b hn hmem => by
    obtain ⟨blk, hblk, _⟩ := hinv''.owned_heap b hmem
    have := hnm_none b hn; rw [hblk] at this; cases this
  have hnone_of_ge : ∀ b, m.nextBlock ≤ b → m.blocks b = none := fun b hle => by
    cases hm : m.blocks b with
    | none => rfl
    | some blk => exact absurd (Nat.lt_of_lt_of_le (mem_lt_nextBlock hm) hle) (Nat.lt_irrefl _)
  have hnm_m : ∀ b, nm = some b → (m.blocks b).isNone = true := fun b hn => by
    obtain ⟨blk3, hb3, _⟩ := hinv3.owned_heap b (hnm_mem b hn)
    have hn'' := hnm_none b hn
    have hge := (heffG.2.2.2.2.2.2.2.2.2 b blk3 (Option.isNone_iff_eq_none.mp hn'') hb3).1
    rw [hnone_of_ge b (Nat.le_trans F.eff.1 (Nat.le_trans hnb hge))]; rfl
  have hm0none : ∀ b ∈ gw.ownedList, (m0.blocks b).isSome = true → False := fun b hb hs => by
    have := (hfreshX b hb).1; rw [Option.isNone_iff_eq_none] at this; rw [this] at hs; cases hs
  have herr0 : os.errnoBlk = os0.errnoBlk := F.step.1.2.2.errnoBlkEq
  have hkeepO : ∀ b ∈ gw.ownedList, b ≠ gw.gzBid → gw.msg? ≠ some b → m3.blocks b = mX.blocks b := by
    intro b hb hg hm
    obtain ⟨blk, hblk, _⟩ := hinvX.owned_heap b hb
    exact hkeep b (by simp [hblk]) hg hm (fun old ho he => (hstrvX old ho).1 (he ▸ hb))
      (by rw [hosXerr, herr0]; exact (hfreshX b hb).2)
  refine ⟨⟨⟨gw, .ptr bb (Int64.ofNat bo), len, .ptr hb hoff, hb, hoff, BitVec.ofInt 32 (-1), hv,
    { gw with msg? := nm }, rfl, rfl, rfl, Or.inr (by decide), hrd3, M.le, ?_, fun bb' boff' heq => ?_, rfl, rfl, rfl,
    ?ob, fun _ => herr3, fun h1 => absurd h1 (by decide), fun h1 => absurd h1 (by decide),
    fun rb hrb => by rw [hbud'']; exact M.budle rb hrb, fun fld hfld => ?_, fun fld hfld => ?_,
    fun hs => by rw [hbud'']; exact M.budS hs, ?step⟩, ?_, gw, { gw with msg? := nm }, .ptr bb (Int64.ofNat bo), len, hb,
    hoff, GzLoadFin.mrE gw.gzBid bb bo len hb hoff ++ [(gw.gzBid, 120, 136)],
    fun b => False ∨ False ∨ ((m.blocks b).isNone = true ∧ False), rfl, ?eff, ?foot⟩,
    gw, { gw with msg? := nm }, .ptr bb (Int64.ofNat bo), len, hb, hoff, rfl, F.step,
    ⟨?step, GzLoadFin.mrE gw.gzBid bb bo len hb hoff ++ [(gw.gzBid, 120, 136)],
      fun b => False ∨ False ∨ ((m.blocks b).isNone = true ∧ False), ?eff, ?foot⟩, rfl, rfl, rfl, ?ob⟩
  · rcases M.rdbl with h0 | hr
    · exact Or.inl h0
    · exact Or.inr (Readable.congr_block hbb3 hr)
  · cases heq; exact PreservesOutsideRange.congr_block rfl hbb3 (M.por _ _ rfl)
  case ob =>
    intro ob hob hc
    have hown : ob ∈ gw.ownedList := by simp [GzWitness.ownedList, hob]
    exact (hkeepO ob hown (F.out_ne_gz hob)
      (fun hm => gw_msg_not_mem_none hnd hm (by simp [GzWitness.ownedList, hob]))).trans (M.ob ob hob hc)
  · dsimp only
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfld
    rcases hfld with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (rw [hpG _ _ (by gz_schema_field_tac) (by decide), readField?_congr_block prog.tags hgz'', M.flds _ (by simp)])
  · dsimp only
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfld
    rcases hfld with rfl | rfl | rfl | rfl
    all_goals (rw [hpS _ _ (by gz_schema_field_tac), readField?_congr_block prog.tags hgz'', M.sflds _ (by simp)])
  case step =>
    have hlib3 := OSLocalEffect.to_libGlobalsOk hlib'' heffG
      (fun b hm0 _ => ⟨fun ⟨r, hr, hr1⟩ => by
          simp only [List.mem_singleton] at hr; subst hr; exact hm0none b (hr1 ▸ F.gz_mem) hm0,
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
    have hspc := hspX.trans hsp3
    have hsafe3 : GzStrmMsgSafe prog.tags m3 os'' gw.gzBid := by
      have H := GzStrmMsgSafe.of_fresh (m := mX) (m' := mX) hinvX rfl hstr'' hsbN
      intro size hs hpos hmd old ho mb hmb
      have hs' := readNatField?_of_field_eq
        ((hpG "size" _ (by gz_schema_field_tac) (by decide)).trans (readField?_congr_block prog.tags hgz'')).symm hs
      have hmd' := readIntField?_of_field_eq
        ((hpG "mode" _ (by gz_schema_field_tac) (by decide)).trans (readField?_congr_block prog.tags hgz'')).symm hmd
      rw [hpS "msg" _ (by gz_schema_field_tac), readField?_congr_block prog.tags hgz''] at hmb
      exact H size hs' hpos hmd' old ho mb hmb
    refine ⟨hlib3, herr''.trans hosXerr, rfl, rfl, hinv3,
      readIntField?_of_field_eq (hpG "mode" _ (by gz_schema_field_tac) (by decide)) hmode'',
      fun b hb => (gw_mem_set_msg hb).elim (fun h1 => hfreshX b (hsub b h1)) (fun h1 => by
        subst h1; exact ⟨hnmF.2.1, hnmF.2.2⟩),
      fun b hb hnb' => (gw_mem_set_msg hb).elim (fun h1 => absurd (hsub b h1) hnb') (fun h1 => hnm_m b h1),
      fun b hb => ?_, fun b hb => ?_, ?_,
      ⟨hspc.1, fun b blk hbm hk => ⟨fun hn => (hspc.2 b blk hbm hk).1 (fun h' => h'.elim hn id), (hspc.2 b blk hbm hk).2⟩⟩,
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
      exact Or.inr (by rw [hnone_of_ge _ (Nat.le_trans F.eff.1 hsbge)]; rfl)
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
      · rcases M.foot b ⟨r, hr, hr1⟩ with h1 | h1
        · exact hna (Or.inl h1)
        · exact hna (Or.inr (Or.inr (Or.inl h1)))
      · simp only [List.mem_singleton] at hr; subst hr; exact hna (Or.inl (hr1 ▸ F.gz_mem))
  · intro gb bp ln hb' ho' ha
    obtain ⟨e1, e2, e3⟩ := M.extra gb bp ln hb' ho' ha
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha
    obtain ⟨rfl, ⟨rfl, rfl⟩, -, rfl, rfl⟩ := ha
    refine ⟨fun fld hfld => ?_, fun hne => ?_, fun h0 ev hev hne => ?_⟩
    · have hfld' : fld ∈ (["have", "next", "pos"] : List String) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hfld ⊢; rcases hfld with rfl | rfl <;> simp
      rw [hpX fld hfld', readField?_congr_block prog.tags hgz'']; exact e1 fld hfld
    · rw [hpX "have" (by simp), readField?_congr_block prog.tags hgz'']; exact e2 hne
    · have h1 : readIntField? prog.tags m'' (.ptr gw.gzBid 0) "gz_state" "eof" = some ev :=
        readIntField?_of_field_eq (hpG "eof" _ (by gz_schema_field_tac) (by decide)).symm hev
      have h2 : readIntField? prog.tags mX (.ptr gw.gzBid 0) "gz_state" "eof" = some ev := by
        rw [← readIntField?_congr_block prog.tags hgz'']; exact h1
      have h3 := e3 h0 ev h2 hne
      exact readIntField?_of_field_eq (hpG "again" _ (by gz_schema_field_tac) (by decide))
        (by rw [readIntField?_congr_block prog.tags hgz'']; exact h3)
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
      · rcases M.foot b ⟨r, hr, hr1⟩ with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
      · simp only [List.mem_singleton] at hr; subst hr; exact Or.inl (hr1 ▸ F.gz_mem)
    · rcases hmb with h | h | ⟨_, h⟩ <;> exact h.elim

end Zlib.Proof
