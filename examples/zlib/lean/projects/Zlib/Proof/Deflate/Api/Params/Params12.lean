import Zlib.Proof.Deflate.Api.Params.Params11

/-!
# `deflateParams`: the framing obligations `DapFrame` (`Zlib.Proof.DeflateApiParams12`)

Adapted from `dm_heff` / `frozenDeflatePost_ext` / `dm_drop` (`DeflateMainFrame`): `FrozenDeflateParamsPost` has the
frame clauses of `FrozenDeflatePost` without the progress / `msg` clauses.
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

theorem dap_heff {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hpre : DeflateParamsPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenDeflateParamsPost prog gEnv m0 os0 m os args rv m' os') :
    ∃ mr mb a f, LocalEffect m m' os os' mr mb a f ∧ (∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x) := by
  obtain ⟨⟨_, _, strm, lv, st, r, hargs, _, hor⟩, strm1, mr, mb, hhd, heff, hnull, hfoot⟩ := hpo
  obtain ⟨_, sp, lv0, st0, rfl, hst⟩ := hpre
  injection hargs with e1 _; subst e1
  simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
  refine ⟨mr, mb, _, _, heff, fun x hx => ?_⟩
  rcases hst with rfl | ⟨sb, soff, dw, nI, nO, aI, aO, owned, hd, rfl, htc, hinv, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hno, hao, _, hwro, _⟩
  · obtain ⟨h1, h2⟩ := hnull rfl
    exact ⟨by rw [h1]; intro ht; rcases ht with ⟨_, h, _⟩; simp at h, h2 x⟩
  obtain ⟨_, _, sblk, hpt, hsb, _⟩ := htc; cases hpt
  have hsbm := dm_blk hslot ⟨sblk, hsb⟩
  rcases hor with ⟨hbad, _⟩ | ⟨sb', soff', dw', _, _, _, _, _, _, _, aO', hpt', _, _, _, _, _, _, _, _, _, _,
    _, _, hao', _⟩
  · cases hbad
  injection hpt' with e1 e2; subst e1 e2
  have hf := hfoot sb soff dw nO aO aO' rfl (DeflateApi.DeflateStateInv.slot hslot ⟨sblk, hsb⟩ hinv)
    ((readField?_congr_block _ hsbm).trans hno) ((readNatField?_congr_block _ hsbm).trans hao) hao'
  have hnx : ∀ b, b = sb ∨ b ∈ dw.ownedList ∨ (aO' < aO ∧ PtrBlock nO = some b) → x ≠ b := by
    rintro b (rfl | hb | ⟨hlt, hpb⟩) rfl
    · exact hslot.not_mem_of_some hsb hx
    · obtain ⟨blk, hblk, _⟩ := hinv.owned_heap x hb; exact hslot.not_mem_of_some hblk hx
    · rcases hwro with h0 | ⟨⟨b2, off2, blk2, rfl, hb2, _⟩, _⟩
      · omega
      · simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; exact hslot.not_mem_of_some hb2 hx
  exact ⟨fun ht => hnx x (hf x (Or.inl ht)) rfl, fun hm => hnx x (hf x (Or.inr hm)) rfl⟩

theorem dap_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenDeflateParamsPost prog gEnv m0 os0 m os args rv m1 os') :
    FrozenDeflateParamsPost prog gEnv m0 os0 m os args rv m2 os' := by
  rcases hpo with ⟨⟨hos, hlib, strm, lv, st, r, hargs, hret, hor⟩, strm1, mr, mb, hhd, heff, hnull, hfoot⟩
  refine ⟨⟨hos, LibGlobalsOk.congr_blocks hblks hlib, strm, lv, st, r, hargs, hret, ?_⟩,
    strm1, mr, mb, hhd, heff.post_ext hle hblks, hnull, fun sb soff dw nO aO aO' hp hinv hno hao hao' =>
      hfoot sb soff dw nO aO aO' hp hinv hno hao (by subst hp; rw [← readNatField?_congr_block _ (hblks sb)]; exact hao')⟩
  rcases hor with ⟨h1, h2, hmu⟩ | ⟨sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', rfl, hinv, hinv',
    hacc, hgz, hwr, hni, hai, hno, hao, hni', hai', hno', hao', hle1, hle2, h19, h20, h21, h22, hpor, hfp, hspp,
    hnhl, hslk⟩
  · exact Or.inl ⟨h1, h2, ⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩⟩
  have hS := hblks sb
  have hT := hblks dw.stBid
  refine Or.inr ⟨sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', rfl, hinv,
    Zlib.Proof.TreesCore.deflateStateInv_congr_all hblks hinv',
    fun ha => StreamAccumulatorsInit.congr_block hS (hacc ha),
    (readField?_congr_block _ hT).trans hgz,
    fun w0 hw0 hne => (hwr w0 hw0 hne).imp fun w ⟨a, b⟩ => ⟨(readIntField?_congr_block _ hT).trans a, b⟩,
    hni, hai, hno, hao, (readField?_congr_block _ hS).trans hni', (readNatField?_congr_block _ hS).trans hai',
    (readField?_congr_block _ hS).trans hno', (readNatField?_congr_block _ hS).trans hao', hle1, hle2, h19,
    fun hl => (h20 hl).imp fun ib ⟨ioff, a, b, c⟩ => ⟨ioff, a, b, c.imp id (dm_readable_congr hblks)⟩,
    h21,
    fun hl => (h22 hl).imp fun ob ⟨ooff, a, b, c, d, e⟩ =>
      ⟨ooff, a, b, dm_readable_congr hblks c, PreservesOutsideRange.congr_blocks_right hblks d,
        e.imp id (dm_writable_congr hblks)⟩,
    PreservesOutsideRange.congr_blocks_right hblks hpor, FramePreserved.congr_blocks_right hblks hfp,
    StackPostPreserved.congr_blocks_right hle hblks hspp, NoHeapLeak.congr_blocks_right hblks hnhl,
    hslk.congr_block (hblks _)⟩

theorem dap_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hpre : DeflateParamsPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenDeflateParamsPost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenDeflateParamsPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  obtain ⟨hlib_c, sp, lv0, st0, rfl, hst⟩ := hpre
  obtain ⟨⟨hos, hlib_a, strm, lv, st, r, hargs, hret, hor⟩, strm1, mr, mb, hhd, heff, hnull, hfoot⟩ := hpo
  injection hargs with e1 e2; subst e1
  simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
  have heff_d := heff.post_drop hslot (fun _ _ h => False.elim h)
  have hdrop : ∀ b, b ∉ bs → (dropBlks m_after bs).blocks b = m_after.blocks b :=
    fun b hb => dropBlks_blocks_not_mem m_after bs hb
  rcases hst with rfl | ⟨sb, soff, dw0, nI0, nO0, aI0, aO0, owned, hd, rfl, htc, hinv0, _, _, _, _, _, _, _,
      _, _, _, _, hni0, hai0, hno0, hao0, hrdi, hwro, _⟩
  · rcases hor with ⟨_, h2, hmu⟩ | ⟨sb', _, _, _, _, _, _, _, _, _, _, hbad, _⟩
    · refine ⟨⟨hos, hslot.drop_libGlobalsOk hlib_c hlib_a, _, lv, st, r, congrArg (List.cons _) e2, hret,
        Or.inl ⟨rfl, h2, ?_⟩⟩, _, mr, mb, rfl, heff_d, hnull, fun _ _ _ _ _ _ hp => by cases hp⟩
      refine ⟨Nat.le_trans hslot.next_le (by rw [dropBlks_nextBlock]; exact hmu.1), fun b => ?_⟩
      by_cases hb : b ∈ bs
      · rw [dropBlks_blocks_mem _ _ hb, hslot.abs_clean b hb]
      · rw [hdrop b hb, hmu.2 b, hslot.agree b hb]
    · cases hbad
  obtain ⟨_, _, sblk, hpt, hsb, _⟩ := htc; cases hpt
  have hsbn := hslot.not_mem_of_some hsb
  have hS : m.blocks sb = m_clean.blocks sb := hslot.agree sb hsbn
  have hSd := hdrop sb hsbn
  have hinvm := DeflateApi.DeflateStateInv.slot hslot ⟨sblk, hsb⟩ hinv0
  have hnot_own : ∀ b ∈ dw0.ownedList, b ∉ bs := fun b hb => by
    obtain ⟨blk, hblk, _⟩ := hinv0.owned_heap b hb; exact hslot.not_mem_of_some hblk
  rcases hor with ⟨hbad, _⟩ | ⟨sb', soff', dw, nI, nI', nO, nO', aI, aI', aO, aO', hpt, hinv, hinv',
    hacc, hgz, hwr, hni, hai, hno, hao, hni', hai', hno', hao', hle1, hle2, h19, h20, h21, h22, hpor, hfp, hspp,
    hnhl, hslk⟩
  · cases hbad
  injection hpt with e1 e2; subst e1 e2
  have hdw : dw = dw0 := deflateStateInv_unique_de hinv hinvm
  subst hdw
  have hT : m.blocks dw.stBid = m_clean.blocks dw.stBid :=
    hslot.agree _ (hnot_own _ (by simp [DeflateWitness.ownedList]))
  have hTd := hdrop dw.stBid (hnot_own _ (by simp [DeflateWitness.ownedList]))
  have hfoot' := hfoot sb soff dw nO aO aO' rfl hinv hno hao hao'
  refine ⟨⟨hos, hslot.drop_libGlobalsOk hlib_c hlib_a, _, lv, st, r, congrArg (List.cons _) e2, hret,
    Or.inr ⟨sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', rfl, hinv0,
    Zlib.Proof.TreesCore.stackSlotExt_drop_deflateStateInv hslot hstk hsbn hinv',
    fun ha => StreamAccumulatorsInit.congr_block hSd (hacc (StreamAccumulatorsInit.congr_block hS ha)),
    ((readField?_congr_block _ hTd).trans hgz).trans (readField?_congr_block _ hT),
    fun w0 hw0 hne => (hwr w0 ((readIntField?_congr_block _ hT).trans hw0) hne).imp fun w ⟨a, b⟩ =>
      ⟨(readIntField?_congr_block _ hTd).trans a, b⟩,
    (readField?_congr_block _ hS).symm.trans hni, (readNatField?_congr_block _ hS).symm.trans hai,
    (readField?_congr_block _ hS).symm.trans hno, (readNatField?_congr_block _ hS).symm.trans hao,
    (readField?_congr_block _ hSd).trans hni', (readNatField?_congr_block _ hSd).trans hai',
    (readField?_congr_block _ hSd).trans hno', (readNatField?_congr_block _ hSd).trans hao',
    hle1, hle2, h19, ?_, h21, ?_,
    hslot.drop_preservesOutsideRange hsbn hpor,
    LocalEffect.to_framePreserved heff_d (fun b _ hna => ⟨fun ht => hna (hfoot' b (Or.inl ht)),
      fun hm => hna (hfoot' b (Or.inr hm)), id⟩) (fun _ _ _ h => h.elim),
    dm_spp_drop hslot hspp,
    hslot.drop_noHeapLeak hnhl, hslk.congr_block hTd⟩⟩, _, mr, mb, rfl, heff_d, hnull, ?_⟩
  · intro hl
    obtain ⟨ib, ioff, a, b, c⟩ := h20 hl
    refine ⟨ib, ioff, a, b, c.imp id fun hr => ?_⟩
    have eI : nI = nI0 := Option.some.inj ((hni.symm.trans (readField?_congr_block _ hS)).trans hni0)
    have eA : aI = aI0 := Option.some.inj ((hai.symm.trans (readNatField?_congr_block _ hS)).trans hai0)
    subst eI eA
    rcases hrdi with h0 | ⟨⟨b0, o0, blk0, hp0, hb0, _⟩, _⟩
    · omega
    rw [a] at hp0; injection hp0 with e3 _; subst e3
    obtain ⟨b5, o5, blk5, hp5, hb5, hin5, hc5⟩ := hr
    rw [b] at hp5; injection hp5 with e5 e6; subst e5 e6
    exact ⟨_, _, blk5, b, (hdrop _ (hslot.not_mem_of_some hb0)).trans hb5, hin5, hc5⟩
  · intro hl
    obtain ⟨ob, ooff, a, b, c, d, e⟩ := h22 hl
    have eO : nO = nO0 := Option.some.inj ((hno.symm.trans (readField?_congr_block _ hS)).trans hno0)
    have eA : aO = aO0 := Option.some.inj ((hao.symm.trans (readNatField?_congr_block _ hS)).trans hao0)
    subst eO eA
    have hob : ob ∉ bs := by
      rcases hwro with h0 | ⟨⟨b0, o0, blk0, hp0, hb0, _⟩, _⟩
      · omega
      rw [a] at hp0; injection hp0 with e3 _; subst e3; exact hslot.not_mem_of_some hb0
    refine ⟨ob, ooff, a, b, ?_, hslot.drop_preservesOutsideRange hob d, e.imp id fun hw => ?_⟩
    · obtain ⟨b5, o5, blk5, hp5, hb5, hin5, hc5⟩ := c
      rw [a] at hp5; injection hp5 with e5 e6; subst e5 e6
      exact ⟨_, _, blk5, a, (hdrop _ hob).trans hb5, hin5, hc5⟩
    · obtain ⟨b5, o5, blk5, hp5, hb5, hp6, hin5⟩ := hw
      rw [b] at hp5; injection hp5 with e5 e6; subst e5 e6
      exact ⟨_, _, blk5, b, (hdrop _ hob).trans hb5, hp6, hin5⟩
  · intro sb2 soff2 dw2 nO2 aO2 aO2' hp2 hinv2 hno2 hao2 hao2' b hb
    injection hp2 with e1 e2; subst e1 e2
    exact hfoot sb soff dw2 nO2 aO2 aO2' rfl (DeflateApi.DeflateStateInv.slot hslot ⟨sblk, hsb⟩ hinv2)
      ((readField?_congr_block _ hS).trans hno2) ((readNatField?_congr_block _ hS).trans hao2)
      ((readNatField?_congr_block _ hSd).symm.trans hao2') b hb

theorem dapE_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : DapPostE prog gEnv m0 os0 m os args rv m1 os') :
    DapPostE prog gEnv m0 os0 m os args rv m2 os' :=
  ⟨dap_ext hle hblks hpo.1, fun h0 => (hpo.2 h0).congr (hblks _)⟩

theorem dapE_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hpre : DeflateParamsPre prog gEnv m0 os0 m_clean os args)
    (hpo : DapPostE prog gEnv m0 os0 m os args rv m_after os') :
    DapPostE prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  refine ⟨dap_drop hslot hstk hpre hpo.1, fun h0 => ?_⟩
  have hos : os' = os := hpo.1.1.1
  subst hos
  have hnot : os'.errnoBlk ∉ bs := hslot.not_mem_of_isSome (by obtain ⟨b, hb, _⟩ := h0; simp [hb])
  have hA := hpo.2 (h0.congr (hslot.agree _ hnot))
  exact hA.congr (dropBlks_blocks_not_mem _ _ hnot)

/-- `DapFrame` is proved. -/
theorem dap_frame (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : DapFrame prog gEnv m0 os0 :=
  ⟨fun hslot hpre hpo => dap_heff hslot hpre hpo.1, dapE_ext, dapE_drop⟩

/-- The `deflateParams_safe` field; remaining: `DapTail4`, `DapSafeObl`. -/
theorem deflateParams_safe_of_tail4' {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (fd : DapDeflateSpec prog gEnv m0 os0 userExt)
    (ht : DapTail4 h userExt fd) (hobl : DapSafeObl prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateParams_contract :=
  deflateParams_safe_of_tail4 h fd ht (dap_frame prog gEnv m0 os0) hobl

end Zlib.Proof.DeflateApiParams
