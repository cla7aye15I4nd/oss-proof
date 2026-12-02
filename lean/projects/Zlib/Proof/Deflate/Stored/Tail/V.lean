import Zlib.Proof.Deflate.Stored.Tail.U
import Zlib.Proof.Deflate.Stored.InvSs

/-!
# `deflate_stored` tail: the tail state across `read_buf` into the window (`Zlib.Proof.DeflateStoredTailV`)
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- `ds_foot` when no output was produced (the footprint is the owned blocks). -/
theorem ds_foot_own {tags : TypeEnv} {gEnv : Env} {mE m : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {nOE : Val} {aOut aOE : Nat}
    (hc : DsCanon mE m os sb soff (fun b => b ∈ dw.ownedList))
    (hinv : DeflateStateInv tags gEnv m (.ptr sb soff) dw)
    (hsoff : 0 ≤ soff.toInt) (hsbo : sb ∉ dw.ownedList) :
    PreservesOutsideRange mE m sb soff 112 ∧
    FramePreserved mE m (fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aOut < aOE ∧ PtrBlock nOE = some b)) ∧
    StackPostPreserved mE m (fun b => b = sb ∨ (aOut < aOE ∧ PtrBlock nOE = some b)) ∧
    NoHeapLeak mE m (fun _ => False) ∧
    ∃ mr mb, LocalEffect mE m os os mr mb (fun _ => False) (fun _ => False) ∧
      (∀ b, (TouchesBlock mr b ∨ mb b) → b = sb ∨ b ∈ dw.ownedList ∨ (aOut < aOE ∧ PtrBlock nOE = some b)) := by
  refine ⟨LocalEffect.to_preservesOutsideRange hc (fun h => hsbo h) id (fun i hi => ?_),
    LocalEffect.to_framePreserved hc (fun b _ hna => ⟨fun ht => hna (Or.inl (fw_touches_single ht)),
      fun hS => hna (Or.inr (Or.inl hS)), id⟩) (fun _ _ _ h => h),
    ⟨hc.1, fun b blk hb hk => ?_⟩, LocalEffect.to_noHeapLeak hc (fun _ h => h), _, _, hc, fun b h => ?_⟩
  · rcases hi with ⟨r, hr, hrb, h1, h2⟩
    simp only [List.mem_singleton] at hr
    subst hr
    simp only at h1 h2
    constructor <;> omega
  · have hnown : b ∉ dw.ownedList := by
      intro hown
      obtain ⟨blk', hb', hk', _⟩ := hinv.owned_heap b hown
      obtain ⟨blk'', hb'', hmeta, _⟩ := hc.2.2.2.1 b blk hb (Or.inr hown) id
      rw [hb'] at hb''; cases hb''
      rw [hmeta.2.2.2.1, hk] at hk'; cases hk'
    refine ⟨fun hnm => ?_, ?_⟩
    · have hbs : b ≠ sb := fun e => hnm (Or.inl e)
      rw [hc.2.2.1 b (by rw [hb]; rfl) (fun ht => hbs (fw_touches_single ht)) hnown id]; exact hb
    · by_cases ht : TouchesBlock [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b ∨ b ∈ dw.ownedList
      · obtain ⟨blk', hb', hmeta, _⟩ := hc.2.2.2.1 b blk hb ht id
        exact ⟨blk', hb', hmeta.2.2.2.1.trans hk⟩
      · rw [hc.2.2.1 b (by rw [hb]; rfl) (fun h => ht (Or.inl h)) (fun h => ht (Or.inr h)) id]
        exact ⟨blk, hb, hk⟩
  · rcases h with h | h
    · exact Or.inl (fw_touches_single h)
    · exact Or.inr (Or.inl h)

/-- `DsTailSt` across `read_buf(strm, window + o, hv)` with `0 < hv ≤ avail_in`. -/
theorem ds_tailSt_rbWin {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mE m m1 : Mem}
    {os os1 : OSState} {stBid : BlockId} {flush : BitVec 32} {sb : BlockId} {soff o : Int64}
    {winBid : BlockId} {hv : BitVec IntKind.u32.bits} {rv : Val}
    (hT : DsTailSt prog gEnv m0 os0 mE m os stBid flush)
    (hstrm : readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hwin : readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr winBid 0))
    (hpo : FrozenReadBufPost prog gEnv m0 os0 m os [.ptr sb soff, .ptr winBid o, .int .u32 hv] rv m1 os1)
    (hpos : 0 < hv.toNat)
    (hle : ∀ ai, readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some ai → hv.toNat ≤ ai) :
    os1 = os ∧ DsTailSt prog gEnv m0 os0 mE m1 os stBid flush ∧
    (∀ fld, readField? prog.tags m1 (.ptr stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr stBid 0) "internal_state" fld) ∧
    Readable m1 (.ptr winBid o) hv.toNat ∧ PreservesOutsideRange m m1 winBid o hv.toNat ∧
    (∀ ai, readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some ai →
      readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_in" = some (ai - hv.toNat)) ∧
    (∀ b, b ≠ winBid → b ≠ sb → (m.blocks b).isSome = true → m1.blocks b = m.blocks b) ∧
    (∀ fld, fld ∈ (["next_out", "avail_out", "total_out", "data_type", "msg"] : List String) →
      readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld = readField? prog.tags m (.ptr sb soff) "z_stream_s" fld) := by
  have hpo' := hpo
  obtain ⟨⟨hos1, hlibR, strmQ, bufQ, szQ, sbq, soffq, dwq, nI, nI', aI, aI', rr, hargsq, hspq, hdwq, _, hdsi, haccR,
    hfldR, hstfR, hniq, haiq, hniq', haiq', _, hrmin, hav', _, hposR, hporS, hfrR, _⟩, sbR, soffR, bufR, sizeR, aIR,
    mrR, mbR, hargsR, _, hleR, hsubR⟩ := hpo'
  injection hargsq with eq1 tq1; injection tq1 with eq2 tq2; injection tq2 with eq3 _
  subst eq1 eq2
  have eq3' := eq_of_heq (Val.int.inj eq3).2
  subst eq3'
  simp only [Val.ptr.injEq] at hspq
  obtain ⟨hq1, hq2⟩ := hspq
  subst sbq soffq
  injection hargsR with eR1 tR1; injection tR1 with eR2 _
  simp only [Val.ptr.injEq] at eR1
  obtain ⟨eR1a, eR1b⟩ := eR1
  subst sbR soffR eR2
  subst os1
  obtain ⟨hlib, dw, sbL, soffL, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstd, hpreE, hstrmE, rniE, raiE, rnoE,
    raoE, htc, hinv, rni, rai, rno, rao, haIle, haOle, hnie, hnil, hrdi, hnoe, hnol,
    hwr, hfz, hacc, hmsg, hpor, hfr, hstk, hnl, hsbo, hdisjO, hinE, hleE, hErrE⟩ := hT
  subst hstd
  have esL := Option.some.inj (hinv.1.2.2.2.2.2.2.2.1.symm.trans hstrm)
  simp only [Val.ptr.injEq] at esL
  obtain ⟨esL1, esL2⟩ := esL
  subst sbL soffL
  have edq := ds_dw_unique hdwq.1 hinv.1 (by
    have := hdwq.1.2.2.1.symm.trans hinv.1.2.2.1
    simp only [Option.some.injEq, Val.ptr.injEq, and_true] at this
    exact this)
  subst dwq
  obtain ⟨_, _, _, _, hwin0, _⟩ := ds_inv_win2 hinv
  have ewin := Option.some.inj (hwin0.symm.trans hwin)
  simp only [Val.ptr.injEq, and_true] at ewin
  subst ewin
  have eai := Option.some.inj (haiq.symm.trans rai)
  subst eai
  have hleA := hle aI rai
  have hrr : rr.toNat = hv.toNat := by rw [hrmin]; exact Nat.min_eq_right hleA
  obtain ⟨ib, ioff, bb, boff, hniE, hbuf, hni', hrdIn', hrdOut, hporO⟩ := hposR (by omega)
  simp only [Val.ptr.injEq] at hbuf
  obtain ⟨rfl, rfl⟩ := hbuf
  rw [hrr] at hni' hrdOut hporO hav'
  have ein := Option.some.inj (hniq.symm.trans rni)
  subst ein
  have hown : dw.winBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbW : sb ≠ dw.winBid := fun e => hsbo (e ▸ hown)
  -- blocks other than the stream and the window are untouched by `read_buf`
  have hkeep : ∀ b, b ≠ dw.winBid → b ≠ sb → (m.blocks b).isSome = true → m1.blocks b = m.blocks b :=
    fun b h1 h2 hs => hfrR.1 b hs (fun hh => hh.elim h2 (fun ⟨_, hp⟩ => h1 (by
      simp only [PtrBlock, Option.some.injEq] at hp; exact hp.symm)))
  have hz : ∀ fld, fld ∈ (["next_out", "avail_out", "total_out", "data_type", "msg"] : List String) →
      readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld = readField? prog.tags m (.ptr sb soff) "z_stream_s" fld :=
    hfldR
  have hinv1 := hdsi hinv
  -- the input block
  have hpreE' := hpreE
  obtain ⟨⟨⟨_, sPE, flE, strmPE, sbE, soffE, dwE, nIE, nOE', aIE, aOE', hargsE, hspE, hstrmPE, _, _, _, hinvE, _, _, _, _, _, _, _, _, _, _,
    r_niE, r_aiE, r_noE, _, _, hwrE, _, hin_orE, _, _⟩, _⟩, stA, flA, hargsA, haccE⟩ := hpreE'
  subst hstrmPE hspE
  have eE : dwE.stBid = dw.stBid := by
    have := (List.cons.inj hargsE).1
    simp only [Val.ptr.injEq, and_true] at this
    exact this.symm
  have esE := Option.some.inj (hinvE.1.2.2.2.2.2.2.2.1.symm.trans (by rw [eE]; exact hstrmE))
  simp only [Val.ptr.injEq] at esE
  obtain ⟨esE1, esE2⟩ := esE
  subst sbE soffE
  have ee1 := Option.some.inj (r_niE.symm.trans rniE)
  have ee2 := Option.some.inj (r_aiE.symm.trans raiE)
  subst nIE aIE
  rcases hin_orE with hE0 | ⟨hrdE, _⟩
  · omega
  obtain ⟨ib0, ioff0, blkE, hpE, hbE, hinEb, _⟩ := hrdE
  obtain ⟨hE0', hEsz⟩ := inBounds_iff.mp hinEb
  have hlimE := blkE.sizeLt; rw [ptrDiffLimit_val] at hlimE
  rcases hinE with hE0 | ⟨hdE, hneE⟩
  · omega
  have hnS0 := hdE ib0 (by rw [hpE]; rfl)
  have hnS := hnS0
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnS
  have hibW : ib0 ≠ dw.winBid := fun e => hnS0 (Or.inl (e ▸ hown))
  have hioff : ib = ib0 ∧ ioff.toInt = ioff0.toInt + (aInE - aI) := by
    rcases Nat.lt_or_ge aI aInE with h1 | h1
    · obtain ⟨ib1, ioff1, f1, f2, _⟩ := hnil h1
      rw [hpE] at f1; simp only [Val.ptr.injEq] at f1; obtain ⟨rfl, rfl⟩ := f1
      rw [hniE] at f2; simp only [Val.ptr.injEq] at f2; obtain ⟨rfl, rfl⟩ := f2
      exact ⟨rfl, int64_ofInt_toInt (by omega) (by omega)⟩
    · have f := hnie (by omega)
      rw [hniE, hpE] at f; simp only [Val.ptr.injEq] at f; obtain ⟨rfl, rfl⟩ := f
      exact ⟨rfl, by omega⟩
  obtain ⟨rfl, hioffv⟩ := hioff
  have hrdm_full : Readable m (.ptr ib ioff0) aInE := by
    rcases Nat.lt_or_ge aI aInE with h1 | h1
    · obtain ⟨ib1, ioff1, f1, _, f3⟩ := hnil h1
      rw [hpE] at f1; simp only [Val.ptr.injEq] at f1; obtain ⟨rfl, rfl⟩ := f1
      exact f3
    · have hrc := hrdi.resolve_left (by omega)
      have f := hnie (by omega)
      rw [f, hpE] at hrc
      rwa [show aI = aInE by omega] at hrc
  have hrd1_full : Readable m1 (.ptr ib ioff0) aInE := by
    have ⟨_, _, blkM, hpM, hbM, _⟩ := hrdm_full
    simp only [Val.ptr.injEq] at hpM; rw [← hpM.1] at hbM
    exact readable_congr_block (hkeep ib hibW hnS.2 (by rw [hbM]; rfl)) hrdm_full
  -- output blocks
  have houtblk : 0 < aOE → ∀ b, PtrBlock nOE = some b → (m.blocks b).isSome = true → m1.blocks b = m.blocks b := by
    intro hpos b hb hs
    have hnb := (ds_or0 hdisjO hpos) b hb
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnb
    exact hkeep b (fun e => hnb.1.2.1 e) hnb.2 hs
  have hblkO : ∀ b, PtrBlock nOut = some b → PtrBlock nOE = some b := by
    intro b hb
    rcases Nat.lt_or_ge aOut aOE with h1 | h1
    · obtain ⟨ob, ooff, f1, f2, _, _⟩ := hnol h1
      rw [f2] at hb; rw [f1]; exact hb
    · rw [← hnoe (by omega)]; exact hb
  -- footprint
  have hsoff : 0 ≤ soff.toInt := by
    obtain ⟨_, _, blkT, hpT, _, _, hinT, _⟩ := htc
    cases hpT
    exact (inBounds_iff.mp hinT).1
  obtain ⟨mr, mb, hle0, hsub⟩ := hleE
  have hfoot : PreservesOutsideRange mE m1 sb soff 112 ∧
      FramePreserved mE m1 (fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aOut < aOE ∧ PtrBlock nOE = some b)) ∧
      StackPostPreserved mE m1 (fun b => b = sb ∨ (aOut < aOE ∧ PtrBlock nOE = some b)) ∧
      NoHeapLeak mE m1 (fun _ => False) ∧
      ∃ mr mb, LocalEffect mE m1 os os mr mb (fun _ => False) (fun _ => False) ∧
        (∀ b, (TouchesBlock mr b ∨ mb b) → b = sb ∨ b ∈ dw.ownedList ∨ (aOut < aOE ∧ PtrBlock nOE = some b)) := by
    rcases Nat.lt_or_ge aOut aOE with hlt | hge
    · have c5 : DsCanon mE m os sb soff (fun b => b ∈ dw.ownedList ∨ PtrBlock nOE = some b) :=
        ds_canon_of_sub hle0 (fun b h => (hsub b h).elim Or.inl
          (fun h' => Or.inr (h'.elim Or.inl (fun hp => Or.inr hp.2)))) hpor
      have cr : DsCanon m m1 os sb soff (fun b => b ∈ dw.ownedList ∨ PtrBlock nOE = some b) :=
        ds_canon_of_sub hleR (fun b h => by
          rcases hsubR b h with h1 | ⟨_, h1⟩
          · exact Or.inl h1
          · simp only [PtrBlock, Option.some.injEq] at h1
            subst h1; exact Or.inr (Or.inl hown)) hporS
      exact ds_foot (ds_canon_trans c5 cr) hinv1 hsoff hsbo (fun hh => (ds_or0 hdisjO (by omega)) sb hh (Or.inr rfl)) hlt
    · have c5 : DsCanon mE m os sb soff (fun b => b ∈ dw.ownedList) :=
        ds_canon_of_sub hle0 (fun b h => (hsub b h).elim Or.inl
          (fun h' => Or.inr (h'.elim id (fun hp => absurd hp.1 (by omega))))) hpor
      have cr : DsCanon m m1 os sb soff (fun b => b ∈ dw.ownedList) :=
        ds_canon_of_sub hleR (fun b h => by
          rcases hsubR b h with h1 | ⟨_, h1⟩
          · exact Or.inl h1
          · simp only [PtrBlock, Option.some.injEq] at h1
            subst h1; exact Or.inr hown) hporS
      exact ds_foot_own (ds_canon_trans c5 cr) hinv1 hsoff hsbo
  have hlt1 : aI' < aI := by
    rw [hav']; exact Nat.sub_lt (Nat.lt_of_lt_of_le hpos hleA) hpos
  refine ⟨rfl, ⟨hlibR, dw, sb, soff, nInE, aInE, nOE, aOE, _, aI', nOut, aOut, rfl, hpreE, hstrmE, rniE, raiE, rnoE,
    raoE, fw_typedCell_meta' htc hporS, hinv1, hniq', haiq', (hz "next_out" (by simp)).trans rno,
    by unfold readNatField?; rw [hz "avail_out" (by simp)]; exact rao, Nat.le_trans (Nat.le_of_lt hlt1) haIle, haOle,
    fun hh => absurd hh (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt1 haIle)), fun _ => ⟨ib, ioff0, hpE, ?_, hrd1_full⟩, hrdIn', hnoe, fun h1 => ?_, ?_,
    fun fld hf => (hstfR fld).trans (hfz fld hf), fun hA => haccR (hacc hA), (hz "msg" (by simp)).trans hmsg,
    hfoot.1, hfoot.2.1, hfoot.2.2.1, hfoot.2.2.2.1, hsbo, hdisjO, Or.inr ⟨hdE, hneE⟩, hfoot.2.2.2.2,
    fun h0 => ErrnoReadable.of_readBufPost hpo.1 (fun sb' soff' hh => by
      simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq] at hh
      rw [← hh.1]; exact ds_errno_ne_sb hlib htc) (hErrE h0)⟩,
    hstfR, hrdOut, hporO, fun ai h => by rw [Option.some.inj (h.symm.trans rai)]; rw [hav'] at haiq'; exact haiq',
    hkeep, hz⟩
  · rw [hni']; congr 1
    exact congrArg Int64.ofInt (ds_arith_in _ _ _ _ _ _ hioffv hav' hleA haIle)
  · obtain ⟨ob, ooff, f1, f2, f3, f4⟩ := hnol h1
    have hs : (m.blocks ob).isSome = true := by
      obtain ⟨_, _, blkO, hpO, hbO, _⟩ := f3
      rw [f1] at hpO; simp only [Val.ptr.injEq] at hpO; obtain ⟨rfl, rfl⟩ := hpO; rw [hbO]; rfl
    have hb := houtblk (by omega) ob (by rw [f1]; rfl) hs
    exact ⟨ob, ooff, f1, f2, by rw [f1] at f3 ⊢; exact readable_congr_block hb f3, f4.trans (ds_por_of_eq hb)⟩
  · rcases hwr with h0 | hw
    · exact Or.inl h0
    · by_cases hz : aOut = 0
      · exact Or.inl hz
      refine Or.inr (writable_congr_dr (fun b hb => houtblk (by omega) b (hblkO b hb) ?_) hw)
      obtain ⟨_, _, blkW, hpW, hbW, _⟩ := hw
      rw [hpW] at hb; simp only [PtrBlock, Option.some.injEq] at hb; subst hb; rw [hbW]; rfl

end Zlib.Proof
