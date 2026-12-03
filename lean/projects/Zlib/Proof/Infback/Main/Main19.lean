import Zlib.Proof.Infback.Main.Main18

/-!
# `Zlib.Proof.InfbackMain19` — `IbCtx.hother` from `ZlibInv` (other `inflateBack` streams)
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

private theorem ib_nodup_flatMap_disj' {α β : Type} (f : α → List β) :
    ∀ (l : List α) {p q : α} {y : β},
      (l.flatMap f).Nodup → p ∈ l → q ∈ l → p ≠ q → y ∈ f p → y ∉ f q
  | [], _, _, _, _, hp, _, _, _, _ => nomatch hp
  | _ :: tl, _, _, _, hnd, hp, hq, hne, hyp, hyq => by
    rw [List.flatMap_cons] at hnd
    have hdis := fun x hx1 hx2 => (List.nodup_append.mp hnd).2.2 x hx1 x hx2 rfl
    rcases List.mem_cons.mp hp with rfl | h1 <;> rcases List.mem_cons.mp hq with rfl | h2
    · exact hne rfl
    · exact hdis _ hyp (List.mem_flatMap.mpr ⟨_, h2, hyq⟩)
    · exact hdis _ hyq (List.mem_flatMap.mpr ⟨_, h1, hyp⟩)
    · exact ib_nodup_flatMap_disj' f tl (List.nodup_append.mp hnd).2.1 h1 h2 hne hyp hyq

theorem ib_block_some_of_state {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {b : BlockId} {off : Int64} {v : Val}
    (hst : readField? prog.tags m (.ptr b off) "z_stream_s" "state" = some v) :
    (m.blocks b).isSome = true := by
  cases hbp : m.blocks b with
  | some _ => rfl
  | none =>
    unfold readField? Sem.readVal Mem.readBytes at hst
    rw [h.prog_tags_eq, fieldLayout_z_stream_s_state] at hst
    simp [CTy.unqual, hbp, bind, Option.bind] at hst

theorem ib_hother {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {ibw : InflateBackWitness}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hhas : ((sb, soff), .inflateBack) ∈ v.streams)
    (hibw : InflateBackInv prog.tags m (.ptr sb soff) ibw) :
    ∀ key' ibw', (key', .inflateBack) ∈ v.streams → key' ≠ (sb, soff) →
      InflateBackInv prog.tags m (.ptr key'.1 key'.2) ibw' →
      (m.blocks key'.1).isSome = true ∧ key'.1 ≠ ibw.stBid ∧ ibw'.stBid ≠ sb ∧ ibw'.stBid ≠ ibw.stBid ∧
        ibw'.stBid ≠ ibw.winBid ∧ owned ibw'.stBid := by
  intro key' ibw' hs' hne hinv'
  obtain ⟨sW, gW, sw, hms, _, _, hnd_all, hown, hst, _, hmem, hkind, hsinv, hnot, hsw_own, _⟩ :=
    hInv.lookup_stream hhas
  cases sw with
  | deflate _ | inflate _ => cases hkind
  | inflateBack ibw0 =>
  have heq0 : ibw0 = ibw := (show InflateBackInv prog.tags m (.ptr sb soff) ibw0 from hsinv).unique hibw
  subst heq0
  have hex : ∃ p ∈ sW, (p.1, p.2.kind) = (key', .inflateBack) := by
    rw [← hms] at hs'; exact List.mem_map.mp hs'
  obtain ⟨⟨pkey, psw⟩, hp, hpe⟩ := hex
  injection hpe with h1 h2; subst h1
  cases psw with
  | deflate _ | inflate _ => cases h2
  | inflateBack ibw1 =>
  have hinv1 : InflateBackInv prog.tags m (.ptr pkey.1 pkey.2) ibw1 := (hst _ hp).1
  have heq1 : ibw1 = ibw' := hinv1.unique hinv'
  subst heq1
  have hst_mem : ibw1.stBid ∈ (StreamWit.inflateBack ibw1).ownedList := by
    simp [StreamWit.ownedList, InflateBackWitness.ownedList]
  have hown1 : owned ibw1.stBid := (hown _).mpr (mem_allOwnedList_of_stream hp hst_mem)
  have hown0 : owned ibw0.stBid := hsw_own _ (by simp [StreamWit.ownedList, InflateBackWitness.ownedList])
  have hnot1 : ¬ owned pkey.1 := (hst _ hp).2.1
  have hnotw : ¬ owned ibw0.winBid := (hst _ hmem).2.2 ibw0 rfl
  have hnd_s : (sW.flatMap (fun p => p.2.ownedList)).Nodup := (List.nodup_append.mp hnd_all).1
  refine ⟨ib_block_some_of_state h hinv1.2.2.2.2.2.2.1, fun e => hnot1 (by rw [show pkey.1 = ibw0.stBid from e]; exact hown0),
    fun e => hnot (e ▸ hown1), fun e => ?_, fun e => hnotw (e ▸ hown1), hown1⟩
  have hne_p : ((pkey, StreamWit.inflateBack ibw1) : (BlockId × Int64) × StreamWit) ≠ ((sb, soff), .inflateBack ibw0) :=
    fun he => hne (congrArg Prod.fst he)
  exact ib_nodup_flatMap_disj' (fun p => p.2.ownedList) sW hnd_s hp hmem hne_p hst_mem
    (by rw [e]; simp [StreamWit.ownedList, InflateBackWitness.ownedList])

end Zlib.Proof.Infback
