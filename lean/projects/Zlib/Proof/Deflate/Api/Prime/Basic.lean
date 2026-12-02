import Zlib.Proof.Deflate.Api.Tune
import Zlib.Proof.Deflate.Main.PreCongr

/-!
# `deflatePrime`: `ZlibInv` update and `ContractSafe` lift (`Zlib.Proof.DeflatePrime*`)

`deflateApiPrime_safe_of` lifts the body VC `DeflatePrimeVC` (the remaining segment) to `ContractSafe`.
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

private theorem nodup_append_disj_pr {α : Type _} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).Nodup) : l₁.Nodup ∧ l₂.Nodup ∧ ∀ x, x ∈ l₁ → x ∉ l₂ := by
  induction l₁ with
  | nil => simp_all
  | cons a t ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or] at h
    rcases h with ⟨⟨hna1, hna2⟩, htail⟩
    obtain ⟨ht1, ht2, hdisj⟩ := ih htail
    refine ⟨List.nodup_cons.mpr ⟨hna1, ht1⟩, ht2, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hna2
    · exact hdisj x hxt

private theorem eq_of_nodup_map_fst_pr {α β : Type _} {l : List (α × β)}
    (hnd : (l.map Prod.fst).Nodup) {p1 p2 : α × β}
    (h1 : p1 ∈ l) (h2 : p2 ∈ l) (heq : p1.1 = p2.1) : p1 = p2 := by
  induction l with
  | nil => cases h1
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1t <;> rcases List.mem_cons.mp h2 with rfl | h2t
    · rfl
    · exact False.elim (hnd.1 ⟨p2, h2t, heq.symm⟩)
    · exact False.elim (hnd.1 ⟨p1, h1t, heq⟩)
    · exact ih hnd.2 h1t h2t

private theorem flat_disj_pr {streamWits : List (BlockId × StreamWit)} {q p : BlockId × StreamWit}
    (hnd_sflat : (streamWits.flatMap (fun p => p.2.ownedList)).Nodup)
    (hq : q ∈ streamWits) (hp : p ∈ streamWits) (hne : p ≠ q) :
    ∀ y ∈ p.2.ownedList, y ∉ q.2.ownedList := by
  induction streamWits with
  | nil => cases hp
  | cons hd tl ih =>
    rw [List.flatMap_cons] at hnd_sflat
    obtain ⟨_, hnd_tl, hd_disj⟩ := nodup_append_disj_pr hnd_sflat
    rcases List.mem_cons.mp hp with rfl | hpt <;> rcases List.mem_cons.mp hq with h0hd | h0tl
    · exact False.elim (hne h0hd.symm)
    · intro y hy hyq; exact hd_disj y hy (List.mem_flatMap.mpr ⟨q, h0tl, hyq⟩)
    · subst h0hd; intro y hy hyq; exact hd_disj y hyq (List.mem_flatMap.mpr ⟨p, hpt, hy⟩)
    · exact ih hnd_tl h0tl hpt

private theorem stream_ne_errno_pr {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {v : ClientView} {owned : BlockSet} {p : BlockId × StreamWit}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hp_inv : StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2) : p.1 ≠ os.errnoBlk := by
  rcases p with ⟨pb, pw⟩
  dsimp only at hp_inv ⊢
  intro heq; subst heq
  have hst_f := hp_inv.state_eq
  obtain ⟨eblk, heb, hesz, _, _, _⟩ := hInv.toBaseInv.errnoValid
  unfold readField? at hst_f
  rw [hInv.2.1.prog_tags_eq, fieldLayout_z_stream_s_state, ← hInv.2.1.prog_tags_eq] at hst_f
  unfold Sem.readVal Mem.readBytes at hst_f
  have hbad : Mem.inBounds eblk 56 8 = false := by simp [Mem.inBounds, hesz]
  cases ha : Mem.isAligned eblk 56 8 <;>
    simp [ha, CTy.unqual, heb, hbad, guard, failure, Alternative.failure, bind, Option.bind] at hst_f

/-- `ZlibInv` preservation when only the `internal_state` block `dw.stBid` of the live deflate stream
`(sb, .deflate)` changes and `DeflateStateInv` is re-established. Covers `deflateSetHeader`,
`deflateTune`. -/
theorem ZlibInv.mut_deflate_owned
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState}
    {sb : BlockId} {dw : DeflateWitness}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hhas : (sb, .deflate) ∈ v.streams)
    (hdw : DeflateStateInv prog.tags gEnv m (.ptr sb 0) dw)
    (hdw' : DeflateStateInv prog.tags gEnv m' (.ptr sb 0) dw)
    (hslk : DeflateRestSlack prog.tags m dw → DeflateRestSlack prog.tags m' dw)
    (heff : LocalEffect m m' os os [] (fun b => b ∈ dw.ownedList) (fun _ => False) (fun _ => False)) :
    ZlibInv prog gEnv m0 os0 v owned m' os := by
  obtain ⟨streamWits, gzWits, sw0, hms, hmg, hnd_v, hnd_all, hown, hst, hgz,
    hsw0_mem, hsw0_kind, hsw0_inv, hsb_not_own, hsw0_own, hsw0_fresh⟩ := hInv.lookup_stream hhas
  have hnd_sw_fst : (streamWits.map Prod.fst).Nodup := by
    have heq : streamWits.map Prod.fst = v.streams.map Prod.fst := by rw [← hms, List.map_map]; rfl
    rw [heq]; exact hnd_v
  obtain ⟨hnd_sflat, _, hdisj_sg⟩ := nodup_append_disj_pr hnd_all
  have hsw0_eq : sw0 = .deflate dw := by
    cases sw0 with
    | inflate _ | inflateBack _ => cases hsw0_kind
    | deflate dw0 =>
      have hdw0 : DeflateStateInv prog.tags gEnv m (.ptr sb 0) dw0 := hsw0_inv.1
      have hst_eq : dw0.stBid = dw.stBid := by
        have e := hdw0.1.2.2.1.symm.trans hdw.1.2.2.1
        injection e with e1; injection e1
      rw [DeflateWitness.unique_of_alloc hst_eq hdw0.1.toAllocInv hdw.1.toAllocInv]
  subst hsw0_eq
  have hst_own : owned dw.stBid := hsw0_own dw.stBid (by simp [StreamWit.ownedList, DeflateWitness.ownedList])
  have hm0_ok : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock [] b ∧ ¬ (b ∈ dw.ownedList) ∧ ¬ False := by
    intro b hm0b _
    refine ⟨touchesBlock_nil b, fun hb => ?_, id⟩
    have hf := (hsw0_fresh b (by simpa [StreamWit.ownedList] using hb)).1
    cases h0 : m0.blocks b <;> simp [h0] at hm0b hf
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b := by
    intro b blk hbm hgl _
    have hnm : ¬ b ∈ dw.ownedList := by
      intro hb
      obtain ⟨_, hhb, hhk, _⟩ := DeflateStateInv.owned_heap hdw b hb
      rw [hbm] at hhb; cases hhb; rw [hgl] at hhk; cases hhk
    exact heff.2.2.1 b (by simp [hbm]) (touchesBlock_nil b) hnm id
  have hsw_inv' : ∀ p ∈ streamWits,
      StreamStateInv prog.tags gEnv m' p.1 p.2.kind p.2 ∧ ¬ owned p.1 ∧
      (∀ ibw, p.2 = .inflateBack ibw → ¬ owned ibw.winBid) := by
    intro p hp
    obtain ⟨hp_inv, hp_not_own, hp_not_win⟩ := hst p hp
    by_cases hpsb : p.1 = sb
    · have hpeq := eq_of_nodup_map_fst_pr hnd_sw_fst hp hsw0_mem hpsb
      subst hpeq
      refine ⟨⟨hdw', ?_, hslk hsw0_inv.2.2⟩, hp_not_own, fun _ h => by cases h⟩
      obtain ⟨dt, hdt⟩ := hsw0_inv.2.1
      have hsb_ne : ¬ sb ∈ dw.ownedList := fun hm => hsb_not_own (hsw0_own sb (by simpa [StreamWit.ownedList] using hm))
      obtain ⟨sblk, hsblk⟩ : ∃ sblk, m.blocks sb = some sblk := by
        rcases hdw.1.2.2.1.symm ▸ (rfl : readField? prog.tags m (.ptr sb 0) "z_stream_s" "state" = _) with _
        exact strm_blk_some_of_state_field hInv.2.1 hdw.1.2.2.1
      exact ⟨dt, by rw [readIntField?_congr_block prog.tags
        (heff.2.2.1 sb (by simp [hsblk]) (touchesBlock_nil sb) hsb_ne id)]; exact hdt⟩
    · have hp_ne_err : p.1 ≠ os.errnoBlk := stream_ne_errno_pr hInv hp_inv
      have hne_pq : p ≠ (sb, .deflate dw) := fun heq => hpsb (by rw [heq])
      have hdisj_p := flat_disj_pr hnd_sflat hsw0_mem hp hne_pq
      refine ⟨LocalEffect_to_ZlibInv_untouched_stream (LocalEffect.to_osLocalEffect heff)
        hp_inv (fun hm => hp_not_own ((hown p.1).mpr (mem_allOwnedList_of_stream hp hm)))
        ⟨touchesBlock_nil _, fun hm => hp_not_own (hsw0_own _ (by simpa [StreamWit.ownedList] using hm)), id, hp_ne_err, fun _ => rfl⟩
        (fun y hy => ⟨touchesBlock_nil _,
          fun hm => hdisj_p y hy (by simpa [StreamWit.ownedList] using hm), id,
          fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_stream hp hy))).2.2
            (heq.trans hInv.toBaseInv.errnoBlkEq),
          fun _ => rfl⟩)
        hroG (fun _ _ => ⟨id, fun _ => rfl⟩), hp_not_own, hp_not_win⟩
  have hgz_inv' : ∀ gw ∈ gzWits, GzStateInv prog.tags gEnv m' gw := fun gw hgw =>
    LocalEffect_to_ZlibInv_untouched_gz (LocalEffect.to_osLocalEffect heff) (hgz gw hgw)
      (fun y hy => ⟨touchesBlock_nil _,
        fun hm => hdisj_sg y
          (List.mem_flatMap.mpr ⟨(sb, .deflate dw), hsw0_mem, by simpa [StreamWit.ownedList] using hm⟩)
          (List.mem_flatMap.mpr ⟨gw, hgw, hy⟩),
        id,
        fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_gz hgw hy))).2.2
          (heq.trans hInv.toBaseInv.errnoBlkEq),
        fun _ => rfl⟩) hroG
  exact LocalEffect_to_ZlibInv hInv heff hm0_ok streamWits gzWits hms hmg hnd_v hnd_all hown hsw_inv' hgz_inv'
    (fun gw hgw => hInv.gzSafe_of_blocks hmg hgw
      (heff.2.2.1 gw.gzBid
        (by obtain ⟨b, hb, _⟩ := (hgz gw hgw).owned_heap gw.gzBid (by simp [GzWitness.ownedList]); simp [hb])
        (touchesBlock_nil _)
        (fun hm => hdisj_sg gw.gzBid
          (List.mem_flatMap.mpr ⟨(sb, .deflate dw), hsw0_mem, by simpa [StreamWit.ownedList] using hm⟩)
          (List.mem_flatMap.mpr ⟨gw, hgw, by simp [GzWitness.ownedList]⟩)) id) rfl)
      (fun gw hgw => hInv.gzRest_of_blocks hmg hgw (heff.2.2.1 gw.gzBid
        (by obtain ⟨b, hb, _⟩ := (hgz gw hgw).owned_heap gw.gzBid (by simp [GzWitness.ownedList]); simp [hb])
        (touchesBlock_nil _)
        (fun hm => hdisj_sg gw.gzBid
          (List.mem_flatMap.mpr ⟨(sb, .deflate dw), hsw0_mem, by simpa [StreamWit.ownedList] using hm⟩)
          (List.mem_flatMap.mpr ⟨gw, hgw, by simp [GzWitness.ownedList]⟩)) id)) (noNewStreams (fun _ h => h))
      (Or.inl ⟨touchesBlock_nil _, (fun h => hInv.owned_ne_errno (hsw0_own _ (by simpa [StreamWit.ownedList] using h)) rfl)⟩)


/-- Post-state shape of `deflatePrime` (mutates `internal_state` and `pending_buf`). -/
def PrimeMutPost (prog : Prog) (gEnv : Env) (m : Mem) (os : OSState) (strmPtr : Val) (m' : Mem) : Prop :=
  MemBlocksUnchanged m m' ∨
  ∃ sb soff dw, strmPtr = .ptr sb soff ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    DeflateStateInv prog.tags gEnv m' strmPtr dw ∧
    LocalEffect m m' os os [] (fun b => b ∈ dw.ownedList) (fun _ => False) (fun _ => False) ∧
    (DeflateRestSlack prog.tags m dw → DeflateRestSlack prog.tags m' dw)

def DeflatePrimePre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ (strmPtr : Val) (bits value : BitVec IntKind.i32.bits), args = [strmPtr, .int .i32 bits, .int .i32 value] ∧
    (strmPtr = .null ∨
     ∃ sb soff dw, strmPtr = .ptr sb soff ∧
       TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
       DeflateStateInv prog.tags gEnv m strmPtr dw ∧ sb ∉ dw.ownedList ∧
       readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)

def DeflatePrimePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ (strmPtr : Val) (bits value r : BitVec IntKind.i32.bits), args = [strmPtr, .int .i32 bits, .int .i32 value] ∧
    ret = .int .i32 r ∧ PrimeMutPost prog gEnv m os strmPtr m'

/-- Remaining segment of `deflatePrime`: an annotation of its body and the body VC. -/
def DeflatePrimeVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∃ (ann : AnnStmt) (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)),
    ann.erase = deflateTU_fn_deflatePrime.body ∧
    vcFn prog zlibPointerConfig specs deflateTU_fn_deflatePrime ann
      (DeflatePrimePre prog gEnv m0 os0) (DeflatePrimePost prog gEnv m0 os0)

theorem PrimeMutPost.ext {prog : Prog} {gEnv : Env} {m m1 m2 : Mem} {os : OSState} {strmPtr : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (h : PrimeMutPost prog gEnv m os strmPtr m1) : PrimeMutPost prog gEnv m os strmPtr m2 := by
  rcases h with hmu | ⟨sb, so, dw, rfl, hdw, hdw', heff, hslk⟩
  · exact Or.inl ⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩
  · exact Or.inr ⟨sb, so, dw, rfl, hdw, DeflateStateInv.congr_all hblks hdw', heff.post_ext hle hblks,
      fun hs => (hslk hs).congr_block (hblks _)⟩

theorem PrimeMutPost.effect {prog : Prog} {gEnv : Env} {m_clean m m' : Mem} {os : OSState}
    {strmPtr : Val} {bs : List BlockId} (hslot : StackSlotExt bs m_clean m)
    (hpre : ∃ dw, DeflateStateInv prog.tags gEnv m_clean strmPtr dw ∧
      ∃ sb soff, strmPtr = .ptr sb soff ∧ ∃ sblk, m_clean.blocks sb = some sblk)
    (h : PrimeMutPost prog gEnv m os strmPtr m') :
    ∃ mr mb a f, LocalEffect m m' os os mr mb a f ∧ (∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x) := by
  rcases h with hmu | ⟨sb, so, dw, rfl, hdw, _, heff, _⟩
  · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False),
      LocalEffect.of_roExt (MemUnchanged.roExt hmu), fun x _ => ⟨touchesBlock_nil x, id⟩⟩
  · obtain ⟨dw0, hdw0, sb0, so0, hpt, hsblk⟩ := hpre
    injection hpt with h1 h2; subst h1 h2
    have hdw0m := DeflateStateInv.slot hslot hsblk hdw0
    have hst_eq : dw0.stBid = dw.stBid := by
      have e := hdw0m.1.2.2.1.symm.trans hdw.1.2.2.1
      injection e with e1; injection e1
    have := DeflateWitness.unique_of_alloc hst_eq hdw0m.1.toAllocInv hdw.1.toAllocInv; subst this
    refine ⟨[], (fun b => b ∈ dw0.ownedList), (fun _ => False), (fun _ => False), heff,
      fun x hx => ⟨touchesBlock_nil x, fun hm => ?_⟩⟩
    obtain ⟨blk, hbm, _⟩ := DeflateStateInv.owned_heap hdw0 x hm
    exact hslot.not_mem_of_some hbm hx

theorem PrimeMutPost.drop {prog : Prog} {gEnv : Env} {m_clean m m_after : Mem} {os : OSState}
    {strmPtr : Val} {bs : List BlockId} (hslot : StackSlotExt bs m_clean m)
    (hpre : ∃ dw, DeflateStateInv prog.tags gEnv m_clean strmPtr dw ∧
      ∃ sb soff, strmPtr = .ptr sb soff ∧ ∃ sblk, m_clean.blocks sb = some sblk)
    (h : PrimeMutPost prog gEnv m os strmPtr m_after) :
    PrimeMutPost prog gEnv m_clean os strmPtr (dropBlks m_after bs) := by
  rcases h with hmu | ⟨sb, so, dw, rfl, hdw, hdw', heff, hslk⟩
  · exact Or.inl (hslot.drop_memBlocksUnchanged hmu)
  · obtain ⟨dw0, hdw0, sb0, so0, hpt, hsblk⟩ := hpre
    injection hpt with h1 h2; subst h1 h2
    have hdw0m := DeflateStateInv.slot hslot hsblk hdw0
    have hst_eq : dw0.stBid = dw.stBid := by
      have e := hdw0m.1.2.2.1.symm.trans hdw.1.2.2.1
      injection e with e1; injection e1
    have := DeflateWitness.unique_of_alloc hst_eq hdw0m.1.toAllocInv hdw.1.toAllocInv; subst this
    obtain ⟨sblk, hsb⟩ := hsblk
    obtain ⟨stb0, hstb0, _⟩ := DeflateStateInv.owned_heap hdw0 dw0.stBid (by simp [DeflateWitness.ownedList])
    have hst_nm : dw0.stBid ∉ bs := hslot.not_mem_of_some hstb0
    refine Or.inr ⟨sb, so, dw0, rfl, hdw0, DeflateStateInv.drop (fun b hb => ?_) (hslot.not_mem_of_some hsb) hdw',
      heff.post_drop hslot (fun _ _ h => False.elim h), fun hs => ?_⟩
    · obtain ⟨blk, hbm, _⟩ := DeflateStateInv.owned_heap hdw0 b hb
      exact hslot.not_mem_of_some hbm
    · exact (hslk (hs.congr_block (hslot.agree _ hst_nm))).congr_block
        (dropBlks_blocks_not_mem _ _ hst_nm)

noncomputable def deflatePrimeSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hvc : DeflatePrimeVC h userExt) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      deflateTU_fn_deflatePrime
      (DeflatePrimePre prog gEnv m0 os0) (DeflatePrimePost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect hvc.choose_spec.choose
    deflateTU_fn_deflatePrime hvc.choose
    (DeflatePrimePre prog gEnv m0 os0) (DeflatePrimePost prog gEnv m0 os0)
    h.prog_fns_deflatePrime hvc.choose_spec.choose_spec.1
    (fun p hp => by simp [deflateTU_fn_deflatePrime] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, sp0, a0, b0, rfl, hpre_or⟩ ⟨hos, _, sp1, a1, b1, r, hargs1, _, hpost⟩
      injection hargs1 with ha1 _; subst ha1 hos
      rcases hpost with hmu | ⟨sb, so, dw, rfl, hdw, hdw', heff, hslk⟩
      · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False),
          LocalEffect.of_roExt (MemUnchanged.roExt hmu), fun x _ => ⟨touchesBlock_nil x, id⟩⟩
      · rcases hpre_or with hbad | ⟨sb0, so0, dw0, hpt, htc, hdw0, _⟩
        · cases hbad
        refine PrimeMutPost.effect hslot ⟨dw0, hdw0, sb0, so0, hpt, ?_⟩ (Or.inr ⟨sb, so, dw, rfl, hdw, hdw', heff, hslk⟩)
        rcases htc with ⟨_, _, sblk, hpt', hsb, _⟩; rw [hpt] at hpt'; cases hpt'; exact ⟨sblk, hsb⟩)
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks ⟨hos, hlib, sp, a, b, r, hargs, hret, hpost⟩
      exact ⟨hos, LibGlobalsOk.congr_blocks hblks hlib, sp, a, b, r, hargs, hret, hpost.ext hle hblks⟩)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, sp, a, b, rfl, hor⟩
      refine ⟨hslot.libGlobalsOk hlib, sp, a, b, rfl, hor.imp id fun ⟨sb, so, dw, h1, htc, hdw, hn, hsn⟩ => ?_⟩
      subst h1
      have hsb : ∃ sblk, m_clean.blocks sb = some sblk := by
        rcases htc with ⟨_, _, sblk, hpt, hsb, _⟩; cases hpt; exact ⟨sblk, hsb⟩
      obtain ⟨stblk, hstb, _⟩ := DeflateStateInv.owned_heap hdw dw.stBid (by simp [DeflateWitness.ownedList])
      exact ⟨sb, so, dw, rfl, TypedCell.slot hslot htc, DeflateStateInv.slot hslot hsb hdw, hn,
        (readNatField?_congr_block prog.tags (hslot.agree dw.stBid (hslot.not_mem_of_some hstb))).trans hsn⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot _
        ⟨hlib_c, sp0, a0, b0, rfl, hpre_or⟩ ⟨rfl, hlib_a, sp1, a1, b1, r, hargs1, hret, hpost⟩
      injection hargs1 with ha1 hrest; injection hrest with ha2 hrest; injection hrest with ha3
      injection ha2 with _ e2; injection ha3 with _ e3
      subst ha1 e2 e3
      refine ⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, sp0, a0, b0, r, rfl, hret, ?_⟩
      rcases hpost with hmu | hmut
      · exact Or.inl (hslot.drop_memBlocksUnchanged hmu)
      · rcases hpre_or with rfl | ⟨sb0, so0, dw0, hpt, htc, hdw0, _⟩
        · rcases hmut with ⟨_, _, _, hbad, _⟩; cases hbad
        refine PrimeMutPost.drop hslot ⟨dw0, hdw0, sb0, so0, hpt, ?_⟩ (Or.inr hmut)
        rcases htc with ⟨_, _, sblk, hpt', hsb, _⟩; rw [hpt] at hpt'; cases hpt'; exact ⟨sblk, hsb⟩)
    hvc.choose_spec.choose_spec.2

/-- `ContractSafe` for `deflatePrime`, given the body VC segment `DeflatePrimeVC`. -/
theorem deflatePrime_safe_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hvc : DeflatePrimeVC h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflatePrime_contract := by
  refine (deflatePrimeSpec h userExt hvc).to_contractSafe_inv
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_deflatePrime rfl
    (fun p hp => by simp [deflateTU_fn_deflatePrime] at hp; rcases hp with rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hInv hcp hawt => by
      obtain ⟨strm, a1, a2, rfl, _, ⟨b1, rfl⟩, ⟨b2, rfl⟩⟩ := argsWellTyped_3 hawt
      rcases hcp with ⟨hsa, hrest⟩
      refine ⟨hInv.toLibGlobalsOk, strm, b1, b2, rfl, ?_⟩
      rcases hsa with rfl | ⟨⟨sb, rfl⟩, ⟨sb', hpb, hhas⟩, htc, _⟩
      · exact Or.inl rfl
      · simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
        obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hinv, hnot_sb, hown, _⟩ := hInv.lookup_stream hhas
        cases sw with
        | inflate _ | inflateBack _ => cases hk
        | deflate dw =>
          rcases hrest with hbad | hall
          · cases hbad
          have hdw := hinv.1
          have hstatus := (hall _ hdw.1.2.2.1).2
          have hinit : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" = some 42 := by
            unfold readIntField?
            rw [hstatus]
            rfl
          obtain ⟨sn, _, _, _, _, _, _, _, _, st, _, rsn, _, _, rst, _, _, hearly, _⟩ :=
            dm_slack_full hdw hinv.2.2
          have hst : st = 42 := Option.some.inj (rst.symm.trans hinit)
          rw [hearly (by omega)] at rsn
          exact Or.inr ⟨sb, 0, dw, rfl, htc, hdw, fun hm => hnot_sb (hown sb hm), rsn⟩)
    (fun v owned m os args ret m' os' hInv hcp hawt hpo => ?_)
  obtain ⟨strm, a1, a2, rfl, _, ⟨b1, rfl⟩, ⟨b2, rfl⟩⟩ := argsWellTyped_3 hawt
  rcases hpo with ⟨hos, _, strm1, c1, c2, r, hargs1, rfl, hpost⟩
  subst os'; injection hargs1 with ha1 _; subst ha1
  rcases hpost with hmu | ⟨sb, so, dw, rfl, hdw, hdw', heff, hslk⟩
  · refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
      [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect (LocalEffect.of_roExt (MemUnchanged.roExt hmu)),
      (fun b _ htm => by rcases htm with h | h | h; exact False.elim (touchesBlock_nil b h); exact False.elim h; exact False.elim h),
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho),
      by dsimp only [Zlib.Deflate.deflatePrime_contract]; try simp,
      hInv.roExt (MemUnchanged.roExt hmu)⟩
  · rcases hcp with ⟨hsa, _⟩
    rcases hsa with hbad | ⟨⟨sb', hzp⟩, ⟨sb'', hpb, hhas⟩, _, _⟩
    · cases hbad
    injection hzp with h1 h2; subst h1 h2; simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
    have hInv' := ZlibInv.mut_deflate_owned hInv hhas hdw hdw' hslk heff
    obtain ⟨dw0, hdw0, _, hown0, _⟩ := ZlibInv.lookup_deflate hInv hhas
    have hst_eq : dw0.stBid = dw.stBid := by
      have e := hdw0.1.2.2.1.symm.trans hdw.1.2.2.1
      injection e with e1; injection e1
    have := DeflateWitness.unique_of_alloc hst_eq hdw0.1.toAllocInv hdw.1.toAllocInv; subst this
    refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
      [], (fun b => b ∈ dw0.ownedList), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect heff,
      (fun b _ htm => by
        rcases htm with h | hm | h
        · exact False.elim (touchesBlock_nil b h)
        · exact Or.inl (hown0 b hm)
        · exact False.elim h),
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho),
      by dsimp only [Zlib.Deflate.deflatePrime_contract]; try simp, hInv'⟩

end Zlib.Proof.DeflateApi
