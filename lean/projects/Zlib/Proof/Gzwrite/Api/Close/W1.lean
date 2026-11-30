import Zlib.Proof.Gzwrite.Api.Close.W

/-! # `gzclose_w` closing helpers (`Zlib.Proof.GzwriteApiCloseW1`)

Copies of the generic `gzclose_r` helpers (`GzreadPubCloseR1` / `R2` / `R3` / `R9` / `RC`), so that this chain
does not import the read side: `gzwa_cw_zlibInv_slot`, the list lemmas, `gzwa_cw_closeR_pre_mono`
(`GzCloseWPre = GzCloseRPre`), `gzwa_cw_closeGz_congr`, the accumulated effect `GzwaCwEff`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzwa_cw_readVal_ptr_ne_some_blk {tags : TypeEnv} {m : Mem} {b pb : BlockId}
    {off poff : Int64} {ty : CTy} (hne : b ≠ pb)
    (h : Sem.readVal tags m b off ty = some (.ptr pb poff)) :
    ∃ blk, m.blocks b = some blk := by
  by_cases hnone : m.blocks b = none
  · exfalso
    unfold Sem.readVal at h
    dsimp only [bind, Option.bind, pure, Pure.pure] at h
    match hty : ty.unqual with
    | .void | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _ | .const_ _ | .typedef _ _ =>
      rw [hty] at h; cases h
    | .array _ _ =>
      rw [hty] at h
      dsimp only at h
      cases h
      exact hne rfl
    | .int k =>
      rw [hty] at h
      dsimp only [CTy.intKind?] at h
      rw [hnone] at h
      cases h
    | .enumTy _ _ =>
      rw [hty] at h
      dsimp only [CTy.intKind?] at h
      rw [hnone] at h
      cases h
    | .ptr _ =>
      rw [hty] at h
      dsimp only at h
      rw [hnone] at h
      cases h
    | .fnPtr _ _ _ =>
      rw [hty] at h
      dsimp only at h
      rw [hnone] at h
      cases h
    | .vaList =>
      rw [hty] at h
      dsimp only [Mem.readBytes] at h
      rw [hnone] at h
      cases h
  · cases hb : m.blocks b with
    | none => contradiction
    | some blk => exact ⟨blk, rfl⟩

theorem gzwa_cw_readField?_ptr_ne_some_blk {tags : TypeEnv} {m : Mem} {b pb : BlockId}
    {off poff : Int64} {st fld : String} (hne : b ≠ pb)
    (h : readField? tags m (.ptr b off) st fld = some (.ptr pb poff)) :
    ∃ blk, m.blocks b = some blk := by
  unfold readField? at h
  dsimp only [bind, Option.bind] at h
  cases hfl : fieldLayout? tags (.structTy st) fld with
  | none => rw [hfl] at h; cases h
  | some p =>
    rw [hfl] at h
    dsimp only at h
    exact gzwa_cw_readVal_ptr_ne_some_blk hne h


/-- `ZlibInv` under a caller stack-slot extension. -/
theorem gzwa_cw_zlibInv_slot {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState} {bs : List BlockId}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hro : StackSlotExt bs m m') :
    ZlibInv prog gEnv m0 os0 v owned m' os := by
  rcases hinv with ⟨hbase, hall, hnon, hze0, streamWits, gzWits,
    hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hstr, hsafe, hrest, hapart⟩
  have hbase' : BaseInv m0 os0 v owned m' os := by
    refine ⟨?_, hbase.errnoBlkEq, ?_, ?_, hbase.emptyNoOwned⟩
    · intro b hm0 hne
      have hm := hbase.roGlobals b hm0 hne
      have hmIsSome : (m.blocks b).isSome = true := by rw [hm]; exact hm0
      rw [hro.agree b (hro.not_mem_of_isSome hmIsSome), hm]
    · rcases hbase.errnoValid with ⟨blk, hblk, hsz, hal, hperm, hkind⟩
      exact ⟨blk, by rw [hro.agree _ (hro.not_mem_of_some hblk)]; exact hblk, hsz, hal, hperm, hkind⟩
    · intro b hown'
      rw [hro.agree b (hro.not_mem_of_isSome (hbase.ownedActive b hown'))]
      exact hbase.ownedActive b hown'
  refine ⟨hbase', hall, hnon, hze0, streamWits, gzWits,
    hms, hmg, hnd_v, hnd_all, hown, ?_, ?_, ?_, fun gb hgb => ?_, fun gb hgb => ?_,
    ⟨hapart.1, hapart.2.congr (let ⟨_, hb, _⟩ := hapart.2; hro.agree _ (hro.not_mem_of_some hb))⟩⟩
  rotate_left 3
  · obtain ⟨gw, hg, rfl⟩ := List.mem_map.mp (show gb ∈ gzWits.map GzWitness.gzBid by rw [hmg]; exact hgb)
    obtain ⟨blk, hblk, _⟩ := (hgz gw hg).owned_heap gw.gzBid (by simp [GzWitness.ownedList])
    exact (hsafe gw.gzBid hgb).congr_block (hro.agree _ (hro.not_mem_of_some hblk)) rfl
  · obtain ⟨gw, hg, rfl⟩ := List.mem_map.mp (show gb ∈ gzWits.map GzWitness.gzBid by rw [hmg]; exact hgb)
    obtain ⟨blk, hblk, _⟩ := (hgz gw hg).owned_heap gw.gzBid (by simp [GzWitness.ownedList])
    exact (hrest gw.gzBid hgb).congr_block (hro.agree _ (hro.not_mem_of_some hblk))
  · intro p hp
    rcases hst p hp with ⟨hss, hnotown, hnotwin⟩
    refine ⟨?_, hnotown, hnotwin⟩
    have hst_mem : p.2.stBid ∈ p.2.ownedList := p.2.stBid_mem_ownedList
    have hown_st : owned p.2.stBid := (hown _).mpr (mem_allOwnedList_of_stream hp hst_mem)
    have hne : p.1 ≠ p.2.stBid := fun heq => hnotown (heq ▸ hown_st)
    have hsb_blk : (m.blocks p.1).isSome = true := by
      rcases gzwa_cw_readField?_ptr_ne_some_blk hne hss.state_eq with ⟨blk, hblk⟩
      simp [hblk]
    rcases p with ⟨sb, sw⟩
    cases sw with
    | deflate dw =>
      refine ⟨hro.deflateStateInv hsb_blk hss.1, ?_⟩
      rcases Option.isSome_iff_exists.mp hsb_blk with ⟨sblk, hsblk'⟩
      obtain ⟨dt, hdt⟩ := hss.2.1
      obtain ⟨stblk, hstblk, _⟩ := DeflateStateInv.owned_heap hss.1 dw.stBid
        (by simp [DeflateWitness.ownedList])
      exact ⟨⟨dt, by rw [readIntField?_congr_block prog.tags (hro.agree sb (hro.not_mem_of_some hsblk'))]; exact hdt⟩,
        hss.2.2.congr_block (hro.agree _ (hro.not_mem_of_some hstblk))⟩
    | inflate iw => exact hro.inflateStateInv hsb_blk hss
    | inflateBack ibw => exact hro.inflateBackInv hsb_blk hss
  · intro gw hg
    exact hro.gzStateInv (hgz gw hg)
  · intro b hb
    obtain ⟨hno, hm0b, hne, blk, hblk, hgk, hgp⟩ := hstr b hb
    refine ⟨hno, hm0b, hne, blk, ?_, hgk, hgp⟩
    rw [hro.agree b (hro.not_mem_of_some hblk)]
    exact hblk


theorem gzwa_cw_nodup_append_disj {α : Type _} {l₁ l₂ : List α}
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


theorem gzwa_cw_nodup_append_of_disj {α : Type _} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hd : ∀ x, x ∈ l₁ → x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h2
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
    exact ⟨⟨h1.1, hd a (.head _)⟩, ih h1.2 (fun x hx => hd x (.tail _ hx))⟩


theorem gzwa_cw_stream_ne_errno {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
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


theorem gzwa_cw_mem_flatMap_filter_ne {α β : Type _} [DecidableEq α]
    {f : α → List β} {l : List α} {p : α → Bool} {x : β}
    (h : x ∈ (l.filter p).flatMap f) : x ∈ l.flatMap f := by
  rw [List.mem_flatMap] at h ⊢
  rcases h with ⟨a, ha, hx⟩
  exact ⟨a, (List.mem_filter.mp ha).1, hx⟩


theorem gzwa_cw_nodup_flatMap_filter {α β : Type _}
    {f : α → List β} {l : List α} (p : α → Bool)
    (h : (l.flatMap f).Nodup) : ((l.filter p).flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons] at h
    obtain ⟨ha, ht, hdisj⟩ := gzwa_cw_nodup_append_disj h
    simp only [List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih ht
    · simp only [↓reduceIte, List.flatMap_cons]
      refine gzwa_cw_nodup_append_of_disj ha (ih ht) (fun x hxa hxt => ?_)
      rw [List.mem_flatMap] at hxt
      rcases hxt with ⟨b, hb, hxb⟩
      exact hdisj x hxa (List.mem_flatMap.mpr ⟨b, (List.mem_filter.mp hb).1, hxb⟩)


theorem gzwa_cw_gz_owned_disj {gzWits : List GzWitness} {gw0 : GzWitness}
    (hnd : (gzWits.flatMap GzWitness.ownedList).Nodup) (h0 : gw0 ∈ gzWits) :
    ∀ g ∈ gzWits, g ≠ gw0 → ∀ y ∈ g.ownedList, y ∉ gw0.ownedList := by
  intro g hg hne
  induction gzWits with
  | nil => cases hg
  | cons hd tl ih =>
    rw [List.flatMap_cons] at hnd
    obtain ⟨_, hnd_tl, hd_disj⟩ := gzwa_cw_nodup_append_disj hnd
    rcases List.mem_cons.mp hg with rfl | hgt <;> rcases List.mem_cons.mp h0 with h0hd | h0tl
    · exact False.elim (hne h0hd.symm)
    · intro y hy hy0; exact hd_disj y hy (List.mem_flatMap.mpr ⟨gw0, h0tl, hy0⟩)
    · subst h0hd; intro y hy hy0; exact hd_disj y hy0 (List.mem_flatMap.mpr ⟨g, hgt, hy⟩)
    · exact ih hnd_tl h0tl hgt

theorem gzwa_cw_closeR_pre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzCloseRPre prog gEnv m0 os0 m_clean os args) :
    GzCloseRPre prog gEnv m0 os0 m os args := by
  obtain ⟨v, owned, file, hargs, hInv, hrdy⟩ := hp
  exact ⟨v, owned, file, hargs, gzwa_cw_zlibInv_slot hInv hslot, hrdy⟩

theorem gzwa_cw_closeGz_congr {v : ClientView} {p : Val} {m1 m2 : Mem} (hblks : ∀ b, m2.blocks b = m1.blocks b) :
    v.closeGz p m2 = v.closeGz p m1 := by
  unfold ClientView.closeGz; simp only [hblks]

/-- The effect accumulated so far by `gzclose_r`: only the handle's blocks are mutated or freed. -/
def GzwaCwEff (gw : GzWitness) (m m' : Mem) (os os' : OSState) : Prop :=
  ∃ mr mb al fr, OSLocalEffect m m' os os' mr mb al fr ∧
    (∀ b, (TouchesBlock mr b ∨ mb b) → b ∈ gw.ownedList) ∧ (∀ b, fr b → b ∈ gw.ownedList) ∧
    (∀ b, al b → False) ∧ os'.readBudget = os.readBudget ∧ os'.strerrorBlk = os.strerrorBlk

theorem GzwaCwEff.refl (gw : GzWitness) (m : Mem) (os : OSState) : GzwaCwEff gw m m os os :=
  ⟨[], fun _ => False, fun _ => False, fun _ => False, OSLocalEffect.refl m os,
    fun b h => h.elim (fun ht => absurd ht (touchesBlock_nil b)) False.elim, fun _ h => h.elim, fun _ h => h,
    rfl, rfl⟩

theorem GzwaCwEff.step {gw : GzWitness} {m m1 m2 : Mem} {os os1 os2 : OSState}
    {mr2 : List (BlockId × Nat × Nat)} {mb2 al2 fr2 : BlockId → Prop}
    (E : GzwaCwEff gw m m1 os os1) (h12 : OSLocalEffect m1 m2 os1 os2 mr2 mb2 al2 fr2)
    (hmod : ∀ b, (TouchesBlock mr2 b ∨ mb2 b) → b ∈ gw.ownedList) (hfr : ∀ b, fr2 b → b ∈ gw.ownedList)
    (hal : ∀ b, al2 b → False) (hbud : os2.readBudget = os1.readBudget) (hstr : os2.strerrorBlk = os1.strerrorBlk) :
    GzwaCwEff gw m m2 os os2 := by
  obtain ⟨mr, mb, al, fr, h01, hm1, hf1, ha1, hb1, hs1⟩ := E
  refine ⟨_, _, _, _, h01.trans h12, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, hbud.trans hb1, hstr.trans hs1⟩
  · rcases hb with ⟨r, hr, hrb⟩ | hb
    · rcases List.mem_append.mp hr with hr | hr
      · exact hm1 b (Or.inl ⟨r, hr, hrb⟩)
      · exact hmod b (Or.inl ⟨r, hr, hrb⟩)
    · rcases hb with hb | hb | ⟨_, hb⟩
      · exact hm1 b (Or.inr hb)
      · exact hmod b (Or.inr hb)
      · exact (ha1 b hb).elim
  · rcases hb with hb | ⟨hb, _⟩
    · exact hf1 b hb
    · exact hfr b hb
  · rcases hb with ⟨hb, _⟩ | hb
    · exact ha1 b hb
    · exact hal b hb

theorem GzwaCwEff.post_ext {gw : GzWitness} {m m1 m2 : Mem} {os os' : OSState}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b) (E : GzwaCwEff gw m m1 os os') :
    GzwaCwEff gw m m2 os os' := by
  obtain ⟨mr, mb, al, fr, heff, a, b, c, d, e⟩ := E
  exact ⟨mr, mb, al, fr, heff.post_ext hle hblks, a, b, c, d, e⟩


end Zlib.Proof.GzwriteApi
