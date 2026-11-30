import Zlib.Proof.Gzread.Rd.Loop.Loop56

/-! # `gz_read` loop, `GZIP` arm: `state->x.have = 0` after `gz_decomp`, and slot writes for any `checkReadX`
(`Zlib.Proof.GzreadRdLoop57`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- (any `checkReadX`) `GzReadStepPre` is not affected by a write to a stack block outside the library state. -/
theorem gzrd_stepPreC_slotMut {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m1 m' : Mem} {os : OSState} {gw : GzWitness} {bid : BlockId} {lo hi : Nat} {sblk : Block} {cX0 : Bool}
    (hpre : LibGlobalsOk prog gEnv m0 os0 m1 os ∧ GzStateInvBase false cX0 true prog.tags gEnv m1 gw ∧
      readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 ∧
      HeapBlocksFreshFromLib m0 os0 gw.ownedList ∧ OsStrerrorValid m0 m1 os (fun b => b ∈ gw.ownedList) ∧
      GzStrmMsgSafe prog.tags m1 os gw.gzBid) (hm0 : (m0.blocks bid).isNone = true)
    (hsb : m1.blocks bid = some sblk) (hsk : sblk.kind = .stack) (hmut : MemMutRange m1 m' bid lo hi) :
    LibGlobalsOk prog gEnv m0 os0 m' os ∧ GzStateInvBase false cX0 true prog.tags gEnv m' gw ∧
      readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 ∧
      HeapBlocksFreshFromLib m0 os0 gw.ownedList ∧ OsStrerrorValid m0 m' os (fun b => b ∈ gw.ownedList) ∧
      GzStrmMsgSafe prog.tags m' os gw.gzBid := by
  obtain ⟨hlib, hinv, hmode, hfresh, hsv, hms⟩ := hpre
  have hblk : ∀ b, b ≠ bid → m'.blocks b = m1.blocks b := hmut.2.1
  have hown : ∀ b ∈ gw.ownedList, m'.blocks b = m1.blocks b := fun b hb => by
    obtain ⟨blk, h1, h2, _⟩ := hinv.owned_heap b hb
    exact hblk b (gzrd_ne_of_stack h1 hsb hsk (by rw [h2]; decide))
  obtain ⟨eblk, heb, hes, hea, hep, hek⟩ := hlib.2.2.errnoValid
  have hne_err : os.errnoBlk ≠ bid := gzrd_ne_of_stack heb hsb hsk (by rw [hek]; decide)
  have hgz := hown gw.gzBid (by simp [GzWitness.ownedList])
  refine ⟨?_, GzStateInvBase.congr_blocks hown (fun b blk h1 h2 _ => hblk b (gzrd_ne_of_stack h1 hsb hsk
      (by rw [h2]; decide))) hinv, by rw [readIntField?_congr_block prog.tags hgz]; exact hmode, hfresh, ?_,
    hms.congr_block hgz rfl⟩
  · refine LibGlobalsOk.of_framePreserved hlib (modSet := fun b => b = bid)
      ⟨fun b _ hna => hblk b hna, fun b blk hn hs hna => by rw [hblk b hna, hn] at hs; cases hs⟩
      (fun b hb _ he => by subst he; rw [Option.isNone_iff_eq_none] at hm0; rw [hm0] at hb; cases hb) rfl
      ⟨eblk, (hblk _ hne_err).trans heb, hes, hea, hep, hek⟩
  · intro b hb
    obtain ⟨h1, h2, h3, blk, hb1, hk, hp⟩ := hsv b hb
    exact ⟨h1, h2, h3, blk, (hblk b (gzrd_ne_of_stack hb1 hsb hsk (by rw [hk]; decide))).trans hb1, hk, hp⟩

/-- The store `state->x.have = 0` (with `x.pos ≥ 0`) from a state with any `checkReadX`: the invariant with
`checkReadX = true` afterwards. -/
theorem gzrd_haveZero_baseC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {mA : Mem} {osA : OSState} {gwA : GzWitness} {mC : Mem} {cX0 : Bool}
    (hlib : LibGlobalsOk prog gEnv m0 os0 mA osA) (hinv : GzStateInvBase false cX0 true prog.tags gEnv mA gwA)
    (hmode : readIntField? prog.tags mA (.ptr gwA.gzBid 0) "gz_state" "mode" = some 7247)
    (hfresh : HeapBlocksFreshFromLib m0 os0 gwA.ownedList) (hsafe : GzStrmMsgSafe prog.tags mA osA gwA.gzBid)
    (heff : OSLocalEffect mA mC osA osA (gzrdHaveMr gwA.gzBid) (fun _ => False) (fun _ => False) (fun _ => False))
    (hhave' : readNatField? prog.tags mC (.ptr gwA.gzBid 0) "gzFile_s" "have" = some 0)
    (hx0 : ∀ x, readIntField? prog.tags mA (.ptr gwA.gzBid 0) "gzFile_s" "pos" = some x → 0 ≤ x) :
    GzStateInvBase false true true prog.tags gEnv mC gwA ∧
    readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gz_state" "mode" = some 7247 ∧
    GzStrmMsgSafe prog.tags mC osA gwA.gzBid ∧
    readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gzFile_s" "pos" =
      readIntField? prog.tags mA (.ptr gwA.gzBid 0) "gzFile_s" "pos" ∧
    readNatField? prog.tags mC (.ptr gwA.gzBid 0) "gzFile_s" "have" = some 0 ∧
    readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gz_state" "skip" =
      readIntField? prog.tags mA (.ptr gwA.gzBid 0) "gz_state" "skip" ∧
    readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gz_state" "eof" =
      readIntField? prog.tags mA (.ptr gwA.gzBid 0) "gz_state" "eof" ∧
    readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gz_state" "how" =
      readIntField? prog.tags mA (.ptr gwA.gzBid 0) "gz_state" "how" ∧
    readNatField? prog.tags mC (.ptr gwA.gzBid 136) "z_stream_s" "avail_in" =
      readNatField? prog.tags mA (.ptr gwA.gzBid 136) "z_stream_s" "avail_in" := by
  have hc := hinv
  obtain ⟨_, hgz_blk, _, _, mode, _, size, want, _, _, past, _, _, skip0, err, xHave, xPos,
    f1, _, f3, f4, _, _, f7, _, _, f10, f11, f12, f13, _, b2, b3, b4, b5, b6, b7, b8, b9, _, hmr, _, hsz0, hread, _⟩ := hc
  rw [hmode] at f1; cases f1
  obtain ⟨gzBlk, hgb, _, _, _, _⟩ := hgz_blk
  have hgz_ne_err : gwA.gzBid ≠ osA.errnoBlk := by
    rw [hlib.2.2.errnoBlkEq]; exact (hfresh gwA.gzBid (by simp [GzWitness.ownedList])).2
  have hprF := fun (fld : String) (fd : FieldDesc) (hf : gzStateSchema.field? fld = some fd)
      (hd : ∀ r ∈ gzrdHaveMr gwA.gzBid, r.2.2 ≤ fd.off ∨ fd.off + fd.sz ≤ r.2.1) =>
    readField?_gz_of_osLocalEffect h heff hgb hgz_ne_err id (fun _ => rfl) hf (fun r hr _ => hd r hr)
  have hprX := fun (fld : String) (fd : FieldDesc) (hf : gzFileSchema.field? fld = some fd)
      (hd : ∀ r ∈ gzrdHaveMr gwA.gzBid, r.2.2 ≤ fd.off ∨ fd.off + fd.sz ≤ r.2.1) =>
    gzrd_readField?_gzx_of_osLocalEffect h heff hgb hgz_ne_err id (fun _ => rfl) hf (fun r hr _ => hd r hr)
  have hpos_eq : readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gzFile_s" "pos" =
      readIntField? prog.tags mA (.ptr gwA.gzBid 0) "gzFile_s" "pos" := by
    unfold readIntField?
    rw [hprX "pos" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdHaveMr_mem hr with rfl <;> (dsimp only; decide))]
  have hnext_eq : readField? prog.tags mC (.ptr gwA.gzBid 0) "gzFile_s" "next" =
      readField? prog.tags mA (.ptr gwA.gzBid 0) "gzFile_s" "next" :=
    hprX "next" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdHaveMr_mem hr with rfl <;> (dsimp only; decide))
  have hdisj : ∀ r ∈ gzrdHaveMr gwA.gzBid, (r.2.2 ≤ 24 ∨ 44 ≤ r.2.1) ∧ (r.2.2 ≤ 48 ∨ 88 ≤ r.2.1) ∧
      (r.2.2 ≤ 96 ∨ 112 ≤ r.2.1) ∧ (r.2.2 ≤ 136 ∨ 144 ≤ r.2.1) ∧ (r.2.2 ≤ 148 ∨ 248 ≤ r.2.1) := by
    intro r hr; rcases gzrdHaveMr_mem hr with rfl <;> (dsimp only; decide)
  have hcore := gzrd_gz_mut_cX (tP := false) (gw := gwA) (clearMsg := false) (wantN := want) (past' := past)
      (skip' := skip0) (err' := err) (herr_rng' := b2.2) (xHaveN := 0) (xPos' := xPos)
    h hlib hinv hfresh (heff.congr_freed fun _ => by simp) rfl
    (fun r hr => by rcases gzrdHaveMr_mem hr with rfl <;> rfl) hdisj
    (by unfold readNatField?; rw [hprF "want" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdHaveMr_mem hr with rfl <;> (dsimp only; decide))]; exact f4)
    (by unfold readIntField?; rw [hprF "past" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdHaveMr_mem hr with rfl <;> (dsimp only; decide))]; exact f7)
    (by unfold readIntField?; rw [hprF "skip" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdHaveMr_mem hr with rfl <;> (dsimp only; decide))]; exact f10)
    (by unfold readIntField?; rw [hprF "err" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdHaveMr_mem hr with rfl <;> (dsimp only; decide))]; exact f11)
    hhave' (hpos_eq.trans f13)
    (fun _ => by
      obtain ⟨_, _, _, eof, _, _, _, he, _⟩ := hmr rfl
      exact ⟨eof, by unfold readIntField?; rw [hprF "eof" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdHaveMr_mem hr with rfl <;> (dsimp only; decide))]; exact he, Or.inr he⟩)
    ⟨fun r hr => by rcases gzrdHaveMr_mem hr with rfl <;> (dsimp only; decide), b2.1⟩
    b3 b4 (fun sz hs => by rw [f3] at hs; cases hs; exact b5)
    ⟨b6, b7, by have := hx0 xPos f13; omega, by simp only [Bool.false_eq_true, ↓reduceIte]; omega,
      fun hm => by rw [hmode] at hm; cases hm⟩
    (fun hs0 => by
      rw [f3] at hs0; cases hs0
      refine ⟨rfl, ?_⟩
      unfold readNatField?
      rw [readField?_strm_of_osLocalEffect h heff hgb hgz_ne_err id (fun _ => rfl) (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
        (fun r hr _ => by rcases gzrdHaveMr_mem hr with rfl <;> (dsimp only; decide))]
      exact (hsz0 rfl).2.2.2.2.2.1)
    (fun sz hs hpos0 _ => by
      rw [f3] at hs; cases hs
      obtain ⟨-, -, outBid, -, -, outBlk, -, houtw, -, -, -, -, -, -, -, hout_m, -, -, -, -, -, -, -, -, -, -, hrx⟩ := hread ⟨hpos0, rfl⟩
      exact ⟨Or.inl (fun r hr => by rcases gzrdHaveMr_mem hr with rfl <;> (dsimp only; decide)), Nat.zero_le _,
        Or.inl rfl⟩)
    (fun _ _ _ hm => by rw [hmode] at hm; cases hm)
  have hmode' : readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gz_state" "mode" = some 7247 := by
    unfold readIntField?
    rw [hprF "mode" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdHaveMr_mem hr with rfl <;> (dsimp only; decide))]
    exact hmode
  have hsafe' := gzStrmMsgSafe_of_osLocalEffect h heff hgb hgz_ne_err id rfl
    (fun r hr _ => by rcases gzrdHaveMr_mem hr with rfl <;> (dsimp only; omega)) hsafe
  refine ⟨hcore, hmode', hsafe', hpos_eq, hhave', by unfold readIntField?; rw [hprF "skip" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdHaveMr_mem hr with rfl <;> (dsimp only; decide))], ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold readIntField?; rw [hprF "eof" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdHaveMr_mem hr with rfl <;> (dsimp only; decide))]
  · unfold readIntField?; rw [hprF "how" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdHaveMr_mem hr with rfl <;> (dsimp only; decide))]
  · unfold readNatField?; rw [readField?_strm_of_osLocalEffect h heff hgb hgz_ne_err id (fun _ => rfl) (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
        (fun r hr _ => by rcases gzrdHaveMr_mem hr with rfl <;> (dsimp only; decide))]

end Zlib.Proof.GzreadRd
