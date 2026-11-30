import Zlib.Proof.Gzread.Rd.Loop.Loop25

/-! # `gz_read` loop exit: the store `state->past = 1` as a step, and the exit facts through a step without
extra blocks (`Zlib.Proof.GzreadRdLoop26`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzrdPastMr (gz : BlockId) : List (BlockId × Nat × Nat) := [(gz, 92, 96)]

theorem gzrdPastMr_mem {gz : BlockId} {r : BlockId × Nat × Nat} (hr : r ∈ gzrdPastMr gz) : r = (gz, 92, 96) := by
  simpa using hr

/-- The store `state->past = 1` is a `GZ_READ` step without extra blocks. -/
theorem gzrd_pastWrite_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {mA : Mem} {osA : OSState} {gwA : GzWitness} {mC : Mem}
    (S : GzReadStepPre prog gEnv m0 os0 mA osA gwA)
    (heff : OSLocalEffect mA mC osA osA (gzrdPastMr gwA.gzBid) (fun _ => False) (fun _ => False) (fun _ => False))
    (hpast' : readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gz_state" "past" = some 1) :
    FrozenGzReadStepPost prog gEnv m0 os0 mA osA gwA (fun _ => False) mC osA gwA ∧
    readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gzFile_s" "pos" =
      readIntField? prog.tags mA (.ptr gwA.gzBid 0) "gzFile_s" "pos" ∧
    readNatField? prog.tags mC (.ptr gwA.gzBid 0) "gzFile_s" "have" =
      readNatField? prog.tags mA (.ptr gwA.gzBid 0) "gzFile_s" "have" ∧
    readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gz_state" "skip" =
      readIntField? prog.tags mA (.ptr gwA.gzBid 0) "gz_state" "skip" := by
  have S0 := S
  obtain ⟨hlib, hinv, hmode, hfresh, hstrV, hsafe⟩ := S
  have hc := hinv
  obtain ⟨_, hgz_blk, _, _, mode, _, size, want, _, _, past, _, _, skip0, err, xHave, xPos,
    f1, _, f3, f4, _, _, f7, _, _, f10, f11, f12, f13, _, b2, b3, b4, b5, b6, b7, b8, b9, _, hmr, _, hsz0, hread, _⟩ := hc
  rw [hmode] at f1; cases f1
  obtain ⟨gzBlk, hgb, _, _, _, _⟩ := hgz_blk
  have hgz_ne_err : gwA.gzBid ≠ osA.errnoBlk := by
    rw [hlib.2.2.errnoBlkEq]; exact (hfresh gwA.gzBid (by simp [GzWitness.ownedList])).2
  have hprF := fun (fld : String) (fd : FieldDesc) (hf : gzStateSchema.field? fld = some fd)
      (hd : ∀ r ∈ gzrdPastMr gwA.gzBid, r.2.2 ≤ fd.off ∨ fd.off + fd.sz ≤ r.2.1) =>
    readField?_gz_of_osLocalEffect h heff hgb hgz_ne_err id (fun _ => rfl) hf (fun r hr _ => hd r hr)
  have hprX := fun (fld : String) (fd : FieldDesc) (hf : gzFileSchema.field? fld = some fd)
      (hd : ∀ r ∈ gzrdPastMr gwA.gzBid, r.2.2 ≤ fd.off ∨ fd.off + fd.sz ≤ r.2.1) =>
    gzrd_readField?_gzx_of_osLocalEffect h heff hgb hgz_ne_err id (fun _ => rfl) hf (fun r hr _ => hd r hr)
  have hhave_eq : readNatField? prog.tags mC (.ptr gwA.gzBid 0) "gzFile_s" "have" =
      readNatField? prog.tags mA (.ptr gwA.gzBid 0) "gzFile_s" "have" := by
    unfold readNatField?
    rw [hprX "have" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdPastMr_mem hr with rfl <;> (dsimp only; decide))]
  have hpos_eq : readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gzFile_s" "pos" =
      readIntField? prog.tags mA (.ptr gwA.gzBid 0) "gzFile_s" "pos" := by
    unfold readIntField?
    rw [hprX "pos" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdPastMr_mem hr with rfl <;> (dsimp only; decide))]
  have hnext_eq : readField? prog.tags mC (.ptr gwA.gzBid 0) "gzFile_s" "next" =
      readField? prog.tags mA (.ptr gwA.gzBid 0) "gzFile_s" "next" :=
    hprX "next" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdPastMr_mem hr with rfl <;> (dsimp only; decide))
  have hdisj : ∀ r ∈ gzrdPastMr gwA.gzBid, (r.2.2 ≤ 24 ∨ 44 ≤ r.2.1) ∧ (r.2.2 ≤ 48 ∨ 88 ≤ r.2.1) ∧
      (r.2.2 ≤ 96 ∨ 112 ≤ r.2.1) ∧ (r.2.2 ≤ 136 ∨ 144 ≤ r.2.1) ∧ (r.2.2 ≤ 148 ∨ 248 ≤ r.2.1) := by
    intro r hr; rcases gzrdPastMr_mem hr with rfl <;> (dsimp only; decide)
  have hcore := gzStateInvBase_of_gz_mut (tP := false) (gw := gwA) (clearMsg := false) (wantN := want) (past' := 1)
      (skip' := skip0) (err' := err) (xHaveN := xHave) (xPos' := xPos)
    h hlib hinv hfresh (heff.congr_freed fun _ => by simp) rfl
    (fun r hr => by rcases gzrdPastMr_mem hr with rfl <;> rfl) hdisj
    (by unfold readNatField?; rw [hprF "want" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdPastMr_mem hr with rfl <;> (dsimp only; decide))]; exact f4)
    hpast' (by unfold readIntField?; rw [hprF "skip" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdPastMr_mem hr with rfl <;> (dsimp only; decide))]; exact f10)
    (by unfold readIntField?; rw [hprF "err" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdPastMr_mem hr with rfl <;> (dsimp only; decide))]; exact f11)
    (hhave_eq.trans f12) (hpos_eq.trans f13)
    (fun _ => by
      obtain ⟨_, _, _, eof, _, _, _, he, _⟩ := hmr rfl
      exact ⟨eof, by unfold readIntField?; rw [hprF "eof" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdPastMr_mem hr with rfl <;> (dsimp only; decide))]; exact he, Or.inr he⟩)
    ⟨fun r hr => by rcases gzrdPastMr_mem hr with rfl <;> (dsimp only; decide), b2.1⟩
    b3 b4 (fun sz hs => by rw [f3] at hs; cases hs; exact b5)
    ⟨b6, b7, b8, by simpa using b9, fun hm => by rw [hmode] at hm; cases hm⟩
    (fun hs0 => by
      rw [f3] at hs0; cases hs0
      refine ⟨(hsz0 rfl).2.2.2.1, ?_⟩
      unfold readNatField?
      rw [readField?_strm_of_osLocalEffect h heff hgb hgz_ne_err id (fun _ => rfl) (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
        (fun r hr _ => by rcases gzrdPastMr_mem hr with rfl <;> (dsimp only; decide))]
      exact (hsz0 rfl).2.2.2.2.2.1)
    (fun sz hs hpos0 _ => by
      rw [f3] at hs; cases hs
      obtain ⟨-, -, outBid, -, -, outBlk, -, houtw, -, -, -, -, -, -, -, hout_m, -, -, -, -, -, -, -, -, -, -, hrx⟩ := hread ⟨hpos0, rfl⟩
      obtain ⟨hle2, hxn⟩ := hrx rfl
      refine ⟨Or.inl (fun r hr => by rcases gzrdPastMr_mem hr with rfl <;> (dsimp only; decide)), hle2, ?_⟩
      rcases hxn with hz | ⟨xOff, hxf, hxle, hbytes⟩
      · exact Or.inl hz
      · refine Or.inr fun ob oblk hob hoblk => ?_
        rw [houtw] at hob; cases hob; rw [hout_m] at hoblk; cases hoblk
        exact ⟨xOff, hnext_eq.trans hxf, hxle, hbytes⟩)
    (fun _ _ _ hm => by rw [hmode] at hm; cases hm) (herr_rng' := b2.2)
  have hmode' : readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gz_state" "mode" = some 7247 := by
    unfold readIntField?
    rw [hprF "mode" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdPastMr_mem hr with rfl <;> (dsimp only; decide))]
    exact hmode
  have hsafe' := gzStrmMsgSafe_of_osLocalEffect h heff hgb hgz_ne_err id rfl
    (fun r hr _ => by rcases gzrdPastMr_mem hr with rfl <;> (dsimp only; omega)) hsafe
  have hfz := frozenGzReadStepPost_of_gzOnly S0 heff
    (fun r hr => by rcases gzrdPastMr_mem hr with rfl <;> rfl) hcore hmode' hsafe'
  exact ⟨hfz, hpos_eq, hhave_eq, by
    unfold readIntField?
    rw [hprF "skip" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdPastMr_mem hr with rfl <;> (dsimp only; decide))]⟩

end Zlib.Proof.GzreadRd
