import Zlib.Proof.Gzread.Rd.Loop.Loop31

/-! # `gz_read` loop: the store `state->x.pos += n` (invariant and phase) (`Zlib.Proof.GzreadRdLoop32`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzrdPosMr (gz : BlockId) : List (BlockId × Nat × Nat) := [(gz, 16, 24)]

theorem gzrdPosMr_mem {gz : BlockId} {r : BlockId × Nat × Nat} (hr : r ∈ gzrdPosMr gz) : r = (gz, 16, 24) := by
  simpa using hr

/-- The store `state->x.pos += n` keeps `GzStateInvBase tP` (new bounds supplied) and the phase. -/
theorem gzrd_posWrite_base {tP : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {mA : Mem} {osA : OSState} {gwA : GzWitness} {mC : Mem} {x : Int} {hv k : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 mA osA) (hinv : GzStateInvBase tP true true prog.tags gEnv mA gwA)
    (hmode : readIntField? prog.tags mA (.ptr gwA.gzBid 0) "gz_state" "mode" = some 7247)
    (hfresh : HeapBlocksFreshFromLib m0 os0 gwA.ownedList)
    (heff : OSLocalEffect mA mC osA osA (gzrdPosMr gwA.gzBid) (fun _ => False) (fun _ => False) (fun _ => False))
    (hx : readIntField? prog.tags mA (.ptr gwA.gzBid 0) "gzFile_s" "pos" = some x)
    (hhv : readNatField? prog.tags mA (.ptr gwA.gzBid 0) "gzFile_s" "have" = some hv)
    (hsk : readIntField? prog.tags mA (.ptr gwA.gzBid 0) "gz_state" "skip" = some 0)
    (hpos' : readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gzFile_s" "pos" = some (x + k))
    (hb1 : x + k ≤ 2 ^ 63 - 1) (hb2 : 0 ≤ x + k + hv)
    (hb3 : if tP then x + k + hv ≤ 2 ^ 63 - 1 else x + k + hv ≤ 2 ^ 63) :
    GzStateInvBase tP true true prog.tags gEnv mC gwA ∧
    readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gz_state" "mode" = some 7247 ∧
    readNatField? prog.tags mC (.ptr gwA.gzBid 0) "gzFile_s" "have" = some hv ∧
    readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gz_state" "skip" = some 0 ∧
    gzrdReadPhase prog.tags mC gwA.gzBid = gzrdReadPhase prog.tags mA gwA.gzBid := by
  have hc := hinv
  obtain ⟨_, hgz_blk, _, _, mode, _, size, want, _, _, past, _, _, skip0, err, xHave, xPos,
    f1, _, f3, f4, _, _, f7, _, _, f10, f11, f12, f13, _, b2, b3, b4, b5, b6, b7, b8, b9, _, hmr, _, hsz0, hread, _⟩ := hc
  rw [hmode] at f1; cases f1
  obtain ⟨gzBlk, hgb, _, _, _, _⟩ := hgz_blk
  have hgz_ne_err : gwA.gzBid ≠ osA.errnoBlk := by
    rw [hlib.2.2.errnoBlkEq]; exact (hfresh gwA.gzBid (by simp [GzWitness.ownedList])).2
  have hprF := fun (fld : String) (fd : FieldDesc) (hf : gzStateSchema.field? fld = some fd)
      (hd : ∀ r ∈ gzrdPosMr gwA.gzBid, r.2.2 ≤ fd.off ∨ fd.off + fd.sz ≤ r.2.1) =>
    readField?_gz_of_osLocalEffect h heff hgb hgz_ne_err id (fun _ => rfl) hf (fun r hr _ => hd r hr)
  have hprX := fun (fld : String) (fd : FieldDesc) (hf : gzFileSchema.field? fld = some fd)
      (hd : ∀ r ∈ gzrdPosMr gwA.gzBid, r.2.2 ≤ fd.off ∨ fd.off + fd.sz ≤ r.2.1) =>
    gzrd_readField?_gzx_of_osLocalEffect h heff hgb hgz_ne_err id (fun _ => rfl) hf (fun r hr _ => hd r hr)
  have hhave_eq : readNatField? prog.tags mC (.ptr gwA.gzBid 0) "gzFile_s" "have" =
      readNatField? prog.tags mA (.ptr gwA.gzBid 0) "gzFile_s" "have" := by
    unfold readNatField?
    rw [hprX "have" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdPosMr_mem hr with rfl <;> (dsimp only; decide))]
  have hnext_eq : readField? prog.tags mC (.ptr gwA.gzBid 0) "gzFile_s" "next" =
      readField? prog.tags mA (.ptr gwA.gzBid 0) "gzFile_s" "next" :=
    hprX "next" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdPosMr_mem hr with rfl <;> (dsimp only; decide))
  have hdisj : ∀ r ∈ gzrdPosMr gwA.gzBid, (r.2.2 ≤ 24 ∨ 44 ≤ r.2.1) ∧ (r.2.2 ≤ 48 ∨ 88 ≤ r.2.1) ∧
      (r.2.2 ≤ 96 ∨ 112 ≤ r.2.1) ∧ (r.2.2 ≤ 136 ∨ 144 ≤ r.2.1) ∧ (r.2.2 ≤ 148 ∨ 248 ≤ r.2.1) := by
    intro r hr; rcases gzrdPosMr_mem hr with rfl <;> (dsimp only; decide)
  rw [hx] at f13; cases f13
  rw [hhv] at f12; cases f12
  rw [hsk] at f10; cases f10
  have hskip_eq : readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gz_state" "skip" = some 0 := by
    unfold readIntField?; rw [hprF "skip" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdPosMr_mem hr with rfl <;> (dsimp only; decide))]; exact hsk
  have hcore := gzStateInvBase_of_gz_mut (tP := tP) (gw := gwA) (clearMsg := false) (wantN := want) (past' := past)
      (skip' := 0) (err' := err) (herr_rng' := b2.2) (xHaveN := hv) (xPos' := x + k)
    h hlib hinv hfresh (heff.congr_freed fun _ => by simp) rfl
    (fun r hr => by rcases gzrdPosMr_mem hr with rfl <;> rfl) hdisj
    (by unfold readNatField?; rw [hprF "want" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdPosMr_mem hr with rfl <;> (dsimp only; decide))]; exact f4)
    (by unfold readIntField?; rw [hprF "past" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdPosMr_mem hr with rfl <;> (dsimp only; decide))]; exact f7) hskip_eq
    (by unfold readIntField?; rw [hprF "err" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdPosMr_mem hr with rfl <;> (dsimp only; decide))]; exact f11)
    (hhave_eq.trans hhv) hpos'

    (fun _ => by
      obtain ⟨_, _, _, eof, _, _, _, he, _⟩ := hmr rfl
      exact ⟨eof, by unfold readIntField?; rw [hprF "eof" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdPosMr_mem hr with rfl <;> (dsimp only; decide))]; exact he, Or.inr he⟩)
    ⟨fun r hr => by rcases gzrdPosMr_mem hr with rfl <;> (dsimp only; decide), b2.1⟩
    b3 b4 (fun sz hs => by rw [f3] at hs; cases hs; exact b5)
    ⟨Int.le_refl _, by omega, hb2, hb3, fun hm => by rw [hmode] at hm; cases hm⟩
    (fun hs0 => by
      rw [f3] at hs0; cases hs0
      refine ⟨(hsz0 rfl).2.2.2.1, ?_⟩
      unfold readNatField?
      rw [readField?_strm_of_osLocalEffect h heff hgb hgz_ne_err id (fun _ => rfl) (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
        (fun r hr _ => by rcases gzrdPosMr_mem hr with rfl <;> (dsimp only; decide))]
      exact (hsz0 rfl).2.2.2.2.2.1)
    (fun sz hs hpos0 _ => by
      rw [f3] at hs; cases hs
      obtain ⟨-, -, outBid, -, -, outBlk, -, houtw, -, -, -, -, -, -, -, hout_m, -, -, -, -, -, -, -, -, -, -, hrx⟩ := hread ⟨hpos0, rfl⟩
      obtain ⟨hle2, hxn⟩ := hrx rfl
      refine ⟨Or.inl (fun r hr => by rcases gzrdPosMr_mem hr with rfl <;> (dsimp only; decide)), hle2, ?_⟩
      rcases hxn with hz | ⟨xOff, hxf, hxle, hbytes⟩
      · exact Or.inl hz
      · refine Or.inr fun ob oblk hob hoblk => ?_
        rw [houtw] at hob; cases hob; rw [hout_m] at hoblk; cases hoblk
        exact ⟨xOff, hnext_eq.trans hxf, hxle, hbytes⟩)
    (fun _ _ _ hm => by rw [hmode] at hm; cases hm)
  have hmode' : readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gz_state" "mode" = some 7247 := by
    unfold readIntField?
    rw [hprF "mode" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdPosMr_mem hr with rfl <;> (dsimp only; decide))]
    exact hmode
  refine ⟨hcore, hmode', hhave_eq.trans hhv, hskip_eq, ?_⟩
  unfold gzrdReadPhase
  rw [hhave_eq]
  rw [show readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gz_state" "eof" =
      readIntField? prog.tags mA (.ptr gwA.gzBid 0) "gz_state" "eof" by
    unfold readIntField?; rw [hprF "eof" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdPosMr_mem hr with rfl <;> (dsimp only; decide))]]
  rw [show readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gz_state" "how" =
      readIntField? prog.tags mA (.ptr gwA.gzBid 0) "gz_state" "how" by
    unfold readIntField?; rw [hprF "how" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdPosMr_mem hr with rfl <;> (dsimp only; decide))]]
  rw [show readNatField? prog.tags mC (.ptr gwA.gzBid 136) "z_stream_s" "avail_in" =
      readNatField? prog.tags mA (.ptr gwA.gzBid 136) "z_stream_s" "avail_in" by
    unfold readNatField?; rw [readField?_strm_of_osLocalEffect h heff hgb hgz_ne_err id (fun _ => rfl) (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
        (fun r hr _ => by rcases gzrdPosMr_mem hr with rfl <;> (dsimp only; decide))]]

end Zlib.Proof.GzreadRd
