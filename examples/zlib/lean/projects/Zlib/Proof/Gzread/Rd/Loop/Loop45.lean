import Zlib.Proof.Gzread.Rd.Loop.Loop44

/-! # `gz_read` loop, copy arm: the stores to `x.have`, `x.next` (and the accounting's `x.pos`) as one mutation of the
state block (`Zlib.Proof.GzreadRdLoop45`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzrdCopyMr (gz : BlockId) : List (BlockId × Nat × Nat) := [(gz, 0, 24)]

theorem gzrdCopyMr_mem {gz : BlockId} {r : BlockId × Nat × Nat} (hr : r ∈ gzrdCopyMr gz) : r = (gz, 0, 24) := by
  simpa using hr

/-- The stores `x.next += n; x.have -= n; … x.pos += n` (copy arm and accounting) keep `GzStateInvBase tP`. -/
theorem gzrd_copyWrite_base {tP : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {mA : Mem} {osA : OSState} {gwA : GzWitness} {mC : Mem} {x : Int} {hv k : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 mA osA) (hinv : GzStateInvBase tP true true prog.tags gEnv mA gwA)
    (hmode : readIntField? prog.tags mA (.ptr gwA.gzBid 0) "gz_state" "mode" = some 7247)
    (hfresh : HeapBlocksFreshFromLib m0 os0 gwA.ownedList)
    (heff : OSLocalEffect mA mC osA osA (gzrdCopyMr gwA.gzBid) (fun _ => False) (fun _ => False) (fun _ => False))
    (hx : readIntField? prog.tags mA (.ptr gwA.gzBid 0) "gzFile_s" "pos" = some x)
    (hhv : readNatField? prog.tags mA (.ptr gwA.gzBid 0) "gzFile_s" "have" = some hv)
    (hsk : readIntField? prog.tags mA (.ptr gwA.gzBid 0) "gz_state" "skip" = some 0)
    (hpos' : readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gzFile_s" "pos" = some (x + k))
    (hhv' : readNatField? prog.tags mC (.ptr gwA.gzBid 0) "gzFile_s" "have" = some (hv - k))
    (hnext' : ∀ ob xOff, readField? prog.tags mA (.ptr gwA.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat xOff)) →
      readField? prog.tags mC (.ptr gwA.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat (xOff + k))))
    (hkv : k ≤ hv) (hv0 : hv ≠ 0)
    (hb1 : x + k ≤ 2 ^ 63 - 1) :
    GzStateInvBase tP true true prog.tags gEnv mC gwA ∧
    readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gz_state" "mode" = some 7247 ∧
    readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gz_state" "skip" = some 0 := by
  have hc := hinv
  obtain ⟨_, hgz_blk, _, _, mode, _, size, want, _, _, past, _, _, skip0, err, xHave, xPos,
    f1, _, f3, f4, _, _, f7, _, _, f10, f11, f12, f13, _, b2, b3, b4, b5, b6, b7, b8, b9, _, hmr, _, hsz0, hread, _⟩ := hc
  rw [hmode] at f1; cases f1
  obtain ⟨gzBlk, hgb, _, _, _, _⟩ := hgz_blk
  have hgz_ne_err : gwA.gzBid ≠ osA.errnoBlk := by
    rw [hlib.2.2.errnoBlkEq]; exact (hfresh gwA.gzBid (by simp [GzWitness.ownedList])).2
  have hprF := fun (fld : String) (fd : FieldDesc) (hf : gzStateSchema.field? fld = some fd)
      (hd : ∀ r ∈ gzrdCopyMr gwA.gzBid, r.2.2 ≤ fd.off ∨ fd.off + fd.sz ≤ r.2.1) =>
    readField?_gz_of_osLocalEffect h heff hgb hgz_ne_err id (fun _ => rfl) hf (fun r hr _ => hd r hr)
  have hprX := fun (fld : String) (fd : FieldDesc) (hf : gzFileSchema.field? fld = some fd)
      (hd : ∀ r ∈ gzrdCopyMr gwA.gzBid, r.2.2 ≤ fd.off ∨ fd.off + fd.sz ≤ r.2.1) =>
    gzrd_readField?_gzx_of_osLocalEffect h heff hgb hgz_ne_err id (fun _ => rfl) hf (fun r hr _ => hd r hr)
  have hdisj : ∀ r ∈ gzrdCopyMr gwA.gzBid, (r.2.2 ≤ 24 ∨ 44 ≤ r.2.1) ∧ (r.2.2 ≤ 48 ∨ 88 ≤ r.2.1) ∧
      (r.2.2 ≤ 96 ∨ 112 ≤ r.2.1) ∧ (r.2.2 ≤ 136 ∨ 144 ≤ r.2.1) ∧ (r.2.2 ≤ 148 ∨ 248 ≤ r.2.1) := by
    intro r hr; rcases gzrdCopyMr_mem hr with rfl <;> (dsimp only; decide)
  rw [hx] at f13; cases f13
  rw [hhv] at f12; cases f12
  have hbase := b9
  rw [hsk] at f10; cases f10
  have hskip_eq : readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gz_state" "skip" = some 0 := by
    unfold readIntField?; rw [hprF "skip" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdCopyMr_mem hr with rfl <;> (dsimp only; decide))]; exact hsk
  have hcore := gzStateInvBase_of_gz_mut (tP := tP) (gw := gwA) (clearMsg := false) (wantN := want) (past' := past)
      (skip' := 0) (err' := err) (herr_rng' := b2.2) (xHaveN := hv - k) (xPos' := x + k)
    h hlib hinv hfresh (heff.congr_freed fun _ => by simp) rfl
    (fun r hr => by rcases gzrdCopyMr_mem hr with rfl <;> rfl) hdisj
    (by unfold readNatField?; rw [hprF "want" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdCopyMr_mem hr with rfl <;> (dsimp only; decide))]; exact f4)
    (by unfold readIntField?; rw [hprF "past" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdCopyMr_mem hr with rfl <;> (dsimp only; decide))]; exact f7) hskip_eq
    (by unfold readIntField?; rw [hprF "err" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdCopyMr_mem hr with rfl <;> (dsimp only; decide))]; exact f11)
    hhv' hpos'

    (fun _ => by
      obtain ⟨_, _, _, eof, _, _, _, he, _⟩ := hmr rfl
      exact ⟨eof, by unfold readIntField?; rw [hprF "eof" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdCopyMr_mem hr with rfl <;> (dsimp only; decide))]; exact he, Or.inr he⟩)
    ⟨fun r hr => by rcases gzrdCopyMr_mem hr with rfl <;> (dsimp only; decide), b2.1⟩
    b3 b4 (fun sz hs => by rw [f3] at hs; cases hs; exact b5)
    ⟨Int.le_refl _, by omega, by omega, by cases tP <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbase ⊢ <;> omega,
      fun hm => by rw [hmode] at hm; cases hm⟩
    (fun hs0 => by
      rw [f3] at hs0; cases hs0
      exact absurd (hsz0 rfl).2.2.2.1 hv0
      )
    (fun sz hs hpos0 _ => by
      rw [f3] at hs; cases hs
      obtain ⟨-, -, outBid, -, -, outBlk, -, houtw, -, -, -, -, -, -, -, hout_m, -, -, -, -, -, -, -, -, -, -, hrx⟩ := hread ⟨hpos0, rfl⟩
      obtain ⟨hle2, hxn⟩ := hrx rfl
      refine ⟨Or.inl (fun r hr => by rcases gzrdCopyMr_mem hr with rfl <;> (dsimp only; decide)), by omega, ?_⟩
      rcases hxn with hz | ⟨xOff, hxf, hxle, hbytes⟩
      · exact absurd hz hv0
      · refine Or.inr fun ob oblk hob hoblk => ?_
        rw [houtw] at hob; cases hob; rw [hout_m] at hoblk; cases hoblk
        exact ⟨xOff + k, hnext' _ _ hxf, by omega, fun j hj => by
          obtain ⟨u, hu⟩ := hbytes (k + j) (by omega)
          exact ⟨u, by rw [show xOff + k + j = xOff + (k + j) by omega]; exact hu⟩⟩)
    (fun _ _ _ hm => by rw [hmode] at hm; cases hm)
  have hmode' : readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gz_state" "mode" = some 7247 := by
    unfold readIntField?
    rw [hprF "mode" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdCopyMr_mem hr with rfl <;> (dsimp only; decide))]
    exact hmode
  exact ⟨hcore, hmode', hskip_eq⟩

end Zlib.Proof.GzreadRd
