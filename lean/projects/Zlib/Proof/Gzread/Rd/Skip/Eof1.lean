import Zlib.Proof.Gzread.Rd.Skip.VC6
import Zlib.Proof.Gzread.Look.Post1

/-! # `gz_skip`, `eof` arm: the stores `state->skip = 0; state->past = 1;` keep the loop invariant
(`Zlib.Proof.GzreadRdSkipEof1`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The ranges written by `skip = 0; past = 1;`. -/
abbrev gzrdEofMr (gz : BlockId) : List (BlockId × Nat × Nat) := [(gz, 112, 120), (gz, 92, 96)]

theorem gzrdEofMr_mem {gz : BlockId} {r : BlockId × Nat × Nat} (hr : r ∈ gzrdEofMr gz) :
    r = (gz, 112, 120) ∨ r = (gz, 92, 96) := by
  simpa using hr

theorem gzrd_readField?_gzx_of_osLocalEffect {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {gzBid : BlockId} {blk : Block} {a f : BlockId → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (heff : OSLocalEffect m m' os os' mr (fun _ => False) a f)
    (hb : m.blocks gzBid = some blk) (hne : gzBid ≠ os.errnoBlk) (hnf : ¬ f gzBid)
    (hse : os.strerrorBlk = some gzBid → os'.strerrorBlk = os.strerrorBlk)
    {fld : String} {fd : FieldDesc} (hf : gzFileSchema.field? fld = some fd)
    (hdisj : ∀ r ∈ mr, r.1 = gzBid → r.2.2 ≤ fd.off ∨ fd.off + fd.sz ≤ r.2.1) :
    readField? prog.tags m' (.ptr gzBid 0) "gzFile_s" fld = readField? prog.tags m (.ptr gzBid 0) "gzFile_s" fld := by
  obtain ⟨hmem, hnm⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? prog.tags (.structTy "gzFile_s") fld = some (fd.off, fd.ty) := by
    rw [← hnm]; exact (gzFileLayoutOK_of_init h).fieldLayoutSome fd hmem
  have hsz := ((gzFileLayoutOK_of_init h).fieldSizesAligns fd hmem).1
  have hlt := ((gzFileLayoutOK_of_init h).fieldMeta hmem).2.1
  have hoff : (Int64.ofInt ((0 : Int64).toInt + fd.off)).toInt = fd.off := by
    simp only [Int64.toInt_zero, Int.zero_add]; exact int64_ofInt_toInt (by omega) (by dsimp only [gzFileSchema] at hlt; omega)
  refine readField?_eq_of_osLocalEffect_ranges heff hb hne hnf hse hfl (by omega) fun r hr hrb => ?_
  rw [hoff, Int.toNat_natCast, hsz]; exact hdisj r hr hrb

/-- The stores of the `eof` arm keep the loop invariant (same witness, same `os`). -/
theorem gzrd_skipInv_eofWrites {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {os : OSState} {gw : GzWitness}
    {mA : Mem} {osA : OSState} {gwA : GzWitness} {mC : Mem}
    (hst0 : GzReadStepPre prog gEnv m0 os0 m os gw)
    (I : GzrdSkipInv prog gEnv m0 os0 m os gw mA osA gwA)
    (heff : OSLocalEffect mA mC osA osA (gzrdEofMr gwA.gzBid) (fun _ => False) (fun _ => False) (fun _ => False))
    (hskip' : readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gz_state" "skip" = some 0)
    (hpast' : readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gz_state" "past" = some 1) :
    GzrdSkipInv prog gEnv m0 os0 m os gw mC osA gwA := by
  obtain ⟨S, F, T, B1, B2, SZ⟩ := I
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
      (hd : ∀ r ∈ gzrdEofMr gwA.gzBid, r.2.2 ≤ fd.off ∨ fd.off + fd.sz ≤ r.2.1) =>
    readField?_gz_of_osLocalEffect h heff hgb hgz_ne_err id (fun _ => rfl) hf (fun r hr _ => hd r hr)
  have hprX := fun (fld : String) (fd : FieldDesc) (hf : gzFileSchema.field? fld = some fd)
      (hd : ∀ r ∈ gzrdEofMr gwA.gzBid, r.2.2 ≤ fd.off ∨ fd.off + fd.sz ≤ r.2.1) =>
    gzrd_readField?_gzx_of_osLocalEffect h heff hgb hgz_ne_err id (fun _ => rfl) hf (fun r hr _ => hd r hr)
  have hhave_eq : readNatField? prog.tags mC (.ptr gwA.gzBid 0) "gzFile_s" "have" =
      readNatField? prog.tags mA (.ptr gwA.gzBid 0) "gzFile_s" "have" := by
    unfold readNatField?
    rw [hprX "have" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdEofMr_mem hr with rfl | rfl <;> (dsimp only; decide))]
  have hpos_eq : readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gzFile_s" "pos" =
      readIntField? prog.tags mA (.ptr gwA.gzBid 0) "gzFile_s" "pos" := by
    unfold readIntField?
    rw [hprX "pos" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdEofMr_mem hr with rfl | rfl <;> (dsimp only; decide))]
  have hnext_eq : readField? prog.tags mC (.ptr gwA.gzBid 0) "gzFile_s" "next" =
      readField? prog.tags mA (.ptr gwA.gzBid 0) "gzFile_s" "next" :=
    hprX "next" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdEofMr_mem hr with rfl | rfl <;> (dsimp only; decide))
  have hdisj : ∀ r ∈ gzrdEofMr gwA.gzBid, (r.2.2 ≤ 24 ∨ 44 ≤ r.2.1) ∧ (r.2.2 ≤ 48 ∨ 88 ≤ r.2.1) ∧
      (r.2.2 ≤ 96 ∨ 112 ≤ r.2.1) ∧ (r.2.2 ≤ 136 ∨ 144 ≤ r.2.1) ∧ (r.2.2 ≤ 148 ∨ 248 ≤ r.2.1) := by
    intro r hr; rcases gzrdEofMr_mem hr with rfl | rfl <;> (dsimp only; decide)
  have hcore := gzStateInvBase_of_gz_mut (tP := false) (gw := gwA) (clearMsg := false) (wantN := want) (past' := 1)
      (skip' := 0) (err' := err) (xHaveN := xHave) (xPos' := xPos)
    h hlib hinv hfresh (heff.congr_freed fun _ => by simp) rfl
    (fun r hr => by rcases gzrdEofMr_mem hr with rfl | rfl <;> rfl) hdisj
    (by unfold readNatField?; rw [hprF "want" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdEofMr_mem hr with rfl | rfl <;> (dsimp only; decide))]; exact f4)
    hpast' hskip'
    (by unfold readIntField?; rw [hprF "err" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdEofMr_mem hr with rfl | rfl <;> (dsimp only; decide))]; exact f11)
    (hhave_eq.trans f12) (hpos_eq.trans f13)
    (fun _ => by
      obtain ⟨_, _, _, eof, _, _, _, he, _⟩ := hmr rfl
      exact ⟨eof, by unfold readIntField?; rw [hprF "eof" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdEofMr_mem hr with rfl | rfl <;> (dsimp only; decide))]; exact he, Or.inr he⟩)
    ⟨fun r hr => by rcases gzrdEofMr_mem hr with rfl | rfl <;> (dsimp only; decide), b2.1⟩
    b3 b4 (fun sz hs => by rw [f3] at hs; cases hs; exact b5)
    ⟨Int.le_refl _, by omega, b8, by simpa using b9, fun hm => by rw [hmode] at hm; cases hm⟩
    (fun hs0 => by
      rw [f3] at hs0; cases hs0
      refine ⟨(hsz0 rfl).2.2.2.1, ?_⟩
      unfold readNatField?
      rw [readField?_strm_of_osLocalEffect h heff hgb hgz_ne_err id (fun _ => rfl) (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
        (fun r hr _ => by rcases gzrdEofMr_mem hr with rfl | rfl <;> (dsimp only; decide))]
      exact (hsz0 rfl).2.2.2.2.2.1)
    (fun sz hs hpos0 _ => by
      rw [f3] at hs; cases hs
      obtain ⟨-, -, outBid, -, -, outBlk, -, houtw, -, -, -, -, -, -, -, hout_m, -, -, -, -, -, -, -, -, -, -, hrx⟩ := hread ⟨hpos0, rfl⟩
      obtain ⟨hle2, hxn⟩ := hrx rfl
      refine ⟨Or.inl (fun r hr => by rcases gzrdEofMr_mem hr with rfl | rfl <;> (dsimp only; decide)), hle2, ?_⟩
      rcases hxn with hz | ⟨xOff, hxf, hxle, hbytes⟩
      · exact Or.inl hz
      · refine Or.inr fun ob oblk hob hoblk => ?_
        rw [houtw] at hob; cases hob; rw [hout_m] at hoblk; cases hoblk
        exact ⟨xOff, hnext_eq.trans hxf, hxle, hbytes⟩)
    (fun _ _ _ hm => by rw [hmode] at hm; cases hm) (herr_rng' := b2.2)
  have hmode' : readIntField? prog.tags mC (.ptr gwA.gzBid 0) "gz_state" "mode" = some 7247 := by
    unfold readIntField?
    rw [hprF "mode" _ (by gz_schema_field_tac) (fun r hr => by rcases gzrdEofMr_mem hr with rfl | rfl <;> (dsimp only; decide))]
    exact hmode
  have hsafe' := gzStrmMsgSafe_of_osLocalEffect h heff hgb hgz_ne_err id rfl
    (fun r hr _ => by rcases gzrdEofMr_mem hr with rfl | rfl <;> (dsimp only; omega)) hsafe
  have hfz := frozenGzReadStepPost_of_gzOnly S0 heff
    (fun r hr => by rcases gzrdEofMr_mem hr with rfl | rfl <;> rfl) hcore hmode' hsafe'
  exact ⟨gzrd_stepPre_of_post hfz.1, frozenGzReadStepPost_trans (gzrd_own_isSome hst0) F hfz,
    fun hi => GzStateInvBase.tighten (T hi) hcore hpos_eq hhave_eq, B1, B2,
    gzrd_skipSzOK_step SZ F.1.2.2.1 (Or.inl (by
      unfold readNatField?
      rw [hprF "size" _ (by gz_schema_field_tac)
        (fun r hr => by rcases gzrdEofMr_mem hr with rfl | rfl <;> (dsimp only; decide))]))⟩

end Zlib.Proof.GzreadRd
