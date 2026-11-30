import Zlib.Proof.Gzread.Avail.OkVal
import Zlib.Proof.Gzread.Avail.InvMut
import Zlib.Proof.Deflate.WinBase

/-! # `gz_avail` success path: the invariant after the `strm` stores, `GzAvailOkInv`
(`Zlib.Proof.GzreadAvailOkInv`), and the `gz_avail` spec with no hypothesis. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzAv_i64_ofNat_toInt {n : Nat} (h : n < 2 ^ 63) : (Int64.ofNat n).toInt = (n : Int) := by
  change (BitVec.ofNat 64 n).toInt = (n : Int)
  rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem gzAv_readField_of_readVal {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {st fld : String}
    {foff : Nat} {fty : CTy} {v : Val}
    (hfl : fieldLayout? tags (.structTy st) fld = some (foff, fty))
    (hr : Sem.readVal tags m b (Int64.ofInt (off.toInt + foff)) fty = some v) :
    readField? tags m (.ptr b off) st fld = some v := by
  simp only [readField?, hfl, bind, Option.bind]; exact hr

/-- A single-range effect preserves every field of a complete schema whose bytes avoid the range. -/
theorem gzAv_readField_pres {tags : TypeEnv} {m m' : Mem} {os os' : OSState} {b : BlockId} {blk : Block}
    {lo hi : Nat} {a f : BlockId → Prop}
    (E : OSLocalEffect m m' os os' [(b, lo, hi)] (fun _ => False) a f) (hb : m.blocks b = some blk)
    (hne : b ≠ os.errnoBlk) (hnf : ¬ f b) (hse : os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk)
    {schema : StructSchema} {st : String} (hty : schema.ty = .structTy st)
    (hcomp : StructSchemaComplete tags schema) (hok : StructLayoutOK tags schema)
    {off : Int64} {base : Nat} (hoff : off.toInt = base) (hsmall : base + schema.size < 2 ^ 62) {fld : String}
    (hdisj : ∀ fd ∈ schema.fields, fd.name = fld → hi ≤ base + fd.off ∨ base + fd.off + fd.sz ≤ lo) :
    readField? tags m' (.ptr b off) st fld = readField? tags m (.ptr b off) st fld := by
  unfold readField?
  cases hfl : fieldLayout? tags (.structTy st) fld with
  | none => rfl
  | some p =>
    obtain ⟨foff, fty⟩ := p
    obtain ⟨fd, hmem, hname, rfl, rfl⟩ := hcomp fld foff fty (by rw [hty]; exact hfl)
    have hsz := (hok.fieldSizesAligns fd hmem).1
    have hlt := (hok.fieldMeta hmem).2.1
    have h0 : (Int64.ofInt (off.toInt + fd.off)).toInt = base + fd.off := by
      rw [hoff]; exact int64_ofInt_toInt (by omega) (by omega)
    have h1 : (Int64.ofInt (off.toInt + fd.off)).toInt.toNat = base + fd.off := by rw [h0]; omega
    simp only [bind, Option.bind]
    refine readVal_eq_of_osLocalEffect_ranges E hb hne hnf hse (by rw [h0]; omega) fun r hr _ => ?_
    simp only [List.mem_singleton] at hr; subst hr; dsimp only
    rw [h1, hsz]; exact hdisj fd hmem hname

theorem gzAvailOkInv_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gz : BlockId} (hp : GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0]) :
    GzAvailOkInv prog gEnv m0 os0 m os gz := by
  intro bid inBid A sz mm r m' os' hv m4 m5 gw2 gw2' extra hcop hin0 hav0 hszA heofA hpo hr hgot hgz2 P hin2 hout2
    hstr2 hobk hw4 hw5 hmutT hz5
  obtain ⟨⟨gw1, bufPtr, len, havePtr, hb, hoff, r1, have', gw1', hargs, hhp, hret1, hr01, hrd, hle', hrdbl, hpor, _, _,
    _, _, _, _, _, _, hflds, hsflds, _, hstepP⟩, hextra, _⟩ := hpo.1
  subst hhp
  simp only [gzAvailLoadArgs, List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨hgz1, rfl, hlenEq, ⟨rfl, rfl⟩⟩ := hargs
  cases hlenEq
  obtain ⟨gw, sz0, hargs0, hstep, hszf, hszpos, hhow⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs0
  subst hargs0
  have hss : sz0 = sz := by rw [hszf] at hszA; cases hszA; rfl
  subst hss
  have hhv : hv = have' := by rw [hgot] at hrd; cases hrd; rfl
  subst hhv
  have hcop0 := hcop
  obtain ⟨hle, base, hba, hmut, hcb⟩ := hcop0
  have hin : gw.in? = some inBid := gzAv_in_of_inv hstep.2.1 hszf hszpos hstep.2.2.1 hin0
  obtain ⟨_, hing, _⟩ := gw_owned_other_ne hstep.2.1.1 (b := inBid) (by simp [hin])
  have hgzb : (m.blocks gw.gzBid).isSome = true := by
    obtain ⟨b0, hb0, _⟩ := hstep.2.1.2.1; simp [hb0]
  have hgzne : gw.gzBid ≠ bid := fun he => by rw [he, m.fresh bid hle] at hgzb; cases hgzb
  have hgzmm : mm.blocks gw.gzBid = m.blocks gw.gzBid :=
    (hmut.2.1 _ (Ne.symm hing)).trans (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hgzne)
  have hbid1' : gw1'.gzBid = gw.gzBid := hstepP.2.2.1.trans hgz1.symm
  have hb2' : gw2'.gzBid = gw.gzBid := P.1.2.2.1.trans hgz2
  obtain ⟨gblk, hgb', _, _⟩ := P.1.2.2.2.2.1.owned_heap gw2'.gzBid (by simp [GzWitness.ownedList])
  have hne' : gw2'.gzBid ≠ os'.errnoBlk := by
    rw [hb2', hstepP.1.2.2.errnoBlkEq]; exact (hstep.2.2.2.1 gw.gzBid (by simp [GzWitness.ownedList])).2
  have hmut2 : MemMutRange m' m5 gw2'.gzBid 136 148 := by rw [hb2']; exact hmutT
  have E : OSLocalEffect m' m5 os' os' [(gw2'.gzBid, 136, 148)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    OSLocalEffect.step_range_mem ((OSLocalEffect.refl m' os').mono (fun _ _ ⟨_, h, _⟩ => by cases h)
      (fun _ ⟨_, h, _⟩ => by cases h) (fun _ h => h) (fun _ h => h)) hmut2 (by simp [hgb']) (.head _)
      (Nat.le_refl _) (Nat.le_refl _)
  have hF : ∀ fld, fld ∈ (["mode", "size", "want", "fd", "direct", "junk", "how", "start",
        "past", "level", "strategy", "reset", "skip", "in", "out", "path"] : List String) →
      readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld := by
    intro fld hf
    have := hflds fld hf; rw [hbid1', ← hgz1] at this; rw [this, readField?_congr_block prog.tags hgzmm]
  have hszm' := readNatField?_of_field_eq (hF "size" (by simp)) hszf
  have hinm' := (hF "in" (by simp)).trans hin0
  have hin2' : gw2'.in? = some inBid :=
    gzAv_in_of_inv P.1.2.2.2.2.1 (by rw [hb2']; exact hszm') hszpos P.1.2.2.2.2.2.1 (by rw [hb2']; exact hinm')
  -- arithmetic
  have hok_g := gzStateLayoutOK_of_init h
  have hsz32 : sz0 < 2 ^ 32 := readNatField?_u32_lt hok_g rfl (by gz_schema_field_tac) rfl hszf
  have hA32 : A < 2 ^ 32 := readNatField?_u32_lt (zStreamLayoutOK_of_init h) rfl (by gz_schema_field_tac) rfl hav0
  have hAsz : A ≤ sz0 := by
    rcases hstep.2.1 with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
      f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hread, _⟩
    rw [hszf] at f3; cases f3
    have hm7 : mode = 7247 := by rw [hstep.2.2.1] at f1; cases f1; rfl
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨nextIn, availIn, _, hai, hcl⟩, _⟩ := hread ⟨hszpos, hm7⟩
    rw [hav0] at hai; cases hai
    rcases hcl with ⟨h0, _⟩ | ⟨o, _, h2, _⟩
    · omega
    · omega
  have hlen := gzAvail_bvsub_toNat hAsz hsz32
  have hle2 : hv.toNat ≤ sz0 - A := by have h2 := hle'; erw [hlen] at h2; exact h2
  have hval := gzAv_bv_add_toNat (A := A) (hv := hv) (by omega)
  have hflZ : ∀ fld fd, zStreamSchema.field? fld = some fd →
      fieldLayout? prog.tags (.structTy "z_stream_s") fld = some (fd.off, fd.ty) := fun fld fd hf => by
    obtain ⟨hmem, hnm⟩ := StructSchema.field?_mem hf
    rw [← hnm]; exact (zStreamLayoutOK_of_init h).fieldLayoutSome _ hmem
  obtain ⟨fdn, hfn⟩ : ∃ fd, zStreamSchema.field? "next_in" = some fd := ⟨_, by gz_schema_field_tac⟩
  obtain ⟨fda, hfa⟩ : ∃ fd, zStreamSchema.field? "avail_in" = some fd := ⟨_, by gz_schema_field_tac⟩
  have hni5 : readField? prog.tags m5 (.ptr gw2'.gzBid 136) "z_stream_s" "next_in" = some (.ptr inBid 0) := by
    rw [hb2']
    exact gzAv_readField_of_readVal (hflZ _ _ hfn) (hz5.readField (v := .ptr inBid 0) hfn (by simp [FieldVals.set]))
  have hai5 : readNatField? prog.tags m5 (.ptr gw2'.gzBid 136) "z_stream_s" "avail_in" = some (A + hv.toNat) := by
    rw [hb2', ← hval]
    exact gzAv_readNat_of_readVal_u32 (hflZ _ _ hfa)
      (hz5.readField (v := .int .u32 (BitVec.ofNat 32 A + hv)) hfa (by simp [FieldVals.set]))
  have hAo : (Int64.ofNat (0 + (BitVec.ofNat IntKind.u32.bits A).toNat)).toInt = (A : Int) := by
    have hbA : (BitVec.ofNat IntKind.u32.bits A).toNat = A := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hA32
    rw [hbA, Nat.zero_add]; exact gzAv_i64_ofNat_toInt (by omega)
  refine GzStateInvBase.of_strmIn (nI := .ptr inBid 0) (aI := A + hv.toNat) hmut2.2.1
    (fun blk hb => let ⟨blk', h1, h2, _⟩ := hmut2.2.2 blk hb; ⟨blk', h1, h2⟩) ?_ ?_ ?_ P.1.2.2.2.2.2.1 hni5 hai5
    ?_ ?_ ?_ ?_ P.1.2.2.2.2.1
  · intro fld hfld
    refine gzAv_readField_pres E hgb' hne' id (fun _ => rfl) rfl (gzStateSchemaComplete_of_init h) hok_g
      (off := 0) (base := 0) rfl (by decide) (fun fd hmem hname => ?_)
    have hall : gzStateSchema.fields.all (fun f => f.name == "strm" || decide (f.off + f.sz ≤ 136)) = true := by decide
    have := List.all_eq_true.mp hall fd hmem
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rcases this with h1 | h1
    · exact absurd (hname.symm.trans h1) hfld
    · exact Or.inr (by omega)
  · intro fld
    refine gzAv_readField_pres E hgb' hne' id (fun _ => rfl) rfl (h.base.prog_tags_eq ▸ gzFileSchemaComplete)
      (h.base.prog_tags_eq ▸ gzFileLayoutOK) (off := 0) (base := 0) rfl (by decide) (fun fd hmem _ => ?_)
    have hall : gzFileSchema.fields.all (fun f => decide (f.off + f.sz ≤ 136)) = true := by decide
    have := of_decide_eq_true (List.all_eq_true.mp hall fd hmem)
    exact Or.inr (by omega)
  · intro fld h1 h2
    refine gzAv_readField_pres E hgb' hne' id (fun _ => rfl) rfl (zStreamSchemaComplete_of_init h)
      (zStreamLayoutOK_of_init h) (off := 136) (base := 136) rfl (by decide) (fun fd hmem hname => ?_)
    have hall : zStreamSchema.fields.all
        (fun f => f.name == "next_in" || f.name == "avail_in" || decide (12 ≤ f.off)) = true := by decide
    have := List.all_eq_true.mp hall fd hmem
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rcases this with (h3 | h3) | h3
    · exact absurd (hname.symm.trans h3) h1
    · exact absurd (hname.symm.trans h3) h2
    · exact Or.inl (by omega)
  · intro hs0
    rw [hb2', hszm'] at hs0; cases hs0; omega
  · intro hh
    rw [hb2'] at hh
    exact absurd rfl (hhow 1 (readIntField?_of_field_eq (hF "how" (by simp)).symm hh))
  · intro eof again he ha hne
    rw [hb2'] at he ha
    obtain ⟨_, _, e3⟩ := hextra _ _ _ _ _ rfl
    have h0 : readIntField? prog.tags mm (.ptr gw.gzBid 0) "gz_state" "eof" = some 0 := by
      rw [readIntField?_congr_block prog.tags hgzmm]; exact heofA
    have := e3 h0 eof he hne
    rw [this] at ha; cases ha; exact Or.inl rfl
  · intro sz' inBid' inBlk hsz' hpos' hin' hinb
    rw [hb2', hszm'] at hsz'; cases hsz'
    rw [hin2'] at hin'; cases hin'
    refine Or.inr ⟨0, rfl, by omega, fun j hj => ?_⟩
    rw [Nat.zero_add]
    by_cases hjA : j < A
    · obtain ⟨blkC, hbC, _, _, _, _, hconc⟩ := hcb
      obtain ⟨blk', hb', hkeep⟩ := (hpor _ _ rfl).2 blkC hbC
      rw [hinb] at hb'; cases hb'
      rw [hkeep j (Or.inl (by rw [hAo]; exact_mod_cast hjA))]
      exact hconc j (Nat.zero_le _) hjA
    · rcases hrdbl with h0 | ⟨b', off', blk, hpb, hbm, _, hbytes⟩
      · have h0' : hv.toNat = 0 := h0
        omega
      · cases hpb
        rw [hinb] at hbm; cases hbm
        have hidx : (Int64.ofNat (0 + (BitVec.ofNat IntKind.u32.bits A).toNat)).toInt.toNat + (j - A) = j := by
          rw [hAo]; omega
        rw [← hidx]; exact hbytes (j - A) (show j - A < hv.toNat by omega)

/-- `gz_avail` against `FrozenGzAvailPostE` (frozen post plus the no-progress `eof` clause), no hypothesis. -/
noncomputable def gzAvailSpecClosed {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) Zlib.Gzread.gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0) :=
  gzAvailSpecD h userExt (fun _ _ _ hp => gzAvailOkRest_of_inv h hp (gzAvailOkInv_of h hp))

/-- `gz_avail` with exactly the type of the `gz_avail` field of `FrozenGzreadSpecs`, no hypothesis. -/
noncomputable def gzAvailSpecClosedF {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) Zlib.Gzread.gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPost prog gEnv m0 os0) :=
  gzAvailSpecOfE (gzAvailSpecClosed h userExt)

end Zlib.Proof
