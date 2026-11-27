import Zlib.Inftrees
import Zlib.Proof.AutoHelpers
import Zlib.Proof.Math.Inftrees

/-!
# Safety & Bounded-Termination Proofs for `inftrees.c` (`Zlib.Proof.Inftrees`)

Verifies `inflate_fixed` and `inflate_table` from `Zlib/Inftrees.lean` and exports
`frozenInftreesSpecs : FrozenInftreesSpecs prog gEnv m0 os0 userExt`.

Architecture:
1. Section 1 — `inflate_fixed` VCGen proof & `FrozenCallSpec`.
2. Section 2 — Pure mathematical bridges over `Zlib.Proof.Math.Inftrees`.
3. Section 3 — Memory, `LocalEffect`, `ArraySlice`, `code` aggregate copy, and VCGen helpers.
4. Section 4 — `inflate_table` VCGen proof (split cleanly into 5 stages via `vcStmtListGen_append`)
   & `FrozenCallSpec`, assembling `frozenInftreesSpecs`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inftrees Zlib.Proof.Math.Inftrees

/-! ## Section 1 — `inflate_fixed` Proof & `FrozenCallSpec` -/

section InflateFixed

private def inflateFixedAnn : AnnStmt :=
  annotateCStmt {} inftreesTU_fn_inflate_fixed.body

private theorem inflateFixedAnn_erase :
    inflateFixedAnn.erase = inftreesTU_fn_inflate_fixed.body :=
  erase_annotateCStmt {} inftreesTU_fn_inflate_fixed.body

private theorem localEffect_to_framePreserved {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb : BlockId → Prop} {allowed : BlockSet}
    (heff : LocalEffect m m' os os' mr mb (fun _ => False) (fun _ => False))
    (hallow : ∀ b, (TouchesBlock mr b ∨ mb b) → allowed b) :
    FramePreserved m m' allowed := by
  rcases heff with ⟨_, _, hpres, _, _, hall⟩
  refine ⟨fun b hs hna => hpres b hs (fun ht => hna (hallow b (Or.inl ht)))
      (fun hm => hna (hallow b (Or.inr hm))) id,
    fun b blk hn hs _ => ?_⟩
  obtain ⟨_, _, hkind⟩ := hall b blk hn hs
  rcases hkind with hro | ⟨hf, _⟩
  · exact hro
  · exact False.elim hf

private theorem localEffect_preserves_libGlobalsOk {prog : Prog} {gEnv : Env}
    {m0 : Mem} {os0 : OSState} {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb : BlockId → Prop}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (heff : LocalEffect m m' os os' mr mb (fun _ => False) (fun _ => False))
    (hrw : ∀ b, (TouchesBlock mr b ∨ mb b) → ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw) :
    LibGlobalsOk prog gEnv m0 os0 m' os' := by
  rcases hlib with ⟨hall, hnon, hbase⟩
  rcases heff with ⟨_, hos, hpres, hmut, _, _⟩
  subst hos
  obtain ⟨eblk, heblk, hsz, hal, hperm, hkind⟩ := hbase.errnoValid
  refine ⟨hall, hnon, ?_, hbase.errnoBlkEq, ?_,
    fun _ hf => False.elim hf, fun _ _ hf => False.elim hf⟩
  · intro b hm0 hne
    have hmeq : m.blocks b = m0.blocks b := hbase.roGlobals b hm0 hne
    have hms : (m.blocks b).isSome = true := by rw [hmeq]; exact hm0
    have hnot : ¬ (TouchesBlock mr b ∨ mb b) := by
      intro htm
      obtain ⟨blk, hb, hrwb⟩ := hrw b htm
      rcases Option.isSome_iff_exists.mp hm0 with ⟨m0blk, hm0b⟩
      have hro := hnon b m0blk hm0b hne
      rw [hmeq, hm0b] at hb
      cases hb
      rw [hrwb] at hro
      cases hro.1
    have hnot' := not_or.mp hnot
    rw [hpres b hms hnot'.1 hnot'.2 id, hmeq]
  · by_cases htm : TouchesBlock mr os'.errnoBlk ∨ mb os'.errnoBlk
    · obtain ⟨eblk', heblk', hmeta, _⟩ := hmut os'.errnoBlk eblk heblk htm id
      exact ⟨eblk', heblk', hmeta.1.trans hsz, hmeta.2.1.trans hal,
        hmeta.2.2.1.trans hperm, hmeta.2.2.2.1.trans hkind⟩
    · have hnot' := not_or.mp htm
      rw [hpres os'.errnoBlk (by simp [heblk]) hnot'.1 hnot'.2 id]
      exact ⟨eblk, heblk, hsz, hal, hperm, hkind⟩

private theorem ite_eq_match_decide {α : Type} (P : Prop) [Decidable P] (a b : α) :
    (if P then a else b) = (match decide P with | true => a | false => b) := by
  by_cases h : P <;> simp [h]

private theorem inflateState_fieldLayout_mem_schema {fld : String} {foff : Nat} {fty : CTy}
    (hfl : fieldLayout? (progOfTUs Zlib.allFiles).tags (.structTy "inflate_state") fld = some (foff, fty)) :
    ∃ fd ∈ inflateStateSchema.fields, fd.name = fld ∧ fd.off = foff ∧ fd.ty = fty := by
  have hlu_eq : fieldLayout? (progOfTUs Zlib.allFiles).tags (.structTy "inflate_state") fld =
      (inflateStateSchema.fields.map fun fd => (fd.name, fd.off, fd.ty)).lookup fld := by
    rw [fieldLayout_inflate_state_eq]
    simp only [inflateStateSchema, List.map, List.lookup, string_beq_eq_decide, ite_eq_match_decide]
    rfl
  rw [hlu_eq] at hfl
  have go : ∀ (fs : List FieldDesc),
      (fs.map fun fd => (fd.name, fd.off, fd.ty)).lookup fld = some (foff, fty) →
      ∃ fd ∈ fs, fd.name = fld ∧ fd.off = foff ∧ fd.ty = fty := by
    intro fs
    induction fs with
    | nil => intro h; cases h
    | cons hd tl ih =>
      intro h
      simp only [List.map_cons, List.lookup] at h
      by_cases heq : (fld == hd.name) = true
      · simp only [heq, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨hd, List.mem_cons_self .., (eq_of_beq heq).symm, h.1, h.2⟩
      · have hf : (fld == hd.name) = false := Bool.eq_false_iff.mpr heq
        simp only [hf] at h
        obtain ⟨fd, hmem, h1, h2, h3⟩ := ih h
        exact ⟨fd, List.mem_cons_of_mem _ hmem, h1, h2, h3⟩
  exact go inflateStateSchema.fields hfl

private theorem inflateState_other_field_disjoint {fld : String} {foff : Nat} {fty : CTy}
    (hfl : fieldLayout? (progOfTUs Zlib.allFiles).tags (.structTy "inflate_state") fld = some (foff, fty))
    (hnot : fld ∉ (["lencode", "lenbits", "distcode", "distbits"] : List String)) :
    foff + sizeofTy (progOfTUs Zlib.allFiles).tags fty ≤ 120 ∨ 144 ≤ foff := by
  obtain ⟨fd, hfd_mem, hname, hoff, hty⟩ := inflateState_fieldLayout_mem_schema hfl
  subst hname hoff hty
  obtain ⟨hsz, _⟩ := inflateStateLayoutOK.fieldSizesAligns fd hfd_mem
  rw [hsz]
  have hcheck : ∀ f ∈ inflateStateSchema.fields,
      f.name ∉ (["lencode", "lenbits", "distcode", "distbits"] : List String) →
      f.off + f.sz ≤ 120 ∨ 144 ≤ f.off := by decide
  exact hcheck fd hfd_mem hnot

private theorem inflateState_field_le_size {fld : String} {foff : Nat} {fty : CTy}
    (hfl : fieldLayout? (progOfTUs Zlib.allFiles).tags (.structTy "inflate_state") fld = some (foff, fty)) :
    foff + sizeofTy (progOfTUs Zlib.allFiles).tags fty ≤ 8328 := by
  obtain ⟨fd, hfd_mem, _, hoff, hty⟩ := inflateState_fieldLayout_mem_schema hfl
  subst hoff hty
  obtain ⟨hsz, _⟩ := inflateStateLayoutOK.fieldSizesAligns fd hfd_mem
  obtain ⟨_, hle, _, _⟩ := inflateStateLayoutOK.fieldMeta hfd_mem
  rw [hsz]; exact hle

private theorem readField?_eq_of_memMutRange_disjoint {tags : TypeEnv} {m m' : Mem}
    {b : BlockId} {off : Int64} {lo hi : Nat} {st fld : String} {foff : Nat} {fty : CTy} {blk : Block}
    (hmut : MemMutRange m m' b lo hi)
    (hb : m.blocks b = some blk)
    (hfl : fieldLayout? tags (.structTy st) fld = some (foff, fty))
    (h0 : 0 ≤ off.toInt)
    (hsz_in : off.toInt.toNat + foff + sizeofTy tags fty ≤ blk.size)
    (hdisj : hi ≤ off.toInt.toNat + foff ∨ off.toInt.toNat + foff + sizeofTy tags fty ≤ lo) :
    readField? tags m' (.ptr b off) st fld = readField? tags m (.ptr b off) st fld := by
  unfold readField?
  simp only [hfl, bind, Option.bind]
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hlt63 : off.toInt + (foff : Int) < 2 ^ 63 := by omega
  have hoff_eq : (Int64.ofInt (off.toInt + (foff : Int))).toInt = off.toInt + (foff : Int) :=
    int64_ofInt_toInt (by omega) hlt63
  have hp0 : 0 ≤ (Int64.ofInt (off.toInt + (foff : Int))).toInt := by omega
  have hp_nat : (Int64.ofInt (off.toInt + (foff : Int))).toInt.toNat = off.toInt.toNat + foff := by omega
  obtain ⟨blk', hb', hmeta, hbytes⟩ := hmut.2.2 blk hb
  have hrb : ∀ len, len ≤ sizeofTy tags fty →
      m'.readBytes b (Int64.ofInt (off.toInt + (foff : Int))) len =
        m.readBytes b (Int64.ofInt (off.toInt + (foff : Int))) len := by
    intro len hlen
    have hin : Mem.inBounds blk (Int64.ofInt (off.toInt + (foff : Int))) len = true :=
      inBounds_iff.mpr ⟨hp0, by omega⟩
    have hin' : Mem.inBounds blk' (Int64.ofInt (off.toInt + (foff : Int))) len = true := by
      simpa [Mem.inBounds, hmeta.1] using hin
    rw [readBytes_of_bounds hb' hin', readBytes_of_bounds hb hin]
    apply congrArg some
    apply List.map_congr_left
    intro i hi_mem
    have hlt := List.mem_range.mp hi_mem
    exact hbytes ((Int64.ofInt (off.toInt + (foff : Int))).toInt.toNat + i) (by omega)
  have hal_eq : ∀ al, Mem.isAligned blk' (Int64.ofInt (off.toInt + (foff : Int))) al =
      Mem.isAligned blk (Int64.ofInt (off.toInt + (foff : Int))) al := fun al => by
    simp [Mem.isAligned, hmeta.2.2.2.2]
  unfold Sem.readVal
  match hu : fty.unqual with
  | CTy.int k =>
    have hsz : k.bytes ≤ sizeofTy tags fty := by
      rw [← sizeofTy_unqual, hu, sizeofTy_int]; exact Nat.le_refl _
    simp only [CTy.unqual, CTy.intKind?, hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hsz]
  | CTy.ptr _ =>
    have hsz : 8 ≤ sizeofTy tags fty := by
      rw [← sizeofTy_unqual, hu, sizeofTy_ptr]; exact Nat.le_refl _
    simp only [hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hsz]
  | CTy.array _ _ => rfl
  | CTy.enumTy _ isU =>
    let k := if isU then IntKind.u32 else IntKind.i32
    have hsz : k.bytes ≤ sizeofTy tags fty := by
      rw [← sizeofTy_unqual, hu]
      cases isU <;> unfold sizeofTy sizeofAux <;> decide
    simp only [CTy.unqual, CTy.intKind?, hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hsz]
  | CTy.fnPtr _ _ _ =>
    have hsz : 8 ≤ sizeofTy tags fty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    simp only [hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hsz]
  | CTy.vaList =>
    have hsz : 24 ≤ sizeofTy tags fty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    have hsz24 : sizeofTy tags .vaList = 24 := by unfold sizeofTy sizeofAux; rfl
    simp only [hsz24, bind, Option.bind]
    rw [hrb 24 hsz]
  | CTy.void | CTy.const_ _ | CTy.structTy _ | CTy.unionTy _
  | CTy.anonStruct _ | CTy.anonUnion _ | CTy.typedef _ _ => rfl

private theorem inflate_fixed_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      inftreesTU_fn_inflate_fixed inflateFixedAnn
      (InflateFixedPre prog gEnv m0 os0) (FrozenInflateFixedPost prog gEnv m0 os0) := by
  rw [vcFn_void rfl rfl]
  intro m os args _ _ ⟨hlib, statePtr, stBid, stOff, hargs, hsp, htc⟩
  subst hargs hsp
  have hstOK : StructLayoutOK prog.tags inflateStateSchema := inflateStateLayoutOK_of_init h
  have hs0 : StructAt prog.tags m stBid stOff inflateStateSchema true FieldVals.empty :=
    TypedCell.to_structAt_empty hstOK htc
  rcases h.lenfix_prop with ⟨b_lf, blk_lf, hlu_lf, hm0_lf, hperm_lf, _, hsz_lf, _, _, _⟩
  rcases h.distfix_prop with ⟨b_df, blk_df, hlu_df, hm0_df, hperm_df, _, hsz_df, _, _, _⟩
  have hmb_lf : m.blocks b_lf = some blk_lf :=
    BaseInv.global_block_eq_of_m0_size_ne h.base hlib.2.2 hm0_lf (by omega)
  have hmb_df : m.blocks b_df = some blk_df :=
    BaseInv.global_block_eq_of_m0_size_ne h.base hlib.2.2 hm0_df (by omega)
  rcases hs0.cell with ⟨stBlk, hstBlk, hstRW, hstIn, _⟩
  have hstPerm : stBlk.perm = .rw := hstRW rfl
  have hstInB := inBounds_iff.mp hstIn
  have heff0 : LocalEffect m m os os [] (fun b => b = stBid) (fun _ => False) (fun _ => False) :=
    (LocalEffect.refl m os).mono (fun _ _ hx => hx) (fun _ hx => hx) (fun _ hf => False.elim hf) (fun _ hf => hf)
  dsimp only [inftreesTU_fn_inflate_fixed, inflateFixedAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.contains, List.elem, List.any]
  rw [h.prog_fnStatics_inflate_fixed, List.nil_append, h.globalEnv_eq]
  -- 1. `state->lencode = lenfix;`
  vc_step
  vc_step
  unfold vcExprR; simp only [RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [hlu_lf]
  unfold vcReadHeapPlace; simp only [CTy.unqual, CTy.decay]
  vc_arrow_write
  vc_unfold_to_loop
  refine ⟨Or.inr ⟨b_lf, 0, rfl⟩, fun m1 _ hs1 hmut1 => ?_⟩
  have heff1 : LocalEffect m m1 os os [] (fun b => b = stBid) (fun _ => False) (fun _ => False) :=
    heff0.step_memMutRange_gen hmut1 (by simp [hstBlk]) (Or.inl rfl)
  -- 2. `state->lenbits = 9;`
  vc_step
  vc_step
  vc_step
  refine ⟨⟨9, rfl⟩, fun m2 _ hs2 hmut2 => ?_⟩
  have heff2 : LocalEffect m m2 os os [] (fun b => b = stBid) (fun _ => False) (fun _ => False) :=
    heff1.step_memMutRange_gen hmut2 (by rcases hs1.blk_some with ⟨bk, hbk⟩; simp [hbk]) (Or.inl rfl)
  -- 3. `state->distcode = distfix;`
  vc_step
  vc_step
  unfold vcExprR; simp only [RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [hlu_df]
  unfold vcReadHeapPlace; simp only [CTy.unqual, CTy.decay]
  vc_arrow_write
  vc_unfold_to_loop
  refine ⟨Or.inr ⟨b_df, 0, rfl⟩, fun m3 _ hs3 hmut3 => ?_⟩
  have heff3 : LocalEffect m m3 os os [] (fun b => b = stBid) (fun _ => False) (fun _ => False) :=
    heff2.step_memMutRange_gen hmut3 (by rcases hs2.blk_some with ⟨bk, hbk⟩; simp [hbk]) (Or.inl rfl)
  -- 4. `state->distbits = 5;`
  vc_step
  vc_step
  vc_step
  refine ⟨⟨5, rfl⟩, fun m4 _ hs4 hmut4 => ?_⟩
  have heff4 : LocalEffect m m4 os os [] (fun b => b = stBid) (fun _ => False) (fun _ => False) :=
    heff3.step_memMutRange_gen hmut4 (by rcases hs3.blk_some with ⟨bk, hbk⟩; simp [hbk]) (Or.inl rfl)
  dsimp only at hmut2 hmut4
  have hmut_all : MemMutRange m m4 stBid (stOff.toInt.toNat + 120) (stOff.toInt.toNat + 144) :=
    (((hmut1.widen (by omega) (by omega)).trans (hmut2.widen (by omega) (by omega))).trans
      (hmut3.widen (by omega) (by omega))).trans (hmut4.widen (by omega) (by omega))
  have hne_lf : b_lf ≠ stBid := by
    intro heq; subst heq; rw [hmb_lf] at hstBlk; cases hstBlk; rw [hstPerm] at hperm_lf; cases hperm_lf
  have hne_df : b_df ≠ stBid := by
    intro heq; subst heq; rw [hmb_df] at hstBlk; cases hstBlk; rw [hstPerm] at hperm_df; cases hperm_df
  have hm4_lf : m4.blocks b_lf = some blk_lf := (hmut_all.2.1 b_lf hne_lf).trans hmb_lf
  have hm4_df : m4.blocks b_df = some blk_df := (hmut_all.2.1 b_df hne_df).trans hmb_df
  have hlib4 : LibGlobalsOk prog gEnv m0 os0 m4 os :=
    localEffect_preserves_libGlobalsOk hlib heff4 fun b htm => by
      rcases htm with ht | rfl
      · exact False.elim (touchesBlock_nil b ht)
      · exact ⟨stBlk, hstBlk, hstPerm⟩
  have hfp4 : FramePreserved m m4 (fun b => b = stBid) :=
    localEffect_to_framePreserved heff4 fun b htm => by
      rcases htm with ht | hmb
      · exact False.elim (touchesBlock_nil b ht)
      · exact hmb
  have hsp4 : StackPostPreserved m m4 (fun b => b = stBid) :=
    LocalEffect.to_stackPostPreserved heff4 fun b htm => by
      rcases htm with ht | hmb
      · exact False.elim (touchesBlock_nil b ht)
      · exact hmb
  have hrd_lencode : readField? prog.tags m4 (.ptr stBid stOff) "inflate_state" "lencode" =
      some (.ptr b_lf 0) := by
    unfold readField?
    rw [h.prog_tags_eq, fieldLayout_inflate_state_lencode, ← h.prog_tags_eq]
    simpa using hs4.readField (fld := "lencode") (fd := ⟨"lencode", 120, .ptr codeConstTy, 8, 8⟩)
      rfl (by simp [FieldVals.set])
  have hrd_distcode : readField? prog.tags m4 (.ptr stBid stOff) "inflate_state" "distcode" =
      some (.ptr b_df 0) := by
    unfold readField?
    rw [h.prog_tags_eq, fieldLayout_inflate_state_distcode, ← h.prog_tags_eq]
    simpa using hs4.readField (fld := "distcode") (fd := ⟨"distcode", 128, .ptr codeConstTy, 8, 8⟩)
      rfl (by simp [FieldVals.set])
  have hrd_lenbits : readNatField? prog.tags m4 (.ptr stBid stOff) "inflate_state" "lenbits" = some 9 := by
    unfold readNatField? readField?
    rw [h.prog_tags_eq, fieldLayout_inflate_state_lenbits, ← h.prog_tags_eq]
    have hval := hs4.readField (fld := "lenbits") (fd := ⟨"lenbits", 136, .int .u32, 4, 4⟩)
      (v := .int .u32 9) rfl (by simp [FieldVals.set]; decide)
    change Option.bind (Sem.readVal prog.tags m4 stBid (Int64.ofInt (stOff.toInt + (136 : Nat))) (.int .u32)) _ = some 9
    rw [hval]; rfl
  have hrd_distbits : readNatField? prog.tags m4 (.ptr stBid stOff) "inflate_state" "distbits" = some 5 := by
    unfold readNatField? readField?
    rw [h.prog_tags_eq, fieldLayout_inflate_state_distbits, ← h.prog_tags_eq]
    have hval := hs4.readField (fld := "distbits") (fd := ⟨"distbits", 140, .int .u32, 4, 4⟩)
      (v := .int .u32 5) rfl (by simp [FieldVals.set]; decide)
    change Option.bind (Sem.readVal prog.tags m4 stBid (Int64.ofInt (stOff.toInt + (140 : Nat))) (.int .u32)) _ = some 5
    rw [hval]; rfl
  have hother : ∀ fld, fld ∉ (["lencode", "lenbits", "distcode", "distbits"] : List String) →
      readField? prog.tags m4 (.ptr stBid stOff) "inflate_state" fld =
        readField? prog.tags m (.ptr stBid stOff) "inflate_state" fld := by
    intro fld hnot
    cases hfl : fieldLayout? prog.tags (.structTy "inflate_state") fld with
    | none => unfold readField?; simp [hfl]
    | some p =>
      rcases p with ⟨foff, fty⟩
      have hfl0 : fieldLayout? (progOfTUs Zlib.allFiles).tags (.structTy "inflate_state") fld = some (foff, fty) :=
        h.prog_tags_eq ▸ hfl
      have hdisj0 := inflateState_other_field_disjoint hfl0 hnot
      have hfl_le := inflateState_field_le_size hfl0
      have hsz_in : stOff.toInt.toNat + foff + sizeofTy prog.tags fty ≤ stBlk.size := by
        rw [h.prog_tags_eq]; dsimp only [inflateStateSchema] at hstInB; omega
      have hdisj : stOff.toInt.toNat + 144 ≤ stOff.toInt.toNat + foff ∨
          stOff.toInt.toNat + foff + sizeofTy prog.tags fty ≤ stOff.toInt.toNat + 120 := by
        rw [h.prog_tags_eq]; omega
      exact readField?_eq_of_memMutRange_disjoint hmut_all hstBlk hfl hstInB.1 hsz_in hdisj
  refine ⟨⟨rfl, rfl, hlib4, .ptr stBid stOff, stBid, stOff, rfl, rfl,
    hfp4, hsp4, hother,
    ⟨b_lf, codeConstTy.array (some 512), blk_lf, hlu_lf, hm4_lf, hrd_lencode⟩,
    ⟨b_df, codeConstTy.array (some 32), blk_df, hlu_df, hm4_df, hrd_distcode⟩,
    hrd_lenbits, hrd_distbits⟩,
    .ptr stBid stOff, stBid, stOff, rfl, rfl, heff4⟩

private noncomputable def inflateFixedSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inftreesTU_fn_inflate_fixed
      (InflateFixedPre prog gEnv m0 os0) (FrozenInflateFixedPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    inftreesTU_fn_inflate_fixed inflateFixedAnn
    (InflateFixedPre prog gEnv m0 os0) (FrozenInflateFixedPost prog gEnv m0 os0)
    h.prog_fns_inflate_fixed inflateFixedAnn_erase
    (fun p hp => by simp [inftreesTU_fn_inflate_fixed] at hp; subst hp; rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1.1⟩)
    (by
      intro m_in m1 m2 os_in os' args rv hle hblks
      rintro ⟨⟨hret, hos, hlib, sp, sb, so, hargs, hsp, hfp, hspost, hoth, hlf, hdf, hlb, hdb⟩,
        sp2, sb2, so2, hargs2, hsp2, heff⟩
      subst hret hos hargs hsp
      have hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os' := by
        rcases hlib with ⟨hall, hnon, hbase⟩
        obtain ⟨eb, heb, hrest⟩ := hbase.errnoValid
        exact ⟨hall, hnon, fun b hm0 hne => (hblks b).trans (hbase.roGlobals b hm0 hne),
          hbase.errnoBlkEq, ⟨eb, (hblks _).trans heb, hrest⟩,
          fun _ hf => False.elim hf, fun _ _ hf => False.elim hf⟩
      refine ⟨⟨rfl, rfl, hlib2, .ptr sb so, sb, so, rfl, rfl,
        ⟨fun b hs hna => (hblks b).trans (hfp.1 b hs hna),
         fun b blk hn hs hna => hfp.2 b blk hn ((hblks b).symm.trans hs) hna⟩,
        ⟨Nat.le_trans hspost.1 hle, fun b blk hb hk =>
          ⟨fun hnm => (hblks b).trans ((hspost.2 b blk hb hk).1 hnm),
           let ⟨blk', hb', hk'⟩ := (hspost.2 b blk hb hk).2; ⟨blk', (hblks b).trans hb', hk'⟩⟩⟩,
        fun fld hnot => (readField?_congr_block prog.tags (hblks sb)).trans (hoth fld hnot),
        let ⟨lfb, lfty, lblk, h1, h2, h3⟩ := hlf
        ⟨lfb, lfty, lblk, h1, (hblks lfb).trans h2, (readField?_congr_block prog.tags (hblks sb)).trans h3⟩,
        let ⟨dfb, dfty, dblk, h1, h2, h3⟩ := hdf
        ⟨dfb, dfty, dblk, h1, (hblks dfb).trans h2, (readField?_congr_block prog.tags (hblks sb)).trans h3⟩,
        (readNatField?_congr_block prog.tags (hblks sb)).trans hlb,
        (readNatField?_congr_block prog.tags (hblks sb)).trans hdb⟩,
        sp2, sb2, so2, hargs2, hsp2, heff.post_ext hle hblks⟩)
    (fun hslot ⟨hlib, sp, sb, so, hargs, hsp, htc⟩ =>
      ⟨hslot.libGlobalsOk hlib, sp, sb, so, hargs, hsp, hslot.typedCell htc⟩)
    (fun hslot ⟨_, _, sb0, _, hargs0, hsp0, htc0⟩ ⟨_, _, sb, _, hargs, hsp, heff⟩ => by
      rw [hargs0] at hargs; cases hargs; rw [hsp0] at hsp; cases hsp
      rcases htc0 with ⟨sb', so', blk0, hpt, hb0, _⟩
      rw [hsp0] at hpt; injection hpt with hsb' hso'; subst hsb' hso'
      exact heff.post_stack fun b hb =>
        ⟨touchesBlock_nil b, fun heq => hslot.not_mem_of_some hb0 (heq ▸ hb), id⟩)
    (by
      intro m_clean m m_after os os' args rv bs hslot
      rintro ⟨hlib_c, sp0, sb0, so0, hargs0, hsp0, htc0⟩
        ⟨⟨hret, hos, hlib_a, _, sb, so, hargs, hsp, _, _, hoth, hlf, hdf, hlb, hdb⟩,
         _, sb2, so2, hargs2, hsp2, heff⟩
      rw [hargs0] at hargs hargs2; cases hargs; cases hargs2
      rw [hsp0] at hsp hsp2; cases hsp; cases hsp2
      subst hret hos hsp0 hargs0
      rcases htc0 with ⟨sb', so', blk0, hpt, hb0, _⟩
      injection hpt with hsb' hso'; subst hsb' hso'
      have hnot_sb := hslot.not_mem_of_some hb0
      have heff_d := heff.post_drop hslot (fun _ _ => id)
      have hlib_d := hslot.drop_libGlobalsOk hlib_c hlib_a
      have hfp_d : FramePreserved m_clean (dropBlks m_after bs) (fun b => b = sb0) :=
        localEffect_to_framePreserved heff_d fun b htm => by
          rcases htm with ht | hmb
          · exact False.elim (touchesBlock_nil b ht)
          · exact hmb
      have hsp_d : StackPostPreserved m_clean (dropBlks m_after bs) (fun b => b = sb0) :=
        LocalEffect.to_stackPostPreserved heff_d fun b htm => by
          rcases htm with ht | hmb
          · exact False.elim (touchesBlock_nil b ht)
          · exact hmb
      rcases hlf with ⟨lfb, lfty, lblk, hlu_lf, hb_lf, hrd_lf⟩
      rcases hdf with ⟨dfb, dfty, dblk, hlu_df, hb_df, hrd_df⟩
      have hnot_lf : lfb ∉ bs := by
        rcases h.lenfix_prop with ⟨b', bk', hlu', hm0', _, _, hsz', _⟩
        rw [hlu_lf] at hlu'; cases hlu'
        exact hslot.not_mem_of_some (BaseInv.global_block_eq_of_m0_size_ne h.base hlib_c.2.2 hm0' (by omega))
      have hnot_df : dfb ∉ bs := by
        rcases h.distfix_prop with ⟨b', bk', hlu', hm0', _, _, hsz', _⟩
        rw [hlu_df] at hlu'; cases hlu'
        exact hslot.not_mem_of_some (BaseInv.global_block_eq_of_m0_size_ne h.base hlib_c.2.2 hm0' (by omega))
      refine ⟨⟨rfl, rfl, hlib_d, .ptr sb0 so0, sb0, so0, rfl, rfl,
        hfp_d, hsp_d,
        fun fld hnot => by
          rw [readField?_congr_block prog.tags (dropBlks_blocks_not_mem _ _ hnot_sb), hoth fld hnot,
              readField?_congr_block prog.tags (hslot.agree sb0 hnot_sb)],
        ⟨lfb, lfty, lblk, hlu_lf, by rw [dropBlks_blocks_not_mem _ _ hnot_lf]; exact hb_lf,
          by rw [readField?_congr_block prog.tags (dropBlks_blocks_not_mem _ _ hnot_sb)]; exact hrd_lf⟩,
        ⟨dfb, dfty, dblk, hlu_df, by rw [dropBlks_blocks_not_mem _ _ hnot_df]; exact hb_df,
          by rw [readField?_congr_block prog.tags (dropBlks_blocks_not_mem _ _ hnot_sb)]; exact hrd_df⟩,
        by rw [readNatField?_congr_block prog.tags (dropBlks_blocks_not_mem _ _ hnot_sb)]; exact hlb,
        by rw [readNatField?_congr_block prog.tags (dropBlks_blocks_not_mem _ _ hnot_sb)]; exact hdb⟩,
        .ptr sb0 so0, sb0, so0, rfl, rfl, heff_d⟩)
    (inflate_fixed_vcFn h userExt)

end InflateFixed

/-! ## Section 2 — Pure Mathematical Bridges for `inflate_table` -/

section MathBridges

private theorem codeSlotEntryValid_mono_count {isRoot isDist : Bool} {c1 c2 root op bits val : Nat}
    (hle : c1 ≤ c2) (h : CodeSlotEntryValid isRoot isDist c1 root op bits val) :
    CodeSlotEntryValid isRoot isDist c2 root op bits val := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, ?_⟩
  by_cases h16 : op &&& 16 ≠ 0
  · simp only [h16, ne_eq, not_false_eq_true, ↓reduceIte] at h4 ⊢; exact h4
  · simp only [h16, ne_eq, ↓reduceIte] at h4 ⊢
    by_cases hsub : op &&& 64 = 0 ∧ op ≠ 0
    · simp only [hsub] at h4 ⊢
      rcases h4 with ⟨a1, a2, a3, a4, a5, a6⟩
      exact ⟨a1, a2, a3, a4, a5, Nat.le_trans a6 hle⟩
    · simp only [hsub, ↓reduceIte] at h4 ⊢; exact h4

private theorem lbase_lext_entry_valid :
    ∀ i : Fin 29,
      let op := (BitVec.ofInt 8 (BitVec.ofInt 16 inflateTableLextVals[i.val]!).toNat).toNat
      let val := (BitVec.ofInt 16 inflateTableLbaseVals[i.val]!).toNat
      op &&& 16 ≠ 0 ∧ (op &&& 15) ≤ 5 ∧ op &&& 64 = 0 ∧
      3 ≤ val ∧ val + ((1 <<< (op &&& 15)) - 1) ≤ 258 := by
  decide

private theorem dbase_dext_entry_valid :
    ∀ i : Fin 32,
      let op := (BitVec.ofInt 8 (BitVec.ofInt 16 inflateTableDextVals[i.val]!).toNat).toNat
      let val := (BitVec.ofInt 16 inflateTableDbaseVals[i.val]!).toNat
      (op &&& 16 ≠ 0 ∧ (op &&& 15) ≤ 13 ∧ op &&& 64 = 0 ∧
        1 ≤ val ∧ val + ((1 <<< (op &&& 15)) - 1) ≤ 32768) ∨
      (op &&& 16 = 0 ∧ op &&& 64 ≠ 0) := by
  decide

private theorem Tc_zero_of_all_cnt_zero {f : Nat → Nat} {n : Nat} :
    ∀ l, (∀ j, 1 ≤ j → j ≤ l → cnt f n j = 0) → Tc f n l = 0
  | 0, _ => rfl
  | l + 1, h => by
    show Tc f n l + cnt f n (l + 1) = 0
    rw [Tc_zero_of_all_cnt_zero l (fun j h1 h2 => h j h1 (by omega)), h (l + 1) (by omega) (Nat.le_refl _)]

private theorem Tc_eq_of_cnt_zero_above {f : Nat → Nat} {n : Nat} {a b : Nat} (hab : a ≤ b)
    (hz : ∀ l, a < l → l ≤ b → cnt f n l = 0) :
    Tc f n b = Tc f n a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have e : a + (d + 1) = (a + d) + 1 := by omega
    rw [e]
    show Tc f n (a + d) + cnt f n (a + d + 1) = Tc f n a
    rw [ih (by omega) (fun l h1 h2 => hz l h1 (by omega)), hz (a + d + 1) (by omega) (by omega), Nat.add_zero]

private theorem mxl_eq_of_count {f : Nat → Nat} {n mx : Nat}
    (h1 : 1 ≤ mx) (h2 : mx ≤ MAXBITS) (hpos : 0 < cnt f n mx)
    (hz : ∀ l, mx < l → l ≤ MAXBITS → cnt f n l = 0) :
    0 < Tc f n MAXBITS ∧ Tc f n mx = Tc f n MAXBITS ∧ mxl f n = mx := by
  have hTeq : Tc f n MAXBITS = Tc f n mx := Tc_eq_of_cnt_zero_above h2 hz
  have hTsucc := Tc_succ' (f := f) (n := n) h1
  have hTpos : 0 < Tc f n MAXBITS := by omega
  have hlast : Tc f n MAXBITS - 1 < Tc f n MAXBITS := by omega
  have hmxl : mxl f n = mx := by
    unfold mxl
    exact (lenAt_eq_iff (f := f) (n := n) h1 h2 hlast).mpr ⟨by omega, by omega⟩
  exact ⟨hTpos, hTeq.symm, hmxl⟩

private theorem mnl_eq_of_count {f : Nat → Nat} {n mn : Nat}
    (h1 : 1 ≤ mn) (h2 : mn ≤ MAXBITS) (hpos : 0 < cnt f n mn)
    (hz : ∀ l, 1 ≤ l → l < mn → cnt f n l = 0) :
    0 < Tc f n MAXBITS ∧ Tc f n (mn - 1) = 0 ∧ mnl f n = mn := by
  have hTz : Tc f n (mn - 1) = 0 := Tc_zero_of_all_cnt_zero (mn - 1) (fun j h1' h2' => hz j h1' (by omega))
  have hTsucc := Tc_succ' (f := f) (n := n) h1
  have hTmn : 0 < Tc f n mn := by omega
  have hTpos : 0 < Tc f n MAXBITS := Nat.lt_of_lt_of_le hTmn (Tc_mono h2)
  have hmnl : mnl f n = mn := by
    unfold mnl
    exact (lenAt_eq_iff (f := f) (n := n) h1 h2 hTpos).mpr ⟨by omega, by omega⟩
  exact ⟨hTpos, hTz, hmnl⟩

private theorem cnt_zero_of_all_le {f : Nat → Nat} {n B l : Nat}
    (hbound : ∀ i < n, f i ≤ B) (hl : B < l) : cnt f n l = 0 := by
  unfold cnt fl
  suffices h : (List.range n).filter (fun s => f s == l) = [] by rw [h]; rfl
  rw [List.filter_eq_nil_iff]
  intro s hs
  have hlt := List.mem_range.mp hs
  have hle := hbound s hlt
  simp only [beq_iff_eq]; omega

private theorem single_code_of_incomplete {f : Nat → Nat} {n : Nat}
    (hfit : Fits f n) (hnot : ¬ Complete f n)
    (hpos : 0 < Tc f n MAXBITS) (hmx : mxl f n = 1) :
    Tc f n MAXBITS = 1 ∧ cnt f n 1 = 1 ∧ mnl f n = 1 ∧ lenAt f n 0 = 1 ∧ val f n 0 = 0 := by
  have hmnB := mnl_bounds (f := f) (n := n) hpos
  have hmn_le : mnl f n ≤ mxl f n := mnl_le_lenAt (show Tc f n MAXBITS - 1 < Tc f n MAXBITS by omega)
  have hmn1 : mnl f n = 1 := by omega
  have hlast_le : Tc f n MAXBITS - 1 < Tc f n 1 :=
    (lenAt_le_iff (f := f) (n := n) (l := 1) (by unfold MAXBITS; omega) (by omega)).mp (by change mxl f n ≤ 1; omega)
  have hTc_le : Tc f n 1 ≤ Tc f n MAXBITS := Tc_mono (by unfold MAXBITS; omega)
  have hTc1 : Tc f n 1 = Tc f n MAXBITS := by omega
  have hgap := Kc_gap (f := f) (n := n) 1 (MAXBITS - 1) (by rw [show 1 + (MAXBITS - 1) = MAXBITS by unfold MAXBITS; omega]; exact hTc1.symm)
  rw [show 1 + (MAXBITS - 1) = MAXBITS by unfold MAXBITS; omega] at hgap
  have hK1 : Kc f n 1 = cnt f n 1 := by simp [Kc]
  have hT1 : Tc f n 1 = cnt f n 1 := by simp [Tc]
  have hKmax : Kc f n MAXBITS ≤ 2 ^ MAXBITS := hfit MAXBITS (by unfold MAXBITS; omega) (Nat.le_refl _)
  have hKne : Kc f n MAXBITS ≠ 2 ^ MAXBITS := hnot
  rw [hgap, hK1] at hKmax hKne
  have hpow : 2 ^ MAXBITS = 2 ^ (MAXBITS - 1) * 2 := by unfold MAXBITS; decide
  have hpow_pos : 0 < 2 ^ (MAXBITS - 1) := Nat.two_pow_pos _
  have hcnt1 : cnt f n 1 = 1 := by
    rw [hpow] at hKmax hKne
    have hlt2 : cnt f n 1 < 2 := by
      apply Classical.byContradiction; intro hge
      have : 2 ^ (MAXBITS - 1) * 2 ≤ 2 ^ (MAXBITS - 1) * cnt f n 1 := Nat.mul_le_mul_left _ (by omega)
      omega
    omega
  exact ⟨by omega, hcnt1, hmn1, hmn1, val_zero hpos⟩

private theorem mnl_le_four_of_complete_codes {f : Nat → Nat} {n : Nat}
    (hcomp : Complete f n) (hpos : 0 < Tc f n MAXBITS) (hn : n ≤ 19) : mnl f n ≤ 4 := by
  obtain ⟨hpow, htle⟩ := pow_mnl_le_of_complete hcomp hpos
  apply Classical.byContradiction
  intro hge
  have : 2 ^ 5 ≤ 2 ^ mnl f n := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem clampRoot_le_root0_of_type {f : Nat → Nat} {n tc root0 : Nat}
    (htc : tc ≤ 2)
    (hn0 : tc = 0 → n ≤ 19) (hn1 : tc = 1 → n ≤ 286) (hn2 : tc = 2 → n ≤ 32)
    (hr0 : tc = 0 → 4 ≤ root0) (hr1 : tc = 1 → 8 ≤ root0) (hr2 : tc = 2 → 5 ≤ root0)
    (h1r : 1 ≤ root0) (hpos : 0 < Tc f n MAXBITS)
    (hcase : Complete f n ∨ (tc ≠ 0 ∧ mxl f n = 1)) :
    clampRoot root0 (mnl f n) (mxl f n) ≤ root0 := by
  apply clampRoot_le_of_min (Nat.le_refl root0)
  rcases hcase with hcomp | ⟨_, hmx1⟩
  · rcases (by omega : tc = 0 ∨ tc = 1 ∨ tc = 2) with rfl | rfl | rfl
    · exact Nat.le_trans (mnl_le_four_of_complete_codes hcomp hpos (hn0 rfl)) (hr0 rfl)
    · exact Nat.le_trans (mnl_le_eight_of_complete_lens hcomp hpos (by have := hn1 rfl; omega)) (hr1 rfl)
    · exact Nat.le_trans (mnl_le_five_of_complete_dists hcomp hpos (hn2 rfl)) (hr2 rfl)
  · have hmn_le : mnl f n ≤ mxl f n := mnl_le_lenAt (show Tc f n MAXBITS - 1 < Tc f n MAXBITS by omega)
    omega

private theorem wsAux_getElem_eq_fl {f : Nat → Nat} {n : Nat} :
    ∀ L l j (h1 : 1 ≤ l) (h2 : l ≤ L) (hj : j < cnt f n l),
      (wsAux f n L)[Tc f n (l - 1) + j]'(by
        rw [wsAux_length]
        have ha := Tc_succ' (f := f) (n := n) h1
        have hb := Tc_mono (f := f) (n := n) h2
        omega) = (fl f l n)[j]'hj
  | 0, _, _, h1, h2, _ => by omega
  | L + 1, l, j, h1, h2, hj => by
    by_cases hlt : l ≤ L
    · have hlen := wsAux_length (f := f) (n := n) L
      have hts := Tc_succ' (f := f) (n := n) h1
      have htm := Tc_mono (f := f) (n := n) hlt
      have hidx : Tc f n (l - 1) + j < (wsAux f n L).length := by omega
      simp only [wsAux, List.getElem_append_left hidx]
      exact wsAux_getElem_eq_fl L l j h1 hlt hj
    · have heq : l = L + 1 := by omega
      subst heq
      have hlen := wsAux_length (f := f) (n := n) L
      have hge : (wsAux f n L).length ≤ Tc f n L + j := by omega
      simp only [wsAux, Nat.add_sub_cancel, List.getElem_append_right hge, hlen, Nat.add_sub_cancel_left]
      rfl

private theorem work_eq_wsAux_of_buckets {f : Nat → Nat} {n : Nat} {w : Nat → Nat}
    (hb : ∀ l, 1 ≤ l → l ≤ MAXBITS → ∀ j (hj : j < cnt f n l),
      w (Tc f n (l - 1) + j) = (fl f l n)[j]'hj) :
    ∀ i < Tc f n MAXBITS,
      w i = (wsAux f n MAXBITS).getD i 0 ∧ w i < n ∧ f (w i) = lenAt f n i := by
  intro i hi
  obtain ⟨hl1, hl2⟩ := lenAt_bounds (f := f) (n := n) hi
  have hblk := (lenAt_eq_iff (f := f) (n := n) hl1 hl2 hi).mp rfl
  have hts := Tc_succ' (f := f) (n := n) hl1
  let l := lenAt f n i
  let j := i - Tc f n (l - 1)
  have hj : j < cnt f n l := by dsimp only [l, j]; omega
  have hi_eq : Tc f n (l - 1) + j = i := by dsimp only [l, j]; omega
  have hlen := wsAux_length (f := f) (n := n) MAXBITS
  have hws := wsAux_getElem_eq_fl (f := f) (n := n) MAXBITS l j hl1 hl2 hj
  have hwi : w i = (fl f l n)[j]'hj := by rw [← hi_eq]; exact hb l hl1 hl2 j hj
  have hgetD : (wsAux f n MAXBITS).getD i 0 = (wsAux f n MAXBITS)[i]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hweq : w i = (wsAux f n MAXBITS).getD i 0 := by
    rw [hgetD, hwi, ← hws]
    congr 1
  have hmem : (fl f l n)[j]'hj ∈ fl f l n := List.getElem_mem hj
  obtain ⟨hwn, hfw⟩ := mem_fl.mp hmem
  exact ⟨hweq, hwi ▸ hwn, hwi ▸ hfw⟩

/-- Canonical scaled Kraft cursor `K_sym ∈ [0, 2^15]`. -/
private def canK (f : Nat → Nat) (n i : Nat) : Nat :=
  if i < Tc f n MAXBITS then val f n i * 2 ^ (MAXBITS - lenAt f n i) else 2 ^ MAXBITS

private theorem canK_zero {f : Nat → Nat} {n : Nat} (hpos : 0 < Tc f n MAXBITS) :
    canK f n 0 = 0 := by
  unfold canK
  simp [hpos, val_zero hpos]

private theorem canK_lt_eq {f : Nat → Nat} {n i : Nat} (hi : i < Tc f n MAXBITS) :
    canK f n i = val f n i * 2 ^ (MAXBITS - lenAt f n i) := by
  unfold canK; simp [hi]

private theorem canK_end {f : Nat → Nat} {n : Nat} :
    canK f n (Tc f n MAXBITS) = 2 ^ MAXBITS := by
  unfold canK; simp

private theorem canK_succ {f : Nat → Nat} {n i : Nat}
    (hcomp : Complete f n) (hi : i < Tc f n MAXBITS) :
    canK f n (i + 1) = canK f n i + 2 ^ (MAXBITS - lenAt f n i) := by
  rw [canK_lt_eq hi]
  by_cases hi1 : i + 1 < Tc f n MAXBITS
  · rw [canK_lt_eq hi1, val_succ hi1]
    have hmono := lenAt_mono (f := f) (n := n) (show i ≤ i + 1 by omega) hi1
    have hb := lenAt_bounds (f := f) (n := n) hi1
    rw [Nat.mul_assoc, ← Nat.pow_add,
      show lenAt f n (i + 1) - lenAt f n i + (MAXBITS - lenAt f n (i + 1)) = MAXBITS - lenAt f n i by omega,
      Nat.add_mul, Nat.one_mul]
  · have hT : Tc f n MAXBITS = i + 1 := by omega
    rw [← hT, canK_end]
    have hlast := val_last_of_Complete hcomp hT
    have hb := lenAt_bounds (f := f) (n := n) hi
    have hpow : 2 ^ MAXBITS = 2 ^ lenAt f n i * 2 ^ (MAXBITS - lenAt f n i) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, ← hlast, Nat.add_mul, Nat.one_mul]

private theorem canK_div_root {f : Nat → Nat} {n R i : Nat}
    (hi : i < Tc f n MAXBITS) (hR : R ≤ lenAt f n i) :
    canK f n i / 2 ^ (MAXBITS - R) = pre f n R i := by
  rw [canK_lt_eq hi]
  have hb := lenAt_bounds (f := f) (n := n) hi
  have hpow : 2 ^ (MAXBITS - R) = 2 ^ (lenAt f n i - R) * 2 ^ (MAXBITS - lenAt f n i) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hpow, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
  rfl

private theorem pre_le_succ {f : Nat → Nat} {n R i : Nat}
    (hi : i + 1 < Tc f n MAXBITS) (hR : R ≤ lenAt f n i) :
    pre f n R i ≤ pre f n R (i + 1) := by
  have hi0 : i < Tc f n MAXBITS := by omega
  have hmono := lenAt_mono (f := f) (n := n) (show i ≤ i + 1 by omega) hi
  have hR1 : R ≤ lenAt f n (i + 1) := by omega
  have hb1 := lenAt_bounds (f := f) (n := n) hi
  have hK1 : canK f n i ≤ canK f n (i + 1) := by
    rw [canK_lt_eq hi0, canK_lt_eq hi, val_succ hi, Nat.mul_assoc, ← Nat.pow_add,
      show lenAt f n (i + 1) - lenAt f n i + (MAXBITS - lenAt f n (i + 1)) = MAXBITS - lenAt f n i by omega,
      Nat.add_mul, Nat.one_mul]
    exact Nat.le_add_right _ _
  rw [← canK_div_root hi0 hR, ← canK_div_root hi hR1]
  exact Nat.div_le_div_right hK1

private theorem subtable_start_next_same_group {f : Nat → Nat} {n R j0 : Nat}
    (hcomp : Complete f n) (hj0 : j0 < Tc f n MAXBITS)
    (hR : R < lenAt f n j0) (halign : val f n j0 % 2 ^ (lenAt f n j0 - R) = 0) :
    j0 + 1 < Tc f n MAXBITS ∧ pre f n R (j0 + 1) = pre f n R j0 := by
  obtain ⟨b1, _⟩ := lenAt_bounds (f := f) (n := n) hj0
  have hdvd2 : 2 ∣ 2 ^ (lenAt f n j0 - R) := by
    obtain ⟨k, hk⟩ : ∃ k, lenAt f n j0 - R = k + 1 := ⟨lenAt f n j0 - R - 1, by omega⟩
    rw [hk, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
  have heven : val f n j0 % 2 = 0 := by
    rw [← Nat.mod_mod_of_dvd (val f n j0) hdvd2, halign]
  have hlt : j0 + 1 < Tc f n MAXBITS := by
    apply Classical.byContradiction; intro hge
    have hT : Tc f n MAXBITS = j0 + 1 := by omega
    have hlast := val_last_of_Complete hcomp hT
    have hpow2 : 2 ∣ 2 ^ lenAt f n j0 := by
      obtain ⟨k, hk⟩ : ∃ k, lenAt f n j0 = k + 1 := ⟨lenAt f n j0 - 1, by omega⟩
      rw [hk, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    obtain ⟨q, hq⟩ := hpow2
    omega
  refine ⟨hlt, ?_⟩
  have hmono := lenAt_mono (f := f) (n := n) (show j0 ≤ j0 + 1 by omega) hlt
  have hsucc := val_succ (f := f) (n := n) hlt
  have hdm := Nat.div_add_mod (val f n j0) (2 ^ (lenAt f n j0 - R))
  rw [halign, Nat.add_zero] at hdm
  let p := val f n j0 / 2 ^ (lenAt f n j0 - R)
  have hpow : 2 ^ (lenAt f n j0 - R) * 2 ^ (lenAt f n (j0 + 1) - lenAt f n j0) =
      2 ^ (lenAt f n (j0 + 1) - R) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hval1 : val f n (j0 + 1) =
      2 ^ (lenAt f n (j0 + 1) - R) * p + 2 ^ (lenAt f n (j0 + 1) - lenAt f n j0) := by
    rw [hsucc, ← hdm, Nat.add_mul, Nat.one_mul]
    have h1 : 2 ^ (lenAt f n j0 - R) * p * 2 ^ (lenAt f n (j0 + 1) - lenAt f n j0) =
        2 ^ (lenAt f n (j0 + 1) - R) * p := by
      rw [Nat.mul_right_comm, hpow]
    rw [h1]
  have hpow_lt : 2 ^ (lenAt f n (j0 + 1) - lenAt f n j0) < 2 ^ (lenAt f n (j0 + 1) - R) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  unfold pre
  rw [hval1, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hpow_lt, Nat.add_zero]

private theorem codes_used_le_128 {R sub : Nat} (hR4 : 4 ≤ R) (hR6 : R ≤ 6) (hsub : sub ≤ 9) :
    2 ^ R + sub * 2 ^ (7 - R) ≤ 128 := by
  have : R = 4 ∨ R = 5 ∨ R = 6 := by omega
  rcases this with rfl | rfl | rfl <;> omega

private theorem root_slot_covered_by_loop8 {f : Nat → Nat} {n R i sym : Nat}
    (hcomp : Complete f n) (hsym : sym < Tc f n MAXBITS)
    (hlen : lenAt f n sym ≤ R) (hR15 : R ≤ MAXBITS) (hi : i < 2 ^ R)
    (hlo : canK f n sym ≤ rev R i * 2 ^ (MAXBITS - R))
    (hhi : rev R i * 2 ^ (MAXBITS - R) < canK f n (sym + 1)) :
    ∃ m < 2 ^ (R - lenAt f n sym),
      i = rev (lenAt f n sym) (val f n sym) + m * 2 ^ lenAt f n sym := by
  rw [canK_succ hcomp hsym, canK_lt_eq hsym] at hhi
  rw [canK_lt_eq hsym] at hlo
  have hb := lenAt_bounds (f := f) (n := n) hsym
  let l := lenAt f n sym
  have hpow1 : 2 ^ (MAXBITS - l) = 2 ^ (R - l) * 2 ^ (MAXBITS - R) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpos := Nat.two_pow_pos (MAXBITS - R)
  rw [hpow1, ← Nat.mul_assoc] at hlo hhi
  have hlo' : val f n sym * 2 ^ (R - l) ≤ rev R i := Nat.le_of_mul_le_mul_right hlo hpos
  have hhi' : rev R i < (val f n sym + 1) * 2 ^ (R - l) := by
    have : rev R i * 2 ^ (MAXBITS - R) < (val f n sym + 1) * 2 ^ (R - l) * 2 ^ (MAXBITS - R) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]; exact hhi
    exact Nat.lt_of_mul_lt_mul_right this
  have hdiv : rev R i / 2 ^ (R - l) = val f n sym := by
    have h1 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (R - l))).mpr hlo'
    have h2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (R - l))).mpr hhi'
    omega
  have hmod : i % 2 ^ l = rev l (val f n sym) := by
    have hrm := rev_mod_pow (R - l) l (rev R i)
    rw [show l + (R - l) = R by omega, rev_rev R i, Nat.mod_eq_of_lt hi, hdiv] at hrm
    exact hrm
  refine ⟨i / 2 ^ l, ?_, ?_⟩
  · have hpowR : 2 ^ R = 2 ^ (R - l) * 2 ^ l := by rw [← Nat.pow_add]; congr 1; omega
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos l)).mpr (hpowR ▸ hi)
  · have hdm := Nat.mod_add_div i (2 ^ l)
    rw [hmod, Nat.mul_comm] at hdm
    exact hdm.symm

private theorem sub_slot_covered_by_loop8 {f : Nat → Nat} {n R curr offset sym : Nat}
    (hcomp : Complete f n) (hsym : sym < Tc f n MAXBITS)
    (hgt : R < lenAt f n sym) (hle : lenAt f n sym ≤ R + curr) (hRc : R + curr ≤ MAXBITS)
    (hoff : offset < 2 ^ curr)
    (hlo : canK f n sym ≤ (pre f n R sym * 2 ^ curr + rev curr offset) * 2 ^ (MAXBITS - (R + curr)))
    (hhi : (pre f n R sym * 2 ^ curr + rev curr offset) * 2 ^ (MAXBITS - (R + curr)) < canK f n (sym + 1)) :
    ∃ m < 2 ^ (curr - (lenAt f n sym - R)),
      offset = rev (lenAt f n sym) (val f n sym) / 2 ^ R + m * 2 ^ (lenAt f n sym - R) := by
  rw [canK_succ hcomp hsym, canK_lt_eq hsym] at hhi
  rw [canK_lt_eq hsym] at hlo
  let l := lenAt f n sym
  let d := l - R
  let p := pre f n R sym
  have hpow1 : 2 ^ (MAXBITS - l) = 2 ^ (curr - d) * 2 ^ (MAXBITS - (R + curr)) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpos := Nat.two_pow_pos (MAXBITS - (R + curr))
  rw [hpow1, ← Nat.mul_assoc] at hlo hhi
  have hlo' : val f n sym * 2 ^ (curr - d) ≤ p * 2 ^ curr + rev curr offset :=
    Nat.le_of_mul_le_mul_right hlo hpos
  have hhi' : p * 2 ^ curr + rev curr offset < (val f n sym + 1) * 2 ^ (curr - d) := by
    have : (p * 2 ^ curr + rev curr offset) * 2 ^ (MAXBITS - (R + curr)) <
        (val f n sym + 1) * 2 ^ (curr - d) * 2 ^ (MAXBITS - (R + curr)) := by
      rw [Nat.add_mul (val f n sym) 1 (2 ^ (curr - d)), Nat.one_mul,
        Nat.add_mul (val f n sym * 2 ^ (curr - d)) (2 ^ (curr - d))]
      exact hhi
    exact Nat.lt_of_mul_lt_mul_right this
  have hdiv : (p * 2 ^ curr + rev curr offset) / 2 ^ (curr - d) = val f n sym := by
    have h1 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (curr - d))).mpr hlo'
    have h2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (curr - d))).mpr hhi'
    omega
  have hpow_c : 2 ^ curr = 2 ^ d * 2 ^ (curr - d) := by rw [← Nat.pow_add]; congr 1; omega
  have hdiv2 : p * 2 ^ d + rev curr offset / 2 ^ (curr - d) = val f n sym := by
    rw [hpow_c, ← Nat.mul_assoc, Nat.mul_comm (p * 2 ^ d) (2 ^ (curr - d)),
      Nat.mul_add_div (Nat.two_pow_pos (curr - d))] at hdiv
    exact hdiv
  have hrem_lt : rev curr offset / 2 ^ (curr - d) < 2 ^ d := by
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (curr - d))).mpr (hpow_c ▸ rev_lt curr offset)
  have hv_mod : val f n sym % 2 ^ d = rev curr offset / 2 ^ (curr - d) := by
    rw [← hdiv2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
  have hdiv_rev : rev l (val f n sym) / 2 ^ R = offset % 2 ^ d := by
    have hrd := rev_div_pow d R (val f n sym)
    rw [show R + d = l by omega] at hrd
    rw [hrd, hv_mod]
    have hrm := rev_mod_pow (curr - d) d (rev curr offset)
    rw [show d + (curr - d) = curr by omega, rev_rev curr offset, Nat.mod_eq_of_lt hoff] at hrm
    exact hrm.symm
  refine ⟨offset / 2 ^ d, ?_, ?_⟩
  · exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr (by rw [Nat.mul_comm]; exact hpow_c ▸ hoff)
  · have hdm := Nat.mod_add_div offset (2 ^ d)
    rw [← hdiv_rev, Nat.mul_comm] at hdm
    exact hdm.symm

private theorem prev_subtable_complete_on_switch {f : Nat → Nat} {n R curr pPrev j : Nat}
    (hj : j < Tc f n MAXBITS) (hR : R ≤ lenAt f n j) (hRc : R + curr ≤ MAXBITS)
    (hlt : pPrev < pre f n R j) :
    ∀ offset < 2 ^ curr,
      (pPrev * 2 ^ curr + rev curr offset) * 2 ^ (MAXBITS - (R + curr)) < canK f n j := by
  intro offset _
  have hrev := rev_lt curr offset
  have h1 : pPrev * 2 ^ curr + rev curr offset < (pPrev + 1) * 2 ^ curr := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (pPrev + 1) * 2 ^ curr ≤ pre f n R j * 2 ^ curr :=
    Nat.mul_le_mul_right _ hlt
  have h3 : (pPrev * 2 ^ curr + rev curr offset) * 2 ^ (MAXBITS - (R + curr)) <
      pre f n R j * 2 ^ curr * 2 ^ (MAXBITS - (R + curr)) :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le h1 h2) (Nat.two_pow_pos _)
  have hpow : 2 ^ curr * 2 ^ (MAXBITS - (R + curr)) = 2 ^ (MAXBITS - R) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [Nat.mul_assoc, hpow] at h3
  have hdiv := canK_div_root (f := f) (n := n) (R := R) hj hR
  have hmul : pre f n R j * 2 ^ (MAXBITS - R) ≤ canK f n j := by
    rw [← hdiv, Nat.mul_comm]; exact Nat.mul_div_le _ _
  omega

private theorem new_subtable_empty_on_switch {f : Nat → Nat} {n R curr j0 : Nat}
    (hj0 : j0 < Tc f n MAXBITS) (hR : R < lenAt f n j0) (hRc : R + curr ≤ MAXBITS)
    (halign : val f n j0 % 2 ^ (lenAt f n j0 - R) = 0) :
    ∀ offset < 2 ^ curr,
      ¬ ((pre f n R j0 * 2 ^ curr + rev curr offset) * 2 ^ (MAXBITS - (R + curr)) < canK f n j0) := by
  intro offset _
  have hdm := Nat.div_add_mod (val f n j0) (2 ^ (lenAt f n j0 - R))
  rw [halign, Nat.add_zero] at hdm
  have hb := lenAt_bounds (f := f) (n := n) hj0
  have hK : canK f n j0 = pre f n R j0 * 2 ^ (MAXBITS - R) := by
    rw [canK_lt_eq hj0, ← hdm]
    unfold pre
    rw [Nat.mul_comm (2 ^ (lenAt f n j0 - R)) _, Nat.mul_assoc, ← Nat.pow_add,
      show lenAt f n j0 - R + (MAXBITS - lenAt f n j0) = MAXBITS - R by omega]
  have hpow : 2 ^ curr * 2 ^ (MAXBITS - (R + curr)) = 2 ^ (MAXBITS - R) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hge : pre f n R j0 * 2 ^ (MAXBITS - R) ≤
      (pre f n R j0 * 2 ^ curr + rev curr offset) * 2 ^ (MAXBITS - (R + curr)) := by
    rw [Nat.add_mul, Nat.mul_assoc, hpow]; omega
  rw [hK]; omega

private theorem testBit_iff_and_two_pow_ne_zero (h e : Nat) :
    h.testBit e = true ↔ h &&& 2 ^ e ≠ 0 := by
  constructor
  · intro ht hz
    have h1 := congrArg (fun x => x.testBit e) hz
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, ht, Bool.and_true, Nat.zero_testBit] at h1
    cases h1
  · intro hne
    by_cases ht : h.testBit e = true
    · exact ht
    · exfalso; apply hne
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hk : e = k
      · subst hk; simp [ht]
      · simp [hk]

end MathBridges

/-! ## Section 3 — Memory, `LocalEffect`, `ArraySlice`, and `code` Copy Helpers -/

section MemHelpers

/-- Valid slot predicate for slot `idx` of a Huffman decoding table rooted at `(tb, toff)`. -/
private def SlotValid (tags : TypeEnv) (m : Mem) (tb : BlockId) (toff : Int64)
    (root used : Nat) (isDist : Bool) (idx : Nat) : Prop :=
  ∃ op bits val : Nat,
    Sem.readVal tags m tb (Int64.ofInt (toff.toInt + 4 * idx)) (.int .u8) =
      some (.int .u8 (BitVec.ofNat 8 op)) ∧
    Sem.readVal tags m tb (Int64.ofInt (toff.toInt + 4 * idx + 1)) (.int .u8) =
      some (.int .u8 (BitVec.ofNat 8 bits)) ∧
    Sem.readVal tags m tb (Int64.ofInt (toff.toInt + 4 * idx + 2)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 val)) ∧
    op < 256 ∧ bits < 256 ∧ val < 65536 ∧
    CodeSlotEntryValid (decide (idx < 2 ^ root)) isDist used root op bits val

private theorem SlotValid.mono_used {tags : TypeEnv} {m : Mem} {tb : BlockId} {toff : Int64}
    {root u1 u2 : Nat} {isDist : Bool} {idx : Nat}
    (hle : u1 ≤ u2) (h : SlotValid tags m tb toff root u1 isDist idx) :
    SlotValid tags m tb toff root u2 isDist idx := by
  rcases h with ⟨op, bits, val, h1, h2, h3, h4, h5, h6, hv⟩
  exact ⟨op, bits, val, h1, h2, h3, h4, h5, h6, codeSlotEntryValid_mono_count hle hv⟩

private theorem SlotValid.of_blocks_eq {tags : TypeEnv} {m1 m2 : Mem} {tb : BlockId} {toff : Int64}
    {root used : Nat} {isDist : Bool} {idx : Nat}
    (heq : m2.blocks tb = m1.blocks tb) (h : SlotValid tags m1 tb toff root used isDist idx) :
    SlotValid tags m2 tb toff root used isDist idx := by
  rcases h with ⟨op, bits, val, h1, h2, h3, h4, h5, h6, hv⟩
  refine ⟨op, bits, val, ?_, ?_, ?_, h4, h5, h6, hv⟩
  · rw [readVal_eq_of_blocks_eq tags heq]; exact h1
  · rw [readVal_eq_of_blocks_eq tags heq]; exact h2
  · rw [readVal_eq_of_blocks_eq tags heq]; exact h3

private theorem SlotValid.of_memMut_ne {tags : TypeEnv} {m1 m2 : Mem} {tb b2 : BlockId} {toff : Int64}
    {lo hi root used : Nat} {isDist : Bool} {idx : Nat}
    (hmut : MemMutRange m1 m2 b2 lo hi) (hne : tb ≠ b2)
    (h : SlotValid tags m1 tb toff root used isDist idx) :
    SlotValid tags m2 tb toff root used isDist idx :=
  h.of_blocks_eq (hmut.2.1 tb hne)

private theorem readVal_eq_of_memMutRange_disj_u {tags : TypeEnv} {m1 m2 : Mem}
    {b : BlockId} {lo hi : Nat} {blk : Block} {pOff : Int64} {k : IntKind}
    (hmut : MemMutRange m1 m2 b lo hi) (hb : m1.blocks b = some blk)
    (hp0 : 0 ≤ pOff.toInt) (hp_sz : pOff.toInt.toNat + k.bytes ≤ blk.size)
    (hdisj : hi ≤ pOff.toInt.toNat ∨ pOff.toInt.toNat + k.bytes ≤ lo) :
    Sem.readVal tags m2 b pOff (.int k) = Sem.readVal tags m1 b pOff (.int k) := by
  obtain ⟨blk', hb', hmeta, hbytes⟩ := hmut.2.2 blk hb
  have hin : Mem.inBounds blk pOff k.bytes = true := inBounds_iff.mpr ⟨hp0, hp_sz⟩
  have hin' : Mem.inBounds blk' pOff k.bytes = true := by simpa [Mem.inBounds, hmeta.1] using hin
  have hrb : m2.readBytes b pOff k.bytes = m1.readBytes b pOff k.bytes := by
    rw [readBytes_of_bounds hb' hin', readBytes_of_bounds hb hin]
    apply congrArg some
    apply List.map_congr_left
    intro i hi_mem
    have hlt := List.mem_range.mp hi_mem
    exact hbytes (pOff.toInt.toNat + i) (by omega)
  have hal_eq : Mem.isAligned blk' pOff k.align = Mem.isAligned blk pOff k.align := by
    simp [Mem.isAligned, hmeta.2.2.2.2]
  unfold Sem.readVal
  simp only [CTy.unqual, CTy.intKind?, hb, hb', hal_eq, bind, Option.bind]
  congr 2; funext _; rw [hrb]

private theorem SlotValid.of_memMut_slot_ne {tags : TypeEnv} {m1 m2 : Mem}
    {tb : BlockId} {toff : Int64} {blk : Block} {cap wIdx idx root used : Nat} {isDist : Bool}
    (hb : m1.blocks tb = some blk) (hin : Mem.inBounds blk toff (4 * cap) = true)
    (hmut : MemMutRange m1 m2 tb (toff.toInt.toNat + 4 * wIdx) (toff.toInt.toNat + 4 * (wIdx + 1)))
    (hidx : idx < cap) (hne : idx ≠ wIdx)
    (h : SlotValid tags m1 tb toff root used isDist idx) :
    SlotValid tags m2 tb toff root used isDist idx := by
  have hbin := inBounds_iff.mp hin
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have h0 : (Int64.ofInt (toff.toInt + 4 * idx)).toInt = toff.toInt + 4 * idx :=
    int64_ofInt_toInt (by omega) (by omega)
  have h1 : (Int64.ofInt (toff.toInt + 4 * idx + 1)).toInt = toff.toInt + 4 * idx + 1 :=
    int64_ofInt_toInt (by omega) (by omega)
  have h2 : (Int64.ofInt (toff.toInt + 4 * idx + 2)).toInt = toff.toInt + 4 * idx + 2 :=
    int64_ofInt_toInt (by omega) (by omega)
  rcases h with ⟨op, bits, val, r0, r1, r2, b0, b1, b2, hv⟩
  refine ⟨op, bits, val, ?_, ?_, ?_, b0, b1, b2, hv⟩
  · rw [readVal_eq_of_memMutRange_disj_u hmut hb (by rw [h0]; omega)
      (by rw [h0]; simp only [IntKind.bytes, IntKind.bits]; omega)
      (by rw [h0]; simp only [IntKind.bytes, IntKind.bits]; omega)]; exact r0
  · rw [readVal_eq_of_memMutRange_disj_u hmut hb (by rw [h1]; omega)
      (by rw [h1]; simp only [IntKind.bytes, IntKind.bits]; omega)
      (by rw [h1]; simp only [IntKind.bytes, IntKind.bits]; omega)]; exact r1
  · rw [readVal_eq_of_memMutRange_disj_u hmut hb (by rw [h2]; omega)
      (by rw [h2]; simp only [IntKind.bytes, IntKind.bits]; omega)
      (by rw [h2]; simp only [IntKind.bytes, IntKind.bits]; omega)]; exact r2

private theorem readBytes_u8_of_readVal {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {v : BitVec IntKind.u8.bits}
    (hr : Sem.readVal tags m b off (.int .u8) = some (.int .u8 v)) :
    ∃ byte : MemByte, m.readBytes b off 1 = some [byte] ∧ Mem.decodeInt .u8 [byte] = some v := by
  unfold Sem.readVal at hr
  simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, pure, Pure.pure] at hr
  cases hb : m.blocks b with
  | none => simp [hb] at hr
  | some blk =>
    simp only [hb] at hr
    cases hal : Mem.isAligned blk off IntKind.u8.align with
    | false => simp [hal, guard] at hr
    | true =>
      simp only [hal, guard_true] at hr
      have hbytes1 : IntKind.u8.bytes = 1 := rfl
      rw [hbytes1] at hr
      cases hrb : m.readBytes b off 1 with
      | none => simp [hrb] at hr
      | some bs =>
        simp only [hrb] at hr
        cases hdec : Mem.decodeInt .u8 bs with
        | none => simp [hdec] at hr
        | some bv =>
          simp only [hdec, Option.some.injEq, Val.int.injEq] at hr
          rcases hr with ⟨_, heqv⟩
          have heq : bv = v := by simpa using heqv
          subst heq
          have hlen : bs.length = 1 := by
            unfold Mem.decodeInt at hdec
            cases hl : (bs.length == IntKind.u8.bytes) with
            | false => simp [hl, guard, failure, Option.bind] at hdec
            | true => exact eq_of_beq hl
          match bs, hlen with
          | [x], _ => exact ⟨x, rfl, hdec⟩

private theorem readBytes_u16_of_readVal {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {v : BitVec IntKind.u16.bits}
    (hr : Sem.readVal tags m b off (.int .u16) = some (.int .u16 v)) :
    ∃ b0 b1 : MemByte, m.readBytes b off 2 = some [b0, b1] ∧ Mem.decodeInt .u16 [b0, b1] = some v := by
  unfold Sem.readVal at hr
  simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, pure, Pure.pure] at hr
  cases hb : m.blocks b with
  | none => simp [hb] at hr
  | some blk =>
    simp only [hb] at hr
    cases hal : Mem.isAligned blk off IntKind.u16.align with
    | false => simp [hal, guard] at hr
    | true =>
      simp only [hal, guard_true] at hr
      have hbytes2 : IntKind.u16.bytes = 2 := rfl
      rw [hbytes2] at hr
      cases hrb : m.readBytes b off 2 with
      | none => simp [hrb] at hr
      | some bs =>
        simp only [hrb] at hr
        cases hdec : Mem.decodeInt .u16 bs with
        | none => simp [hdec] at hr
        | some bv =>
          simp only [hdec, Option.some.injEq, Val.int.injEq] at hr
          rcases hr with ⟨_, heqv⟩
          have heq : bv = v := by simpa using heqv
          subst heq
          have hlen : bs.length = 2 := by
            unfold Mem.decodeInt at hdec
            cases hl : (bs.length == IntKind.u16.bytes) with
            | false => simp [hl, guard, failure, Option.bind] at hdec
            | true => exact eq_of_beq hl
          match bs, hlen with
          | [x, y], _ => exact ⟨x, y, rfl, hdec⟩

/-- Aggregate copy of a fully initialized `code` struct `here` into slot `idx < cap` of table `(tb, toff)`. -/
private theorem code_copy_agg {tags : TypeEnv} {m : Mem}
    {hereBid tb : BlockId} {toff : Int64} {cap idx : Nat}
    {op bits : BitVec 8} {val : BitVec 16} {vals : FieldVals}
    (hhere : StructAt tags m hereBid 0 codeCTySchema true vals)
    (hop : vals "op" = some (.int .u8 op))
    (hbits : vals "bits" = some (.int .u8 bits))
    (hval : vals "val" = some (.int .u16 val))
    (htbl : ArraySlice tags m tb toff codeCTy cap true)
    (hidx : idx < cap) :
    ∃ (bs : List MemByte) (m' : Mem),
      m.readBytes hereBid 0 4 = some bs ∧
      bs.length = 4 ∧
      m.writeBytes tb (Int64.ofInt (toff.toInt + 4 * idx)) bs = some m' ∧
      MemMutRange m m' tb (toff.toInt.toNat + 4 * idx) (toff.toInt.toNat + 4 * (idx + 1)) ∧
      Sem.readVal tags m' tb (Int64.ofInt (toff.toInt + 4 * idx)) (.int .u8) = some (.int .u8 op) ∧
      Sem.readVal tags m' tb (Int64.ofInt (toff.toInt + 4 * idx + 1)) (.int .u8) = some (.int .u8 bits) ∧
      Sem.readVal tags m' tb (Int64.ofInt (toff.toInt + 4 * idx + 2)) (.int .u16) = some (.int .u16 val) := by
  have hr_op := hhere.readField (fld := "op") (fd := ⟨"op", 0, .int .u8, 1, 1⟩) rfl hop
  have hr_bits := hhere.readField (fld := "bits") (fd := ⟨"bits", 1, .int .u8, 1, 1⟩) rfl hbits
  have hr_val := hhere.readField (fld := "val") (fd := ⟨"val", 2, .int .u16, 2, 2⟩) rfl hval
  obtain ⟨b0, hrb0, hdec0⟩ := readBytes_u8_of_readVal hr_op
  obtain ⟨b1, hrb1, hdec1⟩ := readBytes_u8_of_readVal hr_bits
  obtain ⟨b2, b3, hrb23, hdec23⟩ := readBytes_u16_of_readVal hr_val
  rcases hhere.cell with ⟨hblk, hhblk, _, hhin, _⟩
  have hhinB := inBounds_iff.mp hhin
  have hi0 : (0 : Int64).toInt = 0 := rfl
  have hi1 : (1 : Int64).toInt = 1 := rfl
  have hi2 : (2 : Int64).toInt = 2 := rfl
  have h0_eq : Int64.ofInt ((0 : Int64).toInt + (0 : Nat)) = 0 := rfl
  have h1_eq : Int64.ofInt ((0 : Int64).toInt + (1 : Nat)) = 1 := rfl
  have h2_eq : Int64.ofInt ((0 : Int64).toInt + (2 : Nat)) = 2 := rfl
  rw [h0_eq] at hrb0; rw [h1_eq] at hrb1; rw [h2_eq] at hrb23
  have hrng1 : List.range 1 = [0] := rfl
  have hrng2 : List.range 2 = [0, 1] := rfl
  have hrng4 : List.range 4 = [0, 1, 2, 3] := rfl
  have hb0_eq : hblk.bytes 0 = b0 := by
    have hin0 : Mem.inBounds hblk 0 1 = true := inBounds_iff.mpr ⟨by omega, by dsimp [codeCTySchema] at hhinB; omega⟩
    rw [readBytes_of_bounds hhblk hin0, hi0, hrng1] at hrb0
    simpa using Option.some.inj hrb0
  have hb1_eq : hblk.bytes 1 = b1 := by
    have hin1 : Mem.inBounds hblk 1 1 = true := inBounds_iff.mpr ⟨by omega, by dsimp [codeCTySchema] at hhinB; omega⟩
    rw [readBytes_of_bounds hhblk hin1, hi1, hrng1] at hrb1
    simpa using Option.some.inj hrb1
  have hb23_eq : hblk.bytes 2 = b2 ∧ hblk.bytes 3 = b3 := by
    have hin2 : Mem.inBounds hblk 2 2 = true := inBounds_iff.mpr ⟨by omega, by dsimp [codeCTySchema] at hhinB; omega⟩
    rw [readBytes_of_bounds hhblk hin2, hi2, hrng2] at hrb23
    have hinj := Option.some.inj hrb23
    simpa using hinj
  have hrb4 : m.readBytes hereBid 0 4 = some [b0, b1, b2, b3] := by
    have hhin4 : Mem.inBounds hblk 0 4 = true := hhin
    rw [readBytes_of_bounds hhblk hhin4, hi0, hrng4]
    apply congrArg some
    simp [hb0_eq, hb1_eq, hb23_eq.1, hb23_eq.2]
  rcases htbl.blkProps with ⟨tblk, htblk, htrw, htin, htal⟩
  have hperm := htrw rfl
  have htinB := inBounds_iff.mp htin
  rw [sizeofTy_codeCTy] at htinB htin
  rw [alignofTy_codeCTy] at htal
  have hszlt := tblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hmul : 4 * idx + 4 ≤ cap * 4 := by omega
  have hlt63_0 : toff.toInt + 4 * (idx : Int) < 2 ^ 63 := by omega
  have hlt63_1 : toff.toInt + 4 * (idx : Int) + 1 < 2 ^ 63 := by omega
  have hlt63_2 : toff.toInt + 4 * (idx : Int) + 2 < 2 ^ 63 := by omega
  have ho0 : (Int64.ofInt (toff.toInt + 4 * (idx : Int))).toInt = toff.toInt + 4 * (idx : Int) :=
    int64_ofInt_toInt (by omega) hlt63_0
  have ho1 : (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 1)).toInt = toff.toInt + 4 * (idx : Int) + 1 :=
    int64_ofInt_toInt (by omega) hlt63_1
  have ho2 : (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 2)).toInt = toff.toInt + 4 * (idx : Int) + 2 :=
    int64_ofInt_toInt (by omega) hlt63_2
  have hin4 : Mem.inBounds tblk (Int64.ofInt (toff.toInt + 4 * (idx : Int))) 4 = true :=
    inBounds_iff.mpr ⟨by omega, by omega⟩
  have hwb_ex : ∃ m', m.writeBytes tb (Int64.ofInt (toff.toInt + 4 * (idx : Int))) [b0, b1, b2, b3] = some m' := by
    unfold Mem.writeBytes
    split
    · next hnone => rw [htblk] at hnone; cases hnone
    · next blk hblk =>
      rw [htblk, Option.some.injEq] at hblk; subst hblk
      simp only [hperm, beq_self_eq_true, List.length_cons, List.length_nil, hin4, Bool.and_self, ↓reduceIte]
      exact ⟨_, rfl⟩
  obtain ⟨m', hwb⟩ := hwb_ex
  have hblk' := writeBytes_blocks_eq htblk hwb
  have hmut : MemMutRange m m' tb (toff.toInt.toNat + 4 * idx) (toff.toInt.toNat + 4 * (idx + 1)) :=
    MemMutRange.of_blockWrittenAt (bs := [b0, b1, b2, b3]) (writeBytes_nextBlock hwb ▸ Nat.le_refl _)
      (fun x hne => writeBytes_blocks_ne hwb hne) (by rw [ho0]; omega) (Nat.le_refl _)
      (by simp; omega)
      (fun blk0 hb0 => by rw [htblk, Option.some.injEq] at hb0; subst blk0; exact ⟨_, hblk', ⟨BlockMetaEq.refl tblk, fun _ => rfl⟩⟩)
  have hbase_nat : (Int64.ofInt (toff.toInt + 4 * (idx : Int))).toInt.toNat = toff.toInt.toNat + 4 * idx := by omega
  have hbase1_nat : (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 1)).toInt.toNat = toff.toInt.toNat + 4 * idx + 1 := by omega
  have hbase2_nat : (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 2)).toInt.toNat = toff.toInt.toNat + 4 * idx + 2 := by omega
  have hrb0' : m'.readBytes tb (Int64.ofInt (toff.toInt + 4 * (idx : Int))) 1 = some [b0] := by
    have hin1' : Mem.inBounds _ (Int64.ofInt (toff.toInt + 4 * (idx : Int))) 1 = true :=
      inBounds_iff.mpr ⟨by omega, by change _ ≤ tblk.size; omega⟩
    rw [readBytes_of_bounds hblk' hin1', hrng1]
    apply congrArg some
    dsimp only [List.map]
    rw [hbase_nat]
    simp
  have hrb1' : m'.readBytes tb (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 1)) 1 = some [b1] := by
    have hin1' : Mem.inBounds _ (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 1)) 1 = true :=
      inBounds_iff.mpr ⟨by omega, by change _ ≤ tblk.size; omega⟩
    rw [readBytes_of_bounds hblk' hin1', hrng1]
    apply congrArg some
    dsimp only [List.map]
    rw [hbase1_nat, hbase_nat]
    simp
  have hrb2' : m'.readBytes tb (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 2)) 2 = some [b2, b3] := by
    have hin2' : Mem.inBounds _ (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 2)) 2 = true :=
      inBounds_iff.mpr ⟨by omega, by change _ ≤ tblk.size; omega⟩
    rw [readBytes_of_bounds hblk' hin2', hrng2]
    apply congrArg some
    dsimp only [List.map]
    rw [hbase2_nat, hbase_nat]
    have hle2 : toff.toInt.toNat + 4 * idx ≤ toff.toInt.toNat + 4 * idx + 2 + 0 := by omega
    have hlt2 : toff.toInt.toNat + 4 * idx + 2 + 0 < toff.toInt.toNat + 4 * idx + [b0, b1, b2, b3].length := by simp
    have hle3 : toff.toInt.toNat + 4 * idx ≤ toff.toInt.toNat + 4 * idx + 2 + 1 := by omega
    have hlt3 : toff.toInt.toNat + 4 * idx + 2 + 1 < toff.toInt.toNat + 4 * idx + [b0, b1, b2, b3].length := by simp
    have hd2 : toff.toInt.toNat + 4 * idx + 2 + 0 - (toff.toInt.toNat + 4 * idx) = 2 := by omega
    have hd3 : toff.toInt.toNat + 4 * idx + 2 + 1 - (toff.toInt.toNat + 4 * idx) = 3 := by omega
    simp only [hle2, hlt2, hle3, hlt3, hd2, hd3, and_self, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  have hal0' : Mem.isAligned
      { size := tblk.size, align := tblk.align, perm := tblk.perm, kind := tblk.kind,
        baseAddr := tblk.baseAddr,
        bytes := fun i =>
          if (Int64.ofInt (toff.toInt + 4 * (idx : Int))).toInt.toNat ≤ i ∧
              i < (Int64.ofInt (toff.toInt + 4 * (idx : Int))).toInt.toNat + [b0, b1, b2, b3].length then
            [b0, b1, b2, b3][i - (Int64.ofInt (toff.toInt + 4 * (idx : Int))).toInt.toNat]?.getD .undef
          else tblk.bytes i,
        sizeLt := tblk.sizeLt, alignPos := tblk.alignPos, baseAligned := tblk.baseAligned }
      (Int64.ofInt (toff.toInt + 4 * (idx : Int))) 1 = true :=
    isAligned_one (by omega)
  have hal1' : Mem.isAligned
      { size := tblk.size, align := tblk.align, perm := tblk.perm, kind := tblk.kind,
        baseAddr := tblk.baseAddr,
        bytes := fun i =>
          if (Int64.ofInt (toff.toInt + 4 * (idx : Int))).toInt.toNat ≤ i ∧
              i < (Int64.ofInt (toff.toInt + 4 * (idx : Int))).toInt.toNat + [b0, b1, b2, b3].length then
            [b0, b1, b2, b3][i - (Int64.ofInt (toff.toInt + 4 * (idx : Int))).toInt.toNat]?.getD .undef
          else tblk.bytes i,
        sizeLt := tblk.sizeLt, alignPos := tblk.alignPos, baseAligned := tblk.baseAligned }
      (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 1)) 1 = true :=
    isAligned_one (by omega)
  have hal2' : Mem.isAligned
      { size := tblk.size, align := tblk.align, perm := tblk.perm, kind := tblk.kind,
        baseAddr := tblk.baseAddr,
        bytes := fun i =>
          if (Int64.ofInt (toff.toInt + 4 * (idx : Int))).toInt.toNat ≤ i ∧
              i < (Int64.ofInt (toff.toInt + 4 * (idx : Int))).toInt.toNat + [b0, b1, b2, b3].length then
            [b0, b1, b2, b3][i - (Int64.ofInt (toff.toInt + 4 * (idx : Int))).toInt.toNat]?.getD .undef
          else tblk.bytes i,
        sizeLt := tblk.sizeLt, alignPos := tblk.alignPos, baseAligned := tblk.baseAligned }
      (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 2)) 2 = true := by
    rw [isAligned_iff] at htal ⊢
    refine ⟨by omega, by decide, ?_⟩
    rw [hbase2_nat]
    change (tblk.baseAddr.toNat + (toff.toInt.toNat + 4 * idx + 2)) % 2 = 0
    omega
  have hbytes1 : IntKind.u8.bytes = 1 := rfl
  have hbytes2 : IntKind.u16.bytes = 2 := rfl
  have halign1 : IntKind.u8.align = 1 := rfl
  have halign2 : IntKind.u16.align = 2 := rfl
  refine ⟨[b0, b1, b2, b3], m', hrb4, rfl, hwb, hmut, ?_, ?_, ?_⟩
  · unfold Sem.readVal
    simp only [CTy.unqual, CTy.intKind?, hbytes1, halign1, hblk', hal0', guard_true,
      hrb0', hdec0, bind, Option.bind, pure, Pure.pure]
  · unfold Sem.readVal
    simp only [CTy.unqual, CTy.intKind?, hbytes1, halign1, hblk', hal1', guard_true,
      hrb1', hdec1, bind, Option.bind, pure, Pure.pure]
  · unfold Sem.readVal
    simp only [CTy.unqual, CTy.intKind?, hbytes2, halign2, hblk', hal2', guard_true,
      hrb2', hdec23, bind, Option.bind, pure, Pure.pure]

private theorem arraySlice_of_allocAt_u16 {tags : TypeEnv} {m : Mem} {bid : BlockId}
    (hle : m.nextBlock ≤ bid) {n : Nat} {base : UInt64} {kind : AllocKind} {init : Nat → MemByte}
    (hsz : max 1 (sizeofTy tags (.array (.int .u16) (some n))) < ptrDiffLimit)
    (hal : 0 < max 1 (alignofTy tags (.array (.int .u16) (some n))))
    (hba : base.toNat % max 1 (alignofTy tags (.array (.int .u16) (some n))) = 0) :
    let m' := allocAt m bid hle (max 1 (sizeofTy tags (.array (.int .u16) (some n))))
      (max 1 (alignofTy tags (.array (.int .u16) (some n)))) .rw kind base init hsz hal hba
    ArraySlice tags m' bid 0 (.int .u16) n true := by
  intro m'
  have hm' := allocAt_blocks_eq m bid hle _ _ .rw kind base init hsz hal hba
  have hsz_u16 : sizeofTy tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  have hal_u16 : alignofTy tags (.int .u16) = 2 := by rw [alignofTy_int]; rfl
  have hsz_arr : sizeofTy tags (.array (.int .u16) (some n)) = n * 2 := by
    unfold sizeofTy sizeofAux; rw [sizeofAux_int]; rfl
  have hal_arr : alignofTy tags (.array (.int .u16) (some n)) = 2 := by
    unfold alignofTy alignofAux; rw [alignofAux_int]; rfl
  refine ⟨by omega, by omega, by rw [hsz_u16, hal_u16]; exact Nat.dvd_refl 2, ⟨_, hm', fun _ => rfl, ?_, ?_⟩⟩
  · rw [inBounds_iff]
    refine ⟨by decide, ?_⟩
    change (0 : Int64).toInt.toNat + n * sizeofTy tags (.int .u16) ≤
      max 1 (sizeofTy tags (.array (.int .u16) (some n)))
    rw [hsz_u16, hsz_arr]
    have h0 : (0 : Int64).toInt.toNat = 0 := rfl
    rw [h0, Nat.zero_add]
    exact Nat.le_max_right 1 (n * 2)
  · rw [isAligned_iff]
    refine ⟨by decide, by omega, ?_⟩
    change (base.toNat + (0 : Int64).toInt.toNat) % alignofTy tags (.int .u16) = 0
    rw [hal_u16]
    have h0 : (0 : Int64).toInt.toNat = 0 := rfl
    rw [h0, Nat.add_zero]
    have hba' : base.toNat % max 1 2 = 0 := hal_arr ▸ hba
    exact hba'

private theorem freeStack_three_localEffect {m_init m_base m : Mem} {os : OSState}
    {b1 b2 b3 : BlockId} {mr : List (BlockId × Nat × Nat)}
    (hslot : StackSlotExt [b3, b2, b1] m_init m_base)
    (heff : LocalEffect m_base m os os mr (fun b => b = b1 ∨ b = b2 ∨ b = b3)
      (fun _ => False) (fun _ => False)) :
    LocalEffect m_init (m.freeStack [b3, b2, b1]) os os mr
      (fun _ => False) (fun _ => False) (fun _ => False) := by
  have hfree_eq_drop : m.freeStack [b3, b2, b1] = dropBlks m [b3, b2, b1] := by
    have hstk_cur : ∀ b ∈ ([b3, b2, b1] : List BlockId),
        ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack := by
      intro b hb
      obtain ⟨blk0, hb0, hk0⟩ := hslot.is_stack b hb
      have hmb : b = b1 ∨ b = b2 ∨ b = b3 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl <;> simp
      obtain ⟨blk', hb', hmeta, _⟩ := heff.2.2.2.1 b blk0 hb0 (Or.inr hmb) id
      exact ⟨blk', hb', hmeta.2.2.2.1.trans hk0⟩
    cases m with
    | mk blocks nextBlock fresh =>
      simp only [Mem.freeStack, dropBlks]
      congr 1
      funext b
      by_cases hmem : b ∈ ([b3, b2, b1] : List BlockId)
      · obtain ⟨blk, hb, hk⟩ := hstk_cur b hmem
        have hb' : blocks b = some blk := hb
        simp [hmem, hb', hk]
      · simp [hmem]
  rw [hfree_eq_drop]
  have hd := heff.post_drop hslot (fun _ _ => id)
  rcases hd with ⟨hnext, hos, hpres, hmut, hfr, hall⟩
  have hnone_b : ∀ b, (b = b1 ∨ b = b2 ∨ b = b3) → m_init.blocks b = none := fun b hb =>
    hslot.abs_clean b (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rcases hb with rfl | rfl | rfl <;> simp)
  refine ⟨hnext, hos, ?_, ?_, hfr, hall⟩
  · intro b hs hnt _ hnf
    have hnm : ¬ (b = b1 ∨ b = b2 ∨ b = b3) := by
      intro hm; rw [hnone_b b hm] at hs; cases hs
    exact hpres b hs hnt hnm hnf
  · intro b blk hb htm hnf
    have hnm : ¬ (b = b1 ∨ b = b2 ∨ b = b3) := by
      intro hm; rw [hnone_b b hm] at hb; cases hb
    obtain ⟨blk', hb', hmeta, hbytes⟩ := hmut b blk hb (htm.imp id (fun hf => False.elim hf)) hnf
    exact ⟨blk', hb', hmeta, fun _ i hni => hbytes hnm i hni⟩

/-- Byte-range mutation list for `inflate_table`. -/
private def inflateTableMutRanges (tpb bpb tb wb : BlockId) (tpo bpo toff woff : Int64) (cap : Nat) :
    List (BlockId × Nat × Nat) :=
  [(tpb, tpo.toInt.toNat, tpo.toInt.toNat + 8),
   (bpb, bpo.toInt.toNat, bpo.toInt.toNat + 4),
   (tb, toff.toInt.toNat, toff.toInt.toNat + 4 * cap),
   (wb, woff.toInt.toNat, woff.toInt.toNat + 2 * 288)]

private theorem mem_mutRanges_tpb {tpb bpb tb wb : BlockId} {tpo bpo toff woff : Int64} {cap : Nat} :
    TouchesBlock (inflateTableMutRanges tpb bpb tb wb tpo bpo toff woff cap) tpb ∧
    ∀ i, tpo.toInt.toNat ≤ i → i < tpo.toInt.toNat + 8 →
      InMutRanges (inflateTableMutRanges tpb bpb tb wb tpo bpo toff woff cap) tpb i :=
  ⟨⟨_, List.mem_cons_self .., rfl⟩, fun _ h1 h2 => ⟨_, List.mem_cons_self .., rfl, h1, h2⟩⟩

private theorem mem_mutRanges_bpb {tpb bpb tb wb : BlockId} {tpo bpo toff woff : Int64} {cap : Nat} :
    TouchesBlock (inflateTableMutRanges tpb bpb tb wb tpo bpo toff woff cap) bpb ∧
    ∀ i, bpo.toInt.toNat ≤ i → i < bpo.toInt.toNat + 4 →
      InMutRanges (inflateTableMutRanges tpb bpb tb wb tpo bpo toff woff cap) bpb i :=
  ⟨⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩,
   fun _ h1 h2 => ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, h1, h2⟩⟩

private theorem mem_mutRanges_tb {tpb bpb tb wb : BlockId} {tpo bpo toff woff : Int64} {cap lo hi : Nat}
    (h1 : toff.toInt.toNat ≤ lo) (h2 : hi ≤ toff.toInt.toNat + 4 * cap) :
    TouchesBlock (inflateTableMutRanges tpb bpb tb wb tpo bpo toff woff cap) tb ∧
    ∀ i, lo ≤ i → i < hi →
      InMutRanges (inflateTableMutRanges tpb bpb tb wb tpo bpo toff woff cap) tb i :=
  ⟨⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), rfl⟩,
   fun _ ha hb => ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
     rfl, Nat.le_trans h1 ha, Nat.lt_of_lt_of_le hb h2⟩⟩

private theorem mem_mutRanges_wb {tpb bpb tb wb : BlockId} {tpo bpo toff woff : Int64} {cap lo hi : Nat}
    (h1 : woff.toInt.toNat ≤ lo) (h2 : hi ≤ woff.toInt.toNat + 2 * 288) :
    TouchesBlock (inflateTableMutRanges tpb bpb tb wb tpo bpo toff woff cap) wb ∧
    ∀ i, lo ≤ i → i < hi →
      InMutRanges (inflateTableMutRanges tpb bpb tb wb tpo bpo toff woff cap) wb i :=
  ⟨⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), rfl⟩,
   fun _ ha hb => ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
     rfl, Nat.le_trans h1 ha, Nat.lt_of_lt_of_le hb h2⟩⟩

private theorem readVal_eq_of_bytes_eq {tags : TypeEnv} {m1 m2 : Mem}
    {b : BlockId} {blk1 blk2 : Block} {off : Int64} {ty : CTy}
    (hb1 : m1.blocks b = some blk1) (hb2 : m2.blocks b = some blk2)
    (hmeta : BlockMetaEq blk1 blk2)
    (h0 : 0 ≤ off.toInt) (hsz : off.toInt.toNat + sizeofTy tags ty ≤ blk1.size)
    (hbytes : ∀ i, off.toInt.toNat ≤ i → i < off.toInt.toNat + sizeofTy tags ty →
      blk2.bytes i = blk1.bytes i) :
    Sem.readVal tags m2 b off ty = Sem.readVal tags m1 b off ty := by
  have hrb : ∀ len, len ≤ sizeofTy tags ty → m2.readBytes b off len = m1.readBytes b off len := by
    intro len hlen
    have hin : Mem.inBounds blk1 off len = true := inBounds_iff.mpr ⟨h0, by omega⟩
    have hin' : Mem.inBounds blk2 off len = true := by simpa [Mem.inBounds, hmeta.1] using hin
    rw [readBytes_of_bounds hb2 hin', readBytes_of_bounds hb1 hin]
    apply congrArg some
    apply List.map_congr_left
    intro i hi_mem
    have hlt := List.mem_range.mp hi_mem
    exact hbytes (off.toInt.toNat + i) (by omega) (by omega)
  have hal_eq : ∀ al, Mem.isAligned blk2 off al = Mem.isAligned blk1 off al := fun al => by
    simp [Mem.isAligned, hmeta.2.2.2.2]
  unfold Sem.readVal
  match hu : ty.unqual with
  | CTy.int k =>
    have hszk : k.bytes ≤ sizeofTy tags ty := by rw [← sizeofTy_unqual, hu, sizeofTy_int]; exact Nat.le_refl _
    simp only [CTy.unqual, CTy.intKind?, hb1, hb2, hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hszk]
  | CTy.ptr _ =>
    have hszp : 8 ≤ sizeofTy tags ty := by rw [← sizeofTy_unqual, hu, sizeofTy_ptr]; exact Nat.le_refl _
    simp only [hb1, hb2, hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hszp]
  | CTy.array _ _ => rfl
  | CTy.enumTy _ isU =>
    let k := if isU then IntKind.u32 else IntKind.i32
    have hszk : k.bytes ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; cases isU <;> unfold sizeofTy sizeofAux <;> decide
    simp only [CTy.unqual, CTy.intKind?, hb1, hb2, hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hszk]
  | CTy.fnPtr _ _ _ =>
    have hszp : 8 ≤ sizeofTy tags ty := by rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    simp only [hb1, hb2, hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hszp]
  | CTy.vaList =>
    have hszv : 24 ≤ sizeofTy tags ty := by rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    have hsz24 : sizeofTy tags .vaList = 24 := by unfold sizeofTy sizeofAux; rfl
    simp only [hsz24, bind, Option.bind]
    rw [hrb 24 hszv]
  | CTy.void | CTy.const_ _ | CTy.structTy _ | CTy.unionTy _
  | CTy.anonStruct _ | CTy.anonUnion _ | CTy.typedef _ _ => rfl

private theorem readVal_eq_of_localEffect_disj {tags : TypeEnv} {m1 m2 : Mem} {os1 os2 : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb : BlockId → Prop}
    {b : BlockId} {blk : Block} {off : Int64} {ty : CTy}
    (heff : LocalEffect m1 m2 os1 os2 mr mb (fun _ => False) (fun _ => False))
    (hb : m1.blocks b = some blk) (hnm : ¬ mb b)
    (h0 : 0 ≤ off.toInt) (hsz : off.toInt.toNat + sizeofTy tags ty ≤ blk.size)
    (hdisj : ∀ i, off.toInt.toNat ≤ i → i < off.toInt.toNat + sizeofTy tags ty → ¬ InMutRanges mr b i) :
    Sem.readVal tags m2 b off ty = Sem.readVal tags m1 b off ty := by
  rcases heff with ⟨_, _, hpres, hmut, _, _⟩
  by_cases ht : TouchesBlock mr b
  · obtain ⟨blk', hb', hmeta, hbytes⟩ := hmut b blk hb (Or.inl ht) id
    exact readVal_eq_of_bytes_eq hb hb' hmeta h0 hsz (fun i h1 h2 => hbytes hnm i (hdisj i h1 h2))
  · exact readVal_eq_of_blocks_eq tags (hpres b (by simp [hb]) ht hnm id) off ty

private theorem readVal_eq_of_memMutRange_disj_bytes {tags : TypeEnv} {m1 m2 : Mem}
    {b1 b2 : BlockId} {blk1 : Block} {off1 off2 : Int64} {len1 len2 lo hi : Nat} {pOff : Int64} {ty : CTy}
    (hmut : MemMutRange m1 m2 b2 lo hi)
    (hb1 : m1.blocks b1 = some blk1)
    (hdisj : DisjointByteRanges b1 off1 len1 b2 off2 len2)
    (h0_1 : 0 ≤ off1.toInt) (h0_2 : 0 ≤ off2.toInt)
    (hlo : off2.toInt.toNat ≤ lo) (hhi : hi ≤ off2.toInt.toNat + len2)
    (hp0 : 0 ≤ pOff.toInt)
    (hsub1 : off1.toInt.toNat ≤ pOff.toInt.toNat)
    (hsub2 : pOff.toInt.toNat + sizeofTy tags ty ≤ off1.toInt.toNat + len1)
    (hin1 : off1.toInt.toNat + len1 ≤ blk1.size) :
    Sem.readVal tags m2 b1 pOff ty = Sem.readVal tags m1 b1 pOff ty := by
  by_cases hbe : b1 = b2
  · subst hbe
    have hdisj_int : off1.toInt + (len1 : Int) ≤ off2.toInt ∨ off2.toInt + (len2 : Int) ≤ off1.toInt := by
      rcases hdisj with hne | h | h
      · exact False.elim (hne rfl)
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨blk2, hb2, hmeta, hbytes⟩ := hmut.2.2 blk1 hb1
    exact readVal_eq_of_bytes_eq hb1 hb2 hmeta hp0 (by omega)
      (fun i h1 h2 => hbytes i (by omega))
  · exact readVal_eq_of_blocks_eq tags (hmut.2.1 b1 hbe) pOff ty

private theorem arraySlice_of_localEffect {tags : TypeEnv} {m1 m2 : Mem} {os1 os2 : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb : BlockId → Prop}
    {b : BlockId} {off : Int64} {elemTy : CTy} {count : Nat} {reqRW : Bool}
    (heff : LocalEffect m1 m2 os1 os2 mr mb (fun _ => False) (fun _ => False))
    (ha : ArraySlice tags m1 b off elemTy count reqRW) :
    ArraySlice tags m2 b off elemTy count reqRW := by
  rcases ha.blkProps with ⟨blk, hb, hrw, hin, hal⟩
  rcases heff with ⟨_, _, hpres, hmut, _, _⟩
  by_cases htm : TouchesBlock mr b ∨ mb b
  · obtain ⟨blk', hb', hmeta, _⟩ := hmut b blk hb htm id
    refine ⟨ha.elemSzPos, ha.elemAlPos, ha.elemAlDvd,
      ⟨blk', hb', fun h => hmeta.2.2.1.symm ▸ hrw h, ?_, ?_⟩⟩
    · simpa [Mem.inBounds, hmeta.1] using hin
    · simpa [Mem.isAligned, hmeta.2.2.2.2] using hal
  · have hnot := not_or.mp htm
    exact ha.of_blocks_eq (hpres b (by simp [hb]) hnot.1 hnot.2 id)

private theorem typedCell_of_localEffect {tags : TypeEnv} {m1 m2 : Mem} {os1 os2 : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb : BlockId → Prop}
    {b : BlockId} {off : Int64} {ty : CTy}
    (heff : LocalEffect m1 m2 os1 os2 mr mb (fun _ => False) (fun _ => False))
    (htc : TypedCell tags m1 (.ptr b off) ty) :
    TypedCell tags m2 (.ptr b off) ty := by
  rcases htc with ⟨b', off', blk, hpt, hb, hperm, hin, hal⟩
  injection hpt with h1 h2; subst h1 h2
  rcases heff with ⟨_, _, hpres, hmut, _, _⟩
  by_cases htm : TouchesBlock mr b ∨ mb b
  · obtain ⟨blk', hb', hmeta, _⟩ := hmut b blk hb htm id
    refine ⟨b, off, blk', rfl, hb', hmeta.2.2.1.symm ▸ hperm, ?_, ?_⟩
    · simpa [Mem.inBounds, hmeta.1] using hin
    · simpa [Mem.isAligned, hmeta.2.2.2.2] using hal
  · have hnot := not_or.mp htm
    exact ⟨b, off, blk, rfl, (hpres b (by simp [hb]) hnot.1 hnot.2 id).trans hb, hperm, hin, hal⟩

private theorem arraySlice_write_u16 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {count idx : Nat} (ha : ArraySlice tags m b off (.int .u16) count true)
    (hidx : idx < count) (v : BitVec IntKind.u16.bits) :
    ∃ m',
      Sem.writeVal m b (Int64.ofInt (off.toInt + 2 * idx)) (.int .u16) (.int .u16 v) = some m' ∧
      ArraySlice tags m' b off (.int .u16) count true ∧
      MemMutRange m m' b (off.toInt.toNat + 2 * idx) (off.toInt.toNat + 2 * (idx + 1)) ∧
      Sem.readVal tags m' b (Int64.ofInt (off.toInt + 2 * idx)) (.int .u16) = some (.int .u16 v) ∧
      ∀ j < count, j ≠ idx →
        Sem.readVal tags m' b (Int64.ofInt (off.toInt + 2 * j)) (.int .u16) =
          Sem.readVal tags m b (Int64.ofInt (off.toInt + 2 * j)) (.int .u16) := by
  have hsz2 : sizeofTy tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  obtain ⟨m', hwr, ha', hmut, hrd⟩ := ha.writeElem_scalar hidx rfl ⟨v, rfl⟩
  rw [hsz2] at hwr hmut hrd
  have heq_mul : ∀ k : Nat, (k : Int) * (2 : Nat) = 2 * (k : Int) := fun k => by omega
  have heq_mul_nat : ∀ k : Nat, k * 2 = 2 * k := fun k => Nat.mul_comm k 2
  rw [heq_mul idx] at hwr hrd
  rw [heq_mul_nat idx, heq_mul_nat (idx + 1)] at hmut
  rcases ha.blkProps with ⟨blk, hb, _, hin, _⟩
  rw [hsz2] at hin
  have hinB := inBounds_iff.mp hin
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  refine ⟨m', hwr, ha', hmut, hrd, fun j hj hne => ?_⟩
  have hlt63 : off.toInt + 2 * (j : Int) < 2 ^ 63 := by omega
  have hoj : (Int64.ofInt (off.toInt + 2 * (j : Int))).toInt = off.toInt + 2 * (j : Int) :=
    int64_ofInt_toInt (by omega) hlt63
  exact readVal_eq_of_memMutRange_disj_u hmut hb (by rw [hoj]; omega)
    (by rw [hoj]; simp only [IntKind.bytes, IntKind.bits]; omega)
    (by rw [hoj]; simp only [IntKind.bytes, IntKind.bits]; omega)

private theorem writeVal_u16_of_i32 {m : Mem} {b : BlockId} {off : Int64} {v32 : BitVec IntKind.i32.bits} :
    Sem.writeVal m b off (.int .u16) (.int .i32 v32) =
      Sem.writeVal m b off (.int .u16) (.int .u16 (BitVec.ofInt IntKind.u16.bits v32.toInt)) := by
  have hs32 : IntKind.i32.signed = true := rfl
  have hs16 : IntKind.u16.signed = false := rfl
  unfold Sem.writeVal
  simp only [CTy.isConst, Bool.not_false, guard_true, CTy.unqual, CTy.intKind?,
    Sem.valAsInt?, hs32, hs16, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
  congr 1; funext blk; congr 1; funext _
  have hEq : BitVec.ofInt IntKind.u16.bits ((BitVec.ofInt IntKind.u16.bits v32.toInt).toNat : Int) =
      BitVec.ofInt IntKind.u16.bits v32.toInt := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hEq]

private theorem typedCell_write_ptr {tags : TypeEnv} {m : Mem} {b pb : BlockId} {off poff : Int64} {el : CTy}
    (htc : TypedCell tags m (.ptr b off) (.ptr el)) :
    ∃ m',
      Sem.writeVal m b off (.ptr el) (.ptr pb poff) = some m' ∧
      MemMutRange m m' b off.toInt.toNat (off.toInt.toNat + 8) ∧
      Sem.readVal tags m' b off (.ptr el) = some (.ptr pb poff) := by
  rcases htc with ⟨b', off', blk, hpt, hb, hperm, hin, hal⟩
  injection hpt with h1 h2; subst h1 h2
  obtain ⟨m', hwr, ⟨bs, hbs_len, hwb⟩, hrd⟩ :=
    writeVal_scalar_some (tags := tags) (ty := .ptr el) rfl hb hperm hin hal (Or.inr ⟨pb, poff, rfl⟩)
  have hsz8 : sizeofTy tags (.ptr el) = 8 := by rw [sizeofTy_ptr]
  have hblk' := writeBytes_blocks_eq hb hwb
  have hinB := inBounds_iff.mp hin
  have hmut : MemMutRange m m' b off.toInt.toNat (off.toInt.toNat + 8) :=
    MemMutRange.of_blockWrittenAt (bs := bs) (writeBytes_nextBlock hwb ▸ Nat.le_refl _)
      (fun x hne => writeBytes_blocks_ne hwb hne) (Int.toNat_of_nonneg hinB.1).symm (Nat.le_refl _)
      (by rw [hbs_len, hsz8]; exact Nat.le_refl _)
      (fun blk0 hb0 => by rw [hb, Option.some.injEq] at hb0; subst blk0; exact ⟨_, hblk', ⟨BlockMetaEq.refl blk, fun _ => rfl⟩⟩)
  exact ⟨m', hwr, hmut, hrd⟩

private theorem typedCell_write_u32 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    (htc : TypedCell tags m (.ptr b off) (.int .u32)) (v : BitVec IntKind.u32.bits) :
    ∃ m',
      Sem.writeVal m b off (.int .u32) (.int .u32 v) = some m' ∧
      MemMutRange m m' b off.toInt.toNat (off.toInt.toNat + 4) ∧
      Sem.readVal tags m' b off (.int .u32) = some (.int .u32 v) := by
  rcases htc with ⟨b', off', blk, hpt, hb, hperm, hin, hal⟩
  injection hpt with h1 h2; subst h1 h2
  obtain ⟨m', hwr, ⟨bs, hbs_len, hwb⟩, hrd⟩ :=
    writeVal_scalar_some (tags := tags) (ty := .int .u32) rfl hb hperm hin hal ⟨v, rfl⟩
  have hsz4 : sizeofTy tags (.int .u32) = 4 := by rw [sizeofTy_int]; rfl
  have hblk' := writeBytes_blocks_eq hb hwb
  have hinB := inBounds_iff.mp hin
  have hmut : MemMutRange m m' b off.toInt.toNat (off.toInt.toNat + 4) :=
    MemMutRange.of_blockWrittenAt (bs := bs) (writeBytes_nextBlock hwb ▸ Nat.le_refl _)
      (fun x hne => writeBytes_blocks_ne hwb hne) (Int.toNat_of_nonneg hinB.1).symm (Nat.le_refl _)
      (by rw [hbs_len, hsz4]; exact Nat.le_refl _)
      (fun blk0 hb0 => by rw [hb, Option.some.injEq] at hb0; subst blk0; exact ⟨_, hblk', ⟨BlockMetaEq.refl blk, fun _ => rfl⟩⟩)
  exact ⟨m', hwr, hmut, hrd⟩

end MemHelpers

/-! ## Section 4 — `inflate_table` Context, Frame, Postcondition Builders, and VCGen Proof -/

section InflateTable

private abbrev codetypeTy : CTy := .typedef "codetype" (.int .u32)

/-- Pure mathematical symbol length function extracted from `lens[0..codes-1]`. -/
private noncomputable def lenFn (tags : TypeEnv) (m : Mem) (lb : BlockId) (loff : Int64)
    (codes : Nat) (i : Nat) : Nat :=
  if i < codes then
    match Sem.readVal tags m lb (Int64.ofInt (loff.toInt + 2 * i)) (.int .u16) with
    | some (.int .u16 v) => v.toNat
    | _ => 0
  else 0

/-- Immutable execution context unpacked from `InflateTablePre` and `InitLibzAllProps`. -/
private structure TableCtx (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m_init : Mem) (os : OSState) where
  h : InitLibzAllProps prog gEnv m0 os0
  hlib : LibGlobalsOk prog gEnv m0 os0 m_init os
  typeCode : BitVec 32
  codesVal : BitVec 32
  lb : BlockId
  tpb : BlockId
  bpb : BlockId
  tb : BlockId
  wb : BlockId
  loff : Int64
  tpo : Int64
  bpo : Int64
  toff : Int64
  woff : Int64
  lblk : Block
  tpblk : Block
  bpblk : Block
  tblk : Block
  wblk : Block
  cap : Nat
  root0 : Nat
  htc_le : typeCode.toNat ≤ 2
  hcodes0 : typeCode.toNat = 0 → 1 ≤ codesVal.toNat ∧ codesVal.toNat ≤ 19
  hcodes1 : typeCode.toNat = 1 → 1 ≤ codesVal.toNat ∧ codesVal.toNat ≤ 286
  hcodes2 : typeCode.toNat = 2 → 1 ≤ codesVal.toNat ∧ codesVal.toNat ≤ 32
  hr0_0 : typeCode.toNat = 0 → 4 ≤ root0
  hr0_1 : typeCode.toNat = 1 → 8 ≤ root0
  hr0_2 : typeCode.toNat = 2 → 5 ≤ root0
  h1_r0 : 1 ≤ root0
  hr0_15 : root0 ≤ 15
  hlb_blk : m_init.blocks lb = some lblk
  hlb_inB : Mem.inBounds lblk loff (2 * codesVal.toNat) = true
  hlb_al : Mem.isAligned lblk loff 2 = true
  hlens_rd : ∀ i < codesVal.toNat, ∃ v : BitVec 16,
    Sem.readVal prog.tags m_init lb (Int64.ofInt (loff.toInt + 2 * i)) (.int .u16) = some (.int .u16 v) ∧
    v.toNat ≤ (if typeCode.toNat = 0 then 7 else 15)
  htc_tpb : TypedCell prog.tags m_init (.ptr tpb tpo) huffCodeCTy.ptr
  htpb_blk : m_init.blocks tpb = some tpblk
  htpb_rw : tpblk.perm = .rw
  htpb_inB : Mem.inBounds tpblk tpo 8 = true
  htpb_rd : Sem.readVal prog.tags m_init tpb tpo huffCodeCTy.ptr = some (.ptr tb toff)
  htb_blk : m_init.blocks tb = some tblk
  htb_rw : tblk.perm = .rw
  hcap_min : inflateTableMinCap typeCode.toNat ≤ cap
  htb_inB : Mem.inBounds tblk toff (4 * cap) = true
  htb_al : Mem.isAligned tblk toff 2 = true
  htc_bpb : TypedCell prog.tags m_init (.ptr bpb bpo) (.int .u32)
  hbpb_blk : m_init.blocks bpb = some bpblk
  hbpb_rw : bpblk.perm = .rw
  hbpb_inB : Mem.inBounds bpblk bpo 4 = true
  hbpb_rd : Sem.readVal prog.tags m_init bpb bpo (.int .u32) = some (.int .u32 (BitVec.ofNat 32 root0))
  hwb_blk : m_init.blocks wb = some wblk
  hwb_rw : wblk.perm = .rw
  hwb_inB : Mem.inBounds wblk woff (2 * 288) = true
  hwb_al : Mem.isAligned wblk woff 2 = true
  hdisj_tp_bp : DisjointByteRanges tpb tpo 8 bpb bpo 4
  hdisj_tp_tb : DisjointByteRanges tpb tpo 8 tb toff (4 * cap)
  hdisj_tp_wb : DisjointByteRanges tpb tpo 8 wb woff (2 * 288)
  hdisj_bp_tb : DisjointByteRanges bpb bpo 4 tb toff (4 * cap)
  hdisj_bp_wb : DisjointByteRanges bpb bpo 4 wb woff (2 * 288)
  hdisj_tb_wb : DisjointByteRanges tb toff (4 * cap) wb woff (2 * 288)
  hdisj_lb_tp : DisjointByteRanges lb loff (2 * codesVal.toNat) tpb tpo 8
  hdisj_lb_bp : DisjointByteRanges lb loff (2 * codesVal.toNat) bpb bpo 4
  hdisj_lb_tb : DisjointByteRanges lb loff (2 * codesVal.toNat) tb toff (4 * cap)
  hdisj_lb_wb : DisjointByteRanges lb loff (2 * codesVal.toNat) wb woff (2 * 288)
  b_lb : BlockId
  b_le : BlockId
  b_db : BlockId
  b_de : BlockId
  blk_lb : Block
  blk_le : Block
  blk_db : Block
  blk_de : Block
  hfnst : prog.fnStatics "inflate_table" =
    [("dext", b_de, .array (.const_ (.int .u16)) (some 32)),
     ("dbase", b_db, .array (.const_ (.int .u16)) (some 32)),
     ("lext", b_le, .array (.const_ (.int .u16)) (some 31)),
     ("lbase", b_lb, .array (.const_ (.int .u16)) (some 31))]
  hm0_lb : m0.blocks b_lb = some blk_lb
  hro_lb : blk_lb.perm = .ro
  hsz_lb : blk_lb.size = 62
  hrd_lb : ∀ i < 31, ∃ bv : BitVec 16,
    Sem.readVal prog.tags m0 b_lb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 bv) ∧
    bv = BitVec.ofInt 16 inflateTableLbaseVals[i]! ∧ bv.toNat ≤ 258
  hm0_le : m0.blocks b_le = some blk_le
  hro_le : blk_le.perm = .ro
  hsz_le : blk_le.size = 62
  hrd_le : ∀ i < 31, ∃ bv : BitVec 16,
    Sem.readVal prog.tags m0 b_le (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 bv) ∧
    bv = BitVec.ofInt 16 inflateTableLextVals[i]! ∧ 16 ≤ bv.toNat ∧ bv.toNat ≤ 199
  hm0_db : m0.blocks b_db = some blk_db
  hro_db : blk_db.perm = .ro
  hsz_db : blk_db.size = 64
  hrd_db : ∀ i < 32, ∃ bv : BitVec 16,
    Sem.readVal prog.tags m0 b_db (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 bv) ∧
    bv = BitVec.ofInt 16 inflateTableDbaseVals[i]! ∧ bv.toNat ≤ 24577
  hm0_de : m0.blocks b_de = some blk_de
  hro_de : blk_de.perm = .ro
  hsz_de : blk_de.size = 64
  hrd_de : ∀ i < 32, ∃ bv : BitVec 16,
    Sem.readVal prog.tags m0 b_de (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 bv) ∧
    bv = BitVec.ofInt 16 inflateTableDextVals[i]! ∧ 16 ≤ bv.toNat ∧ bv.toNat ≤ 64

private theorem TableCtx.of_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} {args : List Val}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hpre : InflateTablePre prog gEnv m0 os0 m_init os args) :
    ∃ ctx : TableCtx prog gEnv m0 os0 m_init os,
      args = [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
        .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff] := by
  rcases hpre with ⟨hlib, tc, lensPtr, codesVal, tablePtr, bitsPtr, workPtr,
    lb, tpb, bpb, tb, wb, loff, tpo, bpo, toff, woff, tblk, wblk, cap, root0,
    rfl, htc_le, hc0, hc1, hc2, hr0, hr1, hr2, rfl, hread, ⟨lblk, hlb_blk, hlb_al⟩, hlens_rd,
    rfl, htc_tpb, htpb_rd, htb_blk, htb_rw, hcap_min, htb_inB, htb_al,
    rfl, htc_bpb, hbpb_rd, h1_r0, hr0_15,
    rfl, hwrite, hwb_blk, hwb_al,
    hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10⟩
  rcases hread with ⟨lb', loff', lblk', hlp, hlb_blk', hlb_inB', _⟩
  injection hlp with h1 h2; subst h1 h2
  rw [hlb_blk] at hlb_blk'; injection hlb_blk' with hle; subst hle
  rcases hwrite with ⟨wb', woff', wblk', hwp, hwb_blk', hwb_rw', hwb_inB'⟩
  injection hwp with h1 h2; subst h1 h2
  rw [hwb_blk] at hwb_blk'; injection hwb_blk' with hwe; subst hwe
  rcases htc_tpb with ⟨tpb', tpo', tpblk, htpp, htpb_blk, htpb_rw, htpb_inB, htpb_al⟩
  injection htpp with h1 h2; subst h1 h2
  rcases htc_bpb with ⟨bpb', bpo', bpblk, hbpp, hbpb_blk, hbpb_rw, hbpb_inB, hbpb_al⟩
  injection hbpp with h1 h2; subst h1 h2
  have hsz_ptr : sizeofTy prog.tags huffCodeCTy.ptr = 8 := sizeofTy_ptr prog.tags huffCodeCTy
  have hsz_u32 : sizeofTy prog.tags (.int .u32) = 4 := by rw [sizeofTy_int]; rfl
  rcases h.inflate_table_statics_prop with ⟨b_lb, blk_lb, b_le, blk_le, b_db, blk_db, b_de, blk_de,
    hfnst, ⟨hm0_lb, hro_lb, _, hsz_lb, _, _, hrd_lb⟩,
    ⟨hm0_le, hro_le, _, hsz_le, _, _, hrd_le⟩,
    ⟨hm0_db, hro_db, _, hsz_db, _, _, hrd_db⟩,
    ⟨hm0_de, hro_de, _, hsz_de, _, _, hrd_de⟩⟩
  exact ⟨{
    h := h, hlib := hlib, typeCode := tc, codesVal := codesVal,
    lb := lb, tpb := tpb, bpb := bpb, tb := tb, wb := wb,
    loff := loff, tpo := tpo, bpo := bpo, toff := toff, woff := woff,
    lblk := lblk, tpblk := tpblk, bpblk := bpblk, tblk := tblk, wblk := wblk,
    cap := cap, root0 := root0,
    htc_le := htc_le, hcodes0 := hc0, hcodes1 := hc1, hcodes2 := hc2,
    hr0_0 := hr0, hr0_1 := hr1, hr0_2 := hr2, h1_r0 := h1_r0, hr0_15 := hr0_15,
    hlb_blk := hlb_blk, hlb_inB := hlb_inB', hlb_al := hlb_al, hlens_rd := hlens_rd,
    htc_tpb := ⟨tpb, tpo, tpblk, rfl, htpb_blk, htpb_rw, htpb_inB, htpb_al⟩,
    htpb_blk := htpb_blk, htpb_rw := htpb_rw, htpb_inB := hsz_ptr ▸ htpb_inB, htpb_rd := htpb_rd,
    htb_blk := htb_blk, htb_rw := htb_rw, hcap_min := hcap_min, htb_inB := htb_inB, htb_al := htb_al,
    htc_bpb := ⟨bpb, bpo, bpblk, rfl, hbpb_blk, hbpb_rw, hbpb_inB, hbpb_al⟩,
    hbpb_blk := hbpb_blk, hbpb_rw := hbpb_rw, hbpb_inB := hsz_u32 ▸ hbpb_inB, hbpb_rd := hbpb_rd,
    hwb_blk := hwb_blk, hwb_rw := hwb_rw', hwb_inB := hwb_inB', hwb_al := hwb_al,
    hdisj_tp_bp := hd1, hdisj_tp_tb := hd2, hdisj_tp_wb := hd3,
    hdisj_bp_tb := hd4, hdisj_bp_wb := hd5, hdisj_tb_wb := hd6,
    hdisj_lb_tp := hd7, hdisj_lb_bp := hd8, hdisj_lb_tb := hd9, hdisj_lb_wb := hd10,
    b_lb := b_lb, b_le := b_le, b_db := b_db, b_de := b_de,
    blk_lb := blk_lb, blk_le := blk_le, blk_db := blk_db, blk_de := blk_de,
    hfnst := hfnst,
    hm0_lb := hm0_lb, hro_lb := hro_lb, hsz_lb := hsz_lb, hrd_lb := hrd_lb,
    hm0_le := hm0_le, hro_le := hro_le, hsz_le := hsz_le, hrd_le := hrd_le,
    hm0_db := hm0_db, hro_db := hro_db, hsz_db := hsz_db, hrd_db := hrd_db,
    hm0_de := hm0_de, hro_de := hro_de, hsz_de := hsz_de, hrd_de := hrd_de
  }, rfl⟩

namespace TableCtx

variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m_init : Mem} {os : OSState}

private abbrev mutRanges (ctx : TableCtx prog gEnv m0 os0 m_init os) :
    List (BlockId × Nat × Nat) :=
  inflateTableMutRanges ctx.tpb ctx.bpb ctx.tb ctx.wb ctx.tpo ctx.bpo ctx.toff ctx.woff ctx.cap

private noncomputable def f (ctx : TableCtx prog gEnv m0 os0 m_init os) : Nat → Nat :=
  lenFn prog.tags m_init ctx.lb ctx.loff ctx.codesVal.toNat

private theorem codes_bounds (ctx : TableCtx prog gEnv m0 os0 m_init os) :
    1 ≤ ctx.codesVal.toNat ∧ ctx.codesVal.toNat ≤ 286 := by
  have hle := ctx.htc_le
  rcases (by omega : ctx.typeCode.toNat = 0 ∨ ctx.typeCode.toNat = 1 ∨ ctx.typeCode.toNat = 2) with
    h0 | h1 | h2
  · have := ctx.hcodes0 h0; omega
  · exact ctx.hcodes1 h1
  · have := ctx.hcodes2 h2; omega

private theorem cap_ge_400 (ctx : TableCtx prog gEnv m0 os0 m_init os) : 400 ≤ ctx.cap := by
  have hle := ctx.htc_le
  have hmin := ctx.hcap_min
  rcases (by omega : ctx.typeCode.toNat = 0 ∨ ctx.typeCode.toNat = 1 ∨ ctx.typeCode.toNat = 2) with
    h0 | h1 | h2
  · rw [h0] at hmin; simp only [inflateTableMinCap] at hmin; omega
  · rw [h1] at hmin; simp only [inflateTableMinCap] at hmin; omega
  · rw [h2] at hmin; simp only [inflateTableMinCap] at hmin; omega

private theorem f_spec (ctx : TableCtx prog gEnv m0 os0 m_init os) {i : Nat}
    (hi : i < ctx.codesVal.toNat) :
    Sem.readVal prog.tags m_init ctx.lb (Int64.ofInt (ctx.loff.toInt + 2 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (ctx.f i))) ∧
    ctx.f i ≤ (if ctx.typeCode.toNat = 0 then 7 else 15) := by
  obtain ⟨v, hrd, hle⟩ := ctx.hlens_rd i hi
  have hf_eq : ctx.f i = v.toNat := by
    unfold f lenFn; simp only [hi, ↓reduceIte]; rw [hrd]
    rfl
  rw [hf_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact ⟨hrd, hle⟩

private theorem arraySlice_tb_init (ctx : TableCtx prog gEnv m0 os0 m_init os) :
    ArraySlice prog.tags m_init ctx.tb ctx.toff codeCTy ctx.cap true := by
  refine ⟨by rw [sizeofTy_codeCTy]; omega, by rw [alignofTy_codeCTy]; omega,
    by rw [sizeofTy_codeCTy, alignofTy_codeCTy]; decide,
    ⟨ctx.tblk, ctx.htb_blk, fun _ => ctx.htb_rw, ?_, ?_⟩⟩
  · rw [sizeofTy_codeCTy, Nat.mul_comm]; exact ctx.htb_inB
  · rw [alignofTy_codeCTy]; exact ctx.htb_al

private theorem arraySlice_wb_init (ctx : TableCtx prog gEnv m0 os0 m_init os) :
    ArraySlice prog.tags m_init ctx.wb ctx.woff (.int .u16) 288 true := by
  have hsz2 : sizeofTy prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  have hal2 : alignofTy prog.tags (.int .u16) = 2 := by rw [alignofTy_int]; rfl
  refine ⟨by omega, by omega, by rw [hsz2, hal2]; decide,
    ⟨ctx.wblk, ctx.hwb_blk, fun _ => ctx.hwb_rw, ?_, ?_⟩⟩
  · rw [hsz2, Nat.mul_comm]; exact ctx.hwb_inB
  · rw [hal2]; exact ctx.hwb_al

private theorem arraySlice_lb_init (ctx : TableCtx prog gEnv m0 os0 m_init os) :
    ArraySlice prog.tags m_init ctx.lb ctx.loff (.int .u16) ctx.codesVal.toNat false := by
  have hsz2 : sizeofTy prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  have hal2 : alignofTy prog.tags (.int .u16) = 2 := by rw [alignofTy_int]; rfl
  refine ⟨by omega, by omega, by rw [hsz2, hal2]; decide,
    ⟨ctx.lblk, ctx.hlb_blk, (fun h => by cases h), ?_, ?_⟩⟩
  · rw [hsz2, Nat.mul_comm]; exact ctx.hlb_inB
  · rw [hal2]; exact ctx.hlb_al

private theorem mutRanges_rw (ctx : TableCtx prog gEnv m0 os0 m_init os) :
    ∀ b, TouchesBlock ctx.mutRanges b → ∃ blk, m_init.blocks b = some blk ∧ blk.perm = .rw := by
  intro b ⟨r, hr, hrb⟩
  simp only [mutRanges, inflateTableMutRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> dsimp only at hrb <;> subst hrb
  · exact ⟨ctx.tpblk, ctx.htpb_blk, ctx.htpb_rw⟩
  · exact ⟨ctx.bpblk, ctx.hbpb_blk, ctx.hbpb_rw⟩
  · exact ⟨ctx.tblk, ctx.htb_blk, ctx.htb_rw⟩
  · exact ⟨ctx.wblk, ctx.hwb_blk, ctx.hwb_rw⟩

private theorem m_init_ro_static (ctx : TableCtx prog gEnv m0 os0 m_init os)
    {b : BlockId} {blk : Block} (hm0 : m0.blocks b = some blk) (hsz : blk.size ≠ 4) :
    m_init.blocks b = some blk :=
  BaseInv.global_block_eq_of_m0_size_ne ctx.h.base ctx.hlib.2.2 hm0 hsz

private theorem libGlobalsOk_of_exit (ctx : TableCtx prog gEnv m0 os0 m_init os) {m_ret : Mem}
    (heff : LocalEffect m_init m_ret os os ctx.mutRanges (fun _ => False) (fun _ => False) (fun _ => False)) :
    LibGlobalsOk prog gEnv m0 os0 m_ret os :=
  localEffect_preserves_libGlobalsOk ctx.hlib heff fun b htm => by
    rcases htm with ht | hf
    · exact ctx.mutRanges_rw b ht
    · exact False.elim hf

private theorem post_common_of_exit (ctx : TableCtx prog gEnv m0 os0 m_init os) {m_ret : Mem}
    (heff : LocalEffect m_init m_ret os os ctx.mutRanges (fun _ => False) (fun _ => False) (fun _ => False)) :
    LibGlobalsOk prog gEnv m0 os0 m_ret os ∧
    FramePreserved m_init m_ret (fun b => b = ctx.tpb ∨ b = ctx.bpb ∨ b = ctx.tb ∨ b = ctx.wb) ∧
    StackPostPreserved m_init m_ret (fun b => b = ctx.tpb ∨ b = ctx.bpb ∨ b = ctx.tb ∨ b = ctx.wb) ∧
    (∀ b ∈ [ctx.tpb, ctx.bpb, ctx.tb, ctx.wb], ∀ (off : Nat) (v : UInt8),
      ((b = ctx.tpb → (off : Int) < ctx.tpo.toInt ∨ ctx.tpo.toInt + 8 ≤ (off : Int)) ∧
       (b = ctx.bpb → (off : Int) < ctx.bpo.toInt ∨ ctx.bpo.toInt + 4 ≤ (off : Int)) ∧
       (b = ctx.tb → (off : Int) < ctx.toff.toInt ∨ ctx.toff.toInt + 4 * ctx.cap ≤ (off : Int)) ∧
       (b = ctx.wb → (off : Int) < ctx.woff.toInt ∨ ctx.woff.toInt + 2 * 288 ≤ (off : Int))) →
      (∃ blk, m_init.blocks b = some blk ∧ blk.bytes off = .byte v) →
      ∃ blk', m_ret.blocks b = some blk' ∧ blk'.bytes off = .byte v) := by
  have hcov : ∀ b, (TouchesBlock ctx.mutRanges b ∨ False) →
      b = ctx.tpb ∨ b = ctx.bpb ∨ b = ctx.tb ∨ b = ctx.wb := by
    intro b htm
    rcases htm with ⟨r, hr, hrb⟩ | hf
    · simp only [mutRanges, inflateTableMutRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> dsimp only at hrb <;> subst hrb <;> simp
    · exact False.elim hf
  refine ⟨ctx.libGlobalsOk_of_exit heff,
    localEffect_to_framePreserved heff hcov,
    LocalEffect.to_stackPostPreserved heff hcov, ?_⟩
  intro b hb off v hout ⟨blk, hblk, hbyte⟩
  have hni : ¬ InMutRanges ctx.mutRanges b off := by
    intro ⟨r, hr, hrb, hlo, hhi⟩
    simp only [mutRanges, inflateTableMutRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> dsimp only at hrb hlo hhi <;> subst hrb
    · have h0 := (inBounds_iff.mp ctx.htpb_inB).1; have := hout.1 rfl; omega
    · have h0 := (inBounds_iff.mp ctx.hbpb_inB).1; have := hout.2.1 rfl; omega
    · have h0 := (inBounds_iff.mp ctx.htb_inB).1; have := hout.2.2.1 rfl; omega
    · have h0 := (inBounds_iff.mp ctx.hwb_inB).1; have := hout.2.2.2 rfl; omega
  have ht : TouchesBlock ctx.mutRanges b := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact mem_mutRanges_tpb.1
    · exact mem_mutRanges_bpb.1
    · exact (mem_mutRanges_tb (lo := ctx.toff.toInt.toNat) (hi := ctx.toff.toInt.toNat) (Nat.le_refl _) (by omega)).1
    · exact (mem_mutRanges_wb (lo := ctx.woff.toInt.toNat) (hi := ctx.woff.toInt.toNat) (Nat.le_refl _) (by omega)).1
  obtain ⟨blk', hblk', _, hbytes⟩ := heff.2.2.2.1 b blk hblk (Or.inl ht) id
  exact ⟨blk', hblk', (hbytes id off hni).trans hbyte⟩

private theorem post_err_of_exit (ctx : TableCtx prog gEnv m0 os0 m_init os) {m_ret : Mem}
    {r : BitVec 32} (hr : r.toInt = -1 ∨ r.toInt = 1)
    (heff : LocalEffect m_init m_ret os os ctx.mutRanges (fun _ => False) (fun _ => False) (fun _ => False))
    (htp_eq : Sem.readVal prog.tags m_ret ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff))
    (hbp_eq : Sem.readVal prog.tags m_ret ctx.bpb ctx.bpo (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ctx.root0))) :
    FrozenInflateTablePost prog gEnv m0 os0 m_init os
      [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
       .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
      (.int .i32 r) m_ret os := by
  obtain ⟨hlib', hfp, hsp, hout⟩ := ctx.post_common_of_exit heff
  refine ⟨⟨rfl, hlib', r, rfl, by rcases hr with h | h <;> simp [h],
    ctx.typeCode, ctx.codesVal, .ptr ctx.lb ctx.loff, .ptr ctx.tpb ctx.tpo,
    .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff,
    ctx.lb, ctx.tpb, ctx.bpb, ctx.tb, ctx.wb, ctx.loff, ctx.tpo, ctx.bpo, ctx.toff, ctx.woff,
    ctx.cap, ctx.root0, rfl, rfl, rfl, rfl, ctx.htpb_rd, ctx.hbpb_rd, rfl, hfp, hsp, hout,
    fun _ => ⟨htp_eq.trans ctx.htpb_rd.symm, hbp_eq.trans ctx.hbpb_rd.symm⟩,
    fun h0 => by rcases hr with h | h <;> omega⟩,
    ctx.typeCode, .ptr ctx.lb ctx.loff, ctx.codesVal, .ptr ctx.tpb ctx.tpo,
    .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff,
    ctx.tpb, ctx.bpb, ctx.tb, ctx.wb, ctx.tpo, ctx.bpo, ctx.toff, ctx.woff, ctx.cap,
    rfl, rfl, ctx.htpb_rd, rfl, rfl, ctx.hcap_min, heff⟩

private theorem post_ok_of_exit (ctx : TableCtx prog gEnv m0 os0 m_init os) {m_ret : Mem}
    {newOff : Int64} {root' used : Nat}
    (heff : LocalEffect m_init m_ret os os ctx.mutRanges (fun _ => False) (fun _ => False) (fun _ => False))
    (htp : Sem.readVal prog.tags m_ret ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb newOff))
    (hbp : Sem.readVal prog.tags m_ret ctx.bpb ctx.bpo (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 root')))
    (hnewOff : newOff.toInt = ctx.toff.toInt + 4 * used)
    (h1r : 1 ≤ root') (hr0 : root' ≤ ctx.root0) (hr15 : root' ≤ 15)
    (hpow : 2 ^ root' ≤ used) (hcap : used ≤ ctx.cap)
    (hc0 : ctx.typeCode.toNat = 0 → used ≤ 128)
    (hc1 : ctx.typeCode.toNat = 1 → used ≤ 1332)
    (hc2 : ctx.typeCode.toNat = 2 → used ≤ 400)
    (hslots : ∀ i < used, SlotValid prog.tags m_ret ctx.tb ctx.toff root' used (decide (ctx.typeCode.toNat = 2)) i) :
    FrozenInflateTablePost prog gEnv m0 os0 m_init os
      [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
       .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
      (.int .i32 0) m_ret os := by
  obtain ⟨hlib', hfp, hsp, hout⟩ := ctx.post_common_of_exit heff
  have hu1732 : used ≤ 1732 := by
    have hle := ctx.htc_le
    rcases (by omega : ctx.typeCode.toNat = 0 ∨ ctx.typeCode.toNat = 1 ∨ ctx.typeCode.toNat = 2) with
      h0 | h1 | h2
    · have := hc0 h0; omega
    · have := hc1 h1; omega
    · have := hc2 h2; omega
  have hctv : CodeTableValid prog.tags m_ret (.ptr ctx.tb ctx.toff) root' used (decide (ctx.typeCode.toNat = 2)) := by
    obtain ⟨tblk', htb', hmeta, _⟩ := heff.2.2.2.1 ctx.tb ctx.tblk ctx.htb_blk
      (Or.inl (mem_mutRanges_tb (lo := ctx.toff.toInt.toNat) (hi := ctx.toff.toInt.toNat)
        (Nat.le_refl _) (by omega)).1) id
    have hinB := inBounds_iff.mp ctx.htb_inB
    have hin' : Mem.inBounds tblk' ctx.toff (4 * used) = true :=
      inBounds_iff.mpr ⟨hinB.1, by rw [hmeta.1]; omega⟩
    have hal' : Mem.isAligned tblk' ctx.toff 2 = true := by
      simpa [Mem.isAligned, hmeta.2.2.2.2] using ctx.htb_al
    exact ⟨h1r, hr15, hpow, hu1732, ctx.tb, ctx.toff, tblk', rfl, htb', hin', hal', hslots⟩
  refine ⟨⟨rfl, hlib', 0, rfl, Or.inl rfl,
    ctx.typeCode, ctx.codesVal, .ptr ctx.lb ctx.loff, .ptr ctx.tpb ctx.tpo,
    .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff,
    ctx.lb, ctx.tpb, ctx.bpb, ctx.tb, ctx.wb, ctx.loff, ctx.tpo, ctx.bpo, ctx.toff, ctx.woff,
    ctx.cap, ctx.root0, rfl, rfl, rfl, rfl, ctx.htpb_rd, ctx.hbpb_rd, rfl, hfp, hsp, hout,
    fun hne => False.elim (hne rfl),
    fun _ => ⟨newOff, root', used, htp, hbp, hnewOff, h1r, hr0, hr15, hpow, hcap,
      fun h0 _ _ => hc0 h0, hc1, hc2, hctv⟩⟩,
    ctx.typeCode, .ptr ctx.lb ctx.loff, ctx.codesVal, .ptr ctx.tpb ctx.tpo,
    .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff,
    ctx.tpb, ctx.bpb, ctx.tb, ctx.wb, ctx.tpo, ctx.bpo, ctx.toff, ctx.woff, ctx.cap,
    rfl, rfl, ctx.htpb_rd, rfl, rfl, ctx.hcap_min, heff⟩

end TableCtx

/-- Stack-allocated frame of `inflate_table` (`here`, `count[16]`, `offs[16]`). -/
private structure TableFrame {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (ctx : TableCtx prog gEnv m0 os0 m_init os) where
  hereBid : BlockId
  countBid : BlockId
  offsBid : BlockId
  m_base : Mem
  hslot : StackSlotExt [offsBid, countBid, hereBid] m_init m_base
  hhere_ne_count : hereBid ≠ countBid
  hhere_ne_offs : hereBid ≠ offsBid
  hcount_ne_offs : countBid ≠ offsBid
  hhere_init : StructAt prog.tags m_base hereBid 0 codeCTySchema true FieldVals.empty
  hcount_init : ArraySlice prog.tags m_base countBid 0 (.int .u16) 16 true
  hoffs_init : ArraySlice prog.tags m_base offsBid 0 (.int .u16) 16 true

namespace TableFrame

variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m_init : Mem} {os : OSState}
  {ctx : TableCtx prog gEnv m0 os0 m_init os}

private abbrev stkSet (fr : TableFrame ctx) : BlockId → Prop :=
  fun b => b = fr.hereBid ∨ b = fr.countBid ∨ b = fr.offsBid

private abbrev eff (fr : TableFrame ctx) (m : Mem) : Prop :=
  LocalEffect fr.m_base m os os ctx.mutRanges fr.stkSet (fun _ => False) (fun _ => False)

private theorem not_stk_of_init_some (fr : TableFrame ctx) {b : BlockId} {blk : Block}
    (hb : m_init.blocks b = some blk) : ¬ fr.stkSet b := by
  intro hm
  have hmem : b ∈ ([fr.offsBid, fr.countBid, fr.hereBid] : List BlockId) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hm with rfl | rfl | rfl <;> simp
  exact fr.hslot.not_mem_of_some hb hmem

private theorem eff_refl (fr : TableFrame ctx) : fr.eff fr.m_base :=
  (LocalEffect.refl fr.m_base os).mono (fun _ _ h => False.elim (inMutRanges_nil _ _ h))
    (fun _ h => False.elim (touchesBlock_nil _ h)) (fun _ h => False.elim h) (fun _ h => False.elim h)

private theorem to_exit_eff (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) :
    LocalEffect m_init (m.freeStack [fr.offsBid, fr.countBid, fr.hereBid]) os os
      ctx.mutRanges (fun _ => False) (fun _ => False) (fun _ => False) :=
  freeStack_three_localEffect fr.hslot heff

private theorem arraySlice_tb (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) :
    ArraySlice prog.tags m ctx.tb ctx.toff codeCTy ctx.cap true :=
  arraySlice_of_localEffect heff
    (ctx.arraySlice_tb_init.of_blocks_eq (fr.hslot.agree ctx.tb (fr.hslot.not_mem_of_some ctx.htb_blk)))

private theorem arraySlice_wb (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) :
    ArraySlice prog.tags m ctx.wb ctx.woff (.int .u16) 288 true :=
  arraySlice_of_localEffect heff
    (ctx.arraySlice_wb_init.of_blocks_eq (fr.hslot.agree ctx.wb (fr.hslot.not_mem_of_some ctx.hwb_blk)))

private theorem arraySlice_lb (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) :
    ArraySlice prog.tags m ctx.lb ctx.loff (.int .u16) ctx.codesVal.toNat false :=
  arraySlice_of_localEffect heff
    (ctx.arraySlice_lb_init.of_blocks_eq (fr.hslot.agree ctx.lb (fr.hslot.not_mem_of_some ctx.hlb_blk)))

private theorem arraySlice_count (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) :
    ArraySlice prog.tags m fr.countBid 0 (.int .u16) 16 true :=
  arraySlice_of_localEffect heff fr.hcount_init

private theorem arraySlice_offs (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) :
    ArraySlice prog.tags m fr.offsBid 0 (.int .u16) 16 true :=
  arraySlice_of_localEffect heff fr.hoffs_init

private theorem typedCell_tpb (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) :
    TypedCell prog.tags m (.ptr ctx.tpb ctx.tpo) huffCodeCTy.ptr :=
  typedCell_of_localEffect heff (fr.hslot.typedCell ctx.htc_tpb)

private theorem typedCell_bpb (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) :
    TypedCell prog.tags m (.ptr ctx.bpb ctx.bpo) (.int .u32) :=
  typedCell_of_localEffect heff (fr.hslot.typedCell ctx.htc_bpb)

private theorem read_lens (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) {i : Nat}
    (hi : i < ctx.codesVal.toNat) :
    Sem.readVal prog.tags m ctx.lb (Int64.ofInt (ctx.loff.toInt + 2 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (ctx.f i))) := by
  have hbase_lb : fr.m_base.blocks ctx.lb = some ctx.lblk := fr.hslot.blocks_eq_of_some ctx.hlb_blk
  have hsz2 : sizeofTy prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  have hinB := inBounds_iff.mp ctx.hlb_inB
  have hszlt := ctx.lblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have ho : (Int64.ofInt (ctx.loff.toInt + 2 * (i : Int))).toInt = ctx.loff.toInt + 2 * (i : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  have hdisj : ∀ k, (Int64.ofInt (ctx.loff.toInt + 2 * (i : Int))).toInt.toNat ≤ k →
      k < (Int64.ofInt (ctx.loff.toInt + 2 * (i : Int))).toInt.toNat + sizeofTy prog.tags (.int .u16) →
      ¬ InMutRanges ctx.mutRanges ctx.lb k := by
    intro k hk1 hk2 ⟨r, hr, hrb, hlo, hhi⟩
    simp only [TableCtx.mutRanges, inflateTableMutRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> dsimp only at hrb hlo hhi
    · rcases ctx.hdisj_lb_tp with hne | h1 | h2
      · exact hne hrb.symm
      · have := (inBounds_iff.mp ctx.htpb_inB).1; omega
      · have := (inBounds_iff.mp ctx.htpb_inB).1; omega
    · rcases ctx.hdisj_lb_bp with hne | h1 | h2
      · exact hne hrb.symm
      · have := (inBounds_iff.mp ctx.hbpb_inB).1; omega
      · have := (inBounds_iff.mp ctx.hbpb_inB).1; omega
    · rcases ctx.hdisj_lb_tb with hne | h1 | h2
      · exact hne hrb.symm
      · have := (inBounds_iff.mp ctx.htb_inB).1; omega
      · have := (inBounds_iff.mp ctx.htb_inB).1; omega
    · rcases ctx.hdisj_lb_wb with hne | h1 | h2
      · exact hne hrb.symm
      · have := (inBounds_iff.mp ctx.hwb_inB).1; omega
      · have := (inBounds_iff.mp ctx.hwb_inB).1; omega
  have heq := readVal_eq_of_localEffect_disj heff hbase_lb (fr.not_stk_of_init_some ctx.hlb_blk)
    (by omega) (by rw [hsz2]; omega) hdisj
  rw [heq, readVal_eq_of_blocks_eq prog.tags (fr.hslot.agree ctx.lb (fr.hslot.not_mem_of_some ctx.hlb_blk))]
  exact (ctx.f_spec hi).1

private theorem blocks_eq_ro_static (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m)
    {b : BlockId} {blk : Block} (hm0 : m0.blocks b = some blk) (hro : blk.perm = .ro) (hsz : blk.size ≠ 4) :
    m.blocks b = some blk := by
  have hmi : m_init.blocks b = some blk := ctx.m_init_ro_static hm0 hsz
  have hmb : fr.m_base.blocks b = some blk := fr.hslot.blocks_eq_of_some hmi
  have hnt : ¬ TouchesBlock ctx.mutRanges b := by
    intro ht
    obtain ⟨blk', hb', hrw⟩ := ctx.mutRanges_rw b ht
    rw [hmi] at hb'; cases hb'; rw [hro] at hrw; cases hrw
  exact (heff.2.2.1 b (by simp [hmb]) hnt (fr.not_stk_of_init_some hmi) id).trans hmb

private theorem read_lbase (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) {i : Nat} (hi : i < 31) :
    m.blocks ctx.b_lb = some ctx.blk_lb ∧
    ∃ bv : BitVec 16,
      Sem.readVal prog.tags m ctx.b_lb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 bv) ∧
      bv = BitVec.ofInt 16 inflateTableLbaseVals[i]! ∧ bv.toNat ≤ 258 := by
  have hb := fr.blocks_eq_ro_static heff ctx.hm0_lb ctx.hro_lb (by rw [ctx.hsz_lb]; omega)
  obtain ⟨bv, hrd, h1, h2⟩ := ctx.hrd_lb i hi
  exact ⟨hb, bv, by rw [readVal_eq_of_blocks_eq prog.tags (hb.trans ctx.hm0_lb.symm)]; exact hrd, h1, h2⟩

private theorem read_lext (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) {i : Nat} (hi : i < 31) :
    m.blocks ctx.b_le = some ctx.blk_le ∧
    ∃ bv : BitVec 16,
      Sem.readVal prog.tags m ctx.b_le (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 bv) ∧
      bv = BitVec.ofInt 16 inflateTableLextVals[i]! ∧ 16 ≤ bv.toNat ∧ bv.toNat ≤ 199 := by
  have hb := fr.blocks_eq_ro_static heff ctx.hm0_le ctx.hro_le (by rw [ctx.hsz_le]; omega)
  obtain ⟨bv, hrd, h1, h2, h3⟩ := ctx.hrd_le i hi
  exact ⟨hb, bv, by rw [readVal_eq_of_blocks_eq prog.tags (hb.trans ctx.hm0_le.symm)]; exact hrd, h1, h2, h3⟩

private theorem read_dbase (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) {i : Nat} (hi : i < 32) :
    m.blocks ctx.b_db = some ctx.blk_db ∧
    ∃ bv : BitVec 16,
      Sem.readVal prog.tags m ctx.b_db (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 bv) ∧
      bv = BitVec.ofInt 16 inflateTableDbaseVals[i]! ∧ bv.toNat ≤ 24577 := by
  have hb := fr.blocks_eq_ro_static heff ctx.hm0_db ctx.hro_db (by rw [ctx.hsz_db]; omega)
  obtain ⟨bv, hrd, h1, h2⟩ := ctx.hrd_db i hi
  exact ⟨hb, bv, by rw [readVal_eq_of_blocks_eq prog.tags (hb.trans ctx.hm0_db.symm)]; exact hrd, h1, h2⟩

private theorem read_dext (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) {i : Nat} (hi : i < 32) :
    m.blocks ctx.b_de = some ctx.blk_de ∧
    ∃ bv : BitVec 16,
      Sem.readVal prog.tags m ctx.b_de (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 bv) ∧
      bv = BitVec.ofInt 16 inflateTableDextVals[i]! ∧ 16 ≤ bv.toNat ∧ bv.toNat ≤ 64 := by
  have hb := fr.blocks_eq_ro_static heff ctx.hm0_de ctx.hro_de (by rw [ctx.hsz_de]; omega)
  obtain ⟨bv, hrd, h1, h2, h3⟩ := ctx.hrd_de i hi
  exact ⟨hb, bv, by rw [readVal_eq_of_blocks_eq prog.tags (hb.trans ctx.hm0_de.symm)]; exact hrd, h1, h2, h3⟩

end TableFrame

/-- Register payload for all 18 local register variables of `inflate_table`. -/
private structure TableRegVals where
  v_len : Val := .undef
  v_sym : Val := .undef
  v_min : Val := .undef
  v_max : Val := .undef
  v_root : Val := .undef
  v_curr : Val := .undef
  v_drop : Val := .undef
  v_left : Val := .undef
  v_used : Val := .undef
  v_huff : Val := .undef
  v_incr : Val := .undef
  v_fill : Val := .undef
  v_low : Val := .undef
  v_mask : Val := .undef
  v_next : Val := .undef
  v_base : Val := .null
  v_extra : Val := .null
  v_match : Val := .int .u32 0

private abbrev mkTableRegs (tc : BitVec 32) (lb : BlockId) (loff : Int64) (codesVal : BitVec 32)
    (tpb : BlockId) (tpo : Int64) (bpb : BlockId) (bpo : Int64) (wb : BlockId) (woff : Int64)
    (rv : TableRegVals) : RegEnv :=
  [("match", rv.v_match, .int .u32),
   ("extra", rv.v_extra, .ptr (.const_ (.int .u16))),
   ("base", rv.v_base, .ptr (.const_ (.int .u16))),
   ("next", rv.v_next, .ptr codeCTy),
   ("mask", rv.v_mask, .int .u32),
   ("low", rv.v_low, .int .u32),
   ("fill", rv.v_fill, .int .u32),
   ("incr", rv.v_incr, .int .u32),
   ("huff", rv.v_huff, .int .u32),
   ("used", rv.v_used, .int .u32),
   ("left", rv.v_left, .int .i32),
   ("drop", rv.v_drop, .int .u32),
   ("curr", rv.v_curr, .int .u32),
   ("root", rv.v_root, .int .u32),
   ("max", rv.v_max, .int .u32),
   ("min", rv.v_min, .int .u32),
   ("sym", rv.v_sym, .int .u32),
   ("len", rv.v_len, .int .u32),
   ("work", .ptr wb woff, .ptr (.int .u16)),
   ("bits", .ptr bpb bpo, .ptr (.int .u32)),
   ("table", .ptr tpb tpo, .ptr (.ptr codeCTy)),
   ("codes", .int .u32 codesVal, .int .u32),
   ("lens", .ptr lb loff, .ptr (.int .u16)),
   ("type", .int .u32 tc, codetypeTy)]

private abbrev mkTableStack (hereBid countBid offsBid : BlockId) : Env :=
  [("offs", offsBid, .array (.int .u16) (some 16)),
   ("count", countBid, .array (.int .u16) (some 16)),
   ("here", hereBid, codeCTy)]

/-- `FrozenCallSpec.of_vcFn_local` framing obligations for `inflate_table`. -/
private theorem frozenInflateTablePost_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_in m1 m2 : Mem} {os_in os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hp : FrozenInflateTablePost prog gEnv m0 os0 m_in os_in args rv m1 os') :
    FrozenInflateTablePost prog gEnv m0 os0 m_in os_in args rv m2 os' := by
  rcases hp with ⟨⟨hos, hlib, r, hret, hr, tc, cv, lp, tp, bp, wp, lb, tpb, bpb, tb, wb,
    loff, tpo, bpo, toff, woff, cap, root0, hargs, hlp, htp, hbp, htp_rd, hbp_rd, hwp,
    hfp, hsp, hout, herr, hok⟩,
    tc2, lp2, cv2, tp2, bp2, wp2, tpb2, bpb2, tb2, wb2, tpo2, bpo2, toff2, woff2, cap2,
    hargs2, htp2, htp_rd2, hbp2, hwp2, hcap2, heff⟩
  have hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os' := by
    rcases hlib with ⟨hall, hnon, hbase⟩
    obtain ⟨eb, heb, hrest⟩ := hbase.errnoValid
    exact ⟨hall, hnon, fun b hm0 hne => (hblks b).trans (hbase.roGlobals b hm0 hne),
      hbase.errnoBlkEq, ⟨eb, (hblks _).trans heb, hrest⟩,
      fun _ hf => False.elim hf, fun _ _ hf => False.elim hf⟩
  refine ⟨⟨hos, hlib2, r, hret, hr, tc, cv, lp, tp, bp, wp, lb, tpb, bpb, tb, wb,
    loff, tpo, bpo, toff, woff, cap, root0, hargs, hlp, htp, hbp, htp_rd, hbp_rd, hwp,
    ⟨fun b hs hna => (hblks b).trans (hfp.1 b hs hna),
     fun b blk hn hs hna => hfp.2 b blk hn ((hblks b).symm.trans hs) hna⟩,
    ⟨Nat.le_trans hsp.1 hle, fun b blk hb hk =>
      ⟨fun hnm => (hblks b).trans ((hsp.2 b blk hb hk).1 hnm),
       let ⟨blk', hb', hk'⟩ := (hsp.2 b blk hb hk).2; ⟨blk', (hblks b).trans hb', hk'⟩⟩⟩,
    fun b hb off v ho hex =>
      let ⟨blk', hblk', hby⟩ := hout b hb off v ho hex
      ⟨blk', (hblks b).trans hblk', hby⟩,
    fun hne => by
      obtain ⟨e1, e2⟩ := herr hne
      exact ⟨(readVal_eq_of_blocks_eq prog.tags (hblks tpb) tpo _).trans e1,
             (readVal_eq_of_blocks_eq prog.tags (hblks bpb) bpo _).trans e2⟩,
    fun h0 => by
      obtain ⟨no, r', u, r1, r2, hno, h1, h2, h3, h4, h5, h6, h7, h8, hctv⟩ := hok h0
      exact ⟨no, r', u,
        (readVal_eq_of_blocks_eq prog.tags (hblks tpb) tpo _).trans r1,
        (readVal_eq_of_blocks_eq prog.tags (hblks bpb) bpo _).trans r2,
        hno, h1, h2, h3, h4, h5, h6, h7, h8,
        CodeTableValid.congr_block rfl (hblks tb) hctv⟩⟩,
    tc2, lp2, cv2, tp2, bp2, wp2, tpb2, bpb2, tb2, wb2, tpo2, bpo2, toff2, woff2, cap2,
    hargs2, htp2, htp_rd2, hbp2, hwp2, hcap2, heff.post_ext hle hblks⟩

private theorem inflateTablePre_stackSlotExt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hpre : InflateTablePre prog gEnv m0 os0 m_clean os args) :
    InflateTablePre prog gEnv m0 os0 m os args := by
  rcases hpre with ⟨hlib, tc, lp, cv, tp, bp, wp, lb, tpb, bpb, tb, wb,
    loff, tpo, bpo, toff, woff, tblk, wblk, cap, root0,
    rfl, htc, hc0, hc1, hc2, hr0, hr1, hr2, rfl, hread, ⟨lblk, hlb, hlb_al⟩, hlens,
    rfl, htc_tp, htp_rd, htb, htb_rw, hcap_min, htb_inB, htb_al,
    rfl, htc_bp, hbp_rd, h1r, hr15, rfl, hwrite, hwb, hwb_al, hd⟩
  have htp_some : (m_clean.blocks tpb).isSome = true := by
    rcases htc_tp with ⟨_, _, blk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; simp [hb]
  have hbp_some : (m_clean.blocks bpb).isSome = true := by
    rcases htc_bp with ⟨_, _, blk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; simp [hb]
  refine ⟨hslot.libGlobalsOk hlib, tc, .ptr lb loff, cv, .ptr tpb tpo, .ptr bpb bpo, .ptr wb woff,
    lb, tpb, bpb, tb, wb, loff, tpo, bpo, toff, woff, tblk, wblk, cap, root0,
    rfl, htc, hc0, hc1, hc2, hr0, hr1, hr2, rfl, hslot.readable hread,
    ⟨lblk, hslot.blocks_eq_of_some hlb, hlb_al⟩,
    fun i hi => let ⟨v, hrd, hle⟩ := hlens i hi; ⟨v, hslot.readVal_of_some (by simp [hlb]) hrd, hle⟩,
    rfl, hslot.typedCell htc_tp, hslot.readVal_of_some htp_some htp_rd,
    hslot.blocks_eq_of_some htb, htb_rw, hcap_min, htb_inB, htb_al,
    rfl, hslot.typedCell htc_bp, hslot.readVal_of_some hbp_some hbp_rd, h1r, hr15,
    rfl, hslot.writable hwrite, hslot.blocks_eq_of_some hwb, hwb_al, hd⟩

private theorem frozenInflateTablePost_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hpre : InflateTablePre prog gEnv m0 os0 m_clean os args)
    (hpost : FrozenInflateTablePost prog gEnv m0 os0 m os args rv m_after os') :
    m.nextBlock ≤ m_after.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m_after.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m_after.blocks b = some blk' ∧ blk'.kind = .stack) := by
  rcases hpre with ⟨_, tc0, lp0, cv0, tp0, bp0, wp0, lb0, tpb0, bpb0, tb0, wb0,
    loff0, tpo0, bpo0, toff0, woff0, tblk0, wblk0, cap0, root0,
    hargs0, _, _, _, _, _, _, _, _, _, _, _, htp0, htc_tp0, htp_rd0, htb0, _, _, _, _,
    hbp0, htc_bp0, _, _, _, hwp0, _, hwb0, _, _⟩
  rcases hpost.2 with ⟨tc, lp, cv, tp, bp, wp, tpb, bpb, tb, wb, tpo, bpo, toff, woff, cap,
    hargs, htp, htp_rd, hbp, hwp, _, heff⟩
  rw [hargs0] at hargs
  injection hargs with _ hargs; injection hargs with _ hargs; injection hargs with _ hargs
  injection hargs with htp_eq hargs; injection hargs with hbp_eq hargs; injection hargs with hwp_eq _
  rw [htp0] at htp_eq; rw [htp] at htp_eq; injection htp_eq with h1 h2; subst h1 h2
  rw [hbp0] at hbp_eq; rw [hbp] at hbp_eq; injection hbp_eq with h1 h2; subst h1 h2
  rw [hwp0] at hwp_eq; rw [hwp] at hwp_eq; injection hwp_eq with h1 h2; subst h1 h2
  rcases htc_tp0 with ⟨_, _, tpblk0, hpt, htpb0, _⟩
  rw [htp0] at hpt; injection hpt with h1 h2; subst h1 h2
  rcases htc_bp0 with ⟨_, _, bpblk0, hpt, hbpb0, _⟩
  rw [hbp0] at hpt; injection hpt with h1 h2; subst h1 h2
  have htp_rd_m := hslot.readVal_of_some (by simp [htpb0]) htp_rd0
  rw [htp_rd_m] at htp_rd; injection htp_rd with hpt; injection hpt with h1 h2; subst h1 h2
  exact heff.post_stack fun b hb => by
    refine ⟨?_, id, id⟩
    intro ⟨r, hr, hrb⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> dsimp only at hrb <;> subst hrb
    · exact hslot.not_mem_of_some htpb0 hb
    · exact hslot.not_mem_of_some hbpb0 hb
    · exact hslot.not_mem_of_some htb0 hb
    · exact hslot.not_mem_of_some hwb0 hb

private theorem frozenInflateTablePost_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hpre : InflateTablePre prog gEnv m0 os0 m_clean os args)
    (hpost : FrozenInflateTablePost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenInflateTablePost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  rcases hpre with ⟨hlib_c, tc0, lp0, cv0, tp0, bp0, wp0, lb0, tpb0, bpb0, tb0, wb0,
    loff0, tpo0, bpo0, toff0, woff0, tblk0, wblk0, cap0, root0,
    hargs0, _, _, _, _, _, _, _, hlp0, _, ⟨lblk0, hlb0, _⟩, _, htp0, htc_tp0, htp_rd0, htb0, _, _, _, _,
    hbp0, htc_bp0, hbp_rd0, _, _, hwp0, _, hwb0, _, _⟩
  rcases hpost with ⟨⟨hos, hlib_a, r, hret, hr, tc, cv, lp, tp, bp, wp, lb, tpb, bpb, tb, wb,
    loff, tpo, bpo, toff, woff, cap, root0', hargs, hlp, htp, hbp, htp_rd, hbp_rd, hwp,
    _, _, hout, herr, hok⟩,
    tc2, lp2, cv2, tp2, bp2, wp2, tpb2, bpb2, tb2, wb2, tpo2, bpo2, toff2, woff2, cap2,
    hargs2, htp2, htp_rd2, hbp2, hwp2, hcap2, heff⟩
  rw [hargs0] at hargs hargs2
  injection hargs with htc_eq hargs; injection hargs with hlp_eq hargs; injection hargs with hcv_eq hargs
  injection hargs with htp_eq hargs; injection hargs with hbp_eq hargs; injection hargs with hwp_eq _
  injection hargs2 with htc2_eq hargs2; injection hargs2 with hlp2_eq hargs2; injection hargs2 with hcv2_eq hargs2
  injection hargs2 with htp2_eq hargs2; injection hargs2 with hbp2_eq hargs2; injection hargs2 with hwp2_eq _
  have : tc0 = tc := by injection htc_eq
  subst this
  have : cv0 = cv := by injection hcv_eq
  subst this
  have : tc0 = tc2 := by injection htc2_eq
  subst this
  have : cv0 = cv2 := by injection hcv2_eq
  subst this
  rw [hlp0] at hlp_eq; rw [hlp] at hlp_eq; injection hlp_eq with h1 h2; subst h1 h2
  rw [htp0] at htp_eq htp2_eq; rw [htp] at htp_eq; rw [htp2] at htp2_eq
  injection htp_eq with h1 h2; subst h1 h2; injection htp2_eq with h1 h2; subst h1 h2
  rw [hbp0] at hbp_eq hbp2_eq; rw [hbp] at hbp_eq; rw [hbp2] at hbp2_eq
  injection hbp_eq with h1 h2; subst h1 h2; injection hbp2_eq with h1 h2; subst h1 h2
  rw [hwp0] at hwp_eq hwp2_eq; rw [hwp] at hwp_eq; rw [hwp2] at hwp2_eq
  injection hwp_eq with h1 h2; subst h1 h2; injection hwp2_eq with h1 h2; subst h1 h2
  rcases htc_tp0 with ⟨_, _, tpblk0, hpt, htpb0, _⟩
  rw [htp0] at hpt; injection hpt with h1 h2; subst h1 h2
  rcases htc_bp0 with ⟨_, _, bpblk0, hpt, hbpb0, _⟩
  rw [hbp0] at hpt; injection hpt with h1 h2; subst h1 h2
  have htp_m := hslot.readVal_of_some (by simp [htpb0]) htp_rd0
  rw [htp_m] at htp_rd htp_rd2
  injection htp_rd with hpt; injection hpt with h1 h2; subst h1 h2
  injection htp_rd2 with hpt; injection hpt with h1 h2; subst h1 h2
  have hbp_m := hslot.readVal_of_some (by simp [hbpb0]) hbp_rd0
  have hnot_tp := hslot.not_mem_of_some htpb0
  have hnot_bp := hslot.not_mem_of_some hbpb0
  have hnot_tb := hslot.not_mem_of_some htb0
  have hnot_wb := hslot.not_mem_of_some hwb0
  have hnot_lb := hslot.not_mem_of_some hlb0
  have heff_d := heff.post_drop hslot (fun _ _ => id)
  have hcov : ∀ b, (TouchesBlock [(tpb0, tpo0.toInt.toNat, tpo0.toInt.toNat + 8),
      (bpb0, bpo0.toInt.toNat, bpo0.toInt.toNat + 4),
      (tb0, toff0.toInt.toNat, toff0.toInt.toNat + 4 * cap2),
      (wb0, woff0.toInt.toNat, woff0.toInt.toNat + 2 * 288)] b ∨ False) →
      b = tpb0 ∨ b = bpb0 ∨ b = tb0 ∨ b = wb0 := by
    intro b htm
    rcases htm with ⟨r, hr, hrb⟩ | hf
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> dsimp only at hrb <;> subst hrb <;> simp
    · exact False.elim hf
  have hlib_d := hslot.drop_libGlobalsOk hlib_c hlib_a
  have hfp_d := localEffect_to_framePreserved heff_d hcov
  have hsp_d := LocalEffect.to_stackPostPreserved heff_d hcov
  have hdrop_tp : (dropBlks m_after bs).blocks tpb0 = m_after.blocks tpb0 := dropBlks_blocks_not_mem _ _ hnot_tp
  have hdrop_bp : (dropBlks m_after bs).blocks bpb0 = m_after.blocks bpb0 := dropBlks_blocks_not_mem _ _ hnot_bp
  have hdrop_tb : (dropBlks m_after bs).blocks tb0 = m_after.blocks tb0 := dropBlks_blocks_not_mem _ _ hnot_tb
  refine ⟨⟨hos, hlib_d, r, hret, hr, tc0, cv0, lp0, tp0, bp0, wp0, lb0, tpb0, bpb0, tb0, wb0,
    loff0, tpo0, bpo0, toff0, woff0, cap, root0', hargs0, hlp0, htp0, hbp0, htp_rd0, ?_, hwp0,
    hfp_d, hsp_d, ?_, ?_, ?_⟩,
    tc0, lp2, cv0, tp2, bp2, wp2, tpb0, bpb0, tb0, wb0, tpo0, bpo0, toff0, woff0, cap2,
    hargs0.trans (by rw [hlp2_eq, htp0, hbp0, hwp0, ← htp2, ← hbp2, ← hwp2]),
    htp2, htp_rd0, hbp2, hwp2, hcap2, heff_d⟩
  · exact (readVal_eq_of_blocks_eq prog.tags (hslot.agree bpb0 hnot_bp) bpo0 (.int .u32)).symm.trans hbp_rd
  · intro b hb off v ho ⟨blk, hblk, hby⟩
    have hnot_b : b ∉ bs := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> assumption
    obtain ⟨blk', hblk', hby'⟩ := hout b hb off v ho ⟨blk, hslot.blocks_eq_of_some hblk, hby⟩
    exact ⟨blk', by rw [dropBlks_blocks_not_mem _ _ hnot_b]; exact hblk', hby'⟩
  · intro hne
    obtain ⟨e1, e2⟩ := herr hne
    refine ⟨?_, ?_⟩
    · rw [readVal_eq_of_blocks_eq prog.tags hdrop_tp, e1, htp_m, ← htp_rd0]
    · rw [readVal_eq_of_blocks_eq prog.tags hdrop_bp, e2, hbp_m, ← hbp_rd0]
  · intro h0
    obtain ⟨no, r', u, r1, r2, hno, h1, h2, h3, h4, h5, h6, h7, h8, hctv⟩ := hok h0
    refine ⟨no, r', u,
      (readVal_eq_of_blocks_eq prog.tags hdrop_tp _ _).trans r1,
      (readVal_eq_of_blocks_eq prog.tags hdrop_bp _ _).trans r2,
      hno, h1, h2, h3, h4, h5, ?_, h7, h8,
      CodeTableValid.congr_block rfl hdrop_tb hctv⟩
    intro htc0 hlens_c hr0_7
    exact h6 htc0 (fun i hi => let ⟨v, hrd, hle⟩ := hlens_c i hi;
      ⟨v, hslot.readVal_of_some (by simp [hlb0]) hrd, hle⟩) hr0_7

/-! ### 4.2 Loop Invariants, Measures, and Programmatic AST Annotation (`inflateTableAnn`) -/

private def readU16At (tags : TypeEnv) (m : Mem) (b : BlockId) (off : Int64) (i : Nat) (v : Nat) : Prop :=
  Sem.readVal tags m b (Int64.ofInt (off.toInt + 2 * i)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 v))

private def regNat (s : SymState) (name : String) : Nat :=
  match s.regs.lookup name with
  | some (.int .u32 bv, _) => bv.toNat
  | _ => 0

private def loop0Inv (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ (tc cv : BitVec 32) (lb tpb bpb wb : BlockId) (loff tpo bpo woff : Int64)
    (hereBid countBid offsBid : BlockId) (rv0 : TableRegVals) (len : Nat),
    s0.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv0 ∧
    s0.stack = mkTableStack hereBid countBid offsBid ∧
    s1.os = s0.os ∧ s1.stack = s0.stack ∧
    s1.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff
      { rv0 with v_len := .int .u32 (BitVec.ofNat 32 len) } ∧
    len ≤ 16 ∧ n = 16 - len ∧
    MemMutRange s0.mem s1.mem countBid 0 32 ∧
    (∀ j < len, readU16At prog.tags s1.mem countBid 0 j 0)

private def loop1Inv (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ (tc cv : BitVec 32) (lb tpb bpb wb : BlockId) (loff tpo bpo woff : Int64)
    (hereBid countBid offsBid : BlockId) (rv0 : TableRegVals) (sym : Nat),
    s0.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv0 ∧
    s0.stack = mkTableStack hereBid countBid offsBid ∧
    s1.os = s0.os ∧ s1.stack = s0.stack ∧
    s1.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff
      { rv0 with v_sym := .int .u32 (BitVec.ofNat 32 sym) } ∧
    sym ≤ cv.toNat ∧ n = cv.toNat - sym ∧
    MemMutRange s0.mem s1.mem countBid 0 32 ∧
    (∀ l ≤ 15, readU16At prog.tags s1.mem countBid 0 l
      (cnt (lenFn prog.tags s0.mem lb loff cv.toNat) sym l))

private def loop2Inv (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ (tc cv : BitVec 32) (lb tpb bpb wb : BlockId) (loff tpo bpo woff : Int64)
    (rv0 : TableRegVals) (mx : Nat),
    s0.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv0 ∧
    s1.os = s0.os ∧ s1.stack = s0.stack ∧ s1.mem = s0.mem ∧
    s1.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff
      { rv0 with v_max := .int .u32 (BitVec.ofNat 32 mx) } ∧
    mx ≤ 15 ∧ n = mx ∧
    (∀ l, mx < l → l ≤ 15 → cnt (lenFn prog.tags s0.mem lb loff cv.toNat) cv.toNat l = 0)

private def loop3Inv (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ (tc cv : BitVec 32) (lb tpb bpb wb : BlockId) (loff tpo bpo woff : Int64)
    (rv0 : TableRegVals) (mn mx : Nat),
    s0.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv0 ∧
    rv0.v_max = .int .u32 (BitVec.ofNat 32 mx) ∧
    s1.os = s0.os ∧ s1.stack = s0.stack ∧ s1.mem = s0.mem ∧
    s1.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff
      { rv0 with v_min := .int .u32 (BitVec.ofNat 32 mn) } ∧
    1 ≤ mn ∧ mn ≤ mx ∧ mx ≤ 15 ∧ n = mx - mn ∧
    (∀ l, 1 ≤ l → l < mn → cnt (lenFn prog.tags s0.mem lb loff cv.toNat) cv.toNat l = 0)

private def loop4Inv (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ (tc cv : BitVec 32) (lb tpb bpb wb : BlockId) (loff tpo bpo woff : Int64)
    (rv0 : TableRegVals) (len : Nat) (leftVal : Int),
    s0.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv0 ∧
    s1.os = s0.os ∧ s1.stack = s0.stack ∧ s1.mem = s0.mem ∧
    s1.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff
      { rv0 with
        v_len := .int .u32 (BitVec.ofNat 32 len),
        v_left := .int .i32 (BitVec.ofInt 32 leftVal) } ∧
    1 ≤ len ∧ len ≤ 16 ∧ n = 16 - len ∧
    0 ≤ leftVal ∧
    leftVal = (2 ^ (len - 1) : Int) - (Kc (lenFn prog.tags s0.mem lb loff cv.toNat) cv.toNat (len - 1) : Int) ∧
    (∀ l, 1 ≤ l → l < len → Kc (lenFn prog.tags s0.mem lb loff cv.toNat) cv.toNat l ≤ 2 ^ l)

private def loop5Inv (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ (tc cv : BitVec 32) (lb tpb bpb wb : BlockId) (loff tpo bpo woff : Int64)
    (hereBid countBid offsBid : BlockId) (rv0 : TableRegVals) (len : Nat),
    s0.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv0 ∧
    s0.stack = mkTableStack hereBid countBid offsBid ∧
    s1.os = s0.os ∧ s1.stack = s0.stack ∧
    s1.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff
      { rv0 with v_len := .int .u32 (BitVec.ofNat 32 len) } ∧
    1 ≤ len ∧ len ≤ 15 ∧ n = 15 - len ∧
    MemMutRange s0.mem s1.mem offsBid 0 32 ∧
    (∀ l, 1 ≤ l → l ≤ len →
      readU16At prog.tags s1.mem offsBid 0 l
        (Tc (lenFn prog.tags s0.mem lb loff cv.toNat) cv.toNat (l - 1)))

private def loop6Inv (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ (tc cv : BitVec 32) (lb tpb bpb wb : BlockId) (loff tpo bpo woff : Int64)
    (hereBid countBid offsBid : BlockId) (rv0 : TableRegVals) (sym : Nat),
    s0.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv0 ∧
    s0.stack = mkTableStack hereBid countBid offsBid ∧
    s1.os = s0.os ∧ s1.stack = s0.stack ∧
    s1.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff
      { rv0 with v_sym := .int .u32 (BitVec.ofNat 32 sym) } ∧
    sym ≤ cv.toNat ∧ n = cv.toNat - sym ∧
    LocalEffect s0.mem s1.mem s0.os s0.os
      [(wb, woff.toInt.toNat, woff.toInt.toNat + 2 * 288)]
      (fun b => b = offsBid) (fun _ => False) (fun _ => False) ∧
    (let f := lenFn prog.tags s0.mem lb loff cv.toNat
     (∀ l, 1 ≤ l → l ≤ 15 →
       readU16At prog.tags s1.mem offsBid 0 l (Tc f cv.toNat (l - 1) + cnt f sym l)) ∧
     (∀ l, 1 ≤ l → l ≤ 15 → ∀ j (hj : j < cnt f sym l),
       readU16At prog.tags s1.mem wb woff (Tc f cv.toNat (l - 1) + j) ((fl f l sym)[j]'hj)))

private def loop7Inv (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ (tc cv : BitVec 32) (lb tpb bpb tb wb : BlockId) (loff tpo bpo toff woff : Int64)
    (hereBid countBid offsBid : BlockId) (rv0 : TableRegVals)
    (root minV maxV matchV maskV sym len curr drop used huff low nextOff subtables grpStart : Nat)
    (leftV incrV fillV : Val),
    s0.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv0 ∧
    s0.stack = mkTableStack hereBid countBid offsBid ∧
    rv0.v_root = .int .u32 (BitVec.ofNat 32 root) ∧
    rv0.v_max = .int .u32 (BitVec.ofNat 32 maxV) ∧
    rv0.v_match = .int .u32 (BitVec.ofNat 32 matchV) ∧
    rv0.v_mask = .int .u32 (BitVec.ofNat 32 maskV) ∧
    rv0.v_next = .ptr tb toff ∧
    s1.os = s0.os ∧ s1.stack = s0.stack ∧
    s1.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff
      { rv0 with
        v_sym := .int .u32 (BitVec.ofNat 32 sym),
        v_len := .int .u32 (BitVec.ofNat 32 len),
        v_min := .int .u32 (BitVec.ofNat 32 minV),
        v_curr := .int .u32 (BitVec.ofNat 32 curr),
        v_drop := .int .u32 (BitVec.ofNat 32 drop),
        v_left := leftV,
        v_used := .int .u32 (BitVec.ofNat 32 used),
        v_huff := .int .u32 (BitVec.ofNat 32 huff),
        v_incr := incrV,
        v_fill := fillV,
        v_low := .int .u32 (BitVec.ofNat 32 low),
        v_next := .ptr tb (Int64.ofInt (toff.toInt + 4 * nextOff)) } ∧
    (let f := lenFn prog.tags s0.mem lb loff cv.toNat
     let T := Tc f cv.toNat 15
     sym < T ∧ n = 288 - sym ∧
     len = lenAt f cv.toNat sym ∧
     huff = rev len (val f cv.toNat sym) ∧
     1 ≤ curr ∧ drop + curr ≤ maxV ∧ len ≤ drop + curr ∧
     nextOff + 2 ^ curr = used ∧ 2 ^ root ≤ used ∧
     (tc.toNat = 0 → used ≤ 128 ∧ used ≤ 2 ^ root + subtables * 2 ^ (maxV - root) ∧
       (drop = 0 → subtables = 0) ∧
       (drop = root → 1 ≤ subtables ∧ 2 * (subtables - 1) ≤ grpStart ∧
         grpStart ≤ sym ∧ grpStart + 1 < T ∧
         pre f cv.toNat root (grpStart + 1) = pre f cv.toNat root grpStart ∧
         pre f cv.toNat root sym = pre f cv.toNat root grpStart)) ∧
     (tc.toNat = 1 → used ≤ 1332) ∧
     (tc.toNat = 2 → used ≤ 400) ∧
     ((drop = 0 ∧ nextOff = 0 ∧ curr = root ∧ low = 2 ^ 32 - 1 ∧ len ≤ root ∧ used = 2 ^ root) ∨
      (drop = root ∧ 2 ^ root ≤ nextOff ∧ root < len ∧
       low = huff % 2 ^ root ∧ low = rev root (pre f cv.toNat root sym) ∧
       curr = currOf f cv.toNat root grpStart ∧ grpStart ≤ sym ∧
       pre f cv.toNat root sym = pre f cv.toNat root grpStart ∧
       root < lenAt f cv.toNat grpStart ∧
       val f cv.toNat grpStart % 2 ^ (lenAt f cv.toNat grpStart - root) = 0)) ∧
     LocalEffect s0.mem s1.mem s0.os s0.os
       [(tb, toff.toInt.toNat, toff.toInt.toNat + 4 * used)]
       (fun b => b = hereBid ∨ b = countBid) (fun _ => False) (fun _ => False) ∧
     (∀ l, 1 ≤ l → l ≤ 15 → readU16At prog.tags s1.mem countBid 0 l (rem f cv.toNat sym l)) ∧
     (∃ hereVals, StructAt prog.tags s1.mem hereBid 0 codeCTySchema true hereVals) ∧
     (Complete f cv.toNat →
       (∀ idx < 2 ^ root,
         (rev root idx * 2 ^ (15 - root) < canK f cv.toNat sym ∨ (drop = root ∧ idx = low)) →
         SlotValid prog.tags s1.mem tb toff root used (decide (tc.toNat = 2)) idx) ∧
       (∀ idx, 2 ^ root ≤ idx → idx < nextOff →
         SlotValid prog.tags s1.mem tb toff root used (decide (tc.toNat = 2)) idx) ∧
       (drop = root → ∀ offset < 2 ^ curr,
         (pre f cv.toNat root sym * 2 ^ curr + rev curr offset) * 2 ^ (15 - (root + curr)) < canK f cv.toNat sym →
         SlotValid prog.tags s1.mem tb toff root used (decide (tc.toNat = 2)) (nextOff + offset))))

private def loop8Inv (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ (tc cv : BitVec 32) (lb tpb bpb tb wb : BlockId) (loff tpo bpo toff woff : Int64)
    (hereBid countBid offsBid : BlockId) (rv0 : TableRegVals)
    (nextOff huff drop incr curr fill op bits val : Nat),
    s0.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv0 ∧
    s0.stack = mkTableStack hereBid countBid offsBid ∧
    rv0.v_next = .ptr tb (Int64.ofInt (toff.toInt + 4 * nextOff)) ∧
    rv0.v_huff = .int .u32 (BitVec.ofNat 32 huff) ∧
    rv0.v_drop = .int .u32 (BitVec.ofNat 32 drop) ∧
    rv0.v_incr = .int .u32 (BitVec.ofNat 32 incr) ∧
    rv0.v_curr = .int .u32 (BitVec.ofNat 32 curr) ∧
    rv0.v_fill = .int .u32 (BitVec.ofNat 32 (2 ^ curr)) ∧
    s1.os = s0.os ∧ s1.stack = s0.stack ∧
    s1.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff
      { rv0 with v_fill := .int .u32 (BitVec.ofNat 32 fill) } ∧
    0 < incr ∧ incr ∣ 2 ^ curr ∧ incr ∣ fill ∧ 0 < fill ∧ fill ≤ 2 ^ curr ∧ n = fill ∧
    MemMutRange s0.mem s1.mem tb
      (toff.toInt.toNat + 4 * nextOff) (toff.toInt.toNat + 4 * (nextOff + 2 ^ curr)) ∧
    (∀ m, fill ≤ m * incr → m * incr < 2 ^ curr →
      let idx := nextOff + ((huff >>> drop) + m * incr)
      Sem.readVal prog.tags s1.mem tb (Int64.ofInt (toff.toInt + 4 * idx)) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 op)) ∧
      Sem.readVal prog.tags s1.mem tb (Int64.ofInt (toff.toInt + 4 * idx + 1)) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 bits)) ∧
      Sem.readVal prog.tags s1.mem tb (Int64.ofInt (toff.toInt + 4 * idx + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 val))) ∧
    (∀ idx root' used' isDist,
      (∀ m, fill ≤ m * incr → m * incr < 2 ^ curr → idx ≠ nextOff + ((huff >>> drop) + m * incr)) →
      SlotValid prog.tags s0.mem tb toff root' used' isDist idx →
      SlotValid prog.tags s1.mem tb toff root' used' isDist idx)

private def loop9Inv (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ (tc cv : BitVec 32) (lb tpb bpb wb : BlockId) (loff tpo bpo woff : Int64)
    (rv0 : TableRegVals) (huff e incrVal : Nat),
    s0.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv0 ∧
    rv0.v_huff = .int .u32 (BitVec.ofNat 32 huff) ∧
    s1.os = s0.os ∧ s1.stack = s0.stack ∧ s1.mem = s0.mem ∧
    s1.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff
      { rv0 with v_incr := .int .u32 (BitVec.ofNat 32 incrVal) } ∧
    n = incrVal ∧
    ((incrVal = 2 ^ e ∧ incrLoop huff e = incrLoop huff (regNat s0 "len" - 1)) ∨
     (incrVal = 0 ∧ incrLoop huff (regNat s0 "len" - 1) = 0))

private def loop10Inv (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ (tc cv : BitVec 32) (lb tpb bpb wb : BlockId) (loff tpo bpo woff : Int64)
    (hereBid countBid offsBid : BlockId) (rv0 : TableRegVals)
    (mx drop curr symNext : Nat) (leftVal : Int),
    s0.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv0 ∧
    s0.stack = mkTableStack hereBid countBid offsBid ∧
    rv0.v_max = .int .u32 (BitVec.ofNat 32 mx) ∧
    rv0.v_drop = .int .u32 (BitVec.ofNat 32 drop) ∧
    rv0.v_sym = .int .u32 (BitVec.ofNat 32 symNext) ∧
    s1.os = s0.os ∧ s1.stack = s0.stack ∧ s1.mem = s0.mem ∧
    s1.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff
      { rv0 with
        v_curr := .int .u32 (BitVec.ofNat 32 curr),
        v_left := .int .i32 (BitVec.ofInt 32 leftVal) } ∧
    1 ≤ curr ∧ curr + drop ≤ mx ∧ mx ≤ 15 ∧ n = mx - (curr + drop) ∧
    0 < leftVal ∧ leftVal ≤ 2 ^ curr ∧
    SL (rem (lenFn prog.tags s0.mem lb loff cv.toNat) cv.toNat symNext) drop mx curr leftVal =
      SL (rem (lenFn prog.tags s0.mem lb loff cv.toNat) cv.toNat symNext) drop mx
        (regNat s0 "curr") (2 ^ (regNat s0 "curr") : Nat)

private def inflateTableAnnCfg (prog : Prog) : AnnConfig where
  stkVars := ["here", "count", "offs"]
  loops := fun
    | 0 => some ⟨loop0Inv prog, fun s => 16 - regNat s "len"⟩
    | 1 => some ⟨loop1Inv prog, fun s => regNat s "codes" - regNat s "sym"⟩
    | 2 => some ⟨loop2Inv prog, fun s => regNat s "max"⟩
    | 3 => some ⟨loop3Inv prog, fun s => regNat s "max" - regNat s "min"⟩
    | 4 => some ⟨loop4Inv prog, fun s => 16 - regNat s "len"⟩
    | 5 => some ⟨loop5Inv prog, fun s => 15 - regNat s "len"⟩
    | 6 => some ⟨loop6Inv prog, fun s => regNat s "codes" - regNat s "sym"⟩
    | 7 => some ⟨loop7Inv prog, fun s => 288 - regNat s "sym"⟩
    | 8 => some ⟨loop8Inv prog, fun s => regNat s "fill"⟩
    | 9 => some ⟨loop9Inv, fun s => regNat s "incr"⟩
    | 10 => some ⟨loop10Inv prog, fun s => regNat s "max" - (regNat s "curr" + regNat s "drop")⟩
    | _ => none

private def inflateTableAnn (prog : Prog) : AnnStmt :=
  annotateCStmt (inflateTableAnnCfg prog) inftreesTU_fn_inflate_table.body

private theorem inflateTableAnn_erase (prog : Prog) :
    (inflateTableAnn prog).erase = inftreesTU_fn_inflate_table.body :=
  erase_annotateCStmt (inflateTableAnnCfg prog) inftreesTU_fn_inflate_table.body

private def inflateTableBodyList (prog : Prog) : List AnnStmt :=
  match annotateCStmt (inflateTableAnnCfg prog) inftreesTU_fn_inflate_table.body with
  | .block ss => ss
  | _ => []

private theorem inflateTableAnn_eq_block (prog : Prog) :
    inflateTableAnn prog = .block (inflateTableBodyList prog) := rfl

private theorem annHasLabelList_take {lbl : String} :
    ∀ (n : Nat) (ss : List AnnStmt),
      AnnStmt.annHasLabelList lbl ss = false → AnnStmt.annHasLabelList lbl (ss.take n) = false
  | 0, _, _ => rfl
  | _, [], _ => rfl
  | n + 1, hd :: tl, h => by
    simp only [List.take_succ_cons, AnnStmt.annHasLabelList, Bool.or_eq_false_iff] at h ⊢
    exact ⟨h.1, annHasLabelList_take n tl h.2⟩

private theorem annHasLabelList_drop {lbl : String} :
    ∀ (n : Nat) (ss : List AnnStmt),
      AnnStmt.annHasLabelList lbl ss = false → AnnStmt.annHasLabelList lbl (ss.drop n) = false
  | 0, _, h => h
  | _, [], _ => rfl
  | n + 1, _ :: tl, h => by
    simp only [List.drop_succ_cons]
    simp only [AnnStmt.annHasLabelList, Bool.or_eq_false_iff] at h
    exact annHasLabelList_drop n tl h.2

private theorem annHasLabel_inflateTableBody (prog : Prog) (lbl : String) :
    AnnStmt.annHasLabelList lbl (inflateTableBodyList prog) = false := by
  simp only [inflateTableBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    inftreesTU_fn_inflate_table, inflateTableAnnCfg, List.contains, List.elem, List.any,
    AnnStmt.annHasLabelList, AnnStmt.annHasLabel, Bool.or_false, Bool.false_or]
  rfl

private theorem lenFn_eq_of_read_eq {tags : TypeEnv} {m1 m2 : Mem} {lb : BlockId} {loff : Int64}
    {codes : Nat}
    (h : ∀ i < codes,
      Sem.readVal tags m2 lb (Int64.ofInt (loff.toInt + 2 * i)) (.int .u16) =
      Sem.readVal tags m1 lb (Int64.ofInt (loff.toInt + 2 * i)) (.int .u16)) :
    lenFn tags m2 lb loff codes = lenFn tags m1 lb loff codes := by
  funext i
  unfold lenFn
  by_cases hi : i < codes
  · simp only [hi, ↓reduceIte, h i hi]
  · simp only [hi, ↓reduceIte]

private theorem evalPtrAdd_u16 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {count idx : Nat} {reqRW : Bool}
    (ha : ArraySlice tags m b off (.int .u16) count reqRW) (hle : idx ≤ count) :
    Sem.evalPtrAdd cfg tags m (.ptr b off) (.int .u16) idx =
      some (.ptr b (Int64.ofInt (off.toInt + 2 * idx))) := by
  have h1 := ha.evalPtrAdd_nat (cfg := cfg) (el := .int .u16) rfl hle
  have hsz2 : sizeofTy tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  rw [hsz2] at h1
  simpa [Int.mul_comm] using h1

private theorem evalPtrAdd_codeCTy {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {count idx : Nat} {reqRW : Bool}
    (ha : ArraySlice tags m b off codeCTy count reqRW) (hle : idx ≤ count) :
    Sem.evalPtrAdd cfg tags m (.ptr b off) codeCTy idx =
      some (.ptr b (Int64.ofInt (off.toInt + 4 * idx))) := by
  have h1 := ha.evalPtrAdd_nat (cfg := cfg) (el := codeCTy) rfl hle
  rw [sizeofTy_codeCTy] at h1
  simpa [Int.mul_comm] using h1

private theorem evalPtrAdd_codeCTy_from {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {count start idx : Nat} {reqRW : Bool}
    (ha : ArraySlice tags m b off codeCTy count reqRW) (hsum : start + idx ≤ count) :
    Sem.evalPtrAdd cfg tags m (.ptr b (Int64.ofInt (off.toInt + 4 * start))) codeCTy idx =
      some (.ptr b (Int64.ofInt (off.toInt + 4 * (start + idx)))) := by
  have hsub := ha.subslice (show start ≤ count by omega)
  rw [sizeofTy_codeCTy] at hsub
  have hsub' : ArraySlice tags m b (Int64.ofInt (off.toInt + 4 * start)) codeCTy (count - start) reqRW := by
    simpa [Int.mul_comm] using hsub
  have hadd := evalPtrAdd_codeCTy (cfg := cfg) hsub' (show idx ≤ count - start by omega)
  rcases ha.blkProps with ⟨blk, _, _, hin, _⟩
  have hinB := inBounds_iff.mp hin
  rw [sizeofTy_codeCTy] at hinB
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have ho : (Int64.ofInt (off.toInt + 4 * (start : Int))).toInt = off.toInt + 4 * (start : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  rw [ho] at hadd
  have hEq : off.toInt + 4 * (start : Int) + 4 * (idx : Int) = off.toInt + 4 * ((start + idx : Nat) : Int) := by
    omega
  rwa [hEq] at hadd

private theorem evalPtrAdd_const_u16 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {blk : Block} {idx : Nat}
    (hb : m.blocks b = some blk) (hsz : 2 * idx ≤ blk.size) :
    Sem.evalPtrAdd cfg tags m (.ptr b 0) (.const_ (.int .u16)) idx =
      some (.ptr b (Int64.ofNat (2 * idx))) := by
  have hsz2 : sizeofTy tags (.const_ (.int .u16)) = 2 := by
    rw [← sizeofTy_unqual]; unfold CTy.unqual; rw [sizeofTy_int]; rfl
  have hmax : (max 1 (sizeofTy tags (.const_ (.int .u16))) : Int) = 2 := by rw [hsz2]; rfl
  by_cases hkz : ((idx : Int) == 0 && cfg.allowAddZeroAny) = true
  · have hidx0 : idx = 0 := by simp at hkz; exact hkz.1
    have haa : cfg.allowAddZeroAny = true := by simp at hkz; exact hkz.2
    subst hidx0
    simp [Sem.evalPtrAdd, haa]
  · have hkz_f : ((idx : Int) == 0 && cfg.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hkz
    unfold Sem.evalPtrAdd
    simp only [hkz_f, Bool.false_eq_true, ↓reduceIte, hb, hmax, bind, Option.bind, guard, Pure.pure]
    have h0 : (0 : Int) ≤ (0 : Int64).toInt + (idx : Int) * 2 := by change (0 : Int) ≤ 0 + _; omega
    have h1 : (0 : Int64).toInt + (idx : Int) * 2 ≤ (blk.size : Int) := by change 0 + _ ≤ _; omega
    simp only [h0, h1, decide_true, Bool.and_self, ↓reduceIte, Option.some.injEq, Val.ptr.injEq, true_and]
    change Int64.ofInt (0 + (idx : Int) * 2) = Int64.ofInt ((2 * idx : Nat) : Int)
    congr 1; omega

private theorem readVal_u16_of_const_u16 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} :
    Sem.readVal tags m b off (.const_ (.int .u16)) = Sem.readVal tags m b off (.int .u16) := by
  unfold Sem.readVal; rfl

private theorem valAsInt_u32 (n : Nat) (hn : n < 2 ^ 32) :
    Sem.valAsInt? (.int .u32 (BitVec.ofNat 32 n)) = some (.u32, (n : Int)) := by
  unfold Sem.valAsInt?
  have hs : IntKind.u32.signed = false := rfl
  simp only [hs, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
    Nat.mod_eq_of_lt hn]

private theorem valAsInt_i32 (z : Int) (h1 : -(2 ^ 31 : Int) ≤ z) (h2 : z < 2 ^ 31) :
    Sem.valAsInt? (.int .i32 (BitVec.ofInt 32 z)) = some (.i32, z) := by
  unfold Sem.valAsInt?
  have hs : IntKind.i32.signed = true := rfl
  simp only [hs, ↓reduceIte, BitVec.toInt_ofInt, IntKind.bits,
    Int.bmod_eq_of_le (show -((2 ^ 32 : Nat) : Int) / 2 ≤ z by omega)
      (show z < ((2 ^ 32 : Nat) : Int) / 2 by omega)]

private theorem readVal_tpb_of_memMut_ne {tags : TypeEnv} {m1 m2 : Mem}
    {tpb b2 : BlockId} {tpo : Int64} {lo hi : Nat}
    (hmut : MemMutRange m1 m2 b2 lo hi) (hne : tpb ≠ b2) :
    Sem.readVal tags m2 tpb tpo huffCodeCTy.ptr = Sem.readVal tags m1 tpb tpo huffCodeCTy.ptr :=
  readVal_eq_of_blocks_eq tags (hmut.2.1 tpb hne) tpo _

private theorem readVal_bpb_of_memMut_ne {tags : TypeEnv} {m1 m2 : Mem}
    {bpb b2 : BlockId} {bpo : Int64} {lo hi : Nat}
    (hmut : MemMutRange m1 m2 b2 lo hi) (hne : bpb ≠ b2) :
    Sem.readVal tags m2 bpb bpo (.int .u32) = Sem.readVal tags m1 bpb bpo (.int .u32) :=
  readVal_eq_of_blocks_eq tags (hmut.2.1 bpb hne) bpo _

/-! ### 4.3 Stage 0: Declarations, `count[0..15]`, `root = *bits`, `max`, `if (root > max)` -/

private def Stage0Post {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (s : SymState) : Prop :=
  ∃ (fr : TableFrame ctx) (mx root1 : Nat),
    s.os = os ∧
    s.stack = mkTableStack fr.hereBid fr.countBid fr.offsBid ∧
    s.regs = mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
      ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
      { v_len := .int .u32 (BitVec.ofNat 32 16),
        v_sym := .int .u32 ctx.codesVal,
        v_max := .int .u32 (BitVec.ofNat 32 mx),
        v_root := .int .u32 (BitVec.ofNat 32 root1) } ∧
    fr.eff s.mem ∧
    mx ≤ 15 ∧
    (mx = 0 ∨ (1 ≤ mx ∧ 0 < cnt ctx.f ctx.codesVal.toNat mx)) ∧
    (∀ l, mx < l → l ≤ 15 → cnt ctx.f ctx.codesVal.toNat l = 0) ∧
    root1 = (if ctx.root0 > mx then mx else ctx.root0) ∧
    (∀ l ≤ 15, readU16At prog.tags s.mem fr.countBid 0 l (cnt ctx.f ctx.codesVal.toNat l)) ∧
    StructAt prog.tags s.mem fr.hereBid 0 codeCTySchema true FieldVals.empty ∧
    Sem.readVal prog.tags s.mem ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) ∧
    Sem.readVal prog.tags s.mem ctx.bpb ctx.bpo (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ctx.root0))

private theorem stage0_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (k : ContPost) (hk_norm : ∀ s', Stage0Post ctx s' → k.normal s') :
    let args := [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
      .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
      (fnEntryState inftreesTU_fn_inflate_table m_init os args)
      ((inflateTableBodyList prog).take 29) := by
  intro args
  have hcodesB := ctx.codes_bounds
  have hcv_lt : ctx.codesVal.toNat < 2 ^ 32 := BitVec.isLt _
  have hcv_ofNat : BitVec.ofNat 32 ctx.codesVal.toNat = ctx.codesVal := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- Unfold declarations [0..23] and allocate stack slots `here`, `count`, `offs`
  dsimp only [inflateTableBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    inftreesTU_fn_inflate_table, inflateTableAnnCfg, List.contains, List.elem, List.any,
    fnEntryState, List.take, List.zip, List.zipWith, List.reverse, List.map, List.reverseAux]
  -- [0..12] scalar register decls
  repeat (first | rw [vcStmtListGen_cons_mk] | rw [vcStmtGen_decl_mk] | rw [vcStmtGen_decls_mk] |
    unfold vcDeclList; simp only [Bool.false_eq_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual,
      CTy.isConst, Bool.not_false, RegEnv.lookup, List.lookup, string_beq_eq_decide,
      String.reduceEq, decide_false, true_and, and_true])
  -- [13] stackDecl `here : codeCTy`
  rw [vcStmtGen_stackDecl_mk]; unfold vcDeclList
  simp only [Bool.false_eq_true, ↓reduceIte, sizeofTy_codeCTy, alignofTy_codeCTy,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq, decide_false]
  refine ⟨by rw [ptrDiffLimit_val]; decide, by decide, rfl, ?_⟩
  intro hereBid hhere_le baseH hbaH
  let m1 := allocAt m_init hereBid hhere_le (max 1 4) (max 1 2) .rw .stack baseH (fun _ => .undef)
    (by rw [ptrDiffLimit_val]; decide) (by decide) hbaH
  -- [14..17] `next`, `base = NULL`, `extra = NULL`, `match = 0`
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]; unfold vcDeclList
  simp only [Bool.false_eq_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq, decide_false, true_and]
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]; unfold vcDeclList
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold vcExprR; simp only [Sem.ofIntCast]
  unfold vcCast; simp only [Sem.castVal, CTy.unqual, CTy.isPtr, CTy.isInt, Sem.valAsInt?,
    IntKind.signed, ↓reduceIte, BitVec.toInt_ofInt, IntKind.bits, Int.bmod_zero, beq_self_eq_true,
    Bool.false_eq_true, Bool.or_false]
  refine ⟨by decide, by decide, by decide, rfl, Or.inl rfl, ?_⟩
  vc_bind
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]; unfold vcDeclList
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold vcExprR; simp only [Sem.ofIntCast]
  unfold vcCast; simp only [Sem.castVal, CTy.unqual, CTy.isPtr, CTy.isInt, Sem.valAsInt?,
    IntKind.signed, ↓reduceIte, BitVec.toInt_ofInt, IntKind.bits, Int.bmod_zero, beq_self_eq_true,
    Bool.false_eq_true, Bool.or_false]
  refine ⟨by decide, by decide, by decide, rfl, Or.inl rfl, ?_⟩
  vc_bind
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]; unfold vcDeclList
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold vcExprR; simp only [Sem.ofIntCast]
  unfold vcCast; simp only [Sem.castVal, CTy.unqual, CTy.isPtr, CTy.isInt, Sem.valAsInt?,
    IntKind.signed, ↓reduceIte, BitVec.toInt_ofInt, IntKind.bits, Int.bmod_zero]
  refine ⟨by decide, by decide, by decide, rfl, ⟨0, rfl⟩, ?_⟩
  vc_bind
  -- [18] stackDecl `count : unsigned short[16]`
  have hsz_u16_16 : sizeofTy prog.tags (.array (.int .u16) (some 16)) = 32 := by
    unfold sizeofTy sizeofAux; rw [sizeofAux_int]; rfl
  have hal_u16_16 : alignofTy prog.tags (.array (.int .u16) (some 16)) = 2 := by
    unfold alignofTy alignofAux; rw [alignofAux_int]; rfl
  rw [vcStmtListGen_cons_mk, vcStmtGen_stackDecl_mk]; unfold vcDeclList
  simp only [Bool.false_eq_true, ↓reduceIte, hsz_u16_16, hal_u16_16,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq, decide_false]
  refine ⟨by rw [ptrDiffLimit_val]; decide, by decide, rfl, ?_⟩
  intro countBid hcount_le baseC hbaC
  let m2 := allocAt m1 countBid hcount_le (max 1 32) (max 1 2) .rw .stack baseC (fun _ => .undef)
    (by rw [ptrDiffLimit_val]; decide) (by decide) hbaC
  -- [19] stackDecl `offs : unsigned short[16]`
  rw [vcStmtListGen_cons_mk, vcStmtGen_stackDecl_mk]; unfold vcDeclList
  simp only [Bool.false_eq_true, ↓reduceIte, hsz_u16_16, hal_u16_16,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq, decide_false]
  refine ⟨by rw [ptrDiffLimit_val]; decide, by decide, rfl, ?_⟩
  intro offsBid hoffs_le baseO hbaO
  let m_base := allocAt m2 offsBid hoffs_le (max 1 32) (max 1 2) .rw .stack baseO (fun _ => .undef)
    (by rw [ptrDiffLimit_val]; decide) (by decide) hbaO
  -- [20..23] static decls `lbase`, `lext`, `dbase`, `dext`
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]; unfold vcDeclList; simp only [↓reduceIte]
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]; unfold vcDeclList; simp only [↓reduceIte]
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]; unfold vcDeclList; simp only [↓reduceIte]
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]; unfold vcDeclList; simp only [↓reduceIte]
  -- Build `fr : TableFrame ctx`
  have hhere_ne_count : hereBid ≠ countBid := by
    have hnb1 : m1.nextBlock = hereBid + 1 := allocAt_nextBlock ..
    omega
  have hhere_ne_offs : hereBid ≠ offsBid := by
    have hnb1 : m1.nextBlock = hereBid + 1 := allocAt_nextBlock ..
    have hnb2 : m2.nextBlock = countBid + 1 := allocAt_nextBlock ..
    omega
  have hcount_ne_offs : countBid ≠ offsBid := by
    have hnb2 : m2.nextBlock = countBid + 1 := allocAt_nextBlock ..
    omega
  have hslot1 : StackSlotExt [hereBid] m_init m1 :=
    StackSlotExt.allocAt_cons (StackSlotExt.refl m_init) hhere_le _ _ _ _ _ _ _
  have hslot2 : StackSlotExt [countBid, hereBid] m_init m2 :=
    StackSlotExt.allocAt_cons hslot1 hcount_le _ _ _ _ _ _ _
  have hslot3 : StackSlotExt [offsBid, countBid, hereBid] m_init m_base :=
    StackSlotExt.allocAt_cons hslot2 hoffs_le _ _ _ _ _ _ _
  have hcodeOK : StructLayoutOK prog.tags codeCTySchema := codeCTyLayoutOK_of_init ctx.h
  have hhere_m1 : StructAt prog.tags m1 hereBid 0 codeCTySchema true FieldVals.empty := by
    refine ⟨hcodeOK, ⟨_, allocAt_blocks_eq .., fun _ => rfl, ?_, ?_⟩, fun _ _ _ hv => by simp at hv⟩
    · rw [inBounds_iff]; exact ⟨by decide, by dsimp [codeCTySchema]; decide⟩
    · rw [isAligned_iff]; refine ⟨by decide, by decide, ?_⟩
      change (baseH.toNat + 0) % 2 = 0
      simpa using hbaH
  have hhere_base : StructAt prog.tags m_base hereBid 0 codeCTySchema true FieldVals.empty := by
    have hb_eq : m_base.blocks hereBid = m1.blocks hereBid :=
      (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hhere_ne_offs).trans
        (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hhere_ne_count)
    exact hhere_m1.of_blocks_eq hb_eq
  have hcount_m2 : ArraySlice prog.tags m2 countBid 0 (.int .u16) 16 true := by
    simpa only [hsz_u16_16, hal_u16_16] using
      arraySlice_of_allocAt_u16 (tags := prog.tags) (m := m1) (bid := countBid) hcount_le
        (n := 16) (base := baseC) (kind := .stack) (init := fun _ => .undef)
        (by rw [hsz_u16_16, ptrDiffLimit_val]; decide) (by rw [hal_u16_16]; decide)
        (by rw [hal_u16_16]; exact hbaC)
  have hcount_base : ArraySlice prog.tags m_base countBid 0 (.int .u16) 16 true :=
    hcount_m2.of_blocks_eq (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hcount_ne_offs)
  have hoffs_base : ArraySlice prog.tags m_base offsBid 0 (.int .u16) 16 true := by
    simpa only [hsz_u16_16, hal_u16_16] using
      arraySlice_of_allocAt_u16 (tags := prog.tags) (m := m2) (bid := offsBid) hoffs_le
        (n := 16) (base := baseO) (kind := .stack) (init := fun _ => .undef)
        (by rw [hsz_u16_16, ptrDiffLimit_val]; decide) (by rw [hal_u16_16]; decide)
        (by rw [hal_u16_16]; exact hbaO)
  let fr : TableFrame ctx :=
    { hereBid := hereBid, countBid := countBid, offsBid := offsBid, m_base := m_base,
      hslot := hslot3, hhere_ne_count := hhere_ne_count, hhere_ne_offs := hhere_ne_offs,
      hcount_ne_offs := hcount_ne_offs, hhere_init := hhere_base,
      hcount_init := hcount_base, hoffs_init := hoffs_base }
  have hcnt_ne_tp : fr.countBid ≠ ctx.tpb := fun heq =>
    fr.not_stk_of_init_some ctx.htpb_blk (heq ▸ Or.inr (Or.inl rfl))
  have hcnt_ne_bp : fr.countBid ≠ ctx.bpb := fun heq =>
    fr.not_stk_of_init_some ctx.hbpb_blk (heq ▸ Or.inr (Or.inl rfl))
  have hcnt_ne_lb : fr.countBid ≠ ctx.lb := fun heq =>
    fr.not_stk_of_init_some ctx.hlb_blk (heq ▸ Or.inr (Or.inl rfl))
  have htp_base : Sem.readVal prog.tags m_base ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) :=
    hslot3.readVal_of_some (by simp [ctx.htpb_blk]) ctx.htpb_rd
  have hbp_base : Sem.readVal prog.tags m_base ctx.bpb ctx.bpo (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ctx.root0)) :=
    hslot3.readVal_of_some (by simp [ctx.hbpb_blk]) ctx.hbpb_rd
  let rv_base : TableRegVals := {}
  let s_base : SymState :=
    ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
      ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_base,
     mkTableStack fr.hereBid fr.countBid fr.offsBid, m_base, os⟩
  change vcStmtListGen true prog zlibPointerConfig _ _ (.int .i32) k s_base _
  -- [24] Loop 0: `for (len = 0; len <= 15; len++) count[len] = 0;`
  rw [vcStmtListGen_cons_mk]
  apply vcStmtGen_forLoop_intro
  · -- Loop 0 init: `len = 0`
    vc_step; vc_bind
    refine ⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
      ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid, rv_base, 0,
      rfl, rfl, rfl, rfl, rfl, by omega, rfl, MemMutRange.refl _, fun j hj => by omega⟩
  · -- Loop 0 step
    rintro n s1 ⟨tc', cv', lb', tpb', bpb', wb', loff', tpo', bpo', woff',
      hb', cb', ob', rv', len, hs0r, hs0s, hos1, hst1, hr1, hlen16, hn, hmut0, hzeros⟩
    have hregs_eq := hs0r; have hstk_eq := hs0s
    have hcb : cb' = fr.countBid := by
      have := congrArg (fun e => e.lookup "count") hstk_eq
      simp [mkTableStack, List.lookup, string_beq_eq_decide] at this; exact this.symm
    have hhb : hb' = fr.hereBid := by
      have := congrArg (fun e => e.lookup "here") hstk_eq
      simp [mkTableStack, List.lookup, string_beq_eq_decide] at this; exact this.symm
    have hob : ob' = fr.offsBid := by
      have := congrArg (fun e => e.lookup "offs") hstk_eq
      simp [mkTableStack, List.lookup, string_beq_eq_decide] at this; exact this.symm
    subst hcb hhb hob
    have hpar_eq : tc' = ctx.typeCode ∧ cv' = ctx.codesVal ∧ lb' = ctx.lb ∧ loff' = ctx.loff ∧
        tpb' = ctx.tpb ∧ tpo' = ctx.tpo ∧ bpb' = ctx.bpb ∧ bpo' = ctx.bpo ∧
        wb' = ctx.wb ∧ woff' = ctx.woff ∧ rv' = rv_base := by
      simp only [s_base, mkTableRegs, List.cons.injEq, Prod.mk.injEq, Val.int.injEq,
        Val.ptr.injEq, true_and, and_true] at hregs_eq
      rcases hregs_eq with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
        ⟨hw1, hw2⟩, ⟨hbp1, hbp2⟩, ⟨htp1, htp2⟩, hcv, ⟨hlb1, hlb2⟩, htc⟩
      refine ⟨htc.symm, hcv.symm, hlb1.symm, hlb2.symm, htp1.symm, htp2.symm, hbp1.symm, hbp2.symm,
        hw1.symm, hw2.symm, ?_⟩
      cases rv'; dsimp only [rv_base] at *
      congr <;> symm <;> assumption
    rcases hpar_eq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases s1 with | mk regs1 stk1 m1' os1' =>
    dsimp only at hos1 hst1 hr1 hmut0 hzeros; subst hos1 hst1 hr1
    have heff1 : fr.eff m1' :=
      fr.eff_refl.step_memMutRange_gen hmut0 (by rcases fr.hcount_init.blkProps with ⟨bk, hb, _⟩; simp [hb])
        (Or.inl (Or.inr (Or.inl rfl)))
    have hcnt_sl : ArraySlice prog.tags m1' fr.countBid 0 (.int .u16) 16 true := fr.arraySlice_count heff1
    -- Cond: `len <= 15`
    vc_step
    vc_branch
    · -- Body: `count[len] = 0;` then `len++`
      intro hle15
      have hlen_le : len ≤ 15 := by
        have hlt : len < 2 ^ 32 := by omega
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, IntKind.bits] at hle15
        omega
      have hadd := evalPtrAdd_u16 (cfg := zlibPointerConfig) hcnt_sl (show len ≤ 16 by omega)
      obtain ⟨m2', hwr, _, hmut_w, hrd_w, hpres_w⟩ := arraySlice_write_u16 hcnt_sl (show len < 16 by omega) 0
      unfold vcStmtGen; simp only [vcStmtGen_expr_mk]
      unfold vcExprDiscard; simp only [vcExprL, vcExprR, RegEnv.lookup, List.lookup,
        string_beq_eq_decide, String.reduceEq, decide_false, decide_true, ↓reduceIte,
        isScalarPlaceTy, CTy.unqual, CTy.decay, List.not_mem_nil, not_false_eq_true, ne_eq,
        reduceCtorEq, true_and, vcReadHeapPlace, valAsInt_u32 len (by omega), hadd,
        isAggTy, Bool.false_eq_true, Sem.ofIntCast, vcAssignPlaceFinish, Sem.assignOpToBin?,
        vcCast, Sem.castVal, CTy.isPtr, CTy.isInt, Sem.valAsInt?, IntKind.signed,
        BitVec.toInt_ofInt, IntKind.bits, Int.bmod_zero]
      have hblk_cnt : ∃ blk, m1'.blocks fr.countBid = some blk := by
        rcases hcnt_sl.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
      refine ⟨hblk_cnt, fun _ hp => by cases hp, ⟨0, rfl⟩, ?_⟩
      rw [hwr]
      -- Step: `len++`
      vc_step; vc_bind
      have hmut0' : MemMutRange m_base m2' fr.countBid 0 32 :=
        hmut0.trans (hmut_w.widen (by omega) (by change 0 + _ ≤ 32; omega))
      have hlen1_mod : BitVec.ofNat 32 len + BitVec.ofInt 32 1 = BitVec.ofNat 32 (len + 1) := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      have hmeas_lt : 16 - regNat ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
          ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
          { rv_base with v_len := .int .u32 (BitVec.ofNat 32 len + BitVec.ofInt 32 1) },
          mkTableStack fr.hereBid fr.countBid fr.offsBid, m2', os⟩ "len" < n := by
        rw [hlen1_mod]; simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
          decide_false, decide_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
          Nat.mod_eq_of_lt (show len + 1 < 2 ^ 32 by omega)]; omega
      refine ⟨hmeas_lt, ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
        ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid, rv_base, len + 1,
        rfl, rfl, rfl, rfl, by rw [hlen1_mod], by omega, ?_, hmut0', fun j hj => ?_⟩
      · rw [hlen1_mod]; simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
          decide_false, decide_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
          Nat.mod_eq_of_lt (show len + 1 < 2 ^ 32 by omega)]
      · by_cases hjl : j = len
        · subst hjl; exact hrd_w
        · unfold readU16At; rw [hpres_w j (by omega) hjl]; exact hzeros j (by omega)
    · -- Loop 0 exit (`len = 16`): proceed to [25] Loop 1
      intro hgt15
      have hlen16_eq : len = 16 := by
        have hlt : len < 2 ^ 32 := by omega
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, IntKind.bits] at hgt15
        omega
      subst hlen16_eq
      let rv_l0 : TableRegVals := { rv_base with v_len := .int .u32 (BitVec.ofNat 32 16) }
      let s_l0 : SymState := ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_l0,
        mkTableStack fr.hereBid fr.countBid fr.offsBid, m1', os⟩
      have hf_l0 : lenFn prog.tags m1' ctx.lb ctx.loff ctx.codesVal.toNat = ctx.f :=
        lenFn_eq_of_read_eq fun i hi => (fr.read_lens heff1 hi).trans (ctx.f_spec hi).1.symm
      -- [25] Loop 1: `for (sym = 0; sym < codes; sym++) count[lens[sym]]++;`
      rw [vcStmtListGen_cons_mk]
      apply vcStmtGen_forLoop_intro
      · -- Loop 1 init: `sym = 0`
        vc_step; vc_bind
        refine ⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
          ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid, rv_l0, 0,
          rfl, rfl, rfl, rfl, rfl, by omega, ?_, MemMutRange.refl _, fun l hl => ?_⟩
        · simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
            decide_false, decide_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits]; omega
        · rw [hf_l0]; exact hzeros l (by omega)
      · -- Loop 1 step
        rintro n1 s2 ⟨tc', cv', lb', tpb', bpb', wb', loff', tpo', bpo', woff',
          hb', cb', ob', rv', sym, hs0r, hs0s, hos2, hst2, hr2, hsym_le, hn1, hmut1, hcnts⟩
        have hcb : cb' = fr.countBid := by
          have := congrArg (fun e => e.lookup "count") hs0s
          simp [mkTableStack, List.lookup, string_beq_eq_decide] at this; exact this.symm
        have hhb : hb' = fr.hereBid := by
          have := congrArg (fun e => e.lookup "here") hs0s
          simp [mkTableStack, List.lookup, string_beq_eq_decide] at this; exact this.symm
        have hob : ob' = fr.offsBid := by
          have := congrArg (fun e => e.lookup "offs") hs0s
          simp [mkTableStack, List.lookup, string_beq_eq_decide] at this; exact this.symm
        subst hcb hhb hob
        have hpar_eq : tc' = ctx.typeCode ∧ cv' = ctx.codesVal ∧ lb' = ctx.lb ∧ loff' = ctx.loff ∧
            tpb' = ctx.tpb ∧ tpo' = ctx.tpo ∧ bpb' = ctx.bpb ∧ bpo' = ctx.bpo ∧
            wb' = ctx.wb ∧ woff' = ctx.woff ∧ rv' = rv_l0 := by
          simp only [s_l0, mkTableRegs, List.cons.injEq, Prod.mk.injEq, Val.int.injEq,
            Val.ptr.injEq, true_and, and_true] at hs0r
          rcases hs0r with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
            ⟨hw1, hw2⟩, ⟨hbp1, hbp2⟩, ⟨htp1, htp2⟩, hcv, ⟨hlb1, hlb2⟩, htc⟩
          refine ⟨htc.symm, hcv.symm, hlb1.symm, hlb2.symm, htp1.symm, htp2.symm, hbp1.symm, hbp2.symm,
            hw1.symm, hw2.symm, ?_⟩
          cases rv'; dsimp only [rv_l0] at *
          congr <;> symm <;> assumption
        rcases hpar_eq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        cases s2 with | mk regs2 stk2 m2' os2' =>
        dsimp only at hos2 hst2 hr2 hmut1 hcnts; subst hos2 hst2 hr2
        rw [hf_l0] at hcnts
        have heff2 : fr.eff m2' :=
          heff1.step_memMutRange_gen hmut1 (by rcases hcnt_sl.blkProps with ⟨bk, hb, _⟩; simp [hb])
            (Or.inl (Or.inr (Or.inl rfl)))
        have hcnt_sl2 : ArraySlice prog.tags m2' fr.countBid 0 (.int .u16) 16 true := fr.arraySlice_count heff2
        have hlb_sl2 : ArraySlice prog.tags m2' ctx.lb ctx.loff (.int .u16) ctx.codesVal.toNat false :=
          fr.arraySlice_lb heff2
        -- Cond: `sym < codes`
        vc_step
        vc_branch
        · -- Body: `count[lens[sym]]++;` then `sym++`
          intro hlt_c
          have hsym_lt : sym < ctx.codesVal.toNat := by
            simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show sym < 2 ^ 32 by omega)] at hlt_c
            omega
          let l0 := ctx.f sym
          have hl0_le : l0 ≤ 15 := by
            have := (ctx.f_spec hsym_lt).2; split at this <;> omega
          have hadd_l := evalPtrAdd_u16 (cfg := zlibPointerConfig) hlb_sl2 (show sym ≤ ctx.codesVal.toNat by omega)
          have hrd_l := fr.read_lens heff2 hsym_lt
          have hadd_c := evalPtrAdd_u16 (cfg := zlibPointerConfig) hcnt_sl2 (show l0 ≤ 16 by omega)
          have hrd_c : readU16At prog.tags m2' fr.countBid 0 l0 (cnt ctx.f sym l0) := hcnts l0 hl0_le
          have hcnt_lt : cnt ctx.f sym l0 ≤ sym := cnt_le ctx.f l0 sym
          obtain ⟨m3', hwr3, _, hmut_w3, hrd_w3, hpres_w3⟩ :=
            arraySlice_write_u16 hcnt_sl2 (show l0 < 16 by omega) (BitVec.ofNat 16 (cnt ctx.f sym l0 + 1))
          have hlb_blk2 : ∃ blk, m2'.blocks ctx.lb = some blk := by
            rcases hlb_sl2.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
          have hcnt_blk2 : ∃ blk, m2'.blocks fr.countBid = some blk := by
            rcases hcnt_sl2.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
          have hval_u16_l0 : Sem.valAsInt? (.int .u16 (BitVec.ofNat 16 l0)) = some (.u16, (l0 : Int)) := by
            unfold Sem.valAsInt?
            have hs : IntKind.u16.signed = false := rfl
            simp only [hs, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
              Nat.mod_eq_of_lt (show l0 < 2 ^ 16 by omega)]
          have hbin_inc : Sem.applyBinary zlibPointerConfig prog.tags m2' .add
              (.int .u16 (BitVec.ofNat 16 (cnt ctx.f sym l0))) (.int .u16)
              (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) =
              some (.int .i32 (BitVec.ofInt 32 ((cnt ctx.f sym l0 : Int) + 1)), .int .i32) := by
            have hlt16 : cnt ctx.f sym l0 < 2 ^ 16 := by omega
            unfold Sem.applyBinary Sem.usualArithKind Sem.intPromote
            have hs16 : IntKind.u16.signed = false := rfl
            have hs32 : IntKind.i32.signed = true := rfl
            simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
              Sem.valAsInt?, hs16, hs32, BitVec.toNat_ofNat, BitVec.toInt_ofInt, IntKind.bits,
              Nat.mod_eq_of_lt hlt16, Int.bmod_eq_of_le (show -(2 ^ 32 : Int) / 2 ≤ 1 by decide)
                (show (1 : Int) < (2 ^ 32 : Int) / 2 by decide),
              Sem.ofIntExact, IntKind.inRange, IntKind.minVal, IntKind.maxVal,
              Bool.and_eq_true, decide_eq_true_eq]
            have hrg : (-(2147483648 : Int) ≤ (cnt ctx.f sym l0 : Int) + 1) ∧
                ((cnt ctx.f sym l0 : Int) + 1 ≤ 2147483647) := by omega
            simp [hrg]
          have hwr3_i32 : Sem.writeVal m2' fr.countBid (Int64.ofInt ((0 : Int64).toInt + 2 * (l0 : Int))) (.int .u16)
              (.int .i32 (BitVec.ofInt 32 ((cnt ctx.f sym l0 : Int) + 1))) = some m3' := by
            rw [writeVal_u16_of_i32]
            have hbv : BitVec.ofInt IntKind.u16.bits (BitVec.ofInt 32 ((cnt ctx.f sym l0 : Int) + 1)).toInt =
                BitVec.ofNat 16 (cnt ctx.f sym l0 + 1) := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toInt_ofInt, BitVec.toNat_ofInt, BitVec.toNat_ofNat, IntKind.bits]
              have hbmod : ((cnt ctx.f sym l0 : Int) + 1).bmod (2 ^ 32) = (cnt ctx.f sym l0 : Int) + 1 :=
                Int.bmod_eq_of_le (by omega) (by omega)
              rw [hbmod]
              have hmod : ((cnt ctx.f sym l0 : Int) + 1) % (2 ^ 16 : Int) = (cnt ctx.f sym l0 : Int) + 1 :=
                Int.emod_eq_of_lt (by omega) (by omega)
              rw [hmod]; omega
            rw [hbv]; exact hwr3
          unfold vcStmtGen; simp only [vcStmtGen_expr_mk]
          unfold vcExprDiscard vcExprR vcExprL
          simp only [RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
            decide_false, decide_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay,
            List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
            vcReadHeapPlace, isNonAggRvalTy, valAsInt_u32 sym (by omega), hadd_l, hlb_blk2,
            hrd_l, hval_u16_l0, hadd_c, vcIncDecPlaceFinish, hcnt_blk2, hrd_c, vcBinary,
            hbin_inc, hwr3_i32]
          refine ⟨fun _ hp => by cases hp, fun _ hp => by cases hp, ?_⟩
          -- Step: `sym++`
          vc_step; vc_bind
          have hmut1' : MemMutRange m1' m3' fr.countBid 0 32 :=
            hmut1.trans (hmut_w3.widen (by omega) (by change 0 + _ ≤ 32; omega))
          have hsym1_mod : BitVec.ofNat 32 sym + BitVec.ofInt 32 1 = BitVec.ofNat 32 (sym + 1) := by
            apply BitVec.eq_of_toNat_eq; simp; omega
          have hmeas1_lt : regNat ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
              ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
              { rv_l0 with v_sym := .int .u32 (BitVec.ofNat 32 sym + BitVec.ofInt 32 1) },
              mkTableStack fr.hereBid fr.countBid fr.offsBid, m3', os⟩ "codes" -
            regNat ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
              ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
              { rv_l0 with v_sym := .int .u32 (BitVec.ofNat 32 sym + BitVec.ofInt 32 1) },
              mkTableStack fr.hereBid fr.countBid fr.offsBid, m3', os⟩ "sym" < n1 := by
            rw [hsym1_mod]; simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
              decide_false, decide_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
              Nat.mod_eq_of_lt (show sym + 1 < 2 ^ 32 by omega)]; omega
          refine ⟨hmeas1_lt, ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
            ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid, rv_l0, sym + 1,
            rfl, rfl, rfl, rfl, by rw [hsym1_mod], by omega, ?_, hmut1', fun l hl => ?_⟩
          · rw [hsym1_mod]; simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
              decide_false, decide_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
              Nat.mod_eq_of_lt (show sym + 1 < 2 ^ 32 by omega)]
          · rw [hf_l0, cnt_step]
            by_cases hll0 : l = l0
            · subst hll0; simp only [↓reduceIte]; exact hrd_w3
            · have hne : ctx.f sym ≠ l := fun h => hll0 h.symm
              simp only [hne, ↓reduceIte, Nat.add_zero]
              unfold readU16At; rw [hpres_w3 l (by omega) hll0]; exact hcnts l hl
        · -- Loop 1 exit (`sym = codes`): proceed to [26] `root = *bits;`
          intro hge_c
          have hsym_eq : sym = ctx.codesVal.toNat := by
            simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show sym < 2 ^ 32 by omega)] at hge_c
            omega
          subst hsym_eq
          have hmut_all : MemMutRange m_base m2' fr.countBid 0 32 := hmut0.trans hmut1
          have hbp_m2 : Sem.readVal prog.tags m2' ctx.bpb ctx.bpo (.int .u32) =
              some (.int .u32 (BitVec.ofNat 32 ctx.root0)) :=
            (readVal_bpb_of_memMut_ne hmut_all hcnt_ne_bp.symm).trans hbp_base
          have htp_m2 : Sem.readVal prog.tags m2' ctx.tpb ctx.tpo huffCodeCTy.ptr =
              some (.ptr ctx.tb ctx.toff) :=
            (readVal_tpb_of_memMut_ne hmut_all hcnt_ne_tp.symm).trans htp_base
          have hhere_m2 : StructAt prog.tags m2' fr.hereBid 0 codeCTySchema true FieldVals.empty :=
            fr.hhere_init.of_blocks_eq (hmut_all.2.1 fr.hereBid fr.hhere_ne_count)
          have hbp_blk2 : ∃ blk, m2'.blocks ctx.bpb = some blk := by
            rcases (fr.typedCell_bpb heff2) with ⟨_, _, bk, _, hb, _⟩; exact ⟨bk, hb⟩
          -- [26] `root = *bits;`
          rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
          unfold vcExprDiscard vcExprR
          simp only [RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
            decide_false, decide_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay,
            List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
            vcReadHeapPlace, isNonAggRvalTy, hbp_blk2, hbp_m2, Sem.assignOpToBin?,
            vcCast, Sem.castVal, CTy.isPtr, CTy.isInt, Sem.valAsInt?, IntKind.signed,
            Bool.false_eq_true, BitVec.toNat_ofNat, IntKind.bits,
            Nat.mod_eq_of_lt (show ctx.root0 < 2 ^ 32 by omega)]
          refine ⟨fun _ hp => by cases hp, ⟨_, rfl⟩, ?_⟩
          vc_bind
          have hbv_r0 : BitVec.ofInt 32 (ctx.root0 : Int) = BitVec.ofNat 32 ctx.root0 := rfl
          rw [hbv_r0, hcv_ofNat]
          let rv_r0 : TableRegVals :=
            { rv_l0 with v_sym := .int .u32 ctx.codesVal, v_root := .int .u32 (BitVec.ofNat 32 ctx.root0) }
          have hf_m2 : lenFn prog.tags m2' ctx.lb ctx.loff ctx.codesVal.toNat = ctx.f :=
            lenFn_eq_of_read_eq fun i hi => (fr.read_lens heff2 hi).trans (ctx.f_spec hi).1.symm
          -- Helper for post-Loop-2 (`[28] if (root > max) root = max;`)
          have finish_if_root_gt_max : ∀ mx : Nat, mx ≤ 15 →
              (mx = 0 ∨ (1 ≤ mx ∧ 0 < cnt ctx.f ctx.codesVal.toNat mx)) →
              (∀ l, mx < l → l ≤ 15 → cnt ctx.f ctx.codesVal.toNat l = 0) →
              vcStmtListGen true prog zlibPointerConfig
                (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
                (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
                ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
                  ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
                  { rv_r0 with v_max := .int .u32 (BitVec.ofNat 32 mx) },
                 mkTableStack fr.hereBid fr.countBid fr.offsBid, m2', os⟩
                [((inflateTableBodyList prog).take 29)[28]!] := by
            intro mx hmx15 hmx_ok hmx_hi
            dsimp only [inflateTableBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
              inftreesTU_fn_inflate_table, inflateTableAnnCfg, List.contains, List.elem, List.any,
              List.take, getElem!, decEq, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some, default]
            rw [vcStmtListGen_singleton_mk]
            vc_step; vc_branch
            · intro hgt
              have hrmx : ctx.root0 > mx := by
                simp only [BitVec.toNat_ofNat, IntKind.bits,
                  Nat.mod_eq_of_lt (show ctx.root0 < 2 ^ 32 by omega),
                  Nat.mod_eq_of_lt (show mx < 2 ^ 32 by omega)] at hgt; omega
              vc_step; vc_bind
              apply hk_norm
              refine ⟨fr, mx, mx, rfl, rfl, ?_, heff2, hmx15, hmx_ok, hmx_hi, by simp [hrmx],
                hcnts, hhere_m2, htp_m2, hbp_m2⟩
              have hbv : BitVec.ofInt 32 (mx : Int) = BitVec.ofNat 32 mx := rfl
              simp [rv_r0, rv_l0, rv_base, hbv, Nat.mod_eq_of_lt (show mx < 2 ^ 32 by omega)]
            · intro hle
              have hrmx : ¬ (ctx.root0 > mx) := by
                simp only [BitVec.toNat_ofNat, IntKind.bits,
                  Nat.mod_eq_of_lt (show ctx.root0 < 2 ^ 32 by omega),
                  Nat.mod_eq_of_lt (show mx < 2 ^ 32 by omega)] at hle; omega
              apply hk_norm
              exact ⟨fr, mx, ctx.root0, rfl, rfl, rfl, heff2, hmx15, hmx_ok, hmx_hi, by simp [hrmx],
                hcnts, hhere_m2, htp_m2, hbp_m2⟩
          -- [27] Loop 2: `for (max = 15; max >= 1; max--) if (count[max] != 0) break;`
          rw [vcStmtListGen_cons_mk]
          apply vcStmtGen_forLoop_intro
          · -- Loop 2 init: `max = 15`
            vc_step; vc_bind
            refine ⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
              ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, rv_r0, 15,
              rfl, rfl, rfl, rfl, rfl, by omega, ?_, fun l hl1 hl2 => by omega⟩
            simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
              decide_false, decide_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits]; rfl
          · -- Loop 2 step
            rintro n2 s3 ⟨tc', cv', lb', tpb', bpb', wb', loff', tpo', bpo', woff',
              rv', mx, hs0r, hos3, hst3, hm3, hr3, hmx15, hn2, hmx_hi⟩
            have hpar_eq : tc' = ctx.typeCode ∧ cv' = ctx.codesVal ∧ lb' = ctx.lb ∧ loff' = ctx.loff ∧
                tpb' = ctx.tpb ∧ tpo' = ctx.tpo ∧ bpb' = ctx.bpb ∧ bpo' = ctx.bpo ∧
                wb' = ctx.wb ∧ woff' = ctx.woff ∧ rv' = rv_r0 := by
              simp only [mkTableRegs, List.cons.injEq, Prod.mk.injEq, Val.int.injEq,
                Val.ptr.injEq, true_and, and_true] at hs0r
              rcases hs0r with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
                ⟨hw1, hw2⟩, ⟨hbp1, hbp2⟩, ⟨htp1, htp2⟩, hcv, ⟨hlb1, hlb2⟩, htc⟩
              refine ⟨htc.symm, hcv.symm, hlb1.symm, hlb2.symm, htp1.symm, htp2.symm, hbp1.symm, hbp2.symm,
                hw1.symm, hw2.symm, ?_⟩
              cases rv'; dsimp only [rv_r0] at *
              congr <;> symm <;> assumption
            rcases hpar_eq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            cases s3 with | mk regs3 stk3 m3' os3' =>
            dsimp only at hos3 hst3 hm3 hr3 hmx_hi; subst hos3 hst3 hm3 hr3
            rw [hf_m2] at hmx_hi
            -- Cond: `max >= 1`
            vc_step
            vc_branch
            · -- Body: `if (count[max] != 0) break;`
              intro hge1
              have hmx_ge1 : 1 ≤ mx := by
                simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show mx < 2 ^ 32 by omega)] at hge1
                omega
              have hadd_c := evalPtrAdd_u16 (cfg := zlibPointerConfig) hcnt_sl2 (show mx ≤ 16 by omega)
              have hrd_c := hcnts mx hmx15
              have hcnt_blk2 : ∃ blk, m2'.blocks fr.countBid = some blk := by
                rcases hcnt_sl2.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
              have hcnt_le2 : cnt ctx.f ctx.codesVal.toNat mx ≤ ctx.codesVal.toNat := cnt_le ..
              unfold vcStmtGen; simp only [vcStmtGen_ifStmt_none_mk]
              unfold vcExprR
              simp only [RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
                decide_false, decide_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay,
                List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
                vcReadHeapPlace, isNonAggRvalTy, valAsInt_u32 mx (by omega), hadd_c, hcnt_blk2,
                hrd_c, Sem.ofIntCast, vcBinary]
              refine ⟨fun _ hp => by cases hp, ?_⟩
              have hne_bin : Sem.applyBinary zlibPointerConfig prog.tags m2' .ne
                  (.int .u16 (BitVec.ofNat 16 (cnt ctx.f ctx.codesVal.toNat mx))) (.int .u16)
                  (.int .i32 (BitVec.ofInt 32 0)) (.int .i32) =
                  some (.int .i32 (if decide (cnt ctx.f ctx.codesVal.toNat mx ≠ 0) then 1 else 0), .int .i32) := by
                have hlt16 : cnt ctx.f ctx.codesVal.toNat mx < 2 ^ 16 := by omega
                unfold Sem.applyBinary Sem.usualArithKind Sem.intPromote
                have hs16 : IntKind.u16.signed = false := rfl
                have hs32 : IntKind.i32.signed = true := rfl
                simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
                  Sem.valAsInt?, hs16, hs32, BitVec.toNat_ofNat, BitVec.toInt_ofInt, IntKind.bits,
                  Nat.mod_eq_of_lt hlt16, Int.bmod_zero]
                by_cases hz : cnt ctx.f ctx.codesVal.toNat mx = 0
                · simp [hz]
                · simp [hz]
              rw [hne_bin]
              vc_branch
              · -- `count[max] != 0` -> `break`!
                intro hne0
                rw [vcStmtGen_breakStmt_mk]
                exact finish_if_root_gt_max mx hmx15 (Or.inr ⟨hmx_ge1, by omega⟩) hmx_hi
              · -- `count[max] = 0` -> `max--`
                intro hz0
                have hcnt0 : cnt ctx.f ctx.codesVal.toNat mx = 0 := by omega
                vc_step; vc_bind
                have hmx_dec : BitVec.ofNat 32 mx + BitVec.ofInt 32 (-1) = BitVec.ofNat 32 (mx - 1) := by
                  apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt, IntKind.bits]
                  have : (-1 : Int) % (2 ^ 32 : Int) = 2 ^ 32 - 1 := by decide
                  rw [this]; omega
                refine ⟨?_, ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
                  ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, rv_r0, mx - 1,
                  rfl, rfl, rfl, rfl, by rw [hmx_dec], by omega, ?_, fun l hl1 hl2 => ?_⟩
                · rw [hmx_dec]; simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
                    decide_false, decide_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
                    Nat.mod_eq_of_lt (show mx - 1 < 2 ^ 32 by omega)]; omega
                · rw [hmx_dec]; simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
                    decide_false, decide_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
                    Nat.mod_eq_of_lt (show mx - 1 < 2 ^ 32 by omega)]
                · rw [hf_m2]
                  by_cases hlmx : l = mx
                  · subst hlmx; exact hcnt0
                  · exact hmx_hi l (by omega) hl2
            · -- Loop 2 normal exit (`max = 0`)
              intro hlt1
              have hmx0 : mx = 0 := by
                simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show mx < 2 ^ 32 by omega)] at hlt1
                omega
              subst hmx0
              exact finish_if_root_gt_max 0 (by omega) (Or.inl rfl) hmx_hi

end InflateTable

end Zlib.Proof
