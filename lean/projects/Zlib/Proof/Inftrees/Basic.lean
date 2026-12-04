import Zlib.Proof.Inftrees.Stage3

/-!
# Safety & Bounded-Termination Proofs for `inftrees.c` (`Zlib.Proof.Inftrees`)

Verifies `inflate_fixed` and `inflate_table` from `Zlib/Code/inftrees.c.lean` and exports
`frozenInftreesSpecs : FrozenInftreesSpecs prog gEnv m0 os0 userExt`.

Sub-module architecture:
- `Zlib.Proof.InftreesTable`: `TableCtx`, `TableFrame`, Loop 0–10 invariants, pointer/array helpers.
- `Zlib.Proof.InftreesStage2`: Stages 0–2 (`[0..48]`, `count`/`offs`/`work` setup and bounds).
- `Zlib.Proof.InftreesStage3Loops`: Stage 3 VCGen helpers, post-Loop-7 epilogue, Loops 8–9.
- `Zlib.Proof.InftreesStage3Sub`: Stage 3 Loop 10 and subtable switch block.
- `Zlib.Proof.InftreesStage3`: Stage 3 main Loop 7 VC (`stage3_vc`).
- `Zlib.Proof.Inftrees`: `inflate_fixed` VC, `inflate_table` framing & stage stitching,
  and `frozenInftreesSpecs`.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inftrees Zlib.Proof.Math.Inftrees
open Zlib.Proof.InftreesStage3

/-! ## Section 1 — `inflate_fixed` Proof & `FrozenCallSpec` -/

section InflateFixed

private def inflateFixedAnn : AnnStmt :=
  annotateCStmt {} inftreesTU_fn_inflate_fixed.body

private theorem inflateFixedAnn_erase :
    inflateFixedAnn.erase = inftreesTU_fn_inflate_fixed.body :=
  erase_annotateCStmt {} inftreesTU_fn_inflate_fixed.body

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
      exact Nat.le_of_eq (sizeofTy_enum_intKind _ _ _).symm
    simp only [CTy.unqual, CTy.intKind?, hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hsz]
  | CTy.fnPtr _ _ _ =>
    have hsz : 8 ≤ sizeofTy tags fty := by
      rw [← sizeofTy_unqual, hu]; exact Nat.le_of_eq (sizeofTy_fnPtr_bytes _ _ _ _).symm
    simp only [hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hsz]
  | CTy.bitField base w sh =>
    have hsz : (sh + w + 7) / 8 ≤ sizeofTy tags fty := by
      rw [← sizeofTy_unqual, hu]; simp [sizeofTy, sizeofAux]
    simp only [CTy.intKind?, bind, Option.bind]
    simp only [hrb _ hsz]
  | CTy.vaList =>
    have hsz : 24 ≤ sizeofTy tags fty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    have hsz24 : sizeofTy tags .vaList = 24 := by unfold sizeofTy sizeofAux; rfl
    simp only [hsz24, bind, Option.bind]
    rw [hrb 24 hsz]
  | CTy.bool =>
    have hsz : 1 ≤ sizeofTy tags fty := by rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    simp only [bind, Option.bind]; rw [hrb 1 hsz]
  | CTy.flt fk =>
    dsimp only
    cases hik : Sem.fltIntKind? fk with
    | none => rfl
    | some ik =>
      have hsz : ik.bytes ≤ sizeofTy tags fty := by
        rw [← sizeofTy_unqual, hu]; cases fk <;> simp [Sem.fltIntKind?] at hik <;> subst hik <;> unfold sizeofTy sizeofAux <;> decide
      simp only [hb, hb', hal_eq, bind, Option.bind]
      congr 2; funext _; rw [hrb ik.bytes hsz]
  | CTy.void | CTy.const_ _ | CTy.structTy _ | CTy.unionTy _
  | CTy.anonStruct _ | CTy.anonUnion _ | CTy.typedef _ _
  | CTy.aligned _ _ | CTy.atomic _ | CTy.int128 _ | CTy.vector _ _ => rfl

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
          fun _ hf => False.elim hf, fun _ _ hf => False.elim hf, fun _ _ hf => nomatch hf⟩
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


/-! ## Section 4 — `inflate_table` Framing, `inflate_table_vcFn`, & `frozenInftreesSpecs` -/

section InflateTableSpec

private theorem frozenInflateTablePost_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_in m1 m2 : Mem} {os_in os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hp : FrozenInflateTablePost prog gEnv m0 os0 m_in os_in args rv m1 os') :
    FrozenInflateTablePost prog gEnv m0 os0 m_in os_in args rv m2 os' := by
  rcases hp with ⟨⟨hos, hlib, r, hret, hr, tc, cv, lp, tp, bp, wp, lb, tpb, bpb, tb, wb,
    loff, tpo, bpo, toff, woff, cap, root0, hargs, hlp, htp, hbp, htp_rd, hbp_rd, hwp, hcapE,
    hfp, hsp, hout, herr, hok⟩,
    tc2, lp2, cv2, tp2, bp2, wp2, tpb2, bpb2, tb2, wb2, tpo2, bpo2, toff2, woff2, cap2,
    hargs2, htp2, htp_rd2, hbp2, hwp2, hcap2, heff⟩
  have hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os' := by
    rcases hlib with ⟨hall, hnon, hbase⟩
    obtain ⟨eb, heb, hrest⟩ := hbase.errnoValid
    exact ⟨hall, hnon, fun b hm0 hne => (hblks b).trans (hbase.roGlobals b hm0 hne),
      hbase.errnoBlkEq, ⟨eb, (hblks _).trans heb, hrest⟩,
      fun _ hf => False.elim hf, fun _ _ hf => False.elim hf, fun _ _ hf => nomatch hf⟩
  refine ⟨⟨hos, hlib2, r, hret, hr, tc, cv, lp, tp, bp, wp, lb, tpb, bpb, tb, wb,
    loff, tpo, bpo, toff, woff, cap, root0, hargs, hlp, htp, hbp, htp_rd, hbp_rd, hwp, hcapE,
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
    loff, tpo, bpo, toff, woff, cap, root0', hargs, hlp, htp, hbp, htp_rd, hbp_rd, hwp, hcapE,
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
    loff0, tpo0, bpo0, toff0, woff0, cap, root0', hargs0, hlp0, htp0, hbp0, htp_rd0, ?_, hwp0, hcapE,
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

private theorem inflate_table_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      inftreesTU_fn_inflate_table (inflateTableAnn prog)
      (InflateTablePre prog gEnv m0 os0) (FrozenInflateTablePost prog gEnv m0 os0) := by
  intro m os args _ _ hpre
  obtain ⟨ctx, rfl⟩ := TableCtx.of_pre h hpre
  rw [inflateTableAnn_eq_block]
  unfold vcStmt vcStmtGen
  have hsplit1 : inflateTableBodyList prog =
      (inflateTableBodyList prog).take 28 ++ (inflateTableBodyList prog).drop 28 :=
    (List.take_append_drop 28 _).symm
  have hsplit2 : (inflateTableBodyList prog).drop 28 =
      ((inflateTableBodyList prog).drop 28).take 7 ++ (inflateTableBodyList prog).drop 35 := by
    simpa only [List.drop_drop] using (List.take_append_drop 7 ((inflateTableBodyList prog).drop 28)).symm
  have hsplit3 : (inflateTableBodyList prog).drop 35 =
      ((inflateTableBodyList prog).drop 35).take 14 ++ (inflateTableBodyList prog).drop 49 := by
    simpa only [List.drop_drop] using (List.take_append_drop 14 ((inflateTableBodyList prog).drop 35)).symm
  have hnolbl := annHasLabel_inflateTableBody prog
  rw [hsplit1]
  apply vcStmtListGen_append (J := Stage0Post ctx)
    (fun lbl => annHasLabelList_take 28 _ (hnolbl lbl))
    (fun lbl => annHasLabelList_drop 28 _ (hnolbl lbl))
  · exact stage0_vc userExt ctx _ (fun _ hs => hs)
  · intro s0 hs0
    rw [hsplit2]
    apply vcStmtListGen_append (J := Stage1Post ctx)
      (fun lbl => annHasLabelList_take 7 _ (annHasLabelList_drop 28 _ (hnolbl lbl)))
      (fun lbl => annHasLabelList_drop 35 _ (hnolbl lbl))
    · exact stage1_vc userExt ctx _ (fun _ _ _ hp => hp) (fun _ hs => hs) hs0
    · intro s1 hs1
      rw [hsplit3]
      apply vcStmtListGen_append (J := Stage2Post ctx)
        (fun lbl => annHasLabelList_take 14 _ (annHasLabelList_drop 35 _ (hnolbl lbl)))
        (fun lbl => annHasLabelList_drop 49 _ (hnolbl lbl))
      · exact stage2_vc userExt ctx _ (fun _ _ _ hp => hp) (fun _ hs => hs) hs1
      · intro s2 hs2
        exact stage3_vc userExt ctx _ (fun _ _ _ hp => hp) hs2

private noncomputable def inflateTableSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inftreesTU_fn_inflate_table
      (InflateTablePre prog gEnv m0 os0) (FrozenInflateTablePost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    inftreesTU_fn_inflate_table (inflateTableAnn prog)
    (InflateTablePre prog gEnv m0 os0) (FrozenInflateTablePost prog gEnv m0 os0)
    h.prog_fns_inflate_table (inflateTableAnn_erase prog)
    (fun p hp => by
      simp only [inftreesTU_fn_inflate_table, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (Or.inl rfl)
    (fun hle hblks hp => frozenInflateTablePost_ext hle hblks hp)
    (fun hslot hpre => inflateTablePre_stackSlotExt hslot hpre)
    (fun hslot hpre hpost => frozenInflateTablePost_stack hslot hpre hpost)
    (fun hslot hpre hpost => frozenInflateTablePost_drop hslot hpre hpost)
    (inflate_table_vcFn h userExt)

/-- Complete `FrozenInftreesSpecs` bundle (`inflate_table` + `inflate_fixed`) for `inftrees.c`. -/
noncomputable def frozenInftreesSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenInftreesSpecs prog gEnv m0 os0 userExt where
  inflate_table := inflateTableSpec h userExt
  inflate_fixed := inflateFixedSpec h userExt

end InflateTableSpec

end Zlib.Proof

