import VCGen.SymHeap
import Zlib.Proof.Core.AutoHelpers
import Zlib.Proof.Core.LocalLift

/-!
# Zlib Symbolic Heap Bridge, Auto-Symbol Lookup, and Spec Lifters (`Zlib.Proof.SymHeapBridge`)

Connects the domain-agnostic `C99.Proof.SymHeap` engine to `Zlib.Spec` and `Zlib.Proof.FrozenSpecs`:
1. `StructSchemaComplete` certificate for `inflateStateSchema`.
2. One-shot `readField?` / `readNatField?` / `readIntField?` extractors and unchanged-field
   frame lemmas directly from `SymHeap1` / `SymHeap2`.
3. Zero-side-condition exit extractors (`libGlobalsOk`, `framePreserved`, `stackPostPreserved`,
   `preservesOutsideRange1`, `noHeapLeak`) and `congr_blocks` / `StackSlotExt.drop_*` helpers.
4. `InflateStateInv` -> `StructAt` / `SymHeap2` constructors and field-read extractors.
5. Automatic Zlib global-array, enum-constant, and function-prototype VCGen lookup lemmas and
   tactics (`vc_zlib_env`, `vc_zlib_enum`, `vc_zlib_step`).
6. Compact `FrozenCallSpec` & `ContractSafe` lifters (`FrozenCallSpec.of_vcFn_ro`,
   `FrozenCallSpec.of_vcFn_ro_lib`, `FrozenCallSpec.of_vcFn_localEffect`,
   `CallSpec.to_contractSafe_ro`, `CallSpec.to_contractSafe_zlib`) eliminating `StackSlotExt` /
   `dropBlks` boilerplate.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec

/-! ## 1. `StructSchemaComplete` Certificate for `inflateStateSchema` -/

theorem inflateStateSchemaComplete :
    StructSchemaComplete (progOfTUs Zlib.allFiles).tags inflateStateSchema := by
  intro fld foff fty hfl
  by_cases hmem_nm : fld ∈ inflateStateSchema.fields.map (·.name)
  · rcases List.mem_map.mp hmem_nm with ⟨fd, hmem, rfl⟩
    have hfl' := inflateStateLayoutOK.fieldLayoutSome fd hmem
    rw [hfl'] at hfl
    injection hfl with hp
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    exact ⟨fd, hmem, rfl, rfl, rfl⟩
  · dsimp only [inflateStateSchema] at hfl hmem_nm
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem_nm
    rw [fieldLayout_inflate_state_eq] at hfl
    rcases hmem_nm with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32,
      h33, h34, h35, h36, h37⟩
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32,
      h33, h34, h35, h36, h37, ↓reduceIte] at hfl
    cases hfl

theorem inflateStateSchemaComplete_of_props {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzProps prog gEnv m0 os0) :
    StructSchemaComplete prog.tags inflateStateSchema :=
  h.prog_tags_eq ▸ inflateStateSchemaComplete

theorem inflateStateSchemaComplete_of_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    StructSchemaComplete prog.tags inflateStateSchema :=
  inflateStateSchemaComplete_of_props h.base

/-! ## 2. `StructAt` / `SymHeap` <-> `readField?` / `readNatField?` / `readIntField?` Bridges -/

macro "zlib_schema_field_tac" : tactic => `(tactic|
  (try dsimp only [inflateStateSchema, zStreamSchema]
   vc_schema_field_tac))

macro "zlib_bv_val_tac" : tactic => `(tactic|
  first
  | rfl
  | (simp only [IntKind.bits, BitVec.ofInt_ofNat, BitVec.toNat_ofNat, BitVec.toInt_ofNat,
       BitVec.toInt_neg, BitVec.toNat_neg, BitVec.ofInt_neg,
       Nat.reducePow, Nat.reduceMod, Nat.reduceSub, Nat.reduceLT, Nat.reduceMul,
       Int.reducePow, Int.reduceMod, Int.reduceSub, Int.reduceNeg, Int.reduceLT,
       ↓reduceIte]
     try omega)
  | (simp [IntKind.bits]; try omega))

theorem _root_.VCGen.StructAt.readField?_eq
    {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {stTag fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy stTag := by rfl)
    (hf : schema.field? fld = some fd := by zlib_schema_field_tac)
    (hv : vals fld = some v := by vc_field_vals_tac) :
    readField? tags m (.ptr b off) stTag fld = some v := by
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? tags (.structTy stTag) fld = some (fd.off, fd.ty) := by
    rw [← hty, ← hname]; exact hs.layoutOK.fieldLayoutSome fd hmem
  unfold readField?
  simp only [hfl, bind, Option.bind]
  exact hs.readField hf hv

theorem _root_.VCGen.StructAt.readNatField?_u32
    {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {stTag fld : String} {fd : FieldDesc} {bv : BitVec 32} {n : Nat}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy stTag := by rfl)
    (hf : schema.field? fld = some fd := by zlib_schema_field_tac)
    (hv : vals fld = some (.int .u32 bv) := by vc_field_vals_tac)
    (hn : bv.toNat = n := by zlib_bv_val_tac) :
    readNatField? tags m (.ptr b off) stTag fld = some n := by
  subst hn
  unfold readNatField?
  rw [hs.readField?_eq hty hf hv]
  rfl

theorem _root_.VCGen.StructAt.readNatField?_u64
    {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {stTag fld : String} {fd : FieldDesc} {bv : BitVec 64} {n : Nat}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy stTag := by rfl)
    (hf : schema.field? fld = some fd := by zlib_schema_field_tac)
    (hv : vals fld = some (.int .u64 bv) := by vc_field_vals_tac)
    (hn : bv.toNat = n := by zlib_bv_val_tac) :
    readNatField? tags m (.ptr b off) stTag fld = some n := by
  subst hn
  unfold readNatField?
  rw [hs.readField?_eq hty hf hv]
  rfl

theorem _root_.VCGen.StructAt.readIntField?_i32
    {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {stTag fld : String} {fd : FieldDesc} {bv : BitVec 32} {z : Int}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy stTag := by rfl)
    (hf : schema.field? fld = some fd := by zlib_schema_field_tac)
    (hv : vals fld = some (.int .i32 bv) := by vc_field_vals_tac)
    (hz : bv.toInt = z := by zlib_bv_val_tac) :
    readIntField? tags m (.ptr b off) stTag fld = some z := by
  subst hz
  unfold readIntField?
  rw [hs.readField?_eq hty hf hv]
  rfl

theorem _root_.VCGen.StructAt.toTypedCell
    {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {vals : FieldVals}
    (hs : StructAt tags m b off schema true vals) :
    TypedCell tags m (.ptr b off) schema.ty := by
  rcases hs.cell with ⟨blk, hb, hrw, hin, hal⟩
  refine ⟨b, off, blk, rfl, hb, hrw rfl, ?_, ?_⟩
  · simpa [hs.layoutOK.sizeEq] using hin
  · simpa [hs.layoutOK.alignEq] using hal

/-- Unchanged-field `readField?` equality for any field outside `written` when `schema` is complete. -/
theorem _root_.VCGen.SymHeap1.readField?_unchanged
    {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b : BlockId} {off : Int64} {schema : StructSchema}
    {vals : FieldVals} {written : List String} {freed : BlockId → Prop}
    {stTag fld : String}
    (sh : SymHeap1 tags mInit osInit m os b off schema vals written freed)
    (hcomp : StructSchemaComplete tags schema)
    (hty : schema.ty = .structTy stTag)
    (hnw : fld ∉ written) :
    readField? tags m (.ptr b off) stTag fld =
      readField? tags mInit (.ptr b off) stTag fld := by
  unfold readField?
  rw [← hty]
  cases hfl : fieldLayout? tags schema.ty fld with
  | none => rfl
  | some p =>
    dsimp only [bind, Option.bind]
    exact sh.readVal_unchanged hcomp hfl hnw

/-- Unchanged-field `readField?` equality for a known schema field `schema.field? fld = some fd`
(does NOT require `StructSchemaComplete`!). -/
theorem _root_.VCGen.SymHeap1.readField?_unchanged_of_field
    {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b : BlockId} {off : Int64} {schema : StructSchema}
    {vals : FieldVals} {written : List String} {freed : BlockId → Prop}
    {stTag fld : String} {fd : FieldDesc}
    (sh : SymHeap1 tags mInit osInit m os b off schema vals written freed)
    (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd)
    (hnw : fld ∉ written) :
    readField? tags m (.ptr b off) stTag fld =
      readField? tags mInit (.ptr b off) stTag fld := by
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? tags (.structTy stTag) fld = some (fd.off, fd.ty) := by
    rw [← hty, ← hname]; exact sh.sAt.layoutOK.fieldLayoutSome fd hmem
  unfold readField?
  simp only [hfl, bind, Option.bind]
  exact sh.unchanged fd hmem (hname ▸ hnw)

abbrev _root_.VCGen.SymHeap1.mem {tags : TypeEnv} {mInit : Mem} {osInit : OSState}
    {m : Mem} {os : OSState} {b : BlockId} {off : Int64} {schema : StructSchema}
    {vals : FieldVals} {written : List String} {freed : BlockId → Prop}
    (_ : SymHeap1 tags mInit osInit m os b off schema vals written freed) : Mem := m

abbrev _root_.VCGen.SymHeap2.mem {tags : TypeEnv} {mInit : Mem} {osInit : OSState}
    {m : Mem} {os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop}
    (_ : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed) : Mem := m

theorem _root_.VCGen.SymHeap2.readField?_unchanged1
    {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop} {stTag fld : String}
    (sh : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hcomp : StructSchemaComplete tags schema1)
    (hty : schema1.ty = .structTy stTag)
    (hnw : fld ∉ w1) :
    readField? tags m (.ptr b1 off1) stTag fld =
      readField? tags mInit (.ptr b1 off1) stTag fld := by
  unfold readField?
  rw [← hty]
  cases hfl : fieldLayout? tags schema1.ty fld with
  | none => rfl
  | some p =>
    dsimp only [bind, Option.bind]
    exact sh.readVal_unchanged1 hcomp hfl hnw

theorem _root_.VCGen.SymHeap2.readField?_unchanged1_of_field
    {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop} {stTag fld : String} {fd : FieldDesc}
    (sh : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hty : schema1.ty = .structTy stTag)
    (hf : schema1.field? fld = some fd)
    (hnw : fld ∉ w1) :
    readField? tags m (.ptr b1 off1) stTag fld =
      readField? tags mInit (.ptr b1 off1) stTag fld := by
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? tags (.structTy stTag) fld = some (fd.off, fd.ty) := by
    rw [← hty, ← hname]; exact sh.s1.layoutOK.fieldLayoutSome fd hmem
  unfold readField?
  simp only [hfl, bind, Option.bind]
  exact sh.unchanged1 fd hmem (hname ▸ hnw)

theorem _root_.VCGen.SymHeap2.readField?_unchanged2
    {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop} {stTag fld : String}
    (sh : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hcomp : StructSchemaComplete tags schema2)
    (hty : schema2.ty = .structTy stTag)
    (hnw : fld ∉ w2) :
    readField? tags m (.ptr b2 off2) stTag fld =
      readField? tags mInit (.ptr b2 off2) stTag fld := by
  unfold readField?
  rw [← hty]
  cases hfl : fieldLayout? tags schema2.ty fld with
  | none => rfl
  | some p =>
    dsimp only [bind, Option.bind]
    exact sh.readVal_unchanged2 hcomp hfl hnw

theorem _root_.VCGen.SymHeap2.readNatField?_unchanged2
    {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop} {stTag fld : String}
    (sh : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hcomp : StructSchemaComplete tags schema2)
    (hty : schema2.ty = .structTy stTag)
    (hnw : fld ∉ w2) :
    readNatField? tags m (.ptr b2 off2) stTag fld =
      readNatField? tags mInit (.ptr b2 off2) stTag fld := by
  unfold readNatField?
  rw [sh.readField?_unchanged2 hcomp hty hnw]

theorem _root_.VCGen.SymHeap2.readIntField?_unchanged2
    {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop} {stTag fld : String}
    (sh : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hcomp : StructSchemaComplete tags schema2)
    (hty : schema2.ty = .structTy stTag)
    (hnw : fld ∉ w2) :
    readIntField? tags m (.ptr b2 off2) stTag fld =
      readIntField? tags mInit (.ptr b2 off2) stTag fld := by
  unfold readIntField?
  rw [sh.readField?_unchanged2 hcomp hty hnw]

/-! ## 3. Zero-Side-Condition Exit Framing & `congr_blocks` / `StackSlotExt` Helpers -/

theorem _root_.VCGen.SymHeap1.libGlobalsOk
    {prog : Prog} {gEnv : Env} {m0 mInit m : Mem} {os0 osInit os : OSState}
    {b : BlockId} {off : Int64} {schema : StructSchema}
    {vals : FieldVals} {written : List String} {freed : BlockId → Prop}
    (sh : SymHeap1 prog.tags mInit osInit m os b off schema vals written freed)
    (hlib : LibGlobalsOk prog gEnv m0 os0 mInit osInit) :
    LibGlobalsOk prog gEnv m0 os0 m os := by
  refine LocalEffect.to_libGlobalsOk hlib sh.eff (fun x hm0x hne => ⟨?_, id, ?_⟩)
  · rintro ⟨r, hr, hrx⟩
    rcases Option.isSome_iff_exists.mp hm0x with ⟨blk0, hblk0⟩
    have hro0 := hlib.2.1.1 x blk0 hblk0 hne
    have hinit_x : mInit.blocks x = some blk0 := (hlib.2.2.roGlobals x hm0x hne).trans hblk0
    simp only [List.mem_singleton] at hr; subst hr
    have hxb : x = b := hrx.symm
    rw [hxb] at hinit_x
    rcases sh.sAt.cell with ⟨sblk, hsblk, hrw, _⟩
    obtain ⟨blk', hb', hmeta, _⟩ := sh.eff.2.2.2.1 b blk0 hinit_x
      (Or.inl ⟨(b, off.toInt.toNat, off.toInt.toNat + schema.size), .head _, rfl⟩) sh.notFreed
    rw [hsblk] at hb'; cases hb'
    have hp := hmeta.2.2.1; rw [hrw rfl, hro0.1] at hp; cases hp
  · intro hf
    rcases Option.isSome_iff_exists.mp hm0x with ⟨blk0, hblk0⟩
    have hro0 := hlib.2.1.1 x blk0 hblk0 hne
    have hinit_x : mInit.blocks x = some blk0 := (hlib.2.2.roGlobals x hm0x hne).trans hblk0
    obtain ⟨fblk, hfblk, hfk, _⟩ := sh.eff.2.2.2.2.1 x hf
    rw [hinit_x] at hfblk; cases hfblk; rw [hro0.2] at hfk; cases hfk

theorem _root_.VCGen.SymHeap1.framePreserved
    {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b : BlockId} {off : Int64} {schema : StructSchema}
    {vals : FieldVals} {written : List String}
    (sh : SymHeap1 tags mInit osInit m os b off schema vals written (fun _ => False)) :
    FramePreserved mInit m (fun x => x = b) := by
  refine LocalEffect.to_framePreserved sh.eff (fun x _ hna => ⟨?_, id, id⟩) (fun _ _ _ => id)
  rintro ⟨r, hr, hrx⟩
  simp only [List.mem_singleton] at hr; subst hr
  exact hna hrx.symm

theorem _root_.VCGen.SymHeap1.stackPostPreserved
    {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b : BlockId} {off : Int64} {schema : StructSchema}
    {vals : FieldVals} {written : List String} {freed : BlockId → Prop}
    (sh : SymHeap1 tags mInit osInit m os b off schema vals written freed) :
    StackPostPreserved mInit m (fun x => x = b) := by
  refine LocalEffect.to_stackPostPreserved sh.eff (fun x htm => ?_)
  rcases htm with ⟨r, hr, hrx⟩ | hf
  · simp only [List.mem_singleton] at hr; subst hr; exact hrx.symm
  · exact False.elim hf

theorem _root_.VCGen.SymHeap2.libGlobalsOk
    {prog : Prog} {gEnv : Env} {m0 mInit m : Mem} {os0 osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop}
    (sh : SymHeap2 prog.tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hlib : LibGlobalsOk prog gEnv m0 os0 mInit osInit) :
    LibGlobalsOk prog gEnv m0 os0 m os := by
  refine LocalEffect.to_libGlobalsOk hlib sh.eff (fun x hm0x hne => ⟨?_, id, ?_⟩)
  · rintro ⟨r, hr, hrx⟩
    rcases Option.isSome_iff_exists.mp hm0x with ⟨blk0, hblk0⟩
    have hro0 := hlib.2.1.1 x blk0 hblk0 hne
    have hinit_x : mInit.blocks x = some blk0 := (hlib.2.2.roGlobals x hm0x hne).trans hblk0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · have hxb1 : x = b1 := hrx.symm
      rw [hxb1] at hinit_x
      rcases sh.s1.cell with ⟨sblk, hsblk, hrw, _⟩
      obtain ⟨blk', hb', hmeta, _⟩ := sh.eff.2.2.2.1 b1 blk0 hinit_x
        (Or.inl ⟨(b1, off1.toInt.toNat, off1.toInt.toNat + schema1.size), .head _, rfl⟩) sh.notFreed1
      rw [hsblk] at hb'; cases hb'
      have hp := hmeta.2.2.1; rw [hrw rfl, hro0.1] at hp; cases hp
    · have hxb2 : x = b2 := hrx.symm
      rw [hxb2] at hinit_x
      rcases sh.s2.cell with ⟨sblk, hsblk, hrw, _⟩
      obtain ⟨blk', hb', hmeta, _⟩ := sh.eff.2.2.2.1 b2 blk0 hinit_x
        (Or.inl ⟨(b2, off2.toInt.toNat, off2.toInt.toNat + schema2.size),
          .tail _ (.head _), rfl⟩) sh.notFreed2
      rw [hsblk] at hb'; cases hb'
      have hp := hmeta.2.2.1; rw [hrw rfl, hro0.1] at hp; cases hp
  · intro hf
    rcases Option.isSome_iff_exists.mp hm0x with ⟨blk0, hblk0⟩
    have hro0 := hlib.2.1.1 x blk0 hblk0 hne
    have hinit_x : mInit.blocks x = some blk0 := (hlib.2.2.roGlobals x hm0x hne).trans hblk0
    obtain ⟨fblk, hfblk, hfk, _⟩ := sh.eff.2.2.2.2.1 x hf
    rw [hinit_x] at hfblk; cases hfblk; rw [hro0.2] at hfk; cases hfk

theorem _root_.VCGen.SymHeap2.framePreserved
    {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    (sh : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 (fun _ => False)) :
    FramePreserved mInit m (fun x => x = b1 ∨ x = b2) := by
  refine LocalEffect.to_framePreserved sh.eff (fun x _ hna => ⟨?_, id, id⟩) (fun _ _ _ => id)
  rintro ⟨r, hr, hrx⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hna (Or.inl hrx.symm)
  · exact hna (Or.inr hrx.symm)

theorem _root_.VCGen.SymHeap2.stackPostPreserved1_of_heap2
    {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop}
    (sh : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hheap2 : ∃ blk2, mInit.blocks b2 = some blk2 ∧ blk2.kind = .heap) :
    StackPostPreserved mInit m (fun x => PtrBlock (.ptr b1 off1) = some x) := by
  rcases hheap2 with ⟨blk2, hb2, hk2⟩
  rcases sh.eff with ⟨hnext, _, hp, hm, hfr, _⟩
  refine ⟨hnext, fun b blk hb hk => ?_⟩
  have hnf : ¬ freed b := by
    intro hf
    obtain ⟨blk0, hb0, hk0, _⟩ := hfr b hf
    rw [hb] at hb0; cases hb0; rw [hk] at hk0; cases hk0
  have hne2 : b ≠ b2 := by
    intro heq; subst heq; rw [hb] at hb2; cases hb2; rw [hk] at hk2; cases hk2
  refine ⟨fun hnm => ?_, ?_⟩
  · have hne1 : b ≠ b1 := fun heq => hnm (by simp [PtrBlock, heq])
    have hnt : ¬ TouchesBlock
        [(b1, off1.toInt.toNat, off1.toInt.toNat + schema1.size),
         (b2, off2.toInt.toNat, off2.toInt.toNat + schema2.size)] b := by
      rintro ⟨r, hr, hrb⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hne1 hrb.symm
      · exact hne2 hrb.symm
    rw [hp b (by simp [hb]) hnt id hnf, hb]
  · by_cases htm : TouchesBlock
        [(b1, off1.toInt.toNat, off1.toInt.toNat + schema1.size),
         (b2, off2.toInt.toNat, off2.toInt.toNat + schema2.size)] b
    · obtain ⟨blk', hb', hmeta, _⟩ := hm b blk hb (Or.inl htm) hnf
      exact ⟨blk', hb', hmeta.2.2.2.1.trans hk⟩
    · have heq := hp b (by simp [hb]) htm id hnf
      exact ⟨blk, heq.trans hb, hk⟩

theorem _root_.VCGen.SymHeap2.preservesOutsideRange1
    {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop}
    (sh : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed) :
    PreservesOutsideRange mInit m b1 off1 schema1.size := by
  have h0 : 0 ≤ off1.toInt := (StructAt.inBounds sh.s1).1
  refine LocalEffect.to_preservesOutsideRange sh.eff id sh.notFreed1 (fun i hin => ?_)
  rcases hin with ⟨r, hr, hrb, hlo, hhi⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · dsimp only at hlo hhi; omega
  · dsimp only at hrb; exact False.elim (sh.hne hrb.symm)

theorem _root_.VCGen.SymHeap2.noHeapLeak
    {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed owned' : BlockId → Prop}
    (sh : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed) :
    NoHeapLeak mInit m owned' :=
  LocalEffect.to_noHeapLeak sh.eff (fun _ h => False.elim h)

/-! ### Block-Extensionality (`congr_blocks`) & `StackSlotExt.drop_*` One-Liners -/

theorem LibGlobalsOk.congr_blocks {prog : Prog} {gEnv : Env} {m0 m1 m2 : Mem} {os0 os : OSState}
    (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m1 os) :
    LibGlobalsOk prog gEnv m0 os0 m2 os := by
  rcases hlib with ⟨hall, hnon, hbase⟩
  obtain ⟨eb, heb, hrest⟩ := hbase.errnoValid
  exact ⟨hall, hnon, fun b hm0 hne => (hblks b).trans (hbase.roGlobals b hm0 hne),
    hbase.errnoBlkEq, ⟨eb, (hblks _).trans heb, hrest⟩,
    fun _ hf => False.elim hf, fun _ _ hf => False.elim hf, fun _ _ hf => nomatch hf⟩

theorem FramePreserved.congr_blocks_right {m m1 m2 : Mem} {S : BlockSet}
    (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hfp : FramePreserved m m1 S) :
    FramePreserved m m2 S :=
  ⟨fun b hs hna => (hblks b).trans (hfp.1 b hs hna),
   fun b blk hn hs hna => hfp.2 b blk hn ((hblks b).symm.trans hs) hna⟩

theorem StackPostPreserved.congr_blocks_right {m m1 m2 : Mem} {S : BlockSet}
    (hle : m1.nextBlock ≤ m2.nextBlock)
    (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hsp : StackPostPreserved m m1 S) :
    StackPostPreserved m m2 S :=
  ⟨Nat.le_trans hsp.1 hle, fun b blk hb hk =>
    ⟨fun hnm => (hblks b).trans ((hsp.2 b blk hb hk).1 hnm),
     let ⟨blk', hb', hk'⟩ := (hsp.2 b blk hb hk).2; ⟨blk', (hblks b).trans hb', hk'⟩⟩⟩

theorem PreservesOutsideRange.congr_blocks_right {m m1 m2 : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (hblks : ∀ x, m2.blocks x = m1.blocks x)
    (hp : PreservesOutsideRange m m1 b off len) :
    PreservesOutsideRange m m2 b off len :=
  ⟨fun blk hb => let ⟨blk', hb', hm⟩ := hp.1 blk hb; ⟨blk', (hblks b).trans hb', hm⟩,
   fun blk hb => let ⟨blk', hb', hby⟩ := hp.2 blk hb; ⟨blk', (hblks b).trans hb', hby⟩⟩

theorem NoHeapLeak.congr_blocks_right {m m1 m2 : Mem} {owned' : BlockSet}
    (hblks : ∀ x, m2.blocks x = m1.blocks x)
    (hnhl : NoHeapLeak m m1 owned') :
    NoHeapLeak m m2 owned' :=
  fun b blk hs hk => hnhl b blk ((hblks b).symm.trans hs) hk

theorem InflateStateInv.congr_all_blocks {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem}
    {sb : BlockId} {soff : Int64} {iw : InflateWitness}
    (hblks : ∀ x, m2.blocks x = m1.blocks x)
    (hinv : InflateStateInv tags gEnv m1 (.ptr sb soff) iw) :
    InflateStateInv tags gEnv m2 (.ptr sb soff) iw :=
  hinv.congr_blocks rfl (fun b _ => hblks b)
    ⟨readField?_congr_block tags (hblks sb), readField?_congr_block tags (hblks sb),
     readField?_congr_block tags (hblks sb), readField?_congr_block tags (hblks sb)⟩
    (fun b _ _ _ _ => hblks b)

theorem _root_.VCGen.StackSlotExt.drop_inflateStateInv
    {tags : TypeEnv} {gEnv : Env} {m_clean m m_after : Mem}
    {sb : BlockId} {soff : Int64} {iw : InflateWitness} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hsb_not : sb ∉ bs)
    (hinv_a : InflateStateInv tags gEnv m_after (.ptr sb soff) iw) :
    InflateStateInv tags gEnv (dropBlks m_after bs) (.ptr sb soff) iw := by
  have hsb_eq : (dropBlks m_after bs).blocks sb = m_after.blocks sb :=
    dropBlks_blocks_not_mem m_after bs hsb_not
  refine hinv_a.congr_blocks rfl ?_
    ⟨readField?_congr_block tags hsb_eq, readField?_congr_block tags hsb_eq,
     readField?_congr_block tags hsb_eq, readField?_congr_block tags hsb_eq⟩ ?_
  · intro b hb
    obtain ⟨blk', hb', hk', _⟩ := hinv_a.owned_heap b hb
    exact dropBlks_blocks_not_mem m_after bs
      (hslot.drop_blocks_eq_of_nonStack hstk hb' (by rw [hk']; decide)).1
  · intro b blk hba hgl _
    exact dropBlks_blocks_not_mem m_after bs
      (hslot.drop_blocks_eq_of_nonStack hstk hba (by rw [hgl]; decide)).1

theorem _root_.VCGen.StackSlotExt.drop_noHeapLeak
    {m_clean m m_after : Mem} {owned' : BlockSet} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hnhl : NoHeapLeak m m_after owned') :
    NoHeapLeak m_clean (dropBlks m_after bs) owned' := by
  intro b blk hs hk
  by_cases hm : b ∈ bs
  · simp [dropBlks, hm] at hs
  · rw [dropBlks_blocks_not_mem m_after bs hm] at hs
    rcases hnhl b blk hs hk with hp | ho
    · left; rwa [← hslot.agree b hm]
    · exact Or.inr ho

/-! ## 4. `InflateStateInv` -> `StructAt` & Field-Read Extractors -/

/-- Extract a writable `StructAt` on `inflateStateSchema` directly from `InflateStateInv`,
using the 8-byte aligned pointer read of `inflate_state.strm` at offset `0`! -/
theorem inflateStateInv_to_structAt_empty {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {strmPtr : Val} {iw : InflateWitness}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hinv : InflateStateInv prog.tags gEnv m strmPtr iw) :
    StructAt prog.tags m iw.stBid 0 inflateStateSchema true FieldVals.empty := by
  have hok := inflateStateLayoutOK_of_init h
  have hrf_strm : readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "strm" = some strmPtr :=
    hinv.2.2.2.2.2.2.1
  unfold readField? at hrf_strm
  rw [h.prog_tags_eq, fieldLayout_inflate_state_strm, ← h.prog_tags_eq] at hrf_strm
  simp only [Int.ofNat_zero, bind, Option.bind] at hrf_strm
  have hrd_ptr : Sem.readVal prog.tags m iw.stBid 0
      (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))) = some strmPtr := by
    simpa [Sem.readVal, CTy.unqual] using hrf_strm
  exact HeapRwBlock.to_structAt_of_aligned hok hinv.1
    (fun blk hb => isAligned_8_of_readVal_ptr hb hrd_ptr)

private theorem readVal_int_inv_of_unqual {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {ik : IntKind} {val : Val}
    (hty : ty.unqual = .int ik)
    (hrd : Sem.readVal tags m b off ty = some val) :
    ∃ bv : BitVec ik.bits, val = .int ik bv := by
  unfold Sem.readVal at hrd
  rw [hty] at hrd
  dsimp only [CTy.intKind?, CTy.unqual] at hrd
  cases hb : m.blocks b with
  | none => rw [hb] at hrd; cases hrd
  | some blk =>
    rw [hb] at hrd
    dsimp only [bind, Option.bind] at hrd
    cases hal : Mem.isAligned blk off ik.align with
    | false => rw [hal] at hrd; simp [guard] at hrd
    | true =>
      rw [hal] at hrd
      simp only [guard_true] at hrd
      cases hrb : m.readBytes b off ik.bytes with
      | none => rw [hrb] at hrd; cases hrd
      | some bs =>
        rw [hrb] at hrd
        dsimp only [bind, Option.bind] at hrd
        cases hdec : Mem.decodeInt ik bs with
        | none => rw [hdec] at hrd; cases hrd
        | some bv =>
          rw [hdec] at hrd
          simp only [pure, Pure.pure, Option.some.injEq] at hrd
          exact ⟨bv, hrd.symm⟩

theorem readVal_of_readField?_schema {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {v : Val}
    (hok : StructLayoutOK tags schema)
    (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd)
    (hrf : readField? tags m (.ptr b off) stTag fld = some v) :
    Sem.readVal tags m b (Int64.ofInt (off.toInt + fd.off)) fd.ty = some v := by
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? tags (.structTy stTag) fld = some (fd.off, fd.ty) := by
    rw [← hty, ← hname]; exact hok.fieldLayoutSome fd hmem
  unfold readField? at hrf
  simpa [hfl] using hrf

theorem readVal_u32_of_readNatField?_schema {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema)
    (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .u32)
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    n < 2 ^ 32 ∧
      Sem.readVal tags m b (Int64.ofInt (off.toInt + fd.off)) fd.ty =
        some (.int .u32 (BitVec.ofNat IntKind.u32.bits n)) := by
  unfold readNatField? at hrn
  cases hrf : readField? tags m (.ptr b off) stTag fld with
  | none => simp [hrf] at hrn
  | some val =>
    have hrd := readVal_of_readField?_schema hok hty hf hrf
    obtain ⟨bv, rfl⟩ := readVal_int_inv_of_unqual hfty hrd
    simp only [hrf, bind, Option.bind, IntKind.signed, Bool.not_false, ↓reduceIte,
      Option.some.injEq] at hrn
    subst hrn
    have hlt : bv.toNat < 2 ^ 32 := by simpa [IntKind.bits] using bv.isLt
    exact ⟨hlt, by simpa using hrd⟩

theorem readVal_i32_of_readIntField?_schema {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {z : Int}
    (hok : StructLayoutOK tags schema)
    (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .i32)
    (hri : readIntField? tags m (.ptr b off) stTag fld = some z) :
    -2 ^ 31 ≤ z ∧ z < 2 ^ 31 ∧
      Sem.readVal tags m b (Int64.ofInt (off.toInt + fd.off)) fd.ty =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits z)) := by
  unfold readIntField? at hri
  cases hrf : readField? tags m (.ptr b off) stTag fld with
  | none => simp [hrf] at hri
  | some val =>
    have hrd := readVal_of_readField?_schema hok hty hf hrf
    obtain ⟨bv, rfl⟩ := readVal_int_inv_of_unqual hfty hrd
    simp only [hrf, bind, Option.bind, Option.some.injEq] at hri
    subst hri
    have hle : -2 ^ 31 ≤ bv.toInt := by simpa [IntKind.bits] using BitVec.le_toInt (x := bv)
    have hlt : bv.toInt < 2 ^ 31 := by simpa [IntKind.bits] using BitVec.toInt_lt (x := bv)
    exact ⟨hle, hlt, by simpa using hrd⟩

/-! ## 5. Automatic Zlib Symbol / Enum / Prototype VCGen Lookups -/

theorem vcExprR_var_global_array
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x : String} {b : BlockId} {el : CTy} {cnt? : Option Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hreg : s.regs.lookup x = none)
    (hstk : s.stack.lookup x = none)
    (hlu : baseEnv.lookup x = some (b, .array el cnt?))
    (hk : K (.ptr b 0) (.ptr el) s mv mh) :
    vcExprR prog cfg contracts baseEnv s mv mh (.var x) K := by
  unfold vcExprR
  rw [hreg, hstk, hlu]
  unfold vcReadHeapPlace
  simpa [CTy.unqual, CTy.decay] using hk

theorem vcExprR_var_enum
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x : String} {ev : Int}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzProps prog gEnv m0 os0)
    (hreg : s.regs.lookup x = none)
    (hstk : s.stack.lookup x = none)
    (hng : x ∉ allGlobalVarNames)
    (henum : Sem.enumConst? (progOfTUs Zlib.allFiles).tags x = some ev)
    (hk : K (Sem.ofIntCast .i32 ev) (.int .i32) s mv mh) :
    vcExprR prog cfg contracts gEnv s mv mh (.var x) K := by
  unfold vcExprR
  rw [hreg, hstk, h.gEnv_lookup_none x hng, h.prog_tags_eq, henum]
  exact hk

theorem vcExprR_var_fnProto
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x : String} {rt : CTy} {ptys : List CTy} {va : Bool}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzProps prog gEnv m0 os0)
    (hreg : s.regs.lookup x = none)
    (hstk : s.stack.lookup x = none)
    (hng : x ∉ allGlobalVarNames)
    (hne : x ∉ allEnumConstNames)
    (hproto : prog.fnProtos x = some (rt, ptys, va))
    (hk : K (.fnPtr x) (.fnPtr rt ptys va) s mv mh) :
    vcExprR prog cfg contracts gEnv s mv mh (.var x) K := by
  unfold vcExprR
  rw [hreg, hstk, h.gEnv_lookup_none x hng, h.prog_tags_eq, enumConst_none_of_not_mem hne, hproto]
  exact hk

section VcZlibEnvElab
open Lean Meta Elab Tactic

/-- Automatically find `prog.fnStatics "<fn>"` syntactically in the goal (without unfolding postconditions!)
and rewrite `prog.fnStatics "<fn>" ++ prog.globalEnv` to `gEnv` using `h : InitLibzAllProps`. -/
elab "vc_zlib_env " h:ident : tactic => withMainContext do
  let tgt ← getMainTarget
  let extractFn? (e : Expr) : Option String :=
    if e.isAppOfArity ``Prog.fnStatics 2 then
      match e.getAppArgs[1]! with | .lit (.strVal s) => some s | _ => none
    else
      match e with
      | .app (.proj ``Prog _ _) (.lit (.strVal s)) => some s
      | _ => none
  match tgt.find? (fun e => (extractFn? e).isSome) >>= extractFn? with
  | some fnName =>
    let propIdent := mkIdent (Name.mkSimple ("prog_fnStatics_" ++ fnName))
    evalTactic (← `(tactic| rw [($h).$propIdent, List.nil_append, ($h).globalEnv_eq]))
  | none =>
    evalTactic (← `(tactic| rw [($h).globalEnv_eq]))

end VcZlibEnvElab

/-! ## 6. Compact `FrozenCallSpec` & `ContractSafe` Lifters -/

/-- Lift a read-only `vcFn` proof (`MemBlocksUnchanged m m' ∧ os' = os ∧ pureRet args rv`,
where `pureRet` does not mention `m` or `m'`) to `FrozenCallSpec` with **zero** `hpost_ext`,
`hpost_stack`, or `hpost_drop` obligations! -/
noncomputable def FrozenCallSpec.of_vcFn_ro
    {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (specs : SpecEnv prog cfg ext) (fn : FnDef) (annBody : AnnStmt)
    (pre : Mem → OSState → List Val → Prop)
    (pureRet : List Val → Val → Prop)
    (hfn : prog.fns fn.name = some fn)
    (herase : annBody.erase = fn.body)
    (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret_ty : fn.retTy.isVoid = false ∨
      (fn.retTy = .void ∧ ∀ args' rv, pureRet args' rv → rv = .void))
    (hpre_mono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → pre m os args)
    (hvc : vcFn prog cfg specs fn annBody pre
      (fun m os args rv m' os' => MemBlocksUnchanged m m' ∧ os' = os ∧ pureRet args rv)) :
    FrozenCallSpec prog cfg ext fn pre
      (fun m os args rv m' os' => MemBlocksUnchanged m m' ∧ os' = os ∧ pureRet args rv) :=
  FrozenCallSpec.of_vcFn_local specs fn annBody pre _
    hfn herase hsc
    (hret_ty.imp id fun ⟨hv, hpr⟩ => ⟨hv, fun _ _ args' rv _ _ ⟨_, _, hp⟩ => hpr args' rv hp⟩)
    (fun hle hblks ⟨hmu, hos, hp⟩ =>
      ⟨⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩, hos, hp⟩)
    hpre_mono
    (fun _ _ ⟨hmu, _, _⟩ =>
      ⟨hmu.1, fun b _ _blk hb _ => (hmu.2 b).trans hb, fun b blk hb hk => ⟨blk, (hmu.2 b).trans hb, hk⟩⟩)
    (fun hslot _ ⟨hmu, hos, hp⟩ => ⟨hslot.drop_memBlocksUnchanged hmu, hos, hp⟩)
    hvc

/-- Lift a read-only `LibGlobalsOk` `vcFn` proof (such as `inflateStateCheck`) to `FrozenCallSpec`
with **zero** `hpost_ext` or `hpost_stack` obligations! -/
noncomputable def FrozenCallSpec.of_vcFn_ro_lib
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {cfg : PointerConfig} {ext : ExtHandler}
    (specs : SpecEnv prog cfg ext) (fn : FnDef) (annBody : AnnStmt)
    (pre : Mem → OSState → List Val → Prop)
    (retPred : Mem → List Val → Val → Prop)
    (hfn : prog.fns fn.name = some fn)
    (herase : annBody.erase = fn.body)
    (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret_ty : fn.retTy.isVoid = false ∨
      (fn.retTy = .void ∧ ∀ m' args' rv, retPred m' args' rv → rv = .void))
    (hpre_mono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → pre m os args)
    (hpre_lib : ∀ {m : Mem} {os : OSState} {args : List Val},
      pre m os args → LibGlobalsOk prog gEnv m0 os0 m os)
    (hret_drop : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → retPred m args rv → retPred m_clean args rv)
    (hvc : vcFn prog cfg specs fn annBody pre
      (fun m os args rv m' os' =>
        MemBlocksUnchanged m m' ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧ retPred m args rv)) :
    FrozenCallSpec prog cfg ext fn pre
      (fun m os args rv m' os' =>
        MemBlocksUnchanged m m' ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧ retPred m args rv) :=
  FrozenCallSpec.of_vcFn_local specs fn annBody pre _
    hfn herase hsc
    (hret_ty.imp id fun ⟨hv, hpr⟩ => ⟨hv, fun m' _ args' rv _ _ ⟨_, _, _, hp⟩ => hpr m' args' rv hp⟩)
    (fun hle hblks ⟨hmu, hos, hlib, hrp⟩ =>
      ⟨⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩, hos,
       LibGlobalsOk.congr_blocks hblks hlib, hrp⟩)
    hpre_mono
    (fun _ _ ⟨hmu, _, _, _⟩ =>
      ⟨hmu.1, fun b _ _blk hb _ => (hmu.2 b).trans hb, fun b blk hb hk => ⟨blk, (hmu.2 b).trans hb, hk⟩⟩)
    (fun hslot hp ⟨hmu, hos, hlib_a, hrp⟩ =>
      ⟨hslot.drop_memBlocksUnchanged hmu, hos,
       hslot.drop_libGlobalsOk (hpre_lib hp) hlib_a,
       hret_drop hslot hp hrp⟩)
    hvc

/-- Lift a `LocalEffect`-carrying `vcFn` proof to `FrozenCallSpec`, automatically discharging
`hpost_stack` (including heap-freeing calls!) and passing `hstk` directly to `hpost_drop`! -/
noncomputable def FrozenCallSpec.of_vcFn_localEffect
    {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (specs : SpecEnv prog cfg ext) (fn : FnDef) (annBody : AnnStmt)
    (pre : Mem → OSState → List Val → Prop)
    (post : Mem → OSState → List Val → Val → Mem → OSState → Prop)
    (hfn : prog.fns fn.name = some fn)
    (herase : annBody.erase = fn.body)
    (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret_ty : fn.retTy.isVoid = false ∨
      (fn.retTy = .void ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' → rv = .void))
    (heff_of_post : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → post m os args rv m' os' →
      ∃ mr mb a f, LocalEffect m m' os os' mr mb a f ∧
        (∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x))
    (hpost_ext : ∀ {m0 m1 m2 : Mem} {os0 os' : OSState} {args : List Val} {rv : Val},
      m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      post m0 os0 args rv m1 os' → post m0 os0 args rv m2 os')
    (hpre_mono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → pre m os args)
    (hpost_drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m →
      (∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0) →
      pre m_clean os args → post m os args rv m_after os' →
      post m_clean os args rv (dropBlks m_after bs) os')
    (hvc : vcFn prog cfg specs fn annBody pre post) :
    FrozenCallSpec prog cfg ext fn pre post :=
  have hstk_lem : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → post m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧
      (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
        ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
    intro m_clean m m' os os' args rv bs hslot hp hpo
    obtain ⟨mr, mb, a, f, heff, hdisj⟩ := heff_of_post hslot hp hpo
    refine heff.post_stack (fun x hx => ?_)
    obtain ⟨h1, h2⟩ := hdisj x hx
    refine ⟨h1, h2, fun hf => ?_⟩
    obtain ⟨sblk, hsblk, hsk⟩ := hslot.is_stack x hx
    obtain ⟨fblk, hfblk, hfk, _⟩ := heff.2.2.2.2.1 x hf
    rw [hsblk] at hfblk; cases hfblk; rw [hsk] at hfk; cases hfk
  FrozenCallSpec.of_vcFn_local specs fn annBody pre post
    hfn herase hsc hret_ty hpost_ext hpre_mono hstk_lem
    (fun hslot hp hpo => hpost_drop hslot (hstk_lem hslot hp hpo).2.1 hp hpo)
    hvc

/-- Compact `ContractSafe` lifter for any read-only `FrozenCallSpec` returning `u64` (or scalar `ret`)
whose contract leaves `view` unchanged (`c.post = fun _ _ v _ _ _ v' => v' = v`)! -/
theorem FrozenCallSpec.to_contractSafe_ro
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} {userWrite : BlockSet}
    {fn : FnDef} {Pre : Mem → OSState → List Val → Prop}
    {pureRet : List Val → Val → Prop}
    (fspec : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig ext fn Pre
      (fun m os args rv m' os' => MemBlocksUnchanged m m' ∧ os' = os ∧ pureRet args rv))
    {c : FnContract Zlib.Spec.ClientView}
    {protoRetTy : CTy} {protoParamTys : List CTy}
    (hfn : prog.fns c.fnName = some fn)
    (hname : fn.name = c.fnName)
    (hnonvar : c.variadic = false ∧ fn.variadic = false)
    (hproto : prog.fnProtos c.fnName = some (protoRetTy, protoParamTys, false))
    (hptys : List.map (fun p => p.ty.unqual) fn.params = List.map CTy.unqual c.paramTys)
    (hsimple : ∀ p ∈ fn.params, IsSimpleParamTy p.ty)
    (hc_post : ∀ owned v m os args ret cv m',
      Pre m os args → pureRet args ret →
      (if protoRetTy.isVoid = true then cv = .void else Sem.castVal m' protoRetTy ret = some cv) →
      c.post prog.tags owned v m args cv m' v)
    (hcast : ∀ m' args ret, pureRet args ret →
      ∃ cv, if protoRetTy.isVoid = true then cv = .void else Sem.castVal m' protoRetTy ret = some cv)
    (hpreImp : ∀ v owned m os args,
      ZlibInv prog gEnv m0 os0 v owned m os →
      c.pre prog.tags owned v m args →
      Zlib.Spec.ArgsWellTyped prog c.paramTys false args →
      Pre m os args)
    (hnotMulti : c.fnName ∉ streamMultiOps := by decide) :
    Zlib.Spec.ContractSafe prog gEnv ext (ZlibInv prog gEnv m0 os0) userWrite c := by
  refine vcCallSpec_to_ContractSafe hfn hname hnonvar hproto hptys hsimple fspec.spec
    fspec.sym_eq (fspec.variadic_eq.trans hnonvar.2) fspec.retTy_eq (by rw [fspec.paramTys_eq])
    (fun v owned m os args hinv hcp hawt _ _ => by rw [fspec.pre_eq]; exact hpreImp v owned m os args hinv hcp hawt)
    (fun v owned m os args ret m' os' hinv hcp hawt _ _ hpo => ?_) hnotMulti
  rw [fspec.post_eq] at hpo
  rcases hpo with ⟨hmu, hos_eq, hpr⟩
  subst os'
  have hpre_m : Pre m os args := hpreImp v owned m os args hinv hcp hawt
  obtain ⟨cv, hcv⟩ := hcast m' args ret hpr
  refine ⟨cv, hcv, [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
    LocalEffect.to_osLocalEffect (LocalEffect.of_roExt (os := os) (MemUnchanged.roExt hmu)),
    (fun b _ htm => by
      rcases htm with ht | hf | hf
      · exact False.elim (touchesBlock_nil b ht)
      · exact False.elim hf
      · exact False.elim hf),
    (fun _ hf => False.elim hf),
    ownershipStep_same,
    hc_post owned v m os args ret cv m' hpre_m hpr hcv,
    LocalEffect_to_ZlibInv_ro hinv (MemUnchanged.roExt hmu)⟩

/-! ## 7. Additional VCGen & Freed-Heap Combinators and `ZlibInvSafe` Stream Update Bridge -/

theorem _root_.VCGen.SymHeap2.widen_freed
    {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed1 freed2 : BlockId → Prop}
    (sh : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed1)
    (hiff : ∀ x, freed1 x ↔ freed2 x) :
    SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed2 := by
  rcases sh with ⟨hne, ⟨hn, hos, hp, hm, hfr, hal⟩, hnf1, hnf2, hs1, hs2, hu1, hu2⟩
  refine ⟨hne, ⟨hn, hos,
    fun x hs hnt hnm hnf => hp x hs hnt hnm (fun h1 => hnf ((hiff x).mp h1)),
    fun x blk hb htm hnf => hm x blk hb htm (fun h1 => hnf ((hiff x).mp h1)),
    fun x hf2 => hfr x ((hiff x).mpr hf2),
    hal⟩,
    fun hf2 => hnf1 ((hiff b1).mpr hf2),
    fun hf2 => hnf2 ((hiff b2).mpr hf2),
    hs1, hs2, hu1, hu2⟩

theorem _root_.VCGen.SymHeap2.framePreserved_freed
    {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop}
    (sh : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed) :
    FramePreserved mInit m (fun x => x = b1 ∨ x = b2 ∨ freed x) := by
  refine LocalEffect.to_framePreserved sh.eff
    (fun x _ hna => ⟨?_, id, fun hf => hna (Or.inr (Or.inr hf))⟩)
    (fun _ _ _ => id)
  rintro ⟨r, hr, hrx⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hna (Or.inl hrx.symm)
  · exact hna (Or.inr (Or.inl hrx.symm))

theorem LocalEffect.to_stackPostPreserved_range1_heap2
    {m m' : Mem} {os os' : OSState} {b1 b2 : BlockId} {off1 : Int64} {lo hi : Nat}
    {a f : BlockId → Prop}
    (heff : LocalEffect m m' os os' [(b1, lo, hi)] (fun x => x = b2) a f)
    (hheap2 : ∃ blk2, m.blocks b2 = some blk2 ∧ blk2.kind = .heap) :
    StackPostPreserved m m' (fun x => PtrBlock (.ptr b1 off1) = some x) := by
  rcases hheap2 with ⟨blk2, hb2, hk2⟩
  rcases heff with ⟨hnext, _, hp, hm, hfr, _⟩
  refine ⟨hnext, fun b blk hb hk => ?_⟩
  have hnf : ¬ f b := by
    intro hf; obtain ⟨blk0, hb0, hk0, _⟩ := hfr b hf
    rw [hb] at hb0; cases hb0; rw [hk] at hk0; cases hk0
  have hne2 : b ≠ b2 := by
    intro heq; subst heq; rw [hb] at hb2; cases hb2; rw [hk] at hk2; cases hk2
  refine ⟨fun hnm => ?_, ?_⟩
  · have hne1 : b ≠ b1 := fun heq => hnm (by simp [PtrBlock, heq])
    have hnt : ¬ TouchesBlock [(b1, lo, hi)] b := by
      rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne1 hrb.symm
    rw [hp b (by simp [hb]) hnt hne2 hnf, hb]
  · by_cases htm : TouchesBlock [(b1, lo, hi)] b ∨ b = b2
    · obtain ⟨blk', hb', hmeta, _⟩ := hm b blk hb htm hnf
      exact ⟨blk', hb', hmeta.2.2.2.1.trans hk⟩
    · have hnot := not_or.mp htm
      exact ⟨blk, (hp b (by simp [hb]) hnot.1 hnot.2 hnf).trans hb, hk⟩

theorem vcExprR_arrow_paren
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {base : CExpr} {fld : String}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop} :
    vcExprR prog cfg contracts baseEnv s mv mh (.arrow (.paren base) fld) K =
      vcExprR prog cfg contracts baseEnv s mv mh (.arrow base fld) K := by
  conv => lhs; unfold vcExprR; unfold vcExprR
  conv => rhs; unfold vcExprR

theorem vcExprR_logOr_true
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {l r : CExpr}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hl : vcExprR prog cfg contracts baseEnv s mv mh l fun v1 _ s1 mv1 mh1 =>
      ∃ P, vcTruthy v1 = some P ∧ P ∧ K (.int .i32 1) (.int .i32) s1 mv1 mh1) :
    vcExprR prog cfg contracts baseEnv s mv mh (.logOr l r) K := by
  unfold vcExprR
  refine vcExprR_mono (fun v1 _ s1 mv1 mh1 ⟨P, htr, hp, hk⟩ => ?_) hl
  unfold vcBranch; rw [htr]
  exact ⟨fun _ => hk, fun hnp => False.elim (hnp hp)⟩

theorem vcExprR_logOr_false
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {l r : CExpr}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hl : vcExprR prog cfg contracts baseEnv s mv mh l fun v1 _ s1 _ _ =>
      s1 = s ∧ ∃ P, vcTruthy v1 = some P ∧ ¬ P)
    (hr : vcExprR prog cfg contracts baseEnv s [] [] r fun v2 _ s2 mv2 mh2 =>
      vcBranch v2 (K (.int .i32 1) (.int .i32) s2 mv2 mh2) (K (.int .i32 0) (.int .i32) s2 mv2 mh2)) :
    vcExprR prog cfg contracts baseEnv s mv mh (.logOr l r) K := by
  unfold vcExprR
  refine vcExprR_mono (fun v1 _ s1 _ _ ⟨hs1, P, htr, hnp⟩ => ?_) hl
  subst hs1
  unfold vcBranch; rw [htr]
  exact ⟨fun hp => False.elim (hnp hp), fun _ => hr⟩

private theorem readVal_nonAgg_some_blk {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {v : Val}
    (hna : isNonAggRvalTy ty = true)
    (hrd : Sem.readVal tags m b off ty = some v) :
    ∃ blk, m.blocks b = some blk := by
  cases hb : m.blocks b with
  | some blk => exact ⟨blk, rfl⟩
  | none =>
    exfalso
    unfold isNonAggRvalTy at hna
    unfold Sem.readVal Mem.readBytes at hrd
    cases hu : ty.unqual <;> simp [hu, hb, CTy.intKind?, CTy.unqual] at hna hrd

private theorem decay_unqual_of_ptr_bridge {pty sty : CTy} (h : pty.unqual = .ptr sty) :
    pty.decay.unqual = .ptr sty := by
  match pty with
  | .const_ t => exact decay_unqual_of_ptr_bridge (pty := t) h
  | .typedef _ t => exact decay_unqual_of_ptr_bridge (pty := t) h
  | .ptr _ => simpa [CTy.decay, CTy.unqual] using h
  | .void | .int _ | .array _ _ | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _
  | .enumTy _ _ | .fnPtr _ _ _ | .vaList | .bitField _ _ _
  | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => simp [CTy.unqual] at h
termination_by sizeOf pty

/-- Step `p->fld` directly from `readField? prog.tags s.mem (.ptr b off) stTag fld = some v`
using `hok : StructLayoutOK prog.tags schema`, without requiring `TypedCell` or `StructAt`! -/
theorem vcExprR_arrow_readField?_schema
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String}
    {x stTag fld : String} {b : BlockId} {off : Int64} {pty sty : CTy}
    {schema : StructSchema} {fd : FieldDesc} {v : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hok : StructLayoutOK prog.tags schema)
    (hx : s.regs.lookup x = some (.ptr b off, pty))
    (hpty : isScalarPlaceTy pty = true := by decide)
    (hnmv : x ∉ mv := by decide)
    (hptr : pty.unqual = .ptr sty := by rfl)
    (hu : sty.unqual = .structTy stTag := by rfl)
    (hty : schema.ty = .structTy stTag := by rfl)
    (hf : schema.field? fld = some fd := by zlib_schema_field_tac)
    (hnonAgg : isNonAggRvalTy fd.ty = true := by decide)
    (hrf : readField? prog.tags s.mem (.ptr b off) stTag fld = some v)
    (hk : K v fd.ty.decay s mv []) :
    vcExprR prog cfg contracts baseEnv s mv [] (.arrow (.var x) fld) K := by
  have hrd := readVal_of_readField?_schema hok hty hf hrf
  obtain ⟨blk, hblk⟩ := readVal_nonAgg_some_blk hnonAgg hrd
  obtain ⟨hmem_fd, hname_fd⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? prog.tags sty fld = some (fd.off, fd.ty) := by
    rw [← fieldLayout?_unqual, hu, ← hty, ← hname_fd]
    exact hok.fieldLayoutSome fd hmem_fd
  have hbody :
      isNonAggRvalTy fd.ty ∧
      (∃ blk, s.mem.blocks b = some blk) ∧
      (∀ p ∈ ([] : List (BlockId × Int64 × Nat)),
        p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
          (Int64.ofInt (off.toInt + fd.off)).toInt + (sizeofTy prog.tags fd.ty : Int) ≤ p.2.1.toInt) ∧
      match Sem.readVal prog.tags s.mem b (Int64.ofInt (off.toInt + fd.off)) fd.ty with
      | some rv => K rv fd.ty.decay s mv []
      | none => False :=
    ⟨hnonAgg, ⟨blk, hblk⟩, (fun _ hp => by cases hp), by rw [hrd]; exact hk⟩
  unfold vcExprR
  unfold vcExprR
  rw [hx]
  refine ⟨hpty, hnmv, Val.noConfusion, ?_⟩
  dsimp only
  rw [decay_unqual_of_ptr_bridge hptr]
  dsimp only
  rw [hfl]
  dsimp only
  unfold vcReadHeapPlace
  cases htu : fd.ty.unqual with
  | array _ _ => exfalso; simp [isNonAggRvalTy, htu] at hnonAgg
  | _ => exact hbody

private theorem nodup_append_disj_bridge {α : Type _} {l₁ l₂ : List α}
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

private theorem nodup_append_of_disj_bridge {α : Type _} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hd : ∀ x, x ∈ l₁ → x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h2
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
    exact ⟨⟨h1.1, hd a (.head _)⟩, ih h1.2 (fun x hx => hd x (.tail _ hx))⟩

private theorem flatMap_map_sub_nodup {α β : Type _} (f : α → List β) (g : α → α) :
    ∀ {l : List α},
      (l.flatMap f).Nodup →
      (∀ a ∈ l, (f (g a)).Nodup ∧ ∀ x ∈ f (g a), x ∈ f a) →
      ((l.map g).flatMap f).Nodup ∧ ∀ x ∈ (l.map g).flatMap f, x ∈ l.flatMap f
  | [], _, _ => ⟨List.nodup_nil, fun _ h => by cases h⟩
  | a :: t, hnd, hsub => by
    rw [List.flatMap_cons] at hnd
    obtain ⟨hnd_a, hnd_t, hdisj⟩ := nodup_append_disj_bridge hnd
    obtain ⟨hnd_ga, hsub_ga⟩ := hsub a (.head _)
    obtain ⟨hnd_gt, hsub_gt⟩ := flatMap_map_sub_nodup f g hnd_t (fun b hb => hsub b (.tail _ hb))
    simp only [List.map_cons, List.flatMap_cons]
    refine ⟨nodup_append_of_disj_bridge hnd_ga hnd_gt (fun x hxa hxt =>
      hdisj x (hsub_ga x hxa) (hsub_gt x hxt)), ?_⟩
    intro x hx
    rw [List.mem_append] at hx ⊢
    exact hx.imp (hsub_ga x) (hsub_gt x)

private theorem eq_of_nodup_map_fst {α β : Type _} {l : List (α × β)}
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

/-- Removing a stream can drop only its own freed blocks. All other owners survive,
including other streams at different offsets within the same client allocation. -/
theorem owned_after_remove_stream {streams : List ((BlockId × Int64) × StreamWit)}
    {gzFiles : List GzWitness} {key : BlockId × Int64} {sw : StreamWit} {m' : Mem}
    (keys : (streams.map Prod.fst).Nodup) (target : (key, sw) ∈ streams)
    (freed : ∀ b ∈ sw.ownedList, m'.blocks b = none) {b : BlockId}
    (old : b ∈ allOwnedList streams gzFiles) :
    m'.blocks b = none ∨ b ∈ allOwnedList (streams.filter (fun p => p.1 != key)) gzFiles := by
  rcases List.mem_append.mp old with fromStream | fromGz
  · obtain ⟨p, hp, hb⟩ := List.mem_flatMap.mp fromStream
    by_cases same : p.1 = key
    · have eq := eq_of_nodup_map_fst keys hp target same
      subst p
      exact Or.inl (freed _ hb)
    · exact Or.inr (mem_allOwnedList_of_stream (List.mem_filter.mpr ⟨hp, by simpa using same⟩) hb)
  · exact Or.inr (List.mem_append_right _ fromGz)

/-- Replacing a stream witness preserves every other handle's ownership. -/
theorem owned_after_update_stream {streams : List ((BlockId × Int64) × StreamWit)}
    {gzFiles : List GzWitness} {key : BlockId × Int64} {sw sw' : StreamWit} {gone : BlockId → Prop}
    (keys : (streams.map Prod.fst).Nodup) (target : (key, sw) ∈ streams)
    (retain : ∀ b ∈ sw.ownedList, gone b ∨ b ∈ sw'.ownedList) {b : BlockId}
    (old : b ∈ allOwnedList streams gzFiles) :
    gone b ∨ b ∈ allOwnedList (streams.map (fun p => if p.1 = key then (key, sw') else p)) gzFiles := by
  rcases List.mem_append.mp old with hs | hg
  · obtain ⟨p, hp, hb⟩ := List.mem_flatMap.mp hs
    by_cases same : p.1 = key
    · have eq := eq_of_nodup_map_fst keys hp target same
      subst p
      exact (retain _ hb).imp_right (fun h => mem_allOwnedList_of_stream (p := (key, sw'))
        (List.mem_map.mpr ⟨(key, sw), target, by simp⟩) h)
    · exact Or.inr (mem_allOwnedList_of_stream (List.mem_map.mpr ⟨p, hp, by simp [same]⟩) hb)
  · exact Or.inr (List.mem_append_right _ hg)

/-- An inflate handle owns its state block and, if allocated, its window. -/
theorem inflate_owned_retained {iw iw' : InflateWitness} {gone : BlockId → Prop}
    (hs : iw'.stBid = iw.stBid)
    (hw : ∀ w, iw.win? = some w → gone w ∨ iw'.win? = some w) :
    ∀ b ∈ iw.ownedList, gone b ∨ b ∈ iw'.ownedList := by
  intro b hb
  rcases List.mem_cons.mp hb with hb | hb
  · exact Or.inr (List.mem_cons.mpr (Or.inl (hb.trans hs.symm)))
  · cases hwin : iw.win? with
    | none => simp [hwin] at hb
    | some w =>
      have eq : b = w := by simpa [hwin] using hb
      subst b
      exact (hw w hwin).imp_right (fun h => by simp [InflateWitness.ownedList, h])

/-- Preserve `ZlibInv` and establish `OwnershipStep` across an `inflate` stream mutation
that retains or frees each block of the original stream witness,
supporting arbitrary stream offset `soff` and sibling streams in the same allocation. -/
theorem ZlibInv.update_inflate_stream
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {iw iw' : InflateWitness} {freed : BlockId → Prop}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hhas : ((sb, soff), .inflate) ∈ v.streams)
    (hsb_tc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s"))
    (hsb_not_own : ¬ owned sb)
    (hiw_state : readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr iw.stBid 0))
    (hiw_inv : InflateStateInv prog.tags gEnv m (.ptr sb soff) iw)
    (hiw'_inv : InflateStateInv prog.tags gEnv m' (.ptr sb soff) iw')
    (_hst_eq : iw'.stBid = iw.stBid)
    (hsub_own : ∀ b ∈ iw'.ownedList, b ∈ iw.ownedList)
    (hfr_own : ∀ b, freed b → b ∈ iw.ownedList)
    (retain : ∀ b ∈ iw.ownedList, m'.blocks b = none ∨ b ∈ iw'.ownedList)
    (heff : LocalEffect m m' os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] (fun b => b = iw.stBid) (fun _ => False) freed) :
    ∃ owned',
      (∀ b, owned' b → owned b) ∧
      OwnershipStep m m' owned owned' ∧
      ZlibInv prog gEnv m0 os0 v owned' m' os := by
  obtain ⟨streamWits, gzWits, sw0, hms, hmg, hnd_v, hnd_all, hown, hst, hgz,
    hsw0_mem, hsw0_kind, hsw0_inv, _, hsw0_own, hsw0_fresh⟩ := hInv.lookup_stream hhas
  have hnd_sw_fst : (streamWits.map Prod.fst).Nodup := by
    have heq : streamWits.map Prod.fst = v.streams.map Prod.fst := by rw [← hms, List.map_map]; rfl
    rw [heq]; exact hnd_v.1
  obtain ⟨hnd_sflat, hnd_gflat, hdisj_sg_raw⟩ := nodup_append_disj_bridge hnd_all
  have hsw0_eq : sw0 = .inflate iw := by
    cases sw0 with
    | deflate _ | inflateBack _ => cases hsw0_kind
    | inflate iw0 =>
      dsimp only [StreamStateInv] at hsw0_inv
      have hst0 : readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr iw0.stBid 0) :=
        hsw0_inv.2.2.1
      rw [hiw_state] at hst0
      injection hst0 with hp; injection hp with hbid_eq _
      have hwin_eq : iw0.win? = iw.win? := by
        rcases hsw0_inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm0⟩
        rcases hiw_inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm1⟩
        rw [← hbid_eq] at hm0
        cases hw0 : iw0.win? with
        | none =>
          cases hw1 : iw.win? with
          | none => rfl
          | some _ =>
            simp only [hw0] at hm0; simp only [hw1] at hm1
            cases hm0.1.symm.trans hm1.2.2.1
        | some _ =>
          cases hw1 : iw.win? with
          | none =>
            simp only [hw0] at hm0; simp only [hw1] at hm1
            cases hm0.2.2.1.symm.trans hm1.1
          | some _ =>
            simp only [hw0] at hm0; simp only [hw1] at hm1
            have heq := hm0.2.2.1.symm.trans hm1.2.2.1
            injection heq with hp; injection hp with hweq _; rw [hweq]
      cases iw0; cases iw; dsimp only at hbid_eq hwin_eq; subst hbid_eq hwin_eq; rfl
  subst hsw0_eq
  let upd : (BlockId × Int64) × StreamWit → (BlockId × Int64) × StreamWit :=
    fun p => if p.1 = (sb, soff) then ((sb, soff), .inflate iw') else p
  let streamWits' := streamWits.map upd
  let owned' : BlockSet := fun b => b ∈ allOwnedList streamWits' gzWits
  have hiw'_nd : iw'.ownedList.Nodup := by
    cases hwin' : iw'.win? with
    | none => simp [InflateWitness.ownedList, hwin']
    | some wb' =>
      have hne_w := hiw'_inv.2.1 wb' hwin'
      simp [InflateWitness.ownedList, hwin', Ne.symm hne_w]
  have hupd_sub : ∀ p ∈ streamWits,
      ((upd p).2.ownedList).Nodup ∧ ∀ x ∈ (upd p).2.ownedList, x ∈ p.2.ownedList := by
    intro p hp
    by_cases hpsb : p.1 = (sb, soff)
    · have hpeq : p = ((sb, soff), .inflate iw) := eq_of_nodup_map_fst hnd_sw_fst hp hsw0_mem hpsb
      subst hpeq
      simp only [upd, ↓reduceIte, StreamWit.ownedList]
      exact ⟨hiw'_nd, hsub_own⟩
    · simp only [upd, hpsb, ↓reduceIte]
      have hnd_p : p.2.ownedList.Nodup := by
        clear hsw0_mem hms hst hnd_all hnd_sw_fst hdisj_sg_raw hown
        induction streamWits with
        | nil => cases hp
        | cons a t ih =>
          rw [List.flatMap_cons] at hnd_sflat
          obtain ⟨ha, ht, _⟩ := nodup_append_disj_bridge hnd_sflat
          rcases List.mem_cons.mp hp with rfl | hpt
          · exact ha
          · exact ih ht hpt
      exact ⟨hnd_p, fun _ hx => hx⟩
  obtain ⟨hnd_sflat', hsub_sflat'⟩ := flatMap_map_sub_nodup (fun p => p.2.ownedList) upd hnd_sflat hupd_sub
  have hnd_all' : (allOwnedList streamWits' gzWits).Nodup :=
    nodup_append_of_disj_bridge hnd_sflat' hnd_gflat
      (fun x hx1 hx2 => hdisj_sg_raw x (hsub_sflat' x hx1) hx2)
  have hown'_sub : ∀ b, owned' b → owned b := by
    intro b hb
    apply (hown b).mpr
    simp only [owned', allOwnedList, List.mem_append] at hb ⊢
    exact hb.imp (hsub_sflat' b) id
  have hms' : streamWits'.map (fun p => (p.1, p.2.kind)) = v.streams := by
    rw [← hms]
    have hmap_eq : ∀ (l : List ((BlockId × Int64) × StreamWit)),
        (∀ p ∈ l, p.1 = (sb, soff) → p = ((sb, soff), .inflate iw)) →
        (l.map upd).map (fun p => (p.1, p.2.kind)) = l.map (fun p => (p.1, p.2.kind)) := by
      intro l huniq
      induction l with
      | nil => rfl
      | cons p tl ih =>
        simp only [List.map_cons]
        rw [ih (fun q hq => huniq q (.tail _ hq))]
        by_cases hp : p.1 = (sb, soff)
        · rw [huniq p (.head _) hp]; simp [upd, StreamWit.kind]
        · simp [upd, hp]
    exact hmap_eq streamWits (fun p hp hpsb => eq_of_nodup_map_fst hnd_sw_fst hp hsw0_mem hpsb)
  rcases hsb_tc with ⟨_, _, sblk0, hpeq0, hsblk0, hsperm0, _, _⟩
  cases hpeq0
  have hsoff0 : 0 ≤ soff.toInt := hnd_v.2.1 _ hhas
  have hm0_ok : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b ∧ b ≠ iw.stBid ∧ ¬ freed b := by
    intro b hm0b hne
    have hne_sb : b ≠ sb := hInv.m0_blocks_disjoint_of_writable hsblk0 hsperm0 b hm0b hne
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨r, hr, hrb⟩
      simp only [List.mem_singleton] at hr; subst hr
      exact hne_sb hrb.symm
    · intro heq; subst heq
      have hf := (hsw0_fresh iw.stBid (by simp [StreamWit.ownedList, InflateWitness.ownedList])).1
      cases h0 : m0.blocks iw.stBid <;> simp [h0] at hm0b hf
    · intro hfr
      have hf := (hsw0_fresh b (hfr_own b hfr)).1
      cases h0 : m0.blocks b <;> simp [h0] at hm0b hf
  have hdisj_other_stream : ∀ p ∈ streamWits, p.1 ≠ (sb, soff) → ∀ y ∈ p.2.ownedList, y ∉ iw.ownedList := by
    intro p hp hne
    have hp_ne : p ≠ ((sb, soff), .inflate iw) := fun heq => hne (congrArg Prod.fst heq)
    clear hms hst hnd_all hdisj_sg_raw hown hms' hnd_sflat' hsub_sflat' hnd_all' hown'_sub hupd_sub
    induction streamWits with
    | nil => cases hp
    | cons hd tl ih =>
      rw [List.flatMap_cons] at hnd_sflat
      obtain ⟨_, hnd_tl, hd_disj⟩ := nodup_append_disj_bridge hnd_sflat
      have hnd_tl_fst := (List.nodup_cons.mp hnd_sw_fst).2
      rcases List.mem_cons.mp hp with rfl | hpt <;> rcases List.mem_cons.mp hsw0_mem with h0hd | h0tl
      · exact False.elim (hp_ne h0hd.symm)
      · intro y hy hy_iw
        exact hd_disj y hy (List.mem_flatMap.mpr ⟨((sb, soff), .inflate iw), h0tl, hy_iw⟩)
      · subst h0hd
        intro y hy hy_iw
        exact hd_disj y hy_iw (List.mem_flatMap.mpr ⟨p, hpt, hy⟩)
      · exact ih hnd_tl_fst hnd_tl h0tl hpt
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b := by
    intro b blk hbm hgl hro
    have hne_sb : b ≠ sb := by
      intro heq; subst heq; rw [hsblk0] at hbm; cases hbm; rw [hsperm0] at hro; cases hro
    have hnot_iw : b ∉ iw.ownedList := by
      intro hmem
      obtain ⟨hblk, hhb, hhk, _⟩ := hiw_inv.owned_heap b hmem
      rw [hbm] at hhb; cases hhb; rw [hgl] at hhk; cases hhk
    have hnt : ¬ TouchesBlock [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b := by
      rintro ⟨r, hr, hrb⟩; simp only [List.mem_singleton] at hr; subst hr; exact hne_sb hrb.symm
    exact heff.2.2.1 b (by simp [hbm]) hnt (fun heq => hnot_iw (heq ▸ by simp [InflateWitness.ownedList]))
      (fun hf => hnot_iw (hfr_own b hf))
  have hunt_stream : ∀ p ∈ streamWits, p.1 ≠ (sb, soff) →
      StreamStateInv prog.tags gEnv m' p.1 p.2.kind p.2 := by
    intro p hp hne_psb
    obtain ⟨hp_inv, hp_not_own, hp_not_win⟩ := hst p hp
    have hp_mem : (p.1, p.2.kind) ∈ v.streams := by
      rw [← hms]; exact List.mem_map_of_mem hp
    have hp_off0 : 0 ≤ p.1.2.toInt := hnd_v.2.1 _ hp_mem
    have hp_not_in_own : ¬ (p.1.1 ∈ p.2.ownedList) := fun hm =>
      hp_not_own ((hown p.1.1).mpr (mem_allOwnedList_of_stream hp hm))
    have hp_not_iw : p.1.1 ∉ iw.ownedList := fun hm => hp_not_own (hsw0_own p.1.1 hm)
    have hp_disj : SeparatedSlices (.ptr p.1.1 p.1.2) 112 (.ptr sb soff) 112 :=
      hnd_v.2.2 _ hp_mem _ hhas hne_psb
    refine LocalEffect_to_ZlibInv_untouched_stream_range (zStreamLayoutOK_of_init hInv.toAllProps)
      heff.to_osLocalEffect hp_inv hp_not_in_own hp_off0
      ⟨?_, fun heq => hp_not_iw (heq ▸ by simp [InflateWitness.ownedList]),
        fun hf => hp_not_iw (hfr_own p.1.1 hf), hInv.stream_ne_errno hp_mem, fun _ => rfl⟩
      (fun y hy => by
        have hy_own : owned y := (hown y).mpr (mem_allOwnedList_of_stream hp hy)
        have hy_ne_sb : y ≠ sb := fun heq => hsb_not_own (heq ▸ hy_own)
        have hy_not_iw : y ∉ iw.ownedList := hdisj_other_stream p hp hne_psb y hy
        exact ⟨by rintro ⟨r, hr, hrb⟩; simp only [List.mem_singleton] at hr; subst hr; exact hy_ne_sb hrb.symm,
          fun heq => hy_not_iw (heq ▸ by simp [InflateWitness.ownedList]),
          fun hf => hy_not_iw (hfr_own y hf), hInv.owned_ne_errno hy_own, fun _ => rfl⟩)
      hroG
      (fun ibw heq => ⟨fun hf => hp_not_win ibw heq (hsw0_own _ (hfr_own _ hf)), fun _ => rfl⟩)
    intro r hr hrb
    simp only [List.mem_singleton] at hr; subst hr
    dsimp only at hrb ⊢
    simp only [SeparatedSlices, DisjointByteRanges] at hp_disj
    rcases hp_disj with h | h | hne | hle | hge
    · omega
    · omega
    · exact absurd hrb.symm hne
    · right; omega
    · left; omega
  have hsw_inv' : ∀ p' ∈ streamWits',
      StreamStateInv prog.tags gEnv m' p'.1 p'.2.kind p'.2 ∧ ¬ owned' p'.1.1 ∧
      (∀ ibw, p'.2 = .inflateBack ibw → ¬ owned' ibw.winBid) := by
    intro p' hp'
    rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
    by_cases hpsb : p.1 = (sb, soff)
    · simp only [upd, hpsb, ↓reduceIte, StreamStateInv, StreamWit.kind]
      exact ⟨hiw'_inv, fun ho' => hsb_not_own (hown'_sub sb ho'), fun _ h => by cases h⟩
    · simp only [upd, hpsb, ↓reduceIte]
      exact ⟨hunt_stream p hp hpsb, fun ho' => (hst p hp).2.1 (hown'_sub p.1.1 ho'),
        fun ibw heq ho' => (hst p hp).2.2 ibw heq (hown'_sub ibw.winBid ho')⟩
  have hgz_blk : ∀ gw ∈ gzWits, ∀ y ∈ gw.ownedList, m'.blocks y = m.blocks y := by
    intro gw hgw y hy
    obtain ⟨yblk, hyb, _, _⟩ := (hgz gw hgw).owned_heap y hy
    have hy_own : owned y := (hown y).mpr (mem_allOwnedList_of_gz hgw hy)
    have hy_ne_sb : y ≠ sb := fun heq => hsb_not_own (heq ▸ hy_own)
    have hy_not_iw : y ∉ iw.ownedList := fun hy_iw =>
      hdisj_sg_raw y (List.mem_flatMap.mpr ⟨((sb, soff), .inflate iw), hsw0_mem, hy_iw⟩)
        (List.mem_flatMap.mpr ⟨gw, hgw, hy⟩)
    exact heff.2.2.1 y (by simp [hyb])
      (by rintro ⟨r, hr, hrb⟩; simp only [List.mem_singleton] at hr; subst hr; exact hy_ne_sb hrb.symm)
      (fun heq => hy_not_iw (heq ▸ by simp [InflateWitness.ownedList]))
      (fun hf => hy_not_iw (hfr_own y hf))
  have hgz_inv' : ∀ gw ∈ gzWits, GzStateInv prog.tags gEnv m' gw := fun gw hgw =>
    GzStateInv.congr_blocks (hgz_blk gw hgw) hroG (hgz gw hgw)
  have hInv' : ZlibInv prog gEnv m0 os0 v owned' m' os :=
    LocalEffect_to_ZlibInv hInv heff hm0_ok streamWits' gzWits hms' hmg hnd_v hnd_all'
      (fun _ => Iff.rfl) hsw_inv' hgz_inv'
      (fun gw hgw => hInv.gzSafe_of_blocks hmg hgw (hgz_blk gw hgw _ (by simp [GzWitness.ownedList])) rfl)
      (fun gw hgw => hInv.gzRest_of_blocks hmg hgw (hgz_blk gw hgw _ (by simp [GzWitness.ownedList]))) (noNewStreams (fun _ h => h))
      (Or.inl ⟨fun ⟨r, hr, hrb⟩ => by
          simp only [List.mem_singleton] at hr; subst hr; exact hInv.stream_ne_errno hhas hrb,
        fun h => hInv.owned_ne_errno (hsw0_own _ (by simp [StreamWit.ownedList, InflateWitness.ownedList])) h.symm⟩)
  exact ⟨owned', hown'_sub, ⟨fun b hb => Or.inl (hown'_sub b hb), fun b hb =>
    owned_after_update_stream (sw' := .inflate iw') hnd_sw_fst hsw0_mem retain ((hown b).mp hb)⟩, hInv'⟩

private theorem args_map_void_rev_bridge (args : List Val) :
    match args.reverse with
    | [] => args = []
    | last :: revInit => revInit.reverse.map (fun v => (v, CTy.void)) ++ [(last, CTy.void)] =
        args.map (fun v => (v, CTy.void)) := by
  split
  · rename_i hr; have := congrArg List.reverse hr; simpa using this
  · rename_i last revInit hr
    have hrev : args = revInit.reverse ++ [last] := by have := congrArg List.reverse hr; simpa using this
    rw [hrev, List.map_append, List.map_singleton]

private theorem callState_stepDet_callFn_bridge
    {prog : Prog} {gEnv : Env} {m : Mem} {os : OSState} {fnName : String}
    {args : List Val} {s0 : Sem.RunState}
    {protoRetTy : CTy} {protoParamTys : List CTy} {variadic : Bool}
    (hproto : prog.fnProtos fnName = some (protoRetTy, protoParamTys, variadic))
    (hcs : Zlib.Spec.callState prog gEnv m os fnName args = some s0) :
    Sem.stepDet prog Zlib.Spec.zlibPointerConfig s0 =
      some (.callFn fnName (CTy.fnPtr protoRetTy protoParamTys variadic)
        (args.map (fun v => (v, CTy.void))) [] .returnVal gEnv [] m os (.stop protoRetTy)) := by
  unfold Zlib.Spec.callState at hcs
  simp only [hproto, bind, Option.bind, pure, Pure.pure] at hcs
  have hm := args_map_void_rev_bridge args
  cases hr : args.reverse with
  | nil => simp only [hr] at hcs hm; cases hcs; rw [hm]; rfl
  | cons last revInit => simp only [hr] at hcs hm; cases hcs; rw [← hm]; unfold Sem.stepDet; simp only []

private theorem simple_cast_ok_bridge {ty : CTy} (h : IsSimpleParamTy ty) :
    match ty.unqual with
    | .void | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ | .vaList => True
    | _ => False := by
  unfold IsSimpleParamTy at h
  cases hu : ty.unqual <;> simp [hu] at h <;> trivial

/-- Lift any terminating `FrozenCallSpec` directly to `Zlib.Spec.ContractSafe` over `ZlibInv`
using `CallSpec.sound` + `OSLocalEffect`, automatically discharging non-target stream preservation
for both non-multi ops and single-cell stream ops (`mr ⊆ {(sb, soff, soff+112)} ∪ owned ∪ owned'`). -/
theorem FrozenCallSpec.to_contractSafe_inv
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {ext : ExtHandler} {userWrite : BlockSet}
    {fn : FnDef} {Pre : Mem → OSState → List Val → Prop}
    {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (fspec : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig ext fn Pre Post)
    {c : FnContract Zlib.Spec.ClientView}
    (hname : fn.name = c.fnName)
    (hnonvar : c.variadic = false ∧ fn.variadic = false)
    (hproto : prog.fnProtos c.fnName = some (fn.retTy, fn.params.map (·.ty), false))
    (hptys : List.map (fun p => p.ty.unqual) fn.params = List.map CTy.unqual c.paramTys)
    (hsimple : ∀ p ∈ fn.params, IsSimpleParamTy p.ty)
    (hempty_inv : ∀ v' owned' m' os', ZlibInv prog gEnv m0 os0 v' owned' m' os' → v'.isEmpty → ∀ b, ¬ owned' b)
    (hpreImp : ∀ v owned m os args,
      ZlibInv prog gEnv m0 os0 v owned m os →
      c.pre prog.tags owned v m args →
      Zlib.Spec.ArgsWellTyped prog c.paramTys false args →
      Pre m os args)
    (hpostImp : ∀ v owned m os args ret m' os',
      ZlibInv prog gEnv m0 os0 v owned m os →
      c.pre prog.tags owned v m args →
      Zlib.Spec.ArgsWellTyped prog c.paramTys false args →
      Post m os args ret m' os' →
      ∃ cv,
        (if fn.retTy.isVoid = true then cv = .void else Sem.castVal m' fn.retTy ret = some cv) ∧
        ∃ mr mb alloced freed owned' v',
          OSLocalEffect m m' os os' mr mb alloced freed ∧
          (∀ b, (m.blocks b).isSome = true →
            (TouchesBlock mr b ∨ mb b ∨ freed b) →
            owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨
            False ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
          (∀ b, alloced b → owned' b) ∧
          OwnershipStep m m' owned owned' ∧
          c.post prog.tags owned v m args cv m' v' ∧
          ZlibInv prog gEnv m0 os0 v' owned' m' os' ∧
          (c.fnName ∈ streamMultiOps →
            (∀ r ∈ mr,
              (∃ sb soff, args[0]? = some (.ptr sb soff) ∧ 0 ≤ soff.toInt ∧
                r.1 = sb ∧ r.2.1 = soff.toInt.toNat ∧ r.2.2 = soff.toInt.toNat + 112) ∨
              owned r.1 ∨ owned' r.1) ∧
            (∀ b, mb b → owned b ∨ owned' b) ∧
            (∀ b, freed b → owned b))) :
    Zlib.Spec.ContractSafe prog gEnv ext (ZlibInv prog gEnv m0 os0) userWrite c := by
  intro v owned m os args s0 hInv hcp hawt _ hguard hcs
  have hawt' : Zlib.Spec.ArgsWellTyped prog c.paramTys false args := by simpa [hnonvar.1] using hawt
  have hd := callState_stepDet_callFn_bridge hproto hcs
  rw [← hname, ← fspec.sym_eq] at hd
  have hmapTy : (fn.params.map (·.ty)).map CTy.unqual = c.paramTys.map CTy.unqual := by
    simpa [List.map_map, Function.comp_def] using hptys
  have hco : Sem.coerceCallArgs m fspec.spec.paramTys fspec.spec.variadic (args.map (·, .void)) = some args := by
    rw [fspec.paramTys_eq, fspec.variadic_eq, hnonvar.2]
    exact coerceCallArgs_of_argsWellTyped hmapTy (argsWellTyped_to_haveCTy hawt') (fun p hp => by
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact simple_cast_ok_bridge (hsimple q hq))
  let Q : Val → Mem → OSState → Prop := fun cv m' os' =>
    ∃ owned' v',
      c.post prog.tags owned v m args cv m' v' ∧
      (∀ key k, (key, k) ∈ v.streams →
        (args[0]? ≠ some (.ptr key.1 key.2) ∨
          (match c.paramTys[0]?.map CTy.unqual with | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
        m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
        m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s"))) ∧
      ZlibInv prog gEnv m0 os0 v' owned' m' os' ∧
      OwnershipStep m m' owned owned' ∧
      OSStepPreserved m os os' ∧
      FramePreserved m m' (fun b =>
        owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨
        userWrite b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
      NoHeapLeak m m' owned' ∧
      (v'.isEmpty → ∀ b, ¬ owned' b)
  have hwp : C99.Proof.WPTerm prog Zlib.Spec.zlibPointerConfig ext Q s0 := by
    refine fspec.spec.sound hd
      (by rw [fspec.retTy_eq, fspec.variadic_eq, hnonvar.2]; rfl)
      (by rw [fspec.paramTys_eq])
      hco
      (by rw [fspec.pre_eq]; exact hpreImp v owned m os args hInv hcp hawt')
      (fun ret m' os' hpo => ?_)
    rw [fspec.post_eq] at hpo
    obtain ⟨cv, hcv, mr, mb, alloced, freed, owned', v', heff, hmut_ok, hown_alloc, hownf, hpost, hInv', hcell⟩ :=
      hpostImp v owned m os args ret m' os' hInv hcp hawt' hpo
    have hnt_streams : ∀ key k, (key, k) ∈ v.streams →
        (args[0]? ≠ some (.ptr key.1 key.2) ∨
          (match c.paramTys[0]?.map CTy.unqual with | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
        m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
        m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) := by
      refine OSLocalEffect.nonTarget_stream_readBytes_eq hInv heff hownf.1 hmut_ok hguard ?_
      intro key k hmem hmod hfnIn hne
      obtain ⟨hmr, hmb, hfr⟩ := hcell hfnIn
      have hsz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 :=
        (zStreamLayoutOK_of_init hInv.toAllProps).sizeEq
      rw [hsz]
      have hsome := hInv.stream_blk_some hmem
      obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp hsome
      have hnot_own : ¬ owned key.1 := by
        rcases hInv with ⟨_, _, _, _, sW, _, hms, _, _, _, _, hst, _⟩
        rw [← hms] at hmem
        obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
        have hkey : p.1 = key := congrArg Prod.fst hpe
        subst hkey; exact (hst p hp).2.1
      have hnot_own' : ¬ owned' key.1 := fun ho' =>
        (hownf.1 key.1 ho').elim hnot_own (fun hn => by rw [Option.isNone_iff_eq_none.mp hn] at hsome; cases hsome)
      obtain ⟨_, hcase⟩ := hguard key k hmem hmod
      rcases hcase with hbad | ⟨target, htar, hsep, _⟩
      · exact absurd hbad hne
      · rw [hsz] at hsep
        have hk0 : 0 ≤ key.2.toInt := hInv.streamsDisjoint.2.1 _ hmem
        have hdisj : ∀ r ∈ mr, r.1 = key.1 →
            r.2.2 ≤ key.2.toInt.toNat ∨ key.2.toInt.toNat + 112 ≤ r.2.1 := by
          intro r hr hrb
          rcases hmr r hr with ⟨sb, soff, harg0, hsoff0, h1, h2, h3⟩ | ho | ho'
          · rw [harg0] at htar; injection htar with htar; subst htar
            have hkb : key.1 = sb := hrb.symm.trans h1
            subst hkb
            simp only [SeparatedSlices, DisjointByteRanges] at hsep
            rcases hsep with h | h | h | h | h
            · omega
            · omega
            · exact absurd rfl h
            · left; omega
            · right; omega
          · exact absurd (hrb ▸ ho) hnot_own
          · exact absurd (hrb ▸ ho') hnot_own'
        obtain ⟨blk', hb', hmeta, hbytes⟩ := OSLocalEffect.block_bytes_eq_on_range heff hblk hdisj
          (fun hm => (hmb key.1 hm).elim hnot_own hnot_own')
          (fun hf => hnot_own (hfr key.1 hf))
          (hInv.stream_ne_errno hmem)
          (fun hs => absurd hs (hInv.strerrorApart key k hmem))
        exact readBytes_eq_of_block_bytes_eq hblk hb' hmeta hk0 hbytes
    have hmut_widen : ∀ {b},
        (owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨
          False ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) →
        (owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨
          userWrite b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) := by
      intro b h
      rcases h with h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · cases h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    have hq : Q cv m' os' := by
      refine ⟨owned', v', hpost, hnt_streams, hInv', hownf, OSLocalEffect.to_osStepPreserved heff,
        ?_, OSLocalEffect.to_noHeapLeak heff hown_alloc, hempty_inv v' owned' m' os' hInv'⟩
      refine OSLocalEffect.to_framePreserved heff (fun b hsome hna => ⟨?_, ?_, ?_, ?_, ?_⟩)
        (fun b _ hna ha => hna (Or.inr (Or.inl (hown_alloc b ha))))
      · exact fun htr => hna (hmut_widen (hmut_ok b hsome (Or.inl htr)))
      · exact fun hmb => hna (hmut_widen (hmut_ok b hsome (Or.inr (Or.inl hmb))))
      · exact fun hfr => hna (hmut_widen (hmut_ok b hsome (Or.inr (Or.inr hfr))))
      · exact fun herr => hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl herr)))))
      · exact fun hstr => False.elim (hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hstr)))))))
    have hdet_ret : Sem.stepDet prog Zlib.Spec.zlibPointerConfig
        (.running (.expr (.ret (.rval ret fspec.spec.retTy) []) .returnVal []) gEnv [] m' os' (.stop fn.retTy)) =
        some (.next (.returned cv m' os')) := by
      unfold Sem.stepDet; dsimp only [bind, Option.bind]
      by_cases hv : fn.retTy.isVoid = true
      · simp only [hv, ↓reduceIte] at hcv; subst hcv
        simp only [Sem.Cont.topRetTy, hv, ↓reduceIte, Sem.unwindReturn, freeStack_nil]
      · have hnv : fn.retTy.isVoid = false := Bool.eq_false_iff.mpr hv
        simp only [hnv, Bool.false_eq_true, ↓reduceIte] at hcv
        simp only [Sem.Cont.topRetTy, hnv, Bool.false_eq_true, ↓reduceIte, Sem.unwindReturn,
          hcv, Option.map_some, freeStack_nil]
    exact C99.Proof.WPTerm.of_det hdet_ret (.returned hq)
  exact ⟨hwp.safe, fun _ => hwp.terminatesSafely, fun _ _ _ hstar => hwp.post hstar⟩

end Zlib.Proof
