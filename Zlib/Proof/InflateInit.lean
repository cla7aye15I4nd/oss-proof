import Zlib.Proof.InflateReset

/-!
# Safety & Bounded-Termination Proofs for Inflate Init / Reset / End / Prime / Updatewindow
(`Zlib.Proof.InflateInit`)

Provides Method-2 (`SymHeap` + `SymHeapBridge`) proofs for:
1. `inflateStateCheckMinSpec` (minimal precondition covering `inflateInit2_` freshly-zeroed states)
2. `inflateResetCoreSpec` (`InflateStatePreResetInv`) and `inflateReset_frozenSpec` (`FrozenInflateResetPost`)
3. `inflateReset2CoreSpec`, `inflateReset2_frozenSpec` (`FrozenInflateReset2Post`), `inflateReset2_safe`
4. `inflateInit2_CoreSpec`, `inflateInit2__safe`, `inflateInit_CoreSpec`, `inflateInit__safe`
5. `inflateEnd_frozenSpec` (`FrozenInflateEndPost`), `inflateEnd_safe`
6. `inflatePrime_safe`
7. `updatewindowCoreSpec`
-/

namespace Zlib.Proof.InflateInit

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InflateReset

set_option maxRecDepth 200000

private abbrev BV32 := BitVec IntKind.i32.bits
private abbrev BVU32 := BitVec IntKind.u32.bits
private abbrev BV64 := BitVec IntKind.u64.bits

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

local macro "vc_decl_state" : tactic => `(tactic| (
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val, contPost_normal_mk]
  refine ⟨by decide, by decide, rfl, ?_⟩))

local macro "vc_schema_read_strm " hok:term " , " fld:term " , " hrf:term : tactic => `(tactic|
  refine vcExprR_arrow_readField?_schema $hok
    (pty := .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))
    (sty := .typedef "z_stream" (.structTy "z_stream_s"))
    (fd := (zStreamSchema.field? $fld).getD ⟨"", 0, .void, 0, 0⟩)
    rfl (by decide) (by decide) rfl rfl rfl (by zlib_schema_field_tac) (by decide) $hrf ?_)

local macro "vc_schema_read_state " hok:term " , " fd:term " , " hrf:term : tactic => `(tactic|
  refine vcExprR_arrow_readField?_schema $hok
    (pty := .ptr (.structTy "inflate_state"))
    (sty := .structTy "inflate_state")
    (fd := $fd)
    rfl (by decide) (by decide) rfl rfl rfl (by zlib_schema_field_tac) (by decide) $hrf ?_)

/-! ## 0. Shared `SymHeap` / `StructAt` / `BytesOutside` Extensions & Macros -/

abbrev _root_.C99.Proof.VCGen.SymHeap1.mem {tags : TypeEnv} {mInit : Mem} {osInit : OSState}
    {m : Mem} {os : OSState} {b : BlockId} {off : Int64} {schema : StructSchema}
    {vals : FieldVals} {written : List String} {freed : BlockId → Prop}
    (_ : SymHeap1 tags mInit osInit m os b off schema vals written freed) : Mem := m

abbrev _root_.C99.Proof.VCGen.SymHeap2.mem {tags : TypeEnv} {mInit : Mem} {osInit : OSState}
    {m : Mem} {os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop}
    (_ : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed) : Mem := m

theorem _root_.C99.Proof.VCGen.StructAt.congr_block {tags : TypeEnv} {m1 m2 : Mem}
    {b : BlockId} {off : Int64} {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m1 b off schema reqRW vals) (heq : m2.blocks b = m1.blocks b) :
    StructAt tags m2 b off schema reqRW vals :=
  hs.of_blocks_eq heq

theorem _root_.C99.Proof.VCGen.StructAt.congr_blocks {tags : TypeEnv} {m1 m2 : Mem}
    {b : BlockId} {off : Int64} {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m1 b off schema reqRW vals) (heq : m2.blocks b = m1.blocks b) :
    StructAt tags m2 b off schema reqRW vals :=
  hs.of_blocks_eq heq

theorem _root_.C99.Proof.VCGen.SymHeap1.step_roExt {tags : TypeEnv} {mInit m m' : Mem}
    {osInit os : OSState} {b : BlockId} {off : Int64} {schema : StructSchema}
    {vals : FieldVals} {written : List String} {freed : BlockId → Prop}
    (sh : SymHeap1 tags mInit osInit m os b off schema vals written freed)
    (hro : ROExt m m') :
    SymHeap1 tags mInit osInit m' os b off schema vals written freed := by
  have hb : m'.blocks b = m.blocks b := hro.2.1 b sh.sAt.lt_nextBlock
  refine ⟨sh.eff.step_roExt_gen hro, sh.notFreed, sh.sAt.of_blocks_eq hb, fun f hf hnw => ?_⟩
  have hrw : Sem.readVal tags m' b (Int64.ofInt (off.toInt + f.off)) f.ty =
      Sem.readVal tags m b (Int64.ofInt (off.toInt + f.off)) f.ty := by
    unfold Sem.readVal Mem.readBytes; rw [hb]
  exact hrw.trans (sh.unchanged f hf hnw)

theorem _root_.C99.Proof.VCGen.SymHeap2.readField?_unchanged1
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

section SchemaCompleteHelper

open Lean Meta Elab Tactic in
local elab "unfold_lhs" h:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let some (_, lhs, rhs) := decl.type.eq? | throwError "expected equality at {h}"
  let some lhs' ← unfoldDefinition? lhs | throwError "cannot unfold head of {lhs}"
  let newType ← mkEq lhs' rhs
  let goal ← getMainGoal
  let prf := mkFVar decl.fvarId
  let newGoal ← goal.assert decl.userName newType prf
  let (_, newGoal) ← newGoal.intro1P
  let newGoal ← newGoal.tryClear decl.fvarId
  replaceMainGoal [newGoal]

theorem zStreamSchemaComplete :
    StructSchemaComplete (progOfTUs Zlib.allFiles).tags zStreamSchema := by
  intro fld foff fty hfl
  by_cases hmem_nm : fld ∈ zStreamSchema.fields.map (·.name)
  · rcases List.mem_map.mp hmem_nm with ⟨fd, hmem, rfl⟩
    have hfl' := zStreamLayoutOK.fieldLayoutSome fd hmem
    rw [hfl'] at hfl
    injection hfl with hp
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    exact ⟨fd, hmem, rfl, rfl, rfl⟩
  · dsimp only [zStreamSchema] at hmem_nm hfl
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem_nm
    rcases hmem_nm with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    unfold fieldLayout? at hfl
    rw [show (CTy.structTy "z_stream_s").unqual = .structTy "z_stream_s" from rfl] at hfl
    dsimp only at hfl
    rw [prog_tags_lookup_z_stream_s] at hfl
    dsimp only at hfl
    unfold_lhs hfl; rw [show ("next_in" == fld) = false from beq_false_of_ne (Ne.symm h1), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs hfl; rw [show ("avail_in" == fld) = false from beq_false_of_ne (Ne.symm h2), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs hfl; rw [show ("total_in" == fld) = false from beq_false_of_ne (Ne.symm h3), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs hfl; rw [show ("next_out" == fld) = false from beq_false_of_ne (Ne.symm h4), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs hfl; rw [show ("avail_out" == fld) = false from beq_false_of_ne (Ne.symm h5), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs hfl; rw [show ("total_out" == fld) = false from beq_false_of_ne (Ne.symm h6), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs hfl; rw [show ("msg" == fld) = false from beq_false_of_ne (Ne.symm h7), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs hfl; rw [show ("state" == fld) = false from beq_false_of_ne (Ne.symm h8), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs hfl; rw [show ("zalloc" == fld) = false from beq_false_of_ne (Ne.symm h9), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs hfl; rw [show ("zfree" == fld) = false from beq_false_of_ne (Ne.symm h10), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs hfl; rw [show ("opaque" == fld) = false from beq_false_of_ne (Ne.symm h11), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs hfl; rw [show ("data_type" == fld) = false from beq_false_of_ne (Ne.symm h12), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs hfl; rw [show ("adler" == fld) = false from beq_false_of_ne (Ne.symm h13), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs hfl; rw [show ("reserved" == fld) = false from beq_false_of_ne (Ne.symm h14), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs hfl
    cases hfl

end SchemaCompleteHelper

open Lean Elab Tactic in
elab "clear_goal_tag" : tactic => do
  (← getMainGoal).setTag .anonymous

theorem zStreamSchemaComplete_of_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    StructSchemaComplete prog.tags zStreamSchema :=
  h.base.prog_tags_eq ▸ zStreamSchemaComplete

theorem typedCell_to_structAt_zStream {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {sb : BlockId} {soff : Int64}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s")) :
    StructAt prog.tags m sb soff zStreamSchema true FieldVals.empty :=
  TypedCell.to_structAt_empty (zStreamLayoutOK_of_init h) htc

theorem _root_.Zlib.Proof.InflateStateInv.to_structAt_empty {prog : Prog} {gEnv : Env}
    {m0 m : Mem} {os0 : OSState} {strmPtr : Val} {iw : InflateWitness}
    (hinv : InflateStateInv prog.tags gEnv m strmPtr iw)
    (h : InitLibzAllProps prog gEnv m0 os0) :
    StructAt prog.tags m iw.stBid 0 inflateStateSchema true FieldVals.empty :=
  inflateStateInv_to_structAt_empty h hinv

/-- Byte-level preservation outside the written fields of `(b, off, schema)`. -/
def BytesOutside (mInit m : Mem) (b : BlockId) (off : Int64)
    (schema : StructSchema) (written : List String) : Prop :=
  ∀ {blk1 blk2}, mInit.blocks b = some blk1 → m.blocks b = some blk2 →
    ∀ i, (¬ ∃ f, f.name ∈ written ∧ f ∈ schema.fields ∧
      off.toInt.toNat + f.off ≤ i ∧ i < off.toInt.toNat + f.off + f.sz) →
      blk2.bytes i = blk1.bytes i

theorem BytesOutside.init (m : Mem) (b : BlockId) (off : Int64) (schema : StructSchema) :
    BytesOutside m m b off schema [] := by
  intro b1 b2 h1 h2 i _; rw [h1] at h2; cases h2; rfl

theorem BytesOutside.step_mut {mInit m m' : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {written : List String} {fd : FieldDesc}
    (hbu : BytesOutside mInit m b off schema written)
    (hsome : ∃ blk, m.blocks b = some blk)
    (hmem : fd ∈ schema.fields)
    (hmut : MemMutRange m m' b (off.toInt.toNat + fd.off) (off.toInt.toNat + fd.off + fd.sz)) :
    BytesOutside mInit m' b off schema (fd.name :: written) := by
  intro blk0 blk2 h0 h2 i hnot
  obtain ⟨blk1, h1⟩ := hsome
  obtain ⟨blk2', h2', _, hby⟩ := hmut.2.2 blk1 h1
  rw [h2] at h2'; cases h2'
  have hnot_fd : i < off.toInt.toNat + fd.off ∨ off.toInt.toNat + fd.off + fd.sz ≤ i := by
    rcases Nat.lt_or_ge i (off.toInt.toNat + fd.off) with hlt | hge
    · exact Or.inl hlt
    · rcases Nat.lt_or_ge i (off.toInt.toNat + fd.off + fd.sz) with hlt2 | hge2
      · exact False.elim (hnot ⟨fd, .head _, hmem, hge, hlt2⟩)
      · exact Or.inr hge2
  exact (hby i hnot_fd).trans (hbu h0 h1 i (fun ⟨f, hfw, hfm, hlo, hhi⟩ => hnot ⟨f, .tail _ hfw, hfm, hlo, hhi⟩))

theorem BytesOutside.step_other {mInit m m' : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {written : List String}
    (hbu : BytesOutside mInit m b off schema written) (heq : m'.blocks b = m.blocks b) :
    BytesOutside mInit m' b off schema written := by
  intro blk0 blk2 h0 h2 i hnot
  exact hbu h0 (heq.symm.trans h2) i hnot

theorem BytesOutside.widen_written {mInit m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {w1 w2 : List String}
    (hbu : BytesOutside mInit m b off schema w1) (hsub : ∀ k ∈ w1, k ∈ w2) :
    BytesOutside mInit m b off schema w2 := by
  intro blk0 blk2 h0 h2 i hnot
  exact hbu h0 h2 i (fun ⟨f, hfw, hfm, hlo, hhi⟩ => hnot ⟨f, hsub _ hfw, hfm, hlo, hhi⟩)

theorem _root_.C99.Proof.VCGen.SymHeap1.vc_assign_eq_by_mem_bu
    {prog : Prog} {cfg : PointerConfig} {s : SymState} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)}
    {mInit : Mem} {osInit : OSState} {b : BlockId} {addr off : Int64}
    {schema : StructSchema} {vals : FieldVals} {written : List String} {freed : BlockId → Prop}
    {fd : FieldDesc} {fty : CTy} {rval cv : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : SymHeap1 prog.tags mInit osInit s.mem s.os b off schema vals written freed)
    (hbu : BytesOutside mInit s.mem b off schema written)
    (hmem : fd ∈ schema.fields) (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt (off.toInt + fd.off)) (hnc : fd.ty.isConst = false)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hcast : vcPureCast? fd.ty rval = some cv) (ht : ValScalarTyped fd.ty cv)
    (hk : ∀ m',
      SymHeap1 prog.tags mInit osInit m' s.os b off schema (vals.set fd.name cv) (fd.name :: written) freed →
      BytesOutside mInit m' b off schema (fd.name :: written) →
      K cv fty { regs := s.regs, stack := s.stack, mem := m', os := s.os } mv
        ((b, Int64.ofInt (off.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh b addr fty rval rty K := by
  subst htyeq
  have hf := sh.sAt.layoutOK.field?_of_mem hmem
  refine sh.sAt.vc_write_match_at hf haddr hnc hmh ?_
  unfold vcCast; rw [hcast]
  refine ⟨ht, fun m' _ hs' hmut => ?_⟩
  exact hk m' (sh.step_writeField hf hs' hmut) (hbu.step_mut sh.sAt.blk_some hmem hmut)

theorem _root_.C99.Proof.VCGen.SymHeap2.vc_assign_eq1_by_mem_bu2
    {prog : Prog} {cfg : PointerConfig} {s : SymState} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)}
    {mInit : Mem} {osInit : OSState}
    {b1 : BlockId} {addr off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop} {fd : FieldDesc} {fty : CTy} {rval cv : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : SymHeap2 prog.tags mInit osInit s.mem s.os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hbu2 : BytesOutside mInit s.mem b2 off2 schema2 w2)
    (hmem : fd ∈ schema1.fields) (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt (off1.toInt + fd.off)) (hnc : fd.ty.isConst = false)
    (hmh : ∀ p ∈ mh, p.1 ≠ b1 ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off1.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off1.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hcast : vcPureCast? fd.ty rval = some cv) (ht : ValScalarTyped fd.ty cv)
    (hk : ∀ m',
      SymHeap2 prog.tags mInit osInit m' s.os
        b1 off1 schema1 (vals1.set fd.name cv) (fd.name :: w1)
        b2 off2 schema2 vals2 w2 freed →
      BytesOutside mInit m' b2 off2 schema2 w2 →
      K cv fty { regs := s.regs, stack := s.stack, mem := m', os := s.os } mv
        ((b1, Int64.ofInt (off1.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh b1 addr fty rval rty K := by
  subst htyeq
  have hf := sh.s1.layoutOK.field?_of_mem hmem
  refine sh.s1.vc_write_match_at hf haddr hnc hmh ?_
  unfold vcCast; rw [hcast]
  refine ⟨ht, fun m' _ hs1' hmut => ?_⟩
  exact hk m' (sh.step_writeField1 hf hs1' hmut) (hbu2.step_other (hmut.2.1 b2 sh.hne.symm))

theorem _root_.C99.Proof.VCGen.SymHeap2.vc_assign_eq2_by_mem_bu2
    {prog : Prog} {cfg : PointerConfig} {s : SymState} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)}
    {mInit : Mem} {osInit : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {addr off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop} {fd : FieldDesc} {fty : CTy} {rval cv : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : SymHeap2 prog.tags mInit osInit s.mem s.os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hbu2 : BytesOutside mInit s.mem b2 off2 schema2 w2)
    (hmem : fd ∈ schema2.fields) (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt (off2.toInt + fd.off)) (hnc : fd.ty.isConst = false)
    (hmh : ∀ p ∈ mh, p.1 ≠ b2 ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off2.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off2.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hcast : vcPureCast? fd.ty rval = some cv) (ht : ValScalarTyped fd.ty cv)
    (hk : ∀ m',
      SymHeap2 prog.tags mInit osInit m' s.os
        b1 off1 schema1 vals1 w1
        b2 off2 schema2 (vals2.set fd.name cv) (fd.name :: w2) freed →
      BytesOutside mInit m' b2 off2 schema2 (fd.name :: w2) →
      K cv fty { regs := s.regs, stack := s.stack, mem := m', os := s.os } mv
        ((b2, Int64.ofInt (off2.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh b2 addr fty rval rty K := by
  subst htyeq
  have hf := sh.s2.layoutOK.field?_of_mem hmem
  refine sh.s2.vc_write_match_at hf haddr hnc hmh ?_
  unfold vcCast; rw [hcast]
  refine ⟨ht, fun m' _ hs2' hmut => ?_⟩
  exact hk m' (sh.step_writeField2 hf hs2' hmut) (hbu2.step_mut sh.s2.blk_some hmem hmut)

theorem _root_.C99.Proof.VCGen.SymHeap1.vc_assign_comp_by_mem
    {prog : Prog} {cfg : PointerConfig} {op : AssignOp} {bop : BinOp}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {mInit : Mem} {osInit : OSState} {b : BlockId} {addr off : Int64}
    {schema : StructSchema} {vals : FieldVals} {written : List String} {freed : BlockId → Prop}
    {fd : FieldDesc} {fty : CTy} {oldV rval : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : SymHeap1 prog.tags mInit osInit s.mem s.os b off schema vals written freed)
    (hbop : Sem.assignOpToBin? op = some bop)
    (hmem : fd ∈ schema.fields) (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt (off.toInt + fd.off)) (hnc : fd.ty.isConst = false)
    (hv : vals fd.name = some oldV)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hbin : vcBinary cfg prog.tags s.mem bop oldV fd.ty rval rty fun rawV _ =>
      vcCast s.mem fd.ty rawV fun cv _ =>
        ValScalarTyped fd.ty cv ∧
        ∀ m',
          SymHeap1 prog.tags mInit osInit m' s.os b off schema (vals.set fd.name cv) (fd.name :: written) freed →
          K cv fty { regs := s.regs, stack := s.stack, mem := m', os := s.os } mv
            ((b, Int64.ofInt (off.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg op s mv mh b addr fty rval rty K := by
  subst htyeq
  have hf := sh.sAt.layoutOK.field?_of_mem hmem
  refine sh.sAt.vc_compound_write_match_at hbop hf haddr hnc hv hmh ?_
  exact vcBinary_mono hbin fun rawV _ hrc =>
    vcCast_mono hrc fun cv _ ⟨ht, hk⟩ => ⟨ht, fun m' _ hs' hmut => hk m' (sh.step_writeField hf hs' hmut)⟩

theorem _root_.C99.Proof.VCGen.SymHeap1.vc_assign_comp_by_mem_bu
    {prog : Prog} {cfg : PointerConfig} {op : AssignOp} {bop : BinOp}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {mInit : Mem} {osInit : OSState} {b : BlockId} {addr off : Int64}
    {schema : StructSchema} {vals : FieldVals} {written : List String} {freed : BlockId → Prop}
    {fd : FieldDesc} {fty : CTy} {oldV rval : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : SymHeap1 prog.tags mInit osInit s.mem s.os b off schema vals written freed)
    (hbu : BytesOutside mInit s.mem b off schema written)
    (hbop : Sem.assignOpToBin? op = some bop)
    (hmem : fd ∈ schema.fields) (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt (off.toInt + fd.off)) (hnc : fd.ty.isConst = false)
    (hv : vals fd.name = some oldV)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hbin : vcBinary cfg prog.tags s.mem bop oldV fd.ty rval rty fun rawV _ =>
      vcCast s.mem fd.ty rawV fun cv _ =>
        ValScalarTyped fd.ty cv ∧
        ∀ m',
          SymHeap1 prog.tags mInit osInit m' s.os b off schema (vals.set fd.name cv) (fd.name :: written) freed →
          BytesOutside mInit m' b off schema (fd.name :: written) →
          K cv fty { regs := s.regs, stack := s.stack, mem := m', os := s.os } mv
            ((b, Int64.ofInt (off.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg op s mv mh b addr fty rval rty K := by
  subst htyeq
  have hf := sh.sAt.layoutOK.field?_of_mem hmem
  refine sh.sAt.vc_compound_write_match_at hbop hf haddr hnc hv hmh ?_
  exact vcBinary_mono hbin fun rawV _ hrc =>
    vcCast_mono hrc fun cv _ ⟨ht, hk⟩ => ⟨ht, fun m' _ hs' hmut =>
      hk m' (sh.step_writeField hf hs' hmut) (hbu.step_mut sh.sAt.blk_some hmem hmut)⟩

theorem _root_.C99.Proof.VCGen.SymHeap2.vc_assign_comp1_by_mem
    {prog : Prog} {cfg : PointerConfig} {op : AssignOp} {bop : BinOp}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {mInit : Mem} {osInit : OSState}
    {b1 : BlockId} {addr off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop} {fd : FieldDesc} {fty : CTy} {oldV rval : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : SymHeap2 prog.tags mInit osInit s.mem s.os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hbop : Sem.assignOpToBin? op = some bop)
    (hmem : fd ∈ schema1.fields) (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt (off1.toInt + fd.off)) (hnc : fd.ty.isConst = false)
    (hv : vals1 fd.name = some oldV)
    (hmh : ∀ p ∈ mh, p.1 ≠ b1 ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off1.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off1.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hbin : vcBinary cfg prog.tags s.mem bop oldV fd.ty rval rty fun rawV _ =>
      vcCast s.mem fd.ty rawV fun cv _ =>
        ValScalarTyped fd.ty cv ∧
        ∀ m',
          SymHeap2 prog.tags mInit osInit m' s.os
            b1 off1 schema1 (vals1.set fd.name cv) (fd.name :: w1)
            b2 off2 schema2 vals2 w2 freed →
          m'.blocks b2 = s.mem.blocks b2 →
          K cv fty { regs := s.regs, stack := s.stack, mem := m', os := s.os } mv
            ((b1, Int64.ofInt (off1.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg op s mv mh b1 addr fty rval rty K := by
  subst htyeq
  have hf := sh.s1.layoutOK.field?_of_mem hmem
  refine sh.s1.vc_compound_write_match_at hbop hf haddr hnc hv hmh ?_
  exact vcBinary_mono hbin fun rawV _ hrc =>
    vcCast_mono hrc fun cv _ ⟨ht, hk⟩ => ⟨ht, fun m' _ hs1' hmut =>
      hk m' (sh.step_writeField1 hf hs1' hmut) (hmut.2.1 b2 sh.hne.symm)⟩

theorem _root_.C99.Proof.VCGen.SymHeap2.vc_assign_comp2_by_mem
    {prog : Prog} {cfg : PointerConfig} {op : AssignOp} {bop : BinOp}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {mInit : Mem} {osInit : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {addr off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop} {fd : FieldDesc} {fty : CTy} {oldV rval : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : SymHeap2 prog.tags mInit osInit s.mem s.os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hbop : Sem.assignOpToBin? op = some bop)
    (hmem : fd ∈ schema2.fields) (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt (off2.toInt + fd.off)) (hnc : fd.ty.isConst = false)
    (hv : vals2 fd.name = some oldV)
    (hmh : ∀ p ∈ mh, p.1 ≠ b2 ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off2.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off2.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hbin : vcBinary cfg prog.tags s.mem bop oldV fd.ty rval rty fun rawV _ =>
      vcCast s.mem fd.ty rawV fun cv _ =>
        ValScalarTyped fd.ty cv ∧
        ∀ m',
          SymHeap2 prog.tags mInit osInit m' s.os
            b1 off1 schema1 vals1 w1
            b2 off2 schema2 (vals2.set fd.name cv) (fd.name :: w2) freed →
          K cv fty { regs := s.regs, stack := s.stack, mem := m', os := s.os } mv
            ((b2, Int64.ofInt (off2.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg op s mv mh b2 addr fty rval rty K := by
  subst htyeq
  have hf := sh.s2.layoutOK.field?_of_mem hmem
  refine sh.s2.vc_compound_write_match_at hbop hf haddr hnc hv hmh ?_
  exact vcBinary_mono hbin fun rawV _ hrc =>
    vcCast_mono hrc fun cv _ ⟨ht, hk⟩ => ⟨ht, fun m' _ hs2' hmut =>
      hk m' (sh.step_writeField2 hf hs2' hmut)⟩

macro "symheap_write_null1 " sh:ident " , " fld:term " , " fd:term : tactic => `(tactic| (
  first
  | refine SymHeap1.vc_assign_eq_by_mem $sh
      (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? $fld = some $fd)).1
      rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
      (fun _ hp => by cases hp) (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]) (Or.inl rfl) ?_
  | refine SymHeap1.vc_assign_eq_by_mem $sh
      (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? $fld = some $fd)).1
      rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
      (fun _ hp => by cases hp) (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]) (Or.inl rfl) ?_
  | refine SymHeap2.vc_assign_eq1_by_mem $sh
      (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? $fld = some $fd)).1
      rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
      (fun _ hp => by cases hp) (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]) (Or.inl rfl) ?_
  dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro m_cur $sh))

macro "symheap_write_null2 " sh:ident " , " fld:term " , " fd:term : tactic => `(tactic| (
  refine SymHeap2.vc_assign_eq2_by_mem $sh
    (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? $fld = some $fd)).1
    rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
    (fun _ hp => by cases hp) (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]) (Or.inl rfl) ?_
  dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro m_cur $sh))

macro "symheap_arrow_rhs1 " sh:ident " , " fld:term " , " fd:term " , " val:term : tactic => `(tactic| (
  first
  | refine SymHeap1.vc_assign_eq_by_mem $sh (cv := $val)
      (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? $fld = some $fd)).1
      rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
      (fun _ hp => by cases hp)
      (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast])
      (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  | refine SymHeap1.vc_assign_eq_by_mem $sh (cv := $val)
      (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? $fld = some $fd)).1
      rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
      (fun _ hp => by cases hp)
      (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast])
      (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  | refine SymHeap2.vc_assign_eq1_by_mem $sh (cv := $val)
      (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? $fld = some $fd)).1
      rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
      (fun _ hp => by cases hp)
      (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast])
      (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro m_cur $sh))

macro "symheap_arrow_rhs2 " sh:ident " , " fld:term " , " fd:term " , " val:term : tactic => `(tactic| (
  refine SymHeap2.vc_assign_eq2_by_mem $sh (cv := $val)
    (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? $fld = some $fd)).1
    rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
    (fun _ hp => by cases hp)
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast])
    (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro m_cur $sh))

macro "symheap_write_bu1 " sh:ident " , " hbu:ident " , " fld:term " , " fd:term : tactic => `(tactic| (
  refine SymHeap1.vc_assign_eq_by_mem_bu $sh $hbu
    (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? $fld = some $fd)).1
    rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
    (fun _ hp => by cases hp)
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast])
    (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro m_cur $sh $hbu))

macro "symheap_write_bu2 " sh:ident " , " hbu:ident " , " fld:term " , " fd:term " , " val:term : tactic => `(tactic| (
  refine SymHeap2.vc_assign_eq2_by_mem_bu2 $sh $hbu (cv := $val)
    (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? $fld = some $fd)).1
    rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
    (fun _ hp => by cases hp)
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast])
    (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro m_cur $sh $hbu))

/-! ## 1. Shared Libc / Memory / Invariant Helpers -/

theorem zlibExt_memcpy_iff (userExt : ExtHandler) :
    ∀ args m os out, zlibExt userExt "memcpy" args m os out ↔ Libc.ExtStep "memcpy" args m os out := by
  intro args m os out
  dsimp [zlibExt]
  have h2 : isStdLibcSym "memcpy" = true := by decide
  simp [h2]

theorem zlibExt_memset_iff (userExt : ExtHandler) :
    ∀ args m os out, zlibExt userExt "memset" args m os out ↔ Libc.ExtStep "memset" args m os out := by
  intro args m os out
  dsimp [zlibExt]
  have h2 : isStdLibcSym "memset" = true := by decide
  simp [h2]

theorem typedCell_congr_blocks {tags : TypeEnv} {m1 m2 : Mem} {sb : BlockId} {soff : Int64} {ty : CTy}
    (hblks : ∀ b, m2.blocks b = m1.blocks b) (htc : TypedCell tags m1 (.ptr sb soff) ty) :
    TypedCell tags m2 (.ptr sb soff) ty := by
  rcases htc with ⟨_, _, blk, hpt, hb, hp, hin, hal⟩
  cases hpt
  exact ⟨sb, soff, blk, rfl, (hblks sb).trans hb, hp, hin, hal⟩

theorem InflateStateInv.win_ne_st {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {strmPtr : Val} {iw : InflateWitness}
    (h : InflateStateInv tags gEnv m strmPtr iw) :
    ∀ wb, iw.win? = some wb → wb ≠ iw.stBid := h.2.1

/-- Minimal invariant sufficient for `inflateReset2` (satisfied by `InflateStateInv`,
`InflateStatePreResetInv`, and freshly `zmemzero`'d `inflate_state` in `inflateInit2_`). -/
def InflateStateReset2Ready (tags : TypeEnv) (_gEnv : Env) (m : Mem)
    (strmPtr : Val) (iw : InflateWitness) : Prop :=
  HeapRwBlock m iw.stBid 8328 8 ∧
  (∀ wb, iw.win? = some wb → wb ≠ iw.stBid) ∧
  readField? tags m strmPtr "z_stream_s" "state" = some (.ptr iw.stBid 0) ∧
  readField? tags m strmPtr "z_stream_s" "zalloc" = some (.fnPtr "zcalloc") ∧
  readField? tags m strmPtr "z_stream_s" "zfree" = some (.fnPtr "zcfree") ∧
  (∃ op, readField? tags m strmPtr "z_stream_s" "opaque" = some op ∧
    (op = .null ∨ ∃ ob ooff, op = .ptr ob ooff)) ∧
  let st : Val := .ptr iw.stBid 0
  readField? tags m st "inflate_state" "strm" = some strmPtr ∧
  (∃ mode, readNatField? tags m st "inflate_state" "mode" = some mode ∧
    16180 ≤ mode ∧ mode ≤ 16211) ∧
  (∃ check, readNatField? tags m st "inflate_state" "check" = some check) ∧
  (∃ wbits,
    readNatField? tags m st "inflate_state" "wbits" = some wbits ∧
    match iw.win? with
    | none =>
      readField? tags m st "inflate_state" "window" = some .null
    | some wb =>
      8 ≤ wbits ∧ wbits ≤ 15 ∧
      readField? tags m st "inflate_state" "window" = some (.ptr wb 0) ∧
      ∃ wblk, m.blocks wb = some wblk ∧ wblk.kind = .heap ∧ wblk.perm = .rw ∧
        2 ^ wbits ≤ wblk.size ∧ 1 ≤ wblk.align) ∧
  (∃ length_ offset_ extra lenbits distbits ncode nlen ndist have_ was,
    readNatField? tags m st "inflate_state" "length" = some length_ ∧
    readNatField? tags m st "inflate_state" "offset" = some offset_ ∧
    readNatField? tags m st "inflate_state" "extra" = some extra ∧
    readNatField? tags m st "inflate_state" "lenbits" = some lenbits ∧
    readNatField? tags m st "inflate_state" "distbits" = some distbits ∧
    readNatField? tags m st "inflate_state" "ncode" = some ncode ∧
    readNatField? tags m st "inflate_state" "nlen" = some nlen ∧
    readNatField? tags m st "inflate_state" "ndist" = some ndist ∧
    readNatField? tags m st "inflate_state" "have" = some have_ ∧
    readNatField? tags m st "inflate_state" "was" = some was)

/-- Invariant sufficient for `inflateReset` (allows stale `wsize`/`whave`/`wnext` when
`inflateReset2` just freed `state->window` and before `inflateReset` zeroes them). -/
def InflateStateResetReady (tags : TypeEnv) (gEnv : Env) (m : Mem)
    (strmPtr : Val) (iw : InflateWitness) : Prop :=
  InflateStateReset2Ready tags gEnv m strmPtr iw ∧
  let st : Val := .ptr iw.stBid 0
  (∃ reqwrap, readIntField? tags m st "inflate_state" "reqwrap" = some reqwrap ∧
    0 ≤ reqwrap ∧ reqwrap ≤ 7 ∧ reqwrap ≠ 4) ∧
  (∃ reqbits reqwrap,
    readNatField? tags m st "inflate_state" "reqbits" = some reqbits ∧
    readIntField? tags m st "inflate_state" "reqwrap" = some reqwrap ∧
    (reqbits = 0 ∨ (8 ≤ reqbits ∧ reqbits ≤ 15)) ∧
    (reqwrap = 0 → 8 ≤ reqbits))

theorem _root_.Zlib.Proof.InflateReset.InflateStatePreResetInv.toReset2Ready
    {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {iw : InflateWitness}
    (h : InflateStatePreResetInv tags gEnv m strmPtr iw) :
    InflateStateReset2Ready tags gEnv m strmPtr iw := by
  rcases h with ⟨hh, hdisj, hst, hza, hzf, hop, hstrm, hmode, _, _, hck, hwin, hsc⟩
  rcases hwin with ⟨_, wb, _, _, _, _, _, _, hwb, _, _, _, _, _, _, _, _, _, hmatch⟩
  refine ⟨hh, hdisj, hst, hza, hzf, hop, hstrm, hmode, hck, ⟨wb, hwb, ?_⟩, hsc⟩
  cases hw : iw.win? with
  | none => rw [hw] at hmatch; exact hmatch.1
  | some winb =>
    rw [hw] at hmatch
    rcases hmatch with ⟨b1, b2, hwf, wblk, hmb, hwk, hwp, hwsz, hwal, _⟩
    exact ⟨b1, b2, hwf, wblk, hmb, hwk, hwp, hwsz, hwal⟩

theorem _root_.Zlib.Proof.InflateReset.InflateStatePreResetInv.toResetReady
    {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {iw : InflateWitness}
    (h : InflateStatePreResetInv tags gEnv m strmPtr iw) :
    InflateStateResetReady tags gEnv m strmPtr iw := by
  refine ⟨h.toReset2Ready, h.2.2.2.2.2.2.2.2.2.1, ?_⟩
  rcases h.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨rb, _, _, _, _, _, rwr, hrb, _, _, _, _, _, hrwr, hrb_ok, _, hrw0, _, _⟩
  exact ⟨rb, rwr, hrb, hrwr, hrb_ok, hrw0⟩

theorem InflateStateReset2Ready.unique {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {strmPtr : Val} {iw1 iw2 : InflateWitness}
    (h1 : InflateStateReset2Ready tags gEnv m strmPtr iw1)
    (h2 : InflateStateReset2Ready tags gEnv m strmPtr iw2) :
    iw1 = iw2 := by
  have hst : some (Val.ptr iw1.stBid 0) = some (Val.ptr iw2.stBid 0) := h1.2.2.1.symm.trans h2.2.2.1
  injection hst with hp; injection hp with hbid _
  have hwin : iw1.win? = iw2.win? := by
    rcases h1 with ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, hm1⟩, _⟩
    rcases h2 with ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, hm2⟩, _⟩
    rw [hbid] at hm1
    cases hw1 : iw1.win? with
    | none =>
      cases hw2 : iw2.win? with
      | none => rfl
      | some _ => simp only [hw1] at hm1; simp only [hw2] at hm2; cases hm1.symm.trans hm2.2.2.1
    | some _ =>
      cases hw2 : iw2.win? with
      | none => simp only [hw1] at hm1; simp only [hw2] at hm2; cases hm1.2.2.1.symm.trans hm2
      | some _ =>
        simp only [hw1] at hm1; simp only [hw2] at hm2
        have heq := hm1.2.2.1.symm.trans hm2.2.2.1
        injection heq with hp2; injection hp2 with hweq _; rw [hweq]
  cases iw1; cases iw2; dsimp only at hbid hwin; subst hbid hwin; rfl

theorem InflateStateReset2Ready.owned_heap {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {strmPtr : Val} {iw : InflateWitness} (h : InflateStateReset2Ready tags gEnv m strmPtr iw) :
    ∀ x ∈ iw.ownedList, ∃ blk, m.blocks x = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw := by
  rcases h with ⟨⟨stblk, hst, hstk, hstp, _⟩, _, _, _, _, _, _, _, _, hwin, _⟩
  intro x hx
  simp only [InflateWitness.ownedList, List.mem_cons] at hx
  rcases hx with rfl | hwm
  · exact ⟨stblk, hst, hstk, hstp⟩
  · cases hw' : iw.win? with
    | none => simp [hw'] at hwm
    | some wb =>
      rw [hw'] at hwm
      simp only [Option.toList_some, List.mem_singleton] at hwm
      subst hwm
      rcases hwin with ⟨_, _, hmatch⟩
      rw [hw'] at hmatch
      rcases hmatch with ⟨_, _, _, wblk, hmwb, hwk, hwp, _⟩
      exact ⟨wblk, hmwb, hwk, hwp⟩

theorem InflateStateReset2Ready.congr_blocks {tags : TypeEnv} {gEnv : Env}
    {m1 m2 : Mem} {sb : BlockId} {soff : Int64} {iw : InflateWitness}
    (hsb : m2.blocks sb = m1.blocks sb)
    (hpres : ∀ b ∈ iw.ownedList, m2.blocks b = m1.blocks b)
    (h : InflateStateReset2Ready tags gEnv m1 (.ptr sb soff) iw) :
    InflateStateReset2Ready tags gEnv m2 (.ptr sb soff) iw := by
  have hst : m2.blocks iw.stBid = m1.blocks iw.stBid :=
    hpres iw.stBid (by simp [InflateWitness.ownedList])
  rcases h with ⟨hh, hdisj, hs1, hs2, hs3, hop, hstrm, hmode, hck, hwin, hsc⟩
  refine ⟨hh.congr_blocks hst, hdisj,
    (readField?_congr_block tags hsb).trans hs1,
    (readField?_congr_block tags hsb).trans hs2,
    (readField?_congr_block tags hsb).trans hs3,
    by simpa [readField?_congr_block tags hsb] using hop,
    (readField?_congr_block tags hst).trans hstrm,
    by simpa [readNatField?_congr_block tags hst] using hmode,
    by simpa [readNatField?_congr_block tags hst] using hck,
    ?_, ?_⟩
  · rcases hwin with ⟨wb, hwb, hmatch⟩
    refine ⟨wb, (readNatField?_congr_block tags hst).trans hwb, ?_⟩
    cases hw_eq : iw.win? with
    | none =>
      rw [hw_eq] at hmatch
      simpa [hw_eq, readField?_congr_block tags hst] using hmatch
    | some winb =>
      rw [hw_eq] at hmatch
      have hwin_blk : m2.blocks winb = m1.blocks winb :=
        hpres winb (by simp [InflateWitness.ownedList, hw_eq])
      rcases hmatch with ⟨b1, b2, hwf, wblk, hmb, rest⟩
      exact ⟨b1, b2, (readField?_congr_block tags hst).trans hwf, wblk, hwin_blk ▸ hmb, rest⟩
  · rcases hsc with ⟨le, off, ex, lb, db, nc, nl, nd, hv, was, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩
    refine ⟨le, off, ex, lb, db, nc, nl, nd, hv, was, ?_⟩
    simp only [readNatField?_congr_block tags hst]
    exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩

theorem InflateStateResetReady.congr_blocks {tags : TypeEnv} {gEnv : Env}
    {m1 m2 : Mem} {sb : BlockId} {soff : Int64} {iw : InflateWitness}
    (hsb : m2.blocks sb = m1.blocks sb)
    (hpres : ∀ b ∈ iw.ownedList, m2.blocks b = m1.blocks b)
    (h : InflateStateResetReady tags gEnv m1 (.ptr sb soff) iw) :
    InflateStateResetReady tags gEnv m2 (.ptr sb soff) iw := by
  have hst : m2.blocks iw.stBid = m1.blocks iw.stBid :=
    hpres iw.stBid (by simp [InflateWitness.ownedList])
  rcases h with ⟨h2, hrw, ⟨rb, rwr, hrb, hrwr, hok, himp⟩⟩
  exact ⟨h2.congr_blocks hsb hpres,
    by simpa [readIntField?_congr_block tags hst] using hrw,
    ⟨rb, rwr, (readNatField?_congr_block tags hst).trans hrb,
      (readIntField?_congr_block tags hst).trans hrwr, hok, himp⟩⟩

theorem InflateStateReset2Ready.to_structAt_empty {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {strmPtr : Val} {iw : InflateWitness}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hinv : InflateStateReset2Ready prog.tags gEnv m strmPtr iw) :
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

/-! ## 2. Minimal `inflateStateCheck` Spec (`inflateStateCheckMinSpec`) -/

def InflateStateCheckMinPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr, args = [strmPtr] ∧
    (strmPtr = .null ∨ ∃ iw, InflateStateReset2Ready prog.tags gEnv m strmPtr iw)

def InflateStateCheckMinRet (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (ret : Val) : Prop :=
  ∃ strmPtr, args = [strmPtr] ∧
    ((strmPtr = .null ∧ ret = .int .i32 1) ∨
     ((∃ iw, InflateStateReset2Ready prog.tags gEnv m strmPtr iw) ∧ ret = .int .i32 0))

private def inflateStateCheckMinAnn : AnnStmt :=
  annotateCStmt {} inflateTU_fn_inflateStateCheck.body

theorem inflateStateCheck_min_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      inflateTU_fn_inflateStateCheck inflateStateCheckMinAnn
      (InflateStateCheckMinPre prog gEnv m0 os0)
      (fun m os args rv m' os' =>
        MemBlocksUnchanged m m' ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
          InflateStateCheckMinRet prog gEnv m args rv) := by
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, rfl, hst_or⟩
  have hok_s := zStreamLayoutOK_of_init h
  have hok_i := inflateStateLayoutOK_of_init h
  dsimp only [inflateTU_fn_inflateStateCheck, inflateStateCheckMinAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  vc_decl_state
  rcases hst_or with rfl | ⟨iw, hiw⟩
  · rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
    refine vcExprR_logOr_true (vcExprR_logOr_true ?_)
    vc_steps
    exact ⟨(1 : BitVec 32) ≠ 0, rfl, by decide, (1 : BitVec 32) ≠ 0, rfl, by decide,
      fun _ => ⟨MemUnchanged.refl m, hlib, .null, rfl, Or.inl ⟨rfl, rfl⟩⟩,
      fun hc => False.elim (hc (by decide))⟩
  · have hst_f := hiw.2.2.1
    cases strmPtr with
    | undef | «void» | «int» _ _ | null | fnPtr _ | vaList _ => simp [readField?] at hst_f
    | ptr sb soff =>
      obtain ⟨mode, hmode_f, hmode_lo, hmode_hi⟩ := hiw.2.2.2.2.2.2.2.1
      obtain ⟨hmode_lt32, hmode_rv⟩ := readVal_u32_of_readNatField?_schema hok_i rfl
        (by zlib_schema_field_tac) rfl hmode_f
      have hmode_rf : readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "mode" =
          some (.int .u32 (BitVec.ofNat IntKind.u32.bits mode)) := by
        unfold readField?
        rw [h.prog_tags_eq, fieldLayout_inflate_state_mode, ← h.prog_tags_eq]
        exact hmode_rv
      rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
      refine vcExprR_logOr_false (vcExprR_logOr_false ?_ ?_) ?_
      · vc_steps; exact ⟨(0 : BitVec 32) ≠ 0, rfl, fun hc => hc rfl⟩
      · rw [vcExprR_binary_mk]
        vc_schema_read_strm hok_s , "zalloc" , hiw.2.2.2.1
        vc_steps
        exact ⟨fun hc => False.elim (hc rfl), fun _ => ⟨(0 : BitVec 32) ≠ 0, rfl, fun hc => hc rfl⟩⟩
      · rw [vcExprR_binary_mk]
        vc_schema_read_strm hok_s , "zfree" , hiw.2.2.2.2.1
        vc_steps
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩⟩
        vc_schema_read_strm hok_s , "state" , hst_f
        dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
          vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, beq_self_eq_true, ↓reduceIte,
          Sem.assignOpToBin?, vcBindVal]
        refine ⟨by decide, rfl, Or.inr ⟨iw.stBid, 0, rfl⟩, ?_⟩
        rintro _ rfl
        rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
        refine vcExprR_logOr_false (vcExprR_logOr_false (vcExprR_logOr_false ?_ ?_) ?_) ?_
        · vc_steps; exact ⟨(0 : BitVec 32) ≠ 0, rfl, fun hc => hc rfl⟩
        · rw [vcExprR_binary_mk]
          vc_schema_read_state hok_i ,
            ⟨"strm", 0, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))), 8, 8⟩ ,
            hiw.2.2.2.2.2.2.1
          vc_step
          refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
          unfold vcBinary vcPtrEqBool?
          dsimp only [CTy.isPtr, CTy.unqual, CTy.decay]
          simp only [Bool.true_or, Bool.true_and,
            show (BinOp.ne == .eq) = false from rfl, show (BinOp.ne == .ne) = true from rfl,
            beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
          exact ⟨fun hc => False.elim (hc rfl),
            fun _ => ⟨trivial, (0 : BitVec 32) ≠ 0, rfl, fun hc => hc rfl⟩⟩
        · rw [vcExprR_binary_mk]
          vc_schema_read_state hok_i ,
            ⟨"mode", 8, .typedef "inflate_mode" (.int .u32), 4, 4⟩ , hmode_rf
          refine vcExprR_var_enum h.base rfl rfl (by decide) enumConst_HEAD ?_
          unfold vcBinary vcIntBinOp
          dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, IntKind.signed, IntKind.bits]
          rw [show IntKind.usualArith .u32 .i32 = .u32 from rfl]
          dsimp only [IntKind.signed, IntKind.bits, valIntNum]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hlt_f : Sem.cmpOrd .lt
              ((BitVec.ofInt 32 ((BitVec.ofNat 32 mode).toNat : Int)).toNat : Int)
              ((BitVec.ofInt 32 (BitVec.ofInt 32 16180).toInt).toNat : Int) = false := by
            simp only [Sem.cmpOrd, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hmode_lt32, decide_eq_false_iff_not]
            have hhead_v : ((BitVec.ofInt 32 (BitVec.ofInt 32 16180).toInt).toNat : Int) = 16180 := by decide
            rw [hhead_v]; omega
          rw [hlt_f]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, fun hc => False.elim (hc rfl),
            fun _ => ⟨trivial, (0 : BitVec 32) ≠ 0, rfl, fun hc => hc rfl⟩⟩
        · rw [vcExprR_binary_mk]
          vc_schema_read_state hok_i ,
            ⟨"mode", 8, .typedef "inflate_mode" (.int .u32), 4, 4⟩ , hmode_rf
          refine vcExprR_var_enum h.base rfl rfl (by decide) enumConst_SYNC ?_
          unfold vcBinary vcIntBinOp
          dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, IntKind.signed, IntKind.bits]
          rw [show IntKind.usualArith .u32 .i32 = .u32 from rfl]
          dsimp only [IntKind.signed, IntKind.bits, valIntNum]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hgt_f : Sem.cmpOrd .gt
              ((BitVec.ofInt 32 ((BitVec.ofNat 32 mode).toNat : Int)).toNat : Int)
              ((BitVec.ofInt 32 (BitVec.ofInt 32 16211).toInt).toNat : Int) = false := by
            simp only [Sem.cmpOrd, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hmode_lt32, decide_eq_false_iff_not]
            have hsync_v : ((BitVec.ofInt 32 (BitVec.ofInt 32 16211).toInt).toNat : Int) = 16211 := by decide
            rw [hsync_v]; omega
          rw [hgt_f]
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨trivial, fun hc => False.elim (hc rfl), fun _ => ?_⟩
          dsimp only [vcBranch, vcTruthy]
          refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
          vc_steps
          exact ⟨MemUnchanged.refl m, hlib, .ptr sb soff, rfl, Or.inr ⟨⟨iw, hiw⟩, rfl⟩⟩

noncomputable def inflateStateCheckMinSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateStateCheck
      (InflateStateCheckMinPre prog gEnv m0 os0)
      (fun m os args rv m' os' =>
        MemBlocksUnchanged m m' ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
          InflateStateCheckMinRet prog gEnv m args rv) :=
  FrozenCallSpec.of_vcFn_ro_lib (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    inflateTU_fn_inflateStateCheck inflateStateCheckMinAnn
    (InflateStateCheckMinPre prog gEnv m0 os0)
    (InflateStateCheckMinRet prog gEnv)
    h.prog_fns_inflateStateCheck (erase_annotateCStmt {} inflateTU_fn_inflateStateCheck.body)
    (fun p hp => by simp [inflateTU_fn_inflateStateCheck] at hp; subst hp; rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, strmPtr, rfl, hst⟩
      refine ⟨hslot.libGlobalsOk hlib, strmPtr, rfl, hst.imp id fun ⟨iw, hiw⟩ => ⟨iw, ?_⟩⟩
      have hst_f := hiw.2.2.1
      cases strmPtr with
      | undef | «void» | «int» _ _ | null | fnPtr _ | vaList _ => simp [readField?] at hst_f
      | ptr sb soff =>
        obtain ⟨sblk, hsblk⟩ : ∃ blk, m_clean.blocks sb = some blk := by
          cases hb : m_clean.blocks sb with
          | some blk => exact ⟨blk, rfl⟩
          | none =>
            exfalso; unfold readField? Sem.readVal Mem.readBytes at hst_f
            rw [h.prog_tags_eq, fieldLayout_z_stream_s_state] at hst_f
            simp [hb, CTy.unqual] at hst_f
        exact hiw.congr_blocks (hslot.agree sb (hslot.not_mem_of_some hsblk))
          (fun b hb => hslot.agree b (hslot.not_mem_of_some (hiw.owned_heap b hb).choose_spec.1)))
    (fun hp => hp.1)
    (by
      rintro m_clean m os args rv bs _ ⟨_, strmPtr, rfl, hst_c⟩ ⟨_, hargs, hdisj⟩
      injection hargs with hp; subst hp
      refine ⟨strmPtr, rfl, hdisj.imp id fun ⟨_, hret⟩ => ?_⟩
      rcases hst_c with rfl | hpre_iw
      · exfalso; rcases hdisj with ⟨_, hr⟩ | ⟨⟨_, hiw⟩, _⟩
        · rw [hr] at hret; cases hret
        · simp [InflateStateReset2Ready, readField?] at hiw
      · exact ⟨hpre_iw, hret⟩)
    (inflateStateCheck_min_vcFn h userExt)

/-! ## 3. `inflateReset` Pre-Reset Core Spec & Exact `FrozenInflateResetPost` Spec -/

def InflateResetCorePre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr sb soff iw, args = [strmPtr] ∧ strmPtr = .ptr sb soff ∧
    TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
    InflateStateResetReady prog.tags gEnv m strmPtr iw ∧
    sb ∉ iw.ownedList ∧ HeapBlocksFreshFromLib m0 os0 iw.ownedList

def InflateResetCorePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .int .i32 0 ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr sb soff iw iw' freed,
    args = [strmPtr] ∧ strmPtr = .ptr sb soff ∧
    InflateStateResetReady prog.tags gEnv m strmPtr iw ∧
    iw'.stBid = iw.stBid ∧
    (iw'.win? = iw.win? ∨ (iw'.win? = none ∧ ∀ w, iw.win? = some w → m'.blocks w = none)) ∧
    (∀ b, freed b → iw.win? = some b ∧ iw'.win? = none) ∧
    InflateStateInv prog.tags gEnv m' strmPtr iw' ∧
    TypedCell prog.tags m' strmPtr (.structTy "z_stream_s") ∧
    readNatField? prog.tags m' strmPtr "z_stream_s" "total_in" = some 0 ∧
    readNatField? prog.tags m' strmPtr "z_stream_s" "total_out" = some 0 ∧
    (∀ wrap, readIntField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "wrap" = some wrap →
      InflateAccumulatorsInit prog.tags m' strmPtr wrap) ∧
    (StreamAccumulatorsInit prog.tags m strmPtr →
      StreamAccumulatorsInit prog.tags m' strmPtr) ∧
    (∀ reqwrap, readIntField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "reqwrap" = some reqwrap →
      reqwrap ≠ 0 → StreamAccumulatorsInit prog.tags m' strmPtr) ∧
    (∀ fld, fld ∈ (["state", "next_in", "avail_in", "next_out", "avail_out"] : List String) →
      readField? prog.tags m' strmPtr "z_stream_s" fld =
        readField? prog.tags m strmPtr "z_stream_s" fld) ∧
    readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "mode" = some 16180 ∧
    readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "bits" = some 0 ∧
    readIntField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "last" = some 0 ∧
    readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "wsize" = some 0 ∧
    readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "whave" = some 0 ∧
    readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "wnext" = some 0 ∧
    readField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "head" = some .null ∧
    readField? prog.tags m' strmPtr "z_stream_s" "msg" = some .null ∧
    PreservesOutsideRange m m' sb soff 112 ∧
    FramePreserved m m' (fun b => b = sb ∨ b ∈ iw.ownedList) ∧
    StackPostPreserved m m' (fun b => PtrBlock strmPtr = some b) ∧
    NoHeapLeak m m' (fun b => b ∈ iw'.ownedList) ∧
    LocalEffect m m' os os' [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun b => b = iw.stBid) (fun _ => False) freed

private def inflateResetCoreAnn : AnnStmt :=
  annotateCStmt {} inflateTU_fn_inflateReset.body

private noncomputable def inflateResetCoreSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
      (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
        (inflateStateCheckMinSpec h userExt).spec)
      (zcfreeCallSpec h.base))
    (inflateResetKeepCoreSpec h userExt).spec

theorem inflateResetCore_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (inflateResetCoreSpecs h userExt)
      inflateTU_fn_inflateReset inflateResetCoreAnn
      (InflateResetCorePre prog gEnv m0 os0) (InflateResetCorePost prog gEnv m0 os0) := by
  let fchk := inflateStateCheckMinSpec h userExt
  let fzcf : CallSpec prog zlibPointerConfig (zlibExt userExt) := zcfreeCallSpec h.base
  let fkeep := inflateResetKeepCoreSpec h userExt
  have hsym_chk : fchk.spec.sym = "inflateStateCheck" := fchk.sym_eq
  have hsym_zcf : fzcf.sym = "zcfree" := rfl
  have hsym_keep : fkeep.spec.sym = "inflateResetKeep" := fkeep.sym_eq
  have hctr_keep : (inflateResetCoreSpecs h userExt).toContracts "inflateResetKeep" =
      some fkeep.spec.toCallContract := by
    dsimp only [inflateResetCoreSpecs]
    rw [SpecEnv.toContracts_apply, ← hsym_keep, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_zcf : (inflateResetCoreSpecs h userExt).toContracts "zcfree" =
      some fzcf.toCallContract := by
    dsimp only [inflateResetCoreSpecs]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_keep]; decide),
      ← hsym_zcf, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_chk : (inflateResetCoreSpecs h userExt).toContracts "inflateStateCheck" =
      some fchk.spec.toCallContract := by
    dsimp only [inflateResetCoreSpecs]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_keep]; decide),
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_zcf]; decide),
      ← hsym_chk, Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, _, sb, soff, iw, rfl, rfl, htc, hiw_full, hsb_not_own, hfresh⟩
  have hne_sb_st : sb ≠ iw.stBid :=
    fun heq => hsb_not_own (heq ▸ by simp [InflateWitness.ownedList])
  have hok_s := zStreamLayoutOK_of_init h
  have hok_i := inflateStateLayoutOK_of_init h
  have hcomp_i := inflateStateSchemaComplete_of_init h
  rcases hiw_full with ⟨hiw2, ⟨reqwrap0, hreqw_f, hreqw_lo, hreqw_hi, hreqw_ne4⟩,
    ⟨reqbits0, reqwrap0_w, hreqb_f, hreqw_f2, hreqb_ok, hreqw0_imp⟩⟩
  have hiw_full : InflateStateResetReady prog.tags gEnv m (.ptr sb soff) iw :=
    ⟨hiw2, ⟨reqwrap0, hreqw_f, hreqw_lo, hreqw_hi, hreqw_ne4⟩,
      ⟨reqbits0, reqwrap0_w, hreqb_f, hreqw_f2, hreqb_ok, hreqw0_imp⟩⟩
  rcases hiw2 with ⟨hst_hrw, hdisj_w, hs_st, hs_za, hs_zf, ⟨op0, hs_op, hop_ok⟩,
    hstrm, hmode0, hck0, ⟨wbits0, hwbits_f, hwin_match⟩, hsc0⟩
  have hiw2 : InflateStateReset2Ready prog.tags gEnv m (.ptr sb soff) iw :=
    ⟨hst_hrw, hdisj_w, hs_st, hs_za, hs_zf, ⟨op0, hs_op, hop_ok⟩,
     hstrm, hmode0, hck0, ⟨wbits0, hwbits_f, hwin_match⟩, hsc0⟩
  rw [hreqw_f] at hreqw_f2; injection hreqw_f2 with hrw_eq; subst hrw_eq
  obtain ⟨hreqb_lt32, hreqb_rv⟩ := readVal_u32_of_readNatField?_schema hok_i rfl
    (by zlib_schema_field_tac) rfl hreqb_f
  obtain ⟨hwbits_lt32, hwbits_rv⟩ := readVal_u32_of_readNatField?_schema hok_i rfl
    (by zlib_schema_field_tac) rfl hwbits_f
  obtain ⟨_, _, hreqw_rv⟩ := readVal_i32_of_readIntField?_schema hok_i rfl
    (by zlib_schema_field_tac) rfl hreqw_f
  let winVal0 : Val := match iw.win? with | none => .null | some wb => .ptr wb 0
  have hwin_f : readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "window" = some winVal0 := by
    cases hw : iw.win? with
    | none => simp only [winVal0, hw] at hwin_match ⊢; exact hwin_match
    | some wb => simp only [winVal0, hw] at hwin_match ⊢; exact hwin_match.2.2.1
  have hwin_rv := readVal_of_readField?_schema hok_i rfl (by zlib_schema_field_tac) hwin_f
  have hrd_state := readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac) hs_st
  have hrd_zfree := readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac) hs_zf
  have hrd_op := readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac) hs_op
  have sh0 := SymHeap2.init (os := os) hne_sb_st
    (TypedCell.to_structAt_empty hok_s htc) (hiw2.to_structAt_empty h)
  have sh := ((((((sh0.withField1 (fld := "state") (by zlib_schema_field_tac) hrd_state).withField1
    (fld := "zfree") (by zlib_schema_field_tac) hrd_zfree).withField1
    (fld := "opaque") (by zlib_schema_field_tac) hrd_op).withField2
    (fld := "reqwrap") (by zlib_schema_field_tac) hreqw_rv).withField2
    (fld := "reqbits") (by zlib_schema_field_tac) hreqb_rv).withField2
    (fld := "wbits") (by zlib_schema_field_tac) hwbits_rv).withField2
    (fld := "window") (by zlib_schema_field_tac) hwin_rv
  clear sh0
  dsimp only [inflateTU_fn_inflateReset, inflateResetCoreAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  vc_decl_state
  -- 1. `if (inflateStateCheck(strm)) return Z_STREAM_ERROR;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflateStateCheck ?_
  dsimp only [CTy.unqual]; rw [hctr_chk]; dsimp only [CallSpec.toCallContract]
  refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
  vc_steps
  have hco_chk : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
      [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
    rw [fchk.paramTys_eq, fchk.variadic_eq]
    exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
  rw [hco_chk]; dsimp only; rw [fchk.pre_eq]
  refine ⟨⟨hlib, .ptr sb soff, rfl, Or.inr ⟨iw, hiw2⟩⟩, ?_⟩
  intro rv_chk m_chk os_chk hpo_chk
  rw [fchk.post_eq] at hpo_chk
  rcases hpo_chk with ⟨hmu_chk, hos_chk, _, strm', hargs', hchk_disj⟩
  subst os_chk; injection hargs' with hp'; subst hp'
  have hrv0 : rv_chk = .int .i32 0 := by
    rcases hchk_disj with ⟨hbad, _⟩ | ⟨_, hr⟩
    · cases hbad
    · exact hr
  subst hrv0
  have sh := sh.step_roExt (MemUnchanged.roExt hmu_chk)
  refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
  -- 2. `state = (struct inflate_state FAR *)strm->state;`
  symheap_read
  dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
    vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, beq_self_eq_true, ↓reduceIte,
    Sem.assignOpToBin?, vcBindVal]
  refine ⟨by decide, rfl, Or.inr ⟨iw.stBid, 0, rfl⟩, ?_⟩
  rintro _ rfl
  -- 3. `if (state->wbits != state->reqbits)`
  let reqbBv : BVU32 := BitVec.ofNat IntKind.u32.bits reqbits0
  let reqwBv : BV32 := BitVec.ofInt IntKind.i32.bits reqwrap0
  let winVal1 : Val := if wbits0 ≠ reqbits0 then .null else winVal0
  let freed1 : BlockId → Prop := fun x => wbits0 ≠ reqbits0 ∧ iw.win? = some x
  let vals1_init : FieldVals :=
    ((FieldVals.empty.set "state" (.ptr iw.stBid 0)).set "zfree" (.fnPtr "zcfree")).set "opaque" op0
  let vals2_join : FieldVals :=
    (((FieldVals.empty.set "reqwrap" (.int .i32 reqwBv)).set
      "reqbits" (.int .u32 reqbBv)).set
      "wbits" (.int .u32 reqbBv)).set "window" winVal1
  let regs_st : List (String × Val × CTy) :=
    [("state", .ptr iw.stBid 0, .ptr (.structTy "inflate_state")),
     ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]
  have hreqb_cast : BitVec.ofInt 32 ((reqbits0 : Int) % 4294967296) = reqbBv := by
    have h1 : (reqbits0 : Int) % 4294967296 = (reqbits0 : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1, BitVec.ofInt_natCast]; rfl
  refine vcStmtListGen_if_join
    (fun s' =>
      s'.regs = regs_st ∧ s'.stack = [] ∧ s'.os = os ∧
      SymHeap2 prog.tags m os s'.mem os
        sb soff zStreamSchema vals1_init []
        iw.stBid 0 inflateStateSchema vals2_join ["wbits", "window"]
        freed1) ?_ ?_
  · rw [vcExprR_binary_mk]
    symheap_read; symheap_read
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.decay, CTy.intKind?, CTy.unqual]
    rw [show IntKind.usualArith .u32 .u32 = .u32 from rfl]
    dsimp only [IntKind.signed, IntKind.bits, Sem.ofIntCast, valIntNum]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcmp_eq : Sem.cmpOrd .ne
        ((BitVec.ofInt 32 ((BitVec.ofNat 32 wbits0).toNat : Int)).toNat : Int)
        ((BitVec.ofInt 32 ((BitVec.ofNat 32 reqbits0).toNat : Int)).toNat : Int) =
        decide (wbits0 ≠ reqbits0) := by
      simp only [Sem.cmpOrd, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hwbits_lt32, Nat.mod_eq_of_lt hreqb_lt32]
      by_cases hq : wbits0 = reqbits0 <;> simp [hq, bne_iff_ne, Int.ofNat_inj]
    refine ⟨trivial, ?_⟩
    rw [hcmp_eq]
    unfold vcBranch vcTruthy; dsimp only
    refine ⟨fun htr => ?_, fun hfl => ?_⟩
    · have hwne : wbits0 ≠ reqbits0 := by
        by_cases hq : wbits0 = reqbits0
        · simp [hq] at htr
        · exact hq
      dsimp only [kJoinOf]
      vc_step
      cases hwin_opt : iw.win? with
      | none =>
        have hwin0_null : winVal0 = .null := by simp [winVal0, hwin_opt]
        vc_step; symheap_read; rw [hwin0_null]; vc_steps
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
        symheap_write; symheap_read; symheap_write; vc_step
        try dsimp only [SymState.exitBlock]
        have sh' := ((sh.congr_vals (fun _ _ _ hv => hv) (vals2' := vals2_join) (by
          intro f v _ hv
          simp only [vals2_join, winVal1, hwin0_null, ite_self, FieldVals.set] at hv ⊢
          by_cases h1 : f.name = "window"
          · simp [h1] at hv ⊢; exact hv
          · by_cases h2 : f.name = "wbits"
            · simp [h2, hreqb_cast] at hv ⊢; exact hv
            · by_cases h3 : f.name = "reqbits"
              · simp [h3] at hv ⊢; exact hv
              · by_cases h4 : f.name = "reqwrap"
                · simp [h4] at hv ⊢; exact hv
                · simp [h1, h2, h3, h4, FieldVals.empty] at hv)).widen_written
          (w1' := []) (w2' := ["wbits", "window"])
          (fun _ hk => hk) (by intro k hk; simp at hk ⊢; exact Or.inl hk)).widen_freed (freed2 := freed1)
          (fun x => ⟨False.elim, fun ⟨_, hbad⟩ => by simp [hwin_opt] at hbad⟩)
        exact ⟨rfl, sh'⟩
      | some wb =>
        have hwin0_ptr : winVal0 = .ptr wb 0 := by simp [winVal0, hwin_opt]
        have hwin_m := hwin_match
        simp only [hwin_opt] at hwin_m
        rcases hwin_m with ⟨_, _, _, wblk, hm_wb, hwk_wb, _, _⟩
        have hne_sb_wb : sb ≠ wb :=
          fun heq => hsb_not_own (heq ▸ by simp [InflateWitness.ownedList, hwin_opt])
        have hne_st_wb : iw.stBid ≠ wb := (hdisj_w wb hwin_opt).symm
        have hwb_cur : m_chk.blocks wb = some wblk := by
          have hnt : ¬ TouchesBlock
              [(sb, soff.toInt.toNat, soff.toInt.toNat + 112), (iw.stBid, 0, 8328)] wb := by
            rintro ⟨r, hr, hrb⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact hne_sb_wb hrb
            · exact hne_st_wb hrb
          exact (sh.eff.2.2.1 wb (by simp [hm_wb]) hnt id id).trans hm_wb
        vc_step; symheap_read; rw [hwin0_ptr]; vc_steps
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        rw [vcExprR_arrow_paren]; symheap_read
        dsimp only [CTy.decay, CTy.unqual]
        change match (inflateResetCoreSpecs h userExt).toContracts "zcfree" with
          | none => False | some spec => _
        rw [hctr_zcf]; dsimp only [CallSpec.toCallContract]
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        unfold vcCallArgs; rw [vcExprR_arrow_paren]; symheap_read
        unfold vcCallArgs; vc_step; symheap_read; rw [hwin0_ptr]; vc_steps
        have hco_zcf : Sem.coerceCallArgs m_chk fzcf.paramTys fzcf.variadic
            [(op0, .ptr .void), (.ptr wb 0, .typedef "voidpf" (.ptr .void))] =
            some [op0, .ptr wb 0] := by
          have hp_zcf : fzcf.paramTys = [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] := rfl
          have hv_zcf : fzcf.variadic = false := rfl
          rw [hp_zcf, hv_zcf]
          rcases hop_ok with rfl | ⟨ob, ooff, rfl⟩ <;>
            simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
        rw [hco_zcf]; dsimp only
        refine ⟨⟨op0, .ptr wb 0, rfl, hop_ok, Or.inr ⟨wb, wblk, rfl, hwb_cur, hwk_wb⟩⟩, ?_⟩
        intro rv_zcf m_zcf os_zcf hpo_zcf
        rcases hpo_zcf with ⟨rfl, ⟨_, hzc_post⟩⟩
        rcases hzc_post with ⟨hbad, _⟩ | ⟨wb', _, hpeq, _, _, hnext_zcf, hnone_zcf, hoth_zcf⟩
        · cases hbad
        injection hpeq with hwb_eq _; subst hwb_eq
        have sh := (sh.step_freeHeap hne_sb_wb hne_st_wb hm_wb hwk_wb hwb_cur
          hnext_zcf hnone_zcf hoth_zcf).widen_freed (freed2 := freed1)
          (by intro x; simp only [freed1, hwne, hwin_opt, Option.some.injEq, ne_eq, not_false_eq_true, true_and, false_or]; exact eq_comm)
        vc_step; symheap_write; vc_step
        symheap_write_null2 sh , "window" , ⟨"window", 88, .ptr (.int .u8), 8, 8⟩
        vc_step; symheap_write; symheap_read; symheap_write; vc_steps
        try dsimp only [SymState.exitBlock]
        refine ⟨rfl, ?_⟩
        exact (sh.congr_vals (fun _ _ _ hv => hv) (vals2' := vals2_join) (by
          intro f v _ hv
          simp only [vals2_join, winVal1, hwne, ne_eq, not_false_eq_true, ↓reduceIte, FieldVals.set] at hv ⊢
          by_cases h1 : f.name = "window"
          · simp [h1] at hv ⊢; exact hv
          · by_cases h2 : f.name = "wbits"
            · simp [h2, hreqb_cast] at hv ⊢; exact hv
            · by_cases h3 : f.name = "reqbits"
              · simp [h3] at hv ⊢; exact hv
              · by_cases h4 : f.name = "reqwrap"
                · simp [h4] at hv ⊢; exact hv
                · simp [h1, h2, h3, h4, FieldVals.empty] at hv)).widen_written
          (w1' := []) (w2' := ["wbits", "window"]) (fun _ hk => hk) (fun _ hk => hk)
    · have hweq : wbits0 = reqbits0 := by
        by_cases hq : wbits0 = reqbits0
        · exact hq
        · exfalso; apply hfl; simp [hq, IntKind.bits]
      have hnwne : ¬ wbits0 ≠ reqbits0 := fun hne => hne hweq
      refine ⟨rfl, trivial, trivial, ?_⟩
      exact ((sh.congr_vals (fun _ _ _ hv => hv) (vals2' := vals2_join) (by
        intro f v _ hv
        simp only [vals2_join, winVal1, hweq, ne_eq, not_true_eq_false, ↓reduceIte,
          reqbBv, reqwBv, FieldVals.set] at hv ⊢
        by_cases h1 : f.name = "window"
        · simp [h1] at hv ⊢; exact hv
        · by_cases h2 : f.name = "wbits"
          · simp [h2] at hv ⊢; exact hv
          · by_cases h3 : f.name = "reqbits"
            · simp [h3] at hv ⊢; exact hv
            · by_cases h4 : f.name = "reqwrap"
              · simp [h4] at hv ⊢; exact hv
              · simp [h1, h2, h3, h4, FieldVals.empty] at hv)).widen_written
        (w1' := []) (w2' := ["wbits", "window"])
        (fun _ hk => hk) (by intro k hk; cases hk)).widen_freed
        (fun x => ⟨False.elim, fun ⟨hbad, _⟩ => hnwne hbad⟩)
  · -- Continuation after `if (state->wbits != state->reqbits)`
    rintro ⟨regs', stk', m_cur, os'⟩ ⟨rfl, rfl, hos', sh⟩
    dsimp only at hos' sh; subst os'
    vc_step; symheap_write; symheap_read; symheap_write
    vc_step; symheap_write; vc_step; symheap_write
    vc_step; symheap_write; vc_step; symheap_write
    vc_step; symheap_write; vc_step; symheap_write
    let iw' : InflateWitness :=
      { stBid := iw.stBid, win? := if wbits0 ≠ reqbits0 then none else iw.win? }
    have hiw'_st : iw'.stBid = iw.stBid := rfl
    have hiw'_sub : ∀ b ∈ iw'.ownedList, b ∈ iw.ownedList := by
      intro b hb
      dsimp only [iw', InflateWitness.ownedList] at hb ⊢
      by_cases hq : wbits0 ≠ reqbits0
      · simp [hq] at hb; simp [hb]
      · simp [hq] at hb ⊢; exact hb
    have hfr1_exact : ∀ b, freed1 b → iw.win? = some b ∧ iw'.win? = none := by
      rintro b ⟨hne, hwb⟩
      exact ⟨hwb, by simp [iw', hne]⟩
    have hfr1_own : ∀ b, freed1 b → b ∈ iw.ownedList := by
      rintro b ⟨_, hwb⟩
      simp [InflateWitness.ownedList, hwb]
    have hoth_st1 : ∀ fld, fld ∉ (["wnext", "whave", "wsize", "wrap", "wbits", "window"] : List String) →
        readField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" fld =
          readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld :=
      fun fld hn => sh.readField?_unchanged2 hcomp_i rfl hn
    have hoth_nat1 : ∀ fld, fld ∉ (["wnext", "whave", "wsize", "wrap", "wbits", "window"] : List String) →
        readNatField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" fld =
          readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld := by
      intro fld hn; unfold readNatField?; rw [hoth_st1 fld hn]
    have hoth_int1 : ∀ fld, fld ∉ (["wnext", "whave", "wsize", "wrap", "wbits", "window"] : List String) →
        readIntField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" fld =
          readIntField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld := by
      intro fld hn; unfold readIntField?; rw [hoth_st1 fld hn]
    have hs1_unch1 : ∀ fld (fd : FieldDesc), zStreamSchema.field? fld = some fd →
        readField? prog.tags m_cur (.ptr sb soff) "z_stream_s" fld =
          readField? prog.tags m (.ptr sb soff) "z_stream_s" fld :=
      fun fld fd hf => sh.readField?_unchanged1_of_field rfl hf (by simp)
    have hst_blk1 : HeapRwBlock m_cur iw.stBid 8328 8 := by
      rcases hst_hrw with ⟨blk2, hb2, hk2, hp2, hsz2, hal2⟩
      obtain ⟨blk2', hb2', hmeta, _⟩ := sh.eff.2.2.2.1 iw.stBid blk2 hb2
        (Or.inl ⟨(iw.stBid, 0, 8328), .tail _ (.head _), rfl⟩) sh.notFreed2
      exact ⟨blk2', hb2', hmeta.2.2.2.1.trans hk2, hmeta.2.2.1.trans hp2,
        hmeta.1 ▸ hsz2, hmeta.2.1 ▸ hal2⟩
    have hwsize_cur : readNatField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "wsize" = some 0 :=
      sh.s2.readNatField?_u32
    have hwhave_cur : readNatField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "whave" = some 0 :=
      sh.s2.readNatField?_u32
    have hwnext_cur : readNatField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "wnext" = some 0 :=
      sh.s2.readNatField?_u32
    have hreqw_toInt : reqwBv.toInt = reqwrap0 := by
      simp only [reqwBv, IntKind.bits, BitVec.toInt_ofInt]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    have hwrap_cur : readIntField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "wrap" = some reqwrap0 :=
      sh.s2.readIntField?_i32 (bv := BitVec.ofInt 32 reqwBv.toInt)
        (hz := by rw [hreqw_toInt, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega))
    have hwbits_cur : readNatField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "wbits" = some reqbits0 :=
      sh.s2.readNatField?_u32 (bv := reqbBv)
        (hn := by simp only [reqbBv, IntKind.bits, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hreqb_lt32)
    have hpre_keep : InflateStatePreResetInv prog.tags gEnv m_cur (.ptr sb soff) iw' := by
      refine ⟨hiw'_st ▸ hst_blk1,
        (fun wb hwb => by
          dsimp only [iw'] at hwb
          by_cases hq : wbits0 ≠ reqbits0
          · simp [hq] at hwb
          · simp [hq] at hwb; exact hdisj_w wb hwb),
        (hs1_unch1 "state" _ (by zlib_schema_field_tac)).trans hs_st,
        (hs1_unch1 "zalloc" _ (by zlib_schema_field_tac)).trans hs_za,
        (hs1_unch1 "zfree" _ (by zlib_schema_field_tac)).trans hs_zf,
        ⟨op0, (hs1_unch1 "opaque" _ (by zlib_schema_field_tac)).trans hs_op, hop_ok⟩,
        (hoth_st1 "strm" (by decide)).trans hstrm,
        by simpa [hiw'_st, hoth_nat1 "mode" (by decide)] using hmode0,
        ⟨reqwrap0, hiw'_st ▸ hwrap_cur, hreqw_lo, hreqw_hi, hreqw_ne4⟩,
        ⟨reqwrap0, (hoth_int1 "reqwrap" (by decide)).trans hreqw_f, hreqw_lo, hreqw_hi, hreqw_ne4⟩,
        by simpa [hiw'_st, hoth_nat1 "check" (by decide)] using hck0,
        ?_, ?_⟩
      · refine ⟨reqbits0, reqbits0, 0, 0, 0, reqwrap0, reqwrap0,
          (hoth_nat1 "reqbits" (by decide)).trans hreqb_f,
          hwbits_cur, hwsize_cur, hwhave_cur, hwnext_cur, hwrap_cur,
          (hoth_int1 "reqwrap" (by decide)).trans hreqw_f,
          hreqb_ok, hreqb_ok, hreqw0_imp, hreqw0_imp, ?_⟩
        by_cases hq : wbits0 ≠ reqbits0
        · dsimp only [iw']; rw [ite_eq_left_of_eq_true _ _ (eq_true hq)]
          have hwin_cur : readField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "window" = some .null := by
            have h := sh.s2.readField?_eq (fld := "window") (v := winVal1)
            dsimp only [winVal1] at h; rw [ite_eq_left_of_eq_true _ _ (eq_true hq)] at h; exact h
          exact ⟨hwin_cur, rfl, rfl, rfl⟩
        · have hweq : wbits0 = reqbits0 := Classical.not_not.mp hq
          dsimp only [iw']; rw [ite_eq_right_of_eq_false _ _ (eq_false hq)]
          have hwin_cur : readField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "window" = some winVal0 := by
            have h := sh.s2.readField?_eq (fld := "window") (v := winVal1)
            dsimp only [winVal1] at h; rw [ite_eq_right_of_eq_false _ _ (eq_false hq)] at h; exact h
          cases hw : iw.win? with
          | none => exact ⟨by simpa [winVal0, hw] using hwin_cur, rfl, rfl, rfl⟩
          | some wb =>
            rw [hw] at hwin_match
            rcases hwin_match with ⟨b1, b2, _, wblk, hm_wb, hwk, hwp, hwsz, hwal⟩
            have hne1 : wb ≠ sb := fun heq => hsb_not_own (heq ▸ by simp [InflateWitness.ownedList, hw])
            have hne2 : wb ≠ iw.stBid := hdisj_w wb hw
            have hnt : ¬ TouchesBlock
                [(sb, soff.toInt.toNat, soff.toInt.toNat + 112), (iw.stBid, 0, 8328)] wb := by
              rintro ⟨r, hr, hrb⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact hne1 hrb.symm
              · exact hne2 hrb.symm
            have hwb_eq := sh.eff.2.2.1 wb (by simp [hm_wb]) hnt id (by simp [freed1, hq])
            exact ⟨hweq ▸ b1, hweq ▸ b2, by simpa [winVal0, hw] using hwin_cur,
              wblk, hwb_eq.trans hm_wb, hwk, hwp, hweq ▸ hwsz, hwal, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · rw [hiw'_st]
        rcases hsc0 with ⟨le, off, ex, lb, db, nc, nl, nd, hv, was,
          r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩
        exact ⟨le, off, ex, lb, db, nc, nl, nd, hv, was,
          (hoth_nat1 "length" (by decide)).trans r1,
          (hoth_nat1 "offset" (by decide)).trans r2,
          (hoth_nat1 "extra" (by decide)).trans r3,
          (hoth_nat1 "lenbits" (by decide)).trans r4,
          (hoth_nat1 "distbits" (by decide)).trans r5,
          (hoth_nat1 "ncode" (by decide)).trans r6,
          (hoth_nat1 "nlen" (by decide)).trans r7,
          (hoth_nat1 "ndist" (by decide)).trans r8,
          (hoth_nat1 "have" (by decide)).trans r9,
          (hoth_nat1 "was" (by decide)).trans r10⟩
    -- `return inflateResetKeep(strm);`
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_call_mk]
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflateResetKeep ?_
    dsimp only [CTy.unqual]; rw [hctr_keep]; dsimp only [CallSpec.toCallContract]
    refine ⟨fkeep.sym_eq.symm, fkeep.retTy_eq.symm, by rw [fkeep.paramTys_eq], fkeep.variadic_eq.symm, ?_⟩
    dsimp only [regs_st]; vc_steps
    have hco_keep : Sem.coerceCallArgs m_cur fkeep.spec.paramTys fkeep.spec.variadic
        [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
      rw [fkeep.paramTys_eq, fkeep.variadic_eq]
      exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
    rw [hco_keep]; dsimp only; rw [fkeep.pre_eq]
    refine ⟨⟨sh.libGlobalsOk hlib, .ptr sb soff, sb, soff, iw', rfl, rfl,
      sh.s1.toTypedCell, hpre_keep,
      fun hm => hsb_not_own (hiw'_sub sb hm),
      fun b hb => hfresh b (hiw'_sub b hb)⟩, ?_⟩
    intro rv_k m' os_k hpo_k
    rw [fkeep.post_eq] at hpo_k
    rcases hpo_k with ⟨rfl, hos_k, hlib', _, sb_k, so_k, iw_k, hargs_k, hsp_k,
      hiw_k_pre, hiw_k', htc', htin', htout', hacc', hsacc', h5f', hoth_k,
      hmode', hbits', hlast', hhead', hmsg', _, _, _, _, heff_k⟩
    subst os_k; subst hsp_k; injection hargs_k with hp_k; injection hp_k with h1 h2; subst h1 h2
    have hiw_k_eq : iw_k = iw' := hiw_k_pre.unique hpre_keep
    subst iw_k
    vc_steps
    have heff_k' : LocalEffect m_cur m' os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
        (fun b => b = iw.stBid) (fun _ => False) (fun _ => False) := by
      simpa [hiw'_st] using heff_k
    have heff_tot : LocalEffect m m' os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
        (fun b => b = iw.stBid) (fun _ => False) freed1 :=
      (sh.eff_range1_block2).trans_range1_block2 heff_k'
    have hwin_disj : iw'.win? = iw.win? ∨ (iw'.win? = none ∧ ∀ w, iw.win? = some w → m'.blocks w = none) := by
      by_cases hq : wbits0 ≠ reqbits0
      · right
        refine ⟨by simp [iw', hq], fun w hw => ?_⟩
        obtain ⟨_, _, _, hnone⟩ := heff_tot.2.2.2.2.1 w ⟨hq, hw⟩
        exact hnone
      · left; simp [iw', hq]
    have hoth_k_nat : ∀ fld, fld ∉ inflateResetKeepWrittenState →
        readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" fld =
          readNatField? prog.tags m_cur (.ptr iw'.stBid 0) "inflate_state" fld := by
      intro fld hn; unfold readNatField?; rw [hoth_k fld hn]
    have hoth_k_int : ∀ fld, fld ∉ inflateResetKeepWrittenState →
        readIntField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" fld =
          readIntField? prog.tags m_cur (.ptr iw'.stBid 0) "inflate_state" fld := by
      intro fld hn; unfold readIntField?; rw [hoth_k fld hn]
    have hsacc_tot : StreamAccumulatorsInit prog.tags m (.ptr sb soff) →
        StreamAccumulatorsInit prog.tags m' (.ptr sb soff) := by
      intro hs0
      apply hsacc'
      rcases hs0 with ⟨⟨ti, hti⟩, ⟨to_, hto⟩, ⟨ad, had⟩, ⟨dt, hdt⟩⟩
      refine ⟨⟨ti, ?_⟩, ⟨to_, ?_⟩, ⟨ad, ?_⟩, ⟨dt, ?_⟩⟩
      · unfold readNatField? at hti ⊢; rwa [hs1_unch1 "total_in" _ (by zlib_schema_field_tac)]
      · unfold readNatField? at hto ⊢; rwa [hs1_unch1 "total_out" _ (by zlib_schema_field_tac)]
      · unfold readNatField? at had ⊢; rwa [hs1_unch1 "adler" _ (by zlib_schema_field_tac)]
      · unfold readIntField? at hdt ⊢; rwa [hs1_unch1 "data_type" _ (by zlib_schema_field_tac)]
    have hsacc_nz : ∀ reqwrap, readIntField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "reqwrap" = some reqwrap →
        reqwrap ≠ 0 → StreamAccumulatorsInit prog.tags m' (.ptr sb soff) := by
      intro rw_v hrw_v hnz_v
      rw [hreqw_f] at hrw_v; injection hrw_v with hrw_v; subst hrw_v
      have hwr_m' : readIntField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "wrap" = some reqwrap0 :=
        (hoth_k_int "wrap" (by decide)).trans (hiw'_st ▸ hwrap_cur)
      have hia := hacc' reqwrap0 hwr_m'
      exact ⟨hia.1, hia.2.1, hia.2.2.1.resolve_left hnz_v, hia.2.2.2⟩
    obtain ⟨stblk0, hstb0, hstk0, _⟩ := hst_hrw
    have h0_so : 0 ≤ soff.toInt := (StructAt.inBounds sh.s1).1
    exact ⟨rfl, rfl, hlib', .ptr sb soff, sb, soff, iw, iw', freed1, rfl, rfl,
      hiw_full, hiw'_st, hwin_disj, hfr1_exact, hiw_k', htc', htin', htout', hacc', hsacc_tot, hsacc_nz,
      (fun fld hm => (h5f' fld hm).trans (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;>
          exact hs1_unch1 _ _ (by zlib_schema_field_tac))),
      hmode', hbits', hlast',
      (hoth_k_nat "wsize" (by decide)).trans (hiw'_st ▸ hwsize_cur),
      (hoth_k_nat "whave" (by decide)).trans (hiw'_st ▸ hwhave_cur),
      (hoth_k_nat "wnext" (by decide)).trans (hiw'_st ▸ hwnext_cur),
      hhead', hmsg',
      LocalEffect.to_preservesOutsideRange heff_tot hne_sb_st
        (fun hf => hsb_not_own (hfr1_own sb hf))
        (fun i hin => by
          rcases hin with ⟨r, hr, hrb, hlo, hhi⟩
          simp only [List.mem_singleton] at hr; subst hr; dsimp only at hlo hhi; omega),
      LocalEffect.to_framePreserved heff_tot
        (fun b _ hna => ⟨by rintro ⟨r, hr, hrb⟩; simp only [List.mem_singleton] at hr; subst hr; exact hna (Or.inl hrb.symm),
          fun h2 => hna (Or.inr (h2 ▸ by simp [InflateWitness.ownedList])),
          fun hf => hna (Or.inr (hfr1_own b hf))⟩)
        (fun _ _ _ => id),
      LocalEffect.to_stackPostPreserved_range1_heap2 heff_tot ⟨stblk0, hstb0, hstk0⟩,
      LocalEffect.to_noHeapLeak heff_tot (fun _ hf => False.elim hf),
      heff_tot⟩

noncomputable def inflateResetCoreSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateReset
      (InflateResetCorePre prog gEnv m0 os0) (InflateResetCorePost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (inflateResetCoreSpecs h userExt)
    inflateTU_fn_inflateReset inflateResetCoreAnn
    (InflateResetCorePre prog gEnv m0 os0) (InflateResetCorePost prog gEnv m0 os0)
    h.prog_fns_inflateReset (erase_annotateCStmt {} inflateTU_fn_inflateReset.body)
    (fun p hp => by simp [inflateTU_fn_inflateReset] at hp; subst hp; rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, _, sb0, so0, iw0, rfl, rfl, ⟨_, _, sblk0, hpt, hsb0, _⟩, hiw0, _⟩
        ⟨_, _, _, _, sb, so, iw, _, _, hargs, hsp, hiw_m, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heff⟩
      subst hsp; injection hpt with h1 h2; subst h1 h2
      injection hargs with hp; injection hp with h1 h2; subst h1 h2
      have hst_m := hiw_m.1.2.2.1
      rw [readField?_congr_block prog.tags (hslot.agree sb0 (hslot.not_mem_of_some hsb0)), hiw0.1.2.2.1] at hst_m
      injection hst_m with hp2; injection hp2 with hbid_eq _
      obtain ⟨stblk0, hstb0, _⟩ := hiw0.1.1
      refine ⟨_, _, _, _, heff, fun x hx => ⟨?_, ?_⟩⟩
      · rintro ⟨r, hr, hrx⟩; simp at hr; subst hr; rw [← hrx] at hx; exact hslot.not_mem_of_some hsb0 hx
      · intro heq; rw [heq, ← hbid_eq] at hx; exact hslot.not_mem_of_some hstb0 hx)
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks
        ⟨rfl, rfl, hlib, _, sb, so, iw, iw', freed, rfl, rfl, hiw, hsteq, hwd, hfr, hiw',
         htc, htin, htout, hacc, hsacc, hsacc_nz, h5f, hmode, hbits, hlast, hwz, hwh, hwn, hhd, hmsg, hpor, hfp, hsp, hnhl, heff⟩
      exact ⟨rfl, rfl, LibGlobalsOk.congr_blocks hblks hlib, _, sb, so, iw, iw', freed, rfl, rfl,
        hiw, hsteq,
        hwd.imp id (fun ⟨h1, h2⟩ => ⟨h1, fun w hw => (hblks w).trans (h2 w hw)⟩),
        hfr, InflateStateInv.congr_all_blocks hblks hiw',
        typedCell_congr_blocks hblks htc,
        (readNatField?_congr_block prog.tags (hblks sb)).trans htin,
        (readNatField?_congr_block prog.tags (hblks sb)).trans htout,
        fun wrap hwr => InflateAccumulatorsInit.congr_block (hblks sb)
          (hacc wrap ((readIntField?_congr_block prog.tags (hblks iw'.stBid)).symm.trans hwr)),
        fun hs0 => StreamAccumulatorsInit.congr_block (hblks sb) (hsacc hs0),
        fun rw_v hrw hnz => StreamAccumulatorsInit.congr_block (hblks sb) (hsacc_nz rw_v hrw hnz),
        fun fld hm => (readField?_congr_block prog.tags (hblks sb)).trans (h5f fld hm),
        (readNatField?_congr_block prog.tags (hblks iw'.stBid)).trans hmode,
        (readNatField?_congr_block prog.tags (hblks iw'.stBid)).trans hbits,
        (readIntField?_congr_block prog.tags (hblks iw'.stBid)).trans hlast,
        (readNatField?_congr_block prog.tags (hblks iw'.stBid)).trans hwz,
        (readNatField?_congr_block prog.tags (hblks iw'.stBid)).trans hwh,
        (readNatField?_congr_block prog.tags (hblks iw'.stBid)).trans hwn,
        (readField?_congr_block prog.tags (hblks iw'.stBid)).trans hhd,
        (readField?_congr_block prog.tags (hblks sb)).trans hmsg,
        PreservesOutsideRange.congr_blocks_right hblks hpor,
        FramePreserved.congr_blocks_right hblks hfp,
        StackPostPreserved.congr_blocks_right hle hblks hsp,
        NoHeapLeak.congr_blocks_right hblks hnhl,
        heff.post_ext hle hblks⟩)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, _, sb, so, iw, rfl, rfl, htc, hiw, hnot, hfr⟩
      rcases htc with ⟨_, _, sblk0, hpt, hsb0, hp0, hin0, hal0⟩
      cases hpt
      exact ⟨hslot.libGlobalsOk hlib, _, sb, so, iw, rfl, rfl,
        ⟨sb, so, sblk0, rfl, hslot.blocks_eq_of_some hsb0, hp0, hin0, hal0⟩,
        hiw.congr_blocks (hslot.agree sb (hslot.not_mem_of_some hsb0))
          (fun b hb => hslot.agree b (hslot.not_mem_of_some (hiw.1.owned_heap b hb).choose_spec.1)),
        hnot, hfr⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot hstk
        ⟨hlib_c, _, sb0, so0, iw0, rfl, rfl, ⟨_, _, sblk0, hpt, hsb0, _⟩, hiw0, _⟩
        ⟨rfl, rfl, hlib_a, _, sb, so, iw, iw', freed, hargs, hsp, hiw_m, hsteq, hwd, hfr, hiw'_a,
         htc_a, htin, htout, hacc, hsacc, hsacc_nz, h5f, hmode, hbits, hlast, hwz, hwh, hwn, hhd, hmsg, hpor, _, _, hnhl, heff⟩
      subst hsp; injection hpt with h1 h2; subst h1 h2
      injection hargs with hp; injection hp with h1 h2; subst h1 h2
      have hnot_sb := hslot.not_mem_of_some hsb0
      have hiw0_m : InflateStateResetReady prog.tags gEnv m (.ptr sb0 so0) iw0 :=
        hiw0.congr_blocks (hslot.agree sb0 hnot_sb)
          (fun b hb => hslot.agree b (hslot.not_mem_of_some (hiw0.1.owned_heap b hb).choose_spec.1))
      have hiw_eq : iw = iw0 := hiw_m.1.unique hiw0_m.1
      subst iw
      obtain ⟨stblk0, hstb0, hstk0, _⟩ := hiw0.1.1
      have hnot_st0 : iw0.stBid ∉ bs := hslot.not_mem_of_some hstb0
      have hnot_st : iw'.stBid ∉ bs := hsteq ▸ hnot_st0
      have hdsb := dropBlks_blocks_not_mem m_after bs hnot_sb
      have hdst := dropBlks_blocks_not_mem m_after bs hnot_st
      have hfr_own : ∀ b, freed b → b ∈ iw0.ownedList := fun b hf => by
        simp [InflateWitness.ownedList, (hfr b hf).1]
      have heff_d := heff.post_drop hslot (fun b hb hf =>
        hslot.not_mem_of_some (hiw0.1.owned_heap b (hfr_own b hf)).choose_spec.1 hb)
      have htc_d : TypedCell prog.tags (dropBlks m_after bs) (.ptr sb0 so0) (.structTy "z_stream_s") := by
        rcases htc_a with ⟨_, _, sblk_a, hpt_a, hsb_a, hp_a, hin_a, hal_a⟩
        cases hpt_a; exact ⟨sb0, so0, sblk_a, rfl, hdsb.trans hsb_a, hp_a, hin_a, hal_a⟩
      exact ⟨rfl, rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, _, sb0, so0, iw0, iw', freed, rfl, rfl,
        hiw0, hsteq,
        hwd.imp id (fun ⟨h1, h2⟩ => ⟨h1, fun w hw => by
          have hnot_w := hslot.not_mem_of_some (hiw0.1.owned_heap w (by simp [InflateWitness.ownedList, hw])).choose_spec.1
          rw [dropBlks_blocks_not_mem m_after bs hnot_w]; exact h2 w hw⟩),
        hfr, hslot.drop_inflateStateInv hstk hnot_sb hiw'_a, htc_d,
        (readNatField?_congr_block prog.tags hdsb).trans htin,
        (readNatField?_congr_block prog.tags hdsb).trans htout,
        fun wrap hwr => InflateAccumulatorsInit.congr_block hdsb
          (hacc wrap ((readIntField?_congr_block prog.tags hdst).symm.trans hwr)),
        fun hs0 => StreamAccumulatorsInit.congr_block hdsb
          (hsacc (StreamAccumulatorsInit.congr_block (hslot.agree sb0 hnot_sb) hs0)),
        fun rw_v hrw hnz => StreamAccumulatorsInit.congr_block hdsb
          (hsacc_nz rw_v ((readIntField?_congr_block prog.tags (hslot.agree iw0.stBid hnot_st0)).trans hrw) hnz),
        fun fld hm => (readField?_congr_block prog.tags hdsb).trans
          ((h5f fld hm).trans (readField?_congr_block prog.tags (hslot.agree sb0 hnot_sb))),
        (readNatField?_congr_block prog.tags hdst).trans hmode,
        (readNatField?_congr_block prog.tags hdst).trans hbits,
        (readIntField?_congr_block prog.tags hdst).trans hlast,
        (readNatField?_congr_block prog.tags hdst).trans hwz,
        (readNatField?_congr_block prog.tags hdst).trans hwh,
        (readNatField?_congr_block prog.tags hdst).trans hwn,
        (readField?_congr_block prog.tags hdst).trans hhd,
        (readField?_congr_block prog.tags hdsb).trans hmsg,
        hslot.drop_preservesOutsideRange hnot_sb hpor,
        LocalEffect.to_framePreserved heff_d
          (fun b _ hna => ⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hna (Or.inl hrb.symm),
            fun h2 => hna (Or.inr (h2 ▸ by simp [InflateWitness.ownedList])),
            fun hf => hna (Or.inr (hfr_own b hf))⟩)
          (fun _ _ _ => id),
        LocalEffect.to_stackPostPreserved_range1_heap2 heff_d ⟨stblk0, hstb0, hstk0⟩,
        hslot.drop_noHeapLeak hnhl,
        heff_d⟩)
    (inflateResetCore_vcFn h userExt)

/-- Generic monotonic adapter turning a stronger `FrozenCallSpec` into a target `FrozenCallSpec`
with zero duplicate `vcFn` checking! -/
noncomputable def _root_.Zlib.Proof.FrozenCallSpec.adapt {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {fn : FnDef}
    {Pre1 Pre2 : Mem → OSState → List Val → Prop}
    {Post1 Post2 : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (fc : FrozenCallSpec prog cfg ext fn Pre1 Post1)
    (hpre : ∀ m os args, Pre2 m os args → Pre1 m os args)
    (hpost : ∀ m os args rv m' os', Pre2 m os args → Post1 m os args rv m' os' → Post2 m os args rv m' os')
    (hpre_mono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → Pre2 m_clean os args → Pre2 m os args)
    (hpost_stack : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → Pre2 m_clean os args → Post2 m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧
      (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
        ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack))
    (hpost_drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m →
      (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m_after.blocks b = some blk) →
      Pre2 m_clean os args → Post2 m os args rv m_after os' →
      Post2 m_clean os args rv (dropBlks m_after bs) os') :
    FrozenCallSpec prog cfg ext fn Pre2 Post2 where
  spec :=
    { sym := fc.spec.sym
      paramTys := fc.spec.paramTys
      retTy := fc.spec.retTy
      variadic := fc.spec.variadic
      pre := Pre2
      post := Post2
      pre_mono := fun bs h1 h2 h3 h4 h5 hp => hpre_mono ⟨h1, h2, h3, h4, h5⟩ hp
      post_stack := fun bs h1 h2 h3 h4 h5 hp hpo => hpost_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo
      post_drop := fun bs h1 h2 h3 h4 h5 hp hpo =>
        hpost_drop ⟨h1, h2, h3, h4, h5⟩ (hpost_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo).2.1 hp hpo
      sound := fun hstep hsig hptys hco hp hcont =>
        fc.spec.sound hstep hsig hptys hco (by rw [fc.pre_eq]; exact hpre _ _ _ hp)
          (fun rv m' os' hpo => hcont rv m' os' (hpost _ _ _ _ _ _ hp (by rw [← fc.post_eq]; exact hpo)))
      sound_safe := fun hstep hsig hptys hco hp hcont =>
        fc.spec.sound_safe hstep hsig hptys hco (by rw [fc.pre_eq]; exact hpre _ _ _ hp)
          (fun rv m' os' hpo => hcont rv m' os' (hpost _ _ _ _ _ _ hp (by rw [← fc.post_eq]; exact hpo))) }
  sym_eq := fc.sym_eq
  paramTys_eq := fc.paramTys_eq
  retTy_eq := fc.retTy_eq
  variadic_eq := fc.variadic_eq
  pre_eq := rfl
  post_eq := rfl

/-- Exact `FrozenSpecs.lean` `inflateReset` export specification (`InflateResetPre` / `FrozenInflateResetPost`). -/
noncomputable def inflateReset_frozenSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateReset
      (InflateResetPre prog gEnv m0 os0) (FrozenInflateResetPost prog gEnv m0 os0) :=
  Zlib.Proof.InflateReset.inflateResetExportSpec h userExt

/-! ## 4. `inflateReset2` (`vcFn`, `FrozenCallSpec`, and `ContractSafe`) -/

theorem vcExprR_logAnd_false
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {l r : CExpr}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hl : vcExprR prog cfg contracts baseEnv s mv mh l fun v1 _ s1 mv1 mh1 =>
      ∃ P, vcTruthy v1 = some P ∧ ¬ P ∧ K (.int .i32 0) (.int .i32) s1 mv1 mh1) :
    vcExprR prog cfg contracts baseEnv s mv mh (.logAnd l r) K := by
  unfold vcExprR
  refine vcExprR_mono (fun v1 _ s1 mv1 mh1 ⟨P, htr, hnp, hk⟩ => ?_) hl
  unfold vcBranch; rw [htr]
  exact ⟨fun hp => False.elim (hnp hp), fun _ => hk⟩

theorem vcExprR_logAnd_true
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {l r : CExpr}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hl : vcExprR prog cfg contracts baseEnv s mv mh l fun v1 _ s1 _ _ =>
      s1 = s ∧ ∃ P, vcTruthy v1 = some P ∧ P)
    (hr : vcExprR prog cfg contracts baseEnv s [] [] r fun v2 _ s2 mv2 mh2 =>
      vcBranch v2 (K (.int .i32 1) (.int .i32) s2 mv2 mh2) (K (.int .i32 0) (.int .i32) s2 mv2 mh2)) :
    vcExprR prog cfg contracts baseEnv s mv mh (.logAnd l r) K := by
  unfold vcExprR
  refine vcExprR_mono (fun v1 _ s1 _ _ ⟨hs1, P, htr, hp⟩ => ?_) hl
  subst hs1
  unfold vcBranch; rw [htr]
  exact ⟨fun _ => hr, fun hnp => False.elim (hnp hp)⟩

def InflateReset2CorePre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr wb, args = [strmPtr, .int .i32 wb] ∧
    (strmPtr = .null ∨
     ∃ sb soff iw, strmPtr = .ptr sb soff ∧
       TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
       InflateStateReset2Ready prog.tags gEnv m strmPtr iw ∧
       sb ∉ iw.ownedList ∧ HeapBlocksFreshFromLib m0 os0 iw.ownedList)

def InflateReset2CorePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr wb r, args = [strmPtr, .int .i32 wb] ∧ ret = .int .i32 r ∧
    ((strmPtr = .null ∧ r.toInt = -2 ∧ MemBlocksUnchanged m m') ∨
     (∃ sb soff iw, strmPtr = .ptr sb soff ∧
        InflateStateReset2Ready prog.tags gEnv m strmPtr iw ∧
        StackPostPreserved m m' (fun b => PtrBlock strmPtr = some b) ∧
        ((r.toInt = 0 ∧ ∃ iw' freed,
            iw'.stBid = iw.stBid ∧
            (iw'.win? = iw.win? ∨ (iw'.win? = none ∧ ∀ w, iw.win? = some w → m'.blocks w = none)) ∧
            (∀ b, freed b → iw.win? = some b ∧ iw'.win? = none) ∧
            InflateStateInv prog.tags gEnv m' strmPtr iw' ∧
            TypedCell prog.tags m' strmPtr (.structTy "z_stream_s") ∧
            readNatField? prog.tags m' strmPtr "z_stream_s" "total_in" = some 0 ∧
            readNatField? prog.tags m' strmPtr "z_stream_s" "total_out" = some 0 ∧
            (∀ wrap, readIntField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "wrap" = some wrap →
              InflateAccumulatorsInit prog.tags m' strmPtr wrap) ∧
            (StreamAccumulatorsInit prog.tags m strmPtr →
              StreamAccumulatorsInit prog.tags m' strmPtr) ∧
            (0 ≤ wb.toInt → StreamAccumulatorsInit prog.tags m' strmPtr) ∧
            (∀ fld, fld ∈ (["state", "next_in", "avail_in", "next_out", "avail_out"] : List String) →
              readField? prog.tags m' strmPtr "z_stream_s" fld =
                readField? prog.tags m strmPtr "z_stream_s" fld) ∧
            readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "mode" = some 16180 ∧
            readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "bits" = some 0 ∧
            readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "wsize" = some 0 ∧
            readField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "head" = some .null ∧
            readField? prog.tags m' strmPtr "z_stream_s" "msg" = some .null ∧
            PreservesOutsideRange m m' sb soff 112 ∧
            FramePreserved m m' (fun b => b = sb ∨ b ∈ iw.ownedList) ∧
            NoHeapLeak m m' (fun b => b ∈ iw'.ownedList) ∧
            LocalEffect m m' os os' [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
              (fun b => b = iw.stBid) (fun _ => False) freed) ∨
         (r.toInt = -2 ∧ MemBlocksUnchanged m m'))))

private def inflateReset2Ann : AnnStmt :=
  annotateCStmt {} inflateTU_fn_inflateReset2.body

private noncomputable def inflateReset2Specs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
      (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
        (inflateStateCheckMinSpec h userExt).spec)
      (zcfreeCallSpec h.base))
    (inflateResetCoreSpec h userExt).spec

set_option maxHeartbeats 800000 in
theorem inflateReset2Core_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (inflateReset2Specs h userExt)
      inflateTU_fn_inflateReset2 inflateReset2Ann
      (InflateReset2CorePre prog gEnv m0 os0) (InflateReset2CorePost prog gEnv m0 os0) := by
  let fchk := inflateStateCheckMinSpec h userExt
  let fzcf : CallSpec prog zlibPointerConfig (zlibExt userExt) := zcfreeCallSpec h.base
  let frst := inflateResetCoreSpec h userExt
  have hsym_chk : fchk.spec.sym = "inflateStateCheck" := fchk.sym_eq
  have hsym_zcf : fzcf.sym = "zcfree" := rfl
  have hsym_rst : frst.spec.sym = "inflateReset" := frst.sym_eq
  have hctr_rst : (inflateReset2Specs h userExt).toContracts "inflateReset" =
      some frst.spec.toCallContract := by
    dsimp only [inflateReset2Specs]
    rw [SpecEnv.toContracts_apply, ← hsym_rst, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_zcf : (inflateReset2Specs h userExt).toContracts "zcfree" =
      some fzcf.toCallContract := by
    dsimp only [inflateReset2Specs]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_rst]; decide),
      ← hsym_zcf, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_chk : (inflateReset2Specs h userExt).toContracts "inflateStateCheck" =
      some fchk.spec.toCallContract := by
    dsimp only [inflateReset2Specs]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_rst]; decide),
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_zcf]; decide),
      ← hsym_chk, Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, wb, rfl, hst_or⟩
  dsimp only [inflateTU_fn_inflateReset2, inflateReset2Ann, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  -- Declarations: `int wrap; struct inflate_state FAR *state;`
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  rcases hst_or with rfl | ⟨sb, soff, iw, rfl, htc, hiw, hsb_not_own, hfresh⟩
  · -- Branch 1: `strm == Z_NULL`
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_call_mk]
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflateStateCheck ?_
    dsimp only [CTy.unqual]; rw [hctr_chk]; dsimp only [CallSpec.toCallContract]
    refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
    vc_steps
    have hco_null : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.null, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.null] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]
      exact coerceCallArgs_singleton_scalar (Or.inl rfl)
    rw [hco_null]; dsimp only; rw [fchk.pre_eq]
    refine ⟨⟨hlib, .null, rfl, Or.inl rfl⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu_chk, rfl, hlib_chk, strm', hargs', hchk_disj⟩
    injection hargs' with hp'; subst hp'
    have hrv1 : rv_chk = .int .i32 1 := by
      rcases hchk_disj with ⟨_, hr⟩ | ⟨⟨_, hbad⟩, _⟩
      · exact hr
      · simp [InflateStateReset2Ready, readField?] at hbad
    subst hrv1
    exact ⟨fun _ => ⟨⟨by decide, by decide⟩, rfl, hlib_chk, .null, wb, BitVec.ofInt 32 (-2),
      rfl, rfl, Or.inl ⟨rfl, by decide, hmu_chk⟩⟩, fun hc => False.elim (hc (by decide))⟩
  · -- Branch 2: live `InflateStateReset2Ready`
    have hne_sb_st : sb ≠ iw.stBid :=
      fun heq => hsb_not_own (heq ▸ by simp [InflateWitness.ownedList])
    have hok_s := zStreamLayoutOK_of_init h
    have hok_i := inflateStateLayoutOK_of_init h
    have hcomp_i := inflateStateSchemaComplete_of_init h
    rcases hiw with ⟨hst_hrw, hdisj_w, hs_st, hs_za, hs_zf, ⟨op0, hs_op, hop_ok⟩,
      hstrm, hmode0, hck0, ⟨wbits0, hwbits_f, hwin_match⟩, hsc0⟩
    have hiw : InflateStateReset2Ready prog.tags gEnv m (.ptr sb soff) iw :=
      ⟨hst_hrw, hdisj_w, hs_st, hs_za, hs_zf, ⟨op0, hs_op, hop_ok⟩,
       hstrm, hmode0, hck0, ⟨wbits0, hwbits_f, hwin_match⟩, hsc0⟩
    obtain ⟨hwbits_lt32, hwbits_rv⟩ := readVal_u32_of_readNatField?_schema hok_i rfl
      (by zlib_schema_field_tac) rfl hwbits_f
    let winVal0 : Val := match iw.win? with | none => .null | some w => .ptr w 0
    have hwin_f : readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "window" = some winVal0 := by
      cases hw : iw.win? with
      | none => simp only [winVal0, hw] at hwin_match ⊢; exact hwin_match
      | some w => simp only [winVal0, hw] at hwin_match ⊢; exact hwin_match.2.2.1
    have hwin_rv := readVal_of_readField?_schema hok_i rfl (by zlib_schema_field_tac) hwin_f
    have hrd_state := readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac) hs_st
    have hrd_zfree := readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac) hs_zf
    have hrd_op := readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac) hs_op
    have sh0 := SymHeap2.init (os := os) hne_sb_st
      (TypedCell.to_structAt_empty hok_s htc) (hiw.to_structAt_empty h)
    have sh := ((((sh0.withField1 (fld := "state") (by zlib_schema_field_tac) hrd_state).withField1
      (fld := "zfree") (by zlib_schema_field_tac) hrd_zfree).withField1
      (fld := "opaque") (by zlib_schema_field_tac) hrd_op).withField2
      (fld := "wbits") (by zlib_schema_field_tac) hwbits_rv).withField2
      (fld := "window") (by zlib_schema_field_tac) hwin_rv
    clear sh0
    -- 1. `if (inflateStateCheck(strm)) return Z_STREAM_ERROR;`
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_call_mk]
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflateStateCheck ?_
    dsimp only [CTy.unqual]; rw [hctr_chk]; dsimp only [CallSpec.toCallContract]
    refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
    vc_steps
    have hco_chk : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]
      exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
    rw [hco_chk]; dsimp only; rw [fchk.pre_eq]
    refine ⟨⟨hlib, .ptr sb soff, rfl, Or.inr ⟨iw, hiw⟩⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu_chk, hos_chk, hlib_chk, strm', hargs', hchk_disj⟩
    subst os_chk; injection hargs' with hp'; subst hp'
    have hrv0 : rv_chk = .int .i32 0 := by
      rcases hchk_disj with ⟨hbad, _⟩ | ⟨_, hr⟩
      · cases hbad
      · exact hr
    subst hrv0
    have sh := sh.step_roExt (MemUnchanged.roExt hmu_chk)
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    -- 2. `state = (struct inflate_state FAR *)strm->state;`
    symheap_read
    dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
      vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, beq_self_eq_true, ↓reduceIte,
      Sem.assignOpToBin?, vcBindVal]
    refine ⟨by decide, rfl, Or.inr ⟨iw.stBid, 0, rfl⟩, ?_⟩
    rintro _ rfl
    -- 3. `if (windowBits < 0) { ... } else { ... }` — join via `vcStmtListGen_if_join`!
    let mkRegs : BitVec IntKind.i32.bits → BitVec IntKind.i32.bits → List (String × Val × CTy) := fun wrBv wbBv =>
      [("state", .ptr iw.stBid 0, .ptr (.structTy "inflate_state")),
       ("wrap", .int .i32 wrBv, .int .i32),
       ("windowBits", .int .i32 wbBv, .int .i32),
       ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]
    refine vcStmtListGen_if_join
      (fun s' =>
        s'.stack = [] ∧ s'.mem = m_chk ∧ s'.os = os ∧
        ∃ (wrBv wbBv : BitVec IntKind.i32.bits), s'.regs = mkRegs wrBv wbBv ∧
          0 ≤ wbBv.toInt ∧
          ((wbBv.toInt = 0 ∨ (8 ≤ wbBv.toInt ∧ wbBv.toInt ≤ 15)) →
            0 ≤ wrBv.toInt ∧ wrBv.toInt ≤ 7 ∧ wrBv.toInt ≠ 4 ∧
            (wrBv.toInt = 0 → 8 ≤ wbBv.toInt) ∧ (0 ≤ wb.toInt → 1 ≤ wrBv.toInt))) ?_ ?_
    · -- Condition `windowBits < 0`
      vc_steps
      refine ⟨fun hlt_tr => ?_, fun hlt_fl => ?_⟩
      · -- `windowBits < 0`
        have hlt : wb.toInt < 0 := by
          by_cases hq : wb.toInt < 0
          · exact hq
          · rw [decide_eq_false hq] at hlt_tr; exact False.elim (hlt_tr rfl)
        have hm15_val : (BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 15).toInt)).toInt = -15 := by decide
        refine ⟨⟨by decide, by decide⟩, fun hm15_tr => ?_, fun hm15_fl => ?_⟩
        · -- `windowBits < -15` -> `return Z_STREAM_ERROR;`
          vc_steps
          exact ⟨⟨by decide, by decide⟩, rfl, hlib_chk, .ptr sb soff, wb, BitVec.ofInt 32 (-2),
            rfl, rfl, Or.inr ⟨sb, soff, iw, rfl, hiw,
              (StackPostPreserved.of_memBlocksUnchanged hmu_chk).mono (fun _ => False.elim),
              Or.inr ⟨by decide, hmu_chk⟩⟩⟩
        · -- `-15 ≤ wb.toInt < 0` -> `wrap = 0; windowBits = -windowBits;`
          have hge15 : -15 ≤ wb.toInt := by
            rw [hm15_val] at hm15_fl
            by_cases hq : wb.toInt < -15
            · rw [decide_eq_true hq] at hm15_fl; exact False.elim (hm15_fl (by decide))
            · omega
          vc_steps
          refine ⟨⟨_, rfl⟩, ?_⟩
          vc_steps
          try (rw [vcExprR_unary_mk]; vc_steps)
          refine ⟨⟨decide_eq_true (by change -2147483648 ≤ -wb.toInt; omega),
            decide_eq_true (by change -wb.toInt ≤ 2147483647; omega)⟩, ?_⟩
          try (refine ⟨⟨_, rfl⟩, ?_⟩; vc_steps)
          try dsimp only [SymState.exitBlock]
          refine ⟨rfl, rfl, rfl, 0, BitVec.ofInt IntKind.i32.bits (-wb.toInt), rfl, ?_, ?_⟩
          · rw [BitVec.toInt_ofInt,
              Int.bmod_eq_of_le (by change -2147483648 ≤ -wb.toInt; omega)
                (by change -wb.toInt < 2147483648; omega)]
            omega
          · intro hor
            rw [BitVec.toInt_ofInt,
              Int.bmod_eq_of_le (by change -2147483648 ≤ -wb.toInt; omega)
                (by change -wb.toInt < 2147483648; omega)] at hor ⊢
            have hz : (0 : BitVec IntKind.i32.bits).toInt = 0 := by decide
            rw [hz]
            exact ⟨by omega, by omega, by omega, fun _ => by omega, fun hge0 => by omega⟩
      · -- `else`: `wb.toInt ≥ 0`
        have hge0 : 0 ≤ wb.toInt := by
          by_cases hq : wb.toInt < 0
          · rw [decide_eq_true hq] at hlt_fl; exact False.elim (hlt_fl (by decide))
          · omega
        have hlt31 : wb.toInt < 2 ^ 31 := by simpa [IntKind.bits] using BitVec.toInt_lt (x := wb)
        have hshr_eq : (wb.sshiftRight 4).toInt = wb.toInt / 16 := by
          rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl
        vc_steps
        have h4_val : (BitVec.ofInt IntKind.i32.bits 4).toInt.toNat = 4 := by decide
        have h5_val : (BitVec.ofInt IntKind.i32.bits 5).toInt = 5 := by decide
        refine ⟨⟨by decide, by decide⟩,
          ⟨decide_eq_true (by rw [h4_val, h5_val, hshr_eq]; change -2147483648 ≤ wb.toInt / 16 + 5; omega),
           decide_eq_true (by rw [h4_val, h5_val, hshr_eq]; change wb.toInt / 16 + 5 ≤ 2147483647; omega)⟩,
          ⟨_, rfl⟩, ?_⟩
        vc_steps
        have h48_val : (BitVec.ofInt IntKind.i32.bits 48).toInt = 48 := by decide
        refine ⟨fun h48_tr => ?_, fun h48_fl => ?_⟩
        · -- `0 ≤ wb.toInt < 48`: `windowBits &= 15;`
          have hlt48 : wb.toInt < 48 := by
            rw [h48_val] at h48_tr
            by_cases hq : wb.toInt < 48
            · exact hq
            · rw [decide_eq_false hq] at h48_tr; exact False.elim (h48_tr rfl)
          vc_steps
          try (refine ⟨⟨_, rfl⟩, ?_⟩; vc_steps)
          try dsimp only [SymState.exitBlock]
          let wrBv : BitVec IntKind.i32.bits :=
            wb.sshiftRight (BitVec.ofInt IntKind.i32.bits 4).toInt.toNat + BitVec.ofInt IntKind.i32.bits 5
          let wbBv : BitVec IntKind.i32.bits := wb &&& BitVec.ofInt IntKind.i32.bits 15
          have hwr_v : wrBv.toInt = wb.toInt / 16 + 5 := by
            dsimp only [wrBv]
            rw [h4_val, BitVec.toInt_add, hshr_eq, h5_val,
              Int.bmod_eq_of_le (by change -2147483648 ≤ wb.toInt / 16 + 5; omega)
                (by change wb.toInt / 16 + 5 < 2147483648; omega)]
          have hwb_nn : 0 ≤ wbBv.toInt := by
            have aux : ∀ x : BitVec 32, 0 ≤ (x &&& 15#32).toInt := fun x => by
              have hle : (x &&& 15#32).toNat ≤ 15 := by
                rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
              rw [BitVec.toInt_eq_toNat_cond]; omega
            exact aux wb
          refine ⟨rfl, rfl, rfl, wrBv, wbBv, rfl, hwb_nn, fun _ => ?_⟩
          rw [hwr_v]; exact ⟨by omega, by omega, by omega, fun _ => by omega, fun _ => by omega⟩
        · -- `wb.toInt ≥ 48`: no mask, `wb.toInt ≥ 48`
          have hge48 : 48 ≤ wb.toInt := by
            rw [h48_val] at h48_fl
            by_cases hq : wb.toInt < 48
            · rw [decide_eq_true hq] at h48_fl; exact False.elim (h48_fl (by decide))
            · omega
          try dsimp only [SymState.exitBlock]
          exact ⟨rfl, rfl, rfl,
            wb.sshiftRight (BitVec.ofInt IntKind.i32.bits 4).toInt.toNat + BitVec.ofInt IntKind.i32.bits 5,
            wb, rfl, by omega, fun hor => by omega⟩
    · -- Continuation after `if (windowBits < 0) ... else ...` — proved ONCE!
      rintro ⟨regs', stk', m_j, os'⟩ ⟨hstk, hm_j, hos', wrBv, wbBv, hregs, hwb_nn, hwr_ok⟩
      dsimp only at hstk hm_j hos' hregs
      rw [hstk, hm_j, hos', hregs]
      clear_goal_tag
      -- 4. `if (windowBits && (windowBits < 8 || windowBits > 15)) return Z_STREAM_ERROR;`
      by_cases hvalid : wbBv.toInt = 0 ∨ (8 ≤ wbBv.toInt ∧ wbBv.toInt ≤ 15)
      · -- Valid `windowBits`: `if` condition is false, join into continuation!
        obtain ⟨hwr_lo, hwr_hi, hwr_ne4, hwr0_imp, hwr_pos⟩ := hwr_ok hvalid
        refine vcStmtListGen_if_join
          (fun s' => s' = { regs := mkRegs wrBv wbBv, stack := [], mem := m_chk, os := os }) ?_ ?_
        · dsimp only [mkRegs]
          rcases hvalid with hwb0 | ⟨hwb_lo, hwb_hi⟩
          · have hwb_z : wbBv = 0 := BitVec.eq_of_toInt_eq (by simpa using hwb0)
            refine vcExprR_logAnd_false ?_
            vc_steps
            exact ⟨wbBv ≠ 0, rfl, fun hnz => hnz hwb_z, fun hc => False.elim (hc rfl)⟩
          · refine vcExprR_logAnd_true ?_ ?_
            · vc_steps
              exact ⟨wbBv ≠ 0, rfl, fun hz => by rw [hz] at hwb_lo; simp at hwb_lo⟩
            · vc_steps
              rw [show (BitVec.ofInt IntKind.i32.bits 8).toInt = 8 from by decide,
                  show (BitVec.ofInt IntKind.i32.bits 15).toInt = 15 from by decide,
                  decide_eq_false (p := wbBv.toInt < 8) (by omega),
                  decide_eq_false (p := wbBv.toInt > 15) (by change ¬ (15 < wbBv.toInt); omega)]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨fun hc => False.elim (hc rfl),
                fun _ => ⟨fun hc => False.elim (hc rfl),
                  fun _ => ⟨fun hc => False.elim (hc rfl), fun _ hc => False.elim (hc rfl)⟩⟩⟩
        · rintro s' rfl
          clear_goal_tag
          -- 5. `if (state->window != Z_NULL && state->wbits != (unsigned)windowBits)`
          let wbNat : Nat := wbBv.toInt.toNat
          have hwbNat_eq : (wbNat : Int) = wbBv.toInt := by omega
          have hwbNat_lt32 : wbNat < 2 ^ 32 := by omega
          let wbUBv : BVU32 := BitVec.ofNat IntKind.u32.bits wbNat
          have hwbUBv_eq : BitVec.ofInt 32 wbBv.toInt = wbUBv := by
            rw [← hwbNat_eq, BitVec.ofInt_natCast]; rfl
          let winVal1 : Val := if wbits0 ≠ wbNat then .null else winVal0
          let freed1 : BlockId → Prop := fun x => wbits0 ≠ wbNat ∧ iw.win? = some x
          let vals1_init : FieldVals :=
            ((FieldVals.empty.set "state" (.ptr iw.stBid 0)).set "zfree" (.fnPtr "zcfree")).set "opaque" op0
          let vals2_join : FieldVals :=
            (FieldVals.empty.set "wbits" (.int .u32 (BitVec.ofNat IntKind.u32.bits wbits0))).set "window" winVal1
          refine vcStmtListGen_if_join
            (fun s' =>
              s'.regs = mkRegs wrBv wbBv ∧ s'.stack = [] ∧ s'.os = os ∧
              SymHeap2 prog.tags m os s'.mem os
                sb soff zStreamSchema vals1_init []
                iw.stBid 0 inflateStateSchema vals2_join ["window"]
                freed1) ?_ ?_
          · clear_goal_tag
            dsimp only [mkRegs]
            cases hwin_opt : iw.win? with
            | none =>
              clear_goal_tag
              have hwin0_null : winVal0 = .null := by simp [winVal0, hwin_opt]
              refine vcExprR_logAnd_false ?_
              clear_goal_tag
              rw [vcExprR_binary_mk]; symheap_arrow_read_scalar; rw [hwin0_null]; vc_steps
              refine ⟨(0 : BV32) ≠ 0, rfl, fun hc => hc rfl,
                fun hc => False.elim (hc rfl), fun _ => ?_⟩
              exact ((sh.congr_vals (fun _ _ _ hv => hv) (vals2' := vals2_join) (by
                intro f v _ hv
                simp only [vals2_join, winVal1, hwin0_null, ite_self, FieldVals.set] at hv ⊢
                by_cases h1 : f.name = "window"
                · simp [h1] at hv ⊢; exact hv
                · by_cases h2 : f.name = "wbits"
                  · simp [h2] at hv ⊢; exact hv
                  · simp [h1, h2, FieldVals.empty] at hv)).widen_written
                (w1' := []) (w2' := ["window"]) (fun _ hk => hk) (by intro k hk; cases hk)).widen_freed
                (fun x => ⟨False.elim, fun ⟨_, hbad⟩ => by simp [hwin_opt] at hbad⟩)
            | some winb =>
              clear_goal_tag
              have hwin0_ptr : winVal0 = .ptr winb 0 := by simp [winVal0, hwin_opt]
              have hwin_m := hwin_match
              simp only [hwin_opt] at hwin_m
              rcases hwin_m with ⟨_, _, _, wblk, hm_wb, hwk_wb, _⟩
              have hne_sb_wb : sb ≠ winb :=
                fun heq => hsb_not_own (heq ▸ by simp [InflateWitness.ownedList, hwin_opt])
              have hne_st_wb : iw.stBid ≠ winb := (hdisj_w winb hwin_opt).symm
              have hwb_cur : m_chk.blocks winb = some wblk := by
                have hnt : ¬ TouchesBlock
                    [(sb, soff.toInt.toNat, soff.toInt.toNat + 112), (iw.stBid, 0, 8328)] winb := by
                  rintro ⟨r, hr, hrb⟩
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl
                  · exact hne_sb_wb hrb
                  · exact hne_st_wb hrb
                exact (sh.eff.2.2.1 winb (by simp [hm_wb]) hnt id id).trans hm_wb
              refine vcExprR_logAnd_true ?_ ?_
              · clear_goal_tag
                rw [vcExprR_binary_mk]; symheap_read; rw [hwin0_ptr]; vc_steps
                exact ⟨(1 : BV32) ≠ 0, rfl, by decide⟩
              · clear_goal_tag
                rw [vcExprR_binary_mk]; symheap_read; vc_steps
                have hcmp :
                    decide ((((BitVec.ofNat IntKind.u32.bits wbits0).toNat : Int) !=
                      ((BitVec.ofInt IntKind.u32.bits wbBv.toInt).toNat : Int)) = true) =
                    decide (wbits0 ≠ wbNat) := by
                  have hw0_n : (BitVec.ofNat IntKind.u32.bits wbits0).toNat = wbits0 := by
                    change (BitVec.ofNat 32 wbits0).toNat = wbits0
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwbits_lt32]
                  have hwb_n : (BitVec.ofInt IntKind.u32.bits wbBv.toInt).toNat = wbNat := by
                    change (BitVec.ofInt 32 wbBv.toInt).toNat = wbNat
                    rw [hwbUBv_eq]
                    simp only [wbUBv, IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwbNat_lt32]
                  simp only [hw0_n, hwb_n]
                  by_cases hq : wbits0 = wbNat
                  · simp [hq]
                  · simp [hq]; omega
                rw [hcmp]
                refine ⟨fun htr => ?_, fun hfl => ?_⟩
                · clear_goal_tag
                  have hwne : wbits0 ≠ wbNat := by
                    by_cases hq : wbits0 = wbNat
                    · rw [decide_eq_false (fun hne => hne hq)] at htr; exact False.elim (htr rfl)
                    · exact hq
                  dsimp only [kJoinOf]
                  refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
                  clear_goal_tag
                  vc_step
                  clear_goal_tag
                  rw [vcExprR_arrow_paren]; symheap_read
                  dsimp only [CTy.decay, CTy.unqual]
                  change match (inflateReset2Specs h userExt).toContracts "zcfree" with
                    | none => False | some spec => _
                  rw [hctr_zcf]; dsimp only [CallSpec.toCallContract]
                  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
                  unfold vcCallArgs; clear_goal_tag; rw [vcExprR_arrow_paren]; symheap_read
                  unfold vcCallArgs; vc_step; clear_goal_tag; symheap_read; rw [hwin0_ptr]; vc_steps
                  have hco_zcf : Sem.coerceCallArgs m_chk fzcf.paramTys fzcf.variadic
                      [(op0, .ptr .void), (.ptr winb 0, .typedef "voidpf" (.ptr .void))] =
                      some [op0, .ptr winb 0] := by
                    have hp_zcf : fzcf.paramTys = [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] := rfl
                    have hv_zcf : fzcf.variadic = false := rfl
                    rw [hp_zcf, hv_zcf]
                    rcases hop_ok with rfl | ⟨ob, ooff, rfl⟩ <;>
                      simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
                  rw [hco_zcf]; dsimp only
                  refine ⟨⟨op0, .ptr winb 0, rfl, hop_ok, Or.inr ⟨winb, wblk, rfl, hwb_cur, hwk_wb⟩⟩, ?_⟩
                  intro rv_zcf m_zcf os_zcf hpo_zcf
                  rcases hpo_zcf with ⟨rfl, ⟨_, hzc_post⟩⟩
                  rcases hzc_post with ⟨hbad, _⟩ | ⟨wb', _, hpeq, _, _, hnext_zcf, hnone_zcf, hoth_zcf⟩
                  · cases hbad
                  injection hpeq with hwb_eq _; subst hwb_eq
                  have sh := (sh.step_freeHeap hne_sb_wb hne_st_wb hm_wb hwk_wb hwb_cur
                    hnext_zcf hnone_zcf hoth_zcf).widen_freed (freed2 := freed1)
                    (by intro x; simp only [freed1, hwne, hwin_opt, Option.some.injEq, ne_eq, not_false_eq_true, true_and, false_or]; exact eq_comm)
                  clear_goal_tag
                  vc_step; symheap_write; vc_step
                  symheap_write_null2 sh , "window" , ⟨"window", 88, .ptr (.int .u8), 8, 8⟩
                  vc_step
                  try dsimp only [SymState.exitBlock]
                  exact (sh.congr_vals (fun _ _ _ hv => hv) (vals2' := vals2_join) (by
                    intro f v _ hv
                    simp only [vals2_join, winVal1, hwne, ne_eq, not_false_eq_true, ↓reduceIte, FieldVals.set] at hv ⊢
                    by_cases h1 : f.name = "window"
                    · simp [h1] at hv ⊢; exact hv
                    · by_cases h2 : f.name = "wbits"
                      · simp [h2] at hv ⊢; exact hv
                      · simp [h1, h2, FieldVals.empty] at hv)).widen_written
                    (w1' := []) (w2' := ["window"]) (fun _ hk => hk) (fun _ hk => hk)
                · have hweq : wbits0 = wbNat := by
                    by_cases hq : wbits0 = wbNat
                    · exact hq
                    · rw [decide_eq_true hq] at hfl; exact False.elim (hfl (by decide))
                  have hnwne : ¬ wbits0 ≠ wbNat := fun hne => hne hweq
                  refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
                  exact ((sh.congr_vals (fun _ _ _ hv => hv) (vals2' := vals2_join) (by
                    intro f v _ hv
                    simp only [vals2_join, winVal1, hweq, ne_eq, not_true_eq_false, ↓reduceIte, FieldVals.set] at hv ⊢
                    by_cases h1 : f.name = "window"
                    · simp [h1] at hv ⊢; exact hv
                    · by_cases h2 : f.name = "wbits"
                      · simp [h2] at hv ⊢; exact hv
                      · simp [h1, h2, FieldVals.empty] at hv)).widen_written
                    (w1' := []) (w2' := ["window"])
                    (fun _ hk => hk) (by intro k hk; cases hk)).widen_freed
                    (fun x => ⟨False.elim, fun ⟨hbad, _⟩ => hnwne hbad⟩)
          · -- Continuation after `if (state->window != Z_NULL && ...)` — proved ONCE!
            rintro ⟨regs', stk', m_cur, os'⟩ ⟨hregs', hstk', hos', sh⟩
            dsimp only at hregs' hstk' hos' sh
            rw [hregs', hstk', hos']
            dsimp only [mkRegs]
            clear_goal_tag
            -- `state->reqwrap = state->wrap = wrap;`
            vc_step; clear_goal_tag; symheap_arrow_lhs_discard; symheap_write; vc_steps; symheap_write
            refine SymHeap2.vc_assign_eq2_by_mem sh
              (StructSchema.field?_mem (by zlib_schema_field_tac :
                inflateStateSchema.field? "reqwrap" = some ⟨"reqwrap", 20, .int .i32, 4, 4⟩)).1
              rfl rfl (by decide)
              (by rintro p hp; simp at hp; subst hp; right; simp)
              rfl
              ⟨_, rfl⟩ ?_
            dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
            intro m_cur sh
            clear_goal_tag
            -- `state->reqbits = state->wbits = (unsigned)windowBits;`
            vc_step; clear_goal_tag; symheap_arrow_lhs_discard; symheap_write; vc_steps
            refine SymHeap2.vc_assign_eq2_by_mem sh
              (StructSchema.field?_mem (by zlib_schema_field_tac :
                inflateStateSchema.field? "wbits" = some ⟨"wbits", 68, .int .u32, 4, 4⟩)).1
              rfl rfl (by decide)
              (fun _ hp => by cases hp)
              rfl
              ⟨_, rfl⟩ ?_
            dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
            intro m_cur sh
            refine SymHeap2.vc_assign_eq2_by_mem sh
              (StructSchema.field?_mem (by zlib_schema_field_tac :
                inflateStateSchema.field? "reqbits" = some ⟨"reqbits", 64, .int .u32, 4, 4⟩)).1
              rfl rfl (by decide)
              (by rintro p hp; simp at hp; subst hp; right; simp)
              rfl
              ⟨_, rfl⟩ ?_
            dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
            intro m_cur sh
            let iw1 : InflateWitness :=
              { stBid := iw.stBid, win? := if wbits0 ≠ wbNat then none else iw.win? }
            have hiw1_st : iw1.stBid = iw.stBid := rfl
            have hiw1_sub : ∀ b ∈ iw1.ownedList, b ∈ iw.ownedList := by
              intro b hb
              dsimp only [iw1, InflateWitness.ownedList] at hb ⊢
              by_cases hq : wbits0 ≠ wbNat
              · simp [hq] at hb; simp [hb]
              · simp [hq] at hb ⊢; exact hb
            have hfr1_own : ∀ b, freed1 b → b ∈ iw.ownedList := by
              rintro b ⟨_, hwb⟩; simp [InflateWitness.ownedList, hwb]
            have hoth_st1 : ∀ fld, fld ∉ (["reqbits", "wbits", "reqwrap", "wrap", "window"] : List String) →
                readField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" fld =
                  readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld :=
              fun fld hn => sh.readField?_unchanged2 hcomp_i rfl hn
            have hoth_nat1 : ∀ fld, fld ∉ (["reqbits", "wbits", "reqwrap", "wrap", "window"] : List String) →
                readNatField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" fld =
                  readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld := by
              intro fld hn; unfold readNatField?; rw [hoth_st1 fld hn]
            have hs1_unch1 : ∀ fld (fd : FieldDesc), zStreamSchema.field? fld = some fd →
                readField? prog.tags m_cur (.ptr sb soff) "z_stream_s" fld =
                  readField? prog.tags m (.ptr sb soff) "z_stream_s" fld :=
              fun fld fd hf => sh.readField?_unchanged1_of_field rfl hf (by simp)
            have hst_blk1 : HeapRwBlock m_cur iw.stBid 8328 8 := by
              rcases hst_hrw with ⟨blk2, hb2, hk2, hp2, hsz2, hal2⟩
              obtain ⟨blk2', hb2', hmeta, _⟩ := sh.eff.2.2.2.1 iw.stBid blk2 hb2
                (Or.inl ⟨(iw.stBid, 0, 8328), .tail _ (.head _), rfl⟩) sh.notFreed2
              exact ⟨blk2', hb2', hmeta.2.2.2.1.trans hk2, hmeta.2.2.1.trans hp2,
                hmeta.1 ▸ hsz2, hmeta.2.1 ▸ hal2⟩
            have aux_i32 : ∀ x : BitVec 32, (BitVec.ofInt 32 x.toInt).toInt = x.toInt :=
              fun x => by rw [BitVec.ofInt_toInt]
            have hwr_cur : readIntField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "wrap" = some wrBv.toInt :=
              sh.s2.readIntField?_i32 (bv := BitVec.ofInt 32 wrBv.toInt) (hz := aux_i32 wrBv)
            have hreqw_cur : readIntField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "reqwrap" = some wrBv.toInt :=
              sh.s2.readIntField?_i32 (bv := BitVec.ofInt 32 (BitVec.ofInt 32 wrBv.toInt).toInt)
                (hz := (aux_i32 (BitVec.ofInt 32 wrBv.toInt)).trans (aux_i32 wrBv))
            have hwbits_cur : readNatField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "wbits" = some wbNat :=
              sh.s2.readNatField?_u32 (bv := BitVec.ofInt 32 ((BitVec.ofInt 32 wbBv.toInt).toNat : Int))
                (hn := by
                  rw [hwbUBv_eq]
                  simp only [wbUBv, IntKind.bits, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
                  rw [Nat.mod_eq_of_lt hwbNat_lt32, Nat.mod_eq_of_lt hwbNat_lt32])
            have hreqb_cur : readNatField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "reqbits" = some wbNat :=
              sh.s2.readNatField?_u32
                (bv := BitVec.ofInt 32 ((BitVec.ofInt 32 ((BitVec.ofInt 32 wbBv.toInt).toNat : Int)).toNat : Int))
                (hn := by
                  rw [hwbUBv_eq]
                  simp only [wbUBv, IntKind.bits, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
                  rw [Nat.mod_eq_of_lt hwbNat_lt32, Nat.mod_eq_of_lt hwbNat_lt32, Nat.mod_eq_of_lt hwbNat_lt32])
            have hwbNat_ok : wbNat = 0 ∨ (8 ≤ wbNat ∧ wbNat ≤ 15) := by omega
            have hpre_rst : InflateStateResetReady prog.tags gEnv m_cur (.ptr sb soff) iw1 := by
              refine ⟨⟨hiw1_st ▸ hst_blk1,
                (fun w hw => by
                  dsimp only [iw1] at hw
                  by_cases hq : wbits0 ≠ wbNat
                  · simp [hq] at hw
                  · simp [hq] at hw; exact hdisj_w w hw),
                (hs1_unch1 "state" _ (by zlib_schema_field_tac)).trans hs_st,
                (hs1_unch1 "zalloc" _ (by zlib_schema_field_tac)).trans hs_za,
                (hs1_unch1 "zfree" _ (by zlib_schema_field_tac)).trans hs_zf,
                ⟨op0, (hs1_unch1 "opaque" _ (by zlib_schema_field_tac)).trans hs_op, hop_ok⟩,
                (hoth_st1 "strm" (by decide)).trans hstrm,
                by simpa [hiw1_st, hoth_nat1 "mode" (by decide)] using hmode0,
                by simpa [hiw1_st, hoth_nat1 "check" (by decide)] using hck0,
                ⟨wbNat, hwbits_cur, ?_⟩, ?_⟩,
                ⟨wrBv.toInt, hiw1_st ▸ hreqw_cur, hwr_lo, hwr_hi, hwr_ne4⟩,
                ⟨wbNat, wrBv.toInt, hiw1_st ▸ hreqb_cur, hiw1_st ▸ hreqw_cur, hwbNat_ok,
                  fun h0 => by have := hwr0_imp h0; omega⟩⟩
              · by_cases hq : wbits0 ≠ wbNat
                · dsimp only [iw1]; rw [ite_eq_left_of_eq_true _ _ (eq_true hq)]
                  have h := sh.s2.readField?_eq (fld := "window") (v := winVal1)
                  dsimp only [winVal1] at h; rw [ite_eq_left_of_eq_true _ _ (eq_true hq)] at h; exact h
                · have hweq : wbits0 = wbNat := Classical.not_not.mp hq
                  dsimp only [iw1]; rw [ite_eq_right_of_eq_false _ _ (eq_false hq)]
                  have hwin_cur : readField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "window" = some winVal0 := by
                    have h := sh.s2.readField?_eq (fld := "window") (v := winVal1)
                    dsimp only [winVal1] at h; rw [ite_eq_right_of_eq_false _ _ (eq_false hq)] at h; exact h
                  cases hw : iw.win? with
                  | none => exact by simpa [winVal0, hw] using hwin_cur
                  | some winb =>
                    rw [hw] at hwin_match
                    rcases hwin_match with ⟨b1, b2, _, wblk, hm_wb, hwk, hwp, hwsz, hwal⟩
                    have hne1 : winb ≠ sb := fun heq => hsb_not_own (heq ▸ by simp [InflateWitness.ownedList, hw])
                    have hne2 : winb ≠ iw.stBid := hdisj_w winb hw
                    have hnt : ¬ TouchesBlock
                        [(sb, soff.toInt.toNat, soff.toInt.toNat + 112), (iw.stBid, 0, 8328)] winb := by
                      rintro ⟨r, hr, hrb⟩
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                      rcases hr with rfl | rfl
                      · exact hne1 hrb.symm
                      · exact hne2 hrb.symm
                    have hwb_eq := sh.eff.2.2.1 winb (by simp [hm_wb]) hnt id (by simp [freed1, hq])
                    exact ⟨hweq ▸ b1, hweq ▸ b2, by simpa [winVal0, hw] using hwin_cur,
                      wblk, hwb_eq.trans hm_wb, hwk, hwp, hweq ▸ hwsz, hwal⟩
              · rw [hiw1_st]
                rcases hsc0 with ⟨le, off, ex, lb, db, nc, nl, nd, hv, was,
                  r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩
                exact ⟨le, off, ex, lb, db, nc, nl, nd, hv, was,
                  (hoth_nat1 "length" (by decide)).trans r1,
                  (hoth_nat1 "offset" (by decide)).trans r2,
                  (hoth_nat1 "extra" (by decide)).trans r3,
                  (hoth_nat1 "lenbits" (by decide)).trans r4,
                  (hoth_nat1 "distbits" (by decide)).trans r5,
                  (hoth_nat1 "ncode" (by decide)).trans r6,
                  (hoth_nat1 "nlen" (by decide)).trans r7,
                  (hoth_nat1 "ndist" (by decide)).trans r8,
                  (hoth_nat1 "have" (by decide)).trans r9,
                  (hoth_nat1 "was" (by decide)).trans r10⟩
            -- 6. `return inflateReset(strm);`
            rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_call_mk]
            refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflateReset ?_
            dsimp only [CTy.unqual]; rw [hctr_rst]; dsimp only [CallSpec.toCallContract]
            refine ⟨frst.sym_eq.symm, frst.retTy_eq.symm, by rw [frst.paramTys_eq], frst.variadic_eq.symm, ?_⟩
            vc_steps
            have hco_rst : Sem.coerceCallArgs m_cur frst.spec.paramTys frst.spec.variadic
                [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
              rw [frst.paramTys_eq, frst.variadic_eq]
              exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
            rw [hco_rst]; dsimp only; rw [frst.pre_eq]
            refine ⟨⟨sh.libGlobalsOk hlib, .ptr sb soff, sb, soff, iw1, rfl, rfl,
              sh.s1.toTypedCell, hpre_rst,
              fun hm => hsb_not_own (hiw1_sub sb hm),
              fun b hb => hfresh b (hiw1_sub b hb)⟩, ?_⟩
            intro rv_r m' os_r hpo_r
            rw [frst.post_eq] at hpo_r
            rcases hpo_r with ⟨rfl, hos_r, hlib', _, sb_r, so_r, iw_r, iw', freed2, hargs_r, hsp_r,
              hiw_r_pre, hsteq_r, hwd_r, hfr2_r, hiw', htc', htin', htout', hacc', hsacc_r, hsacc_nz_r, h5f',
              hmode', hbits', _, hwz', _, _, hhd', hmsg', _, _, _, _, heff_r⟩
            subst os_r; subst hsp_r; injection hargs_r with hp_r; injection hp_r with h1 h2; subst h1 h2
            have hiw_r_eq : iw_r = iw1 := hiw_r_pre.1.unique hpre_rst.1
            subst iw_r
            vc_steps
            let freedTot : BlockId → Prop := fun b => freed1 b ∨ freed2 b
            have hfr_tot_exact : ∀ b, freedTot b → iw.win? = some b ∧ iw'.win? = none := by
              rintro b (⟨hne, hwb⟩ | hf2)
              · refine ⟨hwb, ?_⟩
                have hiw1_none : iw1.win? = none := by simp [iw1, hne]
                rcases hwd_r with hw | ⟨hw, _⟩
                · exact hw.trans hiw1_none
                · exact hw
              · obtain ⟨hw1, hw'⟩ := hfr2_r b hf2
                refine ⟨?_, hw'⟩
                dsimp only [iw1] at hw1
                by_cases hq : wbits0 ≠ wbNat
                · simp [hq] at hw1
                · simp [hq] at hw1; exact hw1
            have hfr_tot_own : ∀ b, freedTot b → b ∈ iw.ownedList := fun b hf => by
              simp [InflateWitness.ownedList, (hfr_tot_exact b hf).1]
            have heff_r' : LocalEffect m_cur m' os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
                (fun b => b = iw.stBid) (fun _ => False) freed2 := by
              simpa [hiw1_st] using heff_r
            have heff_raw := (sh.eff_range1_block2).trans heff_r'
            have heff_tot : LocalEffect m m' os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
                (fun b => b = iw.stBid) (fun _ => False) freedTot := by
              rcases heff_raw with ⟨hn, hos, hp, hm, hfr, hal⟩
              refine ⟨hn, hos, ?_, ?_, ?_, ?_⟩
              · intro x hs hnt hnm hnf
                refine hp x hs (by rw [touchesBlock_append]; rintro (h | h) <;> exact hnt h)
                  (by rintro (h | h | ⟨_, hf⟩); exact hnm h; exact hnm h; exact hf)
                  (by rintro (h1 | ⟨h2, _⟩); exact hnf (Or.inl h1); exact hnf (Or.inr h2))
              · intro x blk hb htm hnf
                have htm' : TouchesBlock ([(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] ++
                    [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]) x ∨
                    (x = iw.stBid ∨ x = iw.stBid ∨ ((m.blocks x).isNone = true ∧ False)) :=
                  htm.imp (fun h => touchesBlock_append.mpr (Or.inl h)) Or.inl
                obtain ⟨blk', hb', hmeta, hbytes⟩ := hm x blk hb htm'
                  (by rintro (h1 | ⟨h2, _⟩); exact hnf (Or.inl h1); exact hnf (Or.inr h2))
                exact ⟨blk', hb', hmeta, fun hnm i hni => hbytes
                  (by rintro (h | h | ⟨_, hf⟩); exact hnm h; exact hnm h; exact hf)
                  i (by rw [inMutRanges_append]; rintro (h | h) <;> exact hni h)⟩
              · intro x hf
                rcases hf with hf1 | hf2
                · exact hfr x (Or.inl hf1)
                · have hwb := (hfr_tot_exact x (Or.inr hf2)).1
                  obtain ⟨wblk_x, hsome, _⟩ := hiw.owned_heap x (by simp [InflateWitness.ownedList, hwb])
                  exact hfr x (Or.inr ⟨hf2, by rw [hsome]; rfl⟩)
              · intro x blk hn0 hs3
                obtain ⟨hg, hlt, hdisj⟩ := hal x blk hn0 hs3
                refine ⟨hg, hlt, hdisj.imp id fun ⟨hfa, _⟩ => by rcases hfa with ⟨h, _⟩ | h <;> exact False.elim h⟩
            have hwd_tot : iw'.win? = iw.win? ∨ (iw'.win? = none ∧ ∀ w, iw.win? = some w → m'.blocks w = none) := by
              by_cases hq : wbits0 ≠ wbNat
              · right
                have hiw1_none : iw1.win? = none := by simp [iw1, hq]
                refine ⟨by rcases hwd_r with hw | ⟨hw, _⟩; exact hw.trans hiw1_none; exact hw,
                  fun w hw => (heff_tot.2.2.2.2.1 w (Or.inl ⟨hq, hw⟩)).choose_spec.2.2⟩
              · have hiw1_eq : iw1.win? = iw.win? := by simp [iw1, hq]
                rcases hwd_r with hw | ⟨hw, hnone⟩
                · exact Or.inl (hw.trans hiw1_eq)
                · exact Or.inr ⟨hw, fun w hwb => hnone w (hiw1_eq.trans hwb)⟩
            have hsacc_tot : StreamAccumulatorsInit prog.tags m (.ptr sb soff) →
                StreamAccumulatorsInit prog.tags m' (.ptr sb soff) := by
              intro hs0
              apply hsacc_r
              rcases hs0 with ⟨⟨ti, hti⟩, ⟨to_, hto⟩, ⟨ad, had⟩, ⟨dt, hdt⟩⟩
              refine ⟨⟨ti, ?_⟩, ⟨to_, ?_⟩, ⟨ad, ?_⟩, ⟨dt, ?_⟩⟩
              · unfold readNatField? at hti ⊢; rwa [hs1_unch1 "total_in" _ (by zlib_schema_field_tac)]
              · unfold readNatField? at hto ⊢; rwa [hs1_unch1 "total_out" _ (by zlib_schema_field_tac)]
              · unfold readNatField? at had ⊢; rwa [hs1_unch1 "adler" _ (by zlib_schema_field_tac)]
              · unfold readIntField? at hdt ⊢; rwa [hs1_unch1 "data_type" _ (by zlib_schema_field_tac)]
            have hsacc_pos : 0 ≤ wb.toInt → StreamAccumulatorsInit prog.tags m' (.ptr sb soff) := by
              intro hge0
              have hge1 := hwr_pos hge0
              exact hsacc_nz_r wrBv.toInt (hiw1_st ▸ hreqw_cur) (by omega)
            obtain ⟨stblk0, hstb0, hstk0, _⟩ := hst_hrw
            have h0_so : 0 ≤ soff.toInt := (StructAt.inBounds sh.s1).1
            exact ⟨rfl, hlib', .ptr sb soff, wb, 0, rfl, rfl, Or.inr ⟨sb, soff, iw, rfl, hiw,
              LocalEffect.to_stackPostPreserved_range1_heap2 heff_tot ⟨stblk0, hstb0, hstk0⟩,
              Or.inl ⟨by decide, iw', freedTot, hsteq_r.trans hiw1_st, hwd_tot, hfr_tot_exact,
                hiw', htc', htin', htout', hacc', hsacc_tot, hsacc_pos,
                (fun fld hm => (h5f' fld hm).trans (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                  rcases hm with rfl | rfl | rfl | rfl | rfl <;>
                    exact hs1_unch1 _ _ (by zlib_schema_field_tac))),
                hmode', hbits', hwz', hhd', hmsg',
                LocalEffect.to_preservesOutsideRange heff_tot hne_sb_st
                  (fun hf => hsb_not_own (hfr_tot_own sb hf))
                  (fun i hin => by
                    rcases hin with ⟨r, hr, hrb, hlo, hhi⟩
                    simp only [List.mem_singleton] at hr; subst hr; dsimp only at hlo hhi; omega),
                LocalEffect.to_framePreserved heff_tot
                  (fun b _ hna => ⟨by rintro ⟨r, hr, hrb⟩; simp only [List.mem_singleton] at hr; subst hr; exact hna (Or.inl hrb.symm),
                    fun h2 => hna (Or.inr (h2 ▸ by simp [InflateWitness.ownedList])),
                    fun hf => hna (Or.inr (hfr_tot_own b hf))⟩)
                  (fun _ _ _ => id),
                LocalEffect.to_noHeapLeak heff_tot (fun _ hf => False.elim hf),
                heff_tot⟩⟩⟩
      · -- Invalid `windowBits` (`wbBv.toInt ≠ 0 ∧ (wbBv.toInt < 8 ∨ wbBv.toInt > 15)`) -> returns `-2`!
        rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
        dsimp only [mkRegs]
        refine vcExprR_logAnd_true ?_ ?_
        · vc_steps
          exact ⟨wbBv ≠ 0, rfl, fun hz => hvalid (Or.inl (by rw [hz]; rfl))⟩
        · vc_steps
          rw [show (BitVec.ofInt IntKind.i32.bits 8).toInt = 8 from by decide,
              show (BitVec.ofInt IntKind.i32.bits 15).toInt = 15 from by decide]
          have hret_err :
              (decide (IntKind.i32.minVal ≤ -(BitVec.ofInt IntKind.i32.bits 2).toInt) = true ∧
               decide (-(BitVec.ofInt IntKind.i32.bits 2).toInt ≤ IntKind.i32.maxVal) = true) ∧
              InflateReset2CorePost prog gEnv m0 os0 m os [Val.ptr sb soff, Val.int IntKind.i32 wb]
                (Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 2).toInt)))
                m_chk os :=
            ⟨⟨by decide, by decide⟩, rfl, hlib_chk, .ptr sb soff, wb, BitVec.ofInt 32 (-2),
              rfl, rfl, Or.inr ⟨sb, soff, iw, rfl, hiw,
                (StackPostPreserved.of_memBlocksUnchanged hmu_chk).mono (fun _ => False.elim),
                Or.inr ⟨by decide, hmu_chk⟩⟩⟩
          by_cases hlt8 : wbBv.toInt < 8
          · rw [decide_eq_true hlt8]
            simp only [↓reduceIte]
            exact ⟨fun _ => ⟨fun _ => ⟨fun _ => hret_err,
              fun hc => False.elim (hc (by decide))⟩,
              fun hc => False.elim (hc (by decide))⟩,
              fun hc => False.elim (hc (by decide))⟩
          · have hgt15 : wbBv.toInt > 15 := by change 15 < wbBv.toInt; omega
            rw [decide_eq_false hlt8, decide_eq_true hgt15]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨fun hc => False.elim (hc rfl),
              fun _ => ⟨fun _ => ⟨fun _ => ⟨fun _ => hret_err,
                fun hc => False.elim (hc (by decide))⟩,
                fun hc => False.elim (hc (by decide))⟩,
                fun hc => False.elim (hc (by decide))⟩⟩

private theorem inflateReset2Ann_erase :
    inflateReset2Ann.erase = inflateTU_fn_inflateReset2.body :=
  erase_annotateCStmt {} inflateTU_fn_inflateReset2.body

noncomputable def inflateReset2CoreSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateReset2
      (InflateReset2CorePre prog gEnv m0 os0) (InflateReset2CorePost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (inflateReset2Specs h userExt)
    inflateTU_fn_inflateReset2 inflateReset2Ann
    (InflateReset2CorePre prog gEnv m0 os0) (InflateReset2CorePost prog gEnv m0 os0)
    h.prog_fns_inflateReset2 inflateReset2Ann_erase
    (fun p hp => by simp [inflateTU_fn_inflateReset2] at hp; rcases hp with rfl | rfl <;> rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, strm0, wb0, rfl, hpre_or⟩ ⟨hos, _, strm1, wb1, r, hargs1, _, hpost_or⟩
      injection hargs1 with hp1 hrest; injection hrest with hp2; subst hp1; cases hp2; subst hos
      rcases hpost_or with ⟨rfl, _, hmu⟩ | ⟨sb, so, iw, rfl, hiw_m, _, hres_or⟩
      · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False),
          LocalEffect.of_roExt (MemUnchanged.roExt hmu),
          fun x _ => ⟨touchesBlock_nil x, id⟩⟩
      · rcases hres_or with ⟨_, iw', freed, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heff⟩ | ⟨_, hmu⟩
        · rcases hpre_or with hbad | ⟨sb0, so0, iw0, hpt, ⟨_, _, sblk0, hpt2, hsb0, _⟩, hiw0, _⟩
          · cases hbad
          injection hpt with h1 h2; subst h1 h2; cases hpt2
          have hst_m := hiw_m.2.2.1
          rw [readField?_congr_block prog.tags (hslot.agree sb (hslot.not_mem_of_some hsb0)), hiw0.2.2.1] at hst_m
          injection hst_m with hp2; injection hp2 with hbid_eq _
          obtain ⟨stblk0, hstb0, _⟩ := hiw0.1
          refine ⟨_, _, _, _, heff, fun x hx => ⟨?_, ?_⟩⟩
          · rintro ⟨r, hr, hrx⟩; simp at hr; subst hr; rw [← hrx] at hx; exact hslot.not_mem_of_some hsb0 hx
          · intro heq; rw [heq, ← hbid_eq] at hx; exact hslot.not_mem_of_some hstb0 hx
        · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False),
            LocalEffect.of_roExt (MemUnchanged.roExt hmu),
            fun x _ => ⟨touchesBlock_nil x, id⟩⟩)
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks ⟨hos, hlib, strmPtr, wb, r, hargs, hret, hdisj⟩
      refine ⟨hos, LibGlobalsOk.congr_blocks hblks hlib, strmPtr, wb, r, hargs, hret, hdisj.imp
        (fun ⟨h1, h2, hmu⟩ => ⟨h1, h2, ⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩⟩)
        (fun ⟨sb, so, iw, hsp, hiw, hsp_st, hres⟩ => by
          subst hsp
          refine ⟨sb, so, iw, rfl, hiw, StackPostPreserved.congr_blocks_right hle hblks hsp_st, hres.imp
            (fun ⟨hr0, iw', freed, hsteq, hwd, hfr, hiw', htc', htin', htout', hacc', hsacc', hsacc_pos',
              h5f', hmode', hbits', hwz', hhd', hmsg', hpor', hfp', hnhl', heff⟩ =>
              ⟨hr0, iw', freed, hsteq,
                hwd.imp id (fun ⟨hn, hw⟩ => ⟨hn, fun w hwb => (hblks w).trans (hw w hwb)⟩),
                hfr, InflateStateInv.congr_all_blocks hblks hiw',
                typedCell_congr_blocks hblks htc',
                (readNatField?_congr_block prog.tags (hblks sb)).trans htin',
                (readNatField?_congr_block prog.tags (hblks sb)).trans htout',
                fun wrap hwr => InflateAccumulatorsInit.congr_block (hblks sb)
                  (hacc' wrap ((readIntField?_congr_block prog.tags (hblks iw'.stBid)).symm.trans hwr)),
                fun hs0 => StreamAccumulatorsInit.congr_block (hblks sb) (hsacc' hs0),
                fun hge0 => StreamAccumulatorsInit.congr_block (hblks sb) (hsacc_pos' hge0),
                fun fld hm => (readField?_congr_block prog.tags (hblks sb)).trans (h5f' fld hm),
                (readNatField?_congr_block prog.tags (hblks iw'.stBid)).trans hmode',
                (readNatField?_congr_block prog.tags (hblks iw'.stBid)).trans hbits',
                (readNatField?_congr_block prog.tags (hblks iw'.stBid)).trans hwz',
                (readField?_congr_block prog.tags (hblks iw'.stBid)).trans hhd',
                (readField?_congr_block prog.tags (hblks sb)).trans hmsg',
                PreservesOutsideRange.congr_blocks_right hblks hpor',
                FramePreserved.congr_blocks_right hblks hfp',
                NoHeapLeak.congr_blocks_right hblks hnhl',
                heff.post_ext hle hblks⟩)
            (fun ⟨hrm2, hmu⟩ => ⟨hrm2, ⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩⟩)⟩)⟩)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, strmPtr, wb, rfl, hor⟩
      refine ⟨hslot.libGlobalsOk hlib, strmPtr, wb, rfl, hor.imp id fun ⟨sb, so, iw, hsp, htc, hiw, hnot, hfr⟩ => by
        subst hsp
        rcases htc with ⟨_, _, sblk0, hpt, hsb0, hp0, hin0, hal0⟩
        cases hpt
        have hnot_sb := hslot.not_mem_of_some hsb0
        exact ⟨sb, so, iw, rfl,
          ⟨sb, so, sblk0, rfl, hslot.blocks_eq_of_some hsb0, hp0, hin0, hal0⟩,
          hiw.congr_blocks (hslot.agree sb hnot_sb)
            (fun b hb => hslot.agree b (hslot.not_mem_of_some (hiw.owned_heap b hb).choose_spec.1)),
          hnot, hfr⟩⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot hstk
        ⟨hlib_c, strm0, wb0, rfl, hpre_or⟩ ⟨rfl, hlib_a, strm1, wb1, r, hargs1, hret, hpost_or⟩
      injection hargs1 with hp1 hrest; injection hrest with hp2; subst hp1; cases hp2
      refine ⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, strm0, wb0, r, rfl, hret, ?_⟩
      rcases hpost_or with ⟨rfl, hrm2, hmu⟩ | ⟨sb, so, iw, rfl, hiw_m, hsp_st, hres_or⟩
      · exact Or.inl ⟨rfl, hrm2, hslot.drop_memBlocksUnchanged hmu⟩
      · rcases hpre_or with hbad | ⟨sb0, so0, iw0, hpt, ⟨_, _, sblk0, hpt2, hsb0, _⟩, hiw0, _⟩
        · cases hbad
        injection hpt with h1 h2; subst h1 h2; cases hpt2
        have hnot_sb := hslot.not_mem_of_some hsb0
        have hiw0_m : InflateStateReset2Ready prog.tags gEnv m (.ptr sb so) iw0 :=
          hiw0.congr_blocks (hslot.agree sb hnot_sb)
            (fun b hb => hslot.agree b (hslot.not_mem_of_some (hiw0.owned_heap b hb).choose_spec.1))
        have hiw_eq : iw = iw0 := hiw_m.unique hiw0_m
        subst iw
        obtain ⟨stblk0, hstb0, hstk0, _⟩ := hiw0.1
        rcases hres_or with
          ⟨hr0, iw', freed, hsteq, hwd, hfr, hiw'_a, htc_a, htin, htout, hacc, hsacc, hsacc_pos,
            h5f, hmode, hbits, hwz, hhd, hmsg, hpor, _, hnhl, heff⟩ | ⟨hrm2, hmu⟩
        · have hnot_st : iw'.stBid ∉ bs := hsteq ▸ hslot.not_mem_of_some hstb0
          have hdsb := dropBlks_blocks_not_mem m_after bs hnot_sb
          have hdst := dropBlks_blocks_not_mem m_after bs hnot_st
          have hfr_own : ∀ b, freed b → b ∈ iw0.ownedList := fun b hf => by
            simp [InflateWitness.ownedList, (hfr b hf).1]
          have heff_d := heff.post_drop hslot (fun b hb hf =>
            hslot.not_mem_of_some (hiw0.owned_heap b (hfr_own b hf)).choose_spec.1 hb)
          have hwd_d : iw'.win? = iw0.win? ∨ (iw'.win? = none ∧ ∀ w, iw0.win? = some w → (dropBlks m_after bs).blocks w = none) :=
            hwd.imp id fun ⟨hn, hw⟩ => ⟨hn, fun w hwb => by
              have hnw : w ∉ bs := hslot.not_mem_of_some (hiw0.owned_heap w (by simp [InflateWitness.ownedList, hwb])).choose_spec.1
              exact (dropBlks_blocks_not_mem m_after bs hnw).trans (hw w hwb)⟩
          have htc_d : TypedCell prog.tags (dropBlks m_after bs) (.ptr sb so) (.structTy "z_stream_s") := by
            rcases htc_a with ⟨_, _, sblk_a, hpt_a, hsb_a, hp_a, hin_a, hal_a⟩
            cases hpt_a
            exact ⟨sb, so, sblk_a, rfl, hdsb.trans hsb_a, hp_a, hin_a, hal_a⟩
          exact Or.inr ⟨sb, so, iw0, rfl, hiw0,
            LocalEffect.to_stackPostPreserved_range1_heap2 heff_d ⟨stblk0, hstb0, hstk0⟩,
            Or.inl ⟨hr0, iw', freed, hsteq, hwd_d, hfr,
              hslot.drop_inflateStateInv hstk hnot_sb hiw'_a, htc_d,
              (readNatField?_congr_block prog.tags hdsb).trans htin,
              (readNatField?_congr_block prog.tags hdsb).trans htout,
              fun wrap hwr => InflateAccumulatorsInit.congr_block hdsb
                (hacc wrap ((readIntField?_congr_block prog.tags hdst).symm.trans hwr)),
              fun hs0 => StreamAccumulatorsInit.congr_block hdsb
                (hsacc (StreamAccumulatorsInit.congr_block (hslot.agree sb hnot_sb) hs0)),
              fun hge0 => StreamAccumulatorsInit.congr_block hdsb (hsacc_pos hge0),
              fun fld hm => (readField?_congr_block prog.tags hdsb).trans
                ((h5f fld hm).trans (readField?_congr_block prog.tags (hslot.agree sb hnot_sb))),
              (readNatField?_congr_block prog.tags hdst).trans hmode,
              (readNatField?_congr_block prog.tags hdst).trans hbits,
              (readNatField?_congr_block prog.tags hdst).trans hwz,
              (readField?_congr_block prog.tags hdst).trans hhd,
              (readField?_congr_block prog.tags hdsb).trans hmsg,
              hslot.drop_preservesOutsideRange hnot_sb hpor,
              LocalEffect.to_framePreserved heff_d
                (fun b _ hna => ⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hna (Or.inl hrb.symm),
                  fun h2 => hna (Or.inr (h2 ▸ by simp [InflateWitness.ownedList])),
                  fun hf => hna (Or.inr (hfr_own b hf))⟩)
                (fun _ _ _ => id),
              hslot.drop_noHeapLeak hnhl, heff_d⟩⟩
        · exact Or.inr ⟨sb, so, iw0, rfl, hiw0,
            (StackPostPreserved.of_memBlocksUnchanged (hslot.drop_memBlocksUnchanged hmu)).mono (fun _ => False.elim),
            Or.inr ⟨hrm2, hslot.drop_memBlocksUnchanged hmu⟩⟩)
    (inflateReset2Core_vcFn h userExt)

/-- Frozen internal spec for `inflateReset2` matching `FrozenInflateInternalSpecs.inflateReset2`! -/
noncomputable def inflateReset2_frozenSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateReset2
      (InflateReset2Pre prog gEnv m0 os0) (FrozenInflateReset2Post prog gEnv m0 os0) :=
  (inflateReset2CoreSpec h userExt).adapt
    (fun _ _ _ ⟨hlib, strmPtr, sb, soff, wb, iw, hargs, hsp, htc, hiw, hnot, hfr⟩ =>
      ⟨hlib, strmPtr, wb, hargs, Or.inr ⟨sb, soff, iw, hsp, htc, hiw.toPreReset.toReset2Ready, hnot, hfr⟩⟩)
    (fun m os args rv m' os' ⟨_, strm0, sb0, so0, wb0, iw0, hargs0, hsp0, _, hiw0, _, _⟩
        ⟨hos, hlib', strm1, wb1, r, hargs1, hret, hpost_or⟩ => by
      subst hsp0; rw [hargs0] at hargs1
      injection hargs1 with hp1 hrest; injection hrest with hp2; subst hp1; cases hp2
      rcases hpost_or with ⟨hbad, _⟩ | ⟨sb, so, iw, hpt, hiw_r2, hsp_st, hres_or⟩
      · cases hbad
      injection hpt with h1 h2; subst h1 h2
      have hiw_eq : iw = iw0 := hiw_r2.unique hiw0.toPreReset.toReset2Ready
      subst iw
      rcases hres_or with
        ⟨hr0, iw', freed, hsteq, hwd, hfr, hiw', _, _, _, hacc', hsacc', _, h5f', hmode', hbits', _, hhd', hmsg',
          hpor', hfp', hnhl', heff⟩ | ⟨hrm2, hmu⟩
      · refine ⟨⟨hos, hlib', .ptr sb0 so0, sb0, so0, wb0, iw0, r, hargs0, rfl, hiw0, hret, hsp_st,
          Or.inl ⟨hr0, iw', hsteq, hwd, hiw', hacc', hsacc',
            fun fld hm => h5f' fld (List.mem_cons_of_mem "state" hm),
            hmode', hbits', hhd', hmsg', hpor', hfp', hnhl'⟩⟩,
          sb0, so0, iw0, [(sb0, so0.toInt.toNat, so0.toInt.toNat + 112)],
          (fun b => b = iw0.stBid), freed, by simp [hargs0], hiw0, heff,
          fun b hb => ?_⟩
        rcases hb with ⟨r, hr, hrb⟩ | rfl | hfb
        · simp at hr; subst hr; exact Or.inl hrb.symm
        · exact Or.inr (by simp [InflateWitness.ownedList])
        · exact Or.inr (by simp [InflateWitness.ownedList, (hfr b hfb).1])
      · exact ⟨⟨hos, hlib', .ptr sb0 so0, sb0, so0, wb0, iw0, r, hargs0, rfl, hiw0, hret, hsp_st,
          Or.inr ⟨hrm2, hmu⟩⟩,
          sb0, so0, iw0, [], (fun _ => False), (fun _ => False),
          by simp [hargs0], hiw0,
          hos ▸ LocalEffect.of_roExt (MemUnchanged.roExt hmu),
          fun b hb => by rcases hb with h | h | h; exact False.elim (touchesBlock_nil b h); exact False.elim h; exact False.elim h⟩)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, strmPtr, sb, so, wb, iw, rfl, rfl, htc, hiw, hnot, hfr⟩
      rcases htc with ⟨_, _, sblk0, hpt, hsb0, hp0, hin0, hal0⟩; cases hpt
      exact ⟨hslot.libGlobalsOk hlib, _, sb, so, wb, iw, rfl, rfl,
        ⟨sb, so, sblk0, rfl, hslot.blocks_eq_of_some hsb0, hp0, hin0, hal0⟩,
        hslot.inflateStateInv (by simp [hsb0]) hiw, hnot, hfr⟩)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, _, sb0, so0, wb0, iw0, rfl, rfl, ⟨_, _, sblk0, hpt, hsb0, _⟩, hiw0, _⟩
        ⟨_, sb, so, iw, mr, mb, freed, hhd, hiw_m, heff, htouch⟩
      injection hpt with h1 h2; subst h1 h2
      simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq] at hhd
      rcases hhd with ⟨rfl, rfl⟩
      have hiw0_m := hslot.inflateStateInv (by simp [hsb0]) hiw0
      have hiw_eq : iw = iw0 := hiw_m.toPreReset.unique hiw0_m.toPreReset
      subst iw
      refine heff.post_stack fun x hx => ⟨?_, ?_, ?_⟩
      · intro ht
        rcases htouch x (Or.inl ht) with rfl | hown
        · exact hslot.not_mem_of_some hsb0 hx
        · exact hslot.not_mem_of_some (hiw0.owned_heap x hown).choose_spec.1 hx
      · intro hm
        rcases htouch x (Or.inr (Or.inl hm)) with rfl | hown
        · exact hslot.not_mem_of_some hsb0 hx
        · exact hslot.not_mem_of_some (hiw0.owned_heap x hown).choose_spec.1 hx
      · intro hf
        rcases htouch x (Or.inr (Or.inr hf)) with rfl | hown
        · exact hslot.not_mem_of_some hsb0 hx
        · exact hslot.not_mem_of_some (hiw0.owned_heap x hown).choose_spec.1 hx)
    (by
      rintro m_clean m m_after os os' args rv bs hslot hstk
        ⟨hlib_c, _, sb0, so0, wb0, iw0, rfl, rfl, ⟨_, _, sblk0, hpt, hsb0, _⟩, hiw0, _⟩
        ⟨⟨rfl, hlib_a, _, sb, so, wb1, iw, r, hargs, hsp, hiw_m, hret, _, hres_or⟩,
          sb2, so2, iw2, mr, mb, freed, hhd, hiw2_m, heff, htouch⟩
      subst hsp; injection hpt with h1 h2; subst h1 h2
      injection hargs with hp1 hrest; injection hrest with hp2
      injection hp1 with h1 h2; subst h1 h2; cases hp2
      simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq] at hhd
      rcases hhd with ⟨rfl, rfl⟩
      have hnot_sb := hslot.not_mem_of_some hsb0
      have hiw0_m := hslot.inflateStateInv (by simp [hsb0]) hiw0
      have h1 : iw = iw0 := hiw_m.toPreReset.unique hiw0_m.toPreReset
      have h2 : iw2 = iw0 := hiw2_m.toPreReset.unique hiw0_m.toPreReset
      subst iw iw2
      have heff_d := heff.post_drop hslot (fun b hb hf => by
        rcases htouch b (Or.inr (Or.inr hf)) with rfl | hown
        · exact hnot_sb hb
        · exact hslot.not_mem_of_some (hiw0.owned_heap b hown).choose_spec.1 hb)
      have hsp_d : StackPostPreserved m_clean (dropBlks m_after bs) (fun b => PtrBlock (.ptr sb0 so0) = some b) := by
        refine ⟨heff_d.1, fun b blk hb hk => ?_⟩
        have hnot_own : b ∉ iw0.ownedList := fun hown => by
          obtain ⟨hblk, hhb, hhk, _⟩ := hiw0.owned_heap b hown
          rw [hb] at hhb; cases hhb; rw [hk] at hhk; cases hhk
        have hnf : ¬ freed b := fun hf => by
          obtain ⟨fblk, hfb, hfk, _⟩ := heff_d.2.2.2.2.1 b hf
          rw [hb] at hfb; cases hfb; rw [hk] at hfk; cases hfk
        refine ⟨fun hnm => ?_, ?_⟩
        · have hne_sb : b ≠ sb0 := fun heq => hnm (by simp [PtrBlock, heq])
          have hnt : ¬ TouchesBlock mr b := fun ht =>
            (htouch b (Or.inl ht)).elim hne_sb hnot_own
          have hnm_b : ¬ mb b := fun hm =>
            (htouch b (Or.inr (Or.inl hm))).elim hne_sb hnot_own
          exact (heff_d.2.2.1 b (by simp [hb]) hnt hnm_b hnf).trans hb
        · by_cases htm : TouchesBlock mr b ∨ mb b
          · obtain ⟨blk', hb', hmeta, _⟩ := heff_d.2.2.2.1 b blk hb htm hnf
            exact ⟨blk', hb', hmeta.2.2.2.1.trans hk⟩
          · exact ⟨blk, (heff_d.2.2.1 b (by simp [hb]) (fun ht => htm (Or.inl ht)) (fun hm => htm (Or.inr hm)) hnf).trans hb, hk⟩
      have hdsb := dropBlks_blocks_not_mem m_after bs hnot_sb
      rcases hres_or with
        ⟨hr0, iw', hsteq, hwd, hiw'_a, hacc, hsacc, h4f, hmode, hbits, hhd, hmsg, hpor, _, hnhl⟩ |
        ⟨hrm2, hmu⟩
      · obtain ⟨stblk0, hstb0, _⟩ := hiw0.1
        have hnot_st : iw'.stBid ∉ bs := hsteq ▸ hslot.not_mem_of_some hstb0
        have hdst := dropBlks_blocks_not_mem m_after bs hnot_st
        have hwd_d : iw'.win? = iw0.win? ∨ (iw'.win? = none ∧ ∀ w, iw0.win? = some w → (dropBlks m_after bs).blocks w = none) :=
          hwd.imp id fun ⟨hn, hw⟩ => ⟨hn, fun w hwb => by
            have hnw : w ∉ bs := hslot.not_mem_of_some (hiw0.owned_heap w (by simp [InflateWitness.ownedList, hwb])).choose_spec.1
            exact (dropBlks_blocks_not_mem m_after bs hnw).trans (hw w hwb)⟩
        exact ⟨⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, _, sb0, so0, wb0, iw0, r, rfl, rfl, hiw0, hret, hsp_d,
          Or.inl ⟨hr0, iw', hsteq, hwd_d,
            hslot.drop_inflateStateInv hstk hnot_sb hiw'_a,
            fun wrap hwr => InflateAccumulatorsInit.congr_block hdsb
              (hacc wrap ((readIntField?_congr_block prog.tags hdst).symm.trans hwr)),
            fun hs0 => StreamAccumulatorsInit.congr_block hdsb
              (hsacc (StreamAccumulatorsInit.congr_block (hslot.agree sb0 hnot_sb) hs0)),
            fun fld hm => (readField?_congr_block prog.tags hdsb).trans
              ((h4f fld hm).trans (readField?_congr_block prog.tags (hslot.agree sb0 hnot_sb))),
            (readNatField?_congr_block prog.tags hdst).trans hmode,
            (readNatField?_congr_block prog.tags hdst).trans hbits,
            (readField?_congr_block prog.tags hdst).trans hhd,
            (readField?_congr_block prog.tags hdsb).trans hmsg,
            hslot.drop_preservesOutsideRange hnot_sb hpor,
            LocalEffect.to_framePreserved heff_d
              (fun b _ hna => ⟨fun ht => hna (htouch b (Or.inl ht)),
                fun hm => hna (htouch b (Or.inr (Or.inl hm))),
                fun hf => hna (htouch b (Or.inr (Or.inr hf)))⟩)
              (fun _ _ _ => id),
            hslot.drop_noHeapLeak hnhl⟩⟩,
          sb0, so0, iw0, mr, mb, freed, rfl, hiw0, heff_d, htouch⟩
      · exact ⟨⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, _, sb0, so0, wb0, iw0, r, rfl, rfl, hiw0, hret, hsp_d,
          Or.inr ⟨hrm2, hslot.drop_memBlocksUnchanged hmu⟩⟩,
          sb0, so0, iw0, mr, mb, freed, rfl, hiw0, heff_d, htouch⟩)

/-- End-to-end public API safety (`ContractSafe`) for `Zlib.Inflate.inflateReset2_contract`! -/
theorem inflateReset2_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Inflate.inflateReset2_contract := by
  refine (inflateReset2CoreSpec h userExt).to_contractSafe_inv
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_inflateReset2 rfl
    (fun p hp => by simp [inflateTU_fn_inflateReset2] at hp; rcases hp with rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hInv hcp hawt => by
      obtain ⟨strm, wb, rfl, _, hwb⟩ := argsWellTyped_2 hawt
      rcases hwb with ⟨wbBv, rfl⟩
      refine ⟨hInv.toLibGlobalsOk, strm, wbBv, rfl, ?_⟩
      rcases hcp with rfl | ⟨⟨sb, rfl⟩, ⟨sb', hpb, hhas⟩, htc, hdisj⟩
      · exact Or.inl rfl
      · simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
        obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hkind, hsw_inv, hnot_sb, hsw_own, hfresh⟩ :=
          hInv.lookup_stream hhas
        cases sw with
        | deflate _ | inflateBack _ => cases hkind
        | inflate iw =>
          exact Or.inr ⟨sb, 0, iw, rfl, htc, hsw_inv.toPreReset.toReset2Ready,
            fun hm => hnot_sb (hsw_own sb hm), hfresh⟩)
    (fun v owned m os args ret m' os' hInv hcp hawt hpo => ?_)
  obtain ⟨strm, wb, rfl, _, hwb⟩ := argsWellTyped_2 hawt
  rcases hwb with ⟨wbBv, rfl⟩
  rcases hpo with ⟨hos_eq, _, strm1, wb1, r, hargs1, hret, hpost_or⟩
  subst os'; subst hret
  injection hargs1 with hp1 hrest; injection hrest with hp2; subst hp1; cases hp2
  rcases hpost_or with ⟨rfl, hrm2, hmu⟩ | ⟨sb, so, iw, rfl, hiw_r2, _, hres_or⟩
  · refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
      [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect (LocalEffect.of_roExt (MemUnchanged.roExt hmu)),
      (fun b _ htm => by rcases htm with h | h | h; exact False.elim (touchesBlock_nil b h); exact False.elim h; exact False.elim h),
      (fun _ hf => False.elim hf),
      (fun _ ho => Or.inl ho),
      by simp only [Zlib.Inflate.inflateReset2_contract]; exact ⟨trivial, Or.inl (fun h0 => by have hr : r = 0 := congrArg Int32.toBitVec h0; subst hr; cases hrm2)⟩,
      hInv.roExt (MemUnchanged.roExt hmu)⟩
  · rcases hcp with hbad | ⟨⟨sb', hzp⟩, ⟨sb'', hpb, hhas⟩, htc0, hdisj0⟩
    · cases hbad
    injection hzp with h1 h2; subst h1 h2
    simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
    have hsb_not_own : ¬ owned sb := hdisj0 sb rfl
    obtain ⟨_, _, sw0, _, _, _, _, _, _, _, _, hk0, hsw0_inv, _, hsw0_own, _⟩ :=
      hInv.lookup_stream hhas
    cases sw0 with
    | deflate _ | inflateBack _ => cases hk0
    | inflate iw0 =>
      dsimp only [StreamStateInv] at hsw0_inv
      have hiw_eq : iw = iw0 := hiw_r2.unique hsw0_inv.toPreReset.toReset2Ready
      subst iw
      rcases hres_or with
        ⟨hr0, iw', freed, hsteq, hwd, hfr, hiw', htc', htin', htout', _, _, _, h5f', _, _, hwz', hhd', _, _, _, _, heff⟩ |
        ⟨hrm2, hmu⟩
      · have hsub : ∀ b ∈ iw'.ownedList, b ∈ iw0.ownedList := by
          intro b hb
          simp only [InflateWitness.ownedList, List.mem_cons] at hb ⊢
          rcases hb with rfl | hwm
          · exact Or.inl hsteq
          · rcases hwd with hw | ⟨hw, _⟩
            · exact Or.inr (by simpa [hw] using hwm)
            · simp [hw] at hwm
        have hfr_own : ∀ b, freed b → b ∈ iw0.ownedList := fun b hf => by
          simp [InflateWitness.ownedList, (hfr b hf).1]
        have heff0 : LocalEffect m m' os os [(sb, 0, 112)] (fun b => b = iw0.stBid) (fun _ => False) freed := by
          simpa using heff
        obtain ⟨owned', _, hownf, hInv'⟩ :=
          ZlibInv.update_inflate_stream hInv hhas htc0 hsb_not_own
            hsw0_inv.2.2.1 hsw0_inv hiw' hsteq hsub hfr_own heff0
        have hne_sb_st : sb ≠ iw'.stBid :=
          fun heq => hsb_not_own (hsw0_own sb (by rw [heq, hsteq]; exact .head _))
        have hsrp : StreamResetPost prog.tags m m' (.ptr sb 0) false :=
          ⟨htc', htin', htout', h5f', iw'.stBid, by simp [PtrBlock, hne_sb_st], hiw'.2.2.1, ⟨hhd', hwz'⟩⟩
        refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
          [(sb, 0, 112)], (fun b => b = iw0.stBid), (fun _ => False), freed, owned', v,
          LocalEffect.to_osLocalEffect heff0,
          (fun b _ htm => by
            rcases htm with ⟨rg, hrg, hrb⟩ | rfl | hfb
            · simp at hrg; subst hrg; subst hrb
              exact Or.inr (Or.inr (Or.inl ⟨.ptr sb 0, .head _, rfl⟩))
            · exact Or.inl (hsw0_own iw0.stBid (.head _))
            · exact Or.inl (hsw0_own b (hfr_own b hfb))),
          (fun _ hf => False.elim hf),
          hownf,
          by simp only [Zlib.Inflate.inflateReset2_contract]; exact ⟨trivial, Or.inr hsrp⟩,
          hInv'⟩
      · refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
          [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
          LocalEffect.to_osLocalEffect (LocalEffect.of_roExt (MemUnchanged.roExt hmu)),
          (fun b _ htm => by rcases htm with h | h | h; exact False.elim (touchesBlock_nil b h); exact False.elim h; exact False.elim h),
          (fun _ hf => False.elim hf),
          (fun _ ho => Or.inl ho),
          by simp only [Zlib.Inflate.inflateReset2_contract]; exact ⟨trivial, Or.inl (fun h0 => by have hr : r = 0 := congrArg Int32.toBitVec h0; subst hr; cases hrm2)⟩,
          hInv.roExt (MemUnchanged.roExt hmu)⟩

end Zlib.Proof.InflateInit
