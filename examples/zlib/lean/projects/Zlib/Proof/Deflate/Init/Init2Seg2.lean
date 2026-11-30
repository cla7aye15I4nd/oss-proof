import Zlib.Proof.Deflate.Init.Init2Seg1b

/-!
# `deflateInit2_` segment 2 (`Zlib.Proof.DeflateInit2Seg2`): parameter validation
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

local macro "set_simp_r" : tactic => `(tactic|
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "cast_r" : tactic => `(tactic|
  first
  | rfl
  | (simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum,
      dend_ofInt_bmod]))

theorem d2_ite_ne {p : Prop} [Decidable p] :
    ((if decide p = true then (1 : BitVec IntKind.i32.bits) else 0) ≠ 0) ↔ p := by
  by_cases hc : p <;> simp [hc, IntKind.bits]

theorem d2_minVal : IntKind.i32.minVal = -2147483648 := by decide
theorem d2_maxVal : IntKind.i32.maxVal = 2147483647 := by decide

/-- Registers with `level` / `windowBits` / `wrap` updated. -/
def di2Regs2 (sb : BlockId) (soff : Int64) (lv me wb ml st ss : BitVec IntKind.i32.bits)
    (vb : BlockId) (voff : Int64) (wr : BitVec IntKind.i32.bits) : RegEnv :=
  [("wrap", Val.int IntKind.i32 wr, CTy.int IntKind.i32),
   ("s", Val.undef, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
   ("stream_size", Val.int IntKind.i32 ss, CTy.int IntKind.i32),
   ("version", Val.ptr vb voff, (CTy.int IntKind.i8).const_.ptr),
   ("strategy", Val.int IntKind.i32 st, CTy.int IntKind.i32),
   ("memLevel", Val.int IntKind.i32 ml, CTy.int IntKind.i32),
   ("windowBits", Val.int IntKind.i32 wb, CTy.int IntKind.i32),
   ("method", Val.int IntKind.i32 me, CTy.int IntKind.i32),
   ("level", Val.int IntKind.i32 lv, CTy.int IntKind.i32),
   ("strm", Val.ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)]

theorem di2_fail_of_le
    {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os : OSState}
    {sb : BlockId} {soff : Int64} {verPtr : Val} {lv me wb ml st ss r : BitVec IntKind.i32.bits}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s"))
    (heff : LocalEffect m m' os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun _ => False) (fun _ => False) (fun _ => False))
    (hne0 : r.toInt ≠ 0)
    (hfld : ∀ fld, fld ∉ (["msg", "zalloc", "zfree", "opaque", "state"] : List String) →
      readField? prog.tags m' (.ptr sb soff) "z_stream_s" fld = readField? prog.tags m (.ptr sb soff) "z_stream_s" fld)
    (hst : readField? prog.tags m' (.ptr sb soff) "z_stream_s" "state" =
        readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" ∨
      readField? prog.tags m' (.ptr sb soff) "z_stream_s" "state" = some .null) :
    DeflateInit2Post2 prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 me, .int .i32 wb,
      .int .i32 ml, .int .i32 st, verPtr, .int .i32 ss] (.int .i32 r) m' os := by
  have hsoff0 : 0 ≤ soff.toInt := by
    rcases htc with ⟨_, _, _, hpt, _, _, hin0, _⟩; cases hpt; exact (inBounds_iff.mp hin0).1
  have htouch : ∀ b, TouchesBlock [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b ∨ False →
      PtrBlock (.ptr sb soff) = some b := by
    rintro b (⟨r, hr, hrb⟩ | h)
    · rcases List.mem_singleton.mp hr with rfl; dsimp only at hrb; subst hrb; rfl
    · exact h.elim
  have hlib' := LibGlobalsOk.of_localEffect_heaps hlib heff (fun _ hb => False.elim hb)
      (fun r hr => by
        rcases List.mem_singleton.mp hr with rfl
        rcases htc with ⟨_, _, sblk0, hpt, hsb0, hsp0, _, _⟩; cases hpt
        exact ⟨sblk0, hsb0, hsp0⟩)
  refine ⟨⟨⟨rfl, hlib', .ptr sb soff, lv, me, wb, ml, st, ss, verPtr, r, rfl, rfl,
    LocalEffect.to_stackPostPreserved heff htouch,
    Or.inr ⟨hne0, (fun sb' so' hp => by
        injection hp with h1 h2; subst h1 h2
        exact LocalEffect.to_preservesOutsideRange heff id id (fun i hin => by
          rcases hin with ⟨r, hr, _, hlo, hhi⟩
          rcases List.mem_singleton.mp hr with rfl
          dsimp only at hlo hhi; omega)),
      LocalEffect.to_framePreserved heff (fun b _ hna => ⟨fun ht => hna (htouch b (Or.inl ht)), id, id⟩)
        (fun _ _ _ => id),
      LocalEffect.to_noHeapLeak heff (fun _ h => False.elim h)⟩⟩,
    .ptr sb soff, _, (fun _ => False), (fun _ => False), rfl, heff, htouch, fun _ h => False.elim h⟩,
    fun sp r' hhd hret => ?_⟩
  simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
  injection hret with _ hr; subst hr
  exact Or.inr ⟨hne0, (fun h => by cases h), (fun sb' so' hp => by
    injection hp with h1 h2; subst h1 h2; exact ⟨heff, hfld, hst⟩)⟩

/-- Named hypothesis (segments 3–6): the body after parameter validation. -/
def DI2Tail3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (m m1 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (lv me wb ml st ss : BitVec IntKind.i32.bits)
    (vb : BlockId) (voff : Int64) (vlen : Nat) (op1 : Val) (lv' wb' wr : BitVec IntKind.i32.bits),
    LibGlobalsOk prog gEnv m0 os0 m os →
    m.strlenAt vb voff = some vlen →
    TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s") →
    (m0.blocks sb).isNone = true → sb ≠ os0.errnoBlk →
    (op1 = .null ∨ ∃ ob ooff, op1 = .ptr ob ooff) →
    SymHeap1 prog.tags m os m1 os sb soff zStreamSchema (di2Vals2 (.fnPtr "zcfree") op1)
      ["zfree", "opaque", "zalloc", "msg"] (fun _ => False) →
    1 ≤ ml.toInt → ml.toInt ≤ 9 → me.toInt = 8 → 9 ≤ wb'.toInt → wb'.toInt ≤ 15 →
    0 ≤ lv'.toInt → lv'.toInt ≤ 9 → 0 ≤ st.toInt → st.toInt ≤ 4 →
    wr.toInt = (if wb.toInt < 0 then 0 else if wb.toInt > 15 then 2 else 1) →
    vcStmtListGen true prog zlibPointerConfig
      (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts
      (prog.fnStatics "deflateInit2_" ++ prog.globalEnv) (.int .i32)
      (di2KB prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 me, .int .i32 wb,
        .int .i32 ml, .int .i32 st, .ptr vb voff, .int .i32 ss])
      { regs := di2Regs2 sb soff lv' me wb' ml st ss vb voff wr, stack := [], mem := m1, os := os }
      (((di2Stmts.drop 5).drop 3).drop 4)

theorem di2Tail2_of_tail3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (ht3 : DI2Tail3 h userExt) :
    DI2Tail2 h userExt := by
  intro m m1 os sb soff lv me wb ml st ss vb voff vlen op1 hlib hvstr htc hm0_sb hsb_ne hop1 sh1
  have heff1 : LocalEffect m m1 os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun _ => False) (fun _ => False) (fun _ => False) := sh1.eff
  have hfld1 : ∀ fld, fld ∉ (["msg", "zalloc", "zfree", "opaque", "state"] : List String) →
      readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld = readField? prog.tags m (.ptr sb soff) "z_stream_s" fld :=
    fun fld hf => sh1.readField?_unchanged (zStreamSchemaComplete_of_init h) rfl (fun hm => hf (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl <;> simp))
  have hst1 : readField? prog.tags m1 (.ptr sb soff) "z_stream_s" "state" =
        readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" ∨
      readField? prog.tags m1 (.ptr sb soff) "z_stream_s" "state" = some .null :=
    Or.inl (sh1.readField?_unchanged (zStreamSchemaComplete_of_init h) rfl (by decide))
  rw [(List.take_append_drop 4 ((di2Stmts.drop 5).drop 3)).symm]
  refine vcStmtListGen_append (J := fun s' => ∃ lv' wb' wr,
      1 ≤ ml.toInt ∧ ml.toInt ≤ 9 ∧ me.toInt = 8 ∧ 9 ≤ wb'.toInt ∧ wb'.toInt ≤ 15 ∧
      0 ≤ lv'.toInt ∧ lv'.toInt ≤ 9 ∧ 0 ≤ st.toInt ∧ st.toInt ≤ 4 ∧
      wr.toInt = (if wb.toInt < 0 then 0 else if wb.toInt > 15 then 2 else 1) ∧
      s' = { regs := di2Regs2 sb soff lv' me wb' ml st ss vb voff wr, stack := [], mem := m1, os := os })
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  rotate_left
  · rintro s' ⟨lv', wb', wr, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, rfl⟩
    exact ht3 m m1 os sb soff lv me wb ml st ss vb voff vlen op1 lv' wb' wr hlib hvstr htc hm0_sb hsb_ne hop1 sh1
      c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  dsimp only [di2Stmts, deflateInit2Ann, deflateTU_fn_deflateInit2_, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.take, List.drop]
  simp only [di2Regs1]
  -- `if (level == Z_DEFAULT_COMPRESSION) level = 6;`
  refine vcStmtListGen_if_join (fun s' => ∃ lv1,
      s' = { regs := di2Regs2 sb soff lv1 me wb ml st ss vb voff (BitVec.ofInt IntKind.i32.bits 1),
             stack := [], mem := m1, os := os }) ?_ ?_
  · vc_steps
    refine ⟨⟨by decide, by decide⟩, fun _ => ?_, fun _ => ⟨lv, rfl⟩⟩
    dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, Sem.assignOpToBin?]
    refine ⟨by first | trivial | exact List.not_mem_nil | simp, ?_⟩
    refine vcCast_of_pure (rv := .int .i32 (BitVec.ofInt IntKind.i32.bits 6)) (by cast_r) ?_
    refine ⟨⟨_, rfl⟩, fun bv' hbv' => ?_⟩
    subst hbv'
    set_simp_r
    exact ⟨_, rfl⟩
  · rintro s' ⟨lv1, rfl⟩
    simp only [di2Regs2]
    -- `if (windowBits < 0) {...} else if (windowBits > 15) {...}`
    refine vcStmtListGen_if_join (fun s' => ∃ wb2 wr,
        wr.toInt = (if wb.toInt < 0 then 0 else if wb.toInt > 15 then 2 else 1) ∧
        s' = { regs := di2Regs2 sb soff lv1 me wb2 ml st ss vb voff wr, stack := [], mem := m1, os := os }) ?_ ?_
    · vc_steps
      refine ⟨fun hlt => ?_, fun hge => ?_⟩
      · have hlt' : wb.toInt < 0 := d2_ite_ne.mp hlt
        dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, Sem.assignOpToBin?]
        refine ⟨by first | trivial | exact List.not_mem_nil | simp, ?_⟩
        refine vcCast_of_pure (rv := .int .i32 0) (by cast_r) ?_
        refine ⟨⟨_, rfl⟩, fun bv' hbv' => ?_⟩
        subst hbv'
        set_simp_r
        vc_steps
        refine ⟨⟨by decide, by decide⟩, fun _ => ⟨⟨by decide, by decide⟩, di2_fail_of_le hlib htc heff1 (by decide) hfld1 hst1⟩,
          fun hn15 => ?_⟩
        have em15 : (BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 15).toInt)).toInt = -15 := by
          decide
        have hge15 : ¬ wb.toInt < -15 := fun hc => hn15 (by rw [em15]; exact d2_ite_ne.mpr hc)
        vc_steps
        refine ⟨⟨by rw [d2_minVal]; simp only [decide_eq_true_eq]; omega,
          by rw [d2_maxVal]; simp only [decide_eq_true_eq]; omega⟩, ⟨_, rfl⟩, ?_⟩
        try set_simp_r
        refine ⟨_, _, ?_, rfl⟩
        simp [hlt']
      · have hge' : ¬ wb.toInt < 0 := fun hc => hge (d2_ite_ne.mpr hc)
        have e15 : (BitVec.ofInt IntKind.i32.bits 15).toInt = 15 := by decide
        refine ⟨fun hgt => ?_, fun hle => ?_⟩
        · have hgt' : wb.toInt > 15 := by rw [e15] at hgt; exact d2_ite_ne.mp hgt
          vc_steps
          refine ⟨⟨_, rfl⟩, ?_⟩
          unfold vcDiscardAssignVarCont
          vc_steps
          have e16 : (BitVec.ofInt IntKind.i32.bits 16).toInt = 16 := by decide
          have hwbhi : wb.toInt < 2147483648 := by
            have := BitVec.toInt_lt (x := wb); simpa [IntKind.bits] using this
          refine ⟨⟨by rw [d2_minVal, e16]; simp only [decide_eq_true_eq]; omega,
            by rw [d2_maxVal, e16]; simp only [decide_eq_true_eq]; omega⟩, ⟨_, rfl⟩, ?_⟩
          try set_simp_r
          refine ⟨_, _, ?_, rfl⟩
          simp only [hge', hgt', ↓reduceIte]; decide
        · have hle' : ¬ wb.toInt > 15 := fun hc => hle (by rw [e15]; exact d2_ite_ne.mpr hc)
          refine ⟨wb, BitVec.ofInt IntKind.i32.bits 1, ?_, rfl⟩
          simp only [hge', hle', ↓reduceIte]; decide
    · rintro s' ⟨wb2, wr, hwr, rfl⟩
      simp only [di2Regs2]
      vc_steps
      repeat (any_goals (first
        | exact ⟨⟨by decide, by decide⟩, di2_fail_of_le hlib htc heff1 (by decide) hfld1 hst1⟩
        | (simp [IntKind.bits] at hc; done)
        | refine ⟨fun hc => ?_, fun hc => ?_⟩))
      all_goals (try vc_steps)
      repeat (any_goals (first
        | exact ⟨⟨by decide, by decide⟩, di2_fail_of_le hlib htc heff1 (by decide) hfld1 hst1⟩
        | (simp [IntKind.bits] at hc; done)
        | refine ⟨fun hc => ?_, fun hc => ?_⟩))
      all_goals (try vc_steps)
      repeat (any_goals (first
        | exact ⟨⟨by decide, by decide⟩, di2_fail_of_le hlib htc heff1 (by decide) hfld1 hst1⟩
        | (simp [IntKind.bits] at hc; done)
        | refine ⟨fun hc => ?_, fun hc => ?_⟩))
      all_goals (try vc_steps)
      repeat (any_goals (first
        | exact ⟨⟨by decide, by decide⟩, di2_fail_of_le hlib htc heff1 (by decide) hfld1 hst1⟩
        | (simp [IntKind.bits] at hc; done)
        | refine ⟨fun hc => ?_, fun hc => ?_⟩))
      all_goals (try vc_steps)
      repeat (any_goals (first
        | exact ⟨⟨by decide, by decide⟩, di2_fail_of_le hlib htc heff1 (by decide) hfld1 hst1⟩
        | (simp [IntKind.bits] at hc; done)
        | refine ⟨fun hc => ?_, fun hc => ?_⟩))
      all_goals (try vc_steps)
      repeat (any_goals (first
        | exact ⟨⟨by decide, by decide⟩, di2_fail_of_le hlib htc heff1 (by decide) hfld1 hst1⟩
        | (simp [IntKind.bits] at hc; done)
        | refine ⟨fun hc => ?_, fun hc => ?_⟩))
      all_goals (first
        | refine ⟨⟨_, rfl⟩, lv1, BitVec.ofInt IntKind.i32.bits 9, wr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hwr, rfl⟩
        | refine ⟨lv1, wb2, wr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hwr, rfl⟩)
      all_goals (try simp only [d2_ite_ne] at *)
      all_goals (simp [IntKind.bits, beq_iff_eq, bne_iff_ne] at *)
      all_goals omega

end Zlib.Proof
