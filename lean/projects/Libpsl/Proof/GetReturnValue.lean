import Libpsl.Proof.Spec

/-!
# `GetReturnValue` (`Libpsl.Proof.GetReturnValue`)

`*offset` is read only after `offset >= end` failed; `*return_value` is an aligned, writable `int`.
-/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

/-- Storing an `int` into the cell `return_value`. -/
theorem ICell.write {m : Mem} {cb : BlockId} {bv : BitVec 32} (h : ICell m cb) :
    ∃ m', Sem.writeVal m cb 0 (.int .i32) (.int .i32 bv) = some m' ∧ ICell m' cb ∧
      (∀ tags, Sem.readVal tags m' cb 0 (.int .i32) = some (.int .i32 bv)) ∧
      m'.nextBlock = m.nextBlock ∧ (∀ b, b ≠ cb → m'.blocks b = m.blocks b) ∧
      ∀ blk, m.blocks cb = some blk → ∃ blk', m'.blocks cb = some blk' ∧ BlockMetaEq blk blk' := by
  obtain ⟨blk, hb, hp, hin, hal⟩ := h
  obtain ⟨m', hw⟩ := writeVal_int_some (ty := .int .i32) (k := .i32) (v := .int .i32 bv)
    (iv := bv.toInt) rfl rfl hb hp hal hin rfl
  obtain ⟨bs, _, hblk'⟩ := writeVal_blocks_eq hb hw
  refine ⟨m', hw, ⟨_, hblk', hp, ?_, ?_⟩, fun tags => readVal_writeVal_same_int tags hb hw,
    writeVal_nextBlock hw, fun b hne => writeVal_blocks_ne hw hne, fun blk0 hb0 => ?_⟩
  · simpa [Mem.inBounds] using hin
  · simpa [Mem.isAligned] using hal
  · rw [hb] at hb0
    cases hb0
    exact ⟨_, hblk', rfl, rfl, rfl, rfl, rfl⟩

/-- Returning `0` without writing. -/
theorem grvPost_zero (m : Mem) (args : List Val) : grvPost m args (.int .i32 0) m :=
  ⟨0, rfl, fun _ _ _ rb _ => ⟨Frame.refl m [rb], id, fun h => absurd rfl h⟩⟩

/-- The VC of `GetReturnValue`. -/
theorem grv_vcFn {prog : Prog} {bt : BlockId} {ext : ExtHandler} (hP : ProgFacts prog bt) :
    vcFn prog strictPointerConfig (noSpecs (ext := ext) prog) lookupTU_fn_GetReturnValue
      (annotateCStmt {} lookupTU_fn_GetReturnValue.body)
      (fun m _ args => grvPre m args)
      (fun m os args rv m' os' => os' = os ∧ grvPost m args rv m') := by
  intro m os args _ _ hpre
  obtain ⟨gb, g0, L, i, mb, rb, rfl, hg, hi, hmb, hrb⟩ := hpre
  have hstat := hP.statics "GetReturnValue"
  dsimp only [lookupTU_fn_GetReturnValue, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [hstat]
  simp only [List.nil_append]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  refine ⟨by simp [bp], by simp [bp], ?_⟩
  have hcmp := hg.ptrCmp (op := .ge) hi (Nat.le_refl L) (by simp)
  by_cases hge : L ≤ i
  · have hc : cmpOrd .ge (i : Int) (L : Int) = true := by simp [cmpOrd]; omega
    rw [hc] at hcmp
    rw [vcBinary_ptrCmp rfl (by simp) hcmp ⟨_, _, rfl⟩]
    vc_unfold
    exact ⟨fun _ => grvPost_zero m _, fun h => absurd (by decide) h⟩
  have hiL : i < L := by omega
  have hc : cmpOrd .ge (i : Int) (L : Int) = false := by simp [cmpOrd]; omega
  rw [hc] at hcmp
  rw [vcBinary_ptrCmp rfl (by simp) hcmp ⟨_, _, rfl⟩]
  vc_unfold
  refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
  have hmbu : mb ≠ .undef := by rcases hmb with rfl | ⟨_, _, rfl⟩ <;> simp
  refine ⟨hmbu, ?_⟩
  rcases hmb with rfl | ⟨b, o, rfl⟩
  · rw [vcUnary_null_logNot]
    vc_unfold
    refine ⟨fun _ => ⟨by simp [bp], ?_⟩, fun h => absurd (by decide) h⟩
    simp only [bp]
    vc_unfold
    obtain ⟨bv, hbv⟩ := hg.readByte (tags := prog.tags) (el := (CTy.int IntKind.u8).const_) hiL rfl rfl rfl
    refine ⟨by obtain ⟨blk, hb, _⟩ := hg; exact ⟨blk, hb⟩, ?_⟩
    rw [hbv]
    vc_unfold
    refine ⟨fun _ => ⟨fun _ => ?_, fun h => absurd (by decide) h⟩,
      fun _ => ⟨fun h => absurd rfl h, fun _ => ?_⟩⟩
    · vc_unfold
      refine ⟨by obtain ⟨blk, hb, _⟩ := hg; exact ⟨blk, hb⟩, ?_⟩
      rw [hbv]
      vc_unfold
      obtain ⟨m', hw, hc', hrd, hnext, hne, hmeta⟩ := ICell.write
        (bv := BitVec.ofInt IntKind.i32.bits ↑bv.toNat &&& BitVec.ofInt IntKind.i32.bits 15) hrb
      refine ⟨by obtain ⟨blk, hb, _⟩ := hrb; exact ⟨blk, hb⟩, ⟨_, rfl⟩, ?_⟩
      rw [hw]
      refine ⟨_, rfl, fun _ _ _ rb' heq => ?_⟩
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at heq
      obtain ⟨-, -, -, rfl⟩ := heq
      exact ⟨Frame.of_write (List.mem_singleton_self _) hnext hne hmeta, fun _ => hc',
        fun _ => ⟨_, hrd⟩⟩
    · exact grvPost_zero m _
  · rw [vcUnary_ptr_logNot]
    vc_unfold
    refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
    vc_unfold
    refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
    vc_unfold
    exact grvPost_zero m _

/-- `grvPost` survives growing the memory by blocks the callee did not touch. -/
private theorem grvPost_ext {m m1 m2 : Mem} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (h : grvPost m args rv m1) : grvPost m args rv m2 := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, fun a1 a2 a3 rb heq => ?_⟩
  obtain ⟨hfr, hc, hv⟩ := h a1 a2 a3 rb heq
  refine ⟨⟨Nat.le_trans hfr.1 hle, fun b hb => (hblks b).trans (hfr.2.1 b hb),
    fun b hb blk hbm => ?_⟩, fun hm => ICell.of_blocks_eq (hblks rb) (hc hm), fun hr0 => ?_⟩
  · obtain ⟨blk', h1, h2⟩ := hfr.2.2 b hb blk hbm
    exact ⟨blk', (hblks b).trans h1, h2⟩
  · obtain ⟨v, hv⟩ := hv hr0
    exact ⟨v, fun tags => by rw [readVal_of_blocks_eq (hblks rb)]; exact hv tags⟩

/-- `grvPost` survives dropping the caller's register blocks. -/
private theorem grvPost_drop {bs : List BlockId} {m_clean m m_after : Mem} {args : List Val} {rv : Val}
    (hslot : StackSlotExt bs m_clean m) (hpre : grvPre m_clean args) (h : grvPost m args rv m_after) :
    grvPost m_clean args rv (dropBlks m_after bs) := by
  obtain ⟨_, _, _, _, _, rb0, rfl, _, _, _, hrb⟩ := hpre
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, fun a1 a2 a3 rb heq => ?_⟩
  obtain ⟨hfr, hc, hv⟩ := h a1 a2 a3 rb heq
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at heq
  obtain ⟨-, -, -, rfl⟩ := heq
  have hd := dropBlks_blocks_of_isSome (m_after := m_after) hslot hrb.isSome
  refine ⟨Frame.drop hslot (by simpa using hrb.isSome) hfr,
    fun hm => ICell.of_blocks_eq hd (hc (ICell.of_slot hslot hm)), fun hr0 => ?_⟩
  obtain ⟨v, hv⟩ := hv hr0
  exact ⟨v, fun tags => by rw [readVal_of_blocks_eq hd]; exact hv tags⟩

/-- The block `return_value` points to. -/
def grvFootprint : List Val → List BlockId
  | [_, _, _, .ptr rb _] => [rb]
  | _ => []

/-- The `CallSpec` of `GetReturnValue`. -/
def grvSpec {prog : Prog} {bt : BlockId} {ext : ExtHandler} (hP : ProgFacts prog bt) :
    CallSpec prog strictPointerConfig ext :=
  mkSpec (specs := noSpecs (ext := ext) prog) lookupTU_fn_GetReturnValue _ grvPre grvPost grvFootprint
    (by rw [hP.fn_of_mem (by change "GetReturnValue" ∈ lookupFunctionNames; simp [lookupFunctionNames])]; rfl)
    (erase_annotateCStmt _ _)
    (fun p hp => by simp only [lookupTU_fn_GetReturnValue, List.mem_cons, List.not_mem_nil,
      or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> rfl) (Or.inl rfl)
    (fun _ _ _ _ _ hle hblks hq => grvPost_ext hle hblks hq)
    (fun _ _ _ _ hslot ⟨gb, g0, L, i, mb, rb, h1, hg, hi, hmb, hrb⟩ =>
      ⟨gb, g0, L, i, mb, rb, h1, Region.of_slot hslot hg, hi, hmb, ICell.of_slot hslot hrb⟩)
    (fun _ _ _ _ _ _ hslot hp hq => grvPost_drop hslot hp hq)
    (fun _ _ _ _ ⟨_, _, _, _, _, rb, h1, _⟩ ⟨_, _, h⟩ => by
      subst h1
      exact (h _ _ _ rb rfl).1)
    (fun _ _ ⟨_, _, _, _, _, rb, h1, _, _, _, hrb⟩ => by
      subst h1
      simpa [grvFootprint] using hrb.isSome)
    (grv_vcFn (ext := ext) hP)

theorem grvSpec_is {prog : Prog} {bt : BlockId} {ext : ExtHandler} (hP : ProgFacts prog bt) :
    SpecIs (grvSpec (ext := ext) hP) lookupTU_fn_GetReturnValue grvPre grvPost :=
  mkSpec_is

end Libpsl.Proof
