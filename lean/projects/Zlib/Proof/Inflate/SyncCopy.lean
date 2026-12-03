import Zlib.Proof.Inflate.Auxiliary

/-!
# Safety & Bounded-Termination Proofs for `inflateSync` and `inflateCopy`
(`Zlib.Proof.InflateSyncCopy`)
-/

namespace Zlib.Proof.InflateSyncCopy

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inflate Zlib.Proof
  Zlib.Proof.InflateReset Zlib.Proof.InflateInit Zlib.Proof.InflateAux

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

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

local macro "sh_write1 " sh:ident : tactic => `(tactic|
  refine vcExprDiscard_assign_arrow_var_structAt rfl (by decide) (by decide) rfl rfl ($sh).sAt
    (by zlib_schema_field_tac) (by decide) ?_)

local macro "sh_write2_1 " sh:ident : tactic => `(tactic|
  refine vcExprDiscard_assign_arrow_var_structAt rfl (by decide) (by decide) rfl rfl ($sh).s1
    (by zlib_schema_field_tac) (by decide) ?_)

local macro "sh_write2_2 " sh:ident : tactic => `(tactic|
  refine vcExprDiscard_assign_arrow_var_structAt rfl (by decide) (by decide) rfl rfl ($sh).s2
    (by zlib_schema_field_tac) (by decide) ?_)

set_option hygiene false in
local macro "symheap_arrow_rhs1 " sh:ident " , " fld:term " , " fd:term " , " val:term : tactic => `(tactic| (
  first
  | refine SymHeap1.vc_assign_eq_by_mem $sh (cv := $val)
      (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? $fld = some $fd)).1
      rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
      (fun _ hp => by cases hp)
      (by dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast]; try simp only [Bool.false_eq_true, ↓reduceIte, bv_ofInt_valIntNum]; try first | rfl | decide)
      (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  | refine SymHeap1.vc_assign_eq_by_mem $sh (cv := $val)
      (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? $fld = some $fd)).1
      rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
      (fun _ hp => by cases hp)
      (by dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast]; try simp only [Bool.false_eq_true, ↓reduceIte, bv_ofInt_valIntNum]; try first | rfl | decide)
      (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  | refine SymHeap2.vc_assign_eq1_by_mem $sh (cv := $val)
      (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? $fld = some $fd)).1
      rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
      (fun _ hp => by cases hp)
      (by dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast]; try simp only [Bool.false_eq_true, ↓reduceIte, bv_ofInt_valIntNum]; try first | rfl | decide)
      (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro m_cur $sh))

set_option hygiene false in
local macro "symheap_arrow_rhs2 " sh:ident " , " fld:term " , " fd:term " , " val:term : tactic => `(tactic| (
  refine SymHeap2.vc_assign_eq2_by_mem $sh (cv := $val)
    (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? $fld = some $fd)).1
    rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
    (fun _ hp => by cases hp)
    (by dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast]; try simp only [Bool.false_eq_true, ↓reduceIte, bv_ofInt_valIntNum]; try first | rfl | decide)
    (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro m_cur $sh))

set_option hygiene false in
local macro "symheap_write_bu1v " sh:ident " , " hbu:ident " , " fld:term " , " fd:term " , " val:term : tactic => `(tactic| (
  refine SymHeap1.vc_assign_eq_by_mem_bu $sh $hbu (cv := $val)
    (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? $fld = some $fd)).1
    rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
    (fun _ hp => by cases hp)
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, valIntNum, IntKind.signed, Sem.ofIntCast]; try decide)
    (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl trivial | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro m_cur $sh $hbu))

/-! ## Shared Helpers -/

private theorem freeStack_singleton_eq_dropBlks {m : Mem} {bid : BlockId}
    (hstk : ∃ blk, m.blocks bid = some blk ∧ blk.kind = .stack) :
    m.freeStack [bid] = dropBlks m [bid] := by
  obtain ⟨blk, hb, hk⟩ := hstk
  rcases m with ⟨blocks, nextBlock, fresh⟩
  simp only [Mem.freeStack, dropBlks] at hb ⊢
  congr 1; funext b
  by_cases h : b = bid
  · subst h; simp [hb, hk]
  · simp [h]

/-- Drop a fresh stack block `bufBid` from `InflateStateInv` even if `bufBid` was written on stack. -/
private theorem drop_buf_inflateStateInv
    {tags : TypeEnv} {gEnv : Env} {m_after : Mem}
    {sb bufBid : BlockId} {soff : Int64} {iw : InflateWitness}
    (hsb_ne : sb ≠ bufBid)
    (hbuf_stk : ∃ bblk, m_after.blocks bufBid = some bblk ∧ bblk.kind = .stack)
    (hinv : InflateStateInv tags gEnv m_after (.ptr sb soff) iw) :
    InflateStateInv tags gEnv (dropBlks m_after [bufBid]) (.ptr sb soff) iw := by
  obtain ⟨bblk, hbb, hbk⟩ := hbuf_stk
  have hsb_eq : (dropBlks m_after [bufBid]).blocks sb = m_after.blocks sb :=
    dropBlks_blocks_not_mem m_after [bufBid] (by simp [hsb_ne])
  refine hinv.congr_blocks rfl ?_
    ⟨readField?_congr_block tags hsb_eq, readField?_congr_block tags hsb_eq,
     readField?_congr_block tags hsb_eq, readField?_congr_block tags hsb_eq⟩ ?_
  · intro b hb
    obtain ⟨blk', hb', hk', _⟩ := hinv.owned_heap b hb
    exact dropBlks_blocks_not_mem m_after [bufBid] (by
      simp only [List.mem_singleton]; intro heq; subst heq
      rw [hbb] at hb'; cases hb'; rw [hbk] at hk'; cases hk')
  · intro b blk hba hgl _
    exact dropBlks_blocks_not_mem m_after [bufBid] (by
      simp only [List.mem_singleton]; intro heq; subst heq
      rw [hbb] at hba; cases hba; rw [hbk] at hgl; cases hgl)

/-- Drop a fresh stack block `bufBid` from `LocalEffect`'s `mb` after `post_drop`. -/
private theorem localEffect_drop_buf_mb
    {m m_buf m_after : Mem} {os os' : OSState} {bufBid : BlockId}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (hslot : StackSlotExt [bufBid] m m_buf)
    (heff : LocalEffect m_buf m_after os os' mr (fun b => mb b ∨ b = bufBid) a f)
    (hf_disj : ¬ f bufBid) :
    LocalEffect m (dropBlks m_after [bufBid]) os os' mr mb a f := by
  have hd := heff.post_drop hslot (fun b hb => by simp at hb; subst hb; exact hf_disj)
  rcases hd with ⟨hnext, hos, hp, hm, hfr, hal⟩
  refine ⟨hnext, hos, ?_, ?_, hfr, hal⟩
  · intro b hsome hnt hnm hnf
    have hne : b ≠ bufBid := fun heq => by
      subst heq; have hn := hslot.abs_clean b (.head _); simp [hn] at hsome
    exact hp b hsome hnt (fun h => h.elim hnm hne) hnf
  · intro b blk hbm htm hnf
    obtain ⟨blk', hbm', hmeta, hbytes⟩ := hm b blk hbm (htm.imp id Or.inl) hnf
    have hne : b ≠ bufBid := fun heq => by subst heq; rw [dropBlks_blocks_mem _ _ (.head _)] at hbm'; cases hbm'
    exact ⟨blk', hbm', hmeta, fun hnm => hbytes (fun h => h.elim hnm hne)⟩

/-- Widen `LocalEffect` ranges and block sets when every range in `mr1` is either in `mr2` or covered by `mb2`. -/
theorem le_widen {m m' : Mem} {os os' : OSState}
    {mr1 mr2 : List (BlockId × Nat × Nat)} {mb1 mb2 a1 a2 f1 f2 : BlockId → Prop}
    (heff : LocalEffect m m' os os' mr1 mb1 a1 f1)
    (hrng : ∀ r ∈ mr1, r ∈ mr2 ∨ mb2 r.1)
    (hmb : ∀ b, mb1 b → mb2 b := by intro _ h; exact h)
    (ha : ∀ b, a1 b → a2 b := by intro _ h; exact h)
    (hf : ∀ b, f1 b ↔ f2 b := by intro _; exact Iff.rfl) :
    LocalEffect m m' os os' mr2 mb2 a2 f2 := by
  rcases heff with ⟨hnext, hos, hp, hm, hfr, hall⟩
  refine ⟨hnext, hos, ?_, ?_, ?_, ?_⟩
  · intro b hs hnt2 hnm2 hnf2
    exact hp b hs
      (fun ⟨r, hr1, hrb⟩ => (hrng r hr1).elim (fun hr2 => hnt2 ⟨r, hr2, hrb⟩) (fun hm2 => hnm2 (hrb ▸ hm2)))
      (fun hm1 => hnm2 (hmb b hm1))
      (fun hf1 => hnf2 ((hf b).mp hf1))
  · intro b blk hb htm2 hnf2
    have hnf1 : ¬ f1 b := fun hf1 => hnf2 ((hf b).mp hf1)
    by_cases htm1 : TouchesBlock mr1 b ∨ mb1 b
    · obtain ⟨blk', hb', hmeta, hbytes⟩ := hm b blk hb htm1 hnf1
      refine ⟨blk', hb', hmeta, fun hnm2 i hni2 => hbytes (fun hm1 => hnm2 (hmb b hm1)) i ?_⟩
      rintro ⟨r, hr1, hrb, hlo, hhi⟩
      rcases hrng r hr1 with hr2 | hm2
      · exact hni2 ⟨r, hr2, hrb, hlo, hhi⟩
      · exact hnm2 (hrb ▸ hm2)
    · have hnot1 := not_or.mp htm1
      exact ⟨blk, (hp b (by simp [hb]) hnot1.1 hnot1.2 hnf1).trans hb, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩
  · intro b hf2
    exact hfr b ((hf b).mpr hf2)
  · intro b blk hn hs
    obtain ⟨h1, h2, hdisj⟩ := hall b blk hn hs
    exact ⟨h1, h2, hdisj.imp id fun ⟨ha1, hk, hp⟩ => ⟨ha b ha1, hk, hp⟩⟩

/-- Congruence of `Sem.readVal` on the SAME `(b, off)` across equal bytes in `[off, off + sizeofTy tags ty)`. -/
private theorem readVal_congr_bytes_same
    {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64} {ty : CTy}
    {blk1 blk2 : Block}
    (hb1 : m1.blocks b = some blk1) (hb2 : m2.blocks b = some blk2)
    (hmeta : BlockMetaEq blk1 blk2)
    (hbytes : ∀ i < sizeofTy tags ty, blk2.bytes (off.toInt.toNat + i) = blk1.bytes (off.toInt.toNat + i)) :
    Sem.readVal tags m2 b off ty = Sem.readVal tags m1 b off ty := by
  have hal_eq : ∀ al, Mem.isAligned blk2 off al = Mem.isAligned blk1 off al := fun al => by
    unfold Mem.isAligned; rw [hmeta.2.2.2.2]
  have hrb_eq : ∀ n, n = sizeofTy tags ty → m2.readBytes b off n = m1.readBytes b off n := by
    intro n hn; subst hn
    unfold Mem.readBytes
    by_cases hin : Mem.inBounds blk1 off (sizeofTy tags ty) = true
    · have hin2 : Mem.inBounds blk2 off (sizeofTy tags ty) = true := by simpa [Mem.inBounds, hmeta.1] using hin
      simp only [hb1, hb2, hin, hin2, ↓reduceIte, bind, Option.bind, guard, Pure.pure]
      congr 1
      exact List.map_congr_left (fun i hi => hbytes i (List.mem_range.mp hi))
    · have hin2 : Mem.inBounds blk2 off (sizeofTy tags ty) = false := by
        rw [Bool.not_eq_true] at hin; simpa [Mem.inBounds, hmeta.1] using hin
      rw [Bool.not_eq_true] at hin
      simp only [hb1, hb2, hin, hin2, Bool.false_eq_true, ↓reduceIte, bind, Option.bind, guard]; rfl
  have hsz_unq : sizeofTy tags ty.unqual = sizeofTy tags ty := sizeofTy_unqual tags ty
  unfold Sem.readVal
  rw [hb1, hb2]
  cases hu : ty.unqual with
  | array _ _ => rfl
  | «int» k =>
    simp only [CTy.intKind?, CTy.unqual, hal_eq, bind, Option.bind]
    rw [hrb_eq k.bytes (by rw [← hsz_unq, hu, sizeofTy_int])]
  | enumTy _ isU =>
    simp only [CTy.intKind?, CTy.unqual, hal_eq, bind, Option.bind]
    rw [hrb_eq (if isU then IntKind.u32 else IntKind.i32).bytes
      (by rw [← hsz_unq, hu]; cases isU <;> simp [sizeofTy, IntKind.bytes, IntKind.bits])]
  | ptr _ =>
    simp only [hal_eq, bind, Option.bind]
    rw [hrb_eq 8 (by rw [← hsz_unq, hu, sizeofTy_ptr])]
  | fnPtr _ _ _ =>
    simp only [hal_eq, bind, Option.bind]
    rw [hrb_eq 8 (by rw [← hsz_unq, hu]; simp [sizeofTy])]
  | vaList =>
    simp only [bind, Option.bind]
    rw [hrb_eq (sizeofTy tags .vaList) (by rw [← hsz_unq, hu])]
  | bool =>
    simp only [bind, Option.bind]
    rw [hrb_eq 1 (by rw [← hsz_unq, hu]; simp [sizeofTy, sizeofAux])]
  | bitField base w sh =>
    simp only [CTy.intKind?, bind, Option.bind]
    rw [hrb_eq ((sh + w + 7) / 8) (by rw [← hsz_unq, hu]; simp [sizeofTy, sizeofAux])]
  | flt fk =>
    dsimp only
    cases hik : Sem.fltIntKind? fk with
    | none => rfl
    | some ik =>
      simp only [hal_eq, bind, Option.bind]
      rw [hrb_eq ik.bytes (by rw [← hsz_unq, hu]; cases fk <;> simp [Sem.fltIntKind?] at hik <;> subst hik <;> simp [sizeofTy, sizeofAux] <;> rfl)]
  | _ => rfl

/-- Congruence of `Sem.readVal` across DIFFERENT blocks/offsets `(b1, off1)` and `(b2, off2)` for any
non-array type when `blk2` has equal bytes on `[0, sizeofTy tags ty)` and matching bounds/alignment. -/
theorem readVal_congr_bytes_copy
    {tags : TypeEnv} {m1 m2 : Mem} {b1 b2 : BlockId} {off1 off2 : Int64} {ty : CTy}
    {blk1 blk2 : Block} {v : Val}
    (hb1 : m1.blocks b1 = some blk1) (hb2 : m2.blocks b2 = some blk2)
    (hnot_arr : ∀ el sz, ty.unqual ≠ .array el sz)
    (hin2 : Mem.inBounds blk2 off2 (sizeofTy tags ty) = true)
    (hal2 : ∀ al, al ∣ 8 → Mem.isAligned blk1 off1 al = true → Mem.isAligned blk2 off2 al = true)
    (hbytes : ∀ i < sizeofTy tags ty, blk2.bytes (off2.toInt.toNat + i) = blk1.bytes (off1.toInt.toNat + i))
    (hrd : Sem.readVal tags m1 b1 off1 ty = some v) :
    Sem.readVal tags m2 b2 off2 ty = some v := by
  have hk_div8 : ∀ k : IntKind, k.align ∣ 8 := fun k => by cases k <;> decide
  have hrb : ∀ n, n = sizeofTy tags ty → ∀ bs, m1.readBytes b1 off1 n = some bs → m2.readBytes b2 off2 n = some bs := by
    intro n hn bs h1; subst hn
    unfold Mem.readBytes at h1 ⊢
    rw [hb1] at h1; rw [hb2]
    by_cases hin1 : Mem.inBounds blk1 off1 (sizeofTy tags ty) = true
    · simp only [hin1, hin2, ↓reduceIte, bind, Option.bind, guard, Pure.pure] at h1 ⊢
      injection h1 with hbs; rw [← hbs]
      congr 1
      exact List.map_congr_left (fun i hi => hbytes i (List.mem_range.mp hi))
    · rw [Bool.not_eq_true] at hin1
      simp only [hin1, Bool.false_eq_true, ↓reduceIte, bind, Option.bind, guard] at h1
      cases h1
  have hsz_unq : sizeofTy tags ty.unqual = sizeofTy tags ty := sizeofTy_unqual tags ty
  unfold Sem.readVal at hrd ⊢
  rw [hb1] at hrd; rw [hb2]
  cases hu : ty.unqual with
  | array el sz => exact absurd hu (hnot_arr el sz)
  | «int» k =>
    rw [hu] at hrd; simp only [CTy.intKind?, CTy.unqual, bind, Option.bind, guard] at hrd ⊢
    cases ha1 : Mem.isAligned blk1 off1 k.align
    · simp [ha1] at hrd
    simp only [ha1, ↓reduceIte, hal2 k.align (hk_div8 k) ha1] at hrd ⊢
    cases h1 : m1.readBytes b1 off1 k.bytes with
    | none => simp [h1] at hrd
    | some bs =>
      rw [hrb k.bytes (by rw [← hsz_unq, hu, sizeofTy_int]) bs h1]
      simpa [h1] using hrd
  | enumTy nm isU =>
    rw [hu] at hrd; simp only [CTy.intKind?, CTy.unqual, bind, Option.bind, guard] at hrd ⊢
    cases ha1 : Mem.isAligned blk1 off1 (if isU then IntKind.u32 else IntKind.i32).align
    · simp [ha1] at hrd
    have ha2 : Mem.isAligned blk2 off2 (if isU then IntKind.u32 else IntKind.i32).align = true :=
      hal2 _ (hk_div8 _) ha1
    simp only [ha1, ha2, ↓reduceIte] at hrd ⊢
    cases h1 : m1.readBytes b1 off1 (if isU then IntKind.u32 else IntKind.i32).bytes with
    | none => simp [h1] at hrd
    | some bs =>
      rw [hrb (if isU then IntKind.u32 else IntKind.i32).bytes
        (by rw [← hsz_unq, hu]; cases isU <;> simp [sizeofTy, IntKind.bytes, IntKind.bits]) bs h1]
      simpa [h1] using hrd
  | ptr el =>
    rw [hu] at hrd; simp only [bind, Option.bind, guard] at hrd ⊢
    cases ha1 : Mem.isAligned blk1 off1 8
    · simp [ha1] at hrd
    simp only [ha1, ↓reduceIte, hal2 8 (by decide) ha1] at hrd ⊢
    cases h1 : m1.readBytes b1 off1 8 with
    | none => simp [h1] at hrd
    | some bs =>
      rw [hrb 8 (by rw [← hsz_unq, hu, sizeofTy_ptr]) bs h1]
      simpa [h1] using hrd
  | fnPtr rt ps va =>
    rw [hu] at hrd; simp only [bind, Option.bind, guard] at hrd ⊢
    cases ha1 : Mem.isAligned blk1 off1 8
    · simp [ha1] at hrd
    simp only [ha1, ↓reduceIte, hal2 8 (by decide) ha1] at hrd ⊢
    cases h1 : m1.readBytes b1 off1 8 with
    | none => simp [h1] at hrd
    | some bs =>
      rw [hrb 8 (by rw [← hsz_unq, hu]; simp [sizeofTy]) bs h1]
      simpa [h1] using hrd
  | bool =>
    rw [hu] at hrd; simp only [bind, Option.bind] at hrd ⊢
    cases h1 : m1.readBytes b1 off1 1 with
    | none => rw [h1] at hrd; cases hrd
    | some bs =>
      rw [hrb 1 (by rw [← hsz_unq, hu]; simp [sizeofTy, sizeofAux]) bs h1]
      rw [h1] at hrd; exact hrd
  | bitField base w sh =>
    rw [hu] at hrd
    cases hbu : base.unqual with
    | bool =>
      simp only [hbu] at hrd ⊢
      by_cases valid : sh < 8 ∧ 0 < w ∧ sh + w ≤ IntKind.u8.bits
      · simp only [valid, bind, Option.bind, guard] at hrd ⊢
        cases h1 : m1.readBytes b1 off1 ((sh + w + 7) / 8) with
        | none => simp [h1] at hrd
        | some bs =>
          rw [hrb ((sh + w + 7) / 8)
            (by rw [← hsz_unq, hu]; simp [sizeofTy, sizeofAux]) bs h1]
          simpa [h1] using hrd
      · simp [valid, guard, failure, bind, Option.bind] at hrd ⊢
    | «int» k =>
      simp only [hbu, CTy.intKind?] at hrd ⊢
      by_cases valid : sh < 8 ∧ 0 < w ∧ sh + w ≤ k.bits
      · simp only [valid, bind, Option.bind, guard] at hrd ⊢
        cases h1 : m1.readBytes b1 off1 ((sh + w + 7) / 8) with
        | none => simp [h1] at hrd
        | some bs =>
          rw [hrb ((sh + w + 7) / 8)
            (by rw [← hsz_unq, hu]; simp [sizeofTy, sizeofAux]) bs h1]
          simpa [h1] using hrd
      · simp [valid, guard, failure, bind, Option.bind] at hrd ⊢
    | enumTy _ isU =>
      simp only [hbu, CTy.intKind?] at hrd ⊢
      by_cases valid : sh < 8 ∧ 0 < w ∧ sh + w ≤ (if isU then IntKind.u32 else IntKind.i32).bits
      · simp only [valid, bind, Option.bind, guard] at hrd ⊢
        cases h1 : m1.readBytes b1 off1 ((sh + w + 7) / 8) with
        | none => simp [h1] at hrd
        | some bs =>
          rw [hrb ((sh + w + 7) / 8)
            (by rw [← hsz_unq, hu]; simp [sizeofTy, sizeofAux]) bs h1]
          simpa [h1] using hrd
      · simp [valid, guard, failure, bind, Option.bind] at hrd ⊢
    | _ => simp [hbu, CTy.intKind?] at hrd
  | vaList =>
    rw [hu] at hrd; simp only [bind, Option.bind] at hrd ⊢
    cases h1 : m1.readBytes b1 off1 (sizeofTy tags .vaList) with
    | none => rw [h1] at hrd; cases hrd
    | some bs =>
      rw [hrb (sizeofTy tags .vaList) (by rw [← hsz_unq, hu]) bs h1]
      rw [h1] at hrd; exact hrd
  | «void» => rw [hu] at hrd; simp at hrd
  | structTy _ => rw [hu] at hrd; simp at hrd
  | anonStruct _ => rw [hu] at hrd; simp at hrd
  | unionTy _ => rw [hu] at hrd; simp at hrd
  | anonUnion _ => rw [hu] at hrd; simp at hrd
  | typedef _ _ => rw [hu] at hrd; simp at hrd
  | const_ _ => rw [hu] at hrd; simp at hrd
  | flt fk =>
    rw [hu] at hrd; simp only [bind, Option.bind, guard] at hrd ⊢
    cases hik : Sem.fltIntKind? fk with
    | none => rw [hik] at hrd; simp at hrd
    | some ik =>
      rw [hik] at hrd
      cases ha1 : Mem.isAligned blk1 off1 ik.align
      · simp [ha1] at hrd
      simp only [ha1, ↓reduceIte, hal2 ik.align (hk_div8 ik) ha1] at hrd ⊢
      cases h1 : m1.readBytes b1 off1 ik.bytes with
      | none => simp [h1] at hrd
      | some bs =>
        rw [hrb ik.bytes (by rw [← hsz_unq, hu]; cases fk <;> simp [Sem.fltIntKind?] at hik <;> subst hik <;> simp [sizeofTy, sizeofAux] <;> rfl) bs h1]
        simpa [h1] using hrd
  | aligned _ _ | atomic _ | int128 _ | vector _ _ => rw [hu] at hrd; simp at hrd

/-- `readField?` on `inflate_state` is unchanged when bytes outside a given `[lo, hi)` are unchanged
and `fld`'s byte range is disjoint from `[lo, hi)`. -/
private theorem readField?_inflate_congr_outside
    {tags : TypeEnv} {m1 m2 : Mem} {stBid : BlockId} {blk1 blk2 : Block} {lo hi : Nat} {fld : String}
    (hok_i : StructLayoutOK tags inflateStateSchema)
    (hcomp_i : StructSchemaComplete tags inflateStateSchema)
    (hb1 : m1.blocks stBid = some blk1) (hb2 : m2.blocks stBid = some blk2)
    (hmeta : BlockMetaEq blk1 blk2)
    (hbytes : ∀ i, i < lo ∨ hi ≤ i → blk2.bytes i = blk1.bytes i)
    (hdisj : ∀ fd, inflateStateSchema.field? fld = some fd → fd.off + fd.sz ≤ lo ∨ hi ≤ fd.off) :
    readField? tags m2 (.ptr stBid 0) "inflate_state" fld =
      readField? tags m1 (.ptr stBid 0) "inflate_state" fld := by
  unfold readField?
  cases hfl : fieldLayout? tags (.structTy "inflate_state") fld with
  | none => rfl
  | some p =>
    obtain ⟨fd, hfd_mem, hfd_name, hfd_off, hfd_ty⟩ := hcomp_i fld p.1 p.2 hfl
    have hfd_lookup : inflateStateSchema.field? fld = some fd := by
      have := hok_i.field?_of_mem hfd_mem; rwa [hfd_name] at this
    have hd := hdisj fd hfd_lookup
    have hsz_eq : sizeofTy tags p.2 = fd.sz := by rw [← hfd_ty]; exact (hok_i.fieldSizesAligns fd hfd_mem).1
    have hfd_le : fd.off + fd.sz ≤ 8328 := by
      have := (hok_i.fieldMeta hfd_mem).2.1; simpa [inflateStateSchema] using this
    have hlim := blk1.sizeLt; rw [ptrDiffLimit_val] at hlim
    have hoff_eq : (Int64.ofInt ((0 : Int64).toInt + (p.1 : Int))).toInt.toNat = fd.off := by
      have h0 : (0 : Int64).toInt = 0 := by decide
      rw [h0, Int.zero_add, hfd_off, int64_ofInt_toInt (by omega) (by omega)]; omega
    dsimp only [bind, Option.bind]
    refine readVal_congr_bytes_same hb1 hb2 hmeta fun i hi_lt => ?_
    rw [hoff_eq]; rw [hsz_eq] at hi_lt
    exact hbytes (fd.off + i) (by omega)

/-- Direct `InflateStateInv` preservation when the new `mode` is non-code-table
(`16180 ≤ mode' ≤ 16211`, not in `{16197, 16198, 16199..16205}` — e.g. `SYNC = 16211` or `TYPE = 16191`),
so mode-dependent code-table / `lens` clauses are vacuous! -/
private theorem inflateStateInv_update_nonCodeMode
    {tags : TypeEnv} {gEnv : Env} {m m1 : Mem} {sb : BlockId} {soff : Int64}
    {iw : InflateWitness} {mode1 : Nat}
    (hiw : InflateStateInv tags gEnv m (.ptr sb soff) iw)
    (hmode1_f : readNatField? tags m1 (.ptr iw.stBid 0) "inflate_state" "mode" = some mode1)
    (hmode1_bd : 16180 < mode1 ∧ mode1 ≤ 16211)
    (hmode1_nc : mode1 ≠ 16197 ∧ mode1 ≠ 16198 ∧ ¬ (16199 ≤ mode1 ∧ mode1 ≤ 16205))
    (hsb_4 : ∀ fld ∈ (["state", "zalloc", "zfree", "opaque"] : List String),
      readField? tags m1 (.ptr sb soff) "z_stream_s" fld =
        readField? tags m (.ptr sb soff) "z_stream_s" fld)
    (hst_hrw : HeapRwBlock m1 iw.stBid 8328 8)
    (hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m1.blocks b = m.blocks b)
    (hwrap1 : ∃ wr, readIntField? tags m1 (.ptr iw.stBid 0) "inflate_state" "wrap" = some wr ∧
      0 ≤ wr ∧ wr ≤ 7 ∧ wr ≠ 4)
    (hflags1 : ∃ fl, readIntField? tags m1 (.ptr iw.stBid 0) "inflate_state" "flags" = some fl)
    (hhold_bits1 : ∃ hold bits,
      readNatField? tags m1 (.ptr iw.stBid 0) "inflate_state" "hold" = some hold ∧
      readNatField? tags m1 (.ptr iw.stBid 0) "inflate_state" "bits" = some bits ∧ bits ≤ 39)
    (hhave1 : ∃ hv, readNatField? tags m1 (.ptr iw.stBid 0) "inflate_state" "have" = some hv)
    (hwin1 : ∃ reqbits wbits wsize whave wnext wrap reqwrap,
      readNatField? tags m1 (.ptr iw.stBid 0) "inflate_state" "reqbits" = some reqbits ∧
      readNatField? tags m1 (.ptr iw.stBid 0) "inflate_state" "wbits" = some wbits ∧
      readNatField? tags m1 (.ptr iw.stBid 0) "inflate_state" "wsize" = some wsize ∧
      readNatField? tags m1 (.ptr iw.stBid 0) "inflate_state" "whave" = some whave ∧
      readNatField? tags m1 (.ptr iw.stBid 0) "inflate_state" "wnext" = some wnext ∧
      readIntField? tags m1 (.ptr iw.stBid 0) "inflate_state" "wrap" = some wrap ∧
      readIntField? tags m1 (.ptr iw.stBid 0) "inflate_state" "reqwrap" = some reqwrap ∧
      (reqbits = 0 ∨ (8 ≤ reqbits ∧ reqbits ≤ 15)) ∧
      (wbits = 0 ∨ (8 ≤ wbits ∧ wbits ≤ 15)) ∧
      (reqwrap = 0 → 8 ≤ reqbits) ∧
      (wrap = 0 → 8 ≤ wbits) ∧
      (16181 ≤ mode1 ∧ mode1 ≤ 16208 → 8 ≤ wbits) ∧
      match iw.win? with
      | none => readField? tags m1 (.ptr iw.stBid 0) "inflate_state" "window" = some .null ∧
          wsize = 0 ∧ whave = 0 ∧ wnext = 0
      | some wb => 8 ≤ wbits ∧ wbits ≤ 15 ∧
          readField? tags m1 (.ptr iw.stBid 0) "inflate_state" "window" = some (.ptr wb 0) ∧
          ∃ wblk, m1.blocks wb = some wblk ∧ wblk.kind = .heap ∧ wblk.perm = .rw ∧
            2 ^ wbits ≤ wblk.size ∧ 1 ≤ wblk.align ∧
            ((wsize = 0 ∧ whave = 0 ∧ wnext = 0) ∨
             (wsize = 2 ^ wbits ∧ whave ≤ wsize ∧ wnext < wsize ∧
               (whave < wsize → wnext = whave) ∧
               ∀ j < whave, ∃ u : UInt8, wblk.bytes j = .byte u)))
    (hunch_st : ∀ fld ∈ (["strm", "last", "reqwrap", "havedict", "dmax", "check", "total", "head",
      "length", "offset", "extra", "lenbits", "distbits", "ncode", "nlen", "ndist",
      "sane", "back", "was", "next", "lencode", "distcode"] : List String),
      readField? tags m1 (.ptr iw.stBid 0) "inflate_state" fld =
        readField? tags m (.ptr iw.stBid 0) "inflate_state" fld) :
    InflateStateInv tags gEnv m1 (.ptr sb soff) iw := by
  rcases hiw with ⟨_, hdisj, hs_st, hs_za, hs_zf, hs_op, hstrm, _, hlast, _, hreqw,
    hhd, _, hdmax, hcheck, htotal, hhead, _, hrest, hnext, hlcdc, _⟩
  have hun : ∀ fld ∈ (["strm", "last", "reqwrap", "havedict", "dmax", "check", "total", "head",
      "length", "offset", "extra", "lenbits", "distbits", "ncode", "nlen", "ndist",
      "sane", "back", "was", "next", "lencode", "distcode"] : List String),
      readNatField? tags m1 (.ptr iw.stBid 0) "inflate_state" fld =
        readNatField? tags m (.ptr iw.stBid 0) "inflate_state" fld := by
    intro fld hm; unfold readNatField?; rw [hunch_st fld hm]
  have hui : ∀ fld ∈ (["strm", "last", "reqwrap", "havedict", "dmax", "check", "total", "head",
      "length", "offset", "extra", "lenbits", "distbits", "ncode", "nlen", "ndist",
      "sane", "back", "was", "next", "lencode", "distcode"] : List String),
      readIntField? tags m1 (.ptr iw.stBid 0) "inflate_state" fld =
        readIntField? tags m (.ptr iw.stBid 0) "inflate_state" fld := by
    intro fld hm; unfold readIntField?; rw [hunch_st fld hm]
  rcases hhold_bits1 with ⟨hold1, bits1, hhold1, hbits1, hbits1_le⟩
  rcases hhave1 with ⟨hv1, hhv1⟩
  rcases hrest with ⟨_, _, le, off, ex, lb, db, nc, nl, nd, _, sn, bk, was,
    _, _, _, r1, r2, r3, r4, r5, r6, r7, r8, _, r10, hsn1, r11, hbk1, hbk2, r12⟩
  rcases hwin1 with ⟨rb, wb, ws, wh, wn, wr, rw_, w1, w2, w3, w4, w5, w6, w7, c1, c2, c3, c4, c5, wm⟩
  refine ⟨hst_hrw, hdisj,
    (hsb_4 "state" (by decide)).trans hs_st,
    (hsb_4 "zalloc" (by decide)).trans hs_za,
    (hsb_4 "zfree" (by decide)).trans hs_zf,
    by simpa [hsb_4 "opaque" (by decide)] using hs_op,
    (hunch_st "strm" (by decide)).trans hstrm,
    ⟨mode1, hmode1_f, Nat.le_of_lt hmode1_bd.1, hmode1_bd.2, fun h => absurd h (by omega)⟩,
    by simpa [hui "last" (by decide)] using hlast,
    hwrap1,
    by simpa [hui "reqwrap" (by decide)] using hreqw,
    by simpa [hui "havedict" (by decide)] using hhd,
    hflags1,
    by simpa [hun "dmax" (by decide)] using hdmax,
    by simpa [hun "check" (by decide)] using hcheck,
    by simpa [hun "total" (by decide)] using htotal,
    by simpa [hunch_st "head" (by decide)] using hhead,
    ⟨rb, wb, ws, wh, wn, wr, rw_, mode1, w1, w2, w3, w4, w5, w6, w7, hmode1_f, c1, c2, c3, c4, c5, wm⟩,
    ⟨hold1, bits1, le, off, ex, lb, db, nc, nl, nd, hv1, sn, bk, was,
      hhold1, hbits1, hbits1_le,
      (hun "length" (by decide)).trans r1, (hun "offset" (by decide)).trans r2,
      (hun "extra" (by decide)).trans r3, (hun "lenbits" (by decide)).trans r4,
      (hun "distbits" (by decide)).trans r5, (hun "ncode" (by decide)).trans r6,
      (hun "nlen" (by decide)).trans r7, (hun "ndist" (by decide)).trans r8,
      hhv1, (hui "sane" (by decide)).trans r10, hsn1,
      (hui "back" (by decide)).trans r11, hbk1, hbk2,
      (hun "was" (by decide)).trans r12⟩,
    by simpa [hunch_st "next" (by decide)] using hnext,
    ?_, ?_⟩
  · rcases hlcdc with ⟨lc, dc, hlc, hdc, hdisj_cd⟩
    refine ⟨lc, dc, (hunch_st "lencode" (by decide)).trans hlc,
      (hunch_st "distcode" (by decide)).trans hdc, hdisj_cd.imp id
        fun ⟨blf, blklf, bdf, blkdf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ =>
          ⟨blf, blklf, bdf, blkdf, h1, (hroG blf blklf h2 h3 h4).trans h2, h3, h4, h5,
            h6, (hroG bdf blkdf h7 h8 h9).trans h7, h8, h9, h10⟩⟩
  · intro m_cur hm_cur
    have : m_cur = mode1 := Option.some.inj (hm_cur.symm.trans hmode1_f)
    subst this
    exact ⟨fun h97 => absurd h97 hmode1_nc.1, fun h98 => absurd h98 hmode1_nc.2.1,
      fun h99 => absurd h99 hmode1_nc.2.2⟩

/-! ## 1. `inflateSync` (`ContractSafe`) -/

def InflateSyncPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr, args = [strmPtr] ∧
    (strmPtr = .null ∨
     ∃ sb soff iw ti to_ nextIn availIn,
       strmPtr = .ptr sb soff ∧
       TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
       InflateStateInv prog.tags gEnv m strmPtr iw ∧
       sb ∉ iw.ownedList ∧ HeapBlocksFreshFromLib m0 os0 iw.ownedList ∧
       readNatField? prog.tags m strmPtr "z_stream_s" "total_in" = some ti ∧
       readNatField? prog.tags m strmPtr "z_stream_s" "total_out" = some to_ ∧
       readField? prog.tags m strmPtr "z_stream_s" "next_in" = some nextIn ∧
       (nextIn = .null ∨ ∃ ib ioff, nextIn = .ptr ib ioff) ∧
       readNatField? prog.tags m strmPtr "z_stream_s" "avail_in" = some availIn ∧
       (availIn = 0 ∨ (Readable m nextIn availIn ∧
         DisjointFrom nextIn (fun b => b ∈ iw.ownedList ∨ b = sb))))

def InflateSyncPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr r, args = [strmPtr] ∧ ret = .int .i32 r ∧
    (MemBlocksUnchanged m m' ∨
     ∃ sb soff iw iw' freed, strmPtr = .ptr sb soff ∧
       InflateStateInv prog.tags gEnv m strmPtr iw ∧
       InflateStateInv prog.tags gEnv m' strmPtr iw' ∧
       iw'.stBid = iw.stBid ∧
       (∀ b ∈ iw'.ownedList, b ∈ iw.ownedList) ∧
       (∀ b, freed b → b ∈ iw.ownedList) ∧
       (∀ b ∈ iw.ownedList, freed b ∨ b ∈ iw'.ownedList) ∧
       LocalEffect m m' os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
         (fun b => b = iw.stBid) (fun _ => False) freed)

private def inflateSyncAnn : AnnStmt :=
  let Inv : SymState → Nat → SymState → Prop := fun s0 n s1 =>
    s1.os = s0.os ∧ s1.stack = s0.stack ∧
    ∃ (stBid bufBid : BlockId) (strmV : Val) (strmTy : CTy) (lenNat bitsNat : Nat) (holdBv : BV64) (bufBlk : Block),
      s0.stack = [("buf", bufBid, .array (.int .u8) (some 4))] ∧
      s0.regs = [("state", .ptr stBid 0, .ptr (.structTy "inflate_state")),
        ("out", .undef, .int .u64), ("in", .undef, .int .u64),
        ("flags", .undef, .int .i32), ("len", .int .u32 0, .int .u32),
        ("strm", strmV, strmTy)] ∧
      s1.regs = [("state", .ptr stBid 0, .ptr (.structTy "inflate_state")),
        ("out", .undef, .int .u64), ("in", .undef, .int .u64),
        ("flags", .undef, .int .i32), ("len", .int .u32 (BitVec.ofNat IntKind.u32.bits lenNat), .int .u32),
        ("strm", strmV, strmTy)] ∧
      bufBid ≠ stBid ∧
      s1.mem.blocks bufBid = some bufBlk ∧ bufBlk.kind = .stack ∧ bufBlk.perm = .rw ∧ bufBlk.size = 4 ∧
      (∀ b0, s0.mem.blocks bufBid = some b0 → BlockMetaEq b0 bufBlk) ∧
      (∀ j < lenNat, ∃ u : UInt8, bufBlk.bytes j = .byte u) ∧
      lenNat + bitsNat / 8 ≤ 4 ∧ bitsNat % 8 = 0 ∧ bitsNat ≤ 32 ∧
      n = bitsNat ∧
      s0.mem.nextBlock ≤ s1.mem.nextBlock ∧
      (∀ x, x ≠ stBid → x ≠ bufBid → s1.mem.blocks x = s0.mem.blocks x) ∧
      (∀ st0, s0.mem.blocks stBid = some st0 → ∃ st1, s1.mem.blocks stBid = some st1 ∧
        BlockMetaEq st0 st1 ∧
        (∀ i, i < 96 ∨ 108 ≤ i → st1.bytes i = st0.bytes i)) ∧
      (∃ st1, s1.mem.blocks stBid = some st1 ∧
        Sem.readVal (progOfTUs Zlib.allFiles).tags s1.mem stBid (Int64.ofInt 96) (.int .u64) = some (.int .u64 holdBv) ∧
        Sem.readVal (progOfTUs Zlib.allFiles).tags s1.mem stBid (Int64.ofInt 104) (.int .u32) =
          some (.int .u32 (BitVec.ofNat IntKind.u32.bits bitsNat)))
  let meas : SymState → Nat := fun s =>
    match s.regs.lookup "state" with
    | some (.ptr stBid 0, _) =>
      match Sem.readVal (progOfTUs Zlib.allFiles).tags s.mem stBid (Int64.ofInt 104) (.int .u32) with
      | some (.int .u32 b) => b.toNat
      | _ => 0
    | _ => 0
  annotateCStmt { stkVars := ["buf"], loops := fun | 0 => some ⟨Inv, meas⟩ | _ => none } inflateTU_fn_inflateSync.body

private theorem inflateSyncAnn_erase :
    inflateSyncAnn.erase = inflateTU_fn_inflateSync.body := by
  unfold inflateSyncAnn
  exact erase_annotateCStmt _ inflateTU_fn_inflateSync.body

private noncomputable def inflateSyncSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
      (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
        (inflateStateCheckSpec h userExt).spec)
      (syncsearch_frozenSpec h userExt).spec)
    (inflateReset_frozenSpec h userExt).spec

private theorem wrap_bitAnd_not4 {w : BV32} (hlo : 0 ≤ w.toInt) (hhi : w.toInt ≤ 7) (hne4 : w.toInt ≠ 4) :
    let w' : BV32 := w &&& ~~~(BitVec.ofInt IntKind.i32.bits 4)
    0 ≤ w'.toInt ∧ w'.toInt ≤ 7 ∧ w'.toInt ≠ 4 := by
  have hw_cases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by
    have : w.toInt = 0 ∨ w.toInt = 1 ∨ w.toInt = 2 ∨ w.toInt = 3 ∨ w.toInt = 5 ∨ w.toInt = 6 ∨ w.toInt = 7 := by omega
    rcases this with h | h | h | h | h | h | h <;>
    · first | left; exact BitVec.eq_of_toInt_eq h
            | right; left; exact BitVec.eq_of_toInt_eq h
            | right; right; left; exact BitVec.eq_of_toInt_eq h
            | right; right; right; left; exact BitVec.eq_of_toInt_eq h
            | right; right; right; right; left; exact BitVec.eq_of_toInt_eq h
            | right; right; right; right; right; left; exact BitVec.eq_of_toInt_eq h
            | right; right; right; right; right; right; exact BitVec.eq_of_toInt_eq h
  rcases hw_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem inflateSync_mid_inv
    {tags : TypeEnv} {gEnv : Env} {m m1 : Mem} {sb : BlockId} {soff : Int64}
    {iw : InflateWitness} {hold1 bits1 have1 : Nat}
    (hiw : InflateStateInv tags gEnv m (.ptr sb soff) iw)
    (hmode1_f : readNatField? tags m1 (.ptr iw.stBid 0) "inflate_state" "mode" = some 16211)
    (hhold1_f : readNatField? tags m1 (.ptr iw.stBid 0) "inflate_state" "hold" = some hold1)
    (hbits1_f : readNatField? tags m1 (.ptr iw.stBid 0) "inflate_state" "bits" = some bits1)
    (hbits1_le : bits1 ≤ 39)
    (hhave1_f : readNatField? tags m1 (.ptr iw.stBid 0) "inflate_state" "have" = some have1)
    (hsb_4 : ∀ fld ∈ (["state", "zalloc", "zfree", "opaque"] : List String),
      readField? tags m1 (.ptr sb soff) "z_stream_s" fld =
        readField? tags m (.ptr sb soff) "z_stream_s" fld)
    (hst_hrw : HeapRwBlock m1 iw.stBid 8328 8)
    (hoth_win : ∀ wb, iw.win? = some wb → m1.blocks wb = m.blocks wb)
    (hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m1.blocks b = m.blocks b)
    (hoth_st : ∀ fld, fld ∉ (["mode", "hold", "bits", "have"] : List String) →
      readField? tags m1 (.ptr iw.stBid 0) "inflate_state" fld =
        readField? tags m (.ptr iw.stBid 0) "inflate_state" fld) :
    InflateStateInv tags gEnv m1 (.ptr sb soff) iw := by
  have hun : ∀ fld, fld ∉ (["mode", "hold", "bits", "have"] : List String) →
      readNatField? tags m1 (.ptr iw.stBid 0) "inflate_state" fld =
        readNatField? tags m (.ptr iw.stBid 0) "inflate_state" fld := by
    intro fld hn; unfold readNatField?; rw [hoth_st fld hn]
  have hui : ∀ fld, fld ∉ (["mode", "hold", "bits", "have"] : List String) →
      readIntField? tags m1 (.ptr iw.stBid 0) "inflate_state" fld =
        readIntField? tags m (.ptr iw.stBid 0) "inflate_state" fld := by
    intro fld hn; unfold readIntField?; rw [hoth_st fld hn]
  refine inflateStateInv_update_nonCodeMode hiw hmode1_f (by omega) (by omega) hsb_4 hst_hrw hroG
    (by simpa [hui "wrap" (by decide)] using hiw.2.2.2.2.2.2.2.2.2.1)
    (by simpa [hui "flags" (by decide)] using hiw.2.2.2.2.2.2.2.2.2.2.2.2.1)
    ⟨hold1, bits1, hhold1_f, hbits1_f, hbits1_le⟩
    ⟨have1, hhave1_f⟩ ?_
    (fun fld hm => hoth_st fld (by
      intro hbad; simp only [List.mem_cons, List.not_mem_nil, or_false] at hbad
      rcases hbad with rfl | rfl | rfl | rfl <;> simp at hm))
  rcases hiw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
    ⟨rb, wb, ws, wh, wn, wr, rw_, _, f1, f2, f3, f4, f5, f6, f7, _, b1, b2, b3, b4, _, hwm⟩
  refine ⟨rb, wb, ws, wh, wn, wr, rw_,
    (hun "reqbits" (by decide)).trans f1, (hun "wbits" (by decide)).trans f2,
    (hun "wsize" (by decide)).trans f3, (hun "whave" (by decide)).trans f4,
    (hun "wnext" (by decide)).trans f5, (hui "wrap" (by decide)).trans f6,
    (hui "reqwrap" (by decide)).trans f7, b1, b2, b3, b4, by omega, ?_⟩
  cases hw : iw.win? with
  | none => rw [hw] at hwm; exact ⟨(hoth_st "window" (by decide)).trans hwm.1, hwm.2⟩
  | some wbid =>
    rw [hw] at hwm; rcases hwm with ⟨c1, c2, hwf, wblk, hmwb, rest⟩
    exact ⟨c1, c2, (hoth_st "window" (by decide)).trans hwf, wblk, (hoth_win wbid hw).trans hmwb, rest⟩

private theorem inflateSync_end_inv
    {tags : TypeEnv} {gEnv : Env} {m m1 : Mem} {sb : BlockId} {soff : Int64}
    {iw : InflateWitness} {flags1 wrap1 : Int} {wbits1 : Nat}
    (hiw : InflateStateInv tags gEnv m (.ptr sb soff) iw)
    (hmode1_f : readNatField? tags m1 (.ptr iw.stBid 0) "inflate_state" "mode" = some 16191)
    (hflags1_f : readIntField? tags m1 (.ptr iw.stBid 0) "inflate_state" "flags" = some flags1)
    (hwrap1_f : readIntField? tags m1 (.ptr iw.stBid 0) "inflate_state" "wrap" = some wrap1)
    (hwrap1_bd : 0 ≤ wrap1 ∧ wrap1 ≤ 7 ∧ wrap1 ≠ 4)
    (hwbits1_f : readNatField? tags m1 (.ptr iw.stBid 0) "inflate_state" "wbits" = some wbits1)
    (hwbits1_bd : 8 ≤ wbits1 ∧ wbits1 ≤ 15)
    (hwbits_win : ∀ wb, iw.win? = some wb →
      readNatField? tags m1 (.ptr iw.stBid 0) "inflate_state" "wbits" =
        readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "wbits")
    (hsb_4 : ∀ fld ∈ (["state", "zalloc", "zfree", "opaque"] : List String),
      readField? tags m1 (.ptr sb soff) "z_stream_s" fld =
        readField? tags m (.ptr sb soff) "z_stream_s" fld)
    (hst_hrw : HeapRwBlock m1 iw.stBid 8328 8)
    (hoth_win : ∀ wb, iw.win? = some wb → m1.blocks wb = m.blocks wb)
    (hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m1.blocks b = m.blocks b)
    (hoth_st : ∀ fld, fld ∉ (["mode", "flags", "wrap", "wbits"] : List String) →
      readField? tags m1 (.ptr iw.stBid 0) "inflate_state" fld =
        readField? tags m (.ptr iw.stBid 0) "inflate_state" fld) :
    InflateStateInv tags gEnv m1 (.ptr sb soff) iw := by
  have hun : ∀ fld, fld ∉ (["mode", "flags", "wrap", "wbits"] : List String) →
      readNatField? tags m1 (.ptr iw.stBid 0) "inflate_state" fld =
        readNatField? tags m (.ptr iw.stBid 0) "inflate_state" fld := by
    intro fld hn; unfold readNatField?; rw [hoth_st fld hn]
  have hui : ∀ fld, fld ∉ (["mode", "flags", "wrap", "wbits"] : List String) →
      readIntField? tags m1 (.ptr iw.stBid 0) "inflate_state" fld =
        readIntField? tags m (.ptr iw.stBid 0) "inflate_state" fld := by
    intro fld hn; unfold readIntField?; rw [hoth_st fld hn]
  rcases hiw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
    ⟨hold0, bits0, _, _, _, _, _, _, _, _, hv0, _, _, _, hhold0, hbits0, hbits_le0, _, _, _, _, _, _, _, _, hhv0, _⟩
  refine inflateStateInv_update_nonCodeMode hiw hmode1_f (by omega) (by omega) hsb_4 hst_hrw hroG
    ⟨wrap1, hwrap1_f, hwrap1_bd⟩ ⟨flags1, hflags1_f⟩
    ⟨hold0, bits0, (hun "hold" (by decide)).trans hhold0, (hun "bits" (by decide)).trans hbits0, hbits_le0⟩
    ⟨hv0, (hun "have" (by decide)).trans hhv0⟩ ?_
    (fun fld hm => hoth_st fld (by
      intro hbad; simp only [List.mem_cons, List.not_mem_nil, or_false] at hbad
      rcases hbad with rfl | rfl | rfl | rfl <;> simp at hm))
  rcases hiw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
    ⟨rb, wb0, ws, wh, wn, _, rw_, _, f1, f2, f3, f4, f5, _, f7, _, b1, _, b3, _, _, hwm⟩
  refine ⟨rb, wbits1, ws, wh, wn, wrap1, rw_,
    (hun "reqbits" (by decide)).trans f1, hwbits1_f,
    (hun "wsize" (by decide)).trans f3, (hun "whave" (by decide)).trans f4,
    (hun "wnext" (by decide)).trans f5, hwrap1_f,
    (hui "reqwrap" (by decide)).trans f7, b1, Or.inr hwbits1_bd, b3, fun _ => hwbits1_bd.1, fun _ => hwbits1_bd.1, ?_⟩
  cases hw : iw.win? with
  | none => rw [hw] at hwm; exact ⟨(hoth_st "window" (by decide)).trans hwm.1, hwm.2⟩
  | some wbid =>
    rw [hw] at hwm; rcases hwm with ⟨_, _, hwf, wblk, hmwb, hwk, hwp, hwsz, hwal, hrest⟩
    have hwb_eq : wbits1 = wb0 := Option.some.inj (hwbits1_f.symm.trans ((hwbits_win wbid hw).trans f2))
    subst hwb_eq
    exact ⟨hwbits1_bd.1, hwbits1_bd.2, (hoth_st "window" (by decide)).trans hwf,
      wblk, (hoth_win wbid hw).trans hmwb, hwk, hwp, hwsz, hwal, hrest⟩

private def inflateSyncStage2Stmts : List AnnStmt :=
  match inflateSyncAnn with
  | .block (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest) => rest
  | _ => []

set_option maxHeartbeats 1600000 in
private theorem inflateSync_stage2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {m m_buf mem2 : Mem} {os : OSState} {bufBid sb : BlockId} {soff : Int64} {iw : InflateWitness}
    {ti0 to0 availIn0 hold2 bits2 have2 : Nat} {nextIn0 lenV2 : Val} {sblk0 : Block} {k : ContPost}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hslot_buf : StackSlotExt [bufBid] m m_buf)
    (hbuf_blk0 : ∃ bblk, m_buf.blocks bufBid = some bblk ∧ bblk.kind = .stack ∧ bblk.perm = .rw ∧ bblk.size = 4)
    (hiw : InflateStateInv prog.tags gEnv m (.ptr sb soff) iw)
    (hiw_buf : InflateStateInv prog.tags gEnv m_buf (.ptr sb soff) iw)
    (hsb_not_own : sb ∉ iw.ownedList)
    (hfresh : HeapBlocksFreshFromLib m0 os0 iw.ownedList)
    (hsb0 : m.blocks sb = some sblk0)
    (hsb_not_buf : sb ∉ [bufBid])
    (hsb_ne_buf : sb ≠ bufBid)
    (hne_sb_st : sb ≠ iw.stBid)
    (hti0 : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "total_in" = some ti0)
    (hto0 : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "total_out" = some to0)
    (hni0 : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nextIn0)
    (hni0_ok : nextIn0 = .null ∨ ∃ ib ioff, nextIn0 = .ptr ib ioff)
    (hai0 : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some availIn0)
    (hai0_ok : availIn0 = 0 ∨ Readable m nextIn0 availIn0 ∧ DisjointFrom nextIn0 (fun b => b ∈ iw.ownedList ∨ b = sb))
    (hbits2_le : bits2 ≤ 39)
    (hiw2 : InflateStateInv prog.tags gEnv mem2 (.ptr sb soff) iw)
    (hlib2 : LibGlobalsOk prog gEnv m0 os0 mem2 os)
    (htc2 : TypedCell prog.tags mem2 (.ptr sb soff) (.structTy "z_stream_s"))
    (hmode2_f : readNatField? prog.tags mem2 (.ptr iw.stBid 0) "inflate_state" "mode" = some 16211)
    (hhold2_f : readNatField? prog.tags mem2 (.ptr iw.stBid 0) "inflate_state" "hold" = some hold2)
    (hbits2_f : readNatField? prog.tags mem2 (.ptr iw.stBid 0) "inflate_state" "bits" = some bits2)
    (hhave2_f : readNatField? prog.tags mem2 (.ptr iw.stBid 0) "inflate_state" "have" = some have2)
    (heff2 : LocalEffect m_buf mem2 os os [] (fun b => b = iw.stBid ∨ b = bufBid) (fun _ => False) (fun _ => False))
    (hk_ret : k.onReturn = fun rv m' os' => InflateSyncPost prog gEnv m0 os0 m os [.ptr sb soff] rv m' os') :
    vcStmtListGen true prog zlibPointerConfig (inflateSyncSpecs h userExt).toContracts gEnv (.int .i32) k
      { regs := [("state", .ptr iw.stBid 0, .ptr (.structTy "inflate_state")),
          ("out", .undef, .int .u64), ("in", .undef, .int .u64),
          ("flags", .undef, .int .i32), ("len", lenV2, .int .u32),
          ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))],
        stack := [("buf", bufBid, .array (.int .u8) (some 4))], mem := mem2, os := os }
      inflateSyncStage2Stmts := by
  let fss_f := syncsearch_frozenSpec h userExt
  let frst_f := inflateReset_frozenSpec h userExt
  let fss := fss_f.spec
  let frst := frst_f.spec
  have hsym_ss : fss.sym = "syncsearch" := fss_f.sym_eq
  have hsym_rst : frst.sym = "inflateReset" := frst_f.sym_eq
  have hctr_rst : (inflateSyncSpecs h userExt).toContracts "inflateReset" = some frst.toCallContract := by
    dsimp only [inflateSyncSpecs]; rw [SpecEnv.toContracts_apply, ← hsym_rst, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_ss : (inflateSyncSpecs h userExt).toContracts "syncsearch" = some fss.toCallContract := by
    dsimp only [inflateSyncSpecs]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_rst]; decide),
        ← hsym_ss, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hok_s := zStreamLayoutOK_of_init h
  have hok_i := inflateStateLayoutOK_of_init h
  have hcomp_s := zStreamSchemaComplete_of_init h
  have hcomp_i := inflateStateSchemaComplete_of_init h
  have hfl_ai : fieldLayout? prog.tags (.structTy "z_stream_s") "avail_in" = some (8, .typedef "uInt" (.int .u32)) :=
    hok_s.fieldLayoutSome ⟨"avail_in", 8, .typedef "uInt" (.int .u32), 4, 4⟩
      (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? "avail_in" = some _)).1
  dsimp only [inflateSyncStage2Stmts, inflateSyncAnn, inflateTU_fn_inflateSync, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.map]
  try simp only [List.contains_cons, List.contains_nil, List.any_cons, List.any_nil,
    Bool.or_false, Bool.or_eq_true, or_self, string_beq_eq_decide, decide_eq_true_eq,
    String.reduceEq, ↓reduceIte]
  have hsb_eq2 : mem2.blocks sb = m.blocks sb :=
    (heff2.2.2.1 sb (by simp [hslot_buf.blocks_eq_of_some hsb0]) (touchesBlock_nil sb)
      (fun h => h.elim hne_sb_st hsb_ne_buf) id).trans (hslot_buf.agree sb hsb_not_buf)
  have hni2 : readField? prog.tags mem2 (.ptr sb soff) "z_stream_s" "next_in" = some nextIn0 :=
    (readField?_congr_block prog.tags hsb_eq2).trans hni0
  have hai2 : readNatField? prog.tags mem2 (.ptr sb soff) "z_stream_s" "avail_in" = some availIn0 :=
    (readNatField?_congr_block prog.tags hsb_eq2).trans hai0
  have hti2 : readNatField? prog.tags mem2 (.ptr sb soff) "z_stream_s" "total_in" = some ti0 :=
    (readNatField?_congr_block prog.tags hsb_eq2).trans hti0
  have hto2 : readNatField? prog.tags mem2 (.ptr sb soff) "z_stream_s" "total_out" = some to0 :=
    (readNatField?_congr_block prog.tags hsb_eq2).trans hto0
  -- 5. `len = syncsearch(&(state->have), strm->next_in, strm->avail_in);`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte, vcDiscardAssignVarCont_some]
  rw [vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_syncsearch ?_
  dsimp only [CTy.unqual]
  change match (inflateSyncSpecs h userExt).toContracts "syncsearch" with | none => False | some spec => _
  rw [hctr_ss]; dsimp only [CallSpec.toCallContract]
  refine ⟨fss_f.sym_eq.symm, fss_f.retTy_eq.symm, by rw [fss_f.paramTys_eq], fss_f.variadic_eq.symm, ?_⟩
  unfold vcCallArgs
  rw [vcExprR_addrOf_mk, vcExprL_paren_mk, vcExprL_arrow_mk]; vc_steps
  have hfl_have : fieldLayout? prog.tags (.structTy "inflate_state") "have" = some (156, .int .u32) :=
    hok_i.fieldLayoutSome ⟨"have", 156, .int .u32, 4, 4⟩
      (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? "have" = some _)).1
  rw [hfl_have]; dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual]
  try simp only [bv_toInt_zero, Int.zero_add]
  unfold vcCallArgs
  refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
    (by zlib_schema_field_tac) (by decide) hni2 ?_
  unfold vcCallArgs
  obtain ⟨hav2_lt, hai2_rv⟩ := readVal_u32_of_readNatField?_schema hok_s rfl (by zlib_schema_field_tac) rfl hai2
  refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
    (by zlib_schema_field_tac) (by decide) (by
      unfold readField?; rw [hfl_ai]; simpa [bind, Option.bind] using hai2_rv) ?_
  dsimp only [List.append_assoc, List.cons_append, List.nil_append, CTy.decay]
  rw [show Int64.ofInt ((0 : Int64).toInt + (156 : Nat)) = Int64.ofInt 156 from rfl]
  have hco_ss : Sem.coerceCallArgs mem2 fss.paramTys fss.variadic
      [(.ptr iw.stBid (Int64.ofInt 156), .ptr (.int .u32)),
       (nextIn0, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))),
       (.int .u32 (BitVec.ofNat IntKind.u32.bits availIn0), .int .u32)] =
      some [.ptr iw.stBid (Int64.ofInt 156), nextIn0, .int .u32 (BitVec.ofNat IntKind.u32.bits availIn0)] := by
    rw [fss_f.paramTys_eq, fss_f.variadic_eq]
    rcases hni0_ok with rfl | ⟨ib, ioff, rfl⟩ <;>
      simp [inflateTU_fn_syncsearch, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
        IntKind.signed, Sem.ofIntCast] <;>
      (dsimp only [IntKind.bits]; rw [Int.emod_eq_of_lt (by omega) (by omega), BitVec.ofInt_natCast])
  rw [hco_ss]; dsimp only; rw [fss_f.pre_eq]
  obtain ⟨hhv2_lt, hhv2_rv⟩ := readVal_u32_of_readNatField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hhave2_f
  have htc_have2 : TypedCell prog.tags mem2 (.ptr iw.stBid (Int64.ofInt 156)) (.int .u32) := by
    obtain ⟨st2_b, hst2_b, _, hst2_p, hst2_sz, _⟩ := hiw2.1
    have hst2_sa := hiw2.to_structAt_empty h
    have hal4 : Mem.isAligned st2_b (Int64.ofInt 156) 4 = true := by
      rcases hst2_sa.cell with ⟨sb', hsb', _, _, hal8⟩
      rw [hst2_b] at hsb'; cases hsb'
      have hbase := isAligned_iff.mp hal8
      dsimp only [inflateStateSchema] at hbase
      have h0z : (0 : Int64).toInt.toNat = 0 := rfl
      rw [h0z, Nat.add_zero] at hbase
      rw [isAligned_iff, int64_ofInt_toInt (by decide) (by decide)]
      exact ⟨by omega, by decide, by omega⟩
    refine ⟨iw.stBid, Int64.ofInt 156, st2_b, rfl, hst2_b, hst2_p, ?_, ?_⟩
    · rw [inBounds_iff, sizeofTy_int, int64_ofInt_toInt (by decide) (by decide)]
      dsimp only [IntKind.bytes, IntKind.bits]; omega
    · simpa [alignofTy_int, IntKind.align, IntKind.bytes, IntKind.bits] using hal4
  have hss_pre2 : SyncsearchPre prog gEnv m0 os0 mem2 os
      [.ptr iw.stBid (Int64.ofInt 156), nextIn0, .int .u32 (BitVec.ofNat IntKind.u32.bits availIn0)] := by
    refine ⟨hlib2, .ptr iw.stBid (Int64.ofInt 156), nextIn0, BitVec.ofNat IntKind.u32.bits availIn0,
      BitVec.ofNat IntKind.u32.bits have2, rfl, htc_have2, ⟨iw.stBid, Int64.ofInt 156, rfl, hhv2_rv⟩, ?_⟩
    rcases hai0_ok with h0 | ⟨hrd0, hdisj0⟩
    · left; simp [h0]
    · right
      rcases hrd0 with ⟨ib, ioff, iblk, rfl, hib0, hin0, hconcr0⟩
      have hne_ib_st : ib ≠ iw.stBid := fun heq => hdisj0 ib rfl (Or.inl (heq ▸ by simp [InflateWitness.ownedList]))
      have hne_ib_buf : ib ≠ bufBid := fun heq => hslot_buf.not_mem_of_some hib0 (by simp [heq])
      have hib2 : mem2.blocks ib = some iblk :=
        (heff2.2.2.1 ib (by simp [hslot_buf.blocks_eq_of_some hib0]) (touchesBlock_nil ib)
          (fun h => h.elim hne_ib_st hne_ib_buf) id).trans (hslot_buf.blocks_eq_of_some hib0)
      have hav2_bv_nat : (BitVec.ofNat IntKind.u32.bits availIn0).toNat = availIn0 := by
        dsimp only [IntKind.bits]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hav2_lt]
      refine ⟨⟨ib, ioff, iblk, rfl, hib2, by rwa [hav2_bv_nat], by rwa [hav2_bv_nat]⟩,
        by simp [PtrBlock, hne_ib_st]⟩
  refine ⟨hss_pre2, ?_⟩
  intro rv_ss m3 os3 hpo_ss2
  rw [fss_f.post_eq] at hpo_ss2
  rcases hpo_ss2 with ⟨⟨hos3, hlib3, _, _, avail_bv, hb3, hoff3, have3_bv, len_ss, hargs3, hpt3, rfl, hlen_le,
    hhave3_rv, _, _, _, _⟩, hb3', hoff3', hhd3, heff3⟩
  subst os3
  injection hargs3 with h1 htl1; rw [hpt3] at h1; injection h1 with h2 h3; subst h2 h3
  injection htl1 with _ htl2; injection htl2 with h3 _; injection h3 with _ hav_eq; subst avail_bv
  simp only [List.head?_cons, Option.some.injEq] at hhd3; injection hhd3 with h2 h3; subst h2 h3
  have heff3_mb : LocalEffect mem2 m3 os os [] (fun b => b = iw.stBid ∨ b = bufBid) (fun _ => False) (fun _ => False) :=
    le_widen heff3 (fun r hr => by simp at hr; subst hr; exact Or.inr (Or.inl rfl))
      (fun _ h => False.elim h)
  have heff23 : LocalEffect m_buf m3 os os [] (fun b => b = iw.stBid ∨ b = bufBid) (fun _ => False) (fun _ => False) :=
    heff2.trans_same heff3_mb
  -- Preserve `InflateStateInv` across `syncsearch` (`m3`)
  have hst3_hrw : HeapRwBlock m3 iw.stBid 8328 8 := by
    obtain ⟨st2_b, hst2_b, hst2_k, hst2_p, hst2_sz, hst2_al⟩ := hiw2.1
    obtain ⟨st3_b, hst3_b, hmeta3, _⟩ := heff3.2.2.2.1 iw.stBid st2_b hst2_b (Or.inl ⟨_, .head _, rfl⟩) id
    exact ⟨st3_b, hst3_b, hmeta3.2.2.2.1.trans hst2_k, hmeta3.2.2.1.trans hst2_p, hmeta3.1 ▸ hst2_sz, hmeta3.2.1 ▸ hst2_al⟩
  have hoth_st3 : ∀ fld, fld ≠ "have" →
      readField? prog.tags m3 (.ptr iw.stBid 0) "inflate_state" fld =
        readField? prog.tags mem2 (.ptr iw.stBid 0) "inflate_state" fld := by
    intro fld hnf
    obtain ⟨st2_b, hst2_b, _⟩ := hiw2.1
    obtain ⟨st3_b, hst3_b, hmeta3, hbytes3⟩ := heff3.2.2.2.1 iw.stBid st2_b hst2_b (Or.inl ⟨_, .head _, rfl⟩) id
    refine readField?_inflate_congr_outside hok_i hcomp_i hst2_b hst3_b hmeta3
      (fun i (hi : i < 156 ∨ 160 ≤ i) => hbytes3 id i (by intro hr; rcases hr with ⟨r, hrm, _, hlo, hhi⟩; simp at hrm; subst hrm; dsimp only at hlo hhi; omega))
      (fun fd hfd => by
        have hfd_hv : inflateStateSchema.field? "have" = some ⟨"have", 156, .int .u32, 4, 4⟩ := by zlib_schema_field_tac
        have hdisj := hok_i.pairwise_disjoint
          (StructSchema.field?_mem hfd).1 (StructSchema.field?_mem hfd_hv).1
          (by intro heq; rw [(StructSchema.field?_mem hfd).2] at heq; exact hnf heq)
        simpa using hdisj)
  have hsb_eq3 : m3.blocks sb = mem2.blocks sb :=
    heff3.2.2.1 sb (by simp [hsb_eq2, hsb0])
      (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne_sb_st hrb.symm) id id
  have hhave3_f : readNatField? prog.tags m3 (.ptr iw.stBid 0) "inflate_state" "have" = some have3_bv.toNat := by
    unfold readNatField? readField?; rw [hfl_have]
    dsimp only [bind, Option.bind]
    rw [show Int64.ofInt ((0 : Int64).toInt + (156 : Nat)) = Int64.ofInt 156 from rfl, hhave3_rv]; rfl
  have hiw3 : InflateStateInv prog.tags gEnv m3 (.ptr sb soff) iw :=
    inflateSync_mid_inv hiw2
      (by unfold readNatField?; rw [hoth_st3 "mode" (by decide)]; exact hmode2_f)
      (by unfold readNatField?; rw [hoth_st3 "hold" (by decide)]; exact hhold2_f)
      (by unfold readNatField?; rw [hoth_st3 "bits" (by decide)]; exact hbits2_f)
      hbits2_le hhave3_f (fun _ _ => readField?_congr_block prog.tags hsb_eq3) hst3_hrw
      (fun wb hw => by
        obtain ⟨wblk, hwb, _⟩ := hiw2.owned_heap wb (by simp [InflateWitness.ownedList, hw])
        exact heff3.2.2.1 wb (by simp [hwb])
          (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hiw2.2.1 wb hw hrb.symm) id id)
      (fun b blk hbm hgl _ => by
        have hne : b ≠ iw.stBid := by
          obtain ⟨_, hst0, hstk0, _⟩ := hiw2.1
          intro heq; subst heq; rw [hbm] at hst0; cases hst0; rw [hgl] at hstk0; cases hstk0
        exact heff3.2.2.1 b (by simp [hbm]) (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne hrb.symm) id id)
      (fun fld hnf => hoth_st3 fld (by intro h; subst h; exact hnf (by decide)))
  have htc3 : TypedCell prog.tags m3 (.ptr sb soff) (.structTy "z_stream_s") := by
    rcases htc2 with ⟨b_tc, off_tc, sblk2, hp, hbm, h1, h2, h3⟩
    injection hp with hb_eq hoff_eq; subst b_tc off_tc
    exact ⟨sb, soff, sblk2, rfl, hsb_eq3.trans hbm, h1, h2, h3⟩
  -- Build `SymHeap2` on `(sb, iw.stBid)` at `m3`
  obtain ⟨_, hai3_rv⟩ := readVal_u32_of_readNatField?_schema hok_s rfl (by zlib_schema_field_tac) rfl
    ((readNatField?_congr_block prog.tags hsb_eq3).trans hai2)
  obtain ⟨_, hti3_rv⟩ := readVal_u64_of_readNatField?_schema hok_s rfl (by zlib_schema_field_tac) rfl
    ((readNatField?_congr_block prog.tags hsb_eq3).trans hti2)
  obtain ⟨_, hto3_rv⟩ := readVal_u64_of_readNatField?_schema hok_s rfl (by zlib_schema_field_tac) rfl
    ((readNatField?_congr_block prog.tags hsb_eq3).trans hto2)
  have hni3_rv := readVal_of_readField?_schema hok_s rfl (by zlib_schema_field_tac)
    ((readField?_congr_block prog.tags hsb_eq3).trans hni2)
  rcases hiw3.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨flags3, hflags3_f⟩
  obtain ⟨_, _, hflags3_rv⟩ := readVal_i32_of_readIntField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hflags3_f
  have sh3 := ((((((SymHeap2.init (os := os) hne_sb_st (typedCell_to_structAt_zStream h htc3)
    (hiw3.to_structAt_empty h)).withField1
    (fld := "avail_in") (by zlib_schema_field_tac) hai3_rv).withField1
    (fld := "next_in") (by zlib_schema_field_tac) hni3_rv).withField1
    (fld := "total_in") (by zlib_schema_field_tac) hti3_rv).withField1
    (fld := "total_out") (by zlib_schema_field_tac) hto3_rv).withField2
    (fld := "have") (fd := ⟨"have", 156, .int .u32, 4, 4⟩) (by zlib_schema_field_tac) hhave3_rv).withField2
    (fld := "flags") (by zlib_schema_field_tac) hflags3_rv
  -- Bind `len = len_ss`
  vc_steps
  refine ⟨⟨_, rfl⟩, ?_⟩
  -- 6. `strm->avail_in -= len; strm->next_in += len; strm->total_in += len;`
  vc_step; sh_write2_1 sh3; vc_steps
  refine sh3.vc_assign_comp1_by_mem rfl
    (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? "avail_in" = some ⟨"avail_in", 8, .typedef "uInt" (.int .u32), 4, 4⟩)).1
    rfl rfl (by decide) (by vc_field_vals_tac) (fun _ hp => by cases hp) ?_
  vc_steps
  refine ⟨(by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩), fun m_ai sh3 hm_st_ai => ?_⟩
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  -- `strm->next_in += len;`
  have hlen_le_av : len_ss.toNat ≤ availIn0 := by
    dsimp only [IntKind.bits] at hlen_le
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hav2_lt] at hlen_le
  have hptr_ni : ∃ nextIn3,
      evalPtrAdd zlibPointerConfig prog.tags sh3.mem nextIn0 (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))
        (len_ss.toNat : Int) = some nextIn3 ∧
      ValScalarTyped (.ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) nextIn3 := by
    by_cases hl0 : len_ss.toNat = 0
    · refine ⟨nextIn0, ?_, hni0_ok⟩
      unfold evalPtrAdd; simp only [hl0, Int.natCast_zero, beq_self_eq_true, zlibPointerConfig, Bool.and_self, ↓reduceIte]
      rcases hni0_ok with rfl | ⟨ib, ioff, rfl⟩ <;> rfl
    · have hav_pos : availIn0 ≠ 0 := by omega
      rcases hai0_ok with hbad | ⟨⟨ib, ioff, iblk, rfl, hib0, hin0, _⟩, hdisj0⟩
      · exact absurd hbad hav_pos
      have hne_ib_st : ib ≠ iw.stBid := fun heq => hdisj0 ib rfl (Or.inl (heq ▸ by simp [InflateWitness.ownedList]))
      have hne_ib_sb : ib ≠ sb := fun heq => hdisj0 ib rfl (Or.inr heq)
      have hne_ib_buf : ib ≠ bufBid := fun heq => hslot_buf.not_mem_of_some hib0 (by simp [heq])
      have hib_m3 : m3.blocks ib = some iblk :=
        (heff23.2.2.1 ib (by simp [hslot_buf.blocks_eq_of_some hib0]) (touchesBlock_nil ib)
          (fun h => h.elim hne_ib_st hne_ib_buf) id).trans (hslot_buf.blocks_eq_of_some hib0)
      have hib_sh3 : sh3.mem.blocks ib = some iblk :=
        (sh3.eff.2.2.1 ib (by simp [hib_m3]) (by
          rintro ⟨r, hr, hrb⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl; exact hne_ib_sb hrb.symm; exact hne_ib_st hrb.symm) id id).trans hib_m3
      refine ⟨.ptr ib (Int64.ofInt (ioff.toInt + (len_ss.toNat : Int))), ?_, Or.inr ⟨ib, _, rfl⟩⟩
      have hkz_f : ((len_ss.toNat : Int) == 0 && zlibPointerConfig.allowAddZeroAny) = false := by simp [hl0]
      unfold evalPtrAdd
      simp only [hkz_f, Bool.false_eq_true, ↓reduceIte, hib_sh3, bind, Option.bind, guard]
      have hsz_u8 : sizeofTy prog.tags (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = 1 := by
        rw [sizeofFlat_ty_eq rfl]; decide
      have hmax1 : max (1 : Int) ((1 : Nat) : Int) = 1 := rfl
      rw [hsz_u8, hmax1]
      have hin_bd := inBounds_iff.mp hin0
      rw [Int.mul_one, decide_eq_true (by omega), decide_eq_true (by omega)]
      rfl
  obtain ⟨nextIn3, hni3_add, hni3_ty⟩ := hptr_ni
  vc_step; sh_write2_1 sh3; vc_steps
  refine sh3.vc_assign_comp1_by_mem rfl
    (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? "next_in" = some ⟨"next_in", 0, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))), 8, 8⟩)).1
    rfl rfl (by decide) (by vc_field_vals_tac) (fun _ hp => by cases hp) ?_
  vc_steps
  have hvcb_add : ∀ (K : Val → CTy → Prop),
      vcBinary zlibPointerConfig prog.tags m_ai .add nextIn0
        (.ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) (.int .u32 len_ss) (.int .u32) K =
      K nextIn3 (.ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) := by
    intro K
    rcases hni0_ok with hq | ⟨ib_x, ioff_x, hq⟩ <;>
    · rw [hq]; unfold vcBinary Sem.applyBinary
      simp only [show (BinOp.add == BinOp.eq) = false from rfl,
        show (BinOp.add == BinOp.ne) = false from rfl,
        Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.signed, Bool.true_or, Option.map]
      rw [← hq, show evalPtrAdd zlibPointerConfig prog.tags m_ai nextIn0 _ _ = some nextIn3 from hni3_add]
  have hpure_ni3 : vcPureCast? (.ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) nextIn3 =
      some nextIn3 := by
    rcases hni3_ty with rfl | ⟨_, _, rfl⟩ <;> rfl
  rw [hvcb_add]; dsimp only [vcCast]; rw [hpure_ni3]
  refine ⟨hni3_ty, fun m_ni sh3 hm_st_ni => ?_⟩
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  -- `strm->total_in += len;`
  vc_step; sh_write2_1 sh3; vc_steps
  let ti3_bv : BV64 := BitVec.ofNat IntKind.u64.bits ti0 + BitVec.ofInt IntKind.u64.bits (len_ss.toNat : Int)
  refine sh3.vc_assign_comp1_by_mem rfl
    (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? "total_in" = some ⟨"total_in", 16, .typedef "uLong" (.int .u64), 8, 8⟩)).1
    rfl rfl (by decide) (by vc_field_vals_tac) (fun _ hp => by cases hp) ?_
  vc_steps
  refine ⟨(by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩), fun m_ti sh3 hm_st_ti => ?_⟩
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  -- Collect `LocalEffect m_buf sh3.mem` and `InflateStateInv` at `sh3.mem`
  have heff_buf_sh3 : LocalEffect m_buf sh3.mem os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun b => b = iw.stBid ∨ b = bufBid) (fun _ => False) (fun _ => False) :=
    (le_widen heff23 (fun _ h => by cases h)).trans_same
      (le_widen sh3.eff
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact Or.inl (.head _)
          · exact Or.inr (Or.inl rfl))
        (fun _ h => False.elim h))
  have hst_unch_sh3 : sh3.mem.blocks iw.stBid = m3.blocks iw.stBid :=
    hm_st_ti.trans (hm_st_ni.trans hm_st_ai)
  have hiw_sh3 : InflateStateInv prog.tags gEnv sh3.mem (.ptr sb soff) iw :=
    InflateStateInv.congr_blocks rfl
      (fun b hb => by
        simp only [InflateWitness.ownedList, List.mem_cons] at hb
        rcases hb with rfl | hwm
        · exact hst_unch_sh3
        · obtain ⟨wblk, hwb, _⟩ := hiw3.owned_heap b (by simp [InflateWitness.ownedList, hwm])
          have hne_b_sb : b ≠ sb := fun heq => hsb_not_own (heq ▸ by simp [InflateWitness.ownedList, hwm])
          have hne_b_st : b ≠ iw.stBid := by
            cases hw : iw.win? with
            | none => simp [hw] at hwm
            | some wbid => rw [hw] at hwm; simp at hwm; subst hwm; exact hiw3.2.1 b hw
          exact sh3.eff.2.2.1 b (by simp [hwb]) (by
            rintro ⟨r, hr, hrb⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl; exact hne_b_sb hrb.symm; exact hne_b_st hrb.symm) id id)
      ⟨sh3.readField?_unchanged1 hcomp_s rfl (by decide),
       sh3.readField?_unchanged1 hcomp_s rfl (by decide),
       sh3.readField?_unchanged1 hcomp_s rfl (by decide),
       sh3.readField?_unchanged1 hcomp_s rfl (by decide)⟩
      (fun b blk hbm hgl hro => by
        have hne_sb : b ≠ sb := by
          intro heq; subst heq; rcases htc3 with ⟨b_tc, _, sb3, hp_tc, hsb3, hsp3, _⟩
          injection hp_tc with hb_eq _; subst b_tc
          rw [hbm] at hsb3; cases hsb3; rw [hro] at hsp3; cases hsp3
        have hne_st : b ≠ iw.stBid := by
          intro heq; subst heq; obtain ⟨_, hst3, _, hstp3, _⟩ := hiw3.1
          rw [hbm] at hst3; cases hst3; rw [hro] at hstp3; cases hstp3
        exact sh3.eff.2.2.1 b (by simp [hbm]) (by
          rintro ⟨r, hr, hrb⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl; exact hne_sb hrb.symm; exact hne_st hrb.symm) id id)
      hiw3
  have hlib_sh3 : LibGlobalsOk prog gEnv m0 os0 sh3.mem os := sh3.libGlobalsOk hlib3
  -- 7. `if (state->have != 4) return Z_DATA_ERROR;`
  vc_step
  refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl sh3.s2
    (by zlib_schema_field_tac) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  vc_steps
  try rw [show (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 4).toInt).toNat = 4 from by decide]
  try rw [show (BitVec.ofInt IntKind.i32.bits 4).toNat = 4 from by decide]
  by_cases hhv4 : have3_bv.toNat = 4
  · -- `state->have == 4`: reset and set `TYPE`!
    rw [decide_eq_false (by simp [hhv4])]
    try dsimp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
    -- `flags = state->flags; in = strm->total_in; out = strm->total_out;`
    vc_step
    refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl sh3.s2
      (by zlib_schema_field_tac) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    vc_steps; refine ⟨⟨_, rfl⟩, ?_⟩
    vc_step
    refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl sh3.s1
      (by zlib_schema_field_tac) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    vc_steps; refine ⟨⟨_, rfl⟩, ?_⟩
    vc_step
    refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl sh3.s1
      (by zlib_schema_field_tac) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    rw [show RegEnv.lookup _ "out" = some (.undef, .int .u64) from rfl, vcDiscardAssignStepCont_some]
    dsimp only [Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
      Sem.ofIntCast, valIntNum, IntKind.signed, RegEnv.set]
    simp only [string_beq_eq_decide, String.reduceEq, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨nofun, trivial, ⟨_, rfl⟩, ?_⟩
    rintro _ rfl
    -- `inflateReset(strm);`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflateReset ?_
    dsimp only [CTy.unqual]
    change match (inflateSyncSpecs h userExt).toContracts "inflateReset" with | none => False | some spec => _
    rw [hctr_rst]; dsimp only [CallSpec.toCallContract]
    refine ⟨frst_f.sym_eq.symm, frst_f.retTy_eq.symm, by rw [frst_f.paramTys_eq], frst_f.variadic_eq.symm, ?_⟩
    unfold vcCallArgs; vc_steps
    have hco_rst : Sem.coerceCallArgs sh3.mem frst.paramTys frst.variadic
        [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] =
        some [.ptr sb soff] := by
      rw [frst_f.paramTys_eq, frst_f.variadic_eq]
      exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
    rw [hco_rst]; dsimp only; rw [frst_f.pre_eq]
    refine ⟨⟨hlib_sh3, .ptr sb soff, sb, soff, iw, rfl, rfl, sh3.s1.toTypedCell, hiw_sh3, hsb_not_own, hfresh⟩, ?_⟩
    intro rv_rst m_rst os_rst hpo_rst
    rw [frst_f.post_eq] at hpo_rst
    rcases hpo_rst with ⟨⟨rfl, hos_rst, hlib_rst, _, sb_r, so_r, iw_r, iw', hargs_r, rfl, hiw_r, hst_eq', hwd',
      hiw', _⟩, sb_r2, so_r2, iw_r2, iw'2, freed_r, hargs_r2, hiw_r2,
      hst_eq'2, hwd'2, hfr_r, heff_rst⟩
    subst os_rst
    injection hargs_r with ha_r; injection ha_r with h1 h2; subst h1 h2
    injection hargs_r2 with ha_r2; injection ha_r2 with h1 h2; subst h1 h2
    have := hiw_r.toPreReset.unique hiw_sh3.toPreReset; subst iw_r
    have := hiw_r2.toPreReset.unique hiw_sh3.toPreReset; subst iw_r2
    have hiw'_eq : iw'2 = iw' := by
      cases iw'; cases iw'2; dsimp only at hst_eq' hst_eq'2 hwd' hwd'2
      subst hst_eq' hst_eq'2
      rcases hwd' with h1 | ⟨h1, hm1⟩ <;> rcases hwd'2 with h2 | ⟨h2, hm2⟩
      · rw [h1, h2]
      · cases hw : iw.win? with
        | none => rw [h1, h2, hw]
        | some wb =>
          exfalso; obtain ⟨wblk, hwb, _⟩ := hiw'.owned_heap wb (by simp [InflateWitness.ownedList, h1, hw])
          rw [hm2 wb hw] at hwb; cases hwb
      · cases hw : iw.win? with
        | none => rw [h1, h2, hw]
        | some wb =>
          exfalso
          by_cases hfr_w : freed_r wb
          · have hnone2 := (hfr_r wb hfr_w).2
            dsimp only at hnone2; rw [h2, hw] at hnone2; cases hnone2
          · obtain ⟨wblk0, hwb0, _⟩ := hiw_sh3.owned_heap wb (by simp [InflateWitness.ownedList, hw])
            have heq_w : m_rst.blocks wb = sh3.mem.blocks wb :=
              heff_rst.2.2.1 wb (by simp [hwb0])
                (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; dsimp only at hrb; subst hrb; exact hsb_not_own (by simp [InflateWitness.ownedList, hw]))
                (hiw_sh3.2.1 wb hw) hfr_w
            have hm1_w := hm1 wb hw; rw [heq_w, hwb0] at hm1_w; cases hm1_w
      · rw [h1, h2]
    subst iw'2
    have hfr_own : ∀ b, freed_r b → b ∈ iw.ownedList := fun b hf => by
      simp [InflateWitness.ownedList, (hfr_r b hf).1]
    have retained := inflate_owned_retained (gone := freed_r) hst_eq' (fun w hw => by
      rcases hwd' with heq | ⟨_, hd⟩
      · exact Or.inr (heq.trans hw)
      · left
        refine Classical.byContradiction fun hnf => ?_
        obtain ⟨blk, hsome, _⟩ := hiw_sh3.owned_heap w (by simp [InflateWitness.ownedList, hw])
        have same := heff_rst.2.2.1 w (by simp [hsome])
          (by rintro ⟨r, hr, hrw⟩; simp at hr; subst r; dsimp only at hrw; subst w
              exact hsb_not_own (by simp [InflateWitness.ownedList, hw]))
          (hiw_sh3.2.1 w hw) hnf
        have impossible := (hd w hw).symm.trans (same.trans hsome)
        cases impossible)
    have hsub_iw' : ∀ b ∈ iw'.ownedList, b ∈ iw.ownedList := by
      intro b hb; simp only [InflateWitness.ownedList, List.mem_cons] at hb ⊢
      rcases hb with rfl | hwm
      · exact Or.inl hst_eq'
      · rcases hwd' with hw | ⟨hw, _⟩
        · exact Or.inr (by simpa [hw] using hwm)
        · simp [hw] at hwm
    -- Build `SymHeap2` at `m_rst` on `(sb, iw.stBid)`
    have htc_rst : TypedCell prog.tags m_rst (.ptr sb soff) (.structTy "z_stream_s") := by
      rcases sh3.s1.toTypedCell with ⟨b_tc, off_tc, sblk3, hpt3, hsb3, hp3, hin3, hal3⟩
      injection hpt3 with hb_eq hoff_eq; subst b_tc off_tc
      obtain ⟨sblk_r, hsb_r, hmeta_r, _⟩ := heff_rst.2.2.2.1 sb sblk3 hsb3 (Or.inl ⟨_, .head _, rfl⟩)
        (fun hf => hsb_not_own (hfr_own sb hf))
      exact ⟨sb, soff, sblk_r, rfl, hsb_r, hmeta_r.2.2.1.trans hp3,
        by simpa [Mem.inBounds, zStreamSchema, hmeta_r.1] using hin3,
        by simpa [Mem.isAligned, zStreamSchema, hmeta_r.2.2.2.2] using hal3⟩
    have hiw'_st : InflateStateInv prog.tags gEnv m_rst (.ptr sb soff) iw' := hiw'
    rcases hiw'_st.2.2.2.2.2.2.2.2.2.1 with ⟨wrap_r, hwrap_r_f, hwrap_r_lo, hwrap_r_hi, hwrap_r_ne4⟩
    rcases hiw'_st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
      ⟨_, wbits_r, _, _, _, _, _, _, _, hwbits_r_f, _, _, _, _, _, _, _, hwbits_r_ok, _, _, _, hwin_r_match⟩
    obtain ⟨_, _, hwrap_r_rv⟩ := readVal_i32_of_readIntField?_schema hok_i rfl (by zlib_schema_field_tac) rfl (hst_eq' ▸ hwrap_r_f)
    obtain ⟨hwbits_r_lt, hwbits_r_rv⟩ := readVal_u32_of_readNatField?_schema hok_i rfl (by zlib_schema_field_tac) rfl (hst_eq' ▸ hwbits_r_f)
    let winVal_r : Val := match iw'.win? with | none => .null | some wb => .ptr wb 0
    have hwin_r_f : readField? prog.tags m_rst (.ptr iw.stBid 0) "inflate_state" "window" = some winVal_r := by
      cases hw : iw'.win? with
      | none => simp only [winVal_r, hw] at hwin_r_match ⊢; exact hst_eq' ▸ hwin_r_match.1
      | some wb => simp only [winVal_r, hw] at hwin_r_match ⊢; exact hst_eq' ▸ hwin_r_match.2.2.1
    have hwin_r_rv := readVal_of_readField?_schema hok_i rfl (by zlib_schema_field_tac) hwin_r_f
    have sh_r := (((SymHeap2.init (os := os) hne_sb_st (typedCell_to_structAt_zStream h htc_rst)
      (hst_eq' ▸ hiw'_st.to_structAt_empty h)).withField2
      (fld := "wrap") (by zlib_schema_field_tac) hwrap_r_rv).withField2
      (fld := "wbits") (by zlib_schema_field_tac) hwbits_r_rv).withField2
      (fld := "window") (by zlib_schema_field_tac) hwin_r_rv
    -- `strm->total_in = in; strm->total_out = out; state->flags = flags;`
    vc_step; sh_write2_1 sh_r; vc_steps
    symheap_arrow_rhs1 sh_r , "total_in" , ⟨"total_in", 16, .typedef "uLong" (.int .u64), 8, 8⟩ , (.int .u64 ti3_bv)
    vc_step; sh_write2_1 sh_r; vc_steps
    symheap_arrow_rhs1 sh_r , "total_out" , ⟨"total_out", 40, .typedef "uLong" (.int .u64), 8, 8⟩ ,
      (.int .u64 (BitVec.ofNat IntKind.u64.bits to0))
    vc_step; sh_write2_2 sh_r; vc_steps
    symheap_arrow_rhs2 sh_r , "flags" , ⟨"flags", 28, .int .i32, 4, 4⟩ , (.int .i32 (BitVec.ofInt IntKind.i32.bits flags3))
    -- `if (flags == -1) state->wrap = 0; else state->wrap &= ~4;`
    let wrap_bv1 : BV32 := if flags3 = -1 then 0 else BitVec.ofInt IntKind.i32.bits wrap_r &&& ~~~(BitVec.ofInt IntKind.i32.bits 4)
    have hwrap1_bd : 0 ≤ wrap_bv1.toInt ∧ wrap_bv1.toInt ≤ 7 ∧ wrap_bv1.toInt ≠ 4 := by
      dsimp only [wrap_bv1]; split
      · decide
      · exact wrap_bitAnd_not4
          (by dsimp only [IntKind.bits]; rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]; omega)
          (by dsimp only [IntKind.bits]; rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]; omega)
          (by dsimp only [IntKind.bits]; rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]; omega)
    let mkValsW : BV32 → FieldVals := fun wv =>
      ((((FieldVals.empty.set "wrap" (.int .i32 wv)).set
        "wbits" (.int .u32 (BitVec.ofNat IntKind.u32.bits wbits_r))).set
        "window" winVal_r).set "flags" (.int .i32 (BitVec.ofInt IntKind.i32.bits flags3)))
    refine vcStmtListGen_if_join
      (fun s' => s'.stack = [("buf", bufBid, .array (.int .u8) (some 4))] ∧ s'.os = os ∧
        s'.regs = [("state", .ptr iw.stBid 0, .ptr (.structTy "inflate_state")),
          ("out", .int .u64 (BitVec.ofNat IntKind.u64.bits to0), .int .u64),
          ("in", .int .u64 ti3_bv, .int .u64),
          ("flags", .int .i32 (BitVec.ofInt IntKind.i32.bits flags3), .int .i32),
          ("len", .int .u32 len_ss, .int .u32),
          ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))] ∧
        SymHeap2 prog.tags m_rst os s'.mem os sb soff zStreamSchema
          ((FieldVals.empty.set "total_in" (.int .u64 ti3_bv)).set "total_out" (.int .u64 (BitVec.ofNat IntKind.u64.bits to0)))
          ["total_out", "total_in"] iw.stBid 0 inflateStateSchema (mkValsW wrap_bv1)
          ["wrap", "flags"] (fun _ => False)) ?_ ?_
    · vc_steps
      try refine ⟨by decide, ?_⟩
      have hrhs_m1 : (BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 1).toInt)).toInt = -1 := by decide
      by_cases hflm1 : flags3 = -1
      · have hfl_eq : (BitVec.ofInt IntKind.i32.bits flags3).toInt = -1 := by
          rw [hflm1]; decide
        rw [decide_eq_true (by rw [hfl_eq, hrhs_m1]; rfl)]
        try dsimp only [↓reduceIte]
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        dsimp only [kJoinOf]; vc_step; sh_write2_2 sh_r; vc_steps
        symheap_arrow_rhs2 sh_r , "wrap" , ⟨"wrap", 16, .int .i32, 4, 4⟩ , (.int .i32 0)
        try refine ⟨rfl, rfl, rfl, ?_⟩
        exact sh_r.congr_vals (fun _ _ _ hv => hv) (vals2' := mkValsW wrap_bv1) (by
          intro f v _ hv; simp only [mkValsW, wrap_bv1, hflm1, ↓reduceIte, FieldVals.set] at hv ⊢
          by_cases h1 : f.name = "wrap"; · simp [h1] at hv ⊢; exact hv
          by_cases h2 : f.name = "flags"; · simp [h2] at hv ⊢; exact hv
          by_cases h3 : f.name = "window"; · simp [h3] at hv ⊢; exact hv
          by_cases h4 : f.name = "wbits"; · simp [h4] at hv ⊢; exact hv
          simp [h1, h2, h3, h4, FieldVals.empty] at hv)
      · have hfl_ne : (BitVec.ofInt IntKind.i32.bits flags3).toInt ≠ -1 := by
          obtain ⟨hfl_lo, hfl_hi, _⟩ := readVal_i32_of_readIntField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hflags3_f
          dsimp only [IntKind.bits]; rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]; omega
        rw [decide_eq_false (by rw [hrhs_m1, beq_iff_eq]; exact hfl_ne)]
        try dsimp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
        dsimp only [kJoinOf]; vc_step; sh_write2_2 sh_r; vc_steps
        refine sh_r.vc_assign_comp2_by_mem rfl
          (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? "wrap" = some ⟨"wrap", 16, .int .i32, 4, 4⟩)).1
          rfl rfl (by decide) (by vc_field_vals_tac) (fun _ hp => by cases hp) ?_
        vc_steps
        refine ⟨⟨_, rfl⟩, fun m_cur sh_r => ?_⟩
        try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
        have hnot4_eq : BitVec.ofInt IntKind.i32.bits
            (BitVec.ofInt IntKind.i32.bits wrap_r &&& ~~~(BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits 4).toInt)).toInt =
            BitVec.ofInt IntKind.i32.bits wrap_r &&& ~~~(BitVec.ofInt IntKind.i32.bits 4) := by
          dsimp only [IntKind.bits]
          rw [show (BitVec.ofInt 32 4).toInt = 4 from by decide, BitVec.ofInt_toInt]
        refine ⟨rfl, ?_⟩
        exact sh_r.congr_vals (fun _ _ _ hv => hv) (vals2' := mkValsW wrap_bv1) (by
          intro f v _ hv
          try rw [hnot4_eq] at hv
          simp only [mkValsW, wrap_bv1, hflm1, ↓reduceIte, FieldVals.set] at hv ⊢
          by_cases h1 : f.name = "wrap"; · simp [h1] at hv ⊢; exact hv
          by_cases h2 : f.name = "flags"; · simp [h2] at hv ⊢; exact hv
          by_cases h3 : f.name = "window"; · simp [h3] at hv ⊢; exact hv
          by_cases h4 : f.name = "wbits"; · simp [h4] at hv ⊢; exact hv
          simp [h1, h2, h3, h4, FieldVals.empty] at hv)
    · -- Join after `if (flags == -1)`: `if (state->wbits == 0) { ... state->wbits = 15; }`
      rintro ⟨regs_w, stk_w, m_w, os_w⟩ ⟨hregs_w, hstk_w, hos_w, sh_w⟩
      dsimp only at hregs_w hstk_w hos_w sh_w
      subst regs_w stk_w os_w
      dsimp only [mkValsW] at sh_w
      let wbits_fin : Nat := if wbits_r = 0 then 15 else wbits_r
      have hwbits_fin_bd : 8 ≤ wbits_fin ∧ wbits_fin ≤ 15 := by
        dsimp only [wbits_fin]; rcases hwbits_r_ok with h0 | ⟨h8, h15⟩
        · simp [h0]
        · have hwne : wbits_r ≠ 0 := by omega
          simp only [hwne, ↓reduceIte]; exact ⟨h8, h15⟩
      let mkValsB : Nat → FieldVals := fun wb =>
        ((((FieldVals.empty.set "wrap" (.int .i32 wrap_bv1)).set
          "wbits" (.int .u32 (BitVec.ofNat IntKind.u32.bits wb))).set
          "window" winVal_r).set "flags" (.int .i32 (BitVec.ofInt IntKind.i32.bits flags3)))
      refine vcStmtListGen_if_join
        (fun s' => s'.stack = [("buf", bufBid, .array (.int .u8) (some 4))] ∧ s'.os = os ∧
          s'.regs = [("state", .ptr iw.stBid 0, .ptr (.structTy "inflate_state")),
            ("out", .int .u64 (BitVec.ofNat IntKind.u64.bits to0), .int .u64),
            ("in", .int .u64 ti3_bv, .int .u64),
            ("flags", .int .i32 (BitVec.ofInt IntKind.i32.bits flags3), .int .i32),
            ("len", .int .u32 len_ss, .int .u32),
            ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))] ∧
          SymHeap2 prog.tags m_rst os s'.mem os sb soff zStreamSchema
            ((FieldVals.empty.set "total_in" (.int .u64 ti3_bv)).set "total_out" (.int .u64 (BitVec.ofNat IntKind.u64.bits to0)))
            ["total_out", "total_in"] iw.stBid 0 inflateStateSchema (mkValsB wbits_fin)
            ["wbits", "wrap", "flags"] (fun _ => False)) ?_ ?_
      · rw [vcExprR_binary_mk]
        refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl sh_w.s2
          (by zlib_schema_field_tac) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
        vc_steps
        by_cases hwb0 : wbits_r = 0
        · have h0eq : (BitVec.ofNat IntKind.u32.bits wbits_r).toNat = 0 := by simp [hwb0]
          rw [decide_eq_true (by simp [h0eq])]
          try dsimp only [↓reduceIte]
          refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
          dsimp only [kJoinOf]
          -- When `wbits_r = 0`, `iw'.win? = none`, so `winVal_r = .null` (dead `ZFREE` branch!)
          have hwin_none : iw'.win? = none := by
            cases hw : iw'.win? with
            | none => rfl
            | some wb => rw [hw] at hwin_r_match; omega
          have hwinVal_null : winVal_r = .null := by simp [winVal_r, hwin_none]
          vc_step
          refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl sh_w.s2
            (by zlib_schema_field_tac) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
          rw [hwinVal_null]; vc_steps
          refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
          vc_step; sh_write2_2 sh_w; vc_steps
          symheap_arrow_rhs2 sh_w , "wbits" , ⟨"wbits", 68, .int .u32, 4, 4⟩ , (.int .u32 15)
          try dsimp only [SymState.exitBlock]
          try refine ⟨rfl, rfl, rfl, ?_⟩
          exact sh_w.congr_vals (fun _ _ _ hv => hv) (vals2' := mkValsB wbits_fin) (by
            intro f v _ hv; simp only [mkValsB, wbits_fin, hwb0, ↓reduceIte, FieldVals.set] at hv ⊢
            by_cases h1 : f.name = "wbits"; · simp [h1] at hv ⊢; exact hv
            by_cases h2 : f.name = "flags"; · simp [h2] at hv ⊢; exact hv
            by_cases h3 : f.name = "window"; · simp [h3] at hv ⊢; exact hv
            by_cases h4 : f.name = "wrap"; · simp [h4] at hv ⊢; exact hv
            simp [h1, h2, h3, h4, FieldVals.empty] at hv)
        · have hne0 : (BitVec.ofNat IntKind.u32.bits wbits_r).toNat ≠ 0 := by
            dsimp only [IntKind.bits]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwbits_r_lt]; exact hwb0
          rw [decide_eq_false (by rw [beq_iff_eq]; exact mod_cast hne0)]
          try dsimp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
          try refine ⟨rfl, rfl, rfl, ?_⟩
          exact (sh_w.congr_vals (fun _ _ _ hv => hv) (vals2' := mkValsB wbits_fin) (by
            intro f v _ hv; simp only [mkValsB, wbits_fin, hwb0, ↓reduceIte, FieldVals.set] at hv ⊢; exact hv)).widen_written
            (w1' := ["total_out", "total_in"]) (w2' := ["wbits", "wrap", "flags"])
            (fun _ hk => hk) (fun _ hk => .tail _ hk)
      · -- Join after `if (state->wbits == 0)`: `state->mode = TYPE; return Z_OK;`
        rintro ⟨regs_b, stk_b, m_b, os_b⟩ ⟨hregs_b, hstk_b, hos_b, sh_b⟩
        dsimp only at hregs_b hstk_b hos_b sh_b
        subst regs_b stk_b os_b
        dsimp only [mkValsB] at sh_b
        vc_step; sh_write2_2 sh_b
        refine vcExprR_var_enum h.base rfl rfl (by decide) enumConst_TYPE ?_
        symheap_arrow_rhs2 sh_b , "mode" , ⟨"mode", 8, .typedef "inflate_mode" (.int .u32), 4, 4⟩ ,
          (.int .u32 (BitVec.ofInt IntKind.u32.bits 16191))
        vc_steps
        try dsimp only [SymState.exitFn, SymState.exitBlock, List.map]; rw [hk_ret]; dsimp only
        -- Final `InflateStateInv`, `LocalEffect`, and `dropBlks` for `Z_OK`!
        have hst_hrw_fin : HeapRwBlock m_cur iw.stBid 8328 8 := by
          obtain ⟨st0, hst0, hstk0, hstp0, hstsz0, hstal0⟩ := hst_eq' ▸ hiw'_st.1
          obtain ⟨st', hst', hmeta, _⟩ := sh_b.eff.2.2.2.1 iw.stBid st0 hst0 (Or.inl ⟨_, .tail _ (.head _), rfl⟩) id
          exact ⟨st', hst', hmeta.2.2.2.1.trans hstk0, hmeta.2.2.1.trans hstp0, hmeta.1 ▸ hstsz0, hmeta.2.1 ▸ hstal0⟩
        have hiw'_fin : InflateStateInv prog.tags gEnv m_cur (.ptr sb soff) iw' :=
          inflateSync_end_inv hiw'_st
            (by rw [hst_eq']; exact sh_b.s2.readNatField?_u32 (fld := "mode") (n := 16191))
            (by rw [hst_eq']; exact sh_b.s2.readIntField?_i32 (fld := "flags") (z := flags3) (hz := by
              obtain ⟨hfl_lo, hfl_hi, _⟩ := readVal_i32_of_readIntField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hflags3_f
              dsimp only [IntKind.bits]; rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]))
            (by rw [hst_eq']; exact sh_b.s2.readIntField?_i32 (fld := "wrap") (z := wrap_bv1.toInt) (hz := rfl))
            hwrap1_bd
            (by rw [hst_eq']; exact sh_b.s2.readNatField?_u32 (fld := "wbits") (n := wbits_fin) (hn := by
              dsimp only [IntKind.bits]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]))
            hwbits_fin_bd
            (fun wb hw => by
              have hwb_ne0 : wbits_r ≠ 0 := by rw [hw] at hwin_r_match; omega
              rw [hst_eq', sh_b.s2.readNatField?_u32 (fld := "wbits") (n := wbits_r)
                (hn := by dsimp only [IntKind.bits]; simp [wbits_fin, hwb_ne0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwbits_r_lt]),
                ← hst_eq', hwbits_r_f])
            (fun fld hf => sh_b.readField?_unchanged1 hcomp_s rfl (by
              intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl <;> simp at hf))
            (by rw [hst_eq']; exact hst_hrw_fin)
            (fun wb hw => by
              obtain ⟨wblk, hwb, _⟩ := hiw'_st.owned_heap wb (by simp [InflateWitness.ownedList, hw])
              have hne_wb_sb : wb ≠ sb := fun heq => hsb_not_own (hsub_iw' wb (by simp [InflateWitness.ownedList, hw]) |> fun hm => heq ▸ hm)
              have hne_wb_st : wb ≠ iw.stBid := hst_eq' ▸ hiw'_st.2.1 wb hw
              exact sh_b.eff.2.2.1 wb (by simp [hwb]) (by
                rintro ⟨r, hr, hrb⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl; exact hne_wb_sb hrb.symm; exact hne_wb_st hrb.symm) id id)
            (fun b blk hbm hgl hro => by
              have hne_sb : b ≠ sb := by
                intro heq; subst heq; rcases htc_rst with ⟨b_tc, _, sbr, hp_tc, hsbr, hspr, _⟩
                injection hp_tc with hb_eq _; subst b_tc
                rw [hbm] at hsbr; cases hsbr; rw [hro] at hspr; cases hspr
              have hne_st : b ≠ iw.stBid := by
                intro heq; subst heq; obtain ⟨_, hstr, _, hstpr, _⟩ := hst_eq' ▸ hiw'_st.1
                rw [hbm] at hstr; cases hstr; rw [hro] at hstpr; cases hstpr
              exact sh_b.eff.2.2.1 b (by simp [hbm]) (by
                rintro ⟨r, hr, hrb⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl; exact hne_sb hrb.symm; exact hne_st hrb.symm) id id)
            (fun fld hnf => by rw [hst_eq']; exact sh_b.readField?_unchanged2 hcomp_i rfl (by
              intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl | rfl | rfl <;> exact hnf (by simp)))
        have heff_rst_fin : LocalEffect m_rst sh_b.mem os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
            (fun b => b = iw.stBid ∨ b = bufBid) (fun _ => False) (fun _ => False) :=
          le_widen sh_b.eff
            (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact Or.inl (.head _)
              · exact Or.inr (Or.inl rfl))
            (fun _ h => False.elim h)
        have heff_rst_w : LocalEffect sh3.mem m_rst os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
            (fun b => b = iw.stBid ∨ b = bufBid) (fun _ => False) freed_r :=
          le_widen heff_rst (fun _ h => Or.inl h) (fun _ h => Or.inl h)
        have heff_all_buf : LocalEffect m_buf sh_b.mem os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
            (fun b => b = iw.stBid ∨ b = bufBid) (fun _ => False) freed_r :=
          le_widen ((heff_buf_sh3.trans heff_rst_w).trans heff_rst_fin)
            (fun r hr => by
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with (rfl | rfl) | rfl <;> exact Or.inl (.head _))
            (fun b hb => by simp at hb; exact hb)
            (fun b hb => by simp at hb)
            (fun b => by
              constructor
              · intro h; simp at h; exact h.1
              · intro hf; obtain ⟨_, hwb0, _⟩ := hiw_buf.owned_heap b (hfr_own b hf); simp [hf, hwb0])
        have hnf_buf : ¬ freed_r bufBid := fun hf => by
          obtain ⟨wblk0, hwb0, _⟩ := hiw.owned_heap bufBid (hfr_own bufBid hf)
          exact hslot_buf.not_mem_of_some hwb0 (.head _)
        have heff_drop := localEffect_drop_buf_mb hslot_buf heff_all_buf hnf_buf
        have hlib_fin : LibGlobalsOk prog gEnv m0 os0 sh_b.mem os := sh_b.libGlobalsOk hlib_rst
        have hstk_drop : StackPostPreserved m_buf sh_b.mem (fun b => b = sb ∨ b = bufBid) := by
          refine ⟨heff_all_buf.1, fun b blk hbm hk => ?_⟩
          have hne_st : b ≠ iw.stBid := by
            obtain ⟨_, hst0, hstk0, _⟩ := hiw_buf.1
            intro heq; subst heq; rw [hbm] at hst0; cases hst0; rw [hk] at hstk0; cases hstk0
          have hnf_b : ¬ freed_r b := fun hf => by
            obtain ⟨_, hwb0, hwk0, _⟩ := hiw_buf.owned_heap b (hfr_own b hf)
            rw [hbm] at hwb0; cases hwb0; rw [hk] at hwk0; cases hwk0
          refine ⟨fun hnm => heff_all_buf.2.2.1 b (by simp [hbm])
              (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hnm (Or.inl hrb.symm))
              (fun h => h.elim hne_st (fun hb => hnm (Or.inr hb))) hnf_b |>.trans hbm, ?_⟩
          by_cases hbb : b = sb ∨ b = bufBid
          · obtain ⟨blk', hbm', hmeta, _⟩ := heff_all_buf.2.2.2.1 b blk hbm
              (hbb.elim (fun hs => Or.inl ⟨_, .head _, hs.symm⟩) (fun hb => Or.inr (Or.inr hb))) hnf_b
            exact ⟨blk', hbm', hmeta.2.2.2.1.trans hk⟩
          · exact ⟨blk, (heff_all_buf.2.2.1 b (by simp [hbm])
              (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hbb (Or.inl hrb.symm))
              (fun h => h.elim hne_st (fun hb => hbb (Or.inr hb))) hnf_b).trans hbm, hk⟩
        rw [freeStack_singleton_eq_dropBlks (let ⟨b0, hb0, hk0, _⟩ := hbuf_blk0; (hstk_drop.2 bufBid b0 hb0 hk0).2)]
        exact ⟨rfl, hslot_buf.drop_libGlobalsOk hlib hlib_fin, .ptr sb soff, 0, rfl, rfl,
          Or.inr ⟨sb, soff, iw, iw', freed_r, rfl, hiw,
            drop_buf_inflateStateInv hsb_ne_buf
              (let ⟨b0, hb0, hk0, _⟩ := hbuf_blk0; (hstk_drop.2 bufBid b0 hb0 hk0).2) hiw'_fin,
            hst_eq', hsub_iw', hfr_own, retained, heff_drop⟩⟩
  · -- `state->have != 4`: `return Z_DATA_ERROR;` (`-3`)
    rw [decide_eq_true (by simp [bne_iff_ne]; omega)]
    try dsimp only [↓reduceIte]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    vc_steps
    try dsimp only [SymState.exitFn, SymState.exitBlock, List.map]; rw [hk_ret]; dsimp only
    have heff_drop := localEffect_drop_buf_mb hslot_buf heff_buf_sh3 id
    have hstk_drop : StackPostPreserved m_buf sh3.mem (fun b => b = sb ∨ b = bufBid) := by
      refine ⟨heff_buf_sh3.1, fun b blk hbm hk => ?_⟩
      have hne_st : b ≠ iw.stBid := by
        obtain ⟨_, hst0, hstk0, _⟩ := hiw_buf.1
        intro heq; subst heq; rw [hbm] at hst0; cases hst0; rw [hk] at hstk0; cases hstk0
      refine ⟨fun hnm => heff_buf_sh3.2.2.1 b (by simp [hbm])
          (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hnm (Or.inl hrb.symm))
          (fun h => h.elim hne_st (fun hb => hnm (Or.inr hb))) id |>.trans hbm, ?_⟩
      by_cases hbb : b = sb ∨ b = bufBid
      · obtain ⟨blk', hbm', hmeta, _⟩ := heff_buf_sh3.2.2.2.1 b blk hbm
          (hbb.elim (fun hs => Or.inl ⟨_, .head _, hs.symm⟩) (fun hb => Or.inr (Or.inr hb))) id
        exact ⟨blk', hbm', hmeta.2.2.2.1.trans hk⟩
      · exact ⟨blk, (heff_buf_sh3.2.2.1 b (by simp [hbm])
          (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hbb (Or.inl hrb.symm))
          (fun h => h.elim hne_st (fun hb => hbb (Or.inr hb))) id).trans hbm, hk⟩
    rw [freeStack_singleton_eq_dropBlks (let ⟨b0, hb0, hk0, _⟩ := hbuf_blk0; (hstk_drop.2 bufBid b0 hb0 hk0).2)]
    exact ⟨⟨by decide, by decide⟩, rfl, hslot_buf.drop_libGlobalsOk hlib hlib_sh3, .ptr sb soff, BitVec.ofInt IntKind.i32.bits (-3), rfl, rfl,
      Or.inr ⟨sb, soff, iw, iw, (fun _ => False), rfl, hiw,
        drop_buf_inflateStateInv hsb_ne_buf
          (let ⟨b0, hb0, hk0, _⟩ := hbuf_blk0; (hstk_drop.2 bufBid b0 hb0 hk0).2) hiw_sh3,
        rfl, fun _ hb => hb, fun _ hf => False.elim hf, fun _ hb => Or.inr hb, heff_drop⟩⟩

set_option maxHeartbeats 1600000 in
theorem inflateSync_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (inflateSyncSpecs h userExt)
      inflateTU_fn_inflateSync inflateSyncAnn
      (InflateSyncPre prog gEnv m0 os0) (InflateSyncPost prog gEnv m0 os0) := by
  let fchk_f := inflateStateCheckSpec h userExt
  let fss_f := syncsearch_frozenSpec h userExt
  let frst_f := inflateReset_frozenSpec h userExt
  let fchk := fchk_f.spec
  let fss := fss_f.spec
  let frst := frst_f.spec
  have hsym_chk : fchk.sym = "inflateStateCheck" := fchk_f.sym_eq
  have hsym_ss : fss.sym = "syncsearch" := fss_f.sym_eq
  have hsym_rst : frst.sym = "inflateReset" := frst_f.sym_eq
  have hctr_rst : (inflateSyncSpecs h userExt).toContracts "inflateReset" = some frst.toCallContract := by
    dsimp only [inflateSyncSpecs]; rw [SpecEnv.toContracts_apply, ← hsym_rst, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_ss : (inflateSyncSpecs h userExt).toContracts "syncsearch" = some fss.toCallContract := by
    dsimp only [inflateSyncSpecs]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_rst]; decide),
        ← hsym_ss, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_chk : (inflateSyncSpecs h userExt).toContracts "inflateStateCheck" = some fchk.toCallContract := by
    dsimp only [inflateSyncSpecs]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_rst]; decide),
        Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_ss]; decide),
        ← hsym_chk, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hok_s := zStreamLayoutOK_of_init h
  have hok_i := inflateStateLayoutOK_of_init h
  have hcomp_s := zStreamSchemaComplete_of_init h
  have hcomp_i := inflateStateSchemaComplete_of_init h
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, rfl, hst_or⟩
  -- Unfold declarations: `len`, `flags`, `in`, `out`, `unsigned char buf[4]` (STACK!), `state`
  dsimp only [inflateTU_fn_inflateSync, inflateSyncAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  simp only [List.contains_cons, List.contains_nil, List.any_cons, List.any_nil,
    Bool.or_false, Bool.or_eq_true, or_self, string_beq_eq_decide, decide_eq_true_eq,
    String.reduceEq, ↓reduceIte]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_decls_mk]; dsimp only [List.map]
  rw [vcDeclList_reg_none_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_stackDecl_mk, vcDeclList_stk_none_mk]
  have hsz_buf : max 1 (sizeofTy prog.tags (.array (.int .u8) (some 4))) < ptrDiffLimit := by
    rw [sizeofFlat_ty_eq rfl]; decide
  have hal_buf : 0 < max 1 (alignofTy prog.tags (.array (.int .u8) (some 4))) := by
    rw [alignofFlat_ty_eq rfl]; decide
  refine ⟨hsz_buf, hal_buf, rfl, fun bufBid hle_buf base_buf hba_buf => ?_⟩
  let m_buf : Mem := allocAt m bufBid hle_buf
    (max 1 (sizeofTy prog.tags (.array (.int .u8) (some 4))))
    (max 1 (alignofTy prog.tags (.array (.int .u8) (some 4))))
    .rw .stack base_buf (fun _ => .undef) hsz_buf hal_buf hba_buf
  have hsz_buf_eq : max 1 (sizeofTy prog.tags (.array (.int .u8) (some 4))) = 4 := by
    rw [sizeofFlat_ty_eq rfl]; decide
  have hslot_buf : StackSlotExt [bufBid] m m_buf :=
    ⟨Nat.le_trans hle_buf (Nat.le_succ _),
     fun b hb => by simp at hb; subst hb; exact m.fresh b hle_buf,
     fun b hne => allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ (by intro heq; exact hne (by simp [heq])),
     fun b hb => by simp at hb; subst hb; exact Nat.lt_succ_self _,
     fun b hb => by simp at hb; subst hb; exact ⟨_, allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _, rfl⟩⟩
  have hbuf_blk0 : ∃ bblk, m_buf.blocks bufBid = some bblk ∧ bblk.kind = .stack ∧ bblk.perm = .rw ∧ bblk.size = 4 :=
    ⟨_, allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _, rfl, rfl, hsz_buf_eq⟩
  have hlib_buf : LibGlobalsOk prog gEnv m0 os0 m_buf os := hslot_buf.libGlobalsOk hlib
  rw [vcDeclList_nil_mk]; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  -- 1. `if (inflateStateCheck(strm)) return Z_STREAM_ERROR;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflateStateCheck ?_
  dsimp only [CTy.unqual]; rw [hctr_chk]; dsimp only [CallSpec.toCallContract]
  refine ⟨fchk_f.sym_eq.symm, fchk_f.retTy_eq.symm, by rw [fchk_f.paramTys_eq], fchk_f.variadic_eq.symm, ?_⟩
  vc_steps
  rcases hst_or with rfl | ⟨sb, soff, iw, ti0, to0, nextIn0, availIn0, rfl, htc, hiw, hsb_not_own, hfresh,
      hti0, hto0, hni0, hni0_ok, hai0, hai0_ok⟩
  · have hco : Sem.coerceCallArgs m_buf fchk.paramTys fchk.variadic
        [(.null, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.null] := by
      rw [fchk_f.paramTys_eq, fchk_f.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inl rfl)
    rw [hco]; dsimp only; rw [fchk_f.pre_eq]
    refine ⟨nofun, ⟨hlib_buf, .null, rfl, Or.inl rfl⟩, ?_⟩
    intro rv m1 os1 hpo1
    rw [fchk_f.post_eq] at hpo1
    rcases hpo1 with ⟨hmu1, hos1, hlib1, _, hargs1, hres1⟩; subst os1
    injection hargs1 with ha; subst ha
    rcases hres1 with ⟨_, rfl⟩ | ⟨⟨_, hbad⟩, _⟩
    · vc_steps
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      vc_steps
      try dsimp only [SymState.exitFn, SymState.exitBlock, List.map]
      rw [freeStack_singleton_eq_dropBlks (let ⟨b0, hb0, hk0, _⟩ := hbuf_blk0; ⟨b0, (hmu1.2 bufBid).trans hb0, hk0⟩)]
      exact ⟨⟨by decide, by decide⟩, rfl, hslot_buf.drop_libGlobalsOk hlib hlib1, .null, BitVec.ofInt IntKind.i32.bits (-2), rfl, rfl,
        Or.inl (hslot_buf.drop_memBlocksUnchanged hmu1)⟩
    · exfalso; have := hbad.2.2.1; simp [readField?] at this
  · have hco : Sem.coerceCallArgs m_buf fchk.paramTys fchk.variadic
        [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] =
        some [.ptr sb soff] := by
      rw [fchk_f.paramTys_eq, fchk_f.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
    rw [hco]; dsimp only; rw [fchk_f.pre_eq]
    rcases htc with ⟨_, _, sblk0, hpt, hsb0, hsbp0, hsbin0, hsbal0⟩; cases hpt
    have hsb_not_buf : sb ∉ [bufBid] := hslot_buf.not_mem_of_some hsb0
    have hsb_ne_buf : sb ≠ bufBid := fun heq => hsb_not_buf (by simp [heq])
    have hiw_buf : InflateStateInv prog.tags gEnv m_buf (.ptr sb soff) iw :=
      hslot_buf.inflateStateInv (by simp [hsb0]) hiw
    have htc_buf : TypedCell prog.tags m_buf (.ptr sb soff) (.structTy "z_stream_s") :=
      ⟨sb, soff, sblk0, rfl, hslot_buf.blocks_eq_of_some hsb0, hsbp0, hsbin0, hsbal0⟩
    refine ⟨nofun, ⟨hlib_buf, .ptr sb soff, rfl, Or.inr ⟨iw, hiw_buf⟩⟩, ?_⟩
    intro rv m1 os1 hpo1
    rw [fchk_f.post_eq] at hpo1
    rcases hpo1 with ⟨hmu1, hos1, hlib1, _, hargs1, hres1⟩; subst os1
    injection hargs1 with ha; subst ha
    rcases hres1 with ⟨hbad, _⟩ | ⟨_, rfl⟩
    · cases hbad
    vc_steps
    refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
    have hro1 : ROExt m_buf m1 := MemUnchanged.roExt hmu1
    have hiw1 : InflateStateInv prog.tags gEnv m1 (.ptr sb soff) iw :=
      InflateStateInv.congr_all_blocks (fun b => hmu1.2 b) hiw_buf
    have htc1 : TypedCell prog.tags m1 (.ptr sb soff) (.structTy "z_stream_s") :=
      typedCell_congr_blocks (fun b => hmu1.2 b) htc_buf
    have hsb_eq1 : m1.blocks sb = m.blocks sb := (hmu1.2 sb).trans (hslot_buf.agree sb hsb_not_buf)
    have hst_ne_buf : iw.stBid ≠ bufBid := by
      obtain ⟨stblk0, hstb0, _⟩ := hiw.1
      exact fun heq => hslot_buf.not_mem_of_some hstb0 (by simp [heq])
    have hne_sb_st : sb ≠ iw.stBid := fun heq => hsb_not_own (heq ▸ by simp [InflateWitness.ownedList])
    have hbuf_blk1 : ∃ bblk, m1.blocks bufBid = some bblk ∧ bblk.kind = .stack ∧ bblk.perm = .rw ∧ bblk.size = 4 := by
      obtain ⟨bblk, hbb, hbk, hbp, hbsz⟩ := hbuf_blk0
      exact ⟨bblk, (hmu1.2 bufBid).trans hbb, hbk, hbp, hbsz⟩
    have hs_st1 := hiw1.2.2.1
    have hai1 : readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_in" = some availIn0 :=
      (readNatField?_congr_block prog.tags hsb_eq1).trans hai0
    rcases hiw1.2.2.2.2.2.2.2.1 with ⟨mode0, hmode0_f, _, _⟩
    rcases hiw1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
      ⟨hold0, bits0, _, _, _, _, _, _, _, _, have0, _, _, _, hhold0_f, hbits0_f, hbits0_le, _, _, _, _, _, _, _, _, hhave0_f, _⟩
    obtain ⟨hav0_lt, hai1_rv⟩ := readVal_u32_of_readNatField?_schema hok_s rfl (by zlib_schema_field_tac) rfl hai1
    obtain ⟨hmode0_lt, hmode0_rv⟩ := readVal_u32_of_readNatField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hmode0_f
    obtain ⟨hhold0_lt, hhold0_rv⟩ := readVal_u64_of_readNatField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hhold0_f
    obtain ⟨hbits0_lt, hbits0_rv⟩ := readVal_u32_of_readNatField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hbits0_f
    obtain ⟨hhave0_lt, hhave0_rv⟩ := readVal_u32_of_readNatField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hhave0_f
    -- Use `SymHeap1` on `iw.stBid` during `if (state->mode != SYNC)` so `sb` is completely untouched!
    have sh1 := ((((SymHeap1.init (os := os) (hiw1.to_structAt_empty h)).withField
      (fld := "mode") (by zlib_schema_field_tac) hmode0_rv).withField
      (fld := "hold") (by zlib_schema_field_tac) hhold0_rv).withField
      (fld := "bits") (by zlib_schema_field_tac) hbits0_rv).withField
      (fld := "have") (by zlib_schema_field_tac) hhave0_rv
    -- 2. `state = (struct inflate_state FAR *)strm->state;`
    vc_step; try rw [vcExprR_cast_mk]
    refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
      (by zlib_schema_field_tac) (by decide) hs_st1 ?_
    dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
      vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, beq_self_eq_true, ↓reduceIte,
      Sem.assignOpToBin?, vcBindVal]
    refine ⟨by decide, rfl, Or.inr ⟨iw.stBid, 0, rfl⟩, ?_⟩
    rintro _ rfl
    -- 3. `if (strm->avail_in == 0 && state->bits < 8) return Z_BUF_ERROR;`
    have hfl_ai : fieldLayout? prog.tags (.structTy "z_stream_s") "avail_in" = some (8, .typedef "uInt" (.int .u32)) :=
      hok_s.fieldLayoutSome ⟨"avail_in", 8, .typedef "uInt" (.int .u32), 4, 4⟩
        (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? "avail_in" = some _)).1
    have hread_ai1 : readField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_in" =
        some (.int .u32 (BitVec.ofNat IntKind.u32.bits availIn0)) := by
      unfold readField?; rw [hfl_ai]; simpa [bind, Option.bind] using hai1_rv
    by_cases hbuf_err : availIn0 = 0 ∧ bits0 < 8
    · rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
      refine vcExprR_logAnd_true ?_ ?_
      · rw [vcExprR_binary_mk]
        refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
          (by zlib_schema_field_tac) (by decide) hread_ai1 ?_
        rw [hbuf_err.1]; vc_steps
        exact ⟨(1 : BV32) ≠ 0, rfl, by decide⟩
      · rw [vcExprR_binary_mk]
        refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl sh1.sAt
          (by zlib_schema_field_tac) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
        vc_steps
        rw [show (BitVec.ofNat IntKind.u32.bits bits0).toNat = bits0 by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hbits0_lt]
        try rw [show (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 8).toInt).toNat = 8 from by decide]
        try rw [show (BitVec.ofInt IntKind.i32.bits 8).toNat = 8 from by decide]
        rw [decide_eq_true (by omega)]
        try dsimp only [↓reduceIte]
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        vc_steps
        try dsimp only [SymState.exitFn, SymState.exitBlock, List.map]
        rw [freeStack_singleton_eq_dropBlks (let ⟨b0, hb0, hk0, _⟩ := hbuf_blk1; ⟨b0, hb0, hk0⟩)]
        exact ⟨⟨by decide, by decide⟩, rfl, hslot_buf.drop_libGlobalsOk hlib hlib1, .ptr sb soff,
          BitVec.ofInt IntKind.i32.bits (-5), rfl, rfl, Or.inl (hslot_buf.drop_memBlocksUnchanged hmu1)⟩
    · let regs_sync0 : RegEnv :=
        [("state", .ptr iw.stBid 0, .ptr (.structTy "inflate_state")),
         ("out", .undef, .int .u64), ("in", .undef, .int .u64),
         ("flags", .undef, .int .i32), ("len", .undef, .int .u32),
         ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]
      refine vcStmtListGen_if_join
        (fun s' => s' = { regs := regs_sync0, stack := [("buf", bufBid, .array (.int .u8) (some 4))], mem := m1, os := os })
        ?_ ?_
      · by_cases hav0 : availIn0 = 0
        · have hge8 : 8 ≤ bits0 := by omega
          refine vcExprR_logAnd_true ?_ ?_
          · rw [vcExprR_binary_mk]
            refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
              (by zlib_schema_field_tac) (by decide) hread_ai1 ?_
            rw [hav0]; vc_steps
            exact ⟨(1 : BV32) ≠ 0, rfl, by decide⟩
          · rw [vcExprR_binary_mk]
            refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl sh1.sAt
              (by zlib_schema_field_tac) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
            vc_steps
            rw [show (BitVec.ofNat IntKind.u32.bits bits0).toNat = bits0 by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hbits0_lt]
            try rw [show (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 8).toInt).toNat = 8 from by decide]
            try rw [show (BitVec.ofInt IntKind.i32.bits 8).toNat = 8 from by decide]
            rw [decide_eq_false (by omega)]
            try dsimp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨fun hc => False.elim (hc rfl), fun _ => ⟨fun hc => False.elim (hc rfl), fun _ => rfl⟩⟩
        · refine vcExprR_logAnd_false ?_
          rw [vcExprR_binary_mk]
          refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
            (by zlib_schema_field_tac) (by decide) hread_ai1 ?_
          vc_steps
          rw [show (BitVec.ofNat IntKind.u32.bits availIn0).toNat = availIn0 by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hav0_lt,
              decide_eq_false (by simp [beq_iff_eq]; omega)]
          try dsimp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨(0 : BV32) ≠ 0, rfl, fun hc => hc rfl, ⟨fun hc => False.elim (hc rfl), fun _ => rfl⟩⟩
      rintro _ rfl; dsimp only [regs_sync0]
      -- 4. `if (state->mode != SYNC) { ... }` joined at `P_sync`
      let P_sync : SymState → Prop := fun s' =>
        s'.stack = [("buf", bufBid, .array (.int .u8) (some 4))] ∧ s'.os = os ∧
        ∃ (lenV : Val) (hold1 bits1 have1 : Nat),
          s'.regs = [("state", .ptr iw.stBid 0, .ptr (.structTy "inflate_state")),
            ("out", .undef, .int .u64), ("in", .undef, .int .u64),
            ("flags", .undef, .int .i32), ("len", lenV, .int .u32),
            ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))] ∧
          bits1 ≤ 39 ∧
          InflateStateInv prog.tags gEnv s'.mem (.ptr sb soff) iw ∧
          LibGlobalsOk prog gEnv m0 os0 s'.mem os ∧
          TypedCell prog.tags s'.mem (.ptr sb soff) (.structTy "z_stream_s") ∧
          readNatField? prog.tags s'.mem (.ptr iw.stBid 0) "inflate_state" "mode" = some 16211 ∧
          readNatField? prog.tags s'.mem (.ptr iw.stBid 0) "inflate_state" "hold" = some hold1 ∧
          readNatField? prog.tags s'.mem (.ptr iw.stBid 0) "inflate_state" "bits" = some bits1 ∧
          readNatField? prog.tags s'.mem (.ptr iw.stBid 0) "inflate_state" "have" = some have1 ∧
          LocalEffect m_buf s'.mem os os [] (fun b => b = iw.stBid ∨ b = bufBid) (fun _ => False) (fun _ => False)
      refine vcStmtListGen_if_join P_sync ?_ ?_
      · -- Branch condition `state->mode != SYNC`
        rw [vcExprR_binary_mk]
        refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl sh1.sAt
          (by zlib_schema_field_tac) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
        refine vcExprR_var_enum h.base rfl rfl (by decide) enumConst_SYNC ?_
        vc_steps
        rw [show (BitVec.ofNat IntKind.u32.bits mode0).toNat = mode0 by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hmode0_lt]
        try rw [show (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 16211).toInt).toNat = 16211 from by decide]
        try rw [show (BitVec.ofInt IntKind.i32.bits 16211).toNat = 16211 from by decide]
        by_cases hmsync : mode0 = 16211
        · rw [decide_eq_false (by simp [bne_iff_ne]; omega)]
          try dsimp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
          exact ⟨rfl, rfl, .undef, hold0, bits0, have0, rfl, hbits0_le, hiw1, hlib1, htc1,
            hmsync ▸ hmode0_f, hhold0_f, hbits0_f, hhave0_f,
            le_widen (LocalEffect.of_roExt hro1) (fun _ h => by cases h) (fun _ h => False.elim h)⟩
        · rw [decide_eq_true (by simp [bne_iff_ne]; omega)]
          try dsimp only [↓reduceIte]
          refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
          dsimp only [kJoinOf]
          -- (a) `state->mode = SYNC;`
          vc_step; sh_write1 sh1
          refine vcExprR_var_enum h.base rfl rfl (by decide) enumConst_SYNC ?_
          symheap_arrow_rhs1 sh1 , "mode" , ⟨"mode", 8, .typedef "inflate_mode" (.int .u32), 4, 4⟩ , (.int .u32 (BitVec.ofInt IntKind.u32.bits 16211))
          -- (b) `state->hold >>= state->bits & 7;`
          have h7_bv : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 7).toInt = 7 := by decide
          vc_step; sh_write1 sh1; rw [vcExprR_binary_mk]
          refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl sh1.sAt
            (by zlib_schema_field_tac) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
          vc_steps
          try rw [h7_bv]
          have hsh_lt : ((BitVec.ofNat IntKind.u32.bits bits0 &&& 7).toNat : Int) < 64 := by
            have : (BitVec.ofNat IntKind.u32.bits bits0 &&& 7).toNat ≤ 7 := by
              rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
            omega
          let shAmt : Nat := (BitVec.ofNat IntKind.u32.bits bits0 &&& 7).toNat
          let holdA : BV64 := BitVec.ofNat IntKind.u64.bits hold0 >>> shAmt
          refine sh1.vc_assign_comp_by_mem rfl
            (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? "hold" = some ⟨"hold", 96, .int .u64, 8, 8⟩)).1
            rfl rfl (by decide) (by vc_field_vals_tac) (fun _ hp => by cases hp) ?_
          vc_steps
          try rw [h7_bv]
          refine ⟨⟨by omega, hsh_lt⟩, ⟨_, rfl⟩, fun m_cur sh1 => ?_⟩
          try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
          -- (c) `state->bits -= state->bits & 7;`
          vc_step; sh_write1 sh1; rw [vcExprR_binary_mk]
          refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl sh1.sAt
            (by zlib_schema_field_tac) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
          vc_steps
          try rw [h7_bv]
          let bitsA_nat : Nat := bits0 - bits0 % 8
          have hb_nat : (BitVec.ofNat IntKind.u32.bits bits0).toNat = bits0 := by
            dsimp only [IntKind.bits]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          have hshAmt_eq : shAmt = bits0 % 8 := by
            dsimp only [shAmt]; rw [BitVec.toNat_and, hb_nat]
            change (bits0 &&& 7) = bits0 % 8
            have h8_and : ∀ (f : Fin 40), (f.val &&& 7) = f.val % 8 := by decide
            exact h8_and ⟨bits0, by omega⟩
          have hbitsA_bv : BitVec.ofNat IntKind.u32.bits bits0 - (BitVec.ofNat IntKind.u32.bits bits0 &&& 7) =
              BitVec.ofNat IntKind.u32.bits bitsA_nat := by
            have hsh_nat : (BitVec.ofNat IntKind.u32.bits bits0 &&& 7).toNat = bits0 % 8 := hshAmt_eq
            have hle_bv : (BitVec.ofNat IntKind.u32.bits bits0 &&& 7) ≤ BitVec.ofNat IntKind.u32.bits bits0 :=
              BitVec.le_def.mpr (by rw [hsh_nat, hb_nat]; omega)
            apply BitVec.eq_of_toNat_eq
            have hmod_bA : bitsA_nat % 2 ^ IntKind.u32.bits = bitsA_nat :=
              Nat.mod_eq_of_lt (by dsimp only [bitsA_nat, IntKind.bits]; omega)
            rw [BitVec.toNat_sub_of_le hle_bv, hb_nat, hsh_nat, BitVec.toNat_ofNat, hmod_bA]
          refine sh1.vc_assign_comp_by_mem rfl
            (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? "bits" = some ⟨"bits", 104, .int .u32, 4, 4⟩)).1
            rfl rfl (by decide) (by vc_field_vals_tac) (fun _ hp => by cases hp) ?_
          vc_steps
          try rw [h7_bv]
          rw [hbitsA_bv]
          refine ⟨⟨_, rfl⟩, fun m_cur sh1 => ?_⟩
          try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
          -- (d) `len = 0;`
          vc_steps
          refine ⟨⟨_, rfl⟩, ?_⟩
          -- (e) `while (state->bits >= 8) { ... }`
          try rw [vcStmtListGen_cons_mk]
          refine vcStmtGen_whileLoop_intro ?_ ?_
          · obtain ⟨bblk1, hbblk1, hbk1, hbp1, hbsz1⟩ := hbuf_blk1
            have hbuf_pre : sh1.mem.blocks bufBid = some bblk1 :=
              (sh1.eff.2.2.1 bufBid (by simp [hbblk1]) (by
                rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hst_ne_buf hrb) id id).trans hbblk1
            have hrv_holdA : Sem.readVal (progOfTUs Zlib.allFiles).tags sh1.mem iw.stBid (Int64.ofInt 96) (.int .u64) =
                some (.int .u64 holdA) := by
              rw [← h.prog_tags_eq]
              exact sh1.sAt.readField (fld := "hold") (by zlib_schema_field_tac) (by vc_field_vals_tac)
            have hrv_bitsA : Sem.readVal (progOfTUs Zlib.allFiles).tags sh1.mem iw.stBid (Int64.ofInt 104) (.int .u32) =
                some (.int .u32 (BitVec.ofNat IntKind.u32.bits bitsA_nat)) := by
              rw [← h.prog_tags_eq]
              exact sh1.sAt.readField (fld := "bits") (by zlib_schema_field_tac) (by vc_field_vals_tac)
            have hmeas_init : (match ([("state", .ptr iw.stBid 0, .ptr (.structTy "inflate_state")),
                  ("out", .undef, .int .u64), ("in", .undef, .int .u64),
                  ("flags", .undef, .int .i32), ("len", .int .u32 0, .int .u32),
                  ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))] : RegEnv).lookup "state" with
                | some (.ptr stBid 0, _) =>
                  match Sem.readVal (progOfTUs Zlib.allFiles).tags sh1.mem stBid (Int64.ofInt 104) (.int .u32) with
                  | some (.int .u32 b) => b.toNat | _ => 0
                | _ => 0) = bitsA_nat := by
              change (match Sem.readVal (progOfTUs Zlib.allFiles).tags sh1.mem iw.stBid (Int64.ofInt 104) (.int .u32) with
                | some (.int .u32 b) => b.toNat | _ => 0) = bitsA_nat
              rw [hrv_bitsA]
              dsimp only [IntKind.bits]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            exact ⟨rfl, rfl, iw.stBid, bufBid, .ptr sb soff, _, 0, bitsA_nat, holdA, bblk1, rfl, rfl, rfl,
              hst_ne_buf.symm, hbuf_pre, hbk1, hbp1, hbsz1,
              fun b0 hb0 => by rw [hbuf_pre] at hb0; cases hb0; exact BlockMetaEq.refl bblk1,
              fun j hj => by omega, by omega, by omega, by omega, hmeas_init,
              Nat.le_refl _, fun _ _ _ => rfl,
              fun st0 h0 => ⟨st0, h0, BlockMetaEq.refl st0, fun _ _ => rfl⟩,
              sh1.sAt.cell.choose, sh1.sAt.cell.choose_spec.1, hrv_holdA, hrv_bitsA⟩
          · obtain ⟨bblk1, hbblk1, hbk1, hbp1, hbsz1⟩ := hbuf_blk1
            have hbuf_pre : sh1.mem.blocks bufBid = some bblk1 :=
              (sh1.eff.2.2.1 bufBid (by simp [hbblk1]) (by
                rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hst_ne_buf hrb) id id).trans hbblk1
            rintro nL sL ⟨hosL, hstkL, stL, bufL, strmVL, strmTyL, lenL, bitsL, holdL, bblkL, hstk_eq, hregs0_eq, hregs1_eq,
              hne_bsL, hbufL, hbkL, hbpL, hbszL, hbuf_metaL, hbuf_concrL, hlen_bdL, hbits_modL, hbits_leL, hn_eqL,
              hnextL, hoth_memL, hst_bytesL, st1L, hst1L, hrv_holdL, hrv_bitsL⟩
            rw [hstk_eq] at hstkL
            have hbuf_eq : bufL = bufBid := by
              injection hstk_eq with h1 _; injection h1 with _ h2; injection h2 with h3 _; exact h3.symm
            subst bufL
            injection hregs0_eq with hr1 hr_tl; injection hr1 with _ hr1v; injection hr1v with hr1p _
            injection hr1p with hst_eq_L _; subst stL
            injection hr_tl with _ hr_tl2; injection hr_tl2 with _ hr_tl3; injection hr_tl3 with _ hr_tl4
            injection hr_tl4 with _ hr_tl5; injection hr_tl5 with hr6 _; injection hr6 with _ hr6v
            injection hr6v with hstrmVL hstrmTyL; subst strmVL strmTyL
            rcases sL with ⟨regsL, stackL, memL, osL⟩
            dsimp only at hosL hstkL hregs1_eq hbufL hnextL hoth_memL hst_bytesL hst1L hrv_holdL hrv_bitsL
            subst osL stackL regsL
            have hfl_hold : fieldLayout? prog.tags (.structTy "inflate_state") "hold" = some (96, .int .u64) :=
              hok_i.fieldLayoutSome ⟨"hold", 96, .int .u64, 8, 8⟩
                (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? "hold" = some _)).1
            have hfl_bits : fieldLayout? prog.tags (.structTy "inflate_state") "bits" = some (104, .int .u32) :=
              hok_i.fieldLayoutSome ⟨"bits", 104, .int .u32, 4, 4⟩
                (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? "bits" = some _)).1
            have hrv_bitsL' : Sem.readVal prog.tags memL iw.stBid (Int64.ofInt 104) (.int .u32) =
                some (.int .u32 (BitVec.ofNat IntKind.u32.bits bitsL)) := h.prog_tags_eq ▸ hrv_bitsL
            have hrv_holdL' : Sem.readVal prog.tags memL iw.stBid (Int64.ofInt 96) (.int .u64) =
                some (.int .u64 holdL) := h.prog_tags_eq ▸ hrv_holdL
            rw [vcExprR_binary_mk]
            refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
              (by zlib_schema_field_tac) (by decide) (by
                unfold readField?; rw [hfl_bits]; simpa [bind, Option.bind] using hrv_bitsL') ?_
            vc_steps
            obtain ⟨st_sh, hst_sh, hst_sh_meta, _⟩ := hst_bytesL _ sh1.sAt.cell.choose_spec.1
            rw [hst1L] at hst_sh; cases hst_sh
            have hst1_rw : st1L.perm = .rw := hst_sh_meta.2.2.1.trans (sh1.sAt.cell.choose_spec.2.1 rfl)
            have hst1_sz_ge : 8328 ≤ st1L.size := by
              have := sh1.sAt.cell.choose_spec.2.2.1; rw [inBounds_iff] at this
              rw [hst_sh_meta.1]; simpa [inflateStateSchema] using this.2
            have hst1_al8 : Mem.isAligned st1L (Int64.ofInt 96) 8 = true := by
              have h0 : Mem.isAligned sh1.sAt.cell.choose (Int64.ofInt 96) 8 = true := by
                have hbase := isAligned_iff.mp sh1.sAt.cell.choose_spec.2.2.2
                dsimp only [inflateStateSchema] at hbase
                have h0z : (0 : Int64).toInt.toNat = 0 := rfl
                have h96 : (Int64.ofInt 96).toInt = 96 ∧ (Int64.ofInt 96).toInt.toNat = 96 := by decide
                rw [h0z, Nat.add_zero] at hbase
                have hbm8 : sh1.sAt.cell.choose.baseAddr.toNat % 8 = 0 := hbase.2.2
                rw [isAligned_iff, h96.2, h96.1]
                exact ⟨by decide, by decide, by rw [Nat.add_mod, hbm8]⟩
              simpa [Mem.isAligned, hst_sh_meta.2.2.2.2] using h0
            have hst1_al4 : Mem.isAligned st1L (Int64.ofInt 104) 4 = true := by
              have h0 : Mem.isAligned sh1.sAt.cell.choose (Int64.ofInt 104) 4 = true := by
                have hbase := isAligned_iff.mp sh1.sAt.cell.choose_spec.2.2.2
                dsimp only [inflateStateSchema] at hbase
                have h0z : (0 : Int64).toInt.toNat = 0 := rfl
                have h104 : (Int64.ofInt 104).toInt = 104 ∧ (Int64.ofInt 104).toInt.toNat = 104 := by decide
                rw [h0z, Nat.add_zero] at hbase
                have hbm8 : sh1.sAt.cell.choose.baseAddr.toNat % 8 = 0 := hbase.2.2
                have hbm4 : sh1.sAt.cell.choose.baseAddr.toNat % 4 = 0 := by
                  rw [← Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8), hbm8]
                rw [isAligned_iff, h104.2, h104.1]
                exact ⟨by decide, by decide, by rw [Nat.add_mod, hbm4]⟩
              simpa [Mem.isAligned, hst_sh_meta.2.2.2.2] using h0
            by_cases hge8L : 8 ≤ bitsL
            · have hge8_bv : 8 ≤ (BitVec.ofNat IntKind.u32.bits bitsL).toNat := by
                dsimp only [IntKind.bits]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hge8L
              try rw [show (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 8).toInt).toNat = 8 from by decide]
              try rw [show (BitVec.ofInt IntKind.i32.bits 8).toNat = 8 from by decide]
              rw [decide_eq_true (by dsimp only [IntKind.bits]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
              try dsimp only [↓reduceIte]
              refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
              have hlen_lt4 : lenL < 4 := by omega
              have hlen_inc : BitVec.ofNat IntKind.u32.bits lenL + 1 = BitVec.ofNat IntKind.u32.bits (lenL + 1) := by
                apply BitVec.eq_of_toNat_eq
                have h1 : (1 : BitVec IntKind.u32.bits).toNat = 1 := rfl
                rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
                dsimp only [IntKind.bits]; omega
              have hptr_buf : evalPtrAdd zlibPointerConfig prog.tags memL (.ptr bufBid 0) (.int .u8) lenL =
                  some (.ptr bufBid (Int64.ofInt lenL)) := by
                by_cases hkz : ((lenL : Int) == 0 && zlibPointerConfig.allowAddZeroAny)
                · have hlz : lenL = 0 := by simp at hkz; exact hkz.1
                  subst hlz; simp [evalPtrAdd, zlibPointerConfig]
                · have hkz_f : ((lenL : Int) == 0 && zlibPointerConfig.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hkz
                  have hsz1 : sizeofTy prog.tags (.int .u8) = 1 := by
                    rw [sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]
                  unfold evalPtrAdd
                  simp only [hkz_f, Bool.false_eq_true, ↓reduceIte, hbufL, hsz1, bind, Option.bind, guard, Pure.pure]
                  have hnew : (0 : Int64).toInt + (lenL : Int) * max (1 : Int) ((1 : Nat) : Int) = lenL := by
                    have h1 : (0 : Int64).toInt = 0 := rfl
                    have h2 : max (1 : Int) ((1 : Nat) : Int) = 1 := rfl
                    rw [h1, h2]; omega
                  rw [hnew, decide_eq_true (by omega), decide_eq_true (by omega)]
                  rfl
              have hin_b : Mem.inBounds bblkL (Int64.ofInt lenL) (Mem.encodeInt .u8 (BitVec.ofInt IntKind.u8.bits (holdL.toNat : Int))).length = true := by
                rw [encodeInt_length, inBounds_iff, hbszL, int64_ofInt_toInt (by omega) (by omega)]
                dsimp only [IntKind.bytes, IntKind.bits]; omega
              obtain ⟨m_b1, hm_b1⟩ := writeBytes_eq_some hbufL hbpL hin_b
              obtain ⟨hnb1, hne1, _, blk_01, bblkL', hb01, _, _, hbblkL', hwa1⟩ := writeBytes_spec hm_b1
              rw [hbufL] at hb01; cases hb01
              have hbv_u8 : BitVec.ofInt IntKind.u8.bits ((BitVec.ofInt IntKind.u8.bits (holdL.toNat : Int)).toNat : Int) =
                  BitVec.ofInt IntKind.u8.bits (holdL.toNat : Int) := by
                dsimp only [IntKind.bits]
                exact (BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)
              have hal_b1 : Mem.isAligned bblkL (Int64.ofInt lenL) 1 = true :=
                isAligned_one (by rw [int64_ofInt_toInt (by omega) (by omega)]; omega)
              have hwr_buf_val : Sem.writeVal memL bufBid (Int64.ofInt lenL) (.int .u8)
                  (.int .u8 (BitVec.ofInt IntKind.u8.bits (holdL.toNat : Int))) = some m_b1 := by
                unfold Sem.writeVal
                simp only [CTy.isConst, Bool.not_false, CTy.unqual, CTy.intKind?, hbufL,
                  IntKind.align, IntKind.bytes, IntKind.bits, hal_b1, valAsInt?, IntKind.signed,
                  Bool.false_eq_true, ↓reduceIte, guard, bind, Option.bind, Pure.pure]
                rw [← hm_b1]; congr 2 <;> exact hbv_u8
              have hbuf_concrL' : ∀ j < lenL + 1, ∃ u : UInt8, bblkL'.bytes j = .byte u := by
                intro j hj
                have h0 : (Int64.ofInt (lenL : Int)).toInt.toNat = lenL := by
                  rw [int64_ofInt_toInt (by omega) (by omega)]; omega
                have hlen1 : (Mem.encodeInt .u8 (BitVec.ofInt IntKind.u8.bits (holdL.toNat : Int))).length = 1 := by
                  rw [encodeInt_length]; rfl
                by_cases hjl : j = lenL
                · subst j
                  have hwb := hwa1.2 lenL
                  rw [ite_eq_left_iff.mpr (fun hnot => False.elim (hnot ⟨by omega, by rw [hlen1, h0]; omega⟩)),
                      h0, Nat.sub_self] at hwb
                  exact ⟨UInt8.ofNat ((BitVec.ofInt IntKind.u8.bits (holdL.toNat : Int)).toNat % 256),
                    by simpa [Mem.encodeInt, IntKind.bytes, IntKind.bits] using hwb⟩
                · rw [hwa1.2 j, ite_eq_right_iff.mpr (fun ⟨h1, h2⟩ => False.elim (by rw [hlen1, h0] at h2; omega))]
                  exact hbuf_concrL j (by omega)
              have hst_m_b1 : m_b1.blocks iw.stBid = memL.blocks iw.stBid := hne1 iw.stBid hne_bsL.symm
              have hin_hold : Mem.inBounds st1L (Int64.ofInt 96) 8 = true := by
                rw [inBounds_iff, int64_ofInt_toInt (by decide) (by decide)]; omega
              obtain ⟨m_b2, hm_b2⟩ := writeBytes_eq_some (hst_m_b1.trans hst1L) hst1_rw
                (bs := Mem.encodeInt .u64 (holdL >>> 8)) (by rw [encodeInt_length]; exact hin_hold)
              obtain ⟨hnb2, hne2, _, blk_02, st2L, hb02, _, _, hst2L, hwa2⟩ := writeBytes_spec hm_b2
              rw [hst_m_b1.trans hst1L] at hb02; cases hb02
              have hin_bits : Mem.inBounds st2L (Int64.ofInt 104) 4 = true := by
                rw [inBounds_iff, hwa2.1.1, int64_ofInt_toInt (by decide) (by decide)]; omega
              obtain ⟨m_b3, hm_b3⟩ := writeBytes_eq_some hst2L (hwa2.1.2.2.1.trans hst1_rw)
                (bs := Mem.encodeInt .u32 (BitVec.ofNat IntKind.u32.bits (bitsL - 8)))
                (by rw [encodeInt_length]; exact hin_bits)
              obtain ⟨hnb3, hne3, _, blk_03, st3L, hb03, _, _, hst3L, hwa3⟩ := writeBytes_spec hm_b3
              rw [hst2L] at hb03; cases hb03
              vc_steps
              dsimp only [vcReadHeapPlace, CTy.unqual, CTy.decay]
              vc_steps
              refine ⟨⟨_, rfl⟩, ?_⟩
              rw [show (BitVec.ofNat IntKind.u32.bits lenL).toNat = lenL by dsimp only [IntKind.bits]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], hptr_buf]
              try rw [vcExprR_cast_mk]
              try rw [vcExprR_paren_mk]
              refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
                (by zlib_schema_field_tac) (by decide) (by
                  unfold readField?; rw [hfl_hold]; simpa [bind, Option.bind] using hrv_holdL') ?_
              dsimp only [vcAssignPlaceFinish, Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.castVal,
                CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.ofIntCast, valIntNum, IntKind.signed]
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨⟨bblkL, hbufL⟩, (fun _ h => by cases h), ⟨_, rfl⟩, ?_⟩
              rw [hbv_u8, hwr_buf_val]; vc_steps
              rw [vcExprDiscard_assign_arrow_mk]; vc_steps
              rw [hfl_hold]
              dsimp only [CTy.isConst, CTy.unqual]
              simp only [Bool.false_eq_true, ↓reduceIte]
              vc_steps
              dsimp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
              rw [show Int64.ofInt ((0 : Int64).toInt + (96 : Nat)) = Int64.ofInt 96 from rfl]
              refine ⟨⟨st1L, hst_m_b1.trans hst1L⟩, (fun _ h => by cases h), ?_⟩
              rw [readVal_eq_of_blocks_eq prog.tags hst_m_b1, hrv_holdL']
              vc_steps
              have hbv_hold8 : BitVec.ofInt IntKind.u64.bits ((holdL >>> 8).toNat : Int) = holdL >>> 8 := by
                dsimp only [IntKind.bits]
                exact (BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)
              have hwr_hold_val : Sem.writeVal m_b1 iw.stBid (Int64.ofInt 96) (.int .u64) (.int .u64 (holdL >>> 8)) = some m_b2 := by
                unfold Sem.writeVal
                simp only [CTy.isConst, Bool.not_false, CTy.unqual, CTy.intKind?, hst_m_b1, hst1L,
                  IntKind.align, IntKind.bytes, IntKind.bits, hst1_al8, valAsInt?, IntKind.signed,
                  Bool.false_eq_true, ↓reduceIte, guard, bind, Option.bind, Pure.pure]
                rw [← hm_b2]; congr 2 <;> exact hbv_hold8
              refine ⟨⟨by decide, by decide⟩, ?_⟩
              try dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
                Sem.ofIntCast, valIntNum, IntKind.signed]
              try rw [ite_cond_eq_false _ _ (eq_false Bool.false_ne_true)]
              try rw [show (BitVec.ofInt IntKind.i32.bits 8).toInt.toNat = 8 from by decide]
              try rw [show (8 : BitVec IntKind.i32.bits).toInt.toNat = 8 from by decide]
              try rw [hbv_hold8]
              refine ⟨⟨_, rfl⟩, ?_⟩
              rw [hwr_hold_val]; vc_steps
              have hrv_bits_b2 : Sem.readVal prog.tags m_b2 iw.stBid (Int64.ofInt 104) (.int .u32) =
                  some (.int .u32 (BitVec.ofNat IntKind.u32.bits bitsL)) := by
                refine readVal_int_congr_bytes (hst_m_b1.trans hst1L) hst2L
                  (by rw [sizeofTy_int]; exact hin_bits)
                  (by simpa [Mem.isAligned, alignofTy_int, IntKind.align, IntKind.bytes, IntKind.bits, hwa2.1.2.2.2.2] using hst1_al4)
                  (fun j hj => by
                    rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj
                    have h104 : (Int64.ofInt 104).toInt.toNat = 104 := by decide
                    have h96 : (Int64.ofInt 96).toInt.toNat = 96 := by decide
                    have hlen8 : (Mem.encodeInt .u64 (holdL >>> 8)).length = 8 := by rw [encodeInt_length]; rfl
                    rw [h104, hwa2.2 (104 + j), ite_eq_right_iff.mpr (fun ⟨_, h2⟩ => by rw [hlen8, h96] at h2; omega)])
                  (by rwa [readVal_eq_of_blocks_eq prog.tags hst_m_b1])
              rw [vcExprDiscard_assign_arrow_mk]; vc_steps
              rw [hfl_bits]
              dsimp only [CTy.isConst, CTy.unqual]
              simp only [Bool.false_eq_true, ↓reduceIte]
              vc_steps
              dsimp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
              rw [show Int64.ofInt ((0 : Int64).toInt + (104 : Nat)) = Int64.ofInt 104 from rfl]
              refine ⟨⟨st2L, hst2L⟩, (fun _ h => by cases h), ?_⟩
              rw [hrv_bits_b2]
              vc_steps
              try dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
                Sem.ofIntCast, valIntNum, IntKind.signed]
              try rw [ite_cond_eq_false _ _ (eq_false Bool.false_ne_true)]
              have hbits_sub8 : BitVec.ofNat IntKind.u32.bits bitsL - 8 =
                  BitVec.ofNat IntKind.u32.bits (bitsL - 8) := by
                apply BitVec.eq_of_toNat_eq
                have h8 : (8 : BitVec IntKind.u32.bits).toNat = 8 := rfl
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h8]; exact hge8_bv)),
                    h8, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
                dsimp only [IntKind.bits]; omega
              try rw [show BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 8).toInt = (8 : BitVec IntKind.u32.bits) from by decide]
              try rw [show BitVec.ofInt IntKind.u32.bits 8 = (8 : BitVec IntKind.u32.bits) from by decide]
              have hbv_bits8 : BitVec.ofInt IntKind.u32.bits ((BitVec.ofNat IntKind.u32.bits (bitsL - 8)).toNat : Int) =
                  BitVec.ofNat IntKind.u32.bits (bitsL - 8) := by
                dsimp only [IntKind.bits]
                exact (BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)
              have hwr_bits_val : Sem.writeVal m_b2 iw.stBid (Int64.ofInt 104) (.int .u32)
                  (.int .u32 (BitVec.ofNat IntKind.u32.bits (bitsL - 8))) = some m_b3 := by
                unfold Sem.writeVal
                simp only [CTy.isConst, Bool.not_false, CTy.unqual, CTy.intKind?, hst2L,
                  IntKind.align, IntKind.bytes, IntKind.bits,
                  show Mem.isAligned st2L (Int64.ofInt 104) 4 = true from
                    by simpa [Mem.isAligned, hwa2.1.2.2.2.2] using hst1_al4,
                  valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, guard, bind, Option.bind, Pure.pure]
                rw [← hm_b3]; congr 2 <;> exact hbv_bits8
              rw [hbits_sub8]; try rw [hbv_bits8]
              refine ⟨⟨_, rfl⟩, ?_⟩
              rw [hwr_bits_val]; vc_steps
              try dsimp only [SymState.exitBlock, List.length_cons, List.length_nil, Nat.sub_self,
                List.drop, List.take, List.map]
              try rw [freeStack_nil]
              have hrv_hold3 : Sem.readVal (progOfTUs Zlib.allFiles).tags m_b3 iw.stBid (Int64.ofInt 96) (.int .u64) =
                  some (.int .u64 (holdL >>> 8)) := by
                have hrv2 : Sem.readVal prog.tags m_b2 iw.stBid (Int64.ofInt 96) (.int .u64) = some (.int .u64 (holdL >>> 8)) :=
                  readVal_writeVal_same_int prog.tags (hst_m_b1.trans hst1L) hwr_hold_val
                rw [← h.prog_tags_eq]
                refine readVal_int_congr_bytes hst2L hst3L
                  (by rw [sizeofTy_int]; simpa [Mem.inBounds, IntKind.bytes, IntKind.bits, hwa3.1.1, hwa2.1.1] using hin_hold)
                  (by simpa [Mem.isAligned, alignofTy_int, IntKind.align, IntKind.bytes, IntKind.bits, hwa3.1.2.2.2.2, hwa2.1.2.2.2.2] using hst1_al8)
                  (fun j hj => by
                    rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj
                    have h96 : (Int64.ofInt 96).toInt.toNat = 96 := by decide
                    have h104 : (Int64.ofInt 104).toInt.toNat = 104 := by decide
                    rw [h96, hwa3.2 (96 + j), ite_eq_right_iff.mpr (fun ⟨h1, _⟩ => by rw [h104] at h1; omega)]) hrv2
              have hrv_bits3 : Sem.readVal (progOfTUs Zlib.allFiles).tags m_b3 iw.stBid (Int64.ofInt 104) (.int .u32) =
                  some (.int .u32 (BitVec.ofNat IntKind.u32.bits (bitsL - 8))) := by
                rw [← h.prog_tags_eq]; exact readVal_writeVal_same_int prog.tags hst2L hwr_bits_val
              have hmeas3 : (match (some (.ptr iw.stBid 0, .ptr (.structTy "inflate_state")) : Option (Val × CTy)) with
                  | some (.ptr stBid 0, _) =>
                    match Sem.readVal (progOfTUs Zlib.allFiles).tags m_b3 stBid (Int64.ofInt 104) (.int .u32) with
                    | some (.int .u32 b) => b.toNat | _ => 0
                  | _ => 0) = bitsL - 8 := by
                change (match Sem.readVal (progOfTUs Zlib.allFiles).tags m_b3 iw.stBid (Int64.ofInt 104) (.int .u32) with
                  | some (.int .u32 b) => b.toNat | _ => 0) = bitsL - 8
                rw [hrv_bits3]
                dsimp only [IntKind.bits]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
              refine ⟨by rw [hmeas3]; omega,
                iw.stBid, bufBid, .ptr sb soff, _, lenL + 1, bitsL - 8, holdL >>> 8, bblkL',
                rfl, rfl, by rw [show BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl, hlen_inc],
                hne_bsL, (hne3 bufBid hne_bsL).trans ((hne2 bufBid hne_bsL).trans hbblkL'),
                hwa1.1.2.2.2.1.trans hbkL, hwa1.1.2.2.1.trans hbpL, hwa1.1.1.trans hbszL,
                fun b0 hb0 => (hbuf_metaL b0 hb0).trans hwa1.1,
                hbuf_concrL', by omega, by omega, by omega, hmeas3,
                by rw [hnb3, hnb2, hnb1]; exact hnextL,
                fun x hx1 hx2 => (hne3 x hx1).trans ((hne2 x hx1).trans ((hne1 x hx2).trans (hoth_memL x hx1 hx2))),
                fun st0 h0 => by
                  obtain ⟨st_mid, hmid, hm_mid, hb_mid⟩ := hst_bytesL st0 h0
                  rw [hst1L] at hmid; cases hmid
                  refine ⟨st3L, hst3L, hm_mid.trans (hwa2.1.trans hwa3.1), fun i hi => ?_⟩
                  have h96 : (Int64.ofInt 96).toInt.toNat = 96 := by decide
                  have h104 : (Int64.ofInt 104).toInt.toNat = 104 := by decide
                  have hl2 : (Mem.encodeInt .u64 (holdL >>> 8)).length = 8 := by rw [encodeInt_length]; rfl
                  have hl3 : (Mem.encodeInt .u32 (BitVec.ofNat IntKind.u32.bits (bitsL - 8))).length = 4 := by rw [encodeInt_length]; rfl
                  rw [hwa3.2 i, ite_eq_right_iff.mpr (fun ⟨h1, h2⟩ => by rw [h104] at h1 h2; rw [hl3] at h2; omega),
                      hwa2.2 i, ite_eq_right_iff.mpr (fun ⟨h1, h2⟩ => by rw [h96] at h1 h2; rw [hl2] at h2; omega)]
                  exact hb_mid i hi,
                st3L, hst3L, hrv_hold3, hrv_bits3⟩
            · -- Loop exit (`bitsL = 0`, `lenL ≤ 4`)
              try rw [show (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 8).toInt).toNat = 8 from by decide]
              try rw [show (BitVec.ofInt IntKind.i32.bits 8).toNat = 8 from by decide]
              rw [decide_eq_false (by dsimp only [IntKind.bits]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
              try dsimp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
              have hbitsL_zero : bitsL = 0 := by omega
              have hle_m1_L : LocalEffect m1 memL os os [] (fun b => b = iw.stBid ∨ b = bufBid)
                  (fun _ => False) (fun _ => False) := by
                have hsh1_mb : LocalEffect m1 sh1.mem os os [] (fun b => b = iw.stBid ∨ b = bufBid)
                    (fun _ => False) (fun _ => False) :=
                  le_widen sh1.eff (fun r hr => by simp at hr; subst hr; exact Or.inr (Or.inl rfl))
                    (fun _ h => False.elim h)
                have hL_eff : LocalEffect sh1.mem memL os os [] (fun b => b = iw.stBid ∨ b = bufBid)
                    (fun _ => False) (fun _ => False) := by
                  refine ⟨hnextL, rfl,
                    fun b _ _ hnm _ => hoth_memL b (fun h => hnm (Or.inl h)) (fun h => hnm (Or.inr h)),
                    fun b blk hbm htm _ => ?_,
                    fun _ h => False.elim h,
                    fun b blk hn hs => by
                      exfalso
                      by_cases h1 : b = iw.stBid
                      · subst h1; rw [sh1.sAt.cell.choose_spec.1] at hn; cases hn
                      · by_cases h2 : b = bufBid
                        · subst h2; rw [hbuf_pre] at hn; cases hn
                        · rw [hoth_memL b h1 h2, hn] at hs; cases hs⟩
                  rcases htm with h | (rfl | rfl)
                  · exact False.elim (touchesBlock_nil b h)
                  · obtain ⟨st1, hst1, hmeta, _⟩ := hst_bytesL blk hbm
                    exact ⟨st1, hst1, hmeta, fun hnm _ _ => False.elim (hnm (Or.inl rfl))⟩
                  · exact ⟨bblkL, hbufL, hbuf_metaL blk hbm, fun hnm _ _ => False.elim (hnm (Or.inr rfl))⟩
                exact hsh1_mb.trans_same hL_eff
              have hle_buf_L : LocalEffect m_buf memL os os [] (fun b => b = iw.stBid ∨ b = bufBid)
                  (fun _ => False) (fun _ => False) :=
                LocalEffect.step_roExt_left hro1 hle_m1_L
              -- (f) `state->have = 0;`
              have hin_hv : Mem.inBounds st1L (Int64.ofInt 156) 4 = true := by
                rw [inBounds_iff, int64_ofInt_toInt (by decide) (by decide)]; omega
              have hal_hv : Mem.isAligned st1L (Int64.ofInt 156) 4 = true := by
                have h0 : Mem.isAligned sh1.sAt.cell.choose (Int64.ofInt 156) 4 = true := by
                  have hbase := isAligned_iff.mp sh1.sAt.cell.choose_spec.2.2.2
                  dsimp only [inflateStateSchema] at hbase
                  have h0z : (0 : Int64).toInt.toNat = 0 := rfl
                  have h156i : (Int64.ofInt 156).toInt = 156 ∧ (Int64.ofInt 156).toInt.toNat = 156 := by decide
                  rw [h0z, Nat.add_zero] at hbase
                  have hbm8 : sh1.sAt.cell.choose.baseAddr.toNat % 8 = 0 := hbase.2.2
                  have hbm4 : sh1.sAt.cell.choose.baseAddr.toNat % 4 = 0 := by
                    rw [← Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8), hbm8]
                  rw [isAligned_iff, h156i.2, h156i.1]
                  exact ⟨by decide, by decide, by rw [Nat.add_mod, hbm4]⟩
                simpa [Mem.isAligned, hst_sh_meta.2.2.2.2] using h0
              obtain ⟨m_hv, hm_hv⟩ := writeBytes_eq_some hst1L hst1_rw
                (bs := Mem.encodeInt .u32 0) (by rw [encodeInt_length]; exact hin_hv)
              obtain ⟨hnb_hv, hne_hv, _, blk0_hv, st_hv, hb0_hv, _, _, hst_hv, hwa_hv⟩ := writeBytes_spec hm_hv
              rw [hst1L] at hb0_hv; cases hb0_hv
              have hwr_hv_val : Sem.writeVal memL iw.stBid (Int64.ofInt 156) (.int .u32) (.int .u32 0) = some m_hv := by
                unfold Sem.writeVal
                simp only [CTy.isConst, Bool.not_false, CTy.unqual, CTy.intKind?, hst1L,
                  IntKind.align, IntKind.bytes, IntKind.bits, hal_hv, valAsInt?, IntKind.signed,
                  Bool.false_eq_true, ↓reduceIte, guard, bind, Option.bind]
                exact hm_hv
              vc_steps
              rw [vcExprDiscard_assign_arrow_mk]; vc_steps
              have hfl_hv : fieldLayout? prog.tags (.structTy "inflate_state") "have" = some (156, .int .u32) :=
                hok_i.fieldLayoutSome ⟨"have", 156, .int .u32, 4, 4⟩
                  (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? "have" = some _)).1
              rw [hfl_hv]
              dsimp only [CTy.isConst, CTy.unqual]
              simp only [Bool.false_eq_true, ↓reduceIte]
              vc_steps
              dsimp only [vcAssignPlaceFinish, Sem.assignOpToBin?, vcCast, vcPureCast?,
                Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.ofIntCast, valIntNum, IntKind.signed]
              simp only [Bool.false_eq_true, eq_self, ↓reduceIte]
              rw [show Int64.ofInt ((0 : Int64).toInt + (156 : Nat)) = Int64.ofInt 156 from rfl,
                  show BitVec.ofInt IntKind.u32.bits (BitVec.toInt (0 : BitVec IntKind.i32.bits)) = 0 from by decide]
              refine ⟨⟨st1L, hst1L⟩, (fun _ h => by cases h), ⟨_, rfl⟩, ?_⟩
              rw [hwr_hv_val]; dsimp only
              -- (g) `syncsearch(&(state->have), buf, len);`
              rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
              refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_syncsearch ?_
              dsimp only [CTy.unqual]
              change match (inflateSyncSpecs h userExt).toContracts "syncsearch" with | none => False | some spec => _
              rw [hctr_ss]; dsimp only [CallSpec.toCallContract]
              refine ⟨fss_f.sym_eq.symm, fss_f.retTy_eq.symm, by rw [fss_f.paramTys_eq], fss_f.variadic_eq.symm, ?_⟩
              unfold vcCallArgs
              rw [vcExprR_addrOf_mk, vcExprL_paren_mk, vcExprL_arrow_mk]; vc_steps; rw [hfl_hv]
              dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual]
              rw [show Int64.ofInt ((0 : Int64).toInt + (156 : Nat)) = Int64.ofInt 156 from rfl]
              unfold vcCallArgs; vc_steps; dsimp only [vcReadHeapPlace, CTy.unqual, CTy.decay]
              unfold vcCallArgs; vc_steps
              have hco_ss1 : Sem.coerceCallArgs m_hv fss.paramTys fss.variadic
                  [(.ptr iw.stBid (Int64.ofInt 156), .ptr (.int .u32)),
                   (.ptr bufBid 0, .ptr (.int .u8)),
                   (.int .u32 (BitVec.ofNat IntKind.u32.bits lenL), .int .u32)] =
                  some [.ptr iw.stBid (Int64.ofInt 156), .ptr bufBid 0, .int .u32 (BitVec.ofNat IntKind.u32.bits lenL)] := by
                rw [fss_f.paramTys_eq, fss_f.variadic_eq]
                simp [inflateTU_fn_syncsearch, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
                  IntKind.signed, Sem.ofIntCast]
                dsimp only [IntKind.bits]; rw [Int.emod_eq_of_lt (by omega) (by omega), BitVec.ofInt_natCast]
              rw [hco_ss1]; dsimp only; rw [fss_f.pre_eq]
              have heff_L_hv : LocalEffect memL m_hv os os [] (fun b => b = iw.stBid ∨ b = bufBid)
                  (fun _ => False) (fun _ => False) :=
                ⟨writeBytes_nextBlock hm_hv ▸ Nat.le_refl _, rfl, fun b _ _ hnm _ => hne_hv b (fun h => hnm (Or.inl h)),
                  fun b blk hbm htm _ => by
                    rcases htm with h | (rfl | hb_eq)
                    · exact False.elim (touchesBlock_nil b h)
                    · rw [hst1L] at hbm; cases hbm; exact ⟨st_hv, hst_hv, hwa_hv.1, fun hnm _ _ => False.elim (hnm (Or.inl rfl))⟩
                    · subst b; exact ⟨blk, (hne_hv bufBid hne_bsL).trans hbm, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩,
                  fun _ h => False.elim h,
                  fun b blk hn hs => by
                    exfalso; by_cases h1 : b = iw.stBid
                    · subst h1; rw [hst1L] at hn; cases hn
                    · rw [hne_hv b h1, hn] at hs; cases hs⟩
              have heff_buf_hv := hle_buf_L.trans_same heff_L_hv
              have hlib_hv : LibGlobalsOk prog gEnv m0 os0 m_hv os := by
                refine LocalEffect.to_libGlobalsOk hlib_buf heff_buf_hv fun b hm0b hne => ⟨touchesBlock_nil b, ?_, id⟩
                rintro (rfl | hb_eq)
                · have hf := (hfresh iw.stBid (by simp [InflateWitness.ownedList])).1
                  cases h0 : m0.blocks iw.stBid <;> simp [h0] at hm0b hf
                · subst b
                  have h0 := hlib.2.2.roGlobals bufBid hm0b hne
                  have hn := hslot_buf.abs_clean bufBid (.head _)
                  rw [hn] at h0; cases hm : m0.blocks bufBid <;> simp [hm] at hm0b h0
              have hrv_hv0 : Sem.readVal prog.tags m_hv iw.stBid (Int64.ofInt 156) (.int .u32) = some (.int .u32 0) :=
                readVal_writeVal_same_int prog.tags hst1L hwr_hv_val
              have htc_hv : TypedCell prog.tags m_hv (.ptr iw.stBid (Int64.ofInt 156)) (.int .u32) :=
                ⟨iw.stBid, Int64.ofInt 156, st_hv, rfl, hst_hv, hwa_hv.1.2.2.1.trans hst1_rw,
                  by rw [sizeofTy_int]; simpa [Mem.inBounds, IntKind.bytes, IntKind.bits, hwa_hv.1.1] using hin_hv,
                  by simpa [Mem.isAligned, alignofTy_int, IntKind.align, IntKind.bytes, IntKind.bits, hwa_hv.1.2.2.2.2] using hal_hv⟩
              have hss_pre1 : SyncsearchPre prog gEnv m0 os0 m_hv os
                  [.ptr iw.stBid (Int64.ofInt 156), .ptr bufBid 0, .int .u32 (BitVec.ofNat IntKind.u32.bits lenL)] := by
                refine ⟨hlib_hv, .ptr iw.stBid (Int64.ofInt 156), .ptr bufBid 0, BitVec.ofNat IntKind.u32.bits lenL, 0,
                  rfl, htc_hv, ⟨iw.stBid, Int64.ofInt 156, rfl, hrv_hv0⟩, Or.inr ⟨?_, by simp [PtrBlock, hne_bsL]⟩⟩
                have hlen_nat : (BitVec.ofNat IntKind.u32.bits lenL).toNat = lenL := by
                  dsimp only [IntKind.bits]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                refine ⟨bufBid, 0, bblkL, rfl, (hne_hv bufBid hne_bsL).trans hbufL, ?_, ?_⟩
                · rw [inBounds_iff, hbszL, hlen_nat]
                  have h0 : (0 : Int64).toInt = 0 := rfl
                  omega
                · intro j hj; rw [hlen_nat] at hj
                  have : (0 : Int64).toInt.toNat = 0 := by decide
                  rw [this, Nat.zero_add]; exact hbuf_concrL j hj
              refine ⟨hss_pre1, ?_⟩
              intro rv_s1 m_s1 os_s1 hpo_s1
              rw [fss_f.post_eq] at hpo_s1
              rcases hpo_s1 with ⟨⟨hos_s1, hlib_s1, _, _, _, hb_s1, hoff_s1, have_s1, _, hargs_s1, hpt_s1, rfl, _,
                hhave_s1_rv, _, _, _, _⟩, hb_s1', hoff_s1', hhd_s1, heff_s1⟩
              subst os_s1
              injection hargs_s1 with ha1 _; rw [hpt_s1] at ha1; injection ha1 with h1 h2; subst h1 h2
              simp only [List.head?_cons, Option.some.injEq] at hhd_s1; injection hhd_s1 with h1 h2; subst h1 h2
              vc_steps
              try dsimp only [SymState.exitBlock, List.length_cons, List.length_nil, Nat.sub_self,
                List.drop, List.take, List.map]
              try rw [freeStack_nil]
              have heff_buf_s1 : LocalEffect m_buf m_s1 os os [] (fun b => b = iw.stBid ∨ b = bufBid)
                  (fun _ => False) (fun _ => False) :=
                heff_buf_hv.trans_same (le_widen heff_s1
                  (fun r hr => by simp at hr; subst hr; exact Or.inr (Or.inl rfl))
                  (fun _ h => False.elim h))
              have heff_m1_s1 : LocalEffect m1 m_s1 os os [] (fun b => b = iw.stBid ∨ b = bufBid)
                  (fun _ => False) (fun _ => False) :=
                (hle_m1_L.trans_same heff_L_hv).trans_same (le_widen heff_s1
                  (fun r hr => by simp at hr; subst hr; exact Or.inr (Or.inl rfl))
                  (fun _ h => False.elim h))
              -- Establish `P_sync` at `m_s1`!
              obtain ⟨st_s1, hst_s1, hmeta_s1, hbytes_s1⟩ := heff_s1.2.2.2.1 iw.stBid st_hv hst_hv (Or.inl ⟨_, .head _, rfl⟩) id
              have hst_hrw_s1 : HeapRwBlock m_s1 iw.stBid 8328 8 := by
                obtain ⟨st0, hst0, hstk0, hstp0, hstsz0, hstal0⟩ := hiw1.1
                obtain ⟨st1', hst1', hmeta01, _⟩ := heff_m1_s1.2.2.2.1 iw.stBid st0 hst0 (Or.inr (Or.inl rfl)) id
                exact ⟨st1', hst1', hmeta01.2.2.2.1.trans hstk0, hmeta01.2.2.1.trans hstp0,
                  hmeta01.1 ▸ hstsz0, hmeta01.2.1 ▸ hstal0⟩
              have h156 : (Int64.ofInt 156).toInt.toNat = 156 := by decide
              have hst_s1_bytes_from_sh1 : ∀ fld, fld ∉ (["hold", "bits", "have"] : List String) →
                  readField? prog.tags m_s1 (.ptr iw.stBid 0) "inflate_state" fld =
                    readField? prog.tags sh1.mem (.ptr iw.stBid 0) "inflate_state" fld := by
                intro fld hnf
                have h1 := readField?_inflate_congr_outside (fld := fld) hok_i hcomp_i hst_hv hst_s1 hmeta_s1
                  (fun i (hi : i < 156 ∨ 160 ≤ i) => hbytes_s1 id i (by
                    intro hr; rcases hr with ⟨r, hrm, _, hlo, hhi⟩; simp at hrm; subst hrm
                    dsimp only at hlo hhi; omega))
                  (fun fd hfd => by
                    have hfd_hv : inflateStateSchema.field? "have" = some ⟨"have", 156, .int .u32, 4, 4⟩ := by zlib_schema_field_tac
                    have hdisj := hok_i.pairwise_disjoint
                      (StructSchema.field?_mem hfd).1 (StructSchema.field?_mem hfd_hv).1
                      (by intro heq; rw [(StructSchema.field?_mem hfd).2] at heq; dsimp only at heq; subst heq; exact hnf (by decide))
                    simpa using hdisj)
                have h2 := readField?_inflate_congr_outside (fld := fld) hok_i hcomp_i hst1L hst_hv hwa_hv.1
                  (fun i (hi : i < 156 ∨ 160 ≤ i) => by
                    rw [hwa_hv.2 i, ite_eq_right_iff.mpr (fun ⟨h1, h2⟩ => by
                      rw [h156] at h1 h2; rw [encodeInt_length] at h2; dsimp only [IntKind.bytes, IntKind.bits] at h2; omega)])
                  (fun fd hfd => by
                    have hfd_hv : inflateStateSchema.field? "have" = some ⟨"have", 156, .int .u32, 4, 4⟩ := by zlib_schema_field_tac
                    have hdisj := hok_i.pairwise_disjoint
                      (StructSchema.field?_mem hfd).1 (StructSchema.field?_mem hfd_hv).1
                      (by intro heq; rw [(StructSchema.field?_mem hfd).2] at heq; dsimp only at heq; subst heq; exact hnf (by decide))
                    simpa using hdisj)
                obtain ⟨_, hmid_b, hmid_m, hmid_bytes⟩ := hst_bytesL _ sh1.sAt.cell.choose_spec.1
                rw [hst1L] at hmid_b; cases hmid_b
                have h3 := readField?_inflate_congr_outside (fld := fld) hok_i hcomp_i sh1.sAt.cell.choose_spec.1 hst1L hmid_m hmid_bytes
                  (fun fd hfd => by
                    have hsz_pos : 0 < fd.sz :=
                      (by decide : ∀ f ∈ inflateStateSchema.fields, 0 < f.sz) fd (StructSchema.field?_mem hfd).1
                    have hfd_ho : inflateStateSchema.field? "hold" = some ⟨"hold", 96, .int .u64, 8, 8⟩ := by zlib_schema_field_tac
                    have hfd_bi : inflateStateSchema.field? "bits" = some ⟨"bits", 104, .int .u32, 4, 4⟩ := by zlib_schema_field_tac
                    have hd1 := hok_i.pairwise_disjoint
                      (StructSchema.field?_mem hfd).1 (StructSchema.field?_mem hfd_ho).1
                      (by intro heq; rw [(StructSchema.field?_mem hfd).2] at heq; dsimp only at heq; subst heq; exact hnf (by decide))
                    have hd2 := hok_i.pairwise_disjoint
                      (StructSchema.field?_mem hfd).1 (StructSchema.field?_mem hfd_bi).1
                      (by intro heq; rw [(StructSchema.field?_mem hfd).2] at heq; dsimp only at heq; subst heq; exact hnf (by decide))
                    dsimp only at hd1 hd2; omega)
                exact h1.trans (h2.trans h3)
              have hmode_s1 : readNatField? prog.tags m_s1 (.ptr iw.stBid 0) "inflate_state" "mode" = some 16211 := by
                unfold readNatField?; rw [hst_s1_bytes_from_sh1 "mode" (by decide)]
                exact sh1.sAt.readNatField?_u32 (fld := "mode") (n := 16211)
              have hhold_s1 : readNatField? prog.tags m_s1 (.ptr iw.stBid 0) "inflate_state" "hold" = some holdL.toNat := by
                have h1 := readField?_inflate_congr_outside hok_i hcomp_i hst_hv hst_s1 hmeta_s1
                  (fun i (hi : i < 156 ∨ 160 ≤ i) => hbytes_s1 id i (by intro hr; rcases hr with ⟨r, hrm, _, hlo, hhi⟩; simp at hrm; subst hrm; dsimp only at hlo hhi; omega))
                  (fun fd hfd => by
                    have hfd0 : inflateStateSchema.field? "hold" = some ⟨"hold", 96, .int .u64, 8, 8⟩ := by zlib_schema_field_tac
                    rw [hfd0] at hfd; injection hfd with h; subst h; simp)
                have h2 := readField?_inflate_congr_outside hok_i hcomp_i hst1L hst_hv hwa_hv.1
                  (fun i (hi : i < 156 ∨ 160 ≤ i) => by
                    rw [hwa_hv.2 i, ite_eq_right_iff.mpr (fun ⟨h1, h2⟩ => by
                      rw [h156] at h1 h2; rw [encodeInt_length] at h2; dsimp only [IntKind.bytes, IntKind.bits] at h2; omega)])
                  (fun fd hfd => by
                    have hfd0 : inflateStateSchema.field? "hold" = some ⟨"hold", 96, .int .u64, 8, 8⟩ := by zlib_schema_field_tac
                    rw [hfd0] at hfd; injection hfd with h; subst h; simp)
                unfold readNatField?; rw [h1, h2]
                unfold readField?; rw [hfl_hold]
                dsimp only [bind, Option.bind]
                rw [show Int64.ofInt ((0 : Int64).toInt + (96 : Nat)) = Int64.ofInt 96 from rfl, hrv_holdL']; rfl
              have hbits_s1 : readNatField? prog.tags m_s1 (.ptr iw.stBid 0) "inflate_state" "bits" = some 0 := by
                have h1 := readField?_inflate_congr_outside hok_i hcomp_i hst_hv hst_s1 hmeta_s1
                  (fun i (hi : i < 156 ∨ 160 ≤ i) => hbytes_s1 id i (by intro hr; rcases hr with ⟨r, hrm, _, hlo, hhi⟩; simp at hrm; subst hrm; dsimp only at hlo hhi; omega))
                  (fun fd hfd => by
                    have hfd0 : inflateStateSchema.field? "bits" = some ⟨"bits", 104, .int .u32, 4, 4⟩ := by zlib_schema_field_tac
                    rw [hfd0] at hfd; injection hfd with h; subst h; simp)
                have h2 := readField?_inflate_congr_outside hok_i hcomp_i hst1L hst_hv hwa_hv.1
                  (fun i (hi : i < 156 ∨ 160 ≤ i) => by
                    rw [hwa_hv.2 i, ite_eq_right_iff.mpr (fun ⟨h1, h2⟩ => by
                      rw [h156] at h1 h2; rw [encodeInt_length] at h2; dsimp only [IntKind.bytes, IntKind.bits] at h2; omega)])
                  (fun fd hfd => by
                    have hfd0 : inflateStateSchema.field? "bits" = some ⟨"bits", 104, .int .u32, 4, 4⟩ := by zlib_schema_field_tac
                    rw [hfd0] at hfd; injection hfd with h; subst h; simp)
                unfold readNatField?; rw [h1, h2]
                unfold readField?; rw [hfl_bits]
                dsimp only [bind, Option.bind]
                rw [show Int64.ofInt ((0 : Int64).toInt + (104 : Nat)) = Int64.ofInt 104 from rfl, hrv_bitsL', hbitsL_zero]; rfl
              have hhave_s1 : readNatField? prog.tags m_s1 (.ptr iw.stBid 0) "inflate_state" "have" = some have_s1.toNat := by
                unfold readNatField? readField?; rw [hfl_hv]
                dsimp only [bind, Option.bind]
                rw [show Int64.ofInt ((0 : Int64).toInt + (156 : Nat)) = Int64.ofInt 156 from rfl, hhave_s1_rv]; rfl
              have hsb_eq_s1 : m_s1.blocks sb = m1.blocks sb :=
                heff_m1_s1.2.2.1 sb (by simp [hsb_eq1, hsb0]) (touchesBlock_nil sb) (fun h => h.elim hne_sb_st hsb_ne_buf) id
              have hiw_s1 : InflateStateInv prog.tags gEnv m_s1 (.ptr sb soff) iw :=
                inflateSync_mid_inv hiw1 hmode_s1 hhold_s1 hbits_s1 (by omega) hhave_s1
                  (fun fld _ => readField?_congr_block prog.tags hsb_eq_s1) hst_hrw_s1
                  (fun wb hw => by
                    obtain ⟨wblk, hwb, _⟩ := hiw1.owned_heap wb (by simp [InflateWitness.ownedList, hw])
                    have hne_wb_buf : wb ≠ bufBid := by
                      obtain ⟨wblk0, hwb0, _⟩ := hiw.owned_heap wb (by simp [InflateWitness.ownedList, hw])
                      exact fun heq => hslot_buf.not_mem_of_some hwb0 (by simp [heq])
                    exact heff_m1_s1.2.2.1 wb (by simp [hwb]) (touchesBlock_nil wb)
                      (fun h => h.elim (hiw1.2.1 wb hw) hne_wb_buf) id)
                  (fun b blk hbm hgl _ => by
                    have hne_b_st : b ≠ iw.stBid := by
                      obtain ⟨_, hst0, hstk0, _⟩ := hiw1.1
                      intro heq; subst heq; rw [hbm] at hst0; cases hst0; rw [hgl] at hstk0; cases hstk0
                    have hne_b_buf : b ≠ bufBid := by
                      intro heq; subst heq; rw [hbm] at hbblk1; cases hbblk1; rw [hgl] at hbk1; cases hbk1
                    exact heff_m1_s1.2.2.1 b (by simp [hbm]) (touchesBlock_nil b) (fun h => h.elim hne_b_st hne_b_buf) id)
                  (fun fld hnf =>
                    (hst_s1_bytes_from_sh1 fld (by
                      intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                      rcases h with rfl | rfl | rfl <;> exact hnf (by simp))).trans
                      (sh1.readField?_unchanged hcomp_i rfl (by
                        intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                        rcases h with rfl | rfl | rfl <;> exact hnf (by simp))))
              exact ⟨rfl, rfl, .int .u32 (BitVec.ofNat IntKind.u32.bits lenL), holdL.toNat, 0, have_s1.toNat, rfl,
                by omega, hiw_s1, hlib_s1,
                by rcases htc1 with ⟨b_tc, off_tc, sb_k, hp, hbm, h1, h2, h3⟩; injection hp with hb_eq hoff_eq; subst b_tc off_tc; exact ⟨sb, soff, sb_k, rfl, hsb_eq_s1.trans hbm, h1, h2, h3⟩,
                hmode_s1, hhold_s1, hbits_s1, hhave_s1, heff_buf_s1⟩
      · -- After `if (state->mode != SYNC)` join: `P_sync s'`
        rintro ⟨regs2, stack2, mem2, os2⟩ ⟨hstk2, hos2, lenV2, hold2, bits2, have2, hregs2, hbits2_le, hiw2, hlib2, htc2,
          hmode2_f, hhold2_f, hbits2_f, hhave2_f, heff2⟩
        dsimp only at hstk2 hos2 hregs2 hiw2 hlib2 htc2 hmode2_f hhold2_f hbits2_f hhave2_f heff2
        subst stack2 os2 regs2
        exact inflateSync_stage2 h userExt hlib hslot_buf hbuf_blk0 hiw hiw_buf hsb_not_own hfresh
          hsb0 hsb_not_buf hsb_ne_buf hne_sb_st hti0 hto0 hni0 hni0_ok hai0 hai0_ok
          hbits2_le hiw2 hlib2 htc2 hmode2_f hhold2_f hbits2_f hhave2_f heff2 rfl

noncomputable def inflateSyncSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateSync
      (InflateSyncPre prog gEnv m0 os0) (InflateSyncPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (inflateSyncSpecs h userExt)
    inflateTU_fn_inflateSync inflateSyncAnn
    (InflateSyncPre prog gEnv m0 os0) (InflateSyncPost prog gEnv m0 os0)
    h.prog_fns_inflateSync inflateSyncAnn_erase
    (fun p hp => by simp [inflateTU_fn_inflateSync] at hp; subst hp; rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot ⟨_, strm0, rfl, hpre_or⟩ ⟨hos, _, strm1, _, hargs1, _, hpost_or⟩
      subst os'; injection hargs1 with ha; subst ha
      rcases hpost_or with hmu | ⟨sb, so, iw, _, freed, rfl, hiw_m, _, _, _, hfr_own, _, heff⟩
      · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False),
          LocalEffect.of_roExt (MemUnchanged.roExt hmu), fun x _ => ⟨touchesBlock_nil x, id⟩⟩
      · rcases hpre_or with hbad | ⟨sb0, so0, iw0, _, _, _, _, hpt, ⟨_, _, sblk0, hp2, hsb0, _⟩, hiw0, _⟩
        · cases hbad
        injection hpt with h1 h2; subst h1 h2; cases hp2
        have hnot_sb := hslot.not_mem_of_some hsb0
        have hiw_eq := hiw_m.toPreReset.unique (hslot.inflateStateInv (by simp [hsb0]) hiw0).toPreReset
        subst iw
        obtain ⟨stblk0, hstb0, _⟩ := hiw0.1
        refine ⟨_, _, _, _, heff, fun x hx => ⟨?_, ?_⟩⟩
        · rintro ⟨r, hr, hrx⟩; simp at hr; subst hr; rw [← hrx] at hx; exact hnot_sb hx
        · intro h; subst h; exact hslot.not_mem_of_some hstb0 hx)
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks ⟨hos, hlib, strm, r, hargs, hret, hpost_or⟩
      refine ⟨hos, LibGlobalsOk.congr_blocks hblks hlib, strm, r, hargs, hret, hpost_or.imp
        (fun hmu => ⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩)
        (fun ⟨sb, so, iw, iw', freed, hpt, hiw, hiw', hsteq, hsub, hfr, hretained, heff⟩ => by
          subst hpt
          exact ⟨sb, so, iw, iw', freed, rfl, hiw, InflateStateInv.congr_all_blocks hblks hiw', hsteq, hsub, hfr, hretained,
            heff.post_ext hle hblks⟩)⟩)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, strm, rfl, hpre_or⟩
      refine ⟨hslot.libGlobalsOk hlib, strm, rfl, hpre_or.imp id
        fun ⟨sb, so, iw, ti, to_, ni, ai, hpt, ⟨_, _, sblk0, hp2, hsb0, h1, h2, h3⟩, hiw, hnot, hfr,
          hti, hto, hni, hni_ok, hai, hai_ok⟩ => by
          subst hpt; cases hp2
          have hsb_some := hslot.blocks_eq_of_some hsb0
          have hsb_eq := hslot.agree sb (hslot.not_mem_of_some hsb0)
          refine ⟨sb, so, iw, ti, to_, ni, ai, rfl, ⟨sb, so, sblk0, rfl, hsb_some, h1, h2, h3⟩,
            hslot.inflateStateInv (by simp [hsb0]) hiw, hnot, hfr,
            (readNatField?_congr_block prog.tags hsb_eq).trans hti,
            (readNatField?_congr_block prog.tags hsb_eq).trans hto,
            (readField?_congr_block prog.tags hsb_eq).trans hni, hni_ok,
            (readNatField?_congr_block prog.tags hsb_eq).trans hai,
            hai_ok.imp id fun ⟨⟨ib, ioff, iblk, hp3, hib0, hin0, hc0⟩, hd⟩ =>
              ⟨⟨ib, ioff, iblk, hp3, hslot.blocks_eq_of_some hib0, hin0, hc0⟩, hd⟩⟩⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot hstk
        ⟨hlib_c, strm0, rfl, hpre_or⟩ ⟨rfl, hlib_a, strm1, r, hargs1, hret, hpost_or⟩
      injection hargs1 with ha; subst ha
      refine ⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, strm0, r, rfl, hret, ?_⟩
      rcases hpost_or with hmu | ⟨sb, so, iw, iw', freed, rfl, hiw_m, hiw'_a, hsteq, hsub, hfr, hretained, heff⟩
      · exact Or.inl (hslot.drop_memBlocksUnchanged hmu)
      · rcases hpre_or with hbad | ⟨sb0, so0, iw0, _, _, _, _, hpt, ⟨_, _, sblk0, hp2, hsb0, _⟩, hiw0, _⟩
        · cases hbad
        injection hpt with h1 h2; subst h1 h2; cases hp2
        have hnot_sb := hslot.not_mem_of_some hsb0
        have hiw_eq := hiw_m.toPreReset.unique (hslot.inflateStateInv (by simp [hsb0]) hiw0).toPreReset
        subst iw
        exact Or.inr ⟨sb, so, iw0, iw', freed, rfl, hiw0, hslot.drop_inflateStateInv hstk hnot_sb hiw'_a,
          hsteq, hsub, hfr, hretained, heff.post_drop hslot (fun b hb hf =>
            hslot.not_mem_of_some (hiw0.owned_heap b (hfr b hf)).choose_spec.1 hb)⟩)
    (inflateSync_vcFn h userExt)

/-- End-to-end public API safety (`ContractSafe`) for `Zlib.Inflate.inflateSync_contract`! -/
theorem inflateSync_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Inflate.inflateSync_contract := by
  refine (inflateSyncSpec h userExt).to_contractSafe_inv
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_inflateSync rfl
    (fun p hp => by simp [inflateTU_fn_inflateSync] at hp; subst hp; simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hInv hcp hawt => by
      obtain ⟨strm, rfl, _⟩ := argsWellTyped_1 hawt
      refine ⟨hInv.toLibGlobalsOk, strm, rfl, ?_⟩
      rcases hcp with rfl | ⟨⟨sb, so, rfl, hhas⟩, htc, hdisj, ⟨ti, hti⟩, ⟨to_, hto⟩,
        ⟨nIn, avIn, _, _, hni, hai, _, _, havIn_ok, _, _⟩⟩
      · exact Or.inl rfl
      · obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, hnot_sb, hsw_own, hfr⟩ := hInv.lookup_stream hhas
        cases sw with
        | deflate _ | inflateBack _ => cases hk
        | inflate iw =>
          have hni_ok : nIn = .null ∨ ∃ ib ioff, nIn = .ptr ib ioff := by
            unfold readField? Sem.readVal at hni
            rw [h.prog_tags_eq, fieldLayout_z_stream_s_next_in] at hni
            dsimp only [bind, Option.bind, CTy.unqual, guard] at hni
            cases hm : m.blocks sb with
            | none => rw [hm] at hni; cases hni
            | some blk =>
              rw [hm] at hni; dsimp only at hni
              split at hni
              · cases hni
              · dsimp only [Pure.pure] at hni
                cases hrb : m.readBytes sb _ 8 with
                | none => rw [hrb] at hni; cases hni
                | some bs =>
                  rw [hrb] at hni; dsimp only at hni
                  cases hdp : Mem.decodePtr bs with
                  | none => rw [hdp] at hni; cases hni
                  | some dp =>
                    rw [hdp] at hni; dsimp only at hni
                    cases dp with
                    | null => injection hni with hq; exact Or.inl hq.symm
                    | ptr pb poff => injection hni with hq; exact Or.inr ⟨pb, poff, hq.symm⟩
                    | fnPtr _ => cases hni
          refine Or.inr ⟨sb, so, iw, ti, to_, nIn, avIn, rfl, htc, hsw_inv,
            fun hm => hnot_sb (hsw_own sb hm), hfr, hti, hto, hni, hni_ok, hai,
            havIn_ok.imp id fun ⟨hrd, hd⟩ => ⟨hrd, fun b hpb' hbad =>
              hd b hpb' (hbad.imp (hsw_own b) (fun heq => by simp [PtrBlock, heq]))⟩⟩)
    (fun v owned m os args ret m' os' hInv hcp hawt hpo => ?_)
  obtain ⟨strm, rfl, _⟩ := argsWellTyped_1 hawt
  rcases hpo with ⟨hos, _, strm1, r, hargs1, rfl, hpost_or⟩
  subst os'; injection hargs1 with ha; subst ha
  rcases hpost_or with hmu | ⟨sb, so, iw, iw', freed, rfl, hiw, hiw', hsteq, hsub, hfr, hretained, heff⟩
  · refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
      [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect (LocalEffect.of_roExt (MemUnchanged.roExt hmu)),
      (fun b _ htm => by rcases htm with h | h | h; exact False.elim (touchesBlock_nil b h); exact False.elim h; exact False.elim h),
      (fun _ h => False.elim h), ownershipStep_same,
      by dsimp only [Zlib.Inflate.inflateSync_contract]; try simp,
      hInv.roExt (MemUnchanged.roExt hmu),
      fun _ => ⟨(fun _ h => by cases h), (fun _ h => h.elim), (fun _ h => h.elim)⟩⟩
  · rcases hcp with hbad | ⟨⟨sb', so', hzp, hhas⟩, htc0, hdisj0, _⟩
    · cases hbad
    injection hzp with h1 h2; subst h1 h2
    have hsb_not_own : ¬ owned sb := hdisj0 sb rfl
    have hso0 : 0 ≤ so.toInt := by
      rcases htc0 with ⟨_, _, _, hpt, _, _, hin, _⟩; cases hpt; exact (inBounds_iff.mp hin).1
    obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, _, hsw_own, _⟩ := hInv.lookup_stream hhas
    cases sw with
    | deflate _ | inflateBack _ => cases hk
    | inflate iw0 =>
      have := hiw.toPreReset.unique hsw_inv.toPreReset; subst this
      have heff0 : LocalEffect m m' os os [(sb, so.toInt.toNat, so.toInt.toNat + 112)] (fun b => b = iw.stBid) (fun _ => False) freed := by
        simpa using heff
      obtain ⟨owned', _, hownf, hInv'⟩ :=
        ZlibInv.update_inflate_stream hInv hhas htc0 hsb_not_own hiw.2.2.1 hiw hiw' hsteq hsub hfr
          (fun b hb => (hretained b hb).imp (fun hf => (heff.2.2.2.2.1 b hf).choose_spec.2.2) id) heff0
      refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
        [(sb, so.toInt.toNat, so.toInt.toNat + 112)], (fun b => b = iw.stBid), (fun _ => False), freed, owned', v,
        LocalEffect.to_osLocalEffect heff0,
        (fun b _ htm => by
          rcases htm with ⟨rg, hrg, hrb⟩ | rfl | hfb
          · simp at hrg; subst hrg; subst hrb; exact Or.inr (Or.inr (Or.inl ⟨.ptr sb so, .head _, rfl⟩))
          · exact Or.inl (hsw_own iw.stBid (by simp [StreamWit.ownedList, InflateWitness.ownedList]))
          · exact Or.inl (hsw_own b (hfr b hfb))),
        (fun _ h => False.elim h), hownf,
        by dsimp only [Zlib.Inflate.inflateSync_contract]; try simp, hInv',
        fun _ => ⟨fun rg hrg => by simp only [List.mem_singleton] at hrg; subst hrg; exact Or.inl ⟨sb, so, rfl, hso0, rfl, rfl, rfl⟩,
          fun b hb => Or.inl (hb ▸ hsw_own iw.stBid (by simp [StreamWit.ownedList, InflateWitness.ownedList])),
          fun b hb => hsw_own b (hfr b hb)⟩⟩


/-- Helper: prove `sb ≠ os0.errnoBlk` and `(m0.blocks sb).isNone = true` for a writable `z_stream_s` cell. -/
theorem zStream_cell_fresh_m0 {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {v : ClientView} {owned : BlockSet} {sb : BlockId} {soff : Int64}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s")) :
    (m0.blocks sb).isNone = true ∧ sb ≠ os0.errnoBlk := by
  rcases htc with ⟨_, _, sblk, hp, hsb, hperm, hin, _⟩; cases hp
  have hne_err : sb ≠ os0.errnoBlk := by
    intro heq; subst heq
    obtain ⟨eblk, heb, hsz_e, _⟩ := hInv.toBaseInv.errnoValid
    rw [hInv.toBaseInv.errnoBlkEq] at heb
    rw [hsb] at heb; cases heb
    have hsz112 := (inBounds_iff.mp hin).2
    have h112 : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init h).sizeEq
    omega
  have hm0_none : (m0.blocks sb).isNone = true := by
    cases h0 : m0.blocks sb with
    | none => rfl
    | some blk0 =>
      exfalso; exact hInv.m0_blocks_disjoint_of_writable hsb hperm sb (by simp [h0]) hne_err rfl
  exact ⟨hm0_none, hne_err⟩


local macro "vc_decl_state" : tactic => `(tactic| (
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩))

private noncomputable def inflateMarkSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    (inflateStateCheckSpec h userExt).spec

/-! ## 2. `inflatePrime` (`ContractSafe`) -/

def InflatePrimePre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr bits val, args = [strmPtr, .int .i32 bits, .int .i32 val] ∧
    (strmPtr = .null ∨
     ∃ sb soff iw, strmPtr = .ptr sb soff ∧
       InflateStateInv prog.tags gEnv m strmPtr iw ∧
       sb ∉ iw.ownedList ∧ HeapBlocksFreshFromLib m0 os0 iw.ownedList)

def InflatePrimePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr bits val r, args = [strmPtr, .int .i32 bits, .int .i32 val] ∧ ret = .int .i32 r ∧
    (MemBlocksUnchanged m m' ∨
     ∃ sb soff iw, strmPtr = .ptr sb soff ∧
       InflateStateInv prog.tags gEnv m strmPtr iw ∧
       InflateStateInv prog.tags gEnv m' strmPtr iw ∧
       LocalEffect m m' os os [] (fun b => b = iw.stBid) (fun _ => False) (fun _ => False))

private def inflatePrimeAnn : AnnStmt :=
  annotateCStmt {} inflateTU_fn_inflatePrime.body

private theorem inflatePrimeAnn_erase :
    inflatePrimeAnn.erase = inflateTU_fn_inflatePrime.body :=
  erase_annotateCStmt {} inflateTU_fn_inflatePrime.body

private theorem inflatePrime_finish_inv
    {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os : OSState}
    {sb : BlockId} {soff : Int64} {iw : InflateWitness} {vals : FieldVals} {w : List String}
    {hold' bits' : Nat}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hiw : InflateStateInv prog.tags gEnv m (.ptr sb soff) iw)
    (hsb_not_own : sb ∉ iw.ownedList)
    (sh : SymHeap1 prog.tags m os m' os iw.stBid 0 inflateStateSchema vals w (fun _ => False))
    (hbu : BytesOutside m m' iw.stBid 0 inflateStateSchema w)
    (hw_sub : ∀ f ∈ w, f = "hold" ∨ f = "bits")
    (hhold' : readNatField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "hold" = some hold')
    (hbits' : readNatField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "bits" = some bits')
    (hbits_le : bits' ≤ 39) :
    InflateStateInv prog.tags gEnv m' (.ptr sb soff) iw ∧
    LocalEffect m m' os os [] (fun b => b = iw.stBid) (fun _ => False) (fun _ => False) := by
  have hok_i := inflateStateLayoutOK_of_init h
  have hcomp_i := inflateStateSchemaComplete_of_init h
  have heff : LocalEffect m m' os os [] (fun b => b = iw.stBid) (fun _ => False) (fun _ => False) :=
    le_widen sh.eff (fun r hr => by simp at hr; subst hr; exact Or.inr rfl)
      (fun _ hb => False.elim hb)
  have hne_sb_st : sb ≠ iw.stBid := fun heq => hsb_not_own (heq ▸ by simp [InflateWitness.ownedList])
  have hsb_some : (m.blocks sb).isSome = true := by
    have hst_f := hiw.2.2.1
    obtain ⟨_, live⟩ := readField?_ptr_ne_some_blk hne_sb_st hst_f
    simp [live]
  have hsb_eq : m'.blocks sb = m.blocks sb := heff.2.2.1 sb hsb_some (touchesBlock_nil sb) hne_sb_st id
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m'.blocks b = m.blocks b := by
    intro b blk hbm hgl _
    have hne : b ≠ iw.stBid := fun heq => by
      obtain ⟨_, hstb, hstk, _⟩ := hiw.1; subst heq; rw [hstb] at hbm; cases hbm; rw [hgl] at hstk; cases hstk
    exact heff.2.2.1 b (by simp [hbm]) (touchesBlock_nil b) hne id
  have hoth_st : ∀ fld, fld ≠ "hold" → fld ≠ "bits" →
      readField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" fld =
        readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld :=
    fun fld h1 h2 => sh.readField?_unchanged hcomp_i rfl (fun hm => (hw_sub fld hm).elim h1 h2)
  have hun : ∀ fld, fld ≠ "hold" → fld ≠ "bits" →
      readNatField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" fld =
        readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld := by
    intro fld h1 h2; unfold readNatField?; rw [hoth_st fld h1 h2]
  have hui : ∀ fld, fld ≠ "hold" → fld ≠ "bits" →
      readIntField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" fld =
        readIntField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld := by
    intro fld h1 h2; unfold readIntField?; rw [hoth_st fld h1 h2]
  have hbytes_hi : ∀ stblk stblk', m.blocks iw.stBid = some stblk → m'.blocks iw.stBid = some stblk' →
      BlockMetaEq stblk stblk' ∧ ∀ i, 168 ≤ i → i < stblk.size → stblk'.bytes i = stblk.bytes i := by
    intro stblk stblk' h1 h2
    obtain ⟨sb', hsb', hmeta, _⟩ := sh.eff.2.2.2.1 iw.stBid stblk h1 (Or.inl ⟨_, .head _, rfl⟩) id
    rw [h2] at hsb'; cases hsb'
    refine ⟨hmeta, fun i hlo hhi => hbu h1 h2 i ?_⟩
    rintro ⟨f, hf_w, hf_m, hflo, hfhi⟩
    have hz0 : (0 : Int64).toInt.toNat = 0 := by decide
    rw [hz0, Nat.zero_add] at hflo hfhi
    have hfeq := hok_i.field?_of_mem hf_m
    rcases hw_sub f.name hf_w with hfn | hfn <;> rw [hfn] at hfeq
    · have hfd : inflateStateSchema.field? "hold" = some ⟨"hold", 96, .int .u64, 8, 8⟩ := by zlib_schema_field_tac
      rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; dsimp only at hflo hfhi; omega
    · have hfd : inflateStateSchema.field? "bits" = some ⟨"bits", 104, .int .u32, 4, 4⟩ := by zlib_schema_field_tac
      rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; dsimp only at hflo hfhi; omega
  obtain ⟨stblk0, hstb0, _⟩ := hiw.1
  obtain ⟨stblk', hstb', _, _⟩ := heff.2.2.2.1 iw.stBid stblk0 hstb0 (Or.inr rfl) id
  rcases hiw.2.2.2.2.2.2.2.1 with ⟨mode0, hm0_f, hm0_lo, hm0_hi⟩
  refine ⟨InflateStateInv.preserve_low_state_only hiw rfl hiw.2.1 hsb_eq hroG hbytes_hi ⟨stblk', hstb'⟩
    ⟨mode0, (hun "mode" (by decide) (by decide)).trans hm0_f, hm0_lo, hm0_hi.1, fun _ => hun "mode" (by decide) (by decide)⟩
    (fun fld hm => hoth_st fld (by intro h; subst h; simp at hm) (by intro h; subst h; simp at hm))
    (by simpa [hoth_st "head" (by decide) (by decide)] using hiw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by simpa [hui "havedict" (by decide) (by decide)] using hiw.2.2.2.2.2.2.2.2.2.2.2.1)
    ⟨hold', bits', hhold', hbits', hbits_le⟩ ?_, heff⟩
  rcases hiw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
    ⟨rb, wb, ws, wh, wn, wr, rw_, md, f1, f2, f3, f4, f5, f6, f7, f8, b1, b2, b3, b4, b5, hwm⟩
  refine ⟨rb, wb, ws, wh, wn, wr, rw_, md,
    (hun "reqbits" (by decide) (by decide)).trans f1, (hun "wbits" (by decide) (by decide)).trans f2,
    (hun "wsize" (by decide) (by decide)).trans f3, (hun "whave" (by decide) (by decide)).trans f4,
    (hun "wnext" (by decide) (by decide)).trans f5, (hui "wrap" (by decide) (by decide)).trans f6,
    (hui "reqwrap" (by decide) (by decide)).trans f7, (hun "mode" (by decide) (by decide)).trans f8,
    b1, b2, b3, b4, b5, ?_⟩
  cases hw : iw.win? with
  | none => rw [hw] at hwm; exact ⟨(hoth_st "window" (by decide) (by decide)).trans hwm.1, hwm.2⟩
  | some wbid =>
    rw [hw] at hwm
    rcases hwm with ⟨c1, c2, hwf, wblk, hmwb, rest⟩
    have hwb_eq := heff.2.2.1 wbid (by simp [hmwb]) (touchesBlock_nil wbid) (hiw.2.1 wbid hw) id
    exact ⟨c1, c2, (hoth_st "window" (by decide) (by decide)).trans hwf, wblk, hwb_eq.trans hmwb, rest⟩

theorem inflatePrime_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (inflateMarkSpecs h userExt)
      inflateTU_fn_inflatePrime inflatePrimeAnn
      (InflatePrimePre prog gEnv m0 os0) (InflatePrimePost prog gEnv m0 os0) := by
  let fchk := inflateStateCheckSpec h userExt
  have hsym_chk : fchk.spec.sym = "inflateStateCheck" := fchk.sym_eq
  have hctr_chk : (inflateMarkSpecs h userExt).toContracts "inflateStateCheck" =
      some fchk.spec.toCallContract := by
    dsimp only [inflateMarkSpecs]
    rw [SpecEnv.toContracts_apply, ← hsym_chk, Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, bitsBv, valBv, rfl, hst_or⟩
  dsimp only [inflateTU_fn_inflatePrime, inflatePrimeAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  vc_decl_state
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflateStateCheck ?_
  dsimp only [CTy.unqual]; rw [hctr_chk]; dsimp only [CallSpec.toCallContract]
  refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
  vc_steps
  rcases hst_or with rfl | ⟨sb, soff, iw, rfl, hiw, hsb_not_own, hfresh⟩
  · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.null, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.null] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inl rfl)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨by decide, ⟨hlib, .null, rfl, Or.inl rfl⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, rfl, hlib', _, hargs', hdisj⟩
    injection hargs' with hp'; subst hp'
    have hrv1 : rv_chk = .int .i32 1 := by
      rcases hdisj with ⟨_, hr⟩ | ⟨⟨_, hbad⟩, _⟩
      · exact hr
      · simp [InflateStateInv, readField?] at hbad
    subst hrv1
    exact ⟨fun _ => ⟨⟨by decide, by decide⟩, rfl, hlib', .null, bitsBv, valBv, _, rfl, rfl, Or.inl hmu⟩,
      fun hc => False.elim (hc (by decide))⟩
  · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨(fun hbad => by cases hbad), ⟨hlib, .ptr sb soff, rfl, Or.inr ⟨iw, hiw⟩⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, hos_chk, hlib', _, hargs', hdisj⟩
    subst os_chk; injection hargs' with hp'; subst hp'
    have hrv0 : rv_chk = .int .i32 0 := by
      rcases hdisj with ⟨hbad, _⟩ | ⟨_, hr⟩
      · cases hbad
      · exact hr
    subst hrv0
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    generalize (inflateMarkSpecs h userExt).toContracts = ctrs_pm
    -- `if (bits == 0) return Z_OK;`
    vc_steps
    refine ⟨fun _ => ⟨rfl, hlib', .ptr sb soff, bitsBv, valBv, 0, rfl, rfl, Or.inl hmu⟩, fun hbits_nz => ?_⟩
    have hbits_ne0 : bitsBv.toInt ≠ 0 := by
      intro hz
      have hbv0 : bitsBv = 0 := BitVec.eq_of_toInt_eq hz
      subst hbv0; exact hbits_nz (by decide)
    have hok_s := zStreamLayoutOK_of_init h
    have hok_i := inflateStateLayoutOK_of_init h
    rcases hiw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨hold0, bits0, _, _, _, _, _, _, _, _, _, _, _, _, hhold0, hbits0, hbits_le0, _⟩
    obtain ⟨hhold0_lt, hhold0_rv⟩ := readVal_u64_of_readNatField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hhold0
    obtain ⟨hbits0_lt, hbits0_rv⟩ := readVal_u32_of_readNatField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hbits0
    have sh := ((SymHeap1.init (os := os) (hiw.to_structAt_empty h)).withField
      (fld := "hold") (by zlib_schema_field_tac) hhold0_rv).withField
      (fld := "bits") (by zlib_schema_field_tac) hbits0_rv |>.step_roExt (MemUnchanged.roExt hmu)
    have hbu : BytesOutside m m_chk iw.stBid 0 inflateStateSchema [] :=
      BytesOutside.step_other (BytesOutside.init m iw.stBid 0 inflateStateSchema) (hmu.2 iw.stBid)
    -- `state = (struct inflate_state FAR *)strm->state;`
    vc_step; try rw [vcExprR_cast_mk]
    refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
      (by zlib_schema_field_tac) (by decide)
      ((readField?_congr_block prog.tags (hmu.2 sb)).trans hiw.2.2.1) ?_
    dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
      vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, beq_self_eq_true, ↓reduceIte,
      Sem.assignOpToBin?, vcBindVal]
    refine ⟨by decide, rfl, Or.inr ⟨iw.stBid, 0, rfl⟩, ?_⟩
    rintro _ rfl
    -- `if (bits < 0) { state->hold = 0; state->bits = 0; return Z_OK; }`
    vc_steps
    refine ⟨fun _ => ?_, fun hge0_fl => ?_⟩
    · vc_step; symheap_write; vc_step
      symheap_write_bu1v sh , hbu , "hold" , ⟨"hold", 96, .int .u64, 8, 8⟩ , (.int .u64 0)
      vc_step; symheap_write; vc_step
      symheap_write_bu1v sh , hbu , "bits" , ⟨"bits", 104, .int .u32, 4, 4⟩ , (.int .u32 0)
      vc_steps
      obtain ⟨hiw', heff⟩ := inflatePrime_finish_inv h hiw hsb_not_own sh hbu
        (by
          intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl; exact Or.inr rfl; exact Or.inl rfl)
        (sh.sAt.readNatField?_u64 (fld := "hold") (n := 0))
        (sh.sAt.readNatField?_u32 (fld := "bits") (n := 0)) (by decide)
      exact ⟨rfl, sh.libGlobalsOk hlib, .ptr sb soff, bitsBv, valBv, 0, rfl, rfl,
        Or.inr ⟨sb, soff, iw, rfl, hiw, hiw', heff⟩⟩
    · have hbits_pos : 1 ≤ bitsBv.toInt := by
        by_cases hlt : bitsBv.toInt < 0
        · rw [decide_eq_true hlt] at hge0_fl
          exact False.elim (hge0_fl (by decide))
        · omega
      -- `if (bits > 16 || state->bits + (uInt)bits > 32) return Z_STREAM_ERROR;` (already unfolded by `vc_steps`)
      by_cases hgt16 : 16 < bitsBv.toInt
      · try rw [show (BitVec.ofInt IntKind.i32.bits 16).toInt = 16 from by decide]
        rw [decide_eq_true (show bitsBv.toInt > 16 from hgt16)]
        simp only [↓reduceIte]
        refine ⟨fun _ => ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩, fun hc => False.elim (hc (by decide))⟩
        vc_steps
        exact ⟨⟨by decide, by decide⟩, rfl, hlib', .ptr sb soff, bitsBv, valBv, _, rfl, rfl, Or.inl hmu⟩
      · have hbits_le16 : bitsBv.toInt ≤ 16 := by omega
        have hbi_eq : bitsBv.toInt = (bitsBv.toInt.toNat : Int) := by omega
        have hbits_u32_nat : (BitVec.ofInt IntKind.u32.bits bitsBv.toInt).toNat = bitsBv.toInt.toNat := by
          conv => lhs; rw [hbi_eq]
          rw [BitVec.ofInt_natCast IntKind.u32.bits bitsBv.toInt.toNat, BitVec.toNat_ofNat]
          rw [show IntKind.u32.bits = 32 from rfl]; exact Nat.mod_eq_of_lt (by omega)
        have hbits0_nat : (BitVec.ofNat IntKind.u32.bits bits0).toNat = bits0 := by
          rw [BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl]; exact Nat.mod_eq_of_lt hbits0_lt
        have hsum_nat : (BitVec.ofNat IntKind.u32.bits bits0 + BitVec.ofInt IntKind.u32.bits bitsBv.toInt).toNat =
            bits0 + bitsBv.toInt.toNat := by
          rw [BitVec.toNat_add, hbits0_nat, hbits_u32_nat]
          rw [show IntKind.u32.bits = 32 from rfl]; exact Nat.mod_eq_of_lt (by omega)
        have hsum_nat_ofInt : (BitVec.ofInt IntKind.u32.bits
            ((BitVec.ofNat IntKind.u32.bits bits0).toNat + (BitVec.ofInt IntKind.u32.bits bitsBv.toInt).toNat)).toNat =
            bits0 + bitsBv.toInt.toNat := by
          rw [hbits0_nat, hbits_u32_nat,
            show (bits0 : Int) + (bitsBv.toInt.toNat : Int) = ((bits0 + bitsBv.toInt.toNat : Nat) : Int) by omega,
            BitVec.ofInt_natCast IntKind.u32.bits (bits0 + bitsBv.toInt.toNat),
            BitVec.toNat_ofNat]
          rw [show IntKind.u32.bits = 32 from rfl]; exact Nat.mod_eq_of_lt (by omega)
        try rw [show (BitVec.ofInt IntKind.i32.bits 16).toInt = 16 from by decide]
        rw [decide_eq_false (show ¬ bitsBv.toInt > 16 by omega)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
        refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
          (by zlib_schema_field_tac) (by decide)
          ((readField?_congr_block prog.tags (hmu.2 iw.stBid)).trans
            (by have hfl_bits := hok_i.fieldLayoutSome ⟨"bits", 104, .int .u32, 4, 4⟩
                  (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? "bits" = some _)).1
                dsimp only [inflateStateSchema] at hfl_bits
                unfold readField?; dsimp only [bind, Option.bind]
                rw [hfl_bits]; dsimp only
                exact hbits0_rv)) ?_
        vc_steps
        try rw [hsum_nat]
        try rw [hsum_nat_ofInt]
        try rw [show (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 32).toInt).toNat = 32 from by decide]
        try rw [show (BitVec.ofInt IntKind.i32.bits 32).toNat = 32 from by decide]
        by_cases hgt32 : 32 < bits0 + bitsBv.toInt.toNat
        · simp only [gt_iff_lt, Int.ofNat_lt, decide_eq_true hgt32, ↓reduceIte]
          refine ⟨fun _ => ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩, fun hc => False.elim (hc (by decide))⟩
          vc_steps
          exact ⟨⟨by decide, by decide⟩, rfl, hlib', .ptr sb soff, bitsBv, valBv, _, rfl, rfl, Or.inl hmu⟩
        · simp only [gt_iff_lt, Int.ofNat_lt, decide_eq_false hgt32, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun hc => False.elim (hc rfl), fun _ => ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩⟩
          -- `value &= (1L << bits) - 1; state->hold += (unsigned long)value << state->bits; state->bits += (uInt)bits; return Z_OK;`
          have hpow2_le : 2 ^ bitsBv.toInt.toNat ≤ 65536 := by
            calc 2 ^ bitsBv.toInt.toNat ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
            _ = 65536 := by decide
          have hpow2_pos : 1 ≤ 2 ^ bitsBv.toInt.toNat := Nat.one_le_pow _ _ (by decide)
          have hcast_pow : ((2 ^ bitsBv.toInt.toNat : Nat) : Int) = (2 : Int) ^ bitsBv.toInt.toNat := by simp
          have hpow_int : (1 : Int) ≤ (2 : Int) ^ bitsBv.toInt.toNat ∧ (2 : Int) ^ bitsBv.toInt.toNat ≤ 65536 := by omega
          have hshl_bv_toInt :
              (BitVec.ofInt IntKind.i64.bits ((BitVec.ofInt IntKind.i64.bits 1).toInt * (2 : Int) ^ bitsBv.toInt.toNat)).toInt =
              (2 : Int) ^ bitsBv.toInt.toNat := by
            rw [show (BitVec.ofInt IntKind.i64.bits 1).toInt = 1 from by decide, Int.one_mul,
                show IntKind.i64.bits = 64 from rfl, ← hcast_pow, BitVec.ofInt_natCast, BitVec.toInt_eq_toNat_cond]
            have htn : (BitVec.ofNat 64 (2 ^ bitsBv.toInt.toNat)).toNat = 2 ^ bitsBv.toInt.toNat := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            rw [htn]; simp only [show 2 * 2 ^ bitsBv.toInt.toNat < 2 ^ 64 by omega, ↓reduceIte]
          vc_steps
          refine ⟨⟨by omega, by omega, ?_⟩, ?_⟩
          · simp only [decide_eq_true_eq]
            rw [show IntKind.i64.minVal = -9223372036854775808 from by decide,
                show IntKind.i64.maxVal = 9223372036854775807 from by decide]
            try rw [show (BitVec.ofInt IntKind.i64.bits 1).toInt = 1 from by decide]
            try rw [show (BitVec.ofInt 64 1).toInt = 1 from by decide]
            omega
          · vc_steps
            refine ⟨by
              simp only [decide_eq_true_eq]
              rw [show IntKind.i64.minVal = -9223372036854775808 from by decide,
                  show IntKind.i64.maxVal = 9223372036854775807 from by decide]
              try rw [hshl_bv_toInt]
              try rw [show (BitVec.ofInt IntKind.i64.bits (BitVec.ofInt IntKind.i32.bits 1).toInt).toInt = 1 from by decide]
              try rw [show (BitVec.ofInt IntKind.i64.bits 1).toInt = 1 from by decide]
              try rw [show (BitVec.ofInt 64 1).toInt = 1 from by decide]
              omega, ?_⟩
            vc_steps
            refine ⟨⟨_, rfl⟩, ?_⟩
            -- `state->hold += (unsigned long)value << state->bits;`
            vc_step
            refine vcExprDiscard_assign_arrow_var_structAt rfl (by decide) (by decide) rfl rfl sh.sAt
              (by zlib_schema_field_tac) (by decide) ?_
            rw [vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_var_mk]
            dsimp only [RegEnv.lookup, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
              Bool.false_eq_true, ↓reduceIte, vcVarCont]
            refine ⟨rfl, nofun, nofun, ?_⟩
            dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
              Sem.ofIntCast, valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte]
            refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl sh.sAt
              (by zlib_schema_field_tac) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
            vc_steps
            refine ⟨⟨by rw [hbits0_nat]; omega, by rw [hbits0_nat]; omega⟩, ?_⟩
            vc_steps
            refine sh.vc_assign_comp_by_mem_bu hbu rfl
              (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? "hold" = some ⟨"hold", 96, .int .u64, 8, 8⟩)).1
              rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide) (by vc_field_vals_tac) (fun _ hp => by cases hp) ?_
            vc_steps
            refine ⟨⟨_, rfl⟩, fun m_h sh hbu => ?_⟩
            try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
            -- `state->bits += (uInt)bits;`
            vc_step
            refine vcExprDiscard_assign_arrow_var_structAt rfl (by decide) (by decide) rfl rfl sh.sAt
              (by zlib_schema_field_tac) (by decide) ?_
            vc_steps
            refine sh.vc_assign_comp_by_mem_bu hbu rfl
              (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? "bits" = some ⟨"bits", 104, .int .u32, 4, 4⟩)).1
              rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide) (by vc_field_vals_tac) (fun _ hp => by cases hp) ?_
            dsimp only [vcBinary, vcIntBinOp, Sem.applyBinary, CTy.isPtr, CTy.unqual, CTy.intKind?,
              IntKind.usualArith, IntKind.promote, IntKind.rank, IntKind.signed, IntKind.bits,
              Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              vcCast, Sem.castVal, CTy.isVoid, Sem.ofIntCast, valIntNum]
            refine ⟨nofun, ⟨_, rfl⟩, fun m' sh' hbu' => ?_⟩
            try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
            rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
            dsimp only [Sem.ofIntExact, IntKind.inRange, IntKind.minVal, IntKind.maxVal,
              IntKind.bits, IntKind.signed, Bool.and_self, decide_true, ↓reduceIte,
              vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.ofIntCast,
              valIntNum, Bool.false_eq_true]
            have hbv_bits'_nat :
                (BitVec.ofInt IntKind.u32.bits
                  ((BitVec.ofInt 32 ((BitVec.ofNat 32 bits0).toNat : Int) +
                    BitVec.ofInt 32 ((BitVec.ofInt 32 bitsBv.toInt).toNat : Int)).toNat : Int)).toNat =
                bits0 + bitsBv.toInt.toNat := by
              dsimp only [IntKind.bits]
              rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofInt_natCast,
                  BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.ofNat_toNat,
                  BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq]
              exact hsum_nat
            obtain ⟨hiw', heff⟩ := inflatePrime_finish_inv h hiw hsb_not_own sh' hbu'
              (by
                intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                rcases hf with rfl | rfl; exact Or.inr rfl; exact Or.inl rfl)
              (sh'.sAt.readNatField?_u64 (fld := "hold") (hn := rfl))
              (sh'.sAt.readNatField?_u32 (fld := "bits") (hn := hbv_bits'_nat))
              (by omega)
            exact ⟨rfl, sh'.libGlobalsOk hlib, .ptr sb soff, bitsBv, valBv, 0, rfl, rfl,
              Or.inr ⟨sb, soff, iw, rfl, hiw, hiw', heff⟩⟩

noncomputable def inflatePrimeSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflatePrime
      (InflatePrimePre prog gEnv m0 os0) (InflatePrimePost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (inflateMarkSpecs h userExt)
    inflateTU_fn_inflatePrime inflatePrimeAnn
    (InflatePrimePre prog gEnv m0 os0) (InflatePrimePost prog gEnv m0 os0)
    h.prog_fns_inflatePrime inflatePrimeAnn_erase
    (fun p hp => by simp [inflateTU_fn_inflatePrime] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, sp0, b0, v0, rfl, hpre_or⟩ ⟨hos, _, sp1, b1, v1, r, hargs1, _, hpost_or⟩
      injection hargs1 with ha1 hrest; injection hrest with ha2 hrest2; injection hrest2 with ha3
      subst ha1 hos; injection ha2 with _ hb_eq; injection ha3 with _ hv_eq; subst hb_eq hv_eq
      rcases hpost_or with hmu | ⟨sb, so, iw, rfl, hiw_m, _, heff⟩
      · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False),
          LocalEffect.of_roExt (MemUnchanged.roExt hmu), fun x _ => ⟨touchesBlock_nil x, id⟩⟩
      · rcases hpre_or with hbad | ⟨sb0, so0, iw0, hpt, hiw0, hn_sb, _⟩
        · cases hbad
        injection hpt with h1 h2; subst h1 h2
        have hsb_some : (m_clean.blocks sb).isSome = true := by
          have hst0 := hiw0.2.2.1
          have hne_st : sb ≠ iw0.stBid := fun heq => hn_sb (heq ▸ by simp [InflateWitness.ownedList])
          obtain ⟨_, live⟩ := readField?_ptr_ne_some_blk hne_st hst0
          simp [live]
        have := hiw_m.toPreReset.unique (hslot.inflateStateInv hsb_some hiw0).toPreReset; subst this
        obtain ⟨_, hstb0, _⟩ := hiw0.1
        exact ⟨[], (fun b => b = iw.stBid), (fun _ => False), (fun _ => False), heff,
          fun x hx => ⟨touchesBlock_nil x, fun heq => hslot.not_mem_of_some hstb0 (heq ▸ hx)⟩⟩)
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks ⟨hos, hlib, sp, b, v, r, hargs, hret, hdisj⟩
      exact ⟨hos, LibGlobalsOk.congr_blocks hblks hlib, sp, b, v, r, hargs, hret, hdisj.imp
        (fun hmu => ⟨Nat.le_trans hmu.1 hle, fun x => (hblks x).trans (hmu.2 x)⟩)
        (fun ⟨sb, so, iw, h1, hiw, hiw', heff⟩ => by
          subst h1
          exact ⟨sb, so, iw, rfl, hiw, InflateStateInv.congr_all_blocks hblks hiw', heff.post_ext hle hblks⟩)⟩)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, sp, b, v, rfl, hor⟩
      refine ⟨hslot.libGlobalsOk hlib, sp, b, v, rfl, hor.imp id fun ⟨sb, so, iw, h1, hiw, hn_sb, hfr⟩ => by
        subst h1
        have hsb_some : (m_clean.blocks sb).isSome = true := by
          have hst0 := hiw.2.2.1
          have hne_st : sb ≠ iw.stBid := fun heq => hn_sb (heq ▸ by simp [InflateWitness.ownedList])
          obtain ⟨_, live⟩ := readField?_ptr_ne_some_blk hne_st hst0
          simp [live]
        exact ⟨sb, so, iw, rfl, hslot.inflateStateInv hsb_some hiw, hn_sb, hfr⟩⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot hstk
        ⟨hlib_c, sp0, b0, v0, rfl, hpre_or⟩ ⟨rfl, hlib_a, sp1, b1, v1, r, hargs1, hret, hpost_or⟩
      injection hargs1 with ha1 hrest; injection hrest with ha2 hrest2; injection hrest2 with ha3
      subst ha1; injection ha2 with _ hb_eq; injection ha3 with _ hv_eq; subst hb_eq hv_eq
      refine ⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, sp0, b0, v0, r, rfl, hret, ?_⟩
      rcases hpost_or with hmu | ⟨sb, so, iw, rfl, hiw_m, hiw'_a, heff⟩
      · exact Or.inl (hslot.drop_memBlocksUnchanged hmu)
      · rcases hpre_or with hbad | ⟨sb0, so0, iw0, hpt, hiw0, hn_sb, _⟩
        · cases hbad
        injection hpt with h1 h2; subst h1 h2
        have hsb_some : (m_clean.blocks sb).isSome = true := by
          have hst0 := hiw0.2.2.1
          have hne_st : sb ≠ iw0.stBid := fun heq => hn_sb (heq ▸ by simp [InflateWitness.ownedList])
          obtain ⟨_, live⟩ := readField?_ptr_ne_some_blk hne_st hst0
          simp [live]
        have hnot_sb : sb ∉ bs := fun hm => by rw [hslot.abs_clean sb hm] at hsb_some; cases hsb_some
        have := hiw_m.toPreReset.unique (hslot.inflateStateInv hsb_some hiw0).toPreReset; subst this
        exact Or.inr ⟨sb, so, iw, rfl, hiw0, hslot.drop_inflateStateInv hstk hnot_sb hiw'_a,
          heff.post_drop hslot (fun _ _ h => False.elim h)⟩)
    (inflatePrime_vcFn h userExt)

/-- End-to-end public API safety (`ContractSafe`) for `Zlib.Inflate.inflatePrime_contract`! -/
theorem inflatePrime_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Inflate.inflatePrime_contract := by
  refine (inflatePrimeSpec h userExt).to_contractSafe_inv
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_inflatePrime rfl
    (fun p hp => by simp [inflateTU_fn_inflatePrime] at hp; rcases hp with rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hInv hcp hawt => by
      obtain ⟨strm, bits, val, rfl, _, ⟨bBv, rfl⟩, ⟨vBv, rfl⟩⟩ := argsWellTyped_3 hawt
      refine ⟨hInv.toLibGlobalsOk, strm, bBv, vBv, rfl, ?_⟩
      rcases hcp with rfl | ⟨⟨sb, so, rfl, hhas⟩, _, hdisj⟩
      · exact Or.inl rfl
      · obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, hnot_sb, hsw_own, hfr⟩ := hInv.lookup_stream hhas
        cases sw with
        | deflate _ | inflateBack _ => cases hk
        | inflate iw => exact Or.inr ⟨sb, so, iw, rfl, hsw_inv, fun hm => hnot_sb (hsw_own sb hm), hfr⟩)
    (fun v owned m os args ret m' os' hInv hcp hawt hpo => ?_)
  obtain ⟨strm, bits, val, rfl, _, ⟨bBv, rfl⟩, ⟨vBv, rfl⟩⟩ := argsWellTyped_3 hawt
  rcases hpo with ⟨hos, _, strm1, b1, v1, r, hargs1, rfl, hpost_or⟩
  subst os'; injection hargs1 with ha1 _; subst ha1
  rcases hpost_or with hmu | ⟨sb, so, iw, rfl, hiw, hiw', heff⟩
  · refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
      [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect (LocalEffect.of_roExt (MemUnchanged.roExt hmu)),
      (fun b _ htm => by rcases htm with h | h | h; exact False.elim (touchesBlock_nil b h); exact False.elim h; exact False.elim h),
      (fun _ h => False.elim h), ownershipStep_same,
      by dsimp only [Zlib.Inflate.inflatePrime_contract]; try simp,
      hInv.roExt (MemUnchanged.roExt hmu),
      fun h => absurd h (by decide)⟩
  · rcases hcp with hbad | ⟨⟨sb', so', hzp, hhas⟩, htc0, hdisj0⟩
    · cases hbad
    injection hzp with h1 h2; subst h1 h2
    obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, _, hsw_own, _⟩ := hInv.lookup_stream hhas
    cases sw with
    | deflate _ | inflateBack _ => cases hk
    | inflate iw0 =>
      have := hiw.toPreReset.unique hsw_inv.toPreReset; subst this
      have hInv' : ZlibInv prog gEnv m0 os0 v owned m' os :=
        ZlibInv.mut_user_blocks (hmr_err := touchesBlock_nil _) hInv heff (fun _ h => by cases h) (fun b h => False.elim (touchesBlock_nil b h))
          (fun _ _ _ h => False.elim (touchesBlock_nil _ h)) (fun b hmb => ⟨sb, so, iw, hhas, hiw, hiw', hmb⟩)
      refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
        [], (fun b => b = iw.stBid), (fun _ => False), (fun _ => False), owned, v,
        LocalEffect.to_osLocalEffect heff,
        (fun b _ htm => by
          rcases htm with h | rfl | h
          · exact False.elim (touchesBlock_nil b h)
          · exact Or.inl (hsw_own iw.stBid (by simp [StreamWit.ownedList, InflateWitness.ownedList]))
          · exact False.elim h),
        (fun _ h => False.elim h), ownershipStep_same,
        by dsimp only [Zlib.Inflate.inflatePrime_contract]; try simp, hInv',
        fun h => absurd h (by decide)⟩


end Zlib.Proof.InflateSyncCopy
