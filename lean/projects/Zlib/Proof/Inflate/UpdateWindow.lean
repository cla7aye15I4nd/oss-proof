import Zlib.Proof.Inflate.Auxiliary

/-!
# Safety & Bounded-Termination Proofs for `updatewindow`, `inflateGetDictionary`, `inflateSetDictionary`
(`Zlib.Proof.InflateDict`)
-/

namespace Zlib.Proof.InflateDict

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof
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

local macro "vc_decl_state" : tactic => `(tactic| (
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩))

/-! ## 1. `updatewindow` (`vcFn` and `FrozenCallSpec`) -/

private def updatewindowAnn : AnnStmt :=
  annotateCStmt {} inflateTU_fn_updatewindow.body

private theorem updatewindowAnn_erase :
    updatewindowAnn.erase = inflateTU_fn_updatewindow.body :=
  erase_annotateCStmt {} inflateTU_fn_updatewindow.body

private noncomputable def updatewindowSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      (zcallocCallSpec h.base))
    (memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff userExt))

theorem le_to_mb {m m' : Mem} {os : OSState}
    {mr1 : List (BlockId × Nat × Nat)} {mb1 mb2 a1 a2 : BlockId → Prop}
    (ht : ∀ b, TouchesBlock mr1 b → mb2 b)
    (hm : ∀ b, mb1 b → mb2 b)
    (ha : ∀ b, a1 b → a2 b)
    (h : LocalEffect m m' os os mr1 mb1 a1 (fun _ => False)) :
    LocalEffect m m' os os [] mb2 a2 (fun _ => False) := by
  rcases h with ⟨hn, _, hp, hmut, _, hal⟩
  refine ⟨hn, rfl, ?_, ?_, fun _ hf => False.elim hf, ?_⟩
  · intro b hs _ hnm2 _
    exact hp b hs (fun h1 => hnm2 (ht b h1)) (fun h1 => hnm2 (hm b h1)) id
  · intro b blk hb htm2 _
    have h2 : mb2 b := htm2.elim (fun h => False.elim (touchesBlock_nil b h)) id
    by_cases htm1 : TouchesBlock mr1 b ∨ mb1 b
    · obtain ⟨blk', hb', hmeta, _⟩ := hmut b blk hb htm1 id
      exact ⟨blk', hb', hmeta, fun hnm2 => False.elim (hnm2 h2)⟩
    · have hnot1 := not_or.mp htm1
      exact ⟨blk, (hp b (by simp [hb]) hnot1.1 hnot1.2 id).trans hb, BlockMetaEq.refl blk,
        fun hnm2 => False.elim (hnm2 h2)⟩
  · intro b blk hn hs
    obtain ⟨h1, h2, hdisj⟩ := hal b blk hn hs
    exact ⟨h1, h2, hdisj.imp id fun ⟨ha1, hk, hp'⟩ => ⟨ha b ha1, hk, hp'⟩⟩

private theorem m0_fresh_of_m_none {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {b : BlockId} (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hnone : m.blocks b = none) :
    (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk := by
  have hne : b ≠ os0.errnoBlk := fun heq => by
    subst heq; obtain ⟨_, heb, _⟩ := hlib.2.2.errnoValid
    rw [hlib.2.2.errnoBlkEq, hnone] at heb; cases heb
  refine ⟨?_, hne⟩
  cases hm0b : m0.blocks b with
  | none => rfl
  | some blk0 =>
    have heq := hlib.2.2.roGlobals b (by simp [hm0b]) hne
    rw [hnone, hm0b] at heq; cases heq

local macro "sh_read1 " sh:ident : tactic => `(tactic|
  refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl ($sh).sAt
    (by zlib_schema_field_tac) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_)

local macro "sh_write1 " sh:ident : tactic => `(tactic|
  refine vcExprDiscard_assign_arrow_var_structAt rfl (by decide) (by decide) rfl rfl ($sh).sAt
    (by zlib_schema_field_tac) (by decide) ?_)

set_option hygiene false in
local macro "symheap_write_bu1v " sh:ident " , " hbu:ident " , " fld:term " , " fd:term " , " val:term : tactic => `(tactic| (
  refine SymHeap1.vc_assign_eq_by_mem_bu $sh $hbu (cv := $val)
    (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? $fld = some $fd)).1
    rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
    (fun _ hp => by cases hp)
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, valIntNum, IntKind.signed, Sem.ofIntCast]; try first | rfl | decide)
    (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl trivial | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro m_cur $sh $hbu))

set_option hygiene false in
local macro "symheap_write_bu1' " sh:ident " , " hbu:ident " , " fld:term " , " fd:term : tactic => `(tactic| (
  refine SymHeap1.vc_assign_eq_by_mem_bu $sh $hbu
    (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? $fld = some $fd)).1
    rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
    (fun _ hp => by cases hp)
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, valIntNum, IntKind.signed, Sem.ofIntCast]; try first | rfl | decide)
    (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl trivial | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro m_cur $sh $hbu))

private theorem step_mut_mb_or_alloc {m m2 m3 : Mem} {os : OSState}
    {mb alloc1 : BlockId → Prop} {wb : BlockId} {wblk2 wblk3 : Block}
    (heff : LocalEffect m m2 os os [] mb alloc1 (fun _ => False))
    (hwb_ok : mb wb ∨ (m.blocks wb = none ∧ alloc1 wb))
    (_hnf : ¬ False)
    (hle23 : m2.nextBlock ≤ m3.nextBlock)
    (hoth23 : ∀ x, x ≠ wb → m3.blocks x = m2.blocks x)
    (hwb2 : m2.blocks wb = some wblk2)
    (hwb3 : m3.blocks wb = some wblk3)
    (hmeta : BlockMetaEq wblk2 wblk3) :
    LocalEffect m m3 os os [] mb alloc1 (fun _ => False) := by
  rcases heff with ⟨hn, _, hp, hmut, _, hal⟩
  refine ⟨Nat.le_trans hn hle23, rfl, ?_, ?_, fun _ hf => False.elim hf, ?_⟩
  · intro b hs _ hnm _
    have hne : b ≠ wb := fun heq => by
      subst heq
      rcases hwb_ok with hmb | ⟨hnone, _⟩
      · exact hnm hmb
      · simp [hnone] at hs
    exact (hoth23 b hne).trans (hp b hs (touchesBlock_nil b) hnm id)
  · intro b blk hb htm _
    have hmb : mb b := htm.elim (fun h => False.elim (touchesBlock_nil b h)) id
    obtain ⟨blk2, hb2, hm12, _⟩ := hmut b blk hb (Or.inr hmb) id
    by_cases hbq : b = wb
    · subst hbq
      rw [hwb2] at hb2; injection hb2 with hq; subst hq
      exact ⟨wblk3, hwb3, hm12.trans hmeta, fun hnm => False.elim (hnm hmb)⟩
    · exact ⟨blk2, (hoth23 b hbq).trans hb2, hm12, fun hnm => False.elim (hnm hmb)⟩
  · intro b blk3 hn hs3
    by_cases hbq : b = wb
    · subst hbq
      rw [hwb3] at hs3; injection hs3 with hq; subst hq
      obtain ⟨hge, hlt, hor⟩ := hal b wblk2 hn hwb2
      exact ⟨hge, Nat.lt_of_lt_of_le hlt hle23,
        hor.imp (fun ⟨hk, hp'⟩ => ⟨hmeta.2.2.2.1.trans hk, hmeta.2.2.1.trans hp'⟩)
          (fun ⟨ha, hk, hp'⟩ => ⟨ha, hmeta.2.2.2.1.trans hk, hmeta.2.2.1.trans hp'⟩)⟩
    · rw [hoth23 b hbq] at hs3
      obtain ⟨hge, hlt, hor⟩ := hal b blk3 hn hs3
      exact ⟨hge, Nat.lt_of_lt_of_le hlt hle23, hor⟩

/-- Concrete byte preservation across `MemcpyPost` into a window block `wb` from a concrete `ROByteBuf`. -/
private theorem memcpy_window_step
    {m m' : Mem} {os os' : OSState} {wb eb : BlockId} {dstOff srcOff : Int64} {n : BitVec 64}
    {wblk : Block} {e_lo e_hi : Nat}
    (hwb : m.blocks wb = some wblk)
    (hro : ROByteBuf m eb e_lo e_hi)
    (hsrc_lo : e_lo ≤ srcOff.toInt.toNat) (hsrc_0 : 0 ≤ srcOff.toInt)
    (hsrc_hi : srcOff.toInt.toNat + n.toNat ≤ e_hi)
    (hpost : MemcpyPost m os [.ptr wb dstOff, .ptr eb srcOff, .int .u64 n] (.ptr wb dstOff) m' os') :
    os' = os ∧ m.nextBlock ≤ m'.nextBlock ∧
    (∀ x, x ≠ wb → m'.blocks x = m.blocks x) ∧
    ∃ wblk', m'.blocks wb = some wblk' ∧ BlockMetaEq wblk wblk' ∧
      (∀ i < n.toNat, ∃ u : UInt8, wblk'.bytes (dstOff.toInt.toNat + i) = .byte u) ∧
      (∀ i, i < dstOff.toInt.toNat ∨ dstOff.toInt.toNat + n.toNat ≤ i → wblk'.bytes i = wblk.bytes i) := by
  rcases hpost with ⟨bd', bs', od', os_', n', hargs, _, hos, hle, hoth, hwr⟩
  injection hargs with h0 h12; injection h0 with h1 h2; subst h1 h2
  injection h12 with h3 h45; injection h3 with h4 h5; subst h4 h5
  injection h45 with h6; injection h6 with _ h7; subst h7
  obtain ⟨bytes, hrd, hlen, hconcr⟩ := hro.readBytes (off := srcOff) (pos := srcOff.toInt.toNat) (by omega) hsrc_lo hsrc_hi
  obtain ⟨wblk', hwb', hwa⟩ := hwr wblk bytes hwb hrd
  refine ⟨hos, hle, hoth, wblk', hwb', hwa.1, ?_, fun i hi => ?_⟩
  · intro i hi
    have hlt_b : i < bytes.length := by rw [hlen]; exact hi
    have hget : wblk'.bytes (dstOff.toInt.toNat + i) = bytes[i]'hlt_b := by
      rw [hwa.2 (dstOff.toInt.toNat + i), ite_eq_left_iff.mpr (fun hbad => False.elim (hbad ⟨by omega, by omega⟩))]
      simp [Nat.add_sub_cancel_left, hlt_b]
    obtain ⟨u, hu⟩ := hconcr _ (List.getElem_mem hlt_b)
    exact ⟨u, hget.trans hu⟩
  · rw [hwa.2 i, ite_eq_right_iff.mpr (fun ⟨h1, h2⟩ => False.elim (by rw [hlen] at h2; omega))]

theorem uw_hi_of_lo {m m' : Mem} {st : BlockId}
    (h : ∀ stblk stblk', m.blocks st = some stblk → m'.blocks st = some stblk' →
      BlockMetaEq stblk stblk' ∧ ∀ i, ¬ (72 ≤ i ∧ i < 84) → ¬ (88 ≤ i ∧ i < 96) → stblk'.bytes i = stblk.bytes i) :
    ∀ stblk stblk', m.blocks st = some stblk → m'.blocks st = some stblk' →
      BlockMetaEq stblk stblk' ∧ ∀ i, 168 ≤ i → i < stblk.size → stblk'.bytes i = stblk.bytes i :=
  fun a b h1 h2 => ⟨(h a b h1 h2).1, fun i hlo _ => (h a b h1 h2).2 i (by omega) (by omega)⟩

theorem uw_touch_st {iw : InflateWitness} {b : BlockId}
    (h : TouchesBlock [(iw.stBid, 72, 84), (iw.stBid, 88, 96)] b) : b = iw.stBid := by
  rcases h with ⟨r, hr, hrb⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> exact hrb.symm

theorem uw_touch_owned {iw : InflateWitness} {b : BlockId}
    (h : TouchesBlock [(iw.stBid, 72, 84), (iw.stBid, 88, 96)] b) : b ∈ iw.ownedList := by
  rw [uw_touch_st h]; simp [InflateWitness.ownedList]

theorem win_owned {iw : InflateWitness} {b : BlockId} (h : iw.win? = some b) : b ∈ iw.ownedList := by
  simp [InflateWitness.ownedList, h]

/-- G32: the coarse `updatewindow` effect (all owned blocks writable) refined to the precise one: the
`inflate_state` ranges `[72, 84)` (`wsize`, `whave`, `wnext`) and `[88, 96)` (`window`) plus the window block. -/
theorem uw_le_refine {m m' : Mem} {os : OSState} {iw : InflateWitness} {alloc1 : BlockId → Prop}
    (heff : LocalEffect m m' os os [] (fun b => b ∈ iw.ownedList) alloc1 (fun _ => False))
    (hst : ∀ stblk stblk', m.blocks iw.stBid = some stblk → m'.blocks iw.stBid = some stblk' →
      BlockMetaEq stblk stblk' ∧ ∀ i, ¬ (72 ≤ i ∧ i < 84) → ¬ (88 ≤ i ∧ i < 96) → stblk'.bytes i = stblk.bytes i) :
    LocalEffect m m' os os [(iw.stBid, 72, 84), (iw.stBid, 88, 96)] (fun b => iw.win? = some b) alloc1
      (fun _ => False) := by
  have hown : ∀ b, b ∈ iw.ownedList → b = iw.stBid ∨ iw.win? = some b := by
    intro b hb
    simp only [InflateWitness.ownedList, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact Or.inl rfl
    · right; cases hw : iw.win? with
      | none => rw [hw] at hb; simp at hb
      | some w => rw [hw] at hb; simp at hb; rw [hb]
  have htst : TouchesBlock [(iw.stBid, 72, 84), (iw.stBid, 88, 96)] iw.stBid := ⟨_, .head _, rfl⟩
  refine ⟨heff.1, heff.2.1, fun b hs ht hmb hfr => ?_, fun b blk hb htm hfr => ?_, heff.2.2.2.2.1, heff.2.2.2.2.2⟩
  · by_cases hbo : b ∈ iw.ownedList
    · rcases hown b hbo with rfl | hw
      · exact absurd htst ht
      · exact absurd hw hmb
    · exact heff.2.2.1 b hs (touchesBlock_nil b) hbo hfr
  · have hbo : b ∈ iw.ownedList := by
      rcases htm with ⟨r, hr, hrb⟩ | hw
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> (dsimp only at hrb; subst hrb; simp [InflateWitness.ownedList])
      · simp [InflateWitness.ownedList, hw]
    obtain ⟨blk', hb', hmeta, _⟩ := heff.2.2.2.1 b blk hb (Or.inr hbo) hfr
    refine ⟨blk', hb', hmeta, fun hnmb i hni => ?_⟩
    rcases hown b hbo with rfl | hw
    · refine (hst blk blk' hb hb').2 i ?_ ?_
      · intro h; exact hni ⟨_, .head _, rfl, h.1, h.2⟩
      · intro h; exact hni ⟨_, .tail _ (.head _), rfl, h.1, h.2⟩
    · exact absurd hw hnmb

/-- Package `FrozenUpdatewindowPost` for any `return 0` exit of `updatewindow`. -/
private theorem updatewindow_finish_ok
    {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os : OSState}
    {sb eb : BlockId} {soff eoff : Int64} {copy : BVU32}
    {iw : InflateWitness} {wb : BlockId} {wblk' : Block} {alloc1 : BlockId → Prop}
    {wbits wsize2 whave' wnext' : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hiw : InflateStateInv prog.tags gEnv m (.ptr sb soff) iw)
    (hsb_not_own : sb ∉ iw.ownedList)
    (hfresh : HeapBlocksFreshFromLib m0 os0 iw.ownedList)
    (hwbits_f0 : readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "wbits" = some wbits)
    (hwbits_lo : 8 ≤ wbits) (hwbits_hi : wbits ≤ 15)
    (hwb_ne_st : wb ≠ iw.stBid) (hwb_ne_sb : wb ≠ sb)
    (hwin_rel : (iw.win? = some wb ∧ alloc1 = fun _ => False) ∨
      (iw.win? = none ∧ alloc1 = (fun x => x = wb) ∧ (m.blocks wb).isNone = true ∧
        (m0.blocks wb).isNone = true ∧ wb ≠ os0.errnoBlk ∧ wb ∉ iw.ownedList))
    (heff : LocalEffect m m' os os [] (fun b => b ∈ iw.ownedList) alloc1 (fun _ => False))
    (hbytes_hi : ∀ stblk stblk', m.blocks iw.stBid = some stblk → m'.blocks iw.stBid = some stblk' →
      BlockMetaEq stblk stblk' ∧ ∀ i, ¬ (72 ≤ i ∧ i < 84) → ¬ (88 ≤ i ∧ i < 96) → stblk'.bytes i = stblk.bytes i)
    (hoth_st : ∀ fld, fld ∉ (["window", "wsize", "whave", "wnext"] : List String) →
      readField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" fld =
        readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld)
    (hwin_f' : readField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "window" = some (.ptr wb 0))
    (hwsize_f' : readNatField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "wsize" = some wsize2)
    (hwhave_f' : readNatField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "whave" = some whave')
    (hwnext_f' : readNatField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "wnext" = some wnext')
    (hwsize_eq : wsize2 = 2 ^ wbits)
    (hwhave_le : whave' ≤ wsize2) (hwnext_lt : wnext' < wsize2)
    (hwh_imp : whave' < wsize2 → wnext' = whave')
    (hwb_some' : m'.blocks wb = some wblk')
    (hwb_k' : wblk'.kind = .heap) (hwb_p' : wblk'.perm = .rw)
    (hwb_sz' : 2 ^ wbits ≤ wblk'.size) (hwb_al' : 1 ≤ wblk'.align)
    (hwb_concr' : ∀ j < whave', ∃ u : UInt8, wblk'.bytes j = .byte u) :
    FrozenUpdatewindowPost prog gEnv m0 os0 m os [.ptr sb soff, .ptr eb eoff, .int .u32 copy]
      (.int .i32 0) m' os := by
  let iw1 : InflateWitness := { stBid := iw.stBid, win? := some wb }
  have hsb_some : (m.blocks sb).isSome = true := by
    have hst_f := hiw.2.2.1
    cases hsb_b : m.blocks sb with
    | some _ => rfl
    | none =>
      exfalso; unfold readField? Sem.readVal Mem.readBytes at hst_f
      cases hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "state" with
      | none => simp [hfl] at hst_f
      | some fl =>
        simp only [hfl, bind, Option.bind] at hst_f
        cases hu : fl.2.unqual <;> simp [hu, hsb_b, CTy.intKind?, CTy.unqual] at hst_f
        exact hsb_not_own (hst_f.1 ▸ by simp [InflateWitness.ownedList])
  have hsb_eq : m'.blocks sb = m.blocks sb :=
    heff.2.2.1 sb hsb_some (touchesBlock_nil sb) hsb_not_own id
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m'.blocks b = m.blocks b := by
    intro b blk hbm hgl _
    have hnot_iw : b ∉ iw.ownedList := fun hm => by
      obtain ⟨_, hhb, hhk, _⟩ := hiw.owned_heap b hm
      rw [hbm] at hhb; cases hhb; rw [hgl] at hhk; cases hhk
    exact heff.2.2.1 b (by simp [hbm]) (touchesBlock_nil b) hnot_iw id
  obtain ⟨stblk0, hstb0, _, _, _, _⟩ := hiw.1
  obtain ⟨stblk', hstb', _, _⟩ := heff.2.2.2.1 iw.stBid stblk0 hstb0 (Or.inr (by simp [InflateWitness.ownedList])) id
  have hun : ∀ fld, fld ∉ (["window", "wsize", "whave", "wnext"] : List String) →
      readNatField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" fld =
        readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld := by
    intro fld hn; unfold readNatField?; rw [hoth_st fld hn]
  have hui : ∀ fld, fld ∉ (["window", "wsize", "whave", "wnext"] : List String) →
      readIntField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" fld =
        readIntField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld := by
    intro fld hn; unfold readIntField?; rw [hoth_st fld hn]
  rcases hiw.2.2.2.2.2.2.2.1 with ⟨mode0, hm0_f, hm0_lo, hm0_hi⟩
  rcases hiw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
    ⟨reqbits0, wbits0, _, _, _, wrap0, reqwrap0, mode0', hreqb0, hwbits0, _, _, _, hwrap0, hreqw0, hmode0',
     hreqb_ok, hwbits_ok, hreqw_imp, hwrap_imp, hmode_imp, _⟩
  have hwb_eq : wbits0 = wbits := Option.some.inj (hwbits0.symm.trans hwbits_f0)
  subst hwb_eq
  rcases hiw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
    ⟨hold0, bits0, _, _, _, _, _, _, _, _, _, _, _, _, hhold0, hbits0, hbits_le0, _⟩
  have hiw1_inv : InflateStateInv prog.tags gEnv m' (.ptr sb soff) iw1 :=
    InflateStateInv.preserve_low_state_only hiw rfl
      (fun wb' h => by simp only [iw1, Option.some.injEq] at h; subst h; exact hwb_ne_st)
      hsb_eq hroG (uw_hi_of_lo hbytes_hi) ⟨stblk', hstb'⟩
      ⟨mode0, (hun "mode" (by decide)).trans hm0_f, hm0_lo, hm0_hi.1, fun _ => hun "mode" (by decide)⟩
      (fun fld hm => hoth_st fld (by
        intro hbad
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbad
        rcases hbad with rfl | rfl | rfl | rfl <;> simp at hm))
      (by simpa [hoth_st "head" (by decide)] using hiw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by simpa [hui "havedict" (by decide)] using hiw.2.2.2.2.2.2.2.2.2.2.2.1)
      ⟨hold0, bits0, (hun "hold" (by decide)).trans hhold0, (hun "bits" (by decide)).trans hbits0, hbits_le0⟩
      ⟨reqbits0, wbits0, wsize2, whave', wnext', wrap0, reqwrap0, mode0',
        (hun "reqbits" (by decide)).trans hreqb0, (hun "wbits" (by decide)).trans hwbits0,
        hwsize_f', hwhave_f', hwnext_f',
        (hui "wrap" (by decide)).trans hwrap0, (hui "reqwrap" (by decide)).trans hreqw0,
        (hun "mode" (by decide)).trans hmode0',
        hreqb_ok, hwbits_ok, hreqw_imp, hwrap_imp, hmode_imp,
        ⟨hwbits_lo, hwbits_hi, hwin_f', wblk', hwb_some', hwb_k', hwb_p', hwb_sz', hwb_al',
          Or.inr ⟨hwsize_eq, hwhave_le, hwnext_lt, hwh_imp, hwb_concr'⟩⟩⟩
  have hlib' : LibGlobalsOk prog gEnv m0 os0 m' os := by
    refine LibGlobalsOk.of_localEffect_heaps hlib heff (fun b hb => hfresh b hb)
      (fun r hr => by cases hr)
  have hst_sp : StackPostPreserved m m' (fun _ => False) := by
    refine ⟨heff.1, fun b blk hbm hk => ?_⟩
    have hnot_iw : b ∉ iw.ownedList := fun hm => by
      obtain ⟨_, hhb, hhk, _⟩ := hiw.owned_heap b hm
      rw [hbm] at hhb; cases hhb; rw [hk] at hhk; cases hhk
    have heq := heff.2.2.1 b (by simp [hbm]) (touchesBlock_nil b) hnot_iw id
    exact ⟨fun _ => heq.trans hbm, blk, heq.trans hbm, hk⟩
  have hsub_iw : ∀ b ∈ iw.ownedList, b ∈ iw1.ownedList := by
    intro b hb
    simp only [iw1, InflateWitness.ownedList, List.mem_cons] at hb ⊢
    rcases hb with rfl | hbm
    · exact Or.inl rfl
    · rcases hwin_rel with ⟨hws, _⟩ | ⟨hwn, _⟩
      · simp only [hws, Option.toList_some, List.mem_singleton] at hbm; subst hbm; exact Or.inr (by simp)
      · simp [hwn] at hbm
  have halloc_iw1 : ∀ b, alloc1 b → b ∈ iw1.ownedList := by
    intro b ha
    rcases hwin_rel with ⟨_, ha_f⟩ | ⟨_, ha_eq, _⟩
    · rw [ha_f] at ha; exact False.elim ha
    · rw [ha_eq] at ha; subst ha; simp [iw1, InflateWitness.ownedList]
  refine ⟨⟨rfl, hlib', .ptr sb soff, sb, soff, .ptr eb eoff, copy, iw, 0,
    rfl, rfl, hiw, rfl, hst_sp, Or.inl ⟨by decide, iw1, rfl, ?_, hiw1_inv,
      LocalEffect.to_framePreserved heff
        (fun b _ hna => ⟨touchesBlock_nil b, fun hm => hna (hsub_iw b hm), id⟩)
        (fun b _ hna ha => hna (halloc_iw1 b ha)),
      LocalEffect.to_noHeapLeak heff halloc_iw1⟩⟩,
    sb, soff, iw, (fun b => iw.win? = some b), alloc1, rfl, hiw, uw_le_refine heff hbytes_hi, fun _ hb => hb,
    fun b ha => ?_⟩
  · rcases hwin_rel with ⟨hws, _⟩ | ⟨hwn, _, h1, h2, h3, h4⟩
    · exact Or.inl (by simp [iw1, hws])
    · exact Or.inr ⟨hwn, wb, rfl, h1, hwb_ne_sb, h2, h3, h4⟩
  · rcases hwin_rel with ⟨_, ha_f⟩ | ⟨_, ha_eq, h1, h2, h3, h4⟩
    · rw [ha_f] at ha; exact False.elim ha
    · rw [ha_eq] at ha; subst ha
      exact ⟨h1, h2, h3, hwb_ne_sb, h4, iw1, hiw1_inv, rfl⟩

private def updatewindowStage3Stmts : List AnnStmt :=
  match updatewindowAnn with
  | .block (_ :: _ :: _ :: _ :: _ :: rest) => rest
  | _ => []

private theorem updatewindow_stage3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {m m2 : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {eb : BlockId} {eoff eoff_beg : Int64} {copy : BVU32} {iw : InflateWitness} {k : ContPost}
    {wbits0 whave2 wnext2 : Nat} {wb : BlockId} {wblk1 : Block} {alloc1 : BlockId → Prop}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hiw : InflateStateInv prog.tags gEnv m (.ptr sb soff) iw)
    (hsb_not_own : sb ∉ iw.ownedList)
    (hfresh : HeapBlocksFreshFromLib m0 os0 iw.ownedList)
    (hwbits_f0 : readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "wbits" = some wbits0)
    (hwbits_ge8 : 8 ≤ wbits0) (hwbits_hi : wbits0 ≤ 15)
    (_hcopy_le_eoff : copy.toNat ≤ eoff.toInt)
    (h0_ebeg : 0 ≤ eoff_beg.toInt) (heoff_lt : eoff.toInt < 2 ^ 63)
    (hbeg_toInt : eoff_beg.toInt = eoff.toInt - (copy.toNat : Int))
    (hwb_ne_st : wb ≠ iw.stBid) (hwb_ne_sb : wb ≠ sb) (hwb_ne_eb : copy.toNat = 0 ∨ wb ≠ eb)
    (hwin_rel_ok : (iw.win? = some wb ∧ alloc1 = fun _ => False) ∨
      (iw.win? = none ∧ alloc1 = (fun x => x = wb) ∧ (m.blocks wb).isNone = true ∧
        (m0.blocks wb).isNone = true ∧ wb ≠ os0.errnoBlk ∧ wb ∉ iw.ownedList))
    (hwb2 : m2.blocks wb = some wblk1) (hwk1 : wblk1.kind = .heap) (hwp1 : wblk1.perm = .rw)
    (hwsz1 : 2 ^ wbits0 ≤ wblk1.size) (hwal1 : 1 ≤ wblk1.align)
    (hst2_ok : whave2 ≤ 2 ^ wbits0 ∧ wnext2 < 2 ^ wbits0 ∧ (whave2 < 2 ^ wbits0 → wnext2 = whave2) ∧
      ∀ j < whave2, ∃ u : UInt8, wblk1.bytes j = .byte u)
    (hs2 : StructAt prog.tags m2 iw.stBid 0 inflateStateSchema true
      (((((FieldVals.empty.set "wbits" (.int .u32 (BitVec.ofNat IntKind.u32.bits wbits0))).set
        "wsize" (.int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ wbits0)))).set
        "whave" (.int .u32 (BitVec.ofNat IntKind.u32.bits whave2))).set
        "wnext" (.int .u32 (BitVec.ofNat IntKind.u32.bits wnext2))).set "window" (.ptr wb 0)))
    (heff2 : LocalEffect m m2 os os [] (fun b => b ∈ iw.ownedList) alloc1 (fun _ => False))
    (hbytes2 : ∀ stblk stblk', m.blocks iw.stBid = some stblk → m2.blocks iw.stBid = some stblk' →
      BlockMetaEq stblk stblk' ∧ ∀ i, ¬ (72 ≤ i ∧ i < 84) → ¬ (88 ≤ i ∧ i < 96) → stblk'.bytes i = stblk.bytes i)
    (hoth2 : ∀ fld, fld ∉ (["window", "wsize", "whave", "wnext"] : List String) →
      readField? prog.tags m2 (.ptr iw.stBid 0) "inflate_state" fld =
        readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld)
    (hro_end2 : ROByteBuf m2 eb eoff_beg.toInt.toNat (eoff_beg.toInt.toNat + copy.toNat))
    (hk_ret : k.onReturn = FrozenUpdatewindowPost prog gEnv m0 os0 m os [.ptr sb soff, .ptr eb eoff, .int .u32 copy]) :
    vcStmtListGen true prog zlibPointerConfig (updatewindowSpecs h userExt).toContracts gEnv (.int .i32) k
      { regs := [("dist", .undef, .int .u32),
          ("state", .ptr iw.stBid 0, .ptr (.structTy "inflate_state")),
          ("copy", .int .u32 copy, .int .u32),
          ("end", .ptr eb eoff, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))),
          ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))],
        stack := [], mem := m2, os := os }
      updatewindowStage3Stmts := by
  let fmcp : CallSpec prog zlibPointerConfig (zlibExt userExt) :=
    memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff userExt)
  have hsym_mcp : fmcp.sym = "memcpy" := rfl
  have hctr_mcp : (updatewindowSpecs h userExt).toContracts "memcpy" = some fmcp.toCallContract := by
    dsimp only [updatewindowSpecs]; rw [SpecEnv.toContracts_apply, ← hsym_mcp, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hok_i := inflateStateLayoutOK_of_init h
  have hcomp_i := inflateStateSchemaComplete_of_init h
  let wsize2 : Nat := 2 ^ wbits0
  let mkValsSt2 : Nat → Nat → FieldVals := fun wh wn =>
    ((((FieldVals.empty.set "wbits" (.int .u32 (BitVec.ofNat IntKind.u32.bits wbits0))).set
      "wsize" (.int .u32 (BitVec.ofNat IntKind.u32.bits wsize2))).set
      "whave" (.int .u32 (BitVec.ofNat IntKind.u32.bits wh))).set
      "wnext" (.int .u32 (BitVec.ofNat IntKind.u32.bits wn))).set "window" (.ptr wb 0)
  have hpow_le : 2 ^ wbits0 ≤ 32768 := by
    have : 2 ^ wbits0 ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hwbits_hi; omega
  have hpow_ge : 256 ≤ 2 ^ wbits0 := by
    have : 2 ^ 8 ≤ 2 ^ wbits0 := Nat.pow_le_pow_right (by decide) hwbits_ge8; omega
  have h0_eoff : 0 ≤ eoff.toInt := by omega
  have hlim_w := wblk1.sizeLt; rw [ptrDiffLimit_val] at hlim_w
  dsimp only [updatewindowStage3Stmts, updatewindowAnn, inflateTU_fn_updatewindow,
    annotateCStmt, annotateCStmtAux, annotateCStmtListAux]
  -- 4. Stage 3: `if (copy >= state->wsize) { ... } else { ... }`
  have hlk_cp : RegEnv.lookup
      [("dist", .undef, .int .u32), ("state", .ptr iw.stBid 0, .ptr (.structTy "inflate_state")),
       ("copy", .int .u32 copy, .int .u32),
       ("end", .ptr eb eoff, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))),
       ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]
      "copy" = some (.int .u32 copy, .int .u32) := by
    simp [RegEnv.lookup_cons]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk, vcExprR_var_mk,
      hlk_cp, vcVarCont_some]
  refine ⟨rfl, nofun, nofun, ?_⟩
  have sh2 := SymHeap1.init (os := os) hs2
  symheap_read; vc_steps
  have hws2_nat : (BitVec.ofNat IntKind.u32.bits wsize2).toNat = wsize2 := by
    simp [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : wsize2 < 2 ^ 32)]
  rw [hws2_nat]
  by_cases hge_ws : wsize2 ≤ copy.toNat
  · -- Branch A: `copy >= state->wsize`
    rw [decide_eq_true (by omega)]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    have hec_mcp : Sem.enumConst? prog.tags "memcpy" = none := by
      rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)
    rw [h.base.gEnv_lookup_none "memcpy" (by decide), hec_mcp, h.prog_fnProtos_memcpy]
    dsimp only [CTy.unqual]
    change match (updatewindowSpecs h userExt).toContracts "memcpy" with | none => False | some spec => _
    rw [hctr_mcp]; dsimp only [CallSpec.toCallContract]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    unfold vcCallArgs
    refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl hs2
      (by zlib_schema_field_tac) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    unfold vcCallArgs; rw [vcExprR_binary_mk, vcExprR_var_mk,
      show RegEnv.lookup _ "end" = some (.ptr eb eoff, _) from rfl, vcVarCont_some]
    refine ⟨rfl, nofun, nofun, ?_⟩
    refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl hs2
      (by zlib_schema_field_tac) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    vc_steps
    try dsimp only [vcBinary, CTy.isPtr, Bool.true_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    try simp only [Sem.applyBinary, CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.signed,
      Bool.true_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.map]
    have he_sub : Sem.evalPtrAdd zlibPointerConfig prog.tags m2 (.ptr eb eoff) (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))
        (-(wsize2 : Int)) = some (.ptr eb (Int64.ofInt (eoff.toInt - wsize2))) :=
      hro_end2.evalPtrSub_nat (pos := eoff.toInt.toNat) (by omega) (by omega) (by omega) rfl
    rw [hws2_nat, he_sub]; dsimp only
    unfold vcCallArgs
    refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl hs2
      (by zlib_schema_field_tac) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    vc_steps
    let srcOffA : Int64 := Int64.ofInt (eoff.toInt - wsize2)
    have hsrcOffA : srcOffA.toInt = eoff.toInt - wsize2 := int64_ofInt_toInt (by omega) (by omega)
    have hco_mcp : Sem.coerceCallArgs m2 fmcp.paramTys fmcp.variadic
        [(.ptr wb 0, .ptr (.int .u8)), (.ptr eb srcOffA, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))),
         (.int .u32 (BitVec.ofNat IntKind.u32.bits wsize2), .int .u32)] =
        some [.ptr wb 0, .ptr eb srcOffA, .int .u64 (BitVec.ofNat 64 wsize2)] := by
      have hp_m : fmcp.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
      have hv_m : fmcp.variadic = false := rfl
      rw [hp_m, hv_m]
      simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, Sem.ofIntCast, hws2_nat]
      try rfl
    rw [hco_mcp]; dsimp only
    obtain ⟨bsA, hrdA, _, _⟩ := hro_end2.readBytes (off := srcOffA) (pos := srcOffA.toInt.toNat) (n := wsize2)
      (by omega) (by omega) (by omega)
    refine ⟨⟨wb, eb, 0, srcOffA, BitVec.ofNat 64 wsize2, bsA, rfl,
      hwb_ne_eb.elim (fun h0 => by dsimp only [wsize2] at *; omega) (fun hne => by simp [Libc.ptrDisjointOrEq, hne]),
      by simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : wsize2 < 2 ^ 64)] using hrdA,
      validWritableRange_iff.mpr ⟨wblk1, hwb2, hwp1,
        inBounds_iff.mpr ⟨by decide, by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : wsize2 < 2 ^ 64), wsize2]; omega⟩⟩⟩, ?_⟩
    intro rv_m m3 os3 hpo_m
    have hrv_m : rv_m = .ptr wb 0 := by rcases hpo_m with ⟨_, _, _, _, _, hargs, rfl, _⟩; injection hargs with h0 _; exact h0.symm
    subst hrv_m
    obtain ⟨hos3, hle23, hoth23, wblk3, hwb3, hmeta_w3, hconcr3, _⟩ :=
      memcpy_window_step hwb2 hro_end2 (by omega) (by omega)
        (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : wsize2 < 2 ^ 64)]; omega) hpo_m
    subst os3
    have hs3 : StructAt prog.tags m3 iw.stBid 0 inflateStateSchema true (mkValsSt2 whave2 wnext2) :=
      hs2.congr_blocks (hoth23 iw.stBid hwb_ne_st.symm)
    dsimp only [mkValsSt2] at hs3
    have sh3 := SymHeap1.init (os := os) hs3
    have hbu3 : BytesOutside m3 m3 iw.stBid 0 inflateStateSchema [] :=
      fun h1 h2 _ _ => by rw [h1] at h2; cases h2; rfl
    have hwb_mb_or_alloc : wb ∈ iw.ownedList ∨ (m.blocks wb = none ∧ alloc1 wb) := by
      rcases hwin_rel_ok with ⟨hws, _⟩ | ⟨_, ha, hnone, _⟩
      · exact Or.inl (by simp [InflateWitness.ownedList, hws])
      · exact Or.inr ⟨Option.isNone_iff_eq_none.mp hnone, by rw [ha]⟩
    have heff3 := step_mut_mb_or_alloc heff2 hwb_mb_or_alloc id hle23 hoth23 hwb2 hwb3 hmeta_w3
    -- `state->wnext = 0; state->whave = state->wsize; return 0;`
    vc_steps; sh_write1 sh3; vc_step
    symheap_write_bu1' sh3 , hbu3 , "wnext" , ⟨"wnext", 80, .int .u32, 4, 4⟩
    vc_step; sh_write1 sh3; sh_read1 sh3
    symheap_write_bu1' sh3 , hbu3 , "whave" , ⟨"whave", 76, .int .u32, 4, 4⟩
    vc_steps; rw [hk_ret]
    have hwb4 : m_cur.blocks wb = some wblk3 :=
      (sh3.eff.2.2.1 wb (by simp [hwb3])
        (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hwb_ne_st hrb.symm) id id).trans hwb3
    have heff4 := heff3.trans_symHeap1_st sh3.eff (fun b hb => by
      rcases hwin_rel_ok with ⟨_, hf⟩ | ⟨_, ha, hn0, _⟩
      · rw [hf] at hb; exact False.elim hb
      · rw [ha] at hb; subst hb; exact hn0)
    refine updatewindow_finish_ok hlib hiw hsb_not_own hfresh hwbits_f0 hwbits_ge8 hwbits_hi
      hwb_ne_st hwb_ne_sb hwin_rel_ok heff4 ?_ ?_
      (sh3.sAt.readField?_eq (fld := "window") (v := .ptr wb 0))
      (sh3.sAt.readNatField?_u32 (fld := "wsize") (n := wsize2) (bv := BitVec.ofNat IntKind.u32.bits wsize2) (hn := hws2_nat))
      (sh3.sAt.readNatField?_u32 (fld := "whave") (n := wsize2) (bv := BitVec.ofInt 32 (BitVec.ofNat IntKind.u32.bits wsize2).toNat)
        (hn := by rw [hws2_nat, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]))
      (sh3.sAt.readNatField?_u32 (fld := "wnext") (n := 0) (bv := 0) (hn := rfl))
      rfl (Nat.le_refl _) (by dsimp only [wsize2]; omega) (fun h => by omega)
      hwb4 (hmeta_w3.2.2.2.1.trans hwk1) (hmeta_w3.2.2.1.trans hwp1)
      (hmeta_w3.1 ▸ hwsz1) (hmeta_w3.2.1 ▸ hwal1)
      (fun j hj => by simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : wsize2 < 2 ^ 64)] using hconcr3 j (by
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : wsize2 < 2 ^ 64)] using hj))
    · intro stblk stblk' h1 h2
      obtain ⟨st2, hst2, _, _⟩ := heff2.2.2.2.1 iw.stBid stblk h1 (Or.inr (by simp [InflateWitness.ownedList])) id
      obtain ⟨hmeta2, hhi2⟩ := hbytes2 stblk st2 h1 hst2
      have hst3 : m3.blocks iw.stBid = some st2 := (hoth23 iw.stBid hwb_ne_st.symm).trans hst2
      obtain ⟨st4', hst4', hmeta4, _⟩ := sh3.eff.2.2.2.1 iw.stBid st2 hst3 (Or.inl ⟨_, .head _, rfl⟩) id
      rw [h2] at hst4'; cases hst4'
      refine ⟨hmeta2.trans hmeta4, fun i hlo hhi => (hbu3 hst3 h2 i ?_).trans (hhi2 i hlo hhi)⟩
      rintro ⟨f, hf_w, hf_m, hflo, hfhi⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_w
      have hfeq := hok_i.field?_of_mem hf_m
      rcases hf_w with hfn | hfn <;> rw [hfn] at hfeq
      · have hfd : inflateStateSchema.field? "whave" = some ⟨"whave", 76, .int .u32, 4, 4⟩ := by zlib_schema_field_tac
        rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; simp at hflo hfhi; omega
      · have hfd : inflateStateSchema.field? "wnext" = some ⟨"wnext", 80, .int .u32, 4, 4⟩ := by zlib_schema_field_tac
        rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; simp at hflo hfhi; omega
    · intro fld hnin
      have hnin4 : fld ∉ (["whave", "wnext"] : List String) := fun hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> exact hnin (by simp)
      exact (sh3.readField?_unchanged hcomp_i rfl hnin4).trans
        ((readField?_congr_block prog.tags (hoth23 iw.stBid hwb_ne_st.symm)).trans (hoth2 fld hnin))
  · -- Branch B: `copy < state->wsize`
    have hcopy_lt : copy.toNat < wsize2 := by omega
    rw [decide_eq_false (by omega)]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    -- `dist = state->wsize - state->wnext; if (dist > copy) dist = copy;`
    have hwn2_nat : (BitVec.ofNat IntKind.u32.bits wnext2).toNat = wnext2 := by
      simp [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : wnext2 < 2 ^ 32)]
    have hwh2_nat : (BitVec.ofNat IntKind.u32.bits whave2).toNat = whave2 := by
      simp [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : whave2 < 2 ^ 32)]
    refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl hs2
      (by zlib_schema_field_tac) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl hs2
      (by zlib_schema_field_tac) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    dsimp only [vcBinary, vcIntBinOp, CTy.intKind?, CTy.decay, CTy.unqual]
    rw [show IntKind.u32.usualArith IntKind.u32 = IntKind.u32 from rfl]
    dsimp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte,
      vcDiscardAssignVarCont_some, vcDiscardAssignStepCont, Sem.assignOpToBin?,
      vcPureCast?, vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.ofIntCast, valIntNum,
      RegEnv.lookup, RegEnv.set]
    simp only [string_beq_eq_decide, Bool.false_eq_true, decide_true, ↓reduceIte]
    try simp only [List.not_mem_nil, not_false_eq_true, false_implies, true_and]
    refine ⟨⟨_, rfl⟩, ?_⟩
    vc_bind
    have hdist_bv_id :
        BitVec.ofInt IntKind.u32.bits
          ((BitVec.ofInt IntKind.u32.bits ((BitVec.ofNat IntKind.u32.bits wsize2).toNat : Int) -
            BitVec.ofInt IntKind.u32.bits ((BitVec.ofNat IntKind.u32.bits wnext2).toNat : Int)).toNat : Int) =
        BitVec.ofNat IntKind.u32.bits wsize2 - BitVec.ofNat IntKind.u32.bits wnext2 := by
      apply BitVec.eq_of_toNat_eq
      dsimp only [IntKind.bits]
      rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofInt_natCast,
          BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.ofNat_toNat,
          BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq]
    rw [hdist_bv_id]
    let distRaw : Nat := wsize2 - wnext2
    let distNat : Nat := min distRaw copy.toNat
    have hdistRaw_eq : (BitVec.ofNat IntKind.u32.bits wsize2 - BitVec.ofNat IntKind.u32.bits wnext2).toNat = distRaw := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hwn2_nat, hws2_nat]; omega)), hws2_nat, hwn2_nat]
    -- Join `if (dist > copy) dist = copy;`
    let regs_dist : List (String × Val × CTy) :=
      [("dist", .int .u32 (BitVec.ofNat IntKind.u32.bits distNat), .int .u32),
       ("state", .ptr iw.stBid 0, .ptr (.structTy "inflate_state")),
       ("copy", .int .u32 copy, .int .u32),
       ("end", .ptr eb eoff, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))),
       ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]
    refine vcStmtListGen_if_join
      (fun s' => s' = { regs := regs_dist, stack := [], mem := m2, os := os }) ?_ ?_
    · vc_steps; rw [hdistRaw_eq]
      by_cases hgt : copy.toNat < distRaw
      · rw [decide_eq_true (by omega)]
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        vc_steps
        refine ⟨by simp [ValScalarTyped, CTy.unqual], ?_⟩
        have hcopy_eq : copy = BitVec.ofNat IntKind.u32.bits distNat := by
          apply BitVec.eq_of_toNat_eq
          simp [distNat, Nat.min_eq_right (Nat.le_of_lt hgt), IntKind.bits, BitVec.toNat_ofNat]
          omega
        dsimp only [kJoinOf, regs_dist]; rw [← hcopy_eq]
      · rw [decide_eq_false (by omega)]
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
        have hraw_eq : BitVec.ofNat IntKind.u32.bits wsize2 - BitVec.ofNat IntKind.u32.bits wnext2 =
            BitVec.ofNat IntKind.u32.bits distNat := by
          apply BitVec.eq_of_toNat_eq
          rw [hdistRaw_eq]
          simp [distNat, Nat.min_eq_left (by omega : distRaw ≤ copy.toNat), IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : distRaw < 2 ^ 32)]
        simp [regs_dist, hraw_eq]
    · rintro s' rfl
      dsimp only [regs_dist]
      have hdist_nat : (BitVec.ofNat IntKind.u32.bits distNat).toNat = distNat := by
        simp [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : distNat < 2 ^ 32)]
      -- `zmemcpy(state->window + state->wnext, end - copy, dist);`
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
      refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_memcpy ?_
      dsimp only [CTy.unqual]
      try change match (updatewindowSpecs h userExt).toContracts "memcpy" with | none => False | some spec => _
      rw [hctr_mcp]; dsimp only [CallSpec.toCallContract]
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      unfold vcCallArgs; rw [vcExprR_binary_mk]; sh_read1 sh2; sh_read1 sh2; vc_steps
      try dsimp only [vcBinary]
      try simp only [Sem.applyBinary, CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.signed,
        Bool.true_or, Bool.false_eq_true, ↓reduceIte, Option.map]
      have hwin_add : Sem.evalPtrAdd zlibPointerConfig prog.tags m2 (.ptr wb 0) (.int .u8) (wnext2 : Int) =
          some (.ptr wb (Int64.ofInt wnext2)) := by
        by_cases hkz : ((wnext2 : Int) == 0 && zlibPointerConfig.allowAddZeroAny)
        · have hwz : wnext2 = 0 := by simp at hkz; exact hkz.1
          rw [hwz]; simp [Sem.evalPtrAdd, zlibPointerConfig]
        · have hkz_f : ((wnext2 : Int) == 0 && zlibPointerConfig.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hkz
          have hsz1 : sizeofTy prog.tags (.int .u8) = 1 := by
            rw [sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]
          have hmax1 : max (1 : Int) ((1 : Nat) : Int) = 1 := rfl
          have hwn_lt : wnext2 < wsize2 := hst2_ok.2.1
          unfold Sem.evalPtrAdd
          simp only [hkz_f, Bool.false_eq_true, ↓reduceIte, hwb2, hsz1, hmax1, bind, Option.bind, guard, Pure.pure]
          have hnew : (0 : Int64).toInt + (wnext2 : Int) * 1 = wnext2 := by
            have h0 : (0 : Int64).toInt = 0 := rfl; rw [h0]; omega
          rw [hnew, decide_eq_true (by omega), decide_eq_true (by omega)]
          rfl
      rw [hwn2_nat, hwin_add]; dsimp only
      try dsimp only [vcBinary]
      simp only [show (BinOp.sub == BinOp.eq) = false from rfl,
        show (BinOp.sub == BinOp.ne) = false from rfl,
        Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      try simp only [Sem.applyBinary, CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.signed,
        Bool.true_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.map]
      have he_sub1 : Sem.evalPtrAdd zlibPointerConfig prog.tags m2 (.ptr eb eoff)
          (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) (-(copy.toNat : Int)) =
          some (.ptr eb (Int64.ofInt (eoff.toInt - copy.toNat))) :=
        hro_end2.evalPtrSub_nat (pos := eoff.toInt.toNat) (by omega) (by omega) (by omega) rfl
      rw [he_sub1]; dsimp only
      try (unfold vcCallArgs; vc_steps)
      let dstOff1 : Int64 := Int64.ofInt wnext2
      let srcOff1 : Int64 := Int64.ofInt (eoff.toInt - copy.toNat)
      have hdstOff1 : dstOff1.toInt = wnext2 := int64_ofInt_toInt (by omega) (by omega)
      have hsrcOff1 : srcOff1.toInt = eoff.toInt - copy.toNat := int64_ofInt_toInt (by omega) (by omega)
      have hco_mcp1 : Sem.coerceCallArgs m2 fmcp.paramTys fmcp.variadic
          [(.ptr wb dstOff1, .ptr (.int .u8)),
           (.ptr eb srcOff1, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))),
           (.int .u32 (BitVec.ofNat IntKind.u32.bits distNat), .int .u32)] =
          some [.ptr wb dstOff1, .ptr eb srcOff1, .int .u64 (BitVec.ofNat 64 distNat)] := by
        have hp_m : fmcp.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
        have hv_m : fmcp.variadic = false := rfl
        rw [hp_m, hv_m]
        simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, Sem.ofIntCast, hdist_nat]
        try rfl
      rw [hco_mcp1]; dsimp only
      obtain ⟨bs1, hrd1, _, _⟩ := hro_end2.readBytes (off := srcOff1) (pos := srcOff1.toInt.toNat) (n := distNat)
        (by omega) (by omega) (by omega)
      refine ⟨⟨wb, eb, dstOff1, srcOff1, BitVec.ofNat 64 distNat, bs1, rfl,
        by
          rcases hwb_ne_eb with h0 | hne
          · have hd0 : (BitVec.ofNat 64 distNat).toNat = 0 := by simp [distNat, h0]
            simp [Libc.ptrDisjointOrEq, hd0]; omega
          · simp [Libc.ptrDisjointOrEq, hne],
        by simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : distNat < 2 ^ 64)] using hrd1,
        validWritableRange_iff.mpr ⟨wblk1, hwb2, hwp1,
          inBounds_iff.mpr ⟨by omega, by simp [hdstOff1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : distNat < 2 ^ 64)]; omega⟩⟩⟩, ?_⟩
      intro rv_m1 m3 os3 hpo_m1
      have hrv_m1 : rv_m1 = .ptr wb dstOff1 := by rcases hpo_m1 with ⟨_, _, _, _, _, hargs, rfl, _⟩; injection hargs with h0 _; exact h0.symm
      subst hrv_m1
      obtain ⟨hos3, hle23, hoth23, wblk3, hwb3, hmeta_w3, hconcr3_new, hconcr3_old⟩ :=
        memcpy_window_step hwb2 hro_end2 (by omega) (by omega)
          (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : distNat < 2 ^ 64)]; omega) hpo_m1
      subst os3
      have hs3 : StructAt prog.tags m3 iw.stBid 0 inflateStateSchema true (mkValsSt2 whave2 wnext2) :=
        hs2.congr_blocks (hoth23 iw.stBid hwb_ne_st.symm)
      dsimp only [mkValsSt2] at hs3
      have sh3 := SymHeap1.init (os := os) hs3
      have hwb_mb_or_alloc : wb ∈ iw.ownedList ∨ (m.blocks wb = none ∧ alloc1 wb) := by
        rcases hwin_rel_ok with ⟨hws, _⟩ | ⟨_, ha, hnone, _⟩
        · exact Or.inl (by simp [InflateWitness.ownedList, hws])
        · exact Or.inr ⟨Option.isNone_iff_eq_none.mp hnone, by rw [ha]⟩
      have heff3 := step_mut_mb_or_alloc heff2 hwb_mb_or_alloc id hle23 hoth23 hwb2 hwb3 hmeta_w3
      have hro_end3 : ROByteBuf m3 eb eoff_beg.toInt.toNat (eoff_beg.toInt.toNat + copy.toNat) := by
        by_cases heq_ew : eb = wb
        · subst heq_ew
          rcases hwb_ne_eb with hcp0 | hbad
          · obtain ⟨eblk2, heb2, _, hsz2, _⟩ := hro_end2
            rw [hwb2] at heb2; injection heb2 with hq; subst hq
            exact ⟨wblk3, hwb3, Nat.le_add_right _ _, hmeta_w3.1 ▸ hsz2, fun i hlo hhi => by omega⟩
          · exact absurd rfl hbad
        · exact hro_end2.blocks_eq (hoth23 eb heq_ew)
      -- `copy -= dist;`
      vc_steps
      refine ⟨by simp [ValScalarTyped, CTy.unqual], ?_⟩
      try vc_bind
      let remNat : Nat := copy.toNat - distNat
      have hrem_nat : (copy - BitVec.ofNat IntKind.u32.bits distNat).toNat = remNat := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hdist_nat]; omega)), hdist_nat]
      have hrem_bv : copy - BitVec.ofNat IntKind.u32.bits distNat =
          BitVec.ofNat IntKind.u32.bits remNat := by
        apply BitVec.eq_of_toNat_eq; rw [hrem_nat]; simp [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remNat < 2 ^ 32)]
      rw [hrem_bv]
      -- `if (copy) { ... } else { ... }`
      try rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_some_mk, vcExprR_var_mk,
          show RegEnv.lookup _ "copy" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits remNat), .int .u32) from rfl]
      rw [vcVarCont_some]
      refine ⟨rfl, nofun, nofun, ?_⟩
      rw [vcBranch_int]
      by_cases hrem_pos : remNat ≠ 0
      · -- Branch B1: `copy > dist` (`remNat > 0`, `distNat = wsize2 - wnext2`, wraps around!)
        have hrem_nz : BitVec.ofNat IntKind.u32.bits remNat ≠ 0 := by
          intro h; have := congrArg BitVec.toNat h
          simp [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remNat < 2 ^ 32)] at this
          exact hrem_pos this
        have hdist_eq_raw : distNat = wsize2 - wnext2 := by omega
        refine ⟨fun _ => ?_, fun hc => False.elim (hc hrem_nz)⟩
        -- `zmemcpy(state->window, end - copy, copy);`
        rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
        refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_memcpy ?_
        dsimp only [CTy.unqual]
        try change match (updatewindowSpecs h userExt).toContracts "memcpy" with | none => False | some spec => _
        rw [hctr_mcp]; dsimp only [CallSpec.toCallContract]
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        unfold vcCallArgs; sh_read1 sh3
        unfold vcCallArgs; rw [vcExprR_binary_mk]; vc_step; vc_steps
        try dsimp only [vcBinary]
        simp only [show (BinOp.sub == BinOp.eq) = false from rfl,
          show (BinOp.sub == BinOp.ne) = false from rfl,
          Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        try simp only [Sem.applyBinary, CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.signed,
          Bool.true_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.map]
        have hrem_nat' : (BitVec.ofNat IntKind.u32.bits remNat).toNat = remNat := by
          simp [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remNat < 2 ^ 32)]
        have he_sub2 : Sem.evalPtrAdd zlibPointerConfig prog.tags m3 (.ptr eb eoff)
            (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) (-(remNat : Int)) =
            some (.ptr eb (Int64.ofInt (eoff.toInt - remNat))) :=
          hro_end3.evalPtrSub_nat (pos := eoff.toInt.toNat) (by omega) (by omega) (by omega) rfl
        rw [hrem_nat', he_sub2]; dsimp only
        try (unfold vcCallArgs; vc_steps)
        let srcOff2 : Int64 := Int64.ofInt (eoff.toInt - remNat)
        have hsrcOff2 : srcOff2.toInt = eoff.toInt - remNat := int64_ofInt_toInt (by omega) (by omega)
        have hco_mcp2 : Sem.coerceCallArgs m3 fmcp.paramTys fmcp.variadic
            [(.ptr wb 0, .ptr (.int .u8)),
             (.ptr eb srcOff2, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))),
             (.int .u32 (BitVec.ofNat IntKind.u32.bits remNat), .int .u32)] =
            some [.ptr wb 0, .ptr eb srcOff2, .int .u64 (BitVec.ofNat 64 remNat)] := by
          have hp_m : fmcp.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
          have hv_m : fmcp.variadic = false := rfl
          rw [hp_m, hv_m]
          simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, Sem.ofIntCast, hrem_nat']
          try rfl
        rw [hco_mcp2]; dsimp only
        obtain ⟨bs2, hrd2, _, _⟩ := hro_end3.readBytes (off := srcOff2) (pos := srcOff2.toInt.toNat) (n := remNat)
          (by omega) (by omega) (by omega)
        refine ⟨⟨wb, eb, 0, srcOff2, BitVec.ofNat 64 remNat, bs2, rfl,
          hwb_ne_eb.elim (fun h0 => by omega) (fun hne => by simp [Libc.ptrDisjointOrEq, hne]),
          by simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remNat < 2 ^ 64)] using hrd2,
          validWritableRange_iff.mpr ⟨wblk3, hwb3, hmeta_w3.2.2.1.trans hwp1,
            inBounds_iff.mpr ⟨by decide, by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remNat < 2 ^ 64), hmeta_w3.1]; omega⟩⟩⟩, ?_⟩
        intro rv_m2 m4 os4 hpo_m2
        have hrv_m2 : rv_m2 = .ptr wb 0 := by rcases hpo_m2 with ⟨_, _, _, _, _, hargs, rfl, _⟩; injection hargs with h0 _; exact h0.symm
        subst hrv_m2
        obtain ⟨hos4, hle34, hoth34, wblk4, hwb4, hmeta_w4, hconcr4_new, hconcr4_old⟩ :=
          memcpy_window_step hwb3 hro_end3 (by omega) (by omega)
            (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remNat < 2 ^ 64)]; omega) hpo_m2
        subst os4
        have hs4 : StructAt prog.tags m4 iw.stBid 0 inflateStateSchema true (mkValsSt2 whave2 wnext2) :=
          hs3.congr_blocks (hoth34 iw.stBid hwb_ne_st.symm)
        dsimp only [mkValsSt2] at hs4
        have sh4 := SymHeap1.init (os := os) hs4
        have hbu4 : BytesOutside m4 m4 iw.stBid 0 inflateStateSchema [] :=
          fun h1 h2 _ _ => by rw [h1] at h2; cases h2; rfl
        have heff4 := step_mut_mb_or_alloc heff3 hwb_mb_or_alloc id hle34 hoth34 hwb3 hwb4 hmeta_w4
        -- `state->wnext = copy; state->whave = state->wsize; return 0;`
        vc_steps; sh_write1 sh4; vc_steps
        symheap_write_bu1v sh4 , hbu4 , "wnext" , ⟨"wnext", 80, .int .u32, 4, 4⟩ , (.int .u32 (BitVec.ofInt 32 (BitVec.ofNat IntKind.u32.bits remNat).toNat))
        vc_step; sh_write1 sh4; sh_read1 sh4
        symheap_write_bu1' sh4 , hbu4 , "whave" , ⟨"whave", 76, .int .u32, 4, 4⟩
        vc_steps; rw [hk_ret]
        have hwb5 : m_cur.blocks wb = some wblk4 :=
          (sh4.eff.2.2.1 wb (by simp [hwb4])
            (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hwb_ne_st hrb.symm) id id).trans hwb4
        have heff5 := heff4.trans_symHeap1_st sh4.eff (fun b hb => by
          rcases hwin_rel_ok with ⟨_, hf⟩ | ⟨_, ha, hn0, _⟩
          · rw [hf] at hb; exact False.elim hb
          · rw [ha] at hb; subst hb; exact hn0)
        have hconcr_all : ∀ j < wsize2, ∃ u : UInt8, wblk4.bytes j = .byte u := by
          intro j hj
          by_cases h1 : j < remNat
          · simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remNat < 2 ^ 64)] using hconcr4_new j (by
              simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remNat < 2 ^ 64)] using h1)
          · have heq43 : wblk4.bytes j = wblk3.bytes j :=
              hconcr4_old j (Or.inr (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remNat < 2 ^ 64)]; omega))
            rw [heq43]
            by_cases h2 : wnext2 ≤ j
            · have h3 := hconcr3_new (j - wnext2) (by
                simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : distNat < 2 ^ 64)]; omega)
              have hidx : dstOff1.toInt.toNat + (j - wnext2) = j := by omega
              rwa [hidx] at h3
            · have heq31 : wblk3.bytes j = wblk1.bytes j :=
                hconcr3_old j (Or.inl (by omega))
              rw [heq31]
              have hj_lt_wh : j < whave2 := by
                by_cases hfull : whave2 < wsize2
                · rw [hst2_ok.2.2.1 hfull] at h2; omega
                · omega
              exact hst2_ok.2.2.2 j hj_lt_wh
        refine updatewindow_finish_ok hlib hiw hsb_not_own hfresh hwbits_f0 hwbits_ge8 hwbits_hi
          hwb_ne_st hwb_ne_sb hwin_rel_ok heff5 ?_ ?_
          (sh4.sAt.readField?_eq (fld := "window") (v := .ptr wb 0))
          (sh4.sAt.readNatField?_u32 (fld := "wsize") (n := wsize2) (bv := BitVec.ofNat IntKind.u32.bits wsize2) (hn := hws2_nat))
          (sh4.sAt.readNatField?_u32 (fld := "whave") (n := wsize2) (bv := BitVec.ofInt 32 (BitVec.ofNat IntKind.u32.bits wsize2).toNat)
            (hn := by rw [hws2_nat, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]))
          (sh4.sAt.readNatField?_u32 (fld := "wnext") (n := remNat) (bv := BitVec.ofInt 32 (BitVec.ofNat IntKind.u32.bits remNat).toNat)
            (hn := by rw [hrem_nat', BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]))
          rfl (Nat.le_refl _) (by dsimp only [wsize2] at *; omega) (fun h => by omega)
          hwb5 ((hmeta_w3.trans hmeta_w4).2.2.2.1.trans hwk1) ((hmeta_w3.trans hmeta_w4).2.2.1.trans hwp1)
          ((hmeta_w3.trans hmeta_w4).1 ▸ hwsz1) ((hmeta_w3.trans hmeta_w4).2.1 ▸ hwal1)
          hconcr_all
        · intro stblk stblk' h1 h2
          obtain ⟨st2, hst2, _, _⟩ := heff2.2.2.2.1 iw.stBid stblk h1 (Or.inr (by simp [InflateWitness.ownedList])) id
          obtain ⟨hmeta2, hhi2⟩ := hbytes2 stblk st2 h1 hst2
          have hst4 : m4.blocks iw.stBid = some st2 :=
            (hoth34 iw.stBid hwb_ne_st.symm).trans ((hoth23 iw.stBid hwb_ne_st.symm).trans hst2)
          obtain ⟨st5', hst5', hmeta5, _⟩ := sh4.eff.2.2.2.1 iw.stBid st2 hst4 (Or.inl ⟨_, .head _, rfl⟩) id
          rw [h2] at hst5'; cases hst5'
          refine ⟨hmeta2.trans hmeta5, fun i hlo hhi => (hbu4 hst4 h2 i ?_).trans (hhi2 i hlo hhi)⟩
          rintro ⟨f, hf_w, hf_m, hflo, hfhi⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_w
          have hfeq := hok_i.field?_of_mem hf_m
          rcases hf_w with hfn | hfn <;> rw [hfn] at hfeq
          · have hfd : inflateStateSchema.field? "whave" = some ⟨"whave", 76, .int .u32, 4, 4⟩ := by zlib_schema_field_tac
            rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; simp at hflo hfhi; omega
          · have hfd : inflateStateSchema.field? "wnext" = some ⟨"wnext", 80, .int .u32, 4, 4⟩ := by zlib_schema_field_tac
            rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; simp at hflo hfhi; omega
        · intro fld hnin
          have hnin5 : fld ∉ (["whave", "wnext"] : List String) := fun hm => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> exact hnin (by simp)
          exact (sh4.readField?_unchanged hcomp_i rfl hnin5).trans
            ((readField?_congr_block prog.tags ((hoth34 iw.stBid hwb_ne_st.symm).trans (hoth23 iw.stBid hwb_ne_st.symm))).trans (hoth2 fld hnin))
      · -- Branch B2: `copy == 0` (`copy ≤ wsize2 - wnext2`, `distNat = copy.toNat`)
        have hrem_z : BitVec.ofNat IntKind.u32.bits remNat = 0 := by
          rw [show remNat = 0 from by omega]; rfl
        rw [hrem_z]
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
        have hwn_add_le : wnext2 + distNat ≤ wsize2 := by omega
        have hbu3 : BytesOutside m3 m3 iw.stBid 0 inflateStateSchema [] :=
          fun h1 h2 _ _ => by rw [h1] at h2; cases h2; rfl
        -- `state->wnext += dist; if (state->wnext == state->wsize) state->wnext = 0; if (state->whave < state->wsize) state->whave += dist; return 0;`
        rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; sh_write1 sh3; vc_steps
        refine sh3.vc_assign_comp_by_mem_bu hbu3 rfl
          (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? "wnext" = some ⟨"wnext", 80, .int .u32, 4, 4⟩)).1
          rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide) (by vc_field_vals_tac) (fun _ hp => by cases hp) ?_
        rw [vcBinary_int_mk, show (CTy.int .u32).intKind? = some .u32 from rfl, vcBinaryIntCont_some]
        simp only [show (BinOp.add == BinOp.shl || BinOp.add == BinOp.shr) = false from rfl,
          show IntKind.usualArith .u32 .u32 = .u32 from rfl,
          vcArithBody_u32, bv_ofInt_valIntNum, ↓reduceIte, Bool.false_eq_true, true_and]
        dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
          Sem.ofIntCast, valIntNum, IntKind.signed]
        simp only [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨_, rfl⟩, fun m4 sh4 hbu4 => ?_⟩
        try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
        have hwn4_nat : (BitVec.ofNat IntKind.u32.bits wnext2 + BitVec.ofNat IntKind.u32.bits distNat).toNat = wnext2 + distNat := by
          rw [BitVec.toNat_add, hwn2_nat, hdist_nat]
          dsimp only [IntKind.bits]; exact Nat.mod_eq_of_lt (by omega)
        let wnextFin : Nat := if wnext2 + distNat = wsize2 then 0 else wnext2 + distNat
        let whaveFin : Nat := if whave2 < wsize2 then whave2 + distNat else whave2
        -- Notice `whave2 < wsize2 → wnext2 = whave2`, so `whaveFin ≤ wsize2` and `(whaveFin < wsize2 → wnextFin = whaveFin)`!
        have hfin_ok : whaveFin ≤ wsize2 ∧ wnextFin < wsize2 ∧ (whaveFin < wsize2 → wnextFin = whaveFin) := by
          dsimp only [wnextFin, whaveFin]
          have hwh_imp := hst2_ok.2.2.1
          have hwh_le := hst2_ok.1
          by_cases h1 : wnext2 + distNat = wsize2 <;> by_cases h2 : whave2 < wsize2 <;> simp [h1, h2] <;> omega
        have hconcr_fin : ∀ j < whaveFin, ∃ u : UInt8, wblk3.bytes j = .byte u := by
          intro j hj
          by_cases h1 : wnext2 ≤ j ∧ j < wnext2 + distNat
          · have h3 := hconcr3_new (j - wnext2) (by
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : distNat < 2 ^ 64)]; omega)
            have hidx : dstOff1.toInt.toNat + (j - wnext2) = j := by omega
            rwa [hidx] at h3
          · have heq31 : wblk3.bytes j = wblk1.bytes j :=
              hconcr3_old j (by simp [hdstOff1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : distNat < 2 ^ 64)]; omega)
            rw [heq31]
            have hj_lt : j < whave2 := by
              dsimp only [whaveFin] at hj
              by_cases h2 : whave2 < wsize2
              · simp [h2] at hj; have := hst2_ok.2.2.1 h2; omega
              · simp [h2] at hj; exact hj
            exact hst2_ok.2.2.2 j hj_lt
        -- Join 1: `if (state->wnext == state->wsize) state->wnext = 0;`
        let vals_after_wn : FieldVals :=
          ((((FieldVals.empty.set "wbits" (.int .u32 (BitVec.ofNat IntKind.u32.bits wbits0))).set
            "wsize" (.int .u32 (BitVec.ofNat IntKind.u32.bits wsize2))).set
            "whave" (.int .u32 (BitVec.ofNat IntKind.u32.bits whave2))).set
            "wnext" (.int .u32 (BitVec.ofNat IntKind.u32.bits wnextFin))).set "window" (.ptr wb 0)
        let regs_b2 : List (String × Val × CTy) :=
          [("dist", .int .u32 (BitVec.ofNat IntKind.u32.bits distNat), .int .u32),
           ("state", .ptr iw.stBid 0, .ptr (.structTy "inflate_state")),
           ("copy", .int .u32 0, .int .u32),
           ("end", .ptr eb eoff, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))),
           ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]
        refine vcStmtListGen_if_join
          (fun s' => s'.regs = regs_b2 ∧ s'.stack = [] ∧ s'.os = os ∧
            SymHeap1 prog.tags m3 os s'.mem os iw.stBid 0 inflateStateSchema vals_after_wn ["wnext"] (fun _ => False) ∧
            BytesOutside m3 s'.mem iw.stBid 0 inflateStateSchema ["wnext"]) ?_ ?_
        · rw [vcExprR_binary_mk]; sh_read1 sh4; sh_read1 sh4
          vc_steps
          rw [hwn4_nat, hws2_nat]
          by_cases hwrap : wnext2 + distNat = wsize2
          · rw [decide_eq_true (by simp [beq_iff_eq]; omega)]; try dsimp only [↓reduceIte]
            refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
            (try rw [vcStmtGen_expr_mk]); sh_write1 sh4
            rw [vcExprR_lit_mk]; dsimp only [Sem.ofIntCast]
            symheap_write_bu1v sh4 , hbu4 , "wnext" , ⟨"wnext", 80, .int .u32, 4, 4⟩ , (.int .u32 0)
            dsimp only [kJoinOf, regs_b2]
            refine ⟨rfl, rfl, rfl, ?_, hbu4.widen_written (by intro k hk; simp at hk ⊢; exact hk)⟩
            exact (sh4.congr_vals (vals2 := vals_after_wn) (by
              intro f v _ hv
              simp only [vals_after_wn, wnextFin, hwrap, ↓reduceIte, FieldVals.set] at hv ⊢
              by_cases h1 : f.name = "window"; · simp [h1] at hv ⊢; exact hv
              by_cases h2 : f.name = "wnext"; · simp [h2] at hv ⊢; exact hv
              by_cases h3 : f.name = "whave"; · simp [h3] at hv ⊢; exact hv
              by_cases h4 : f.name = "wsize"; · simp [h4] at hv ⊢; exact hv
              by_cases h5 : f.name = "wbits"; · simp [h5] at hv ⊢; exact hv
              simp [h1, h2, h3, h4, h5, FieldVals.empty] at hv)).widen_written
              (w2 := ["wnext"]) (by intro k hk; simp at hk ⊢; exact hk)
          · rw [decide_eq_false (by simp [beq_iff_eq]; omega)]; try dsimp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
            dsimp only [regs_b2]
            try simp only [eq_self, true_and]
            refine ⟨?_, hbu4⟩
            have hbv_eq : BitVec.ofNat IntKind.u32.bits wnext2 + BitVec.ofNat IntKind.u32.bits distNat =
                BitVec.ofNat IntKind.u32.bits wnextFin := by
              apply BitVec.eq_of_toNat_eq; rw [hwn4_nat]
              simp [wnextFin, hwrap, IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : wnext2 + distNat < 2 ^ 32)]
            exact sh4.congr_vals (vals2 := vals_after_wn) (by
              intro f v _ hv
              simp only [vals_after_wn, hbv_eq, FieldVals.set] at hv ⊢
              by_cases h1 : f.name = "window"; · simp [h1] at hv ⊢; exact hv
              by_cases h2 : f.name = "wnext"; · simp [h2] at hv ⊢; exact hv
              by_cases h3 : f.name = "whave"; · simp [h3] at hv ⊢; exact hv
              by_cases h4 : f.name = "wsize"; · simp [h4] at hv ⊢; exact hv
              by_cases h5 : f.name = "wbits"; · simp [h5] at hv ⊢; exact hv
              simp [h1, h2, h3, h4, h5, FieldVals.empty] at hv)
        · rintro ⟨regs5, stk5, m5, os5⟩ ⟨hregs5, hstk5, hos5, sh5, hbu5⟩
          dsimp only [vals_after_wn] at hregs5 hstk5 hos5 sh5 hbu5
          rw [hregs5, hstk5, hos5]; dsimp only [regs_b2]
          -- `if (state->whave < state->wsize) state->whave += dist; return 0;`
          let vals_fin : FieldVals :=
            ((((FieldVals.empty.set "wbits" (.int .u32 (BitVec.ofNat IntKind.u32.bits wbits0))).set
              "wsize" (.int .u32 (BitVec.ofNat IntKind.u32.bits wsize2))).set
              "whave" (.int .u32 (BitVec.ofNat IntKind.u32.bits whaveFin))).set
              "wnext" (.int .u32 (BitVec.ofNat IntKind.u32.bits wnextFin))).set "window" (.ptr wb 0)
          refine vcStmtListGen_if_join
            (fun s' => s'.regs = regs_b2 ∧ s'.stack = [] ∧ s'.os = os ∧
              SymHeap1 prog.tags m3 os s'.mem os iw.stBid 0 inflateStateSchema vals_fin ["whave", "wnext"] (fun _ => False) ∧
              BytesOutside m3 s'.mem iw.stBid 0 inflateStateSchema ["whave", "wnext"]) ?_ ?_
          · rw [vcExprR_binary_mk]; sh_read1 sh5; sh_read1 sh5
            vc_steps
            rw [hwh2_nat, hws2_nat]
            by_cases hlt_wh : whave2 < wsize2
            · rw [decide_eq_true (by omega)]; try dsimp only [↓reduceIte]
              refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
              (try rw [vcStmtGen_expr_mk]); sh_write1 sh5
              rw [vcExprR_var_mk,
                show RegEnv.lookup _ "dist" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits distNat), .int .u32) from rfl,
                vcVarCont_some]
              refine ⟨rfl, nofun, nofun, ?_⟩
              dsimp only [CTy.decay]
              refine sh5.vc_assign_comp_by_mem_bu hbu5 rfl
                (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? "whave" = some ⟨"whave", 76, .int .u32, 4, 4⟩)).1
                rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide) (by vc_field_vals_tac) (fun _ hp => by cases hp) ?_
              rw [vcBinary_int_mk, show (CTy.int .u32).intKind? = some .u32 from rfl, vcBinaryIntCont_some]
              simp only [show (BinOp.add == BinOp.shl || BinOp.add == BinOp.shr) = false from rfl,
                show IntKind.usualArith .u32 .u32 = .u32 from rfl,
                vcArithBody_u32, bv_ofInt_valIntNum, ↓reduceIte, Bool.false_eq_true, true_and]
              dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
                Sem.ofIntCast, valIntNum, IntKind.signed]
              simp only [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.false_eq_true, ↓reduceIte]
              refine ⟨⟨_, rfl⟩, fun m5' sh5' hbu5' => ?_⟩
              try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
              have hwh_bv : BitVec.ofNat IntKind.u32.bits whave2 + BitVec.ofNat IntKind.u32.bits distNat =
                  BitVec.ofNat IntKind.u32.bits whaveFin := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_add, hwh2_nat, hdist_nat]
                simp [whaveFin, hlt_wh, IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : whave2 + distNat < 2 ^ 32)]
              dsimp only [kJoinOf, regs_b2]
              refine ⟨rfl, rfl, rfl, ?_, hbu5'⟩
              exact sh5'.congr_vals (vals2 := vals_fin) (by
                intro f v _ hv
                simp only [vals_fin, hwh_bv, FieldVals.set] at hv ⊢
                by_cases h1 : f.name = "window"; · simp [h1] at hv ⊢; exact hv
                by_cases h2 : f.name = "wnext"; · simp [h2] at hv ⊢; exact hv
                by_cases h3 : f.name = "whave"; · simp [h3] at hv ⊢; exact hv
                by_cases h4 : f.name = "wsize"; · simp [h4] at hv ⊢; exact hv
                by_cases h5 : f.name = "wbits"; · simp [h5] at hv ⊢; exact hv
                simp [h1, h2, h3, h4, h5, FieldVals.empty] at hv)
            · rw [decide_eq_false (by omega)]; try dsimp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
              dsimp only [regs_b2]
              try simp only [eq_self, true_and]
              refine ⟨?_, hbu5.widen_written (fun k hk => List.mem_cons_of_mem _ hk)⟩
              exact (sh5.congr_vals (vals2 := vals_fin) (by
                intro f v _ hv
                simp only [vals_fin, whaveFin, hlt_wh, ↓reduceIte, FieldVals.set] at hv ⊢
                by_cases h1 : f.name = "window"; · simp [h1] at hv ⊢; exact hv
                by_cases h2 : f.name = "wnext"; · simp [h2] at hv ⊢; exact hv
                by_cases h3 : f.name = "whave"; · simp [h3] at hv ⊢; exact hv
                by_cases h4 : f.name = "wsize"; · simp [h4] at hv ⊢; exact hv
                by_cases h5 : f.name = "wbits"; · simp [h5] at hv ⊢; exact hv
                simp [h1, h2, h3, h4, h5, FieldVals.empty] at hv)).widen_written
                (w2 := ["whave", "wnext"]) (fun k hk => List.mem_cons_of_mem _ hk)
          · rintro ⟨regs6, stk6, m6, os6⟩ ⟨hregs6, hstk6, hos6, sh6, hbu6⟩
            dsimp only [vals_fin] at hregs6 hstk6 hos6 sh6 hbu6
            rw [hregs6, hstk6, hos6]; vc_steps; rw [hk_ret]
            have hwb6 : m6.blocks wb = some wblk3 :=
              (sh6.eff.2.2.1 wb (by simp [hwb3])
                (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hwb_ne_st hrb.symm) id id).trans hwb3
            have heff6 := heff3.trans_symHeap1_st sh6.eff (fun b hb => by
              rcases hwin_rel_ok with ⟨_, hf⟩ | ⟨_, ha, hn0, _⟩
              · rw [hf] at hb; exact False.elim hb
              · rw [ha] at hb; subst hb; exact hn0)
            refine updatewindow_finish_ok hlib hiw hsb_not_own hfresh hwbits_f0 hwbits_ge8 hwbits_hi
              hwb_ne_st hwb_ne_sb hwin_rel_ok heff6 ?_ ?_
              (sh6.sAt.readField?_eq (fld := "window") (v := .ptr wb 0))
              (sh6.sAt.readNatField?_u32 (bv := BitVec.ofNat IntKind.u32.bits wsize2) (hn := hws2_nat))
              (sh6.sAt.readNatField?_u32 (bv := BitVec.ofNat IntKind.u32.bits whaveFin)
                (hn := by simp [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : whaveFin < 2 ^ 32)]))
              (sh6.sAt.readNatField?_u32 (bv := BitVec.ofNat IntKind.u32.bits wnextFin)
                (hn := by simp [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : wnextFin < 2 ^ 32)]))
              rfl hfin_ok.1 hfin_ok.2.1 hfin_ok.2.2
              hwb6 (hmeta_w3.2.2.2.1.trans hwk1) (hmeta_w3.2.2.1.trans hwp1)
              (hmeta_w3.1 ▸ hwsz1) (hmeta_w3.2.1 ▸ hwal1) hconcr_fin
            · intro stblk stblk' h1 h2
              obtain ⟨st2, hst2, _, _⟩ := heff2.2.2.2.1 iw.stBid stblk h1 (Or.inr (by simp [InflateWitness.ownedList])) id
              obtain ⟨hmeta2, hhi2⟩ := hbytes2 stblk st2 h1 hst2
              have hst3 : m3.blocks iw.stBid = some st2 := (hoth23 iw.stBid hwb_ne_st.symm).trans hst2
              obtain ⟨st6', hst6', hmeta6, _⟩ := sh6.eff.2.2.2.1 iw.stBid st2 hst3 (Or.inl ⟨_, .head _, rfl⟩) id
              rw [h2] at hst6'; cases hst6'
              refine ⟨hmeta2.trans hmeta6, fun i hlo hhi => (hbu6 hst3 h2 i ?_).trans (hhi2 i hlo hhi)⟩
              rintro ⟨f, hf_w, hf_m, hflo, hfhi⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_w
              have hfeq := hok_i.field?_of_mem hf_m
              rcases hf_w with hfn | hfn <;> rw [hfn] at hfeq
              · have hfd : inflateStateSchema.field? "whave" = some ⟨"whave", 76, .int .u32, 4, 4⟩ := by zlib_schema_field_tac
                rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; simp at hflo hfhi; omega
              · have hfd : inflateStateSchema.field? "wnext" = some ⟨"wnext", 80, .int .u32, 4, 4⟩ := by zlib_schema_field_tac
                rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; simp at hflo hfhi; omega
            · intro fld hnin
              have hnin6 : fld ∉ (["whave", "wnext"] : List String) := fun hm => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> exact hnin (by simp)
              exact (sh6.readField?_unchanged hcomp_i rfl hnin6).trans
                ((readField?_congr_block prog.tags (hoth23 iw.stBid hwb_ne_st.symm)).trans (hoth2 fld hnin))

theorem updatewindow_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (updatewindowSpecs h userExt)
      inflateTU_fn_updatewindow updatewindowAnn
      (UpdatewindowPre prog gEnv m0 os0) (FrozenUpdatewindowPost prog gEnv m0 os0) := by
  let fzca : CallSpec prog zlibPointerConfig (zlibExt userExt) := zcallocCallSpec h.base
  let fmcp : CallSpec prog zlibPointerConfig (zlibExt userExt) :=
    memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff userExt)
  have hsym_zca : fzca.sym = "zcalloc" := rfl
  have hsym_mcp : fmcp.sym = "memcpy" := rfl
  have hctr_mcp : (updatewindowSpecs h userExt).toContracts "memcpy" = some fmcp.toCallContract := by
    dsimp only [updatewindowSpecs]; rw [SpecEnv.toContracts_apply, ← hsym_mcp, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_zca : (updatewindowSpecs h userExt).toContracts "zcalloc" = some fzca.toCallContract := by
    dsimp only [updatewindowSpecs]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_mcp]; decide),
      ← hsym_zca, Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, sb, soff, endPtr, copy, iw, rfl, rfl, hiw,
    ⟨wbits0, hwbits_f0, hwbits_ge8⟩, hsb_not_own, hfresh,
    eb, eoff, rfl, hcopy_le_eoff, hread_end, heb_not_own, _⟩
  dsimp only [inflateTU_fn_updatewindow, updatewindowAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  -- Declarations: `struct inflate_state FAR *state; unsigned dist;`
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  have hok_s := zStreamLayoutOK_of_init h
  have hok_i := inflateStateLayoutOK_of_init h
  have hcomp_i := inflateStateSchemaComplete_of_init h
  have hne_sb_st : sb ≠ iw.stBid := fun heq => hsb_not_own (heq ▸ by simp [InflateWitness.ownedList])
  rcases hread_end with ⟨eb', eoff_beg, eblk0, hpeq_e, heb0, hein0, heconcr0⟩
  injection hpeq_e with h1 h2; subst h1
  have h0_ebeg : 0 ≤ eoff_beg.toInt := (inBounds_iff.mp hein0).1
  have hlim_e := eblk0.sizeLt; rw [ptrDiffLimit_val] at hlim_e
  have h0_eoff : 0 ≤ eoff.toInt := by omega
  have heoff_lt : eoff.toInt < 2 ^ 63 := eoff.toBitVec.toInt_lt
  have hbeg_toInt : eoff_beg.toInt = eoff.toInt - (copy.toNat : Int) := by
    rw [← h2]; exact int64_ofInt_toInt (by omega) (by omega)
  have hro_end : ROByteBuf m eb eoff_beg.toInt.toNat (eoff_beg.toInt.toNat + copy.toNat) :=
    ⟨eblk0, heb0, Nat.le_add_right _ _, (inBounds_iff.mp hein0).2, fun i hlo hhi => by
      have := heconcr0 (i - eoff_beg.toInt.toNat) (by omega)
      rwa [show eoff_beg.toInt.toNat + (i - eoff_beg.toInt.toNat) = i by omega] at this⟩
  have hesz_eoff : eoff.toInt.toNat ≤ eblk0.size := by
    have := (inBounds_iff.mp hein0).2; omega
  -- Unpack initial window fields from `hiw`
  rcases hiw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
    ⟨_, wbits_inv, wsize0, whave0, wnext0, _, _, _, _, hwbits_inv, hwsize0_f, hwhave0_f, hwnext0_f,
     _, _, _, _, hwbits_ok, _, _, _, hwin_match⟩
  have hwb_eq0 : wbits_inv = wbits0 := Option.some.inj (hwbits_inv.symm.trans hwbits_f0)
  subst wbits_inv
  have hwbits_hi : wbits0 ≤ 15 := by rcases hwbits_ok with h0 | ⟨_, h15⟩ <;> omega
  have hwbits_lt32 : wbits0 < 2 ^ 32 := by omega
  have hpow_le : 2 ^ wbits0 ≤ 32768 := by
    have : 2 ^ wbits0 ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hwbits_hi
    omega
  have hpow_ge : 256 ≤ 2 ^ wbits0 := by
    have : 2 ^ 8 ≤ 2 ^ wbits0 := Nat.pow_le_pow_right (by decide) hwbits_ge8
    omega
  have hshl_toNat : ((1 : BVU32) <<< wbits0).toNat = 2 ^ wbits0 := by
    rw [BitVec.toNat_shiftLeft, show (1 : BVU32).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul]
    dsimp only [IntKind.bits]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨_, hwbits_rv⟩ := readVal_u32_of_readNatField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hwbits_f0
  obtain ⟨hwsize0_lt, hwsize0_rv⟩ := readVal_u32_of_readNatField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hwsize0_f
  obtain ⟨hwhave0_lt, hwhave0_rv⟩ := readVal_u32_of_readNatField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hwhave0_f
  obtain ⟨hwnext0_lt, hwnext0_rv⟩ := readVal_u32_of_readNatField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hwnext0_f
  let winVal0 : Val := match iw.win? with | none => .null | some wb => .ptr wb 0
  have hwin0_f : readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "window" = some winVal0 := by
    cases hw : iw.win? with
    | none => simp only [winVal0, hw] at hwin_match ⊢; exact hwin_match.1
    | some wb => simp only [winVal0, hw] at hwin_match ⊢; exact hwin_match.2.2.1
  have hwin0_rv := readVal_of_readField?_schema hok_i rfl (by zlib_schema_field_tac) hwin0_f
  obtain ⟨op0, hs_op, hop_ok⟩ := hiw.2.2.2.2.2.1
  have hs_za := hiw.2.2.2.1
  have hs_st := hiw.2.2.1
  -- Initialize `SymHeap1` on `iw.stBid`
  have sh0 := ((((SymHeap1.init (os := os) (hiw.to_structAt_empty h)).withField
    (fld := "wbits") (by zlib_schema_field_tac) hwbits_rv).withField
    (fld := "wsize") (by zlib_schema_field_tac) hwsize0_rv).withField
    (fld := "whave") (by zlib_schema_field_tac) hwhave0_rv).withField
    (fld := "wnext") (by zlib_schema_field_tac) hwnext0_rv |>.withField
    (fld := "window") (by zlib_schema_field_tac) hwin0_rv
  -- 1. `state = (struct inflate_state FAR *)strm->state;`
  vc_steps
  refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
    (by zlib_schema_field_tac) (by decide) hs_st ?_
  dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
    vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, Sem.assignOpToBin?, vcBindVal]
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by decide, rfl, Or.inr ⟨iw.stBid, 0, rfl⟩, ?_⟩
  rintro _ rfl
  let regs0 : List (String × Val × CTy) :=
    [("dist", .undef, .int .u32),
     ("state", .ptr iw.stBid 0, .ptr (.structTy "inflate_state")),
     ("copy", .int .u32 copy, .int .u32),
     ("end", .ptr eb eoff, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))),
     ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]
  -- 2. Stage 1: `if (state->window == Z_NULL) { ... }`
  let mkValsSt1 : Val → FieldVals := fun wv =>
    ((((FieldVals.empty.set "wbits" (.int .u32 (BitVec.ofNat IntKind.u32.bits wbits0))).set
      "wsize" (.int .u32 (BitVec.ofNat IntKind.u32.bits wsize0))).set
      "whave" (.int .u32 (BitVec.ofNat IntKind.u32.bits whave0))).set
      "wnext" (.int .u32 (BitVec.ofNat IntKind.u32.bits wnext0))).set "window" wv
  refine vcStmtListGen_if_join
    (fun s' =>
      s'.regs = regs0 ∧ s'.stack = [] ∧ s'.os = os ∧
      ∃ (wb : BlockId) (wblk : Block) (alloc1 : BlockId → Prop),
        wb ≠ iw.stBid ∧ wb ≠ sb ∧ (copy.toNat = 0 ∨ wb ≠ eb) ∧
        ((iw.win? = some wb ∧ alloc1 = fun _ => False) ∨
         (iw.win? = none ∧ alloc1 = (fun x => x = wb) ∧ (m.blocks wb).isNone = true ∧
           (m0.blocks wb).isNone = true ∧ wb ≠ os0.errnoBlk ∧ wb ∉ iw.ownedList ∧
           wsize0 = 0 ∧ whave0 = 0 ∧ wnext0 = 0)) ∧
        s'.mem.blocks wb = some wblk ∧ wblk.kind = .heap ∧ wblk.perm = .rw ∧
        2 ^ wbits0 ≤ wblk.size ∧ 1 ≤ wblk.align ∧
        ((wsize0 = 0 ∧ whave0 = 0 ∧ wnext0 = 0) ∨
         (wsize0 = 2 ^ wbits0 ∧ whave0 ≤ wsize0 ∧ wnext0 < wsize0 ∧
           (whave0 < wsize0 → wnext0 = whave0) ∧
           ∀ j < whave0, ∃ u : UInt8, wblk.bytes j = .byte u)) ∧
        StructAt prog.tags s'.mem iw.stBid 0 inflateStateSchema true (mkValsSt1 (.ptr wb 0)) ∧
        LocalEffect m s'.mem os os [] (fun b => b ∈ iw.ownedList) alloc1 (fun _ => False) ∧
        (∀ stblk stblk', m.blocks iw.stBid = some stblk → s'.mem.blocks iw.stBid = some stblk' →
          BlockMetaEq stblk stblk' ∧ ∀ i, ¬ (72 ≤ i ∧ i < 84) → ¬ (88 ≤ i ∧ i < 96) → stblk'.bytes i = stblk.bytes i) ∧
        (∀ fld, fld ≠ "window" →
          readField? prog.tags s'.mem (.ptr iw.stBid 0) "inflate_state" fld =
            readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld)) ?_ ?_
  · -- Condition `state->window == Z_NULL`
    rw [vcExprR_binary_mk]; symheap_read
    cases hwin_opt : iw.win? with
    | none =>
      have hwin0_null : winVal0 = .null := by simp [winVal0, hwin_opt]
      rw [hwin0_null]; vc_steps
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      rw [hwin_opt] at hwin_match
      rcases hwin_match with ⟨_, hwz0, hwh0, hwn0⟩
      -- `state->window = (unsigned char FAR *)ZALLOC(strm, 1U << state->wbits, sizeof(unsigned char));`
      dsimp only [kJoinOf]
      vc_step; symheap_write
      -- RHS: `(unsigned char FAR *)(*((strm)->zalloc))((strm)->opaque, 1U << state->wbits, sizeof(unsigned char))`
      vc_step; rw [vcExprR_arrow_paren]
      refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
        (by zlib_schema_field_tac) (by decide) hs_za ?_
      dsimp only [CTy.decay, CTy.unqual]
      change match (updatewindowSpecs h userExt).toContracts "zcalloc" with | none => False | some spec => _
      rw [hctr_zca]; dsimp only [CallSpec.toCallContract]
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      unfold vcCallArgs; rw [vcExprR_arrow_paren]
      refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
        (by zlib_schema_field_tac) (by decide) hs_op ?_
      have hwbits_bv_nat : (BitVec.ofNat IntKind.u32.bits wbits0).toNat = wbits0 := by
        simp [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwbits_lt32]
      have hsz_u8 : sizeofTy prog.tags (.int .u8) = 1 := by rw [sizeofTy_int]; decide
      unfold vcCallArgs; vc_step; symheap_read; vc_steps
      refine ⟨⟨by rw [hwbits_bv_nat]; omega, by rw [hwbits_bv_nat]; omega⟩, ?_⟩
      vc_steps
      simp only [hwbits_bv_nat, Int.toNat_natCast, hsz_u8]
      have hco_zca : Sem.coerceCallArgs m fzca.paramTys fzca.variadic
          [(op0, .ptr .void),
           (.int .u32 (BitVec.ofInt IntKind.u32.bits 1 <<< wbits0), .int .u32),
           (.int .u64 (BitVec.ofNat IntKind.u64.bits 1), .int .u64)] =
          some [op0, .int .u32 (BitVec.ofInt IntKind.u32.bits 1 <<< wbits0), .int .u32 1] := by
        have hp_zca : fzca.paramTys = [.typedef "voidpf" (.ptr .void), .int .u32, .int .u32] := rfl
        have hv_zca : fzca.variadic = false := rfl
        rw [hp_zca, hv_zca]
        rcases hop_ok with rfl | ⟨ob, ooff, rfl⟩ <;>
          simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
            IntKind.signed, IntKind.bits, BitVec.ofInt_natCast, BitVec.ofNat_toNat]
      rw [hco_zca]; dsimp only
      refine ⟨⟨op0, _, 1, rfl, hop_ok⟩, ?_⟩
      intro rv_za m_za os_za hpo_za
      rcases hpo_za with ⟨hos_za, hza_post⟩
      subst os_za
      rcases hza_post with ⟨rfl, hro_za, hblks_za⟩ |
        ⟨wb, wblk, rfl, hwb_none, hwb_ge, hnext_za, hwb_some, hwk, hwp, hwsz, hwal, _, _, _, hoth_za⟩
      · -- OOM: `state->window = Z_NULL; if (state->window == Z_NULL) return 1;`
        have sh_za := sh0.step_roExt hro_za
        have hbu_za : BytesOutside m m_za iw.stBid 0 inflateStateSchema [] :=
          BytesOutside.step_other (BytesOutside.init m iw.stBid 0 inflateStateSchema)
            (hro_za.2.1 iw.stBid sh0.sAt.lt_nextBlock)
        vc_step
        symheap_write_bu1v sh_za , hbu_za , "window" , ⟨"window", 88, .ptr (.int .u8), 8, 8⟩ , .null
        vc_steps; symheap_read; vc_steps
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        vc_steps
        -- Build `FrozenUpdatewindowPost` for `r = 1`
        have heff_oom : LocalEffect m m_cur os os [] (fun b => b ∈ iw.ownedList) (fun _ => False) (fun _ => False) := by
          refine le_to_mb (fun b hb => ?_) (fun _ h => False.elim h) (fun _ h => h) sh_za.eff
          rcases hb with ⟨r, hr, hrb⟩
          simp at hr; subst hr; subst hrb; simp [InflateWitness.ownedList]
        have hsb_some : (m.blocks sb).isSome = true := by
          cases hsb_b : m.blocks sb with
          | some _ => rfl
          | none =>
            exfalso; unfold readField? Sem.readVal Mem.readBytes at hs_st
            cases hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "state" with
            | none => simp [hfl] at hs_st
            | some fl =>
              simp only [hfl, bind, Option.bind] at hs_st
              cases hu : fl.2.unqual <;> simp [hu, hsb_b, CTy.intKind?, CTy.unqual] at hs_st
              exact hne_sb_st hs_st.1
        have hsb_eq := heff_oom.2.2.1 sb hsb_some (touchesBlock_nil sb) hsb_not_own id
        have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m_cur.blocks b = m.blocks b := by
          intro b blk hbm hgl _
          have hnot_iw : b ∉ iw.ownedList := fun hm => by
            obtain ⟨_, hhb, hhk, _⟩ := hiw.owned_heap b hm
            rw [hbm] at hhb; cases hhb; rw [hgl] at hhk; cases hhk
          exact heff_oom.2.2.1 b (by simp [hbm]) (touchesBlock_nil b) hnot_iw id
        have hoth_st : ∀ fld, fld ≠ "window" →
            readField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" fld =
              readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld :=
          fun fld hne => sh_za.readField?_unchanged hcomp_i rfl (by simpa using hne)
        have hbytes_hi : ∀ stblk stblk', m.blocks iw.stBid = some stblk → m_cur.blocks iw.stBid = some stblk' →
            BlockMetaEq stblk stblk' ∧ ∀ i, ¬ (72 ≤ i ∧ i < 84) → ¬ (88 ≤ i ∧ i < 96) → stblk'.bytes i = stblk.bytes i := by
          intro stblk stblk' h1 h2
          obtain ⟨sb', hsb', hmeta, _⟩ := sh_za.eff.2.2.2.1 iw.stBid stblk h1 (Or.inl ⟨_, .head _, rfl⟩) id
          rw [h2] at hsb'; cases hsb'
          refine ⟨hmeta, fun i hlo hhi => ?_⟩
          exact hbu_za h1 h2 i (by
            rintro ⟨f, hf_w, hf_m, hflo, hfhi⟩
            simp only [List.mem_singleton] at hf_w
            have hfeq := hok_i.field?_of_mem hf_m; rw [hf_w] at hfeq
            have hfd : inflateStateSchema.field? "window" = some ⟨"window", 88, .ptr (.int .u8), 8, 8⟩ := by zlib_schema_field_tac
            rw [hfd] at hfeq; injection hfeq with hfq; subst hfq
            simp at hflo hfhi; omega)
        obtain ⟨stblk0, hstb0, _⟩ := hiw.1
        obtain ⟨stblk', hstb', _, _⟩ := heff_oom.2.2.2.1 iw.stBid stblk0 hstb0 (Or.inr (by simp [InflateWitness.ownedList])) id
        rcases hiw.2.2.2.2.2.2.2.1 with ⟨mode0, hm0_f, hm0_lo, hm0_hi⟩
        rcases hiw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
          ⟨reqbits0, _, _, _, _, wrap0, reqwrap0, mode0', hreqb0, _, _, _, _, hwrap0, hreqw0, hmode0',
           hreqb_ok, _, hreqw_imp, hwrap_imp, hmode_imp, _⟩
        rcases hiw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
          ⟨hold0, bits0, _, _, _, _, _, _, _, _, _, _, _, _, hhold0, hbits0, hbits_le0, _⟩
        have hun : ∀ fld, fld ≠ "window" →
            readNatField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" fld =
              readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld := by
          intro fld hn; unfold readNatField?; rw [hoth_st fld hn]
        have hui : ∀ fld, fld ≠ "window" →
            readIntField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" fld =
              readIntField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld := by
          intro fld hn; unfold readIntField?; rw [hoth_st fld hn]
        have hiw_oom : InflateStateInv prog.tags gEnv m_cur (.ptr sb soff) iw :=
          InflateStateInv.preserve_low_state_only hiw rfl hiw.2.1 hsb_eq hroG (uw_hi_of_lo hbytes_hi) ⟨stblk', hstb'⟩
            ⟨mode0, (hun "mode" (by decide)).trans hm0_f, hm0_lo, hm0_hi.1, fun _ => hun "mode" (by decide)⟩
            (fun fld hm => hoth_st fld (by intro h; subst h; simp at hm))
            (by simpa [hoth_st "head" (by decide)] using hiw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (by simpa [hui "havedict" (by decide)] using hiw.2.2.2.2.2.2.2.2.2.2.2.1)
            ⟨hold0, bits0, (hun "hold" (by decide)).trans hhold0, (hun "bits" (by decide)).trans hbits0, hbits_le0⟩
            ⟨reqbits0, wbits0, wsize0, whave0, wnext0, wrap0, reqwrap0, mode0',
              (hun "reqbits" (by decide)).trans hreqb0, (hun "wbits" (by decide)).trans hwbits_f0,
              (hun "wsize" (by decide)).trans hwsize0_f, (hun "whave" (by decide)).trans hwhave0_f,
              (hun "wnext" (by decide)).trans hwnext0_f,
              (hui "wrap" (by decide)).trans hwrap0, (hui "reqwrap" (by decide)).trans hreqw0,
              (hun "mode" (by decide)).trans hmode0',
              hreqb_ok, hwbits_ok, hreqw_imp, (fun _ => hwbits_ge8), (fun _ => hwbits_ge8), by
                rw [hwin_opt]; exact ⟨sh_za.sAt.readField?_eq (fld := "window") (v := .null), hwz0, hwh0, hwn0⟩⟩
        have hlib_oom : LibGlobalsOk prog gEnv m0 os0 m_cur os :=
          LibGlobalsOk.of_localEffect_heaps hlib heff_oom (fun b hb => hfresh b hb) (fun _ hr => by cases hr)
        have hsp_oom : StackPostPreserved m m_cur (fun _ => False) := by
          refine ⟨heff_oom.1, fun b blk hbm hk => ?_⟩
          have hnot_iw : b ∉ iw.ownedList := fun hm => by
            obtain ⟨_, hhb, hhk, _⟩ := hiw.owned_heap b hm
            rw [hbm] at hhb; cases hhb; rw [hk] at hhk; cases hhk
          have heq := heff_oom.2.2.1 b (by simp [hbm]) (touchesBlock_nil b) hnot_iw id
          exact ⟨fun _ => heq.trans hbm, blk, heq.trans hbm, hk⟩
        exact ⟨⟨rfl, hlib_oom, .ptr sb soff, sb, soff, .ptr eb eoff, copy, iw, 1,
          rfl, rfl, hiw, rfl, hsp_oom, Or.inr ⟨by decide, hiw_oom,
            LocalEffect.to_framePreserved heff_oom (fun b _ hna => ⟨touchesBlock_nil b, hna, id⟩) (fun _ _ _ h => False.elim h),
            LocalEffect.to_noHeapLeak heff_oom (fun _ h => False.elim h)⟩⟩,
          sb, soff, iw, (fun b => iw.win? = some b), (fun _ => False), rfl, hiw, uw_le_refine heff_oom hbytes_hi,
          fun _ hb => hb, fun _ h => False.elim h⟩
      · -- Allocated `wb`!
        have hwb_ne_st : wb ≠ iw.stBid := fun heq => by
          obtain ⟨_, hstb0, _⟩ := hiw.1; subst heq; rw [hwb_none] at hstb0; cases hstb0
        have hwb_ne_sb : wb ≠ sb := fun heq => by
          subst heq
          cases hsb_b : m.blocks wb with
          | some _ => rw [hwb_none] at hsb_b; cases hsb_b
          | none =>
            unfold readField? Sem.readVal Mem.readBytes at hs_st
            cases hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "state" with
            | none => simp [hfl] at hs_st
            | some fl =>
              simp only [hfl, bind, Option.bind] at hs_st
              cases hu : fl.2.unqual <;> simp [hu, hsb_b, CTy.intKind?, CTy.unqual] at hs_st
              exact hwb_ne_st hs_st.1
        have hwb_ne_eb : copy.toNat = 0 ∨ wb ≠ eb := Or.inr (fun heq => by subst heq; rw [hwb_none] at heb0; cases heb0)
        have hwb_not_own : wb ∉ iw.ownedList := fun hm => by
          obtain ⟨_, hhb, _⟩ := hiw.owned_heap wb hm; rw [hwb_none] at hhb; cases hhb
        obtain ⟨hwb_m0_none, hwb_ne_err⟩ := m0_fresh_of_m_none hlib hwb_none
        have hwsz_eq : wblk.size = 2 ^ wbits0 :=
          hwsz.trans (by
            change ((1 : BitVec 32) <<< wbits0).toNat * (1 : BitVec 32).toNat % 2 ^ 32 = 2 ^ wbits0
            rw [BitVec.toNat_shiftLeft, show (1 : BitVec 32).toNat = 1 from rfl, Nat.shiftLeft_eq,
                Nat.one_mul, Nat.mul_one, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])
        have heff_za : LocalEffect m m_za os os [] (fun b => b ∈ iw.ownedList) (fun x => x = wb) (fun _ => False) := by
          have := (LocalEffect.refl m os).step_alloc_heap hwb_none hwb_ge hnext_za hwb_some hwk hwp hoth_za
          exact le_to_mb (fun _ ⟨_, hm, _⟩ => by cases hm) (fun _ h => False.elim h)
            (fun x hx => by rcases hx with h | rfl; exact False.elim h; rfl) this
        have hs_za : StructAt prog.tags m_za iw.stBid 0 inflateStateSchema true (mkValsSt1 winVal0) :=
          sh0.sAt.congr_blocks (hoth_za iw.stBid hwb_ne_st.symm)
        have sh1 := SymHeap1.init (os := os) hs_za
        have hbu1 : BytesOutside m_za m_za iw.stBid 0 inflateStateSchema [] :=
          fun h1 h2 _ _ => by rw [h1] at h2; cases h2; rfl
        vc_step
        symheap_write_bu1v sh1 , hbu1 , "window" , ⟨"window", 88, .ptr (.int .u8), 8, 8⟩ , (.ptr wb 0)
        vc_steps; symheap_read; vc_steps
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
        try dsimp only [SymState.exitBlock]
        obtain ⟨stblk_za, hb0_za, _⟩ := hiw.1
        have hst_za : m_za.blocks iw.stBid = some stblk_za := (hoth_za iw.stBid hwb_ne_st.symm).trans hb0_za
        have hwb_still : m_cur.blocks wb = some wblk :=
          (sh1.eff.2.2.1 wb (by simp [hwb_some])
            (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hwb_ne_st hrb.symm) id id).trans hwb_some
        have heff1 := heff_za.trans_symHeap1_st sh1.eff (fun b hb => by subst hb; simp [hwb_none])
        refine ⟨rfl, wb, wblk, (fun x => x = wb), hwb_ne_st, hwb_ne_sb, hwb_ne_eb,
          Or.inr ⟨rfl, by simp [hwb_none], hwb_m0_none, hwb_ne_err, hwb_not_own, hwz0, hwh0, hwn0⟩,
          hwb_still, hwk, hwp, by omega, by omega, Or.inl ⟨hwz0, hwh0, hwn0⟩,
          (sh1.sAt.congr_vals (by
            intro f v _ hv; simp only [mkValsSt1, FieldVals.set] at hv ⊢
            by_cases h1 : f.name = "window"
            · simp [h1] at hv ⊢; exact hv
            · simp [h1] at hv ⊢; exact hv)), heff1, ?_, ?_⟩
        · intro stblk stblk' h1 h2
          have h1_za : m_za.blocks iw.stBid = some stblk := (hoth_za iw.stBid hwb_ne_st.symm).trans h1
          obtain ⟨sb', hsb', hmeta, _⟩ := sh1.eff.2.2.2.1 iw.stBid stblk h1_za (Or.inl ⟨_, .head _, rfl⟩) id
          rw [h2] at hsb'; cases hsb'
          refine ⟨hmeta, fun i hlo hhi => hbu1 h1_za h2 i ?_⟩
          rintro ⟨f, hf_w, hf_m, hflo, hfhi⟩
          simp only [List.mem_singleton] at hf_w
          have hfeq := hok_i.field?_of_mem hf_m; rw [hf_w] at hfeq
          have hfd : inflateStateSchema.field? "window" = some ⟨"window", 88, .ptr (.int .u8), 8, 8⟩ := by zlib_schema_field_tac
          rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; simp at hflo hfhi; omega
        · intro fld hne
          exact (sh1.readField?_unchanged hcomp_i rfl (by simpa using hne)).trans
            (readField?_congr_block prog.tags (hoth_za iw.stBid hwb_ne_st.symm))
    | some wb =>
      have hwin0_ptr : winVal0 = .ptr wb 0 := by simp [winVal0, hwin_opt]
      rw [hwin0_ptr]; vc_steps
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      rw [hwin_opt] at hwin_match
      rcases hwin_match with ⟨_, _, _, wblk, hwb_some, hwk, hwp, hwsz, hwal, hwin_state⟩
      have hwb_ne_st : wb ≠ iw.stBid := hiw.2.1 wb hwin_opt
      have hwb_ne_sb : wb ≠ sb := fun heq => hsb_not_own (heq ▸ by simp [InflateWitness.ownedList, hwin_opt])
      have hwb_ne_eb : copy.toNat = 0 ∨ wb ≠ eb :=
        heb_not_own.imp id (fun hnot heq => hnot (heq ▸ by simp [InflateWitness.ownedList, hwin_opt]))
      exact ⟨rfl, wb, wblk, (fun _ => False), hwb_ne_st, hwb_ne_sb, hwb_ne_eb,
        Or.inl ⟨rfl, rfl⟩, hwb_some, hwk, hwp, hwsz, hwal, hwin_state,
        by simpa [mkValsSt1, hwin0_ptr] using sh0.sAt,
        le_to_mb (fun _ ⟨_, hm, _⟩ => by cases hm) (fun _ h => False.elim h) (fun _ h => h) (LocalEffect.refl m os),
        fun stblk stblk' h1 h2 => by rw [h1] at h2; cases h2; exact ⟨BlockMetaEq.refl stblk, fun _ _ _ => rfl⟩⟩
  · -- Continuation after `if (state->window == Z_NULL)`!
    rintro ⟨regs1, stk1, m1, os1⟩ ⟨hregs1, hstk1, hos1, wb, wblk1, alloc1,
      hwb_ne_st, hwb_ne_sb, hwb_ne_eb, hwin_rel, hwb1, hwk1, hwp1, hwsz1, hwal1, hwin_st1,
      hs1, heff1, hbytes1, hoth1⟩
    dsimp only at hregs1 hstk1 hos1 hs1 heff1 hbytes1 hoth1 hwb1
    rw [hregs1, hstk1, hos1]; dsimp only [regs0]
    have hwin_rel_ok : (iw.win? = some wb ∧ alloc1 = fun _ => False) ∨
        (iw.win? = none ∧ alloc1 = (fun x => x = wb) ∧ (m.blocks wb).isNone = true ∧
          (m0.blocks wb).isNone = true ∧ wb ≠ os0.errnoBlk ∧ wb ∉ iw.ownedList) :=
      hwin_rel.imp id fun ⟨h1, h2, h3, h4, h5, h6, _⟩ => ⟨h1, h2, h3, h4, h5, h6⟩
    -- 3. Stage 2: `if (state->wsize == 0) { state->wsize = 1U << state->wbits; state->wnext = 0; state->whave = 0; }`
    let wsize2 : Nat := 2 ^ wbits0
    let whave2 : Nat := if wsize0 = 0 then 0 else whave0
    let wnext2 : Nat := if wsize0 = 0 then 0 else wnext0
    let mkValsSt2 : Nat → Nat → FieldVals := fun wh wn =>
      ((((FieldVals.empty.set "wbits" (.int .u32 (BitVec.ofNat IntKind.u32.bits wbits0))).set
        "wsize" (.int .u32 (BitVec.ofNat IntKind.u32.bits wsize2))).set
        "whave" (.int .u32 (BitVec.ofNat IntKind.u32.bits wh))).set
        "wnext" (.int .u32 (BitVec.ofNat IntKind.u32.bits wn))).set "window" (.ptr wb 0)
    have hst2_ok : whave2 ≤ wsize2 ∧ wnext2 < wsize2 ∧ (whave2 < wsize2 → wnext2 = whave2) ∧
        ∀ j < whave2, ∃ u : UInt8, wblk1.bytes j = .byte u := by
      by_cases hz : wsize0 = 0
      · simp only [whave2, wnext2, wsize2, hz, ↓reduceIte]
        exact ⟨Nat.zero_le _, by omega, fun _ => trivial, fun _ hj => by omega⟩
      · simp only [whave2, wnext2, wsize2, hz, ↓reduceIte]
        rcases hwin_st1 with ⟨hbad, _⟩ | ⟨hwsz_eq, h1, h2, h3, h4⟩
        · exact False.elim (hz hbad)
        · subst hwsz_eq; exact ⟨h1, h2, h3, h4⟩
    refine vcStmtListGen_if_join
      (fun s' =>
        s'.regs = regs0 ∧ s'.stack = [] ∧ s'.os = os ∧
        s'.mem.blocks wb = some wblk1 ∧
        StructAt prog.tags s'.mem iw.stBid 0 inflateStateSchema true (mkValsSt2 whave2 wnext2) ∧
        LocalEffect m s'.mem os os [] (fun b => b ∈ iw.ownedList) alloc1 (fun _ => False) ∧
        (∀ stblk stblk', m.blocks iw.stBid = some stblk → s'.mem.blocks iw.stBid = some stblk' →
          BlockMetaEq stblk stblk' ∧ ∀ i, ¬ (72 ≤ i ∧ i < 84) → ¬ (88 ≤ i ∧ i < 96) → stblk'.bytes i = stblk.bytes i) ∧
        (∀ fld, fld ∉ (["window", "wsize", "whave", "wnext"] : List String) →
          readField? prog.tags s'.mem (.ptr iw.stBid 0) "inflate_state" fld =
            readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld)) ?_ ?_
    · -- Condition `state->wsize == 0`
      dsimp only [mkValsSt1] at hs1
      have sh1 := SymHeap1.init (os := os) hs1
      have hbu1 : BytesOutside m1 m1 iw.stBid 0 inflateStateSchema [] :=
        fun h1 h2 _ _ => by rw [h1] at h2; cases h2; rfl
      rw [vcExprR_binary_mk]; symheap_read; vc_steps
      by_cases hz : wsize0 = 0
      · rw [decide_eq_true (by simp [IntKind.bits, BitVec.toNat_ofNat, hz])]
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        dsimp only [kJoinOf]
        vc_step; sh_write1 sh1; rw [vcExprR_binary_mk, vcExprR_lit_mk]; sh_read1 sh1; vc_steps
        have hwbits0_bv_nat : (BitVec.ofNat IntKind.u32.bits wbits0).toNat = wbits0 := by
          simp [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwbits_lt32]
        have hshl_eq : (1 : BitVec IntKind.u32.bits) <<< wbits0 = BitVec.ofNat IntKind.u32.bits wsize2 := by
          have hc : wbits0 = 8 ∨ wbits0 = 9 ∨ wbits0 = 10 ∨ wbits0 = 11 ∨
              wbits0 = 12 ∨ wbits0 = 13 ∨ wbits0 = 14 ∨ wbits0 = 15 := by omega
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [hwbits0_bv_nat]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        simp only [Int.toNat_natCast]
        rw [show BitVec.ofInt IntKind.u32.bits 1 = (1 : BitVec IntKind.u32.bits) from rfl, hshl_eq]
        symheap_write_bu1' sh1 , hbu1 , "wsize" , ⟨"wsize", 72, .int .u32, 4, 4⟩
        vc_step; sh_write1 sh1; vc_step
        symheap_write_bu1' sh1 , hbu1 , "wnext" , ⟨"wnext", 80, .int .u32, 4, 4⟩
        vc_step; sh_write1 sh1; vc_step
        symheap_write_bu1' sh1 , hbu1 , "whave" , ⟨"whave", 76, .int .u32, 4, 4⟩
        dsimp only [SymState.exitBlock, List.length_nil, Nat.sub_zero, List.take_zero, List.map]
        rw [freeStack_nil]
        have hwb2 : m_cur.blocks wb = some wblk1 :=
          (sh1.eff.2.2.1 wb (by simp [hwb1])
            (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hwb_ne_st hrb.symm) id id).trans hwb1
        have heff2 := heff1.trans_symHeap1_st sh1.eff (fun b hb => by
          rcases hwin_rel_ok with ⟨_, hf⟩ | ⟨_, ha, hn0, _⟩
          · rw [hf] at hb; exact False.elim hb
          · rw [ha] at hb; subst hb; exact hn0)
        have hs2' : StructAt prog.tags m_cur iw.stBid 0 inflateStateSchema true (mkValsSt2 whave2 wnext2) :=
          sh1.sAt.congr_vals (by
            intro f v _ hv
            simp only [mkValsSt2, whave2, wnext2, hz, ↓reduceIte, FieldVals.set] at hv ⊢
            by_cases h1 : f.name = "window"
            · simp [h1] at hv ⊢; exact hv
            · by_cases h2 : f.name = "wnext"
              · simp [h2] at hv ⊢; exact hv
              · by_cases h3 : f.name = "whave"
                · simp [h3] at hv ⊢; exact hv
                · by_cases h4 : f.name = "wsize"
                  · simp [h4] at hv ⊢
                    have hw_eq : BitVec.ofInt IntKind.u32.bits ((wsize2 : Int) % 2 ^ IntKind.u32.bits) =
                        BitVec.ofNat IntKind.u32.bits wsize2 := by
                      dsimp only [IntKind.bits, wsize2]
                      rw [Int.emod_eq_of_lt (by omega) (by omega), BitVec.ofInt_natCast]
                    rwa [hw_eq]
                  · by_cases h5 : f.name = "wbits"
                    · simp [h5] at hv ⊢; exact hv
                    · simp [h1, h2, h3, h4, h5, FieldVals.empty] at hv)
        refine ⟨rfl, rfl, rfl, hwb2, hs2', heff2, ?_, ?_⟩
        · intro stblk stblk' h1 h2
          obtain ⟨st1, hst1, _, _⟩ := heff1.2.2.2.1 iw.stBid stblk h1 (Or.inr (by simp [InflateWitness.ownedList])) id
          obtain ⟨hmeta1, hhi1⟩ := hbytes1 stblk st1 h1 hst1
          obtain ⟨st2', hst2', hmeta2, _⟩ := sh1.eff.2.2.2.1 iw.stBid st1 hst1 (Or.inl ⟨_, .head _, rfl⟩) id
          rw [h2] at hst2'; cases hst2'
          refine ⟨hmeta1.trans hmeta2, fun i hlo hhi => (hbu1 hst1 h2 i ?_).trans (hhi1 i hlo hhi)⟩
          rintro ⟨f, hf_w, hf_m, hflo, hfhi⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_w
          have hfeq := hok_i.field?_of_mem hf_m
          rcases hf_w with hfn | hfn | hfn <;> rw [hfn] at hfeq
          · have hfd : inflateStateSchema.field? "whave" = some ⟨"whave", 76, .int .u32, 4, 4⟩ := by zlib_schema_field_tac
            rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; simp at hflo hfhi; omega
          · have hfd : inflateStateSchema.field? "wnext" = some ⟨"wnext", 80, .int .u32, 4, 4⟩ := by zlib_schema_field_tac
            rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; simp at hflo hfhi; omega
          · have hfd : inflateStateSchema.field? "wsize" = some ⟨"wsize", 72, .int .u32, 4, 4⟩ := by zlib_schema_field_tac
            rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; simp at hflo hfhi; omega
        · intro fld hnin
          have hnin2 : fld ∉ (["whave", "wnext", "wsize"] : List String) := by
            intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl <;> exact hnin (by simp)
          have hne_w : fld ≠ "window" := fun heq => hnin (by simp [heq])
          exact (sh1.readField?_unchanged hcomp_i rfl hnin2).trans (hoth1 fld hne_w)
      · rw [decide_eq_false (by simp [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwsize0_lt, hz])]
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
        rcases hwin_st1 with ⟨hbad, _⟩ | ⟨hwsz_eq, _⟩
        · exact False.elim (hz hbad)
        · dsimp only [regs0]
          try simp only [eq_self, true_and]
          refine ⟨hwb1, by simpa [mkValsSt1, mkValsSt2, whave2, wnext2, wsize2, hz, hwsz_eq] using hs1,
            heff1, hbytes1, fun fld hnin => hoth1 fld (fun heq => hnin (by simp [heq]))⟩
    · -- Continuation after `if (state->wsize == 0)` — `wsize2 = 2 ^ wbits0`!
      rintro ⟨regs2, stk2, m2, os2⟩ ⟨hregs2, hstk2, hos2, hwb2, hs2, heff2, hbytes2, hoth2⟩
      dsimp only [mkValsSt2] at hregs2 hstk2 hos2 hs2 heff2 hbytes2 hoth2 hwb2
      rw [hregs2, hstk2, hos2]; dsimp only [regs0]
      have hro_end2 : ROByteBuf m2 eb eoff_beg.toInt.toNat (eoff_beg.toInt.toNat + copy.toNat) := by
        rcases heb_not_own with hcp0 | hnot_own
        · by_cases hmem : eb ∈ iw.ownedList
          · obtain ⟨eblk2, heb2, hmeta_e, _⟩ := heff2.2.2.2.1 eb eblk0 heb0 (Or.inr hmem) id
            exact ⟨eblk2, heb2, Nat.le_add_right _ _, hmeta_e.1 ▸ (inBounds_iff.mp hein0).2,
              fun i hlo hhi => by omega⟩
          · exact hro_end.blocks_eq (heff2.2.2.1 eb (by simp [heb0]) (touchesBlock_nil eb) hmem id)
        · exact hro_end.blocks_eq (heff2.2.2.1 eb (by simp [heb0]) (touchesBlock_nil eb) hnot_own id)
      exact updatewindow_stage3 h userExt hlib hiw hsb_not_own hfresh hwbits_f0 hwbits_ge8 hwbits_hi
        hcopy_le_eoff h0_ebeg heoff_lt hbeg_toInt hwb_ne_st hwb_ne_sb hwb_ne_eb hwin_rel_ok
        hwb2 hwk1 hwp1 hwsz1 hwal1 hst2_ok hs2 heff2 hbytes2 hoth2 hro_end2 rfl

/-- Frozen internal spec for `updatewindow` matching `FrozenInflateInternalSpecs.updatewindow`! -/
noncomputable def updatewindow_frozenSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_updatewindow
      (UpdatewindowPre prog gEnv m0 os0) (FrozenUpdatewindowPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (updatewindowSpecs h userExt)
    inflateTU_fn_updatewindow updatewindowAnn
    (UpdatewindowPre prog gEnv m0 os0) (FrozenUpdatewindowPost prog gEnv m0 os0)
    h.prog_fns_updatewindow updatewindowAnn_erase
    (fun p hp => by simp [inflateTU_fn_updatewindow] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, _, sb0, so0, _, _, iw0, rfl, rfl, hiw0, _⟩
        ⟨_, sb1, so1, iw1, mb, alloced, hhd1, hiw1_m, heff, hmb, _⟩
      simp only [List.head?, Option.some.injEq] at hhd1; injection hhd1 with h1 h2; subst h1 h2
      have hsb_some : (m_clean.blocks sb0).isSome = true := by
        have hst_f := hiw0.2.2.1
        cases hsb_b : m_clean.blocks sb0 with
        | some _ => rfl
        | none =>
          exfalso; unfold readField? Sem.readVal Mem.readBytes at hst_f
          cases hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "state" with
          | none => simp [hfl] at hst_f
          | some fl =>
            simp only [hfl, bind, Option.bind] at hst_f
            cases hu : fl.2.unqual <;> simp [hu, hsb_b, CTy.intKind?, CTy.unqual] at hst_f
            obtain ⟨_, hstb, _⟩ := hiw0.1; rw [hst_f.1] at hsb_b; rw [hsb_b] at hstb; cases hstb
      have hiw_eq : iw1 = iw0 := hiw1_m.toPreReset.unique (hslot.inflateStateInv hsb_some hiw0).toPreReset
      subst iw1
      refine ⟨[(iw0.stBid, 72, 84), (iw0.stBid, 88, 96)], mb, alloced, (fun _ => False), heff, fun x hx =>
        ⟨fun ht => hslot.not_mem_of_some (hiw0.owned_heap x (uw_touch_owned ht)).choose_spec.1 hx,
          fun hmb_x => ?_⟩⟩
      exact hslot.not_mem_of_some (hiw0.owned_heap x (win_owned (hmb x hmb_x))).choose_spec.1 hx)
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks
        ⟨⟨hos, hlib, sp, sb, so, ep, cp, iw, r, hargs, hsp, hiw, hret, hst_sp, hdisj⟩,
         sb1, so1, iw1, mb, alloced, hhd, hiw1, heff, hmb, hall⟩
      subst hsp
      refine ⟨⟨hos, LibGlobalsOk.congr_blocks hblks hlib, .ptr sb so, sb, so, ep, cp, iw, r,
        hargs, rfl, hiw, hret, StackPostPreserved.congr_blocks_right hle hblks hst_sp, hdisj.imp
          (fun ⟨hr0, iw', hsteq, hwr, hiw', hfp, hnhl⟩ =>
            ⟨hr0, iw', hsteq, hwr, InflateStateInv.congr_all_blocks hblks hiw',
              FramePreserved.congr_blocks_right hblks hfp, NoHeapLeak.congr_blocks_right hblks hnhl⟩)
          (fun ⟨hr1, hiw', hfp, hnhl⟩ =>
            ⟨hr1, InflateStateInv.congr_all_blocks hblks hiw',
              FramePreserved.congr_blocks_right hblks hfp, NoHeapLeak.congr_blocks_right hblks hnhl⟩)⟩,
        sb1, so1, iw1, mb, alloced, hhd, hiw1, heff.post_ext hle hblks, hmb,
        fun b hb => by
          obtain ⟨h1, h2, h3, h4, h5, iw', hiw', hws⟩ := hall b hb
          exact ⟨h1, h2, h3, h4, h5, iw', InflateStateInv.congr_all_blocks hblks hiw', hws⟩⟩)
    (by
      rintro m_clean m os args bs hslot
        ⟨hlib, sp, sb, so, ep, cp, iw, rfl, rfl, hiw, ⟨wb0, hwb0, hge8⟩, hnot_sb, hfr,
         eb, eo, rfl, hle_cp, hread, hnot_eb, hdisj_eb⟩
      have hsb_some : (m_clean.blocks sb).isSome = true := by
        have hst_f := hiw.2.2.1
        cases hsb_b : m_clean.blocks sb with
        | some _ => rfl
        | none =>
          exfalso; unfold readField? Sem.readVal Mem.readBytes at hst_f
          cases hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "state" with
          | none => simp [hfl] at hst_f
          | some fl =>
            simp only [hfl, bind, Option.bind] at hst_f
            cases hu : fl.2.unqual <;> simp [hu, hsb_b, CTy.intKind?, CTy.unqual] at hst_f
            exact hnot_sb (hst_f.1 ▸ by simp [InflateWitness.ownedList])
      obtain ⟨_, hstb0, _⟩ := hiw.1
      exact ⟨hslot.libGlobalsOk hlib, .ptr sb so, sb, so, .ptr eb eo, cp, iw, rfl, rfl,
        hslot.inflateStateInv hsb_some hiw,
        ⟨wb0, (readNatField?_congr_block prog.tags (hslot.agree iw.stBid (hslot.not_mem_of_some hstb0))).trans hwb0, hge8⟩,
        hnot_sb, hfr, eb, eo, rfl, hle_cp, hslot.readable hread, hnot_eb, hdisj_eb⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot hstk
        ⟨hlib_c, _, sb0, so0, _, cp0, iw0, rfl, rfl, hiw0, _, hnot_sb, _, eb0, eo0, rfl, _⟩
        ⟨⟨rfl, hlib_a, sp1, sb1, so1, ep1, cp1, iw1, r, hargs1, hsp1, hiw1_m, hret, hst_sp, hdisj⟩,
         sb2, so2, iw2, mb, alloced, hhd2, hiw2_m, heff, hmb, hall⟩
      injection hargs1 with ha1 hrest; injection hrest with ha2 hrest2; injection hrest2 with ha3
      subst ha1 ha2; injection ha3 with _ hcp_eq; subst hcp_eq
      injection hsp1 with h1 h2; subst h1 h2
      simp only [List.head?, Option.some.injEq] at hhd2; injection hhd2 with h3 h4; subst h3 h4
      have hsb_some : (m_clean.blocks sb0).isSome = true := by
        have hst_f := hiw0.2.2.1
        cases hsb_b : m_clean.blocks sb0 with
        | some _ => rfl
        | none =>
          exfalso; unfold readField? Sem.readVal Mem.readBytes at hst_f
          cases hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "state" with
          | none => simp [hfl] at hst_f
          | some fl =>
            simp only [hfl, bind, Option.bind] at hst_f
            cases hu : fl.2.unqual <;> simp [hu, hsb_b, CTy.intKind?, CTy.unqual] at hst_f
            exact hnot_sb (hst_f.1 ▸ by simp [InflateWitness.ownedList])
      have hnot_sb_bs : sb0 ∉ bs := fun hm => by
        have hn := hslot.abs_clean sb0 hm; rw [hn] at hsb_some; cases hsb_some
      have hiw0_m := hslot.inflateStateInv hsb_some hiw0
      have hiw1_eq : iw1 = iw0 := hiw1_m.toPreReset.unique hiw0_m.toPreReset; subst iw1
      have hiw2_eq : iw2 = iw0 := hiw2_m.toPreReset.unique hiw0_m.toPreReset; subst iw2
      have heff_d := heff.post_drop hslot (fun _ _ h => False.elim h)
      have hst_sp_d : StackPostPreserved m_clean (dropBlks m_after bs) (fun _ => False) := by
        refine ⟨heff_d.1, fun b blk hbm hk => ?_⟩
        have hnot_iw : b ∉ iw0.ownedList := fun hm => by
          obtain ⟨_, hhb, hhk, _⟩ := hiw0.owned_heap b hm
          rw [hbm] at hhb; cases hhb; rw [hk] at hhk; cases hhk
        have heq := heff_d.2.2.1 b (by simp [hbm]) (fun ht => hnot_iw (uw_touch_owned ht))
          (fun hm => hnot_iw (win_owned (hmb b hm))) id
        exact ⟨fun _ => heq.trans hbm, blk, heq.trans hbm, hk⟩
      have hmc_none_of_m_none : ∀ b, (m.blocks b).isNone = true → (m_clean.blocks b).isNone = true := by
        intro b hnone
        by_cases hmem : b ∈ bs
        · rw [hslot.abs_clean b hmem]; rfl
        · rwa [← hslot.agree b hmem]
      refine ⟨⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, .ptr sb0 so0, sb0, so0, .ptr eb0 eo0, cp0, iw0, r,
        rfl, rfl, hiw0, hret, hst_sp_d, hdisj.imp
          (fun ⟨hr0, iw', hsteq, hwr, hiw'_a, _, hnhl⟩ =>
            ⟨hr0, iw', hsteq,
              hwr.imp id fun ⟨hwn, wb, hws, hmn, h1, h2, h3, h4⟩ =>
                ⟨hwn, wb, hws, hmc_none_of_m_none wb hmn, h1, h2, h3, h4⟩,
              hslot.drop_inflateStateInv hstk hnot_sb_bs hiw'_a,
              LocalEffect.to_framePreserved heff_d
                (fun b _ hna => ⟨fun ht => hna (by
                  rw [uw_touch_st ht]; simp [InflateWitness.ownedList, hsteq]), fun hmb_b => hna (by
                  have hm := win_owned (hmb b hmb_b)
                  simp only [InflateWitness.ownedList, List.mem_cons] at hm ⊢
                  rcases hm with rfl | hwm
                  · exact Or.inl hsteq.symm
                  · rcases hwr with hweq | ⟨hwn, _⟩
                    · exact Or.inr (by simpa [hweq] using hwm)
                    · simp [hwn] at hwm), id⟩)
                (fun b _ hna ha => hna (by
                  obtain ⟨_, _, _, _, _, iw_a, hiw_a, hws_a⟩ := hall b ha
                  have heq_a := hiw_a.toPreReset.unique hiw'_a.toPreReset
                  subst heq_a; simp [InflateWitness.ownedList, hws_a])),
              hslot.drop_noHeapLeak hnhl⟩)
          (fun ⟨hr1, hiw'_a, _, hnhl⟩ =>
            ⟨hr1, hslot.drop_inflateStateInv hstk hnot_sb_bs hiw'_a,
              LocalEffect.to_framePreserved heff_d
                (fun b _ hna => ⟨fun ht => hna (uw_touch_owned ht), fun hmb_b => hna (win_owned (hmb b hmb_b)), id⟩)
                (fun b _ hna ha => hna (by
                  obtain ⟨_, _, _, _, hnot_own, iw_a, hiw_a, hws_a⟩ := hall b ha
                  have heq_a := hiw_a.toPreReset.unique hiw'_a.toPreReset
                  subst heq_a; exact False.elim (hnot_own (by simp [InflateWitness.ownedList, hws_a])))),
              hslot.drop_noHeapLeak hnhl⟩)⟩,
        sb0, so0, iw0, mb, alloced, rfl, hiw0, heff_d, hmb, fun b ha => by
          obtain ⟨h1, h2, h3, h4, h5, iw_a, hiw_a, hws_a⟩ := hall b ha
          exact ⟨hmc_none_of_m_none b h1, h2, h3, h4, h5, iw_a, hslot.drop_inflateStateInv hstk hnot_sb_bs hiw_a, hws_a⟩⟩)
    (updatewindow_vcFn h userExt)


end Zlib.Proof.InflateDict
