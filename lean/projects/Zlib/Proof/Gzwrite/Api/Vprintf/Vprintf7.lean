import Zlib.Proof.Gzwrite.Api.Vprintf.Vprintf6
import Zlib.Proof.Gzwrite.Api.Putc7

/-! # `gzvprintf`, segment 8 (`Zlib.Proof.GzwriteApiVprintf7`)

`next[state->size - 1] = 0;` (`gzwa_vp_seg8`): the byte at `in + (o + a + size - 1)` lies in the `in` block
(`o + a ≤ size`, block size `≥ 2·size`) and after the pending input (`o + a ≤ o + a + size - 1`), so the write keeps
the coherent step (`gzwa_vp_byte_step`).  Continuation `GzwaVprintfTail9HypC` (the `vsnprintf` call on). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

/-- A write into the `in` buffer after the pending input keeps the coherent step. -/
theorem gzwa_vp_byte_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os1 : OSState} {gw gw1 : GzWitness} {ib : BlockId} {lo hi o a : Nat}
    (F : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m1 os1 gw1) (hinw : gw1.in? = some ib)
    (hmut : MemMutRange m1 m2 ib lo hi)
    (hni : readField? prog.tags m1 (.ptr gw1.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)))
    (hav : readNatField? prog.tags m1 (.ptr gw1.gzBid 136) "z_stream_s" "avail_in" = some a)
    (hlo : o + a ≤ lo) (ho : o < 2 ^ 63) :
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m2 os1 gw1 := by
  have S := gzww_in_bytes_step (gzw_frozenStep_refl (gzww_pre_of_post F.1)) hinw hmut
  have hinv1 := F.1.2.2.2.2.2.1
  have hmode1 := F.1.2.2.2.2.2.2.1
  have hnd := hinv1.1
  have hib_ne : gw1.gzBid ≠ ib := gzw_ne_in hnd hinw (by simp [GzWitness.ownedList])
  have hgz : m2.blocks gw1.gzBid = m1.blocks gw1.gzBid := hmut.2.1 _ hib_ne
  refine gzw_frozenStepPost_trans F (gzww_step_setInv S (gzww_setCI S.1.2.2.2.2.2.1 ?_))
  intro sz hsz hpos inBid inBlk hin hb
  rw [hinw] at hin; cases hin
  have hsz1 : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "size" = some sz := by
    rw [← readNatField?_congr_block prog.tags hgz]; exact hsz
  obtain ⟨ib', blk1, hin1, hb1, _, nI, aI, hni1, hav1, hcl⟩ := gzww_inClause_of_inv hinv1 hmode1 hsz1 hpos
  rw [hinw] at hin1; cases hin1
  rw [hni] at hni1; cases hni1
  rw [hav] at hav1; cases hav1
  obtain ⟨blk', hb', _, hbytes⟩ := hmut.2.2 blk1 hb1
  rw [hb] at hb'; cases hb'
  refine ⟨.ptr ib (Int64.ofNat o), a, by rw [readField?_congr_block prog.tags hgz]; exact hni,
    by rw [readNatField?_congr_block prog.tags hgz]; exact hav, ?_⟩
  rcases hcl with ⟨h0, hn⟩ | ⟨o', ho', hle, hby⟩
  · exact Or.inl ⟨h0, hn⟩
  · refine Or.inr ⟨o', ho', hle, fun j hj => ?_⟩
    have hoo : o' = o := by
      have hsz2 := block_size_lt_2_63 blk1
      simp only [Val.ptr.injEq, true_and] at ho'
      have e1 := int64_ofNat_toInt_of_lt (x := o) ho
      have e2 := int64_ofNat_toInt_of_lt (x := o') (by omega)
      have := congrArg Int64.toInt ho'
      rw [e1, e2] at this; omega
    subst hoo
    rw [hbytes (o' + j) (Or.inl (by omega))]; exact hby j hj

private theorem gzwa_vp_u32_sub_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : BitVec 32} {K : Val → CTy → Prop}
    (hk : K (.int .u32 (a - BitVec.ofInt 32 b.toInt)) (.int .u32)) :
    vcBinary cfg tags m .sub (.int .u32 a) (.int .u32) (.int .i32 b) (.int .i32) K := by
  have hua : IntKind.u32.usualArith IntKind.i32 = .u32 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and]
  exact (show BitVec.ofInt 32 (↑a.toNat) - BitVec.ofInt 32 b.toInt = a - BitVec.ofInt 32 b.toInt by simp) ▸ hk

private theorem gzwa_vp_evalPtrAdd1 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {wb : BlockId} {off : Int64}
    {wblk : Block} {idx : Int} {el : CTy} (hsz1 : sizeofTy tags el = 1) (hb : m.blocks wb = some wblk)
    (h0 : 0 ≤ off.toInt + idx) (h1 : off.toInt + idx ≤ wblk.size) :
    Sem.evalPtrAdd cfg tags m (.ptr wb off) el idx = some (.ptr wb (Int64.ofInt (off.toInt + idx))) := by
  unfold Sem.evalPtrAdd
  by_cases hz : (idx == 0 && cfg.allowAddZeroAny) = true
  · simp only [hz, ↓reduceIte]
    have hi : idx = 0 := by simp at hz; exact hz.1
    subst hi; simp only [Int.add_zero, Int64.ofInt_toInt]
  · simp only [Bool.not_eq_true] at hz
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    simp [hb, hsz1, bind, Option.bind, guard, h0, h1, Pure.pure]

theorem gzwa_vcAssignPlaceFinish_i8_lit {prog : Prog} {cfg : PointerConfig}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {b : BlockId} {off : Int64} {blk : Block} {v : BitVec 32}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hb : s.mem.blocks b = some blk) (hrw : blk.perm = .rw) (h0 : 0 ≤ off.toInt) (hsz : off.toInt.toNat + 1 ≤ blk.size)
    (hmh : ∀ p ∈ mh, p.1 ≠ b)
    (hk : ∀ m', Sem.writeVal s.mem b off (.int .i8) (Sem.ofIntCast .i8 (valIntNum .i32 v)) = some m' →
      K (Sem.ofIntCast .i8 (valIntNum .i32 v)) (.int .i8) { s with mem := m' } mv
        ((b, off, sizeofTy prog.tags (.int .i8)) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh b off (.int .i8) (.int .i32 v) (.int .i32) K := by
  have hin' : Mem.inBounds blk off IntKind.i8.bytes = true := by
    unfold Mem.inBounds
    simp only [IntKind.bytes, IntKind.bits, Nat.reduceDiv, decide_eq_true h0, Bool.true_and]
    exact decide_eq_true hsz
  have hal' : Mem.isAligned blk off IntKind.i8.align = true := by
    unfold Mem.isAligned; simp [IntKind.align, IntKind.bytes, IntKind.bits, h0, Nat.mod_one]
  obtain ⟨m', hm'⟩ := writeVal_int_some (ty := .int .i8)
    (v := Sem.ofIntCast .i8 (valIntNum .i32 v)) rfl rfl hb hrw hal' hin' rfl
  unfold vcAssignPlaceFinish
  refine ⟨⟨blk, hb⟩, fun p hp => Or.inl (hmh p hp), ?_⟩
  simp only [Sem.assignOpToBin?]
  refine Zlib.Proof.GzlibCore.vcCast_int rfl ?_
  refine ⟨⟨_, rfl⟩, ?_⟩
  rw [hm']
  exact hk m' hm'

/-- Named continuation: `gzvprintf` from `len = vsnprintf(next, state->size, format, va);` on. -/
def GzwaVprintfTail9HypC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (fmtPtr : Val) (k : ContPost) (m1 : Mem) (os1 : OSState)
    (gw1 : GzWitness) (ib : BlockId) (inBlk : Block) (sz o a : Nat),
    GzStateInv prog.tags gEnv m gw → SafeFmtString m fmtPtr →
    DisjointFrom fmtPtr (fun b => b ∈ gw.ownedList ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b) →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m1 os1 gw1 → gw1.in? = some ib →
    m1.blocks ib = some inBlk → 2 * sz ≤ inBlk.size →
    readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz → 0 < sz →
    readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) →
    readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a →
    readField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)) →
    o + a ≤ sz →
    readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzvprintf (GzwaVprintfPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, fmtPtr, .vaList true]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsN gw.gzBid fmtPtr (.ptr ib (Int64.ofNat (o + a))), stack := [], mem := m1, os := os1 }
      (gzwaVprintfTail.drop 9)

theorem gzwa_vp_seg8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    (H9 : GzwaVprintfTail9HypC prog gEnv m0 os0 contracts) :
    GzwaVprintfTail8HypC prog gEnv m0 os0 contracts := by
  intro m os gw fmtPtr k m1 os1 gw1 ib inBlk sz o a hinv hfmt hdj F1 hinw hb h2sz hsz hpos hin hav hni hoa hsk hk
  have hb1 : gw1.gzBid = gw.gzBid := F1.1.2.2.2.1
  have hinv1 := F1.1.2.2.2.2.2.1
  have hgzb := hinv1.2.1
  obtain ⟨_, _, ⟨_, _, _, hpath_f⟩, _⟩ := id hinv1
  rw [hb1] at hgzb hpath_f
  have hok_g := gzStateLayoutOK_of_init h
  have hsat := (gzState_to_structAt_empty h hgzb hpath_f).withField
      (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
      (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl hsz).2
  have hsz_lt := readNatField?_u32_lt hok_g rfl (by gz_schema_field_tac) rfl hsz
  have hib_own : ib ∈ gw1.ownedList := by simp [GzWitness.ownedList, hinw]
  obtain ⟨blkP, hbP, _, hperm⟩ := hinv1.owned_heap ib hib_own
  rw [hb] at hbP; cases hbP
  have hbsz := block_size_lt_2_63 inBlk
  dsimp only [gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_index_mk, vcExprL_index_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_binary_mk]
  gz_read h, hsat, "size"
  rw [vcExprR_lit_mk]
  refine gzwa_vp_u32_sub_i32 ?_
  have hidx : (BitVec.ofNat 32 sz - BitVec.ofInt 32 (BitVec.ofInt 32 1).toInt).toNat = sz - 1 := by
    have e1 : (BitVec.ofInt 32 (BitVec.ofInt 32 1).toInt) = 1#32 := by decide
    rw [e1, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt]; omega
  have hoo : (Int64.ofNat (o + a)).toInt = ((o + a : Nat) : Int) := int64_ofNat_toInt_of_lt (by omega)
  dsimp only [CTy.decay, CTy.unqual, Sem.valAsInt?]
  simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte]
  erw [hidx]
  rw [gzwa_vp_evalPtrAdd1 (by rw [sizeofTy_int]; rfl) hb (by rw [hoo]; omega) (by rw [hoo]; omega)]
  dsimp only
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_lit_mk, show Sem.ofIntCast IntKind.i32 0 = Val.int IntKind.i32 (BitVec.ofInt 32 0) from rfl]
  have hoff : (Int64.ofInt ((Int64.ofNat (o + a)).toInt + ((sz - 1 : Nat) : Int))).toInt =
      ((o + a + (sz - 1) : Nat) : Int) := by
    rw [hoo]
    have : ((o + a : Nat) : Int) + ((sz - 1 : Nat) : Int) = ((o + a + (sz - 1) : Nat) : Int) := by omega
    rw [this]; exact int64_ofInt_toInt (by omega) (by omega)
  refine gzwa_vcAssignPlaceFinish_i8_lit (s := { regs := _, stack := [], mem := m1, os := os1 }) hb hperm (by rw [hoff]; omega) (by rw [hoff]; simp; omega)
    ?_ (fun m2 hw2 => ?_)
  · intro p hp; simp at hp
  have hmut2 := memMutRange_of_writeVal_int hb hw2
  rw [hoff] at hmut2
  simp only [Int.toNat_natCast] at hmut2
  have F2 : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m2 os1 gw1 :=
    gzwa_vp_byte_step F1 hinw hmut2 (by rw [hb1]; exact hni) (by rw [hb1]; exact hav) (by omega) (by omega)
  have hgz_ib : gw.gzBid ≠ ib := hb1 ▸ gzw_ne_in hinv1.1 hinw (by simp [GzWitness.ownedList])
  have hgz2 : m2.blocks gw.gzBid = m1.blocks gw.gzBid := hmut2.2.1 _ hgz_ib
  obtain ⟨blk2, hb2, hmeta2, _⟩ := hmut2.2.2 inBlk hb
  have h2sz2 : 2 * sz ≤ blk2.size := by have := hmeta2.1; omega
  exact H9 m os gw fmtPtr k m2 os1 gw1 ib blk2 sz o a hinv hfmt hdj F2 hinw hb2 h2sz2
    (by rw [readNatField?_congr_block prog.tags hgz2]; exact hsz) hpos
    (by rw [readField?_congr_block prog.tags hgz2]; exact hin)
    (by rw [readNatField?_congr_block prog.tags hgz2]; exact hav)
    (by rw [readField?_congr_block prog.tags hgz2]; exact hni) hoa
    (by rw [readIntField?_congr_block prog.tags hgz2]; exact hsk) hk

end Zlib.Proof.GzwriteApi
