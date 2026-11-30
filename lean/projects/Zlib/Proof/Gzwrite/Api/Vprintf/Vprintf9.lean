import Zlib.Proof.Gzwrite.Api.Vprintf.Vprintf8

/-! # `gzvprintf`, segment 10 (`Zlib.Proof.GzwriteApiVprintf9`)

`if (len == 0 || (unsigned)len >= state->size || next[state->size - 1] != 0) return 0;` (`gzwa_vp_seg10`): the
`return 0` is at a rest point (the pending input is untouched: `next_in = in + o`, `avail_in = a`, `o + a ≤ size`).
Past the test `0 < len < size` (`(unsigned)len < size < 2^31` excludes a negative `len`).
Continuation `GzwaVprintfTail11HypC` (the `GZ_OFF_MAX` test on). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

private theorem gzwa_vp_ge_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : BitVec 32}
    {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd .ge (a.toNat : Int) (b.toNat : Int) then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .ge (.int .u32 a) (.int .u32) (.int .u32 b) (.int .u32) K := by
  have hua : IntKind.u32.usualArith IntKind.u32 = .u32 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact ⟨trivial, hk⟩

private theorem gzwa_vp_ne_i8_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec 8} {b : BitVec 32}
    {K : Val → CTy → Prop} (hk : ∀ c : BitVec 32, K (.int .i32 c) (.int .i32)) :
    vcBinary cfg tags m .ne (.int .i8 a) (.int .i8) (.int .i32 b) (.int .i32) K := by
  have hua : IntKind.i8.usualArith IntKind.i32 = .i32 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte]
  exact ⟨trivial, hk _⟩

private theorem gzwa_vp9_u32_sub_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : BitVec 32} {K : Val → CTy → Prop}
    (hk : K (.int .u32 (a - BitVec.ofInt 32 b.toInt)) (.int .u32)) :
    vcBinary cfg tags m .sub (.int .u32 a) (.int .u32) (.int .i32 b) (.int .i32) K := by
  have hua : IntKind.u32.usualArith IntKind.i32 = .u32 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and]
  exact (show BitVec.ofInt 32 (↑a.toNat) - BitVec.ofInt 32 b.toInt = a - BitVec.ofInt 32 b.toInt by simp) ▸ hk

private theorem gzwa_vp9_evalPtrAdd1 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {wb : BlockId} {off : Int64}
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

/-- `return 0;` at a rest point after a coherent step. -/
theorem gzwa_vp_ret0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {contracts : ContractEnv}
    {m : Mem} {os : OSState} {gw : GzWitness} {fmtPtr : Val} {k : ContPost} {m2 : Mem} {os2 : OSState}
    {gw2 : GzWitness} {R : RegEnv} (hinv0 : GzStateInv prog.tags gEnv m gw)
    (F : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m2 os2 gw2) (hR : GzwaRest prog.tags m2 gw.gzBid)
    (hk : k.onReturn = (fnEntryPost gzwriteTU_fn_gzvprintf (GzwaVprintfPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, fmtPtr, .vaList true]).onReturn) :
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := R, stack := [], mem := m2, os := os2 } (.returnStmt (some (.lit 0))) := by
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  rw [vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
  refine vcReturn_int (k := .i32) rfl ?_
  dsimp only [SymState.exitFn, List.map]; rw [hk, hfs]
  exact gzwa_vprintfPost_of_step hinv0 F (fun _ => hR)

/-- Named continuation: `gzvprintf` from `if (GZ_OFF_MAX - state->x.pos < len) …` on, with `0 < len < size`. -/
def GzwaVprintfTail11HypC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (fmtPtr : Val) (k : ContPost) (m2 : Mem) (os2 : OSState)
    (gw2 : GzWitness) (ib : BlockId) (blk2 : Block) (sz o a : Nat) (r : BitVec 32),
    GzStateInv prog.tags gEnv m gw →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m2 os2 gw2 → gw2.in? = some ib →
    m2.blocks ib = some blk2 → 2 * sz ≤ blk2.size →
    (∀ j < sz, ∃ u : UInt8, blk2.bytes (o + a + j) = .byte u) →
    readNatField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "size" = some sz → 0 < sz →
    readField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) →
    readNatField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a →
    readField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)) →
    o + a ≤ sz →
    readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    0 < r.toInt → r.toInt < sz →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzvprintf (GzwaVprintfPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, fmtPtr, .vaList true]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsL gw.gzBid fmtPtr (.ptr ib (Int64.ofNat (o + a))) r, stack := [], mem := m2, os := os2 }
      (gzwaVprintfTail.drop 11)

theorem gzwa_vp_seg10 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    (H11 : GzwaVprintfTail11HypC prog gEnv m0 os0 contracts) :
    GzwaVprintfTail10HypC prog gEnv m0 os0 contracts := by
  intro m os gw fmtPtr k m2 os2 gw2 ib blk2 sz o a r hinv F2 hinw hb2 h2sz hbytes hsz hpos hin hav hni hoa hsk hk
  have hrest2 : GzwaRest prog.tags m2 gw.gzBid :=
    gzwa_rest_of_vals hsz hin hni hav (Or.inr ⟨o, rfl, hoa⟩)
  have hb2' : gw2.gzBid = gw.gzBid := F2.1.2.2.2.1
  have hinv2 := F2.1.2.2.2.2.2.1
  have hgzb := hinv2.2.1
  obtain ⟨_, _, ⟨_, _, _, hpath_f⟩, _, _, _, size0, want, _, _, _, _, _, _, _, _, _, _, _, f3, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hw31, hszw, _⟩ := id hinv2
  rw [hb2'] at hgzb hpath_f f3
  have hsz31 : sz < 2 ^ 31 := by
    have := hsz.symm.trans f3
    simp only [Option.some.injEq] at this
    subst this
    rcases hszw with h0 | h0 <;> omega
  have hok_g := gzStateLayoutOK_of_init h
  have hsat := (gzState_to_structAt_empty h hgzb hpath_f).withField
      (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
      (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl hsz).2
  have hsz_lt := readNatField?_u32_lt hok_g rfl (by gz_schema_field_tac) rfl hsz
  dsimp only [gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logOr_mk, vcExprR_logOr_mk, vcExprR_binary_mk,
    vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  refine vcBinary_i32_eq ?_
  have h00 : (BitVec.ofInt 32 0).toInt = 0 := by decide
  by_cases hr0 : r.toInt = 0
  · simp only [h00, hr0, decide_true, ↓reduceIte]
    refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_))
    exact gzwa_vp_ret0 hinv F2 hrest2 hk
  simp only [h00, hr0, decide_false, Bool.false_eq_true, ↓reduceIte]
  refine vcBranch_int_eq_zero rfl ?_
  rw [vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcCast_int rfl ?_
  gz_read h, hsat, "size"
  dsimp only [CTy.decay]
  rw [show Sem.ofIntCast IntKind.u32 (valIntNum IntKind.i32 r) = Val.int IntKind.u32 (BitVec.ofInt 32 r.toInt) from rfl]
  refine gzwa_vp_ge_u32 ?_
  have hszN : (BitVec.ofNat IntKind.u32.bits sz).toNat = sz := by
    simp only [BitVec.toNat_ofNat, IntKind.bits]; exact Nat.mod_eq_of_lt hsz_lt
  split
  · refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_))
    exact gzwa_vp_ret0 hinv F2 hrest2 hk
  rename_i hge
  have hlt : (BitVec.ofInt 32 r.toInt).toNat < sz := by
    simp only [Sem.cmpOrd, decide_eq_true_eq, Int.not_le, BitVec.toNat_ofNat, IntKind.bits,
      Nat.mod_eq_of_lt hsz_lt] at hge; omega
  have hrpos : 0 < r.toInt := by
    have h1 := BitVec.toInt_eq_toNat_cond r
    have h2 : (BitVec.ofInt 32 r.toInt) = r := BitVec.ofInt_toInt
    rw [h2] at hlt
    split at h1 <;> omega
  have hrlt : r.toInt < sz := by
    have h1 := BitVec.toInt_eq_toNat_cond r
    have h2 : (BitVec.ofInt 32 r.toInt) = r := BitVec.ofInt_toInt
    rw [h2] at hlt
    split at h1 <;> omega
  refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_)
  rw [vcExprR_binary_mk, vcExprR_index_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_binary_mk]
  gz_read h, hsat, "size"
  rw [vcExprR_lit_mk]
  refine gzwa_vp9_u32_sub_i32 ?_
  have hidx : (BitVec.ofNat 32 sz - BitVec.ofInt 32 (BitVec.ofInt 32 1).toInt).toNat = sz - 1 := by
    have e1 : (BitVec.ofInt 32 (BitVec.ofInt 32 1).toInt) = 1#32 := by decide
    rw [e1, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt]; omega
  have hbsz := block_size_lt_2_63 blk2
  have hoo : (Int64.ofNat (o + a)).toInt = ((o + a : Nat) : Int) := int64_ofNat_toInt_of_lt (by omega)
  dsimp only [CTy.decay, CTy.unqual, Sem.valAsInt?]
  simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte]
  erw [hidx]
  rw [gzwa_vp9_evalPtrAdd1 (by rw [sizeofTy_int]; rfl) hb2 (by rw [hoo]; omega) (by rw [hoo]; omega)]
  dsimp only
  have hoff : (Int64.ofInt ((Int64.ofNat (o + a)).toInt + ((sz - 1 : Nat) : Int))).toInt =
      ((o + a + (sz - 1) : Nat) : Int) := by
    rw [hoo]
    have : ((o + a : Nat) : Int) + ((sz - 1 : Nat) : Int) = ((o + a + (sz - 1) : Nat) : Int) := by omega
    rw [this]; exact int64_ofInt_toInt (by omega) (by omega)
  obtain ⟨bv, hrd⟩ := readVal_int_of_bytes prog.tags (k := .i8) hb2
    (isAligned_one (by rw [hoff]; omega))
    (inBounds_iff.mpr ⟨by rw [hoff]; omega, by rw [hoff]; simp [IntKind.bytes, IntKind.bits]; omega⟩)
    (fun i hi => by
      have hi0 : i = 0 := by simp [IntKind.bytes, IntKind.bits] at hi; omega
      subst hi0; rw [hoff]; simp only [Int.toNat_natCast, Nat.add_zero]
      have := hbytes (sz - 1) (by omega)
      rwa [show o + a + (sz - 1) = o + a + (sz - 1) from rfl] at this)
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual]
  refine ⟨rfl, ⟨blk2, hb2⟩, fun p hp => by simp at hp, ?_⟩
  rw [hrd]
  dsimp only [CTy.decay]
  rw [vcExprR_lit_mk]
  refine gzwa_vp_ne_i8_i32 (fun c => ?_)
  by_cases hc : c = 0
  · subst hc
    refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_)
    exact H11 m os gw fmtPtr k m2 os2 gw2 ib blk2 sz o a r hinv F2 hinw hb2 h2sz hbytes hsz hpos hin hav hni hoa
      hsk hrpos hrlt hk
  · refine vcBranch_int_ne_zero hc (vcBranch_int_ne_zero (by decide) ?_)
    exact gzwa_vp_ret0 hinv F2 hrest2 hk

end Zlib.Proof.GzwriteApi
