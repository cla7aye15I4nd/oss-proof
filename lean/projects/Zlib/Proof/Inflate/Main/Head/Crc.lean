import Zlib.Proof.Inflate.Main.Head.Set
import Zlib.Proof.Infback.Modes.Len.Len4

/-!
# `Zlib.Proof.InflateMainHeadCrc` — `CRC2` / `CRC4` (stores into the local `hbuf[4]` and the
`crc32(state->check, hbuf, n)` call).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy)

set_option maxRecDepth 200000

theorem vcCast_u8_id {m : Mem} (bv : BitVec IntKind.u8.bits) {K : Val → CTy → Prop} :
    vcCast m (.int .u8) (.int .u8 bv) K = K (.int .u8 bv) (.int .u8) := by
  have hb : BitVec.ofInt IntKind.u8.bits (bv.toNat : Int) = bv := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change K (.int .u8 (BitVec.ofInt IntKind.u8.bits (bv.toNat : Int))) (.int .u8) = _
  rw [hb]

theorem evalPtrAdd_u8 {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} (i : Nat)
    (hb : m.blocks b = some blk) (hi : i ≤ blk.size) :
    Sem.evalPtrAdd zlibPointerConfig tags m (.ptr b 0) (.int .u8) (i : Int) =
      some (.ptr b (Int64.ofNat i)) := by
  have hs : sizeofTy tags (.int .u8) = 1 := sizeofTy_int _ _
  unfold Sem.evalPtrAdd
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have : i = 0 := by omega
    subst this; rfl
  · have h0 : (0 : Int64).toInt = 0 := rfl
    simp only [hb, hs, bind, Option.bind, h0, Int.zero_add]
    have hm : (i : Int) * max 1 ((1 : Nat) : Int) = i := by
      rw [show max (1 : Int) ((1 : Nat) : Int) = 1 from rfl, Int.mul_one]
    rw [hm]
    have hg : (decide (0 ≤ (i : Int)) && decide ((i : Int) ≤ (blk.size : Int))) = true := by
      simp; omega
    rw [hg]
    have hsz := blk.sizeLt
    rw [ptrDiffLimit_val] at hsz
    simp only [guard, ↓reduceIte, pure, Option.some.injEq, Val.ptr.injEq, true_and]
    apply Int64.toInt_inj.mp
    rw [int64_ofInt_toInt (by omega) (by omega), int64_ofNat_toInt (by omega)]

/-- A write inside `hbuf` keeps `IfCore`. -/
theorem IfCore.step_hbuf_mut {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} {m' : Mem} {lo hi : Nat}
    (hc : IfCore ctx rv sf sv s) (hmut : MemMutRange s.mem m' ctx.hbufBid lo hi) :
    IfCore ctx rv sf sv { s with mem := m' } := by
  have hstk : ctx.hbufBid ∈ ctx.stkBlks := by simp [IfCtx.stkBlks]
  have hnin : ∀ b, (ctx.mIn.blocks b).isSome = true → b ≠ ctx.hbufBid := fun b hb he =>
    ctx.not_stk_of_mIn hb (he ▸ hstk)
  obtain ⟨_, hstb0, _⟩ := ctx.hinv0.1
  have hst : m'.blocks ctx.iw.stBid = s.mem.blocks ctx.iw.stBid :=
    hmut.2.1 _ (hnin _ (by rw [hstb0]; rfl))
  have hsb0 : (ctx.mIn.blocks ctx.sb).isSome = true := by
    rcases ctx.htc0 with ⟨_, _, sblk, hinj, hsb, _⟩; cases hinj; rw [hsb]; rfl
  have hsb : m'.blocks ctx.sb = s.mem.blocks ctx.sb := hmut.2.1 _ (hnin _ hsb0)
  obtain ⟨hblk, hhb, _⟩ := hc.stk_at.1
  have hsome : (s.mem.blocks ctx.hbufBid).isSome = true := by rw [hhb]; rfl
  have hbase : IfBase ctx m' :=
    { st_meta := hc.base.st_meta.congr hst
      win_ne := hc.base.win_ne
      s_state := (readField?_congr_block _ hsb).trans hc.base.s_state
      s_zalloc := (readField?_congr_block _ hsb).trans hc.base.s_zalloc
      s_zfree := (readField?_congr_block _ hsb).trans hc.base.s_zfree
      s_opaque := by
        obtain ⟨op, hop, hop'⟩ := hc.base.s_opaque
        exact ⟨op, (readField?_congr_block _ hsb).trans hop, hop'⟩
      win_blk := fun wb hw => ⟨(hc.base.win_blk wb hw).1,
        (hmut.2.1 wb (hnin _ (hc.base.win_blk wb hw).1)).trans (hc.base.win_blk wb hw).2⟩ }
  have hforeign : ∀ b, ctx.Foreign b → (s.mem.blocks b).isSome = true →
      m'.blocks b = s.mem.blocks b := fun b hf _ => hmut.2.1 b (fun h => hf.2.2 (h ▸ hstk))
  have hstkat : IfStkAt ctx m' sv := by
    obtain ⟨⟨hblk', hhb', hs4, hp, hk⟩, hh, hl⟩ := hc.stk_at
    obtain ⟨blk2, hb2, ⟨m1, _, m3, m4, _⟩, _⟩ := hmut.2.2 hblk' hhb'
    refine ⟨⟨blk2, hb2, m1.trans hs4, m3.trans hp, m4.trans hk⟩, ?_, ?_⟩
    · exact hh.congr_block (hmut.2.1 _ (fun h => ctx.hstk_nd.2.1 h))
    · exact hl.congr_block (hmut.2.1 _ (fun h => ctx.hstk_nd.2.2 h))
  exact
    { regs_eq := hc.regs_eq
      stack_eq := hc.stack_eq
      frame := hc.frame.step_memMutRange (herr := (fun he => absurd he (hc.frame.stk_ne_errno hstk))) hmut hsome (Or.inr (Or.inr (Or.inr (Or.inl hstk))))
      sb_tc := Zlib.Proof.Infback.TypedCell.congr_block hsb hc.sb_tc
      base := hbase
      ret_ty := hc.ret_ty
      len_ty := hc.len_ty
      from_ty := hc.from_ty
      copy_ty := hc.copy_ty
      bits_le := hc.bits_le
      hold_lt := hc.hold_lt
      in_eq := hc.in_eq
      left_le := hc.left_le
      out_le := hc.out_le
      out_lt := hc.out_lt
      in_lt := hc.in_lt
      state_at := hc.state_at.congr_st hst
      stk_at := hstkat
      in_buf := hc.in_buf.congr hforeign
      out_buf := hc.out_buf.congr hforeign }

/-- `hbuf[i] = rhs;` for an `unsigned char` value. -/
theorem vc_hbuf_store {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rhs : CExpr} (i : Nat) (hi : i < 4)
    (hc : IfCore ctx rv sf sv s)
    (hrhs : ∀ K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop,
      (∀ u : BitVec IntKind.u8.bits, K (.int .u8 u) (.int .u8) s [] []) →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] rhs K)
    (hk : ∀ m' (u : BitVec IntKind.u8.bits), MemMutRange s.mem m' ctx.hbufBid i (i + 1) →
      Sem.readVal ctx.prog.tags m' ctx.hbufBid (Int64.ofNat i) (.int .u8) = some (.int .u8 u) →
      k.normal { s with mem := m' }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.index (.var "hbuf") (.lit (i : Int))) rhs)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hlu_b : (mkIfRegs ctx rv).lookup "hbuf" = none := rfl
  have hstk_b : ctx.stkEnv.lookup "hbuf" = some (ctx.hbufBid, .array (.int .u8) (some 4)) := rfl
  obtain ⟨hblk, hhb, hs4, hperm, _⟩ := hc.stk_at.1
  have hva : Sem.valAsInt? (Sem.ofIntCast .i32 (i : Int)) = some (.i32, (i : Int)) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  simp only [vcExprL_index_mk, vcExprR_var_mk, hlu_b, vcVarCont_none, hstk_b, vcReadHeapPlace,
    CTy.unqual, CTy.decay, vcExprR_lit_mk]
  try dsimp only
  rw [hva]
  try dsimp only
  rw [evalPtrAdd_u8 i hhb (by omega)]
  try dsimp only
  simp only [isAggTy]
  refine hrhs _ (fun u => ?_)
  unfold vcAssignPlaceFinish
  refine ⟨⟨hblk, hhb⟩, fun _ h => absurd h List.not_mem_nil, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  rw [vcCast_u8_id]
  refine ⟨⟨_, rfl⟩, ?_⟩
  have hoi : (Int64.ofNat i).toInt = (i : Int) := int64_ofNat_toInt (by omega)
  have hin : Mem.inBounds hblk (Int64.ofNat i) (sizeofTy ctx.prog.tags (.int .u8)) = true := by
    rw [inBounds_iff, hoi, sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; omega
  have hal : Mem.isAligned hblk (Int64.ofNat i) (alignofTy ctx.prog.tags (.int .u8)) = true := by
    rw [alignofTy_int]
    unfold Mem.isAligned
    rw [hoi]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]
    exact ⟨⟨by omega, by omega⟩, Nat.mod_one _⟩
  obtain ⟨m2, hwr, hrd, hmut⟩ :=
    Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
      (v := .int .u8 u) hhb hperm hin hal rfl ⟨_, rfl⟩
  have htn : (Int64.ofNat i).toInt.toNat = i := by rw [hoi]; rfl
  rw [htn, sizeofTy_int] at hmut
  rw [hwr]
  exact hk m2 u hmut hrd

theorem vc_crc_hbuf {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (n : Nat) (hn : n ≤ 4) (hctr : IfHdrContracts ctx contracts) (hc : IfCore ctx rv sf sv s)
    (hrd : Readable s.mem (.ptr ctx.hbufBid 0) n)
    (hk : ∀ s' (bv : BitVec 64), IfCore ctx rv { sf with check := bv } sv s' → SetFr ctx s s' →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") "check")
        (.call (.var "crc32") [.arrow (.var "state") "check", .var "hbuf", .lit (n : Int)]))) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hfl_ck : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "check" =
      some (40, .int .u64) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "check" = some _)
  have hlu_cr : (mkIfRegs ctx rv).lookup "crc32" = none := rfl
  have hstk_cr : ctx.stkEnv.lookup "crc32" = none := rfl
  have hbe_cr : ctx.baseEnv.lookup "crc32" = none :=
    baseEnv_lookup_none' ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ crc32_not_global)
  have hen_cr : Sem.enumConst? ctx.prog.tags "crc32" = none := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_none_of_not_mem crc32_not_enum
  have hpr_cr := Zlib.Proof.prog_fnProtos_crc32 ctx.h.base
  have hlu_hb : (mkIfRegs ctx rv).lookup "hbuf" = none := rfl
  have hstk_hb : ctx.stkEnv.lookup "hbuf" = some (ctx.hbufBid, .array (.int .u8) (some 4)) := rfl
  have h40 : Int64.ofInt ((0 : Int64).toInt + ((40 : Nat) : Int)) = Int64.ofNat 40 := rfl
  have hrdck : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 40) (.int .u64) =
      some (.int .u64 sf.check) :=
    hc.state_at _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  obtain ⟨cX, hluX, hsX, hrX, hpX, hvX, hpreX, hpostX⟩ := hctr.crc
  have hos0X : os = ctx.osIn := hc.frame.os_eq
  simp only [vcExprL_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some, vcExprR_call_mk,
    infStatePtrTy, CTy.decay, CTy.unqual, hfl_ck, isAggTy, Bool.false_eq_true, ↓reduceIte, hlu_cr,
    vcVarCont_none, hstk_cr, hbe_cr, hen_cr, hpr_cr, hluX]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, (by rw [hsX]; rfl), (by rw [hrX]; rfl), (by rw [hpX]; rfl), (by rw [hvX]; rfl), ?_⟩
  unfold vcCallArgs
  simp only [vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some, infStatePtrTy, CTy.decay,
    CTy.unqual, hfl_ck, vcReadHeapPlace, h40, hrdck]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, rfl, ⟨stblk, hstb⟩,
    fun _ h => absurd h List.not_mem_nil, ?_⟩
  unfold vcCallArgs
  simp only [vcExprR_var_mk, hlu_hb, vcVarCont_none, hstk_hb, vcReadHeapPlace, CTy.unqual, CTy.decay]
  unfold vcCallArgs; rw [vcExprR_lit_mk]
  unfold vcCallArgs
  dsimp only [List.nil_append, List.cons_append, CTy.decay, symState_mem_mk, symState_os_mk]
  have hp_c : (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).paramTys =
      [.typedef "uLong" (.int .u64), .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
       .typedef "uInt" (.int .u32)] := rfl
  have hv_c : (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).variadic = false := rfl
  have hco : Sem.coerceCallArgs m (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).paramTys
      (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).variadic
      [(.int .u64 sf.check, .int .u64), (.ptr ctx.hbufBid 0, .ptr (.int .u8)),
       (Sem.ofIntCast .i32 (n : Int), .int .i32)] =
      some [.int .u64 sf.check, .ptr ctx.hbufBid 0, .int .u32 (BitVec.ofNat 32 n)] := by
    rw [hp_c, hv_c]
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed]
    refine ⟨congrArg _ (BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat _ _).trans
      (Nat.mod_eq_of_lt sf.check.isLt))), ?_⟩
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [hpX, hvX, hco]; dsimp only
  have hnn : (BitVec.ofNat 32 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨hpreX _ _ _ (fun hs => by rw [hos0X]; exact hctr.bud hs) (crc32Pre_of_baseInv ctx.h.base hc.frame.libOk.2.2 (Or.inr ⟨_, _, rfl⟩)
    (Or.inr (Or.inr (by rw [hnn]; exact hrd)))), ?_⟩
  intro rv_cr m7 os7 hpoX
  rw [hpostX] at hpoX
  obtain ⟨rfl, hro7, bv_cr, rfl⟩ := hpoX
  have hc7 := hc.step_roExt hro7
  unfold vcAssignPlaceFinish
  obtain ⟨stblk7, hstb7, _⟩ := hc7.base.st_meta
  refine ⟨⟨stblk7, hstb7⟩, fun _ h => absurd h List.not_mem_nil, ?_⟩
  try dsimp only [Sem.assignOpToBin?]
  refine cast (Zlib.Proof.Infback.vcCast_u64_id (m := m7) bv_cr).symm ?_
  refine ⟨⟨_, rfl⟩, ?_⟩
  have hsz8 : sizeofTy ctx.prog.tags (.int .u64) = 8 := sizeofTy_int _ _
  have hal8 : alignofTy ctx.prog.tags (.int .u64) = 8 := alignofTy_int _ _
  obtain ⟨m8, hwr, hrd8, hmut8⟩ := writeVal_st_scalar (m := m7) hc7.base.st_meta 40 (.int .u64)
    (.int .u64 bv_cr) (by rw [hsz8]; decide) (by rw [hal8]; exact Nat.dvd_refl 8) (by rw [hal8]) rfl
    ⟨_, rfl⟩
  rw [hsz8] at hmut8
  change Sem.writeVal m7 ctx.iw.stBid (Int64.ofNat 40) (.int .u64) (.int .u64 bv_cr) = some m8 at hwr
  rw [hwr]
  have hsa8 : IfStateAt ctx m8 { sf with check := bv_cr } :=
    IfStateAt.write1 (sf' := { sf with check := bv_cr }) (off := 40) (sz := 8)
      hc7.state_at hc7.base.st_meta hmut8 hrd8
      (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
  have hc8 := hc7.step_st_mut hmut8 hsa8
  refine hk _ bv_cr hc8 ⟨fun b hs hne_st _ _ => ?_, ?_, ?_⟩
  · dsimp only
    rw [hmut8.2.1 b hne_st]
    rcases Option.isSome_iff_exists.mp hs with ⟨_, hb⟩
    exact hro7.2.1 b (mem_lt_nextBlock hb)
  · dsimp only
    have hsb8 : m8.blocks ctx.sb = m7.blocks ctx.sb := hmut8.2.1 _ ctx.sb_ne_st
    have hsb7 : m7.blocks ctx.sb = m.blocks ctx.sb := by
      obtain ⟨sb0, hsb0, _⟩ := hc.strm_bounds
      rw [hro7.2.1 _ (mem_lt_nextBlock hsb0)]
    show readField? ctx.prog.tags m8 (.ptr ctx.sb ctx.soff) _ _ = readField? ctx.prog.tags m (.ptr ctx.sb ctx.soff) _ _
    rw [readField?_congr_block _ hsb8, readField?_congr_block _ hsb7]
  · intro ht
    obtain ⟨sb0, hsb0, _⟩ := hc.strm_bounds
    exact (ht.of_roExt hro7 (by rw [hsb0]; rfl)).of_sb_eq (hmut8.2.1 _ ctx.sb_ne_st)

/-- First `i` bytes of `hbuf` are initialized. -/
def HbufInit (ctx : IfCtx) (m : Mem) (i : Nat) : Prop :=
  ∃ blk, m.blocks ctx.hbufBid = some blk ∧ blk.size = 4 ∧ ∀ j < i, ∃ u, blk.bytes j = .byte u

theorem HbufInit.zero {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hc : IfCore ctx rv sf sv s) : HbufInit ctx s.mem 0 := by
  obtain ⟨hblk, hhb, hs4, _⟩ := hc.stk_at.1
  exact ⟨hblk, hhb, hs4, fun j hj => absurd hj (Nat.not_lt_zero _)⟩

theorem HbufInit.step {ctx : IfCtx} {m m' : Mem} {i : Nat} {u : BitVec IntKind.u8.bits}
    (h : HbufInit ctx m i) (hi : i < 4) (hmut : MemMutRange m m' ctx.hbufBid i (i + 1))
    (hrd : Sem.readVal ctx.prog.tags m' ctx.hbufBid (Int64.ofNat i) (.int .u8) = some (.int .u8 u)) :
    HbufInit ctx m' (i + 1) := by
  obtain ⟨blk, hb, hs4, hby⟩ := h
  obtain ⟨blk', hb', ⟨hsz, _⟩, hbytes⟩ := hmut.2.2 blk hb
  have hoi : (Int64.ofNat i).toInt = (i : Int) := int64_ofNat_toInt (by omega)
  have hin : Mem.inBounds blk' (Int64.ofNat i) 1 = true := by
    rw [inBounds_iff, hoi, hsz, hs4]; omega
  obtain ⟨u', hu'⟩ := Zlib.Proof.Infback.ib_readVal_u8_byte hb' hin hrd
  rw [hoi] at hu'
  refine ⟨blk', hb', hsz.trans hs4, fun j hj => ?_⟩
  by_cases hji : j = i
  · subst hji; exact ⟨u', hu'⟩
  · rw [hbytes j (by omega)]; exact hby j (by omega)

theorem HbufInit.readable {ctx : IfCtx} {m : Mem} {n : Nat} (h : HbufInit ctx m n) (hn : n ≤ 4) :
    Readable m (.ptr ctx.hbufBid 0) n := by
  obtain ⟨blk, hb, hs4, hby⟩ := h
  refine ⟨ctx.hbufBid, 0, blk, rfl, hb, ?_, fun j hj => ?_⟩
  · rw [inBounds_iff, hs4]; simp; omega
  · have : (0 : Int64).toInt.toNat + j = j := by simp
    rw [this]; exact hby j hj

theorem HbufInit.congr {ctx : IfCtx} {m m' : Mem} {i : Nat} (h : HbufInit ctx m i)
    (heq : m'.blocks ctx.hbufBid = m.blocks ctx.hbufBid) : HbufInit ctx m' i := by
  obtain ⟨blk, hb, r⟩ := h
  exact ⟨blk, heq.trans hb, r⟩

/-- `hbuf[i] = (unsigned char)((hold) >> sh);` (or `(unsigned char)(hold)` for `sh = 0`). -/
def hbufRhs (sh : Nat) : CExpr :=
  if sh = 0 then .cast (.int .u8) (.paren (.var "hold"))
  else .cast (.int .u8) (.paren (.binary .shr (.paren (.var "hold")) (.lit (sh : Int))))

theorem hbufRhs_eval {ctx : IfCtx} {contracts : ContractEnv} {rv : IfRegs} {sf : IfFields}
    {sv : IfStkVals} {s : SymState} (sh : Nat) (hsh : sh = 0 ∨ sh = 8 ∨ sh = 16 ∨ sh = 24)
    (hc : IfCore ctx rv sf sv s)
    (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop)
    (hK : ∀ u : BitVec IntKind.u8.bits, K (.int .u8 u) (.int .u8) s [] []) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] (hbufRhs sh) K := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hregs0
  have hlu_h : (mkIfRegs ctx rv).lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := rfl
  unfold hbufRhs
  split
  · rw [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_var_mk, hlu_h, vcVarCont_some]
    exact ⟨rfl, List.not_mem_nil, Val.noConfusion, hK _⟩
  · rw [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_var_mk,
      hlu_h, vcVarCont_some]
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    dsimp only [Sem.ofIntCast, CTy.decay]
    rw [Zlib.Proof.Infback.vcBinary_shr_u64]
    refine ⟨?_, hK _⟩
    rcases hsh with rfl | rfl | rfl | rfl
    · contradiction
    all_goals decide

/-- `CRC2` / `CRC4`: `n` stores `hbuf[i] = (unsigned char)(hold >> 8i)` then
`state->check = crc32(state->check, hbuf, n)`. -/
def ifCrcStores (n : Nat) : List AnnStmt :=
  (List.range n).map fun (i : Nat) => .expr (.assign .eq (.index (.var "hbuf") (.lit (i : Int))) (hbufRhs (8 * i)))

theorem vc_hbuf_stores {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {k : ContPost} (n : Nat) :
    ∀ (i : Nat) (s : SymState) (tl : List AnnStmt), i + n ≤ 4 →
      (∀ lbl, AnnStmt.annHasLabelList lbl tl = false) →
      IfCore ctx rv sf sv s → HbufInit ctx s.mem i →
      (∀ s', IfCore ctx rv sf sv s' → HbufInit ctx s'.mem (i + n) → s'.regs = s.regs →
        s'.stack = s.stack → s'.os = s.os →
        (∀ b, b ≠ ctx.hbufBid → s'.mem.blocks b = s.mem.blocks b) →
        vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' tl) →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
        (((List.range' i n).map fun (j : Nat) =>
          AnnStmt.expr (.assign .eq (.index (.var "hbuf") (.lit (j : Int))) (hbufRhs (8 * j)))) ++ tl) := by
  induction n with
  | zero =>
    intro i s tl _ _ hc hi hk
    exact hk s hc hi rfl rfl rfl (fun _ _ => rfl)
  | succ n ih =>
    intro i s tl hin hno hc hi hk
    rw [List.range'_succ, List.map_cons, List.cons_append]
    refine if_seq1 (fun s' => IfCore ctx rv sf sv s' ∧ HbufInit ctx s'.mem (i + 1) ∧
        s'.regs = s.regs ∧ s'.stack = s.stack ∧ s'.os = s.os ∧
        (∀ b, b ≠ ctx.hbufBid → s'.mem.blocks b = s.mem.blocks b))
      (fun _ => rfl) (fun lbl => ?_) ?_ ?_
    · clear ih hk hc hi hin
      have hno' := hno lbl
      clear hno
      induction n generalizing i with
      | zero => exact hno'
      | succ n ih2 =>
        rw [List.range'_succ, List.map_cons, List.cons_append]
        show (false || _) = false
        rw [Bool.false_or]; exact ih2 (i + 1)
    · exact vc_hbuf_store i (by omega) hc (fun K hK => hbufRhs_eval (8 * i) (by omega) hc K hK)
        (fun m' u hmut hrd => ⟨hc.step_hbuf_mut hmut, hi.step (by omega) hmut hrd, rfl, rfl, rfl,
          fun b hb => hmut.2.1 b hb⟩)
    · rintro s1 ⟨hc1, hi1, hr1, hs1, ho1, hb1⟩
      refine ih (i + 1) s1 tl (by omega) hno hc1 hi1 (fun s' hc' hi' hr' hs' ho' hb' => ?_)
      exact hk s' hc' (by rw [show i + (n + 1) = i + 1 + n by omega]; exact hi')
        (hr'.trans hr1) (hs'.trans hs1) (ho'.trans ho1)
        (fun b hb => (hb' b hb).trans (hb1 b hb))

def crcStmt (n : Nat) : AnnStmt :=
  .expr (.assign .eq (.arrow (.var "state") "check")
    (.call (.var "crc32") [.arrow (.var "state") "check", .var "hbuf", .lit (n : Int)]))

/-- `CRC2` / `CRC4` body: `n` byte stores into `hbuf`, then the `crc32` call. -/
theorem vc_crc_list {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (n : Nat) (hn : n ≤ 4) (hctr : IfHdrContracts ctx contracts) (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s' (bv : BitVec 64), IfCore ctx rv { sf with check := bv } sv s' → SetFr ctx s s' →
      k.normal s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifCrcStores n ++ [crcStmt n]) := by
  have hr : ifCrcStores n = (List.range' 0 n).map fun (j : Nat) =>
      AnnStmt.expr (.assign .eq (.index (.var "hbuf") (.lit (j : Int))) (hbufRhs (8 * j))) := by
    unfold ifCrcStores; rw [List.range_eq_range']
  rw [hr]
  refine vc_hbuf_stores n 0 s [crcStmt n] (by omega) (fun _ => rfl) hc (HbufInit.zero hc)
    (fun s' hc' hi' hr' hs' ho' hb' => ?_)
  rcases s' with ⟨regs', stk', m', os'⟩
  rw [vcStmtListGen_singleton_mk]
  have hstk : ctx.hbufBid ∈ ctx.stkBlks := by simp [IfCtx.stkBlks]
  have hfr1 : SetFr ctx s ⟨regs', stk', m', os'⟩ :=
    ⟨fun b _ _ _ hns => hb' b (fun h => hns (h ▸ hstk)),
     readField?_congr_block _ (hb' _ (fun h => by
       rcases ctx.htc0 with ⟨_, _, sblk, hinj, hsb0, _⟩
       cases hinj
       exact ctx.not_stk_of_mIn (by rw [hsb0]; rfl) (h ▸ hstk))),
     fun ht => ht.of_sb_eq (hb' _ (fun h => by
       rcases ctx.htc0 with ⟨_, _, sblk, hinj, hsb0, _⟩
       cases hinj
       exact ctx.not_stk_of_mIn (by rw [hsb0]; rfl) (h ▸ hstk)))⟩
  rw [Nat.zero_add] at hi'
  exact vc_crc_hbuf n hn hctr hc' (hi'.readable hn)
    (fun s'' bv hc'' hfr => hk s'' bv hc'' (hfr1.trans hfr))

theorem ifCrc2Ann_eq : ifCrc2Ann = ifDw0 (ifCrcStores 2 ++ [crcStmt 2]) := rfl

/-- `CRC2(state->check, hold);` -/
theorem vc_crc2 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hctr : IfHdrContracts ctx contracts) (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s' (bv : BitVec 64), IfCore ctx rv { sf with check := bv } sv s' → SetFr ctx s s' →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s ifCrc2Ann := by
  rw [ifCrc2Ann_eq]
  unfold ifDw0
  refine Zlib.Proof.Infback.vcStmtGen_doWhileZero (fun _ => rfl)
    (vc_crc_list 2 (by decide) hctr hc (fun s' bv hc' hfr => ⟨?_, ?_, hk s' bv hc' hfr⟩))
  · rw [hc'.regs_eq, hc.regs_eq]
  · rw [hc'.stack_eq, hc.stack_eq]

end Zlib.Proof.InflateMain
