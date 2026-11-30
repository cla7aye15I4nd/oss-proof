import Zlib.Proof.Gzwrite.Api.Putc6
import Zlib.Proof.Gzwrite.Wr.SmallC
import Zlib.Proof.Gzwrite.Wr.SmallD
import Zlib.Proof.Gzwrite.Zero.AfterComp
import Zlib.Proof.Gzwrite.Zero.CompPre

/-! # `gzputc`, the fast path (`Zlib.Proof.GzwriteApiPutc7`)

`state->in[have] = (unsigned char)c; strm->avail_in++; state->x.pos++; return c & 0xff;` with
`have = o + a < size` and `x.pos < GZ_OFF_MAX`, `skip = 0`: three local write steps
(`gzww_in_bytes_step`, `gzww_strm_store`, `gzww_pos_store`). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

private theorem gzwa_vcExprL_member_arrow_gzFile {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {x fld : String} {b : BlockId} {fd : FieldDesc}
    {K : BlockId → Int64 → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (hx : r.lookup x = some (.ptr b 0, .typedef "gz_statep" (.ptr gzStateAnonTy)))
    (hnmv : x ∉ mv) (hf : gzFileSchema.field? fld = some fd)
    (hk : K b (Int64.ofInt (Int64.toInt 0 + fd.off)) fd.ty { regs := r, stack := stk, mem := m, os := os } mv mh) :
    vcExprL prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh
      (.member (.arrow (.var x) "x") fld) K := by
  unfold vcExprL; unfold vcExprL; unfold vcExprR; rw [hx]; refine ⟨rfl, hnmv, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [fieldLayout?_gzStateAnon_of_field h (by gz_schema_field_tac : gzStateSchema.field? "x" = some _)]
  dsimp only; rw [fieldLayout?_gzFile_of_field h hf]; exact hk

/-- (copy of `GzreadPub.gzrp_incDec_gzFile`) `state->x.fld++` / `state->x.fld--` as a statement, on a tracked `gzFile_s` field. -/
private theorem gzwa_incDec_gzFile {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {op : IncDecOp} {x fld : String} {b : BlockId} {fd : FieldDesc} {vals : FieldVals} {oldV newV : Val} {rt : CTy}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (hx : r.lookup x = some (.ptr b 0, .typedef "gz_statep" (.ptr gzStateAnonTy)))
    (hf : gzFileSchema.field? fld = some fd) (hs : StructAt prog.tags m b 0 gzFileSchema true vals)
    (hv : vals fld = some oldV) (hnc : fd.ty.isConst = false)
    (hbin : ∀ {Q : Val → CTy → Prop}, Q newV rt →
      vcBinary cfg prog.tags m .add oldV fd.ty
        (.int .i32 (BitVec.ofInt IntKind.i32.bits (match op with | .preInc | .postInc => 1 | .preDec | .postDec => -1)))
        (.int .i32) Q)
    (ht : ValScalarTyped fd.ty newV)
    (H : ∀ m' mh', StructAt prog.tags m' b 0 gzFileSchema true (vals.set fld newV) →
      MemMutRange m m' b ((0 : Int64).toInt.toNat + fd.off) ((0 : Int64).toInt.toNat + fd.off + fd.sz) →
      K { regs := r, stack := stk, mem := m', os := os } [] mh') :
    vcExprDiscard prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } [] []
      (.incDec op (.member (.arrow (.var x) "x") fld)) K := by
  rw [vcExprDiscard_incDec_mk, vcExprR_incDec_member_mk]
  refine gzwa_vcExprL_member_arrow_gzFile h hx List.not_mem_nil hf ?_
  unfold vcIncDecPlaceFinish
  refine ⟨hs.blk_some, fun _ hp => absurd hp List.not_mem_nil, ?_⟩
  dsimp only
  rw [hs.readField hf hv]
  dsimp only
  refine hbin ?_
  obtain ⟨m', hwr, hs', hmut⟩ := hs.writeField_some hf hnc ht
  rw [hwr]
  exact H m' _ hs' hmut

theorem gzwa_vcAssignPlaceFinish_u8_at {prog : Prog} {cfg : PointerConfig}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {b : BlockId} {off : Int64} {blk : Block} {v : BitVec 8}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hb : s.mem.blocks b = some blk) (hrw : blk.perm = .rw) (h0 : 0 ≤ off.toInt) (hsz : off.toInt.toNat + 1 ≤ blk.size)
    (hmh : ∀ p ∈ mh, p.1 ≠ b)
    (hk : ∀ m', Sem.writeVal s.mem b off (.int .u8) (.int .u8 v) = some m' →
      K (.int .u8 v) (.int .u8) { s with mem := m' } mv ((b, off, sizeofTy prog.tags (.int .u8)) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh b off (.int .u8) (.int .u8 v) (.int .u8) K := by
  have hin' : Mem.inBounds blk off IntKind.u8.bytes = true := by
    unfold Mem.inBounds
    simp only [IntKind.bytes, IntKind.bits, Nat.reduceDiv, decide_eq_true h0, Bool.true_and]
    exact decide_eq_true hsz
  have hal' : Mem.isAligned blk off IntKind.u8.align = true := by
    unfold Mem.isAligned; simp [IntKind.align, IntKind.bytes, IntKind.bits, h0, Nat.mod_one]
  obtain ⟨m', hm'⟩ := writeVal_int_some (ty := .int .u8) (v := .int .u8 v) rfl rfl hb hrw hal' hin' rfl
  unfold vcAssignPlaceFinish
  refine ⟨⟨blk, hb⟩, fun p hp => Or.inl (hmh p hp), ?_⟩
  simp only [Sem.assignOpToBin?]
  refine Zlib.Proof.GzlibCore.vcCast_int rfl ?_
  have hc : Sem.ofIntCast IntKind.u8 (valIntNum IntKind.u8 v) = .int .u8 v := by
    simp [Sem.ofIntCast, valIntNum, IntKind.signed]
  rw [hc]
  refine ⟨⟨_, rfl⟩, ?_⟩
  rw [hm']
  exact hk m' hm'

private theorem gzwa_evalPtrAdd_u8' {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {wb : BlockId} {off : Int64}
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

private theorem gzwa_sARF7 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {st fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy st)
    (hf : schema.field? fld = some fd) (hv : vals fld = some v) :
    readField? tags m (.ptr b off) st fld = some v := by
  unfold readField?
  rw [hs.layoutOK.fieldLayout?_some (by rw [hty]) hf]
  exact hs.readField hf hv

theorem gzwa_vcBinary_u32_add_one {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec 32} {t1 : CTy}
    (ht1 : t1.intKind? = some .u32) {K : Val → CTy → Prop}
    (hk : K (.int .u32 (a + (1 : BitVec 32))) (.int .u32)) :
    vcBinary cfg tags m .add (.int .u32 a) t1 (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) K := by
  have hua : IntKind.u32.usualArith IntKind.i32 = .u32 := rfl
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and]
  exact (show BitVec.ofInt 32 (↑a.toNat) + BitVec.ofInt 32 (BitVec.ofInt 32 1).toInt = a + (1 : BitVec 32) by
    simp) ▸ hk

theorem gzwa_vcBinary_i64_add_one {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {p : BitVec 64} {t1 : CTy}
    (ht1 : t1.intKind? = some .i64) (hr : IntKind.i64.inRange (p.toInt + 1) = true) {K : Val → CTy → Prop}
    (hk : K (.int .i64 (p + (1 : BitVec 64))) (.int .i64)) :
    vcBinary cfg tags m .add (.int .i64 p) t1 (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) K := by
  have hua : IntKind.i64.usualArith IntKind.i32 = .i64 := rfl
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt]
  have e1 : (BitVec.ofInt 32 1).toInt = 1 := by decide
  rw [e1]
  refine ⟨fun _ => hr, ?_⟩
  exact (show BitVec.ofInt 64 (p.toInt + 1) = p + (1 : BitVec 64) by
    apply BitVec.eq_of_toInt_eq; rw [BitVec.toInt_ofInt, BitVec.toInt_add]; simp) ▸ hk

theorem gzwa_putc_store {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} :
    GzwaPutcStoreHyp prog gEnv m0 os0 contracts := by
  intro m os gw c k bid mA mX os4 gw4 k' ib inBlk sz o a xPos hpre hk hslotA hinvA hbufA F hinw hb h2sz hsz hin hav
    hni hlt hxl hxr hsk hk'
  have hbid : gw4.gzBid = gw.gzBid := F.1.2.2.2.1
  have hpreX := gzww_pre_of_post F.1
  obtain ⟨_, hinvX, _, _, _, _⟩ := hpreX
  obtain ⟨_, hgzb, ⟨_, _, _, hpath_f⟩, _⟩ := id hinvX
  rw [hbid] at hgzb hpath_f
  have hok_g := gzStateLayoutOK_of_init h
  have hsatIn := (gzState_to_structAt_empty h hgzb hpath_f).withField
      (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
      (readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac) hin)
  have hsz_lt := readNatField?_u32_lt hok_g rfl (by gz_schema_field_tac) rfl hsz
  have hblt := block_size_lt_2_63 inBlk
  have hmodeX := F.1.2.2.2.2.2.2.1
  rw [hbid] at hmodeX
  have hpos : 0 < sz := by omega
  have hinP : inBlk.perm = .rw := by
    obtain ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _, f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, hwrite⟩ := id hinvX
    rw [hbid, hmodeX] at f1; cases f1
    rw [hbid, hsz] at f3; cases f3
    obtain ⟨_, _, ib2, blk2, hinw2, hb2, _, hp2, _⟩ := hwrite ⟨hpos, rfl⟩
    rw [hinw] at hinw2; cases hinw2
    rw [hb] at hb2; cases hb2; exact hp2
  have hoa_n : (BitVec.ofNat 32 (o + a)).toNat = o + a := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_index_mk,
    vcExprL_index_mk]
  gz_read h, hsatIn, "in"
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual, Sem.valAsInt?]
  simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
    Nat.mod_eq_of_lt (show o + a < 2 ^ 32 by omega)]
  rw [gzwa_evalPtrAdd_u8' (by rw [sizeofTy_int]; rfl) hb (by simp <;> omega) (by simp; omega)]
  dsimp only
  simp only [isAggTy]
  rw [vcExprR_cast_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine Zlib.Proof.GzlibCore.vcCast_int rfl ?_
  have hoff : Int64.ofInt ((0 : Int64).toInt + ((o + a : Nat) : Int)) = Int64.ofNat (o + a) := by
    rw [gzw_int64_ofNat_eq_ofInt]; congr 1; simp
  have hoo : (Int64.ofNat (o + a)).toInt = ((o + a : Nat) : Int) := gzw_int64_ofNat_toInt (by omega)
  rw [hoff, show Sem.ofIntCast IntKind.u8 (valIntNum IntKind.i32 c) = Val.int .u8 (BitVec.ofInt 8 c.toInt) from rfl]
  refine gzwa_vcAssignPlaceFinish_u8_at hb hinP (by rw [hoo]; omega) (by rw [hoo]; simp; omega)
    (fun _ hp => by cases hp) (fun m5 hw5 => ?_)
  have hmut5 := memMutRange_of_writeVal_int hb hw5
  have e5 : (Int64.ofNat (o + a)).toInt.toNat = o + a := by rw [hoo]; rfl
  rw [e5] at hmut5
  have hmut5' : MemMutRange mX m5 ib (o + a) (o + a + 1) := hmut5
  have F5 := gzw_frozenStepPost_trans F (gzww_in_bytes_step (gzw_frozenStep_refl (gzww_pre_of_post F.1)) hinw hmut5')
  have hgz_ib4 : gw4.gzBid ≠ ib := gzw_ne_in hinvX.1 hinw (by simp [GzWitness.ownedList])
  have hgz_ib : gw.gzBid ≠ ib := hbid ▸ hgz_ib4
  have hgz5 : m5.blocks gw.gzBid = mX.blocks gw.gzBid := hmut5'.2.1 _ hgz_ib
  have hszg : readNatField? prog.tags mX (.ptr gw4.gzBid 0) "gz_state" "size" = some sz := by rw [hbid]; exact hsz
  have hmodeg := F.1.2.2.2.2.2.2.1
  obtain ⟨inBid', inBlk', hinw', hinb', _, nI, aI, hniX, havX, hclX⟩ := gzww_inClause_of_inv hinvX hmodeg hszg hpos
  rw [hinw] at hinw'; cases hinw'
  rw [hb] at hinb'; cases hinb'
  rw [hbid, hni] at hniX; cases hniX
  rw [hbid, hav] at havX; cases havX
  have hbyX : ∀ j < a, ∃ u : UInt8, inBlk.bytes (o + j) = .byte u := by
    rcases hclX with ⟨h0, _⟩ | ⟨o', ho', _, hby⟩
    · intro j hj; omega
    · simp only [Val.ptr.injEq, true_and] at ho'
      have e1 := gzw_int64_ofNat_toInt (a := o) (by omega)
      have e2 := gzw_int64_ofNat_toInt (a := o') (by omega)
      rw [ho'] at e1; rw [e1] at e2
      have : o = o' := by exact_mod_cast e2
      subst this; exact hby
  have hb5 := writeBytes_blocks_eq hb (writeVal_int_writeBytes hb hw5)
  rw [hoo] at hb5
  have hby5 : ∀ j < a + 1, ∃ u : UInt8,
      ({ inBlk with bytes := fun i =>
          if ((o + a : Nat) : Int).toNat ≤ i ∧ i < ((o + a : Nat) : Int).toNat + (Mem.encodeInt IntKind.u8 (BitVec.ofInt 8 c.toInt)).length
          then (Mem.encodeInt IntKind.u8 (BitVec.ofInt 8 c.toInt))[i - ((o + a : Nat) : Int).toNat]?.getD .undef
          else inBlk.bytes i } : Block).bytes (o + j) = .byte u := by
    intro j hj
    by_cases hja : j < a
    · obtain ⟨u, hu⟩ := hbyX j hja
      refine ⟨u, ?_⟩
      have hn : ¬ (((o + a : Nat) : Int).toNat ≤ o + j ∧ o + j < ((o + a : Nat) : Int).toNat +
          (Mem.encodeInt IntKind.u8 (BitVec.ofInt 8 c.toInt)).length) := by
        simp only [Int.toNat_natCast]; omega
      simp only [hn, ↓reduceIte]; exact hu
    · have hja' : j = a := by omega
      subst hja'
      simp only [Int.toNat_natCast]
      simp [Mem.encodeInt, IntKind.bytes, IntKind.bits]
  -- strm->avail_in++;
  have hok_s := zStreamLayoutOK_of_init h
  have hok_x := gzFileLayoutOK_of_init h
  have h136 : Int64.ofInt ((0 : Int64).toInt + 136) = 136 := by decide
  have hgzb5 : HeapRwBlock m5 gw.gzBid 248 8 := by
    obtain ⟨gb, hgb, r1⟩ := hgzb; exact ⟨gb, by rw [hgz5]; exact hgb, r1⟩
  have hpath5 := (readField?_congr_block prog.tags hgz5).trans hpath_f
  have hav5 : readNatField? prog.tags m5 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a := by
    rw [readNatField?_congr_block prog.tags hgz5]; exact hav
  have hav_lt := (readVal_u32_of_readNatField?_schema hok_s rfl gzww_field_avail rfl hav5).1
  have hzS5 := (by
    have := gzState_strm_member (gzState_to_structAt_empty h hgzb5 hpath5) hok_s; rw [h136] at this; exact this :
    StructAt prog.tags m5 gw.gzBid 136 zStreamSchema true FieldVals.empty).withField gzww_field_avail
    (readVal_u32_of_readNatField?_schema hok_s rfl gzww_field_avail rfl hav5).2
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_incDec_mk, vcExprR_incDec_arrow_mk]
  unfold vcExprL; unfold vcExprR
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [gzStrm_fieldLayout h gzww_field_avail]
  dsimp only
  unfold vcIncDecPlaceFinish
  refine ⟨hzS5.blk_some, fun _ hp => absurd hp List.not_mem_nil, ?_⟩
  dsimp only
  rw [hzS5.readField gzww_field_avail (by vc_field_vals_tac)]
  dsimp only
  refine gzwa_vcBinary_u32_add_one rfl ?_
  obtain ⟨m6, hwr6, hz6, hmut6⟩ := hzS5.writeField_some gzww_field_avail rfl
    (v := .int .u32 (BitVec.ofNat IntKind.u32.bits a + (1 : BitVec IntKind.u32.bits))) (@vst_int _ _ ⟨rfl⟩ _)
  erw [hwr6]
  dsimp only
  have hmut6' : MemMutRange m5 m6 gw4.gzBid 144 148 := by
    have e : (Int64.toInt 136).toNat = 136 := by decide
    simp only [e] at hmut6; rw [hbid]; exact hmut6
  have hav6 : readNatField? prog.tags m6 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some (a + 1) := by
    unfold readNatField?
    rw [gzwa_sARF7 hz6 rfl gzww_field_avail (by vc_field_vals_tac)]
    show some (BitVec.ofNat 32 a + 1).toNat = some (a + 1)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hav_lt]
    congr 1; exact Nat.mod_eq_of_lt (by simp; omega)
  have hsz5g : readNatField? prog.tags m5 (.ptr gw4.gzBid 0) "gz_state" "size" = some sz := by
    rw [hbid, readNatField?_congr_block prog.tags hgz5]; exact hsz
  obtain ⟨_, _, _, hS6'⟩ := gzww_strm_store h (c' := false) F5 hsz5g hpos hmut6' (by decide) (by decide)
    (fun hc => by cases hc)
  have hni6 : readField? prog.tags m6 (.ptr gw4.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)) := by
    rw [hS6' "next_in" _ (by gz_schema_field_tac) (Or.inl (by decide)), hbid, readField?_congr_block prog.tags hgz5]
    exact hni
  have hcl6 : ∀ ib' blk, gw4.in? = some ib' → m5.blocks ib' = some blk →
      ∃ nextIn availIn,
        readField? prog.tags m6 (.ptr gw4.gzBid 136) "z_stream_s" "next_in" = some nextIn ∧
        readNatField? prog.tags m6 (.ptr gw4.gzBid 136) "z_stream_s" "avail_in" = some availIn ∧
        ((availIn = 0 ∧ (nextIn = .null ∨ ∃ o' ≤ 2 * sz, nextIn = .ptr ib' (Int64.ofNat o'))) ∨
         (∃ o' : Nat, nextIn = .ptr ib' (Int64.ofNat o') ∧ o' + availIn ≤ 2 * sz ∧
           ∀ j < availIn, ∃ u : UInt8, blk.bytes (o' + j) = .byte u)) := by
    intro ib' blk hib' hb'
    rw [hinw] at hib'; cases hib'
    rw [hb5] at hb'; cases hb'
    exact ⟨_, _, hni6, by rw [hbid]; exact hav6, Or.inr ⟨o, rfl, by omega, hby5⟩⟩
  obtain ⟨F6, hG6, hX6, _⟩ := gzww_strm_store h (c' := true) F5 hsz5g hpos hmut6' (by decide) (by decide)
    (fun _ => hcl6)
  -- state->x.pos++;
  have hinv6 := F6.1.2.2.2.2.2.1
  have hgzb6 := hinv6.2.1
  obtain ⟨_, _, ⟨_, _, _, hpath6⟩, _⟩ := id hinv6
  rw [hbid] at hgzb6 hpath6
  have hp5 : readIntField? prog.tags m5 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos := by
    rw [readIntField?_congr_block prog.tags hgz5]; exact hxr
  have hp6 : readIntField? prog.tags m6 (.ptr gw4.gzBid 0) "gzFile_s" "pos" = some xPos := by
    unfold readIntField? at hp5 ⊢; rw [hX6 "pos" (Or.inr (Or.inr rfl)), hbid]; exact hp5
  have hsz6 : readNatField? prog.tags m6 (.ptr gw4.gzBid 0) "gz_state" "size" = some sz := by
    unfold readNatField? at hsz5g ⊢; rw [hG6 "size" _ (by gz_schema_field_tac) (by decide)]; exact hsz5g
  have hsk6 : readIntField? prog.tags m6 (.ptr gw4.gzBid 0) "gz_state" "skip" = some 0 := by
    unfold readIntField? at hsk ⊢
    rw [hG6 "skip" _ (by gz_schema_field_tac) (by decide), hbid, readField?_congr_block prog.tags hgz5]; exact hsk
  have hp6' : readIntField? prog.tags m6 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos := by rw [← hbid]; exact hp6
  obtain ⟨hxp_lo, hxp_hi, -⟩ := readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl hp6'
  have hsx6 : StructAt prog.tags m6 gw.gzBid 0 gzFileSchema true
      (FieldVals.empty.set "pos" (.int .i64 (BitVec.ofInt 64 xPos))) :=
    (by simpa using gzState_x_member (gzState_to_structAt_empty h hgzb6 hpath6) hok_x :
      StructAt prog.tags m6 gw.gzBid 0 gzFileSchema true FieldVals.empty).withField
      (by gz_schema_field_tac) (readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl hp6').2.2
  have hpi : (BitVec.ofInt 64 xPos).toInt = xPos := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine gzwa_incDec_gzFile h rfl (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) hsx6
    (by vc_field_vals_tac) rfl (fun hQ => gzwa_vcBinary_i64_add_one rfl (by
      unfold IntKind.inRange IntKind.minVal IntKind.maxVal
      rw [hpi]; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      omega) hQ) (@vst_int _ _ ⟨rfl⟩ _) (fun m7 _ hs7 hmut7 => ?_)
  have e0 : (Int64.toInt 0).toNat = 0 := by decide
  rw [e0] at hmut7
  have hmut7' : MemMutRange m6 m7 gw4.gzBid 16 24 := by rw [hbid]; exact hmut7
  have hp7 : readIntField? prog.tags m7 (.ptr gw4.gzBid 0) "gzFile_s" "pos" = some (xPos + 1) := by
    unfold readIntField?
    rw [hbid, gzwa_sARF7 hs7 rfl (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) (by vc_field_vals_tac)]
    show some (BitVec.ofInt 64 xPos + 1).toInt = some (xPos + 1)
    rw [BitVec.toInt_add, hpi]
    rw [show (1 : BitVec 64).toInt = 1 by decide, Int.bmod_eq_of_le (by omega) (by omega)]
  obtain ⟨F7, hG7, hS7⟩ := gzww_pos_store h (c' := true) F6 hsz6 hpos hmut7' hsk6 hp6 hp7 (by omega) (by omega)
    (fun _ ib' blk hib' hb' => by
      have hm6ib : m6.blocks ib = m5.blocks ib := hmut6'.2.1 ib (Ne.symm hgz_ib4)
      exact hcl6 ib' blk hib' (by rw [hinw] at hib'; cases hib'; rw [← hm6ib]; exact hb'))
  have hin6 : readField? prog.tags m6 (.ptr gw4.gzBid 0) "gz_state" "in" = some (.ptr ib 0) := by
    rw [hG6 "in" _ (by gz_schema_field_tac) (by decide), hbid, readField?_congr_block prog.tags hgz5]; exact hin
  have hrest6 : GzwaRest prog.tags m6 gw4.gzBid :=
    gzwa_rest_of_vals hsz6 hin6 hni6 (by rw [hbid]; exact hav6) (Or.inr ⟨o, rfl, by omega⟩)
  have hrest7 : GzwaRest prog.tags m7 gw.gzBid := by
    rw [← hbid]
    exact GzwaRest.of_fields
      (fun fld hf => by rcases hf with rfl | rfl | rfl <;> exact hG7 _ _ (by gz_schema_field_tac) (by decide))
      (fun fld hf => by rcases hf with rfl | rfl <;> exact hS7 _ _ (by gz_schema_field_tac)) hrest6
  -- return c & 0xff;
  dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_binary_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  refine ⟨trivial, ?_⟩
  refine vcReturn_int (k := .i32) rfl ?_
  dsimp only [SymState.exitFn, List.map]
  rw [hk']
  exact gzwa_putc_ret hpre hk hslotA ⟨⟨_, rfl⟩, Or.inr ⟨gw.gzBid, rfl, fun gw0 hb0 hi0 => by
    cases gzWitness_eq_of_inv hb0 hi0 hinvA; exact ⟨_, F7, hrest7⟩⟩⟩

end Zlib.Proof.GzwriteApi
