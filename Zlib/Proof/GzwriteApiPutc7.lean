import Zlib.Proof.GzwriteApiPutc6
import Zlib.Proof.GzreadPubUngetc12
import Zlib.Proof.GzwriteWrSmallC
import Zlib.Proof.GzwriteZeroAfterComp
import Zlib.Proof.GzwriteZeroCompPre

/-! # `gzputc`, the fast path (`Zlib.Proof.GzwriteApiPutc7`)

`state->in[have] = (unsigned char)c; strm->avail_in++; state->x.pos++; return c & 0xff;` with
`have = o + a < size` and `x.pos < GZ_OFF_MAX`, `skip = 0`: three local write steps
(`gzww_in_bytes_step`, `gzww_strm_store`, `gzww_pos_store`). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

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

theorem gzwa_putc_store_probe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
  have F5 := gzww_in_bytes_step F hinw hmut5'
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
      have : o = o' := by exact_mod_cast e2.symm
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
      simp [Mem.encodeInt, IntKind.bytes, IntKind.bits]
  done

end Zlib.Proof.GzwriteApi
