import Zlib.Proof.Deflate.Stored.Body.B1

/-!
# `deflate_stored` segment 2b-ii: statements 12-15, the stored-block length bytes
`s->pending_buf[s->pending - c] = (Bytef)e;` (`Zlib.Proof.DeflateStoredBodyB2`)

The mid-state `DsMidB2` is "relaxed": it records the four raw `writeVal` steps on `pending_buf`;
the invariant is re-established by the consumer (`DsBodyB3VC`, after `flush_pending`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

def dsBytefTy : CTy := .typedef "Bytef" (.typedef "Byte" (.int .u8))

theorem ds_int64_ofNat_eq_ofInt (n : Nat) : Int64.ofNat n = Int64.ofInt (n : Int) :=
  congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 n).symm

theorem ds_evalPtrAdd_u8 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {blk : Block} {el : CTy} {o : Nat} {d : Int}
    (hb : m.blocks b = some blk) (hel : el.unqual = .int .u8) (ho : o ≤ blk.size)
    (h0 : 0 ≤ (o : Int) + d) (h1 : (o : Int) + d ≤ (blk.size : Int)) :
    Sem.evalPtrAdd cfg tags m (.ptr b (Int64.ofNat o)) el d =
      some (.ptr b (Int64.ofNat ((o : Int) + d).toNat)) := by
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hsz_ty : sizeofTy tags el = 1 := by rw [← sizeofTy_unqual, hel, sizeofTy_int]; decide
  have hmax : max (1 : Int) (sizeofTy tags el : Int) = 1 := by rw [hsz_ty]; rfl
  have hoff := int64_ofNat_toInt_dw (n := o) (by omega)
  unfold Sem.evalPtrAdd
  by_cases hz : (d == 0 && cfg.allowAddZeroAny) = true
  · have hd : d = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hz; exact hz.1
    subst hd
    simp only [hz, ↓reduceIte, Int.add_zero, Int.toNat_natCast]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    rw [hmax, hoff]
    have h2 : (0 ≤ (o : Int) + d * 1 && (o : Int) + d * 1 ≤ (blk.size : Int)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [hb, h2, Option.bind_eq_bind, Option.bind_some, guard, ↓reduceIte, Option.pure_def]
    rw [ds_int64_ofNat_eq_ofInt, Int.toNat_of_nonneg h0, Int.mul_one]

theorem ds_u64_subc (p c : Nat) (hc : c ≤ p) (h64 : p < 2 ^ 64) (hc64 : c < 2 ^ 31) :
    (vcIntBinOp .sub .u64 (BitVec.ofNat IntKind.u64.bits p) .i32 (BitVec.ofInt IntKind.i32.bits c)).2 =
      (.int .u64 (BitVec.ofNat IntKind.u64.bits (p - c)), .int .u64) := by
  show (Val.int .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u64 (BitVec.ofNat IntKind.u64.bits p)) -
      BitVec.ofInt IntKind.u64.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits c))), CTy.int .u64) = _
  rw [ds_vin_u64_ofNat p h64, ds_vin_i32_ofInt c (by omega) (by omega)]
  congr 2
  apply BitVec.eq_of_toNat_eq
  have e : (2 : Nat) ^ IntKind.u64.bits = 18446744073709551616 := rfl
  rw [BitVec.toNat_sub, BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, e]
  have h64' : p < 18446744073709551616 := h64
  omega

theorem ds_s_u64_sub (x : BitVec IntKind.u64.bits) (y : BitVec IntKind.i32.bits) :
    (vcIntBinOp .sub .u64 x .i32 y).1 := fun hc => absurd hc (by decide)

theorem dsEval_cast_ty {prog cfg contracts baseEnv} {s : SymState} {e : CExpr}
    {k : IntKind} {a : BitVec k.bits} {t target : CTy} {tk : IntKind}
    (htg : target.unqual = .int tk)
    (h : DsEval prog cfg contracts baseEnv s e (.int k a) t) :
    DsEval prog cfg contracts baseEnv s (.cast target e) (ofIntCast tk (valIntNum k a)) target := by
  obtain ⟨r, stk, m, os⟩ := s
  unfold DsEval at h ⊢
  rw [vcExprR_cast_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv, ht⟩ => ?_) h
  subst hs hmv hmh hv ht
  unfold vcCast vcPureCast?
  simp only [htg]
  dsimp only [CTy.unqual, CTy.intKind?, CTy.isVoid]
  simp only [Bool.false_eq_true, ↓reduceIte, and_self]

theorem dsEval_unary_int {prog cfg contracts baseEnv} {s : SymState} {op : UnOp} {e : CExpr}
    {k : IntKind} {a : BitVec k.bits} {t : CTy}
    (h : DsEval prog cfg contracts baseEnv s e (.int k a) t) (hside : (vcIntUnOp op k a).1) :
    DsEval prog cfg contracts baseEnv s (.unary op e) (vcIntUnOp op k a).2.1 (vcIntUnOp op k a).2.2 := by
  obtain ⟨r, stk, m, os⟩ := s
  unfold DsEval at h ⊢
  rw [vcExprR_unary_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv, ht⟩ => ?_) h
  subst hs hmv hmh hv ht
  exact ⟨hside, rfl, rfl, rfl, rfl, rfl⟩

/-- `s->pending_buf[s->pending - c] = (Bytef)e;` with `e` pure. -/
theorem ds_pbuf_write_stmt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {cfg contracts baseEnv retTy} {r : RegEnv} {stk : Env} {m : Mem}
    {os : OSState} {stBid pb : BlockId} {blk : Block} {p c : Nat} {e : CExpr} {k : IntKind}
    {a : BitVec k.bits} {t : CTy} {Kc : ContPost}
    (hsr : r.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hpb : readField? prog.tags m (.ptr stBid 0) "internal_state" "pending_buf" = some (.ptr pb 0))
    (hpd : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "pending" = some p)
    (hblk : m.blocks pb = some blk) (hrw : blk.perm = .rw) (hsz : p ≤ blk.size)
    (hc1 : 1 ≤ c) (hcp : c ≤ p) (hc31 : c < 2 ^ 31)
    (he : DsEval prog cfg contracts baseEnv (SymState.mk r stk m os) e (.int k a) t)
    (hk : ∀ m' (x : BitVec IntKind.u8.bits),
      Sem.writeVal m pb (Int64.ofNat (p - c)) dsBytefTy (.int .u8 x) = some m' →
      Kc.normal (SymState.mk r stk m' os)) :
    vcStmtGen true prog cfg contracts baseEnv retTy Kc (SymState.mk r stk m os)
      (.expr (.assign .eq (.index ((CExpr.var "s").arrow "pending_buf")
        (.binary .sub ((CExpr.var "s").arrow "pending") (.lit c))) (.cast dsBytefTy e))) := by
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨hp64, hpd_rf⟩ := ds_rf_u64 hok rfl (by deflate_schema_field_tac) rfl hpd
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_index_mk, vcExprL_index_mk]
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hpb ?_
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv, ht⟩ => ?_)
    (dsEval_bin (op := .sub) (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac)
      (by decide) hpd_rf) (dsEval_lit (n := (c : Int))) rfl rfl (ds_s_u64_sub _ _)
      (ds_u64_subc p c hcp hp64 hc31) (prog := prog) (cfg := cfg) (contracts := contracts) (baseEnv := baseEnv)
      (s := SymState.mk r stk m os))
  subst hs hmv hmh hv ht
  dsimp only [FieldDesc.ty, CTy.decay, CTy.unqual, Sem.valAsInt?]
  have hidx : ((BitVec.ofNat IntKind.u64.bits (p - c)).toNat : Int) = ((p - c : Nat) : Int) := by
    have e : (2 : Nat) ^ IntKind.u64.bits = 18446744073709551616 := rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [e]; omega)]
  simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, hidx]
  rw [show (Val.ptr pb 0) = Val.ptr pb (Int64.ofNat 0) from rfl,
    ds_evalPtrAdd_u8 hblk rfl (Nat.zero_le _) (by omega) (by omega)]
  dsimp only
  simp only [show isAggTy (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  have hoff : (Int64.ofNat ((0 : Nat) + ((p - c : Nat) : Int)).toNat) = Int64.ofNat (p - c) := by
    congr 1; omega
  rw [hoff]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv, ht⟩ => ?_)
    (dsEval_cast_ty (target := dsBytefTy) (tk := .u8) rfl he)
  subst hs hmv hmh hv ht
  unfold vcAssignPlaceFinish
  refine ⟨⟨blk, hblk⟩, fun q hq => absurd hq List.not_mem_nil, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_of_pure rfl ⟨⟨_, rfl⟩, ?_⟩
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hto := int64_ofNat_toInt_dw (n := p - c) (by omega)
  obtain ⟨m', hm'⟩ := writeVal_int_some (ty := dsBytefTy) (k := .u8)
    (v := ofIntCast .u8 (valIntNum .u8 (BitVec.ofInt IntKind.u8.bits (valIntNum k a)))) rfl rfl hblk hrw
    (isAligned_one (by rw [hto]; omega))
    (inBounds_iff.mpr ⟨by rw [hto]; omega, by
      rw [hto]; show ((p - c : Nat) : Int).toNat + 1 ≤ blk.size; simp only [Int.toNat_natCast]; omega⟩)
    (valAsInt?_eq_int .u8 _)
  have hm2 := hm'
  unfold dsBytefTy at hm2
  rw [hm2]
  exact hk m' _ hm'

end Zlib.Proof

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

def dsPbufWrite (c : Int) (e : CExpr) : AnnStmt :=
  .expr (.assign .eq (.index ((CExpr.var "s").arrow "pending_buf")
    (.binary .sub ((CExpr.var "s").arrow "pending") (.lit c))) (.cast dsBytefTy e))

theorem dsBodyB2_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    (dsBodyB prog gEnv m0 os0).drop 1 =
      dsPbufWrite 4 (.var "len") :: dsPbufWrite 3 (CExpr.binary .shr (.var "len") (.lit 8)).paren ::
      dsPbufWrite 2 (.unary .bitNot (.var "len")) ::
      dsPbufWrite 1 (CExpr.binary .shr (.unary .bitNot (.var "len")) (.lit 8)).paren ::
      (dsBodyB prog gEnv m0 os0).drop 5 := rfl

/-- State after statement 15: a `DsMidB1` state `s2` followed by four `u8` writes into `pending_buf`
at `pending - 4 .. pending - 1` (registers unchanged). -/
def DsMidB2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat)
    (s3 : SymState) : Prop :=
  ∃ s2 : SymState, DsMidB1 prog gEnv m0 os0 s0 n s2 ∧
    s3.regs = s2.regs ∧ s3.stack = s2.stack ∧ s3.os = s2.os ∧
    ∃ (stBid pb : BlockId) (p : Nat) (m1 m2 m3 : Mem) (x1 x2 x3 x4 : BitVec IntKind.u8.bits),
      s2.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) ∧
      readField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "pending_buf" = some (.ptr pb 0) ∧
      readNatField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "pending" = some p ∧ 4 ≤ p ∧
      Sem.writeVal s2.mem pb (Int64.ofNat (p - 4)) dsBytefTy (.int .u8 x1) = some m1 ∧
      Sem.writeVal m1 pb (Int64.ofNat (p - 3)) dsBytefTy (.int .u8 x2) = some m2 ∧
      Sem.writeVal m2 pb (Int64.ofNat (p - 2)) dsBytefTy (.int .u8 x3) = some m3 ∧
      Sem.writeVal m3 pb (Int64.ofNat (p - 1)) dsBytefTy (.int .u8 x4) = some s3.mem

/-- Obligation (segment 2b-iii): statements 16-18 (`flush_pending`, the two copies) from a `DsMidB2` state. -/
def DsBodyB3VC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s3 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsMidB2 prog gEnv m0 os0 s0 n s3 →
    (∀ s4, s4.regs.length = s3.regs.length → s4.stack.length = s3.stack.length →
      StoredIterEnd prog gEnv m0 os0 s0 n s4 → K.normal s4) →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      K s3 ((dsBodyB prog gEnv m0 os0).drop 5)

theorem ds_writeVal_meta {m m' : Mem} {b b' : BlockId} {off : Int64} {ty : CTy} {v : Val} {blk : Block}
    (hb : m.blocks b = some blk) (h : Sem.writeVal m b off ty v = some m') :
    (b' ≠ b → m'.blocks b' = m.blocks b') ∧
    ∃ blk', m'.blocks b = some blk' ∧ blk'.perm = blk.perm ∧ blk'.size = blk.size := by
  refine ⟨fun hne => writeVal_blocks_ne h hne, ?_⟩
  obtain ⟨_, _, hb'⟩ := writeVal_blocks_eq hb h
  exact ⟨_, hb', rfl, rfl⟩

theorem dsBodyB2VC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hB3 : DsBodyB3VC h userExt) : DsBodyB2VC h userExt := by
  intro K s0 s2 n stBid flush mb used hr0 hs0 hent hmid hN hR
  obtain ⟨r, stk, m, os⟩ := s2
  have hmid0 := hmid
  obtain ⟨sh, hmidA, hreq, hstq, stB', sl, lastv, hsS, hlastS, hsl, hpost⟩ := hmid0
  obtain ⟨⟨_, _, _, sPtr, bufPtr, storedLen, lst, strmPtr, dw, pend, bv, pend', hargs, hsp, _, hinv', _, _, r_pd',
    _, _, h4, _⟩, _⟩ := hpost
  subst hsp
  have est : dw.stBid = stB' := by
    have := congrArg List.head? hargs
    simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at this
    exact this.symm
  have core := hinv'.1
  rcases core.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po, pd, _, _, _, _, _, _, _, _, pblk,
      _, _, r3, _, r5, _, _, _, _, _, _, _, _, _, _, _, _, _, _, k6, _, _, _, _, _, _, pb1, _, pb3, pb4, _⟩
  have epd : pd = pend' := Option.some.inj (r5.symm.trans r_pd')
  subst epd
  simp only at hreq hstq
  subst hreq hstq
  have hsr : sh.regs.lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) := est ▸ hsS
  obtain ⟨_, _, _, _, _, _, _, len, _, _, _, _, _, _, _, _, _, _, _, _, _, hlen, _⟩ := hmidA
  rw [dsBodyB2_shape]
  rw [vcStmtListGen_cons_mk]
  unfold dsPbufWrite
  refine ds_pbuf_write_stmt h (c := 4) hsr r3 r5 pb1 pb3 (by omega) (by decide) (by omega) (by decide)
    (dsEval_var_mk hlen rfl Val.noConfusion) (fun m1 x1 hw1 => ?_)
  have hnd := core.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hspb : dw.stBid ≠ dw.pbufBid := hnd.1.2.2.2
  obtain ⟨hne1, blk1, hb1, hp1, hs1⟩ := ds_writeVal_meta pb1 hw1
  have hst1 := hne1 hspb
  dsimp only
  rw [vcStmtListGen_cons_mk]
  refine ds_pbuf_write_stmt h (c := 3) hsr ((readField?_congr_block _ hst1).trans r3)
    ((readNatField?_congr_block _ hst1).trans r5) hb1 (hp1.trans pb3) (by omega) (by decide) (by omega) (by decide)
    (dsEval_paren (dsEval_binary_int (op := .shr) (dsEval_var_mk hlen rfl Val.noConfusion) (dsEval_lit (n := 8))
      rfl rfl (by exact (⟨by decide, by decide⟩ : (0 : Int) ≤ valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 8) ∧
        valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 8) < ((IntKind.u32.promote).bits : Int)))))
    (fun m2 x2 hw2 => ?_)
  obtain ⟨hne2, blk2, hb2, hp2, hs2⟩ := ds_writeVal_meta hb1 hw2
  have hst2 := (hne2 hspb).trans hst1
  dsimp only
  rw [vcStmtListGen_cons_mk]
  refine ds_pbuf_write_stmt h (c := 2) hsr ((readField?_congr_block _ hst2).trans r3)
    ((readNatField?_congr_block _ hst2).trans r5) hb2 (hp2.trans (hp1.trans pb3)) (by omega) (by decide)
    (by omega) (by decide)
    (dsEval_unary_int (op := .bitNot) (dsEval_var_mk hlen rfl Val.noConfusion) trivial)
    (fun m3 x3 hw3 => ?_)
  obtain ⟨hne3, blk3, hb3, hp3, hs3⟩ := ds_writeVal_meta hb2 hw3
  have hst3 := (hne3 hspb).trans hst2
  dsimp only
  have hd5 : (dsBodyB prog gEnv m0 os0).drop 5 =
      (dsBodyB prog gEnv m0 os0).getD 5 .nop :: (dsBodyB prog gEnv m0 os0).drop 6 := rfl
  rw [hd5, vcStmtListGen_cons_mk, ← hd5]
  refine ds_pbuf_write_stmt h (c := 1) hsr ((readField?_congr_block _ hst3).trans r3)
    ((readNatField?_congr_block _ hst3).trans r5) hb3 (hp3.trans (hp2.trans (hp1.trans pb3))) (by omega)
    (by decide) (by omega) (by decide)
    (dsEval_paren (dsEval_binary_int (op := .shr)
      (dsEval_unary_int (op := .bitNot) (dsEval_var_mk hlen rfl Val.noConfusion) trivial) (dsEval_lit (n := 8))
      rfl rfl (by exact (⟨by decide, by decide⟩ : (0 : Int) ≤ valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 8) ∧
        valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 8) < ((IntKind.u32.promote.promote).bits : Int)))))
    (fun m4 x4 hw4 => ?_)
  dsimp only
  exact hB3 K s0 _ n stBid flush mb used hr0 hs0 hent
    ⟨_, hmid, rfl, rfl, rfl, dw.stBid, dw.pbufBid, pd, m1, m2, m3, x1, x2, x3, x4, hsr, r3, r5, by omega,
      hw1, hw2, hw3, hw4⟩ hN hR

end Zlib.Proof
