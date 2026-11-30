import Zlib.Proof.Deflate.Blocks.LazyEnv
import Zlib.Proof.Deflate.Blocks.HuffRest
import Zlib.Proof.Deflate.Blocks.FieldOps
import Zlib.Proof.Deflate.Blocks.HuffTallyVC

/-!
# VC of the `FLUSH_BLOCK_ONLY(s, last)` statements (`Zlib.Proof.DeflateBlocksFlushVC`)

Pure VC traversal of `_tr_flush_block(s, ..., (ulg)((long)s->strstart - s->block_start), last);
s->block_start = s->strstart; flush_pending(s->strm);`, with the callee preconditions as hypotheses.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

def charfPtrTy : CTy := (CTy.typedef "charf" (CTy.int IntKind.i8)).ptr

def fbTfbCall (lastV : Int) : CExpr :=
  (CExpr.var "_tr_flush_block").call
    [CExpr.var "s",
      ((CExpr.binary BinOp.ge ((CExpr.var "s").arrow "block_start")
              (CExpr.lit (Int.ofNat 0) IntKind.i64 LitSuffix.L)).cond
          (CExpr.cast charfPtrTy
            (((CExpr.var "s").arrow "window").index
                (CExpr.cast (CTy.int IntKind.u32) ((CExpr.var "s").arrow "block_start"))).addrOf)
          (CExpr.cast charfPtrTy (CExpr.lit (Int.ofNat 0)))).paren,
      CExpr.cast (CTy.typedef "ulg" (CTy.int IntKind.u64))
        (CExpr.binary BinOp.sub (CExpr.cast (CTy.int IntKind.i64) ((CExpr.var "s").arrow "strstart"))
            ((CExpr.var "s").arrow "block_start")).paren,
      (CExpr.lit lastV).paren]

def fbOnlyList (lastV : Int) : List AnnStmt :=
  [.expr (fbTfbCall lastV),
   .expr (CExpr.assign AssignOp.eq ((CExpr.var "s").arrow "block_start") ((CExpr.var "s").arrow "strstart")),
   .expr ((CExpr.var "flush_pending").call [(CExpr.var "s").arrow "strm"])]

theorem readVal_int_inv_unqual_fb {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {ik : IntKind} {val : Val}
    (hty : ty.unqual = .int ik)
    (hrd : Sem.readVal tags m b off ty = some val) :
    ∃ bv : BitVec ik.bits, val = .int ik bv := by
  unfold Sem.readVal at hrd
  rw [hty] at hrd
  dsimp only [CTy.intKind?, CTy.unqual] at hrd
  cases hb : m.blocks b with
  | none => rw [hb] at hrd; cases hrd
  | some blk =>
    rw [hb] at hrd; dsimp only [bind, Option.bind] at hrd
    cases hal : Mem.isAligned blk off ik.align with
    | false => rw [hal] at hrd; simp [guard] at hrd
    | true =>
      rw [hal] at hrd; simp only [guard_true] at hrd
      cases hrb : m.readBytes b off ik.bytes with
      | none => rw [hrb] at hrd; cases hrd
      | some bs =>
        rw [hrb] at hrd; dsimp only [bind, Option.bind] at hrd
        cases hdec : Mem.decodeInt ik bs with
        | none => rw [hdec] at hrd; cases hrd
        | some bv =>
          rw [hdec] at hrd; simp only [pure, Pure.pure, Option.some.injEq] at hrd
          exact ⟨bv, hrd.symm⟩

theorem readField?_i64_of_readIntField?_fb {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {z : Int}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd) (hfty : fd.ty.unqual = .int .i64)
    (hri : readIntField? tags m (.ptr b off) stTag fld = some z) :
    readField? tags m (.ptr b off) stTag fld = some (.int .i64 (BitVec.ofInt 64 z)) ∧
      -2 ^ 63 ≤ z ∧ z < 2 ^ 63 := by
  unfold readIntField? at hri
  cases hrf : readField? tags m (.ptr b off) stTag fld with
  | none => simp [hrf] at hri
  | some val =>
    have hrd := readVal_of_readField?_schema hok hty hf hrf
    obtain ⟨bv, rfl⟩ := readVal_int_inv_unqual_fb hfty hrd
    simp only [hrf, bind, Option.bind, Option.some.injEq] at hri
    subst hri
    refine ⟨?_, by simpa [IntKind.bits] using BitVec.le_toInt (x := bv),
      by simpa [IntKind.bits] using BitVec.toInt_lt (x := bv)⟩
    congr 2; exact (BitVec.ofInt_toInt (x := bv)).symm

theorem i64_rt_fb {z : Int} (h1 : -2 ^ 63 ≤ z) (h2 : z < 2 ^ 63) :
    valIntNum .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum IntKind.i64 (BitVec.ofInt 64 z))) = z := by
  show (BitVec.ofInt 64 (BitVec.ofInt 64 z).toInt).toInt = z
  rw [BitVec.ofInt_toInt, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem i64_val_fb {z : Int} (h1 : -2 ^ 63 ≤ z) (h2 : z < 2 ^ 63) :
    valIntNum .i64 (BitVec.ofInt 64 z) = z := by
  show (BitVec.ofInt 64 z).toInt = z
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem i64_val_fb' {z : Int} (h1 : -2 ^ 63 ≤ z) (h2 : z < 2 ^ 63) :
    valIntNum .i64 (BitVec.ofInt IntKind.i64.bits z) = z := i64_val_fb h1 h2

theorem i64_inRange_fb {z : Int} (h1 : -2 ^ 63 ≤ z) (h2 : z < 2 ^ 63) : IntKind.i64.inRange z = true := by
  simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem bv64_ofInt_sub_fb (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  apply BitVec.eq_of_toInt_eq
  first
  | simp only [BitVec.toInt_sub, BitVec.toInt_ofInt, Int.bmod_sub_bmod, Int.sub_bmod_bmod]
  | (rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
     simp [Int.bmod_sub_bmod, Int.sub_bmod_bmod])

theorem fbRestArgs_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid : BlockId} {bs : Int} {ss : Nat} {lastV : Int}
    {done : List (Val × CTy)} {K : SymState → List (Val × CTy) → Prop}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hbs : readIntField? prog.tags m (.ptr stBid 0) "internal_state" "block_start" = some bs)
    (hbs0 : bs ≤ ss) (hlen32 : (ss : Int) - bs < 2 ^ 32)
    (hss : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hk : ∀ (storedLen : BitVec IntKind.u64.bits), (storedLen.toNat : Int) = (ss : Int) - bs →
      K { regs := r, stack := [], mem := m, os := os }
        (done ++ [(.int .u64 storedLen, .typedef "ulg" (.int .u64))] ++ [(.int .i32 (BitVec.ofInt 32 lastV), .int .i32)])) :
    vcCallArgs prog zlibPointerConfig contracts gEnv { regs := r, stack := [], mem := m, os := os } [] []
      [CExpr.cast (CTy.typedef "ulg" (CTy.int IntKind.u64))
        (CExpr.binary BinOp.sub (CExpr.cast (CTy.int IntKind.i64) ((CExpr.var "s").arrow "strstart"))
            ((CExpr.var "s").arrow "block_start")).paren,
        (CExpr.lit lastV).paren] done K := by
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨hbs_rf, hbs1, hbs2⟩ := readField?_i64_of_readIntField?_fb hok rfl (by deflate_schema_field_tac) rfl hbs
  obtain ⟨hss32, hss_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hss
  rw [vcCallArgs_cons_mk, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_cast_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hss_rf ?_
  dsimp only
  have hssv : valIntNum .u32 (BitVec.ofNat IntKind.u32.bits ss) = ss := by
    simp [valIntNum, IntKind.signed, Nat.mod_eq_of_lt hss32]
  refine vcCast_of_pure (rv := .int .i64 (BitVec.ofInt 64 (ss : Int)))
    (by show some (Sem.ofIntCast .i64 (valIntNum .u32 (BitVec.ofNat IntKind.u32.bits ss))) = _; rw [hssv]; rfl) ?_
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hbs_rf ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.i64.usualArith .i64 = .i64 from rfl]
  simp only [i64_val_fb hbs1 hbs2, i64_val_fb (z := (ss : Int)) (by omega) (by omega)]
  simp only [i64_val_fb' hbs1 hbs2, i64_val_fb' (z := (ss : Int)) (by omega) (by omega)]
  have hsub1 : -2 ^ 63 ≤ (ss : Int) - bs := by omega
  have hsub2 : (ss : Int) - bs < 2 ^ 63 := by omega
  refine ⟨fun _ => i64_inRange_fb (by first | exact hsub1 | (rw [hssv]; exact hsub1) | simpa [valIntNum, IntKind.signed] using hsub1)
    (by first | exact hsub2 | (rw [hssv]; exact hsub2) | simpa [valIntNum, IntKind.signed] using hsub2), ?_⟩
  refine vcCast_of_pure (rv := .int .u64 (BitVec.ofInt 64 ((ss : Int) - bs))) ?_ ?_
  · simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, Bool.false_eq_true, ↓reduceIte]
    show some (Val.int IntKind.u64 (BitVec.ofInt 64 (BitVec.ofInt 64 (ss : Int) - BitVec.ofInt 64 bs).toInt)) = _
    rw [BitVec.ofInt_toInt, bv64_ofInt_sub_fb]
  rw [vcCallArgs_cons_mk, vcExprR_paren_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
  refine hk _ ?_
  have e : ((BitVec.ofInt 64 ((ss : Int) - bs)).toNat : Int) = (ss : Int) - bs := by
    rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),
      Int.emod_eq_of_lt (by omega) (by omega)]
  exact e

theorem fbTfb_coerce (m : Mem) (v : Val) (hv : v = .null ∨ ∃ b o, v = .ptr b o) (stBid : BlockId)
    (sl : BitVec IntKind.u64.bits) (lastV : Int) :
    Sem.coerceCallArgs m (Zlib.Trees.treesTU_fn__tr_flush_block.params.map (·.ty))
      Zlib.Trees.treesTU_fn__tr_flush_block.variadic
      ([] ++ [(Val.ptr stBid 0, huffSPtrTy.decay)] ++ [(v, charfPtrTy)] ++
        [(.int .u64 sl, .typedef "ulg" (.int .u64))] ++ [(.int .i32 (BitVec.ofInt 32 lastV), .int .i32)]) =
      some [.ptr stBid 0, v, .int .u64 sl, .int .i32 (BitVec.ofInt 32 lastV)] := by
  simp only [List.nil_append, List.cons_append]
  refine coerceCallArgs_cons_nonvariadic (ValScalarTyped.castVal_self m ?_)
    (coerceCallArgs_cons_nonvariadic (ValScalarTyped.castVal_self m ?_)
      (coerceCallArgs_cons_nonvariadic (ValScalarTyped.castVal_self m ?_)
        (coerceCallArgs_cons_nonvariadic (ValScalarTyped.castVal_self m ?_) (coerceCallArgs_nil m))))
  · unfold ValScalarTyped; exact Or.inr ⟨_, _, rfl⟩
  · unfold ValScalarTyped; rcases hv with rfl | ⟨b, o, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, rfl⟩
  · unfold ValScalarTyped; exact ⟨_, rfl⟩
  · unfold ValScalarTyped; exact ⟨_, rfl⟩

theorem fbTfbCall_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    {ffw : FillWindowSpec2 prog gEnv m0 os0 userExt} {ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt}
    {ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt} {flm : LongestMatchSpecB prog gEnv m0 os0 userExt}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid winBid : BlockId} {bs : Int} {ss : Nat} {lastV : Int}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hreg : r.lookup "_tr_flush_block" = none)
    (hbs : readIntField? prog.tags m (.ptr stBid 0) "internal_state" "block_start" = some bs)
    (hbs0 : bs ≤ ss) (hlen32 : (ss : Int) - bs < 2 ^ 32)
    (hwin : readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr winBid 0))
    (hss : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hwb : ∃ wblk, m.blocks winBid = some wblk ∧ (0 ≤ bs → bs ≤ (wblk.size : Int)))
    (hk : ∀ (bufPtr : Val) (storedLen : BitVec IntKind.u64.bits),
      (bufPtr = .null ∨ (0 ≤ bs ∧ bufPtr = .ptr winBid (Int64.ofInt bs))) →
      (storedLen.toNat : Int) = (ss : Int) - bs →
      TrFlushBlockPre prog gEnv m0 os0 m os
        [.ptr stBid 0, bufPtr, .int .u64 storedLen, .int .i32 (BitVec.ofInt 32 lastV)] ∧
      ∀ m1 os1, FrozenTrFlushBlockPost prog gEnv m0 os0 m os
        [.ptr stBid 0, bufPtr, .int .u64 storedLen, .int .i32 (BitVec.ofInt 32 lastV)] .void m1 os1 →
        K { regs := r, stack := [], mem := m1, os := os1 } [] []) :
    vcExprDiscard prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv
      { regs := r, stack := [], mem := m, os := os } [] [] (fbTfbCall lastV) K := by
  have hok := internalStateLayoutOK_of_init h
  have hsym : ftfb.spec.sym = "_tr_flush_block" := ftfb.sym_eq
  have hctr : (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts "_tr_flush_block" =
      some ftfb.spec.toCallContract := by
    dsimp only [deflateBlocksSpecEnv]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [ffp.sym_eq]; decide), ← hsym,
      Zlib.Proof.SpecEnv.insert_self]; rfl
  unfold fbTfbCall
  rw [vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base hreg rfl (by decide) (by decide) h.prog_fnProtos__tr_flush_block ?_
  dsimp only [CTy.unqual]; rw [hctr]; dsimp only [CallSpec.toCallContract]
  refine ⟨hsym, ftfb.retTy_eq.symm, by rw [ftfb.paramTys_eq], ftfb.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hs_r, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_paren_mk, vcExprR_cond_mk, vcExprR_binary_mk]
  obtain ⟨hbs_rf, hbs1, hbs2⟩ := readField?_i64_of_readIntField?_fb hok rfl (by deflate_schema_field_tac) rfl hbs
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hbs_rf ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.i64.usualArith .i64 = .i64 from rfl]
  have hbs_rt : valIntNum .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum IntKind.i64 (BitVec.ofInt 64 bs))) = bs :=
    i64_rt_fb hbs1 hbs2
  have hz_rt : valIntNum .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum IntKind.i64 (BitVec.ofInt IntKind.i64.bits (Int.ofNat 0)))) = 0 := by
    decide
  refine ⟨trivial, ?_⟩
  rw [hbs_rt, hz_rt]
  have hrest : ∀ v : Val, (v = .null ∨ (0 ≤ bs ∧ v = .ptr winBid (Int64.ofNat bs.toNat))) →
      vcCallArgs prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv
        { regs := r, stack := [], mem := m, os := os } [] []
        [CExpr.cast (CTy.typedef "ulg" (CTy.int IntKind.u64))
          (CExpr.binary BinOp.sub (CExpr.cast (CTy.int IntKind.i64) ((CExpr.var "s").arrow "strstart"))
              ((CExpr.var "s").arrow "block_start")).paren,
          (CExpr.lit lastV).paren]
        ([] ++ [(Val.ptr stBid 0, huffSPtrTy.decay)] ++ [(v, charfPtrTy)]) fun sArgs argVals =>
        match Sem.coerceCallArgs sArgs.mem ftfb.spec.paramTys ftfb.spec.variadic argVals with
        | some coerced =>
          ftfb.spec.pre sArgs.mem sArgs.os coerced ∧
            ∀ (rv : Val) (m' : Mem) (os' : OSState),
              ftfb.spec.post sArgs.mem sArgs.os coerced rv m' os' →
                K { regs := sArgs.regs, stack := sArgs.stack, mem := m', os := os' } [] []
        | none => False := by
    intro v hv
    refine fbRestArgs_vc h hs_r hbs hbs0 hlen32 hss (fun sl hsl => ?_)
    dsimp only
    have hv' : v = .null ∨ ∃ b o, v = .ptr b o := by
      rcases hv with h1 | ⟨_, h1⟩
      · exact Or.inl h1
      · exact Or.inr ⟨_, _, h1⟩
    rw [ftfb.paramTys_eq, ftfb.variadic_eq, fbTfb_coerce m v hv' stBid sl lastV]
    dsimp only
    rw [ftfb.pre_eq]
    obtain ⟨hpre, hpost⟩ := hk v sl (by
      rcases hv with h1 | ⟨h0, h1⟩
      · exact Or.inl h1
      · refine Or.inr ⟨h0, ?_⟩; rw [h1]
        obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
        rw [Int.toNat_natCast]
        first | rfl | simp [Int64.ofInt, Int64.ofNat, BitVec.ofInt_natCast]) hsl
    refine ⟨dbL_tfbPre hpre, fun rv m1 os1 hp => ?_⟩
    rw [ftfb.post_eq] at hp
    replace hp := hp.2 hpre
    have hrv : rv = .void := hp.1.1
    subst hrv
    exact hpost m1 os1 hp
  obtain ⟨hss32, _⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hss
  have hbs32 : bs < 2 ^ 32 := by omega
  by_cases hge : 0 ≤ bs
  · rw [cmpOrd_ge_true hge]
    unfold vcBranch vcTruthy; simp only [↓reduceIte]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcExprR_cast_mk, vcExprR_addrOf_mk, vcExprL_index_mk]
    refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hwin ?_
    rw [vcExprR_cast_mk]
    refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hbs_rf ?_
    refine vcCast_of_pure (rv := .int .u32 (BitVec.ofInt IntKind.u32.bits bs))
      (by show some (Sem.ofIntCast .u32 (valIntNum .i64 (BitVec.ofInt 64 bs))) = _; rw [i64_val_fb hbs1 hbs2]; rfl) ?_
    dsimp only [FieldDesc.ty, CTy.decay, CTy.unqual, Sem.valAsInt?]
    have hidx : (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits bs).toInt
        else ((BitVec.ofInt IntKind.u32.bits bs).toNat : Int)) = bs := by
      show ((BitVec.ofInt 32 bs).toNat : Int) = bs
      rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), Int.emod_eq_of_lt hge (by omega)]
    have hidx4 : (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits bs).toInt
        else Int.ofNat (BitVec.ofInt IntKind.u32.bits bs).toNat) = bs := hidx
    first | rw [hidx] | rw [hidx4]
    obtain ⟨wblk, hwb1, hwb2⟩ := hwb
    have hw2 := hwb2 hge
    rw [show (Val.ptr winBid 0) = Val.ptr winBid (Int64.ofNat 0) from rfl,
      hb_evalPtrAdd_u8 hwb1 rfl (Nat.zero_le _) (by omega) (by omega)]
    dsimp only
    refine vcCast_of_pure rfl ?_
    exact hrest _ (Or.inr ⟨hge, by congr 2; simp⟩)
  · rw [cmpOrd_ge_false hge]
    unfold vcBranch vcTruthy; simp only
    refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
    rw [vcExprR_cast_mk, vcExprR_lit_mk]
    refine vcCast_of_pure (rv := .null) rfl ?_
    exact hrest .null (Or.inl rfl)

theorem fl_state_fb {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {fld : String} {fd : FieldDesc}
    (hf : internalStateSchema.field? fld = some fd) :
    fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld = some (fd.off, fd.ty) := by
  change fieldLayout? prog.tags internalStateSchema.ty fld = _
  rw [h.prog_tags_eq]
  have := internalStateLayoutOK.fieldLayoutSome _ (StructSchema.field?_mem hf).1
  rw [(StructSchema.field?_mem hf).2] at this; exact this

/-- `s->block_start = s->strstart;` -/
theorem vc_assign_blockStart {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {stBid : BlockId} {sblk : Block} {ss : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hlook : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hss : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hsb : m.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hk : ∀ m', BlkMut m m' stBid (fun i => 152 ≤ i ∧ i < 152 + 8) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat 152) (.int .i64) = some (.int .i64 (BitVec.ofInt 64 ss)) →
      K { regs := r, stack := stk, mem := m', os := os } [] [(stBid, Int64.ofNat 152, 8)]) :
    vcExprDiscard prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } [] []
      (.assign .eq (.arrow (.var "s") "block_start") (.arrow (.var "s") "strstart")) K := by
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨hss32, hss_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hss
  have hssv : valIntNum .u32 (BitVec.ofNat IntKind.u32.bits ss) = ss := by
    simp [valIntNum, IntKind.signed, Nat.mod_eq_of_lt hss32]
  rw [vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [huffSPtrTy, CTy.decay, CTy.unqual]
  rw [fl_state_fb h (fd := ⟨"block_start", 152, .int .i64, 8, 8⟩) rfl]; dsimp only
  rw [i64_ofInt_zero_add_bl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  refine vcExprR_arrow_readField?_schema hok hlook (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hss_rf ?_
  unfold vcAssignPlaceFinish
  rw [show sizeofTy prog.tags (.int .i64) = 8 from sizeofTy_int _ .i64]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_of_pure (rv := .int .i64 (BitVec.ofInt IntKind.i64.bits ss))
    (by show some (Sem.ofIntCast .i64 (valIntNum .u32 (BitVec.ofNat IntKind.u32.bits ss))) = _; rw [hssv]; rfl) ?_
  obtain ⟨m', hwr, hbm, hrd1⟩ :=
    writeVal_int_blkMut (tags := prog.tags) (off := 152) (ty := .int .i64)
      (k := .i64) (BitVec.ofInt IntKind.i64.bits ss) rfl rfl hsb hsrw
      (by dsimp [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
      (by decide)
      (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
  change Sem.writeVal m stBid (Int64.ofNat 152) _ _ = some m' at hwr; rw [hwr]; exact ⟨⟨_, rfl⟩, hk m' hbm hrd1⟩

/-- `flush_pending(s->strm);` -/
theorem fbFlushPendingCall_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    {ffw : FillWindowSpec2 prog gEnv m0 os0 userExt} {ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt}
    {ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt} {flm : LongestMatchSpecB prog gEnv m0 os0 userExt}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid sb : BlockId} {soff : Int64}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hreg : r.lookup "flush_pending" = none)
    (hstrm : readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hk : FlushPendingPre2 prog gEnv m0 os0 m os [.ptr sb soff] ∧
      ∀ rv m1 os1, FrozenFlushPendingPost prog gEnv m0 os0 m os [.ptr sb soff] rv m1 os1 →
        K { regs := r, stack := [], mem := m1, os := os1 } [] []) :
    vcExprDiscard prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv
      { regs := r, stack := [], mem := m, os := os } [] []
      ((CExpr.var "flush_pending").call [(CExpr.var "s").arrow "strm"]) K := by
  have hok := internalStateLayoutOK_of_init h
  have hsym : ffp.spec.sym = "flush_pending" := ffp.sym_eq
  have hctr : (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts "flush_pending" =
      some ffp.spec.toCallContract := by
    dsimp only [deflateBlocksSpecEnv]
    rw [SpecEnv.toContracts_apply, ← hsym, Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base hreg rfl (by decide) (by decide) h.prog_fnProtos_flush_pending ?_
  dsimp only [CTy.unqual]; rw [hctr]; dsimp only [CallSpec.toCallContract]
  refine ⟨hsym, ffp.retTy_eq.symm, by rw [ffp.paramTys_eq], ffp.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hstrm ?_
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append]
  have hco : ∀ ty, Sem.coerceCallArgs m ffp.spec.paramTys ffp.spec.variadic [(Val.ptr sb soff, ty)] =
      some [.ptr sb soff] := by
    intro ty; rw [ffp.paramTys_eq, ffp.variadic_eq]
    exact coerceCallArgs_singleton_scalar (by unfold ValScalarTyped; exact Or.inr ⟨_, _, rfl⟩)
  rw [hco]
  dsimp only
  rw [ffp.pre_eq]
  refine ⟨dbL_fpPre hk.1, fun rv m1 os1 hp => ?_⟩
  rw [ffp.post_eq] at hp
  exact hk.2 rv m1 os1 (hp.2 hk.1)

/-- The three statements of `FLUSH_BLOCK_ONLY(s, last)`. -/
theorem fbOnlyList_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    {ffw : FillWindowSpec2 prog gEnv m0 os0 userExt} {ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt}
    {ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt} {flm : LongestMatchSpecB prog gEnv m0 os0 userExt} {K : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid winBid : BlockId} {bs : Int} {ss : Nat} {lastV : Int}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hreg1 : r.lookup "_tr_flush_block" = none) (hreg2 : r.lookup "flush_pending" = none)
    (hbs : readIntField? prog.tags m (.ptr stBid 0) "internal_state" "block_start" = some bs)
    (hbs0 : bs ≤ ss) (hlen32 : (ss : Int) - bs < 2 ^ 32)
    (hwin : readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr winBid 0))
    (hss : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hwb : ∃ wblk, m.blocks winBid = some wblk ∧ (0 ≤ bs → bs ≤ (wblk.size : Int)))
    (hk : ∀ (bufPtr : Val) (storedLen : BitVec IntKind.u64.bits),
      (bufPtr = .null ∨ (0 ≤ bs ∧ bufPtr = .ptr winBid (Int64.ofInt bs))) →
      (storedLen.toNat : Int) = (ss : Int) - bs →
      TrFlushBlockPre prog gEnv m0 os0 m os
        [.ptr stBid 0, bufPtr, .int .u64 storedLen, .int .i32 (BitVec.ofInt 32 lastV)] ∧
      ∀ m1 os1, FrozenTrFlushBlockPost prog gEnv m0 os0 m os
        [.ptr stBid 0, bufPtr, .int .u64 storedLen, .int .i32 (BitVec.ofInt 32 lastV)] .void m1 os1 →
        ∃ sblk1 sb soff, m1.blocks stBid = some sblk1 ∧ sblk1.perm = .rw ∧ 5968 ≤ sblk1.size ∧
          sblk1.baseAddr.toNat % 8 = 0 ∧
          readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
          ∀ m2, BlkMut m1 m2 stBid (fun i => 152 ≤ i ∧ i < 152 + 8) →
            Sem.readVal prog.tags m2 stBid (Int64.ofNat 152) (.int .i64) =
              some (.int .i64 (BitVec.ofInt 64 ss)) →
            readField? prog.tags m2 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
            FlushPendingPre2 prog gEnv m0 os0 m2 os1 [.ptr sb soff] ∧
            ∀ rv m3 os3, FrozenFlushPendingPost prog gEnv m0 os0 m2 os1 [.ptr sb soff] rv m3 os3 →
              K.normal { regs := r, stack := [], mem := m3, os := os3 }) :
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy K
      { regs := r, stack := [], mem := m, os := os } (fbOnlyList lastV) := by
  unfold fbOnlyList
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine fbTfbCall_vc h hs_r hreg1 hbs hbs0 hlen32 hwin hss hwb (fun bufPtr sl hb hsl => ?_)
  obtain ⟨hpre, hpost⟩ := hk bufPtr sl hb hsl
  refine ⟨hpre, fun m1 os1 hp => ?_⟩
  obtain ⟨sblk1, sb, soff, hsb1, hrw1, hsz1, hal1, hss1, hk2⟩ := hpost m1 os1 hp
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vc_assign_blockStart h hs_r hss1 hsb1 hrw1 hsz1 hal1 (fun m2 hbm hrd => ?_)
  dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  obtain ⟨hstrm2, hfpp, hpost2⟩ := hk2 m2 hbm hrd
  exact fbFlushPendingCall_vc h hs_r hreg2 hstrm2 ⟨hfpp, fun rv m3 os3 hp3 => hpost2 rv m3 os3 hp3⟩

theorem readVal_nonAgg_some_blk_fb {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {v : Val}
    (hna : isNonAggRvalTy ty = true)
    (hrd : Sem.readVal tags m b off ty = some v) :
    ∃ blk, m.blocks b = some blk := by
  cases hb : m.blocks b with
  | some blk => exact ⟨blk, rfl⟩
  | none =>
    exfalso
    unfold isNonAggRvalTy at hna
    unfold Sem.readVal Mem.readBytes at hrd
    cases hu : ty.unqual <;> simp [hu, hb, CTy.intKind?, CTy.unqual] at hna hrd

/-- `s->strm->fld` from `readField?` facts. -/
theorem vcExprR_arrow_strm_fb {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mv : List String} {stBid sb : BlockId} {soff : Int64}
    {fld : String} {fd : FieldDesc} {v : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy)) (hnmv : "s" ∉ mv)
    (hstrm : readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hf : zStreamSchema.field? fld = some fd) (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hrf : readField? prog.tags m (.ptr sb soff) "z_stream_s" fld = some v)
    (hk : K v fd.ty.decay { regs := r, stack := stk, mem := m, os := os } mv []) :
    vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv []
      (.arrow (.arrow (.var "s") "strm") fld) K := by
  have hok := internalStateLayoutOK_of_init h
  have hokz := zStreamLayoutOK_of_init h
  have hrd := readVal_of_readField?_schema hokz rfl hf hrf
  obtain ⟨blk, hblk⟩ := readVal_nonAgg_some_blk_fb hnonAgg hrd
  obtain ⟨hmem_fd, hname_fd⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) fld = some (fd.off, fd.ty) := by
    rw [← fieldLayout?_unqual, show (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).unqual = zStreamSchema.ty from rfl,
      ← hname_fd]
    exact hokz.fieldLayoutSome fd hmem_fd
  rw [vcExprR_arrow_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) hnmv rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hstrm ?_
  dsimp only [FieldDesc.ty, CTy.decay, CTy.unqual]
  rw [hfl]; dsimp only
  unfold vcReadHeapPlace
  have hbody :
      isNonAggRvalTy fd.ty ∧
      (∃ blk, m.blocks sb = some blk) ∧
      (∀ p ∈ ([] : List (BlockId × Int64 × Nat)),
        p.1 ≠ sb ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (soff.toInt + fd.off)).toInt ∨
          (Int64.ofInt (soff.toInt + fd.off)).toInt + (sizeofTy prog.tags fd.ty : Int) ≤ p.2.1.toInt) ∧
      match Sem.readVal prog.tags m sb (Int64.ofInt (soff.toInt + fd.off)) fd.ty with
      | some rv => K rv fd.ty.decay { regs := r, stack := stk, mem := m, os := os } mv []
      | none => False :=
    ⟨hnonAgg, ⟨blk, hblk⟩, (fun _ hp => by cases hp), by rw [hrd]; exact hk⟩
  cases htu : fd.ty.unqual with
  | array _ _ => exfalso; simp [isNonAggRvalTy, htu] at hnonAgg
  | _ => exact hbody

theorem vcBranch_one_fb {Kt Kf : Prop} (h : Kt) : vcBranch (.int .i32 1) Kt Kf := by
  unfold vcBranch vcTruthy; exact ⟨fun _ => h, fun hc => False.elim (hc (by decide))⟩

theorem vcBranch_zero_fb {Kt Kf : Prop} (h : Kf) : vcBranch (.int .i32 0) Kt Kf := by
  unfold vcBranch vcTruthy; exact ⟨fun hc => False.elim (hc rfl), fun _ => h⟩

theorem vcBranch_ite_fb {c : Bool} {Kt Kf : Prop} (ht : c = true → Kt) (hf : c = false → Kf) :
    vcBranch (.int .i32 (if c = true then 1 else 0)) Kt Kf := by
  cases c
  · exact vcBranch_zero_fb (hf rfl)
  · exact vcBranch_one_fb (ht rfl)

theorem u64_ne0_false_fb {pdv : BitVec IntKind.u64.bits}
    (h : Sem.cmpOrd .ne (valIntNum (IntKind.u64.usualArith IntKind.i32)
        (BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits (valIntNum IntKind.u64 pdv)))
      (valIntNum (IntKind.u64.usualArith IntKind.i32)
        (BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
          (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)))) = false) :
    pdv.toNat = 0 := by
  have hlt := pdv.isLt
  change Sem.cmpOrd .ne ((BitVec.ofInt 64 (pdv.toNat : Int)).toNat : Int)
    ((BitVec.ofInt 64 ((BitVec.ofInt 32 0).toInt)).toNat : Int) = false at h
  have hlt' : pdv.toNat < 2 ^ 64 := hlt
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at h
  change Sem.cmpOrd .ne (pdv.toNat : Int) 0 = false at h
  unfold Sem.cmpOrd at h
  have h2 : ((pdv.toNat : Int) != 0) = false := by simpa using h
  have h3 : (pdv.toNat : Int) = 0 := by simpa using h2
  omega

def fbAvailStmt (lastV : Int) : AnnStmt :=
  .ifStmt (.binary .eq (((CExpr.var "s").arrow "strm").arrow "avail_out") (.lit 0))
    (.block [.ifStmt (.unary .logNot (.paren (.lit lastV))) (.returnStmt (some (.var "need_more"))) none,
      .ifStmt (.logOr (.binary .ne ((CExpr.var "s").arrow "pending") (.lit 0))
          (.binary .ne ((CExpr.var "s").arrow "wrap") (.lit 0)))
        (.returnStmt (some (.var "finish_started"))) none]) none

theorem fbAvail_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    {ffw : FillWindowSpec2 prog gEnv m0 os0 userExt} {ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt}
    {ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt} {flm : LongestMatchSpecB prog gEnv m0 os0 userExt} {K : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid sb : BlockId} {soff : Int64} {aO : Nat} {lastV : Int}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hstrm : readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hao : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO)
    (hreg_nm : r.lookup "need_more" = none) (hreg_fs : r.lookup "finish_started" = none)
    (hlast : lastV = 0 ∨ lastV = 1)
    (hpd : ∃ pdv, readField? prog.tags m (.ptr stBid 0) "internal_state" "pending" = some (.int .u64 pdv))
    (hwr : ∃ wv, readField? prog.tags m (.ptr stBid 0) "internal_state" "wrap" = some (.int .i32 wv))
    (hN : 0 < aO → K.normal { regs := r, stack := [], mem := m, os := os })
    (hN0 : aO = 0 → lastV = 1 → ∀ pdv,
      readField? prog.tags m (.ptr stBid 0) "internal_state" "pending" = some (.int .u64 pdv) → pdv.toNat = 0 →
      K.normal { regs := r, stack := [], mem := m, os := os })
    (hR0 : aO = 0 → lastV = 0 → K.onReturn (.int .u32 0) m os)
    (hR2 : aO = 0 → lastV = 1 → K.onReturn (.int .u32 2) m os) :
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy K
      { regs := r, stack := [], mem := m, os := os } (fbAvailStmt lastV) := by
  have hokz := zStreamLayoutOK_of_init h
  obtain ⟨hao32, hao_rf⟩ := readField?_u32_of_readNatField?_bl hokz rfl (by zlib_schema_field_tac) rfl hao
  unfold fbAvailStmt
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_strm_fb h hs_r (by decide) hstrm (by zlib_schema_field_tac) (by decide) hao_rf ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl _ hao32, u32_zero_bl]
  by_cases hz : aO = 0
  · rw [cmpOrd_eq_true (by omega)]
    unfold vcBranch vcTruthy; simp only [↓reduceIte]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_unary_mk,
      vcExprR_paren_mk, vcExprR_lit_mk]
    unfold vcUnary vcIntUnOp
    rcases hlast with rfl | rfl
    · show True ∧ vcBranch (Val.int IntKind.i32 1) _ _
      refine ⟨trivial, ?_⟩
      unfold vcBranch vcTruthy; simp only
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      rw [vcStmtGen_returnStmt_some_mk]
      refine vcExprR_var_enum h.base hreg_nm rfl (by decide) enumConst_need_more ?_
      simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
      refine vcCast_of_pure (rv := .int .u32 0) ?_ ?_
      · simp [huffRetTy, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
      simp only [SymState.exitFn_of_stack_nil]
      exact hR0 hz rfl
    · show True ∧ vcBranch (Val.int IntKind.i32 0) _ _
      refine ⟨trivial, ?_⟩
      unfold vcBranch vcTruthy; simp only
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      try dsimp only
      have hok := internalStateLayoutOK_of_init h
      obtain ⟨pdv, hpd_rf⟩ := hpd
      obtain ⟨wv, hwr_rf⟩ := hwr
      rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logOr_mk, vcExprR_binary_mk]
      refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
        (by deflate_schema_field_tac) (by decide) hpd_rf ?_
      rw [vcExprR_lit_mk]
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
      refine ⟨trivial, ?_⟩
      have hret : vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
          { normal := fun s' => K.normal (s'.exitBlock r.length ([] : Env).length),
            onBreak := fun s' => K.onBreak (s'.exitBlock r.length ([] : Env).length),
            onContinue := fun s' => K.onContinue (s'.exitBlock r.length ([] : Env).length), onReturn := K.onReturn,
            onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock r.length ([] : Env).length) }
          { regs := r, stack := [], mem := m, os := os } (.returnStmt (some (.var "finish_started"))) := by
        rw [vcStmtGen_returnStmt_some_mk]
        refine vcExprR_var_enum h.base hreg_fs rfl (by decide) enumConst_finish_started ?_
        simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
        refine vcCast_of_pure (rv := .int .u32 2) rfl ?_
        simp only [SymState.exitFn_of_stack_nil]
        exact hR2 hz rfl
      refine vcBranch_ite_fb (fun _ => vcBranch_one_fb hret) (fun hc1 => ?_)
      have hnorm : K.normal (SymState.exitBlock { regs := r, stack := [], mem := m, os := os } r.length ([] : Env).length) := by
        rw [SymState.exitBlock_self_bl _ rfl rfl]; exact hN0 hz rfl pdv hpd_rf (u64_ne0_false_fb hc1)
      rw [vcExprR_binary_mk]
      refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
        (by deflate_schema_field_tac) (by decide) hwr_rf ?_
      rw [vcExprR_lit_mk]
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
      refine ⟨trivial, ?_⟩
      exact vcBranch_ite_fb (fun _ => vcBranch_one_fb hret) (fun _ => vcBranch_zero_fb hnorm)
  · rw [cmpOrd_eq_false (by omega)]
    unfold vcBranch vcTruthy; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => hN (by omega)⟩

/-- The whole `FLUSH_BLOCK(s, last)` macro statement. -/
def flushBlockAnn (lastV : Int) : AnnStmt := .block [.block (fbOnlyList lastV), fbAvailStmt lastV]

/-- Semantic obligations of `FLUSH_BLOCK(s, last)` from the state `{r, [], m, os}`: the callee
preconditions, the frame facts used by the VC, and the three exits (`avail_out > 0` fall-through,
`last` fall-through, and the `need_more` / `finish_started` returns). -/
def FlushBlockObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (K : ContPost)
    (r : RegEnv) (m : Mem) (os : OSState) (stBid : BlockId) (lastV : Int) : Prop :=
  r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧ r.lookup "_tr_flush_block" = none ∧
  r.lookup "flush_pending" = none ∧ r.lookup "need_more" = none ∧ r.lookup "finish_started" = none ∧
  (lastV = 0 ∨ lastV = 1) ∧
  ∃ (winBid : BlockId) (bs : Int) (ss : Nat),
    readIntField? prog.tags m (.ptr stBid 0) "internal_state" "block_start" = some bs ∧
    bs ≤ ss ∧ (ss : Int) - bs < 2 ^ 32 ∧
    readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr winBid 0) ∧
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
    (∃ wblk, m.blocks winBid = some wblk ∧ (0 ≤ bs → bs ≤ (wblk.size : Int))) ∧
    ∀ (bufPtr : Val) (storedLen : BitVec IntKind.u64.bits),
      (bufPtr = .null ∨ (0 ≤ bs ∧ bufPtr = .ptr winBid (Int64.ofInt bs))) →
      (storedLen.toNat : Int) = (ss : Int) - bs →
      TrFlushBlockPre prog gEnv m0 os0 m os
        [.ptr stBid 0, bufPtr, .int .u64 storedLen, .int .i32 (BitVec.ofInt 32 lastV)] ∧
      ∀ m1 os1, FrozenTrFlushBlockPost prog gEnv m0 os0 m os
        [.ptr stBid 0, bufPtr, .int .u64 storedLen, .int .i32 (BitVec.ofInt 32 lastV)] .void m1 os1 →
        ∃ sblk1 sb soff, m1.blocks stBid = some sblk1 ∧ sblk1.perm = .rw ∧ 5968 ≤ sblk1.size ∧
          sblk1.baseAddr.toNat % 8 = 0 ∧
          readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
          ∀ m2, BlkMut m1 m2 stBid (fun i => 152 ≤ i ∧ i < 152 + 8) →
            Sem.readVal prog.tags m2 stBid (Int64.ofNat 152) (.int .i64) =
              some (.int .i64 (BitVec.ofInt 64 ss)) →
            readField? prog.tags m2 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
            FlushPendingPre2 prog gEnv m0 os0 m2 os1 [.ptr sb soff] ∧
            ∀ rv m3 os3, FrozenFlushPendingPost prog gEnv m0 os0 m2 os1 [.ptr sb soff] rv m3 os3 →
              ∃ aO, readField? prog.tags m3 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
                readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO ∧
                (∃ pdv, readField? prog.tags m3 (.ptr stBid 0) "internal_state" "pending" = some (.int .u64 pdv)) ∧
                (∃ wv, readField? prog.tags m3 (.ptr stBid 0) "internal_state" "wrap" = some (.int .i32 wv)) ∧
                (0 < aO → K.normal { regs := r, stack := [], mem := m3, os := os3 }) ∧
                (aO = 0 → lastV = 1 → ∀ pdv, readField? prog.tags m3 (.ptr stBid 0) "internal_state" "pending" =
                  some (.int .u64 pdv) → pdv.toNat = 0 → K.normal { regs := r, stack := [], mem := m3, os := os3 }) ∧
                (aO = 0 → lastV = 0 → K.onReturn (.int .u32 0) m3 os3) ∧
                (aO = 0 → lastV = 1 → K.onReturn (.int .u32 2) m3 os3)

theorem flushBlock_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    {ffw : FillWindowSpec2 prog gEnv m0 os0 userExt} {ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt}
    {ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt} {flm : LongestMatchSpecB prog gEnv m0 os0 userExt} {K : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid : BlockId} {lastV : Int}
    (hO : FlushBlockObl prog gEnv m0 os0 K r m os stBid lastV) :
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy K
      { regs := r, stack := [], mem := m, os := os } (flushBlockAnn lastV) := by
  obtain ⟨hs_r, hreg1, hreg2, hreg_nm, hreg_fs, hlast, winBid, bs, ss, hbs, hbs0, hlen32, hwin, hss, hwb, hk⟩ := hO
  unfold flushBlockAnn fbOnlyList
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_block_cons_mk]
  refine fbOnlyList_vc h hs_r hreg1 hreg2 hbs hbs0 hlen32 hwin hss hwb (fun bufPtr sl hb hsl => ?_)
  obtain ⟨hpre, hpost⟩ := hk bufPtr sl hb hsl
  refine ⟨hpre, fun m1 os1 hp => ?_⟩
  obtain ⟨sblk1, sb, soff, a1, a2, a3, a4, a5, hk2⟩ := hpost m1 os1 hp
  refine ⟨sblk1, sb, soff, a1, a2, a3, a4, a5, fun m2 hbm hrd => ?_⟩
  obtain ⟨b1, b2, hk3⟩ := hk2 m2 hbm hrd
  refine ⟨b1, b2, fun rv m3 os3 hp3 => ?_⟩
  obtain ⟨aO, c1, c2, c3, c4, hN, hN0, hR0, hR2⟩ := hk3 rv m3 os3 hp3
  show vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy _
    (SymState.exitBlock { regs := r, stack := [], mem := m3, os := os3 } r.length ([] : Env).length) _
  rw [SymState.exitBlock_self_bl _ rfl rfl, vcStmtListGen_singleton_mk]
  refine fbAvail_vc h hs_r c1 c2 hreg_nm hreg_fs hlast c3 c4 (fun hp => ?_) (fun h1 h2 pdv hpd hp0 => ?_) hR0 hR2
  · show K.normal (SymState.exitBlock { regs := r, stack := [], mem := m3, os := os3 } r.length ([] : Env).length)
    rw [SymState.exitBlock_self_bl _ rfl rfl]; exact hN hp
  · show K.normal (SymState.exitBlock { regs := r, stack := [], mem := m3, os := os3 } r.length ([] : Env).length)
    rw [SymState.exitBlock_self_bl _ rfl rfl]; exact hN0 h1 h2 pdv hpd hp0


theorem deflateBlocks_lm_lookup {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) :
    (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts "longest_match" = some flm.spec.toCallContract := by
  have hsym : flm.spec.sym = "longest_match" := flm.sym_eq
  dsimp only [deflateBlocksSpecEnv]
  rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [ffp.sym_eq]; decide),
    Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [ftfb.sym_eq]; decide),
    Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [ffw.sym_eq]; decide), ← hsym, Zlib.Proof.SpecEnv.insert_self]; rfl

end Zlib.Proof
