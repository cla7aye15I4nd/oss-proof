import Zlib.Proof.Inflate.Main.Dx.MatchMid
import Zlib.Proof.Inflate.Main.CopyVC
import Zlib.Proof.Infback.Modes.Len.Len59

/-!
# `Zlib.Proof.InflateMainDxMatchLoop` — MATCH items 164..166

`dx_loop_holds : DxMatchLoopVC`: `left -= copy; state->length -= copy;
do { *put++ = *from++; } while (--copy);`.  Inside the byte loop `IfCore` holds for the
*virtual* registers `rvV` (`left` = bytes not yet written, so `IfOutBuf` matches `put`), while the
real `left` is already `rvV.left - r` (`DxByteInv`).  The source is the window (another block) or
the output block `d ≥ 1` bytes behind `put` (overlapping copy; `dx_readable_shift`).
-/

namespace Zlib.Proof.InflateMain.Dx

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (infStatePtrTy)

set_option maxRecDepth 200000

theorem dx_readable_congr {m m' : Mem} {b : BlockId} {off : Int64} {n : Nat}
    (h : Readable m (.ptr b off) n) (he : m'.blocks b = m.blocks b) : Readable m' (.ptr b off) n := by
  obtain ⟨b', off', blk, hp, hb, hin, hby⟩ := h
  cases hp
  exact ⟨b, off, blk, rfl, he.trans hb, hin, hby⟩

theorem dx_readable_mono {m : Mem} {p : Val} {n n' : Nat} (h : Readable m p n) (hle : n' ≤ n) :
    Readable m p n' := by
  obtain ⟨b, off, blk, hp, hb, hin, hby⟩ := h
  obtain ⟨h0, hs⟩ := inBounds_iff.mp hin
  exact ⟨b, off, blk, hp, hb, inBounds_iff.mpr ⟨h0, by omega⟩, fun i hi => hby i (by omega)⟩

/-- The overlapping-copy source after one byte: still `d` readable bytes ending at the new `put`. -/
theorem dx_readable_shift {m m' : Mem} {ob : BlockId} {po : Int64} {d : Nat} {blk' : Block}
    (h : Readable m (.ptr ob (Int64.ofInt (po.toInt - d))) d) (hd : 1 ≤ d)
    (hmut : MemMutRange m m' ob po.toInt.toNat (po.toInt.toNat + 1))
    (hb' : m'.blocks ob = some blk') (hpo0 : 0 ≤ po.toInt) (hsz : po.toInt.toNat + 1 ≤ blk'.size)
    (hby : ∃ u, blk'.bytes po.toInt.toNat = .byte u) :
    (Int64.ofInt (po.toInt - d)).toInt = po.toInt - d ∧
    Readable m' (.ptr ob (Int64.ofInt ((Int64.ofInt (po.toInt + 1)).toInt - d))) d := by
  obtain ⟨_, _, blk, hp, hb, hin, hbytes⟩ := h
  cases hp
  obtain ⟨h0, hs⟩ := inBounds_iff.mp hin
  have hlt := blk.sizeLt
  rw [ptrDiffLimit_val] at hlt
  have hlt' := blk'.sizeLt
  rw [ptrDiffLimit_val] at hlt'
  have hpo := po.toInt_lt
  have hd' : ((d : Nat) : Int) < 2 ^ 63 := by omega
  have e2 : (Int64.ofInt (po.toInt - d)).toInt = po.toInt - d :=
    int64_ofInt_toInt (by omega) (by omega)
  have e1 : (Int64.ofInt (po.toInt + 1)).toInt = po.toInt + 1 := int64_ofInt_toInt (by omega) (by omega)
  have e3 : (Int64.ofInt (po.toInt + 1 - d)).toInt = po.toInt + 1 - d :=
    int64_ofInt_toInt (by rw [e2] at h0; omega) (by omega)
  refine ⟨e2, ?_⟩
  rw [e1]
  obtain ⟨blk'', hb'', hmeta, hout⟩ := hmut.2.2 blk hb
  rw [hb'] at hb''; cases hb''
  rw [e2] at h0 hs
  refine ⟨ob, _, blk', rfl, hb', inBounds_iff.mpr ⟨by rw [e3]; omega, by rw [e3]; omega⟩, fun i hi => ?_⟩
  rw [e3]
  by_cases hi' : i + 1 < d
  · have hx := hbytes (i + 1) hi'
    rw [e2] at hx
    have hidx : (po.toInt + 1 - d).toNat + i = (po.toInt - d).toNat + (i + 1) := by omega
    rw [hidx, hout _ (Or.inl (by omega))]
    exact hx
  · have hidx : (po.toInt + 1 - d).toNat + i = po.toInt.toNat := by omega
    rw [hidx]; exact hby

/-- `*put++ = *from++;` -/
theorem dx_vc_byte_store {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {m : Mem} {os : OSState} {k : ContPost} {ob fb : BlockId} {po fo : Int64}
    {blk fblk : Block}
    (hput : rv.put = .ptr ob po) (hb : m.blocks ob = some blk) (hperm : blk.perm = .rw)
    (h0 : 0 ≤ po.toInt) (hlt : po.toInt.toNat + 1 ≤ blk.size)
    (hfrom : rv.from_ = .ptr fb fo) (hfb : m.blocks fb = some fblk)
    (hf0 : 0 ≤ fo.toInt) (hflt : fo.toInt.toNat + 1 ≤ fblk.size)
    (hfrd : ∃ u, fblk.bytes fo.toInt.toNat = .byte u)
    (hk : ∀ m', MemMutRange m m' ob po.toInt.toNat (po.toInt.toNat + 1) →
      (∃ blk', m'.blocks ob = some blk' ∧ ∃ u, blk'.bytes po.toInt.toNat = .byte u) →
      k.normal { regs := mkIfRegs ctx { rv with put := .ptr ob (Int64.ofInt (po.toInt + 1)), from_ := .ptr fb (Int64.ofInt (fo.toInt + 1)) }, stack := ctx.stkEnv, mem := m', os := os }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := mkIfRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os }
      (.expr (.assign .eq (.deref (.incDec .postInc (.var "put")))
        (.deref (.incDec .postInc (.var "from"))))) := by
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_deref_mk, vcExprL_deref_mk, vcExprR_incDec_var_mk]
  have hlu : (mkIfRegs ctx rv).lookup "put" = some (rv.put, .ptr (.int .u8)) := rfl
  rw [hlu, vcIncDecVarCont_some, hput]
  refine ⟨by decide, Val.noConfusion, rfl, ?_⟩
  refine Zlib.Proof.Infback.vcBinary_ptr_add1_u8 hb h0 (by omega) ?_
  unfold vcCast
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun off' hoff' => ?_⟩
  subst hoff'
  try dsimp only
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_deref_mk, vcExprR_incDec_var_mk]
  have hluf : ((mkIfRegs ctx rv).set "put" (.ptr ob (Int64.ofInt (po.toInt + 1))) (.ptr (.int .u8))).lookup
      "from" = some (rv.from_, .ptr (.int .u8)) := rfl
  rw [hluf, vcIncDecVarCont_some, hfrom]
  refine ⟨by simp, Val.noConfusion, rfl, ?_⟩
  refine Zlib.Proof.Infback.vcBinary_ptr_add1_u8 hfb hf0 (by omega) ?_
  unfold vcCast
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun off2 hoff2 => ?_⟩
  subst hoff2
  try dsimp only
  unfold vcReadDerefPlace
  simp only [CTy.unqual]
  obtain ⟨u, hu⟩ := hfrd
  have hinF : Mem.inBounds fblk fo 1 = true := inBounds_iff.mpr ⟨hf0, by omega⟩
  obtain ⟨bvF, hrdF⟩ := Zlib.Proof.Infback.ib_readVal_u8_of_byte (tags := ctx.prog.tags) hfb hf0 hinF hu
  refine ⟨rfl, ⟨fblk, hfb⟩, (fun _ hp => by cases hp), ?_⟩
  rw [hrdF]
  try dsimp only [CTy.decay]
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  refine ⟨⟨blk, hb⟩, (fun _ hp => by cases hp), ?_⟩
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast]
  refine ⟨⟨_, rfl⟩, ?_⟩
  have hin1 : Mem.inBounds blk po 1 = true := inBounds_iff.mpr ⟨h0, by omega⟩
  obtain ⟨m', hwr, hrd', hmut⟩ := Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut
    (tags := ctx.prog.tags) (ty := .int .u8) hb hperm (by rw [sizeofTy_int]; exact hin1)
    (by rw [alignofTy_int]; exact isAligned_one h0) rfl ⟨_, rfl⟩
  rw [hwr]
  try dsimp only
  have hmut' : MemMutRange m m' ob po.toInt.toNat (po.toInt.toNat + 1) := by
    rw [sizeofTy_int] at hmut; exact hmut
  obtain ⟨blk', hb', hmeta, _⟩ := hmut'.2.2 blk hb
  have hin1' : Mem.inBounds blk' po 1 = true := by simpa [Mem.inBounds, hmeta.1] using hin1
  obtain ⟨u', hu'⟩ := Zlib.Proof.Infback.ib_readVal_u8_byte hb' hin1' hrd'
  exact hk m' hmut' ⟨blk', hb', u', hu'⟩

/-- `--copy` as the loop condition. -/
theorem dx_vc_copy_predec {ctx : IfCtx} {contracts : ContractEnv}
    {rv rv2 : IfRegs} {stk : Env} {m : Mem} {os : OSState} {r : Nat} {Kt Kf : SymState → Prop}
    (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 r)) (h1 : 1 ≤ r) (h32 : r < 2 ^ 32)
    (hrv2 : { rv with copy := .int .u32 (BitVec.ofNat 32 (r - 1)) } = rv2)
    (hT : r - 1 ≠ 0 → Kt { regs := mkIfRegs ctx rv2, stack := stk, mem := m, os := os })
    (hF : r - 1 = 0 → Kf { regs := mkIfRegs ctx rv2, stack := stk, mem := m, os := os }) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv
      { regs := mkIfRegs ctx rv, stack := stk, mem := m, os := os } [] []
      (.incDec .preDec (.var "copy")) (fun vc _ s3 _ _ => vcBranch vc (Kt s3) (Kf s3)) := by
  subst hrv2
  rw [vcExprR_incDec_var_mk]
  have hlu : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [hlu, vcIncDecVarCont_some, hcopy]
  refine ⟨by simp, Val.noConfusion, rfl, ?_⟩
  erw [Zlib.Proof.Infback.vcBinary_add_u32_i32]
  refine ⟨(fun h => Bool.noConfusion h), ?_⟩
  have hdec : BitVec.ofNat IntKind.u32.bits r +
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt =
      BitVec.ofNat IntKind.u32.bits (r - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hm1 : (BitVec.ofInt 32 (BitVec.ofInt 32 (-1)).toInt).toNat = 2 ^ 32 - 1 := rfl
    change (BitVec.ofNat 32 r + BitVec.ofInt 32 (BitVec.ofInt 32 (-1)).toInt).toNat =
      (BitVec.ofNat 32 (r - 1)).toNat
    rw [BitVec.toNat_add, hm1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]
    have hsum : r + (2 ^ 32 - 1) = (r - 1) + 2 ^ 32 := by omega
    rw [hsum, Nat.add_mod_right]
  erw [hdec, Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv hbv => ?_⟩
  subst hbv
  have hset : (mkIfRegs ctx rv).set "copy"
      (.int .u32 (BitVec.ofNat IntKind.u32.bits (r - 1))) (.int .u32) =
      mkIfRegs ctx { rv with copy := .int .u32 (BitVec.ofNat 32 (r - 1)) } := rfl
  dsimp only
  rw [hset]
  unfold vcBranch vcTruthy
  dsimp only
  have hlt : r - 1 < 2 ^ 32 := by omega
  refine ⟨fun hne => hT (fun h => hne ?_), fun heq => hF ?_⟩
  · change BitVec.ofNat 32 (r - 1) = 0
    rw [h]; rfl
  · have e := congrArg BitVec.toNat (Classical.not_not.mp heq)
    change (BitVec.ofNat 32 (r - 1)).toNat = (0 : BitVec 32).toNat at e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at e
    exact e

/-- `state->length -= copy;` with the real `left` already decreased (virtual `IfCore`). -/
theorem dx_vc_len_sub_v {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {m : Mem} {os : OSState} {k : ContPost} {c l : Nat}
    (hc : IfCore ctx rv sf sv { regs := mkIfRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os })
    (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c))
    (hk : ∀ m2, IfCore ctx rv { sf with length := sf.length - BitVec.ofNat 32 c } sv
        { regs := mkIfRegs ctx rv, stack := ctx.stkEnv, mem := m2, os := os } →
      MemMutRange m m2 ctx.iw.stBid 108 (108 + 4) →
      k.normal { regs := mkIfRegs ctx { rv with left := l }, stack := ctx.stkEnv, mem := m2, os := os }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := mkIfRegs ctx { rv with left := l }, stack := ctx.stkEnv, mem := m, os := os }
      (.expr (.assign .subEq (.arrow (.var "state") "length") (.var "copy"))) := by
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "length" = some (108, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "length" = some _)
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIfRegs ctx { rv with left := l }).lookup "state" =
      some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  have hlu_cp : (mkIfRegs ctx { rv with left := l }).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [vcExprR_var_mk, hlu_cp, vcVarCont_some, hcopy]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  have h0 : Int64.ofInt ((0 : Int64).toInt + ((108 : Nat) : Int)) = Int64.ofNat 108 := rfl
  rw [h0]
  have hmeta := hc.base.st_meta
  obtain ⟨stblk, hstb, _⟩ := id hmeta
  have hrd : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 108) (.int .u32) =
      some (.int .u32 sf.length) :=
    hc.state_at (108, 4, .int .u32, fun sf => .int .u32 sf.length) (by simp [ifFieldTable])
  refine ⟨⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  rw [hrd]
  try dsimp only
  erw [Zlib.Proof.Infback.vcBinary_sub_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, ?_⟩
  obtain ⟨m2, hwr, hrd2, hmut⟩ := writeVal_st_scalar (m := m) hmeta 108 (.int .u32)
    (.int .u32 (sf.length - BitVec.ofNat 32 c))
    (by rw [sizeofTy_int]; decide) (by rw [alignofTy_int]; decide) (by rw [alignofTy_int]; decide)
    rfl ⟨_, rfl⟩
  rw [sizeofTy_int] at hmut
  have hsa := IfStateAt.write1 (sf' := { sf with length := sf.length - BitVec.ofNat 32 c })
    (off := 108) (sz := 4) hc.state_at hmeta hmut hrd2
    (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
    (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
  have hc2 := hc.step_st_mut hmut hsa
  erw [hwr]
  have hfin := hk _ hc2 hmut
  rw [hcopy] at hfin
  exact hfin

theorem dx_regs_inj {ctx : IfCtx} {a b : IfRegs} (h : mkIfRegs ctx a = mkIfRegs ctx b)
    (ha : a.out < 2 ^ 32 ∧ a.bits < 2 ^ 32 ∧ a.left < 2 ^ 32 ∧ a.have_ < 2 ^ 32)
    (hb : b.out < 2 ^ 32 ∧ b.bits < 2 ^ 32 ∧ b.left < 2 ^ 32 ∧ b.have_ < 2 ^ 32) :
    a.ret = b.ret ∧ a.out = b.out ∧ a.bits = b.bits ∧ a.left = b.left ∧ a.have_ = b.have_ := by
  unfold mkIfRegs at h
  simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at h
  obtain ⟨hret, hlen, hfrom, hcopy, hout, hin, hbi, hho, hle, hhv, hpu, hnx⟩ := h
  exact ⟨hret, bv_ofNat_inj ha.1 hb.1 (eq_of_heq (Val.int.inj hout).2),
    bv_ofNat_inj ha.2.1 hb.2.1 (eq_of_heq (Val.int.inj hbi).2),
    bv_ofNat_inj ha.2.2.1 hb.2.2.1 (eq_of_heq (Val.int.inj hle).2),
    bv_ofNat_inj ha.2.2.2 hb.2.2.2 (eq_of_heq (Val.int.inj hhv).2)⟩

theorem dx_bv_sub_toNat {a : BitVec 32} {c : Nat} (h : c ≤ a.toNat) :
    (a - BitVec.ofNat 32 c).toNat = a.toNat - c := by
  have ha := a.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega)]
  have h2 : 2 ^ 32 - c + a.toNat = (a.toNat - c) + 2 ^ 32 := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

def dxCopyMeas (s : SymState) : Nat :=
  match s.regs.lookup "copy" with
  | some (.int .u32 bv, _) => bv.toNat
  | _ => 0

theorem dxCopyMeas_eq {ctx : IfCtx} {rv : IfRegs} {stk : Env} {m : Mem} {os : OSState} {r : Nat}
    (h : rv.copy = .int .u32 (BitVec.ofNat 32 r)) (h32 : r < 2 ^ 32) :
    dxCopyMeas { regs := mkIfRegs ctx rv, stack := stk, mem := m, os := os } = r := by
  unfold dxCopyMeas
  have e : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [e, h]
  show (BitVec.ofNat 32 r).toNat = r
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]

/-- Byte-loop invariant (`s0` = loop entry). -/
def DxByteInv (ctx : IfCtx) (strict : Bool) (s0 : SymState) (n : Nat) (s : SymState) : Prop :=
  ∃ (rvV : IfRegs) (sf : IfFields) (sv : IfStkVals) (r lA : Nat) (ob : BlockId) (oo : Int64)
    (rvE : IfRegs),
    IfCore ctx rvV sf sv { s with regs := mkIfRegs ctx rvV } ∧
    s.regs = mkIfRegs ctx { rvV with left := lA } ∧ lA + r = rvV.left ∧
    rvV.copy = .int .u32 (BitVec.ofNat 32 r) ∧ 1 ≤ r ∧
    ctx.nextOut0 = .ptr ob oo ∧ 0 < ctx.availOut0 ∧
    DxSrcOK ctx rvV.from_ rvV.put s.mem r ∧
    MemMutRange s0.mem s.mem ob 0 (2 ^ 64) ∧ s.os = s0.os ∧
    s0.regs = mkIfRegs ctx rvE ∧ rvE.ret = rvV.ret ∧ rvE.out = rvV.out ∧ rvE.bits = rvV.bits ∧
    rvE.have_ = rvV.have_ ∧ rvE.left = lA ∧
    (strict = true → n = r)

def dxStoreA : AnnStmt :=
  .expr (.assign .eq (.deref (.incDec .postInc (.var "put"))) (.deref (.incDec .postInc (.var "from"))))

def dxByteLoopA (ctx : IfCtx) (strict : Bool) : AnnStmt :=
  .doWhileLoop (.block [dxStoreA]) (.incDec .preDec (.var "copy")) (DxByteInv ctx strict) dxCopyMeas

def dxLoopAnn (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  [.expr (.assign .subEq (.var "left") (.var "copy")),
   .expr (.assign .subEq (.arrow (.var "state") "length") (.var "copy")),
   dxByteLoopA ctx strict]

theorem dx_loopAnn_erase (ctx : IfCtx) (strict : Bool) :
    AnnStmt.eraseList (dxLoopAnn ctx strict) = dxMatchTailItems := rfl

theorem dx_loop_holds {ctx : IfCtx} {strict : Bool} : DxMatchLoopVC ctx strict := by
  refine ⟨dxLoopAnn ctx strict, dx_loopAnn_erase ctx strict, fun lbl => rfl, ?_⟩
  intro kp T rv0 rv sf sv s0 s c C hh hm hT hc hms hos hcopy hc1 hcl hcC hCL hl0 hr0 ho0 hhv0 hb0 hsrc hk
  have hA : 0 < ctx.availOut0 := by have := hc.left_le; have := hc.out_le; omega
  obtain ⟨ob, oo, _, _, hno, hput, _, _, _, _, _, _, _⟩ := hc.out_buf.put_bounds (by omega)
  have hpbO : PtrBlock ctx.nextOut0 = some ob := by rw [hno]; rfl
  have hfor := ctx.out_foreign hA ob hpbO
  have hob_st : ob ≠ ctx.iw.stBid := fun h => hfor.1 (h ▸ ctx.st_mem_owned)
  have hl32 := hc.left_lt
  have hc0 := hc
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  dsimp only at hms hos hsrc
  have hnl : ∀ (a : AnnStmt) (L : List AnnStmt), (∀ lbl, AnnStmt.annHasLabel lbl a = false) →
      (∀ lbl, AnnStmt.annHasLabelList lbl L = false) → ∀ lbl, AnnStmt.annHasLabelList lbl (a :: L) = false :=
    fun a L ha hL lbl => by simp only [AnnStmt.annHasLabelList, ha, Bool.false_or]; exact hL lbl
  show vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) kp _
    (.expr (.assign .subEq (.var "left") (.var "copy")) ::
      .expr (.assign .subEq (.arrow (.var "state") "length") (.var "copy")) :: dxByteLoopA ctx strict :: T)
  -- `left -= copy;`
  refine if_seq1 (fun s1 => s1 = ⟨mkIfRegs ctx { rv with left := rv.left - c }, ctx.stkEnv, m, os⟩)
    (fun _ => rfl) (hnl _ _ (fun _ => rfl) (hnl _ _ (fun _ => rfl) hT))
    (vc_if_reg_sub_copy (rv := rv) (rv' := { rv with left := rv.left - c }) (xv := rv.left) (c := c)
      rfl hcopy hcl hl32 rfl rfl rfl) ?_
  rintro s1 rfl
  -- `state->length -= copy;`
  refine if_seq1 (fun s2 => ∃ m2, s2 = ⟨mkIfRegs ctx { rv with left := rv.left - c }, ctx.stkEnv, m2, os⟩ ∧
      IfCore ctx rv { sf with length := sf.length - BitVec.ofNat 32 c } sv ⟨mkIfRegs ctx rv, ctx.stkEnv, m2, os⟩ ∧
      MemMutRange m m2 ctx.iw.stBid 108 (108 + 4)) (fun _ => rfl) (hnl _ _ (fun _ => rfl) hT)
    (dx_vc_len_sub_v hc0 hcopy (fun m2 hc2 hmut => ⟨m2, rfl, hc2, hmut⟩)) ?_
  rintro s2 ⟨m2, rfl, hc2, hmutL⟩
  -- the byte loop
  refine if_seq1 (fun s3 => vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict)
      ctx.baseEnv (.int .i32) kp s3 T) (fun _ => rfl) hT ?_ (fun _ h => h)
  have hsrc2 : DxSrcOK ctx rv.from_ rv.put m2 c := by
    rcases hsrc with ⟨fb, fo, hfr, hfst, hfout, hrd⟩ | ⟨ob2, po2, d, hpt, hfr, hd1, hrd⟩
    · refine Or.inl ⟨fb, fo, hfr, hfst, hfout, ?_⟩
      rw [hfr] at hrd ⊢
      exact dx_readable_mono (dx_readable_congr hrd (hmutL.2.1 fb hfst)) hcC
    · refine Or.inr ⟨ob2, po2, d, hpt, hfr, hd1, ?_⟩
      rw [hfr] at hrd ⊢
      rw [hput] at hpt
      obtain ⟨rfl, rfl⟩ := Val.ptr.inj hpt
      exact dx_readable_congr hrd (hmutL.2.1 _ hob_st)
  have hcopy32 : c < 2 ^ 32 := by omega
  have hinvE : ∀ n, (strict = true → n = c) →
      DxByteInv ctx strict ⟨mkIfRegs ctx { rv with left := rv.left - c }, ctx.stkEnv, m2, os⟩ n
        ⟨mkIfRegs ctx { rv with left := rv.left - c }, ctx.stkEnv, m2, os⟩ := fun n hn =>
    ⟨rv, _, sv, c, rv.left - c, ob, oo, { rv with left := rv.left - c }, hc2, rfl, by omega, hcopy, hc1, hno,
      hA, hsrc2, MemMutRange.refl _ _ _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hn⟩
  unfold dxByteLoopA
  rw [vcStmtGen_doWhileLoop_mk]
  refine ⟨?_, fun n s1 hinv => ?_⟩
  · cases strict
    · exact hinvE 0 (fun h => Bool.noConfusion h)
    · simp only [↓reduceIte]
      exact hinvE _ (fun _ => dxCopyMeas_eq (rv := { rv with left := rv.left - c }) hcopy hcopy32)
  have hinv' : DxByteInv ctx strict ⟨mkIfRegs ctx { rv with left := rv.left - c }, ctx.stkEnv, m2, os⟩ n s1 := by
    cases strict
    · simp only [Bool.false_eq_true, ↓reduceIte] at hinv; obtain ⟨rfl, h⟩ := hinv; exact h
    · simp only [↓reduceIte] at hinv; exact hinv
  obtain ⟨rvV, sf1, sv1, r, lA, ob1, oo1, rvE, hcV, hregs1, hlr, hcpV, hr1, hno1, _, hsrcV, hmutI, hos1,
    hregsE, hE1, hE2, hE3, hE4, hE5, hn1⟩ := hinv'
  rw [hno] at hno1
  obtain ⟨rfl, rfl⟩ := Val.ptr.inj hno1
  rcases s1 with ⟨regs1, stk1, m1, os1⟩
  dsimp only at hcV hregs1 hsrcV hmutI hos1 hregsE
  subst hregs1
  have hstk1 : stk1 = ctx.stkEnv := hcV.stack_eq
  subst hstk1
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk]
  have hVl := hcV.out_buf.1
  have hVlt := hcV.left_lt
  obtain ⟨ob', oo', po1, blk1, hno', hput1, hb1, hperm1, hoo0', _, hpo1, hpo10, hpob1⟩ :=
    hcV.out_buf.put_bounds (by omega)
  rw [hno] at hno'
  obtain ⟨rfl, rfl⟩ := Val.ptr.inj hno'
  have hszl1 := blk1.sizeLt
  rw [ptrDiffLimit_val] at hszl1
  have e1 : (Int64.ofInt (po1.toInt + 1)).toInt = po1.toInt + 1 := int64_ofInt_toInt (by omega) (by omega)
  obtain ⟨fb, fo, fblk, hfrV, hfb, hf0, hflt, hfrd, hnext⟩ : ∃ fb fo fblk, rvV.from_ = .ptr fb fo ∧
      m1.blocks fb = some fblk ∧ 0 ≤ fo.toInt ∧ fo.toInt.toNat + 1 ≤ fblk.size ∧
      (∃ u, fblk.bytes fo.toInt.toNat = .byte u) ∧
      ∀ (m' : Mem) (blk' : Block), MemMutRange m1 m' ob po1.toInt.toNat (po1.toInt.toNat + 1) →
        m'.blocks ob = some blk' → po1.toInt.toNat + 1 ≤ blk'.size →
        (∃ u, blk'.bytes po1.toInt.toNat = .byte u) →
        DxSrcOK ctx (.ptr fb (Int64.ofInt (fo.toInt + 1))) (.ptr ob (Int64.ofInt (po1.toInt + 1))) m' (r - 1) := by
    rcases hsrcV with ⟨fb, fo, hfr, hfst, hfout, hrd⟩ | ⟨ob2, po2, d, hpt, hfr, hd1, hrd⟩
    · rw [hfr] at hrd
      have hrd0 := hrd
      obtain ⟨_, _, fblk, hp, hfb, hin, hby⟩ := hrd0
      cases hp
      obtain ⟨hf0, hfs⟩ := inBounds_iff.mp hin
      refine ⟨fb, fo, fblk, hfr, hfb, hf0, by omega, by simpa using hby 0 (by omega),
        fun m' blk' hmut _ _ _ => Or.inl ⟨fb, _, rfl, hfst, hfout, ?_⟩⟩
      exact readable_advance (lenN := 1) hrd (by omega) (hmut.2.1 fb (hfout ob oo hno))
    · rw [hput1] at hpt
      obtain ⟨rfl, rfl⟩ := Val.ptr.inj hpt
      rw [hfr] at hrd
      have hrd0 := hrd
      obtain ⟨_, _, fblk, hp, hfb, hin, hby⟩ := hrd0
      cases hp
      obtain ⟨hf0, hfs⟩ := inBounds_iff.mp hin
      refine ⟨ob, _, fblk, hfr, hfb, hf0, by omega, by simpa using hby 0 (by omega),
        fun m' blk' hmut hb' hsz hbyw => ?_⟩
      obtain ⟨e2, hrd'⟩ := dx_readable_shift hrd hd1 hmut hb' hpo10 hsz hbyw
      have heqF : Int64.ofInt ((Int64.ofInt (po1.toInt - d)).toInt + 1) =
          Int64.ofInt ((Int64.ofInt (po1.toInt + 1)).toInt - d) := by
        rw [e2, e1]; congr 1; omega
      refine Or.inr ⟨ob, _, d, rfl, by rw [heqF], hd1, by rw [heqF]; exact hrd'⟩
  refine dx_vc_byte_store (rv := { rvV with left := lA }) hput1 hb1 hperm1 hpo10 (by omega) hfrV hfb hf0 hflt
    hfrd (fun m' hmut hbyw => ?_)
  dsimp only
  rw [Zlib.Proof.Infback.exitBlock_same_len (by rfl) (by rfl)]
  obtain ⟨blk', hb', hbyw'⟩ := hbyw
  obtain ⟨blk'', hb'', hmeta1, _⟩ := hmut.2.2 blk1 hb1
  rw [hb'] at hb''
  cases hb''
  have hsz' : po1.toInt.toNat + 1 ≤ blk'.size := by have := hmeta1.1; omega
  have hcM := hcV.step_out_mut hmut hno hA (by omega) (by omega) (by rw [hb1]; rfl)
    (fun _ => BytesConcAt.of_byte1 ⟨blk', hb', hbyw'⟩)
  have hrdP : Readable m' rvV.put 1 := by
    rw [hput1]
    refine ⟨ob, po1, blk', rfl, hb', inBounds_iff.mpr ⟨hpo10, hsz'⟩, fun i hi => ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    simpa using hbyw'
  have hob' := IfOutBuf.advance hcM.out_buf hput1 (c := 1) (by omega) (by omega) hrdP
  let rvV2 : IfRegs := { rvV with left := rvV.left - 1, put := .ptr ob (Int64.ofInt (po1.toInt + 1)), from_ := .ptr fb (Int64.ofInt (fo.toInt + 1)), copy := .int .u32 (BitVec.ofNat 32 (r - 1)) }
  have hmutT : MemMutRange m2 m' ob 0 (2 ^ 64) := hmutI.trans (hmut.widen (Nat.zero_le _) (by omega))
  refine dx_vc_copy_predec (rv := { { rvV with left := lA } with put := .ptr ob (Int64.ofInt (po1.toInt + 1)), from_ := .ptr fb (Int64.ofInt (fo.toInt + 1)) })
    (rv2 := { rvV2 with left := lA })
    hcpV hr1 (by omega) rfl (fun hne => ?_) (fun heq => ?_)
  · have hcV2 : IfCore ctx rvV2 sf1 sv1 ⟨mkIfRegs ctx rvV2, ctx.stkEnv, m', os1⟩ :=
      hcM.with_regs rvV2 hcV.ret_ty hcV.len_ty (Or.inl (Or.inr ⟨_, _, rfl⟩)) (Or.inl ⟨_, rfl⟩) hcV.bits_le
        hcV.hold_lt hcV.in_eq (by have := hcV.left_le; show rvV.left - 1 ≤ rvV.out; omega) hcV.out_le
        hcM.in_buf hob'
    have hinvN : ∀ n', (strict = true → n' = r - 1) →
        DxByteInv ctx strict ⟨mkIfRegs ctx { rv with left := rv.left - c }, ctx.stkEnv, m2, os⟩ n'
          ⟨mkIfRegs ctx { rvV2 with left := lA }, ctx.stkEnv, m', os1⟩ := fun n' hn' =>
      ⟨rvV2, sf1, sv1, r - 1, lA, ob, oo, rvE, hcV2, rfl, by show lA + (r - 1) = rvV.left - 1; omega, rfl,
        by omega, hno, hA, hnext m' blk' hmut hb' hsz' hbyw', hmutT, hos1, hregsE, hE1, hE2, hE3, hE4, hE5, hn'⟩
    cases strict
    · exact hinvN 0 (fun h => Bool.noConfusion h)
    · simp only [↓reduceIte]
      refine ⟨?_, hinvN _ (fun _ => dxCopyMeas_eq (rv := { rvV2 with left := lA }) rfl (by omega))⟩
      show dxCopyMeas ⟨mkIfRegs ctx { rvV2 with left := lA }, ctx.stkEnv, m', os1⟩ < n
      rw [dxCopyMeas_eq (rv := { rvV2 with left := lA }) rfl (by omega), hn1 rfl]
      omega
  · have hlA : lA = rvV.left - 1 := by omega
    have hcF0 : IfCore ctx { rvV2 with left := lA } sf1 sv1
        ⟨mkIfRegs ctx { rvV2 with left := lA }, ctx.stkEnv, m', os1⟩ :=
      hcM.with_regs { rvV2 with left := lA } hcV.ret_ty hcV.len_ty (Or.inl (Or.inr ⟨_, _, rfl⟩))
        (Or.inl ⟨_, rfl⟩) hcV.bits_le hcV.hold_lt hcV.in_eq
        (by have := hcV.left_le; show lA ≤ rvV.out; omega) hcV.out_le hcM.in_buf
        (by show IfOutBuf ctx m' lA _; rw [hlA]; exact hob')
    have hst' : m'.blocks ctx.iw.stBid = m2.blocks ctx.iw.stBid := hmutT.2.1 _ (fun h => hob_st h.symm)
    have hstk' : ∀ b ∈ ctx.stkBlks, m'.blocks b = m2.blocks b :=
      fun b hb => hmutT.2.1 b (fun h => hfor.2.2 (h ▸ hb))
    have hcF : IfCore ctx { rvV2 with left := lA } { sf with length := sf.length - BitVec.ofNat 32 c } sv
        ⟨mkIfRegs ctx { rvV2 with left := lA }, ctx.stkEnv, m', os1⟩ :=
      ⟨hcF0.regs_eq, hcF0.stack_eq, hcF0.frame, hcF0.sb_tc, hcF0.base, hcF0.ret_ty, hcF0.len_ty, hcF0.from_ty,
       hcF0.copy_ty, hcF0.bits_le, hcF0.hold_lt, hcF0.in_eq, hcF0.left_le, hcF0.out_le, hcF0.out_lt, hcF0.in_lt,
       hc2.state_at.congr_st hst', hc2.stk_at.congr hstk', hcF0.in_buf, hcF0.out_buf⟩
    obtain ⟨i1, i2, i3, i4, i5⟩ := dx_regs_inj hregsE
      ⟨by show rv.out < _; have := hc.out_le; have := hc.out_lt; omega,
       by show rv.bits < _; have := hc.bits_le; omega, by show rv.left - c < _; omega,
       by show rv.have_ < _; exact hc.have_lt⟩
      ⟨by rw [hE2]; have := hcV.out_le; have := hcV.out_lt; omega, by rw [hE3]; have := hcV.bits_le; omega,
       by rw [hE5]; omega, by rw [hE4]; exact hcV.have_lt⟩
    have i1' : rv.ret = rvE.ret := i1
    have i2' : rv.out = rvE.out := i2
    have i3' : rv.bits = rvE.bits := i3
    have i4' : rv.left - c = rvE.left := i4
    have i5' : rv.have_ = rvE.have_ := i5
    have hmsg0 : IfMsgOk ctx m := hms ▸ hh.msg
    have hmsg2 : IfMsgOk ctx m2 := IfMsgOk.of_pres hmsg0 (hmutL.2.1 _ ctx.sb_ne_st)
      (fun b blk hb hk => hmutL.2.1 b (hc0.glob_ne_st hb hk))
    have hrw : ∀ blk, m2.blocks ob = some blk → blk.perm = .rw := by
      intro blk hbk
      rcases hc2.out_buf.2.2.1 with h0 | ⟨b, off, blk2, hp, hb2, hperm, _⟩
      · omega
      · rw [hno] at hp
        obtain ⟨rfl, rfl⟩ := Val.ptr.inj hp
        rw [hbk] at hb2
        cases hb2
        exact hperm
    have hfr : DxFrT ctx s0.mem m' := by
      rw [← hms]
      exact (DxFrT.of_mut_st hmutL (Or.inl (by decide))).trans (DxFrT.of_out hmutT hA hpbO)
    exact hk { rvV2 with left := lA } (sf.length - BitVec.ofNat 32 c) _ hcF
      (by rw [dx_bv_sub_toNat (by omega)]; omega)
      (by show lA + c = rv0.left; omega)
      (by show rvV.ret = rv0.ret; rw [← hE1, ← i1', hr0])
      (by show rvV.out = rv0.out; rw [← hE2, ← i2', ho0])
      (by show rvV.have_ = rv0.have_; rw [← hE4, ← i5', hhv0])
      (by show rvV.bits = rv0.bits; rw [← hE3, ← i3', hb0])
      (fun b hbh => by
        have hb' := hh.headBlk_mIn hbh
        have hne_ob : b ≠ ob := fun he => (ctx.hheadBlks b hb').2.2.2.1 hA (he ▸ hpbO)
        have hne_st : b ≠ ctx.iw.stBid := (hh.headBlk_ok hbh).2.1
        show m'.blocks b = s0.mem.blocks b
        rw [hmutT.2.1 b hne_ob, hmutL.2.1 b hne_st, hms])
      (by
        show m'.blocks ctx.sb = s0.mem.blocks ctx.sb
        rw [hmutT.2.1 _ (fun h => hfor.2.1 h.symm), hmutL.2.1 _ ctx.sb_ne_st, hms])
      (IfMsgOk.step_rw hmsg2 hmutT hfor.2.1 hrw)
      (fun h0 => IfMsgC.step_rw (IfMsgC.of_oth (by rw [hms]; exact h0) hc0
        (readField?_congr_block _ (hmutL.2.1 _ ctx.sb_ne_st)) (fun b _ _ h => hmutL.2.1 b h)) hmutT hfor.2.1 hrw)
      hfr
      (by show os1 = s0.os; rw [hos1, hos])

end Zlib.Proof.InflateMain.Dx
