import Zlib.Proof.Inflate.Main.Head.NameCase

/-!
# `Zlib.Proof.InflateMainHeadNameLoop` — the NAME / COMMENT byte loop

`hd_vc_len_next_copy`: `len = (unsigned)(next[copy++]);`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy u8ConstPtrTy)

set_option maxRecDepth 200000

def hdLenStmt : AnnStmt :=
  .expr (.assign .eq (.var "len") (.cast (.int .u32) (.paren (.index (.var "next")
    (.incDec .postInc (.var "copy"))))))

theorem hd_strBody_eq (fld fmax : String) :
    ∃ st, strBody fld fmax = .block [hdLenStmt, st] := ⟨_, rfl⟩

def hdLoopRegs (rv : IfRegs) (cp byte : Nat) : IfRegs :=
  { rv with copy := .int .u32 (BitVec.ofNat 32 cp), len := .int .u32 (BitVec.ofNat 32 byte) }

/-- `len = (unsigned)(next[copy++]);` -/
theorem hd_vc_len_next_copy {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {cp : Nat}
    (hc : IfCore ctx rv sf sv s) (hcp : rv.copy = .int .u32 (BitVec.ofNat 32 cp)) (hlt : cp < rv.have_)
    (hk : ∀ byte : Nat, byte < 256 →
      k.normal { s with regs := mkIfRegs ctx (hdLoopRegs rv (cp + 1) byte) }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s hdLenStmt := by
  have hhv := hc.have_lt
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hregs0
  obtain ⟨ib, io, hnx, hbs, _⟩ := hc.in_buf.advance1 (by omega)
  have hlu_len : (mkIfRegs ctx rv).lookup "len" = some (rv.len, .int .u32) := rfl
  have hlu_nx : (mkIfRegs ctx rv).lookup "next" = some (rv.next, u8ConstPtrTy) := rfl
  have hlu_cp : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  unfold hdLenStmt
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hlu_len, vcDiscardAssignVarCont_some,
    vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_index_mk, vcExprR_var_mk, hlu_nx, vcVarCont_some, hnx]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcExprR_incDec_var_mk, hlu_cp, vcIncDecVarCont_some, hcp]
  refine ⟨by simp, Val.noConfusion, rfl, ?_⟩
  try dsimp only
  erw [Zlib.Proof.Infback.vcBinary_add_u32_i32]
  refine ⟨(fun h => Bool.noConfusion h), ?_⟩
  have hinc : BitVec.ofNat IntKind.u32.bits cp +
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt =
      BitVec.ofNat IntKind.u32.bits (cp + 1) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.ofInt 32 (BitVec.ofInt 32 1).toInt).toNat = 1 := rfl
    change (BitVec.ofNat 32 cp + BitVec.ofInt 32 (BitVec.ofInt 32 1).toInt).toNat =
      (BitVec.ofNat 32 (cp + 1)).toNat
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show cp < 2 ^ 32 by omega)]
  erw [hinc, Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  let rv2 : IfRegs := { rv with copy := .int .u32 (BitVec.ofNat 32 (cp + 1)) }
  have hset : (mkIfRegs ctx rv).set "copy" (.int .u32 (BitVec.ofNat IntKind.u32.bits (cp + 1))) (.int .u32) =
      mkIfRegs ctx rv2 := rfl
  try dsimp only
  rw [hset]
  have hv : Sem.valAsInt? (.int .u32 (BitVec.ofNat 32 cp)) = some (.u32, (cp : Int)) := by
    simp [Sem.valAsInt?, IntKind.signed]
    change ((BitVec.ofNat 32 cp).toNat : Int) = cp
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  try dsimp only [CTy.unqual, CTy.decay, u8ConstPtrTy]
  rw [hv]
  try dsimp only
  have hadv := BufSlice.advance (cfg := zlibPointerConfig) (tags := ctx.prog.tags) hbs (k := cp)
    (by omega) (el := .const_ (.int .u8)) rfl
  rw [hadv.1]
  try dsimp only
  obtain ⟨iblk, hiblk, hrd_b0⟩ := BufSlice.read_byte_0 (tags := ctx.prog.tags) hadv.2 (by omega)
    (el := .const_ (.int .u8)) rfl
  refine vcReadHeapPlace_of rfl (fun a n h => by simp [CTy.unqual] at h) ⟨iblk, hiblk⟩ hrd_b0 ?_
  let byteBv : BitVec 8 := blockByteAt iblk (Int64.ofInt (io.toInt + cp)) 0
  have hcast_b : vcCast m (.int .u32) (.int .u8 byteBv) =
      fun K => K (.int .u32 (BitVec.ofNat IntKind.u32.bits byteBv.toNat)) (.int .u32) := by
    funext K
    unfold vcCast vcPureCast?
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
      Sem.ofIntCast, valIntNum, IntKind.signed, BitVec.ofInt_natCast]
    rfl
  try dsimp only
  rw [hcast_b]
  try dsimp only
  refine ⟨by simp, rfl, ?_⟩
  have hlu_len2 : (mkIfRegs ctx rv2).lookup "len" = some (rv.len, .int .u32) := rfl
  rw [hlu_len2, vcDiscardAssignStepCont_some]
  try dsimp only [Sem.assignOpToBin?]
  refine ⟨rfl, ?_⟩
  erw [Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  exact hk byteBv.toNat byteBv.isLt

def hdStrStore (fld fmax : String) : AnnStmt :=
  match strBody fld fmax with
  | .block [_, b] => b
  | _ => .nop

theorem hd_strBody_eq' (fld fmax : String) : strBody fld fmax = .block [hdLenStmt, hdStrStore fld fmax] :=
  rfl

def hdStrMeas (s : SymState) : Nat :=
  match s.regs.lookup "have", s.regs.lookup "copy" with
  | some (.int _ a, _), some (.int _ b, _) => a.toNat - b.toNat
  | _, _ => 0

theorem hdStrMeas_eq (ctx : IfCtx) (rv : IfRegs) (stk : Env) (m : Mem) (os : OSState) (cp : Nat)
    (hcp : rv.copy = .int .u32 (BitVec.ofNat 32 cp)) (hh : rv.have_ < 2 ^ 32) (hc : cp < 2 ^ 32) :
    hdStrMeas ⟨mkIfRegs ctx rv, stk, m, os⟩ = rv.have_ - cp := by
  unfold hdStrMeas
  have h1 : (mkIfRegs ctx rv).lookup "have" = some (.int .u32 (BitVec.ofNat 32 rv.have_), .int .u32) := rfl
  have h2 : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  dsimp only
  rw [h1, h2, hcp]
  show (BitVec.ofNat 32 rv.have_).toNat - (BitVec.ofNat 32 cp).toNat = rv.have_ - cp
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hc]

/-- Loop facts at an iteration start (`copy = cp < have`), relative to the loop entry `s0`. -/
def HdIter (ctx : IfCtx) (s0 s1 : SymState) (cp : Nat) : Prop :=
  ∃ rv0 sf0 sv0 rv sf sv, IfCore ctx rv0 sf0 sv0 s0 ∧ HdrState ctx (ifMeas ctx s1) rv sf sv s1 ∧
    sf.mode = sf0.mode ∧ rv.have_ = rv0.have_ ∧ rv.next = rv0.next ∧ rv.left = rv0.left ∧
    rv.bits = rv0.bits ∧ rv.copy = .int .u32 (BitVec.ofNat 32 cp) ∧ cp < rv0.have_

/-- Loop facts at the exit. -/
def HdExit (ctx : IfCtx) (s0 s3 : SymState) : Prop :=
  ∃ rv0 sf0 sv0 rv sf sv cp lv, IfCore ctx rv0 sf0 sv0 s0 ∧ HdrState ctx (ifMeas ctx s3) rv sf sv s3 ∧
    sf.mode = sf0.mode ∧ rv.have_ = rv0.have_ ∧ rv.next = rv0.next ∧ rv.left = rv0.left ∧
    rv.bits = rv0.bits ∧ rv.copy = .int .u32 (BitVec.ofNat 32 cp) ∧ 0 < cp ∧ cp ≤ rv0.have_ ∧
    rv.len = .int .u32 (BitVec.ofNat 32 lv) ∧ lv < 2 ^ 32 ∧ (lv ≠ 0 → cp = rv0.have_)

/-- The loop annotation of the NAME / COMMENT byte loops. -/
def hdStrInv (ctx : IfCtx) (strict : Bool) : SymState → Nat → SymState → Prop :=
  fun s0 k s1 => (strict = true → k = hdStrMeas s1) ∧ ∃ cp, HdIter ctx s0 s1 cp

theorem HdrState.hd_mono {ctx : IfCtx} {m n : Nat} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} (h : HdrState ctx m rv sf sv s) (hle : ifMeas ctx s ≤ n) : HdrState ctx n rv sf sv s :=
  { h with meas := hle }

theorem hd_vcBranch_u32 {b : Nat} {Kt Kf : Prop} (hb : b < 2 ^ 32) (ht : b ≠ 0 → Kt) (hf : b = 0 → Kf) :
    vcBranch (.int .u32 (BitVec.ofNat IntKind.u32.bits b)) Kt Kf := by
  unfold vcBranch vcTruthy
  exact ⟨fun h => ht ((bv32_ofNat_ne0 hb).mp h), fun h => hf (Classical.byContradiction fun hn =>
    h ((bv32_ofNat_ne0 hb).mpr hn))⟩

theorem hd_mode_eq {ctx : IfCtx} {rv rv' : IfRegs} {sf sf' : IfFields} {sv sv' : IfStkVals} {s : SymState}
    (h1 : IfCore ctx rv sf sv s) (h2 : IfCore ctx rv' sf' sv' s) : sf.mode = sf'.mode :=
  BitVec.eq_of_toNat_eq (Option.some.inj (h1.state_at.readNat_mode_b.symm.trans h2.state_at.readNat_mode_b))

/-- One iteration of the byte loop, given the guarded store `hStore`. -/
theorem hd_str_iter {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {fld fmax : String}
    {Cont E : SymState → Prop} {kk : ContPost}
    (hStore : ∀ (m0 : Nat) (rv' : IfRegs) (sf' : IfFields) (sv' : IfStkVals) (s' : SymState) (k' : ContPost),
      HdrState ctx m0 rv' sf' sv' s' → (∃ b, rv'.len = .int .u32 (BitVec.ofNat 32 b)) →
      (∀ s'' sf'', HdrState ctx m0 rv' sf'' sv' s'' → sf''.mode = sf'.mode → k'.normal s'') →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k' s' (hdStrStore fld fmax))
    (s0 s1 : SymState) (cp : Nat) (hit : HdIter ctx s0 s1 cp)
    (hC : ∀ s3, HdIter ctx s0 s3 (cp + 1) → hdStrMeas s3 < hdStrMeas s1 → Cont s3)
    (hE : ∀ s3, HdExit ctx s0 s3 → E s3)
    (hkn : ∀ s2, vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s2 [] [] strCond
      (fun vc _ s3 _ _ => vcBranch vc (Cont s3) (E s3)) → kk.normal s2) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kk s1 (strBody fld fmax) := by
  obtain ⟨rv0, sf0, sv0, rv, sf, sv, hc0, h, hmo, hhv, hnx, hle, hbi, hcp, hlt⟩ := hit
  have hc := h.core
  have hhv32 : rv.have_ < 2 ^ 32 := hc.have_lt
  rcases s1 with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hmeas1 : hdStrMeas ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ = rv.have_ - cp :=
    hdStrMeas_eq ctx rv _ _ _ cp hcp hhv32 (by omega)
  rw [hd_strBody_eq', vcStmtGen_block_cons_mk]
  refine if_seq1 (fun s2 => ∃ byte, byte < 256 ∧
      s2 = ⟨mkIfRegs ctx (hdLoopRegs rv (cp + 1) byte), ctx.stkEnv, m, os⟩) (fun _ => rfl) (fun _ => rfl)
    (hd_vc_len_next_copy hc hcp (by omega) (fun byte hb => ⟨byte, hb, rfl⟩)) ?_
  rintro s2 ⟨byte, hb, rfl⟩
  have hc2 : IfCore ctx (hdLoopRegs rv (cp + 1) byte) sf sv
      ⟨mkIfRegs ctx (hdLoopRegs rv (cp + 1) byte), ctx.stkEnv, m, os⟩ :=
    hc.with_regs _ hc.ret_ty (Or.inl ⟨_, rfl⟩) hc.from_ty (Or.inl ⟨_, rfl⟩) hc.bits_le hc.hold_lt
      hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf
  have h2 := hdr_step h hc2 rfl h.lo h.hi h.msg h.headOk (Nat.le_refl _) (Nat.le_refl _) rfl rfl
  rw [vcStmtListGen_singleton_mk]
  refine hStore _ _ sf sv _ _ h2 ⟨byte, rfl⟩ (fun s3 sf3 h3 hmo3 => ?_)
  have hc3 := h3.core
  rcases s3 with ⟨regs3, stk3, m3, os3⟩
  have hr3 : regs3 = mkIfRegs ctx (hdLoopRegs rv (cp + 1) byte) := hc3.regs_eq
  have hs3 : stk3 = ctx.stkEnv := hc3.stack_eq
  subst hr3 hs3
  try dsimp only
  rw [Zlib.Proof.Infback.exitBlock_same_len (s := ⟨mkIfRegs ctx (hdLoopRegs rv (cp + 1) byte), ctx.stkEnv, m3, os3⟩)
    (rLen := (mkIfRegs ctx rv).length) (sLen := ctx.stkEnv.length) rfl rfl]
  apply hkn
  have h3' := h3.hd_mono (Nat.le_refl (ifMeas ctx ⟨mkIfRegs ctx (hdLoopRegs rv (cp + 1) byte), ctx.stkEnv, m3, os3⟩))
  have hlu_len : (mkIfRegs ctx (hdLoopRegs rv (cp + 1) byte)).lookup "len" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits byte), .int .u32) := rfl
  have hlu_cp : (mkIfRegs ctx (hdLoopRegs rv (cp + 1) byte)).lookup "copy" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits (cp + 1)), .int .u32) := rfl
  have hlu_hv : (mkIfRegs ctx (hdLoopRegs rv (cp + 1) byte)).lookup "have" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.have_), .int .u32) := rfl
  have hexit : ∀ lv, lv = byte → (lv ≠ 0 → cp + 1 = rv0.have_) →
      E ⟨mkIfRegs ctx (hdLoopRegs rv (cp + 1) byte), ctx.stkEnv, m3, os3⟩ := fun lv hlv hx =>
    hE _ ⟨rv0, sf0, sv0, _, sf3, sv, cp + 1, lv, hc0, h3', hmo3.trans hmo, hhv, hnx, hle, hbi, rfl,
      by omega, by omega, by rw [hlv]; rfl, by omega, hx⟩
  unfold strCond
  rw [vcExprR_logAnd_mk, vcExprR_var_mk, hlu_len, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  refine hd_vcBranch_u32 (by omega) (fun hne => ?_) (fun hz => vcBranch_i32_zero (hexit byte rfl
    (fun h0 => absurd hz h0)))
  rw [vcExprR_binary_mk, vcExprR_var_mk, hlu_cp, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcExprR_var_mk, hlu_hv, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay]
  erw [Zlib.Proof.Infback.vcBinary_lt_u32_u32]
  refine ⟨trivial, ?_⟩
  have e1 : (BitVec.ofNat IntKind.u32.bits (cp + 1)).toNat = cp + 1 := by
    change (BitVec.ofNat 32 (cp + 1)).toNat = cp + 1; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e2 : (BitVec.ofNat IntKind.u32.bits rv.have_).toNat = rv.have_ := by
    change (BitVec.ofNat 32 rv.have_).toNat = rv.have_; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhv32]
  erw [e1, e2]
  by_cases hlt2 : cp + 1 < rv.have_
  · have hcmp : Sem.cmpOrd .lt ((cp + 1 : Nat) : Int) (rv.have_ : Int) = true := by simp [Sem.cmpOrd]; omega
    simp only [hcmp, ↓reduceIte]
    refine vcBranch_i32_one (vcBranch_i32_one (hC _ ⟨rv0, sf0, sv0, _, sf3, sv, hc0, h3', hmo3.trans hmo,
      hhv, hnx, hle, hbi, rfl, by omega⟩ ?_))
    rw [hdStrMeas_eq ctx (hdLoopRegs rv (cp + 1) byte) _ _ _ (cp + 1) rfl hhv32 (by omega), hmeas1]
    dsimp only [hdLoopRegs]
    omega
  · have hcmp : Sem.cmpOrd .lt ((cp + 1 : Nat) : Int) (rv.have_ : Int) = false := by simp [Sem.cmpOrd]; omega
    simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
    exact vcBranch_i32_zero (vcBranch_i32_zero (hexit byte rfl (fun _ => by omega)))

/-- The byte loop (`hLoop` of the NAME / COMMENT case theorems) with the annotation
`hdStrInv` / `hdStrMeas`, given the guarded store `hStore`. -/
theorem hd_vc_str_loop {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {fld fmax : String}
    (hStore : ∀ (m0 : Nat) (rv' : IfRegs) (sf' : IfFields) (sv' : IfStkVals) (s' : SymState) (k' : ContPost),
      HdrState ctx m0 rv' sf' sv' s' → (∃ b, rv'.len = .int .u32 (BitVec.ofNat 32 b)) →
      (∀ s'' sf'', HdrState ctx m0 rv' sf'' sv' s'' → sf''.mode = sf'.mode → k'.normal s'') →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k' s' (hdStrStore fld fmax)) :
    StrLoopHyp ctx strict contracts n rv sf sv fld fmax (hdStrInv ctx strict) hdStrMeas := by
  intro rv1 s1 k' h1 hcp1 hpos _ hk
  have hit0 : HdIter ctx s1 s1 0 :=
    ⟨rv1, sf, sv, rv1, sf, sv, h1.core, h1.hd_mono (Nat.le_refl _), rfl, rfl, rfl, rfl, rfl,
      by rw [hcp1]; rfl, hpos⟩
  have hexit : ∀ s3, HdExit ctx s1 s3 → k'.normal s3 := by
    intro s3 hex
    obtain ⟨rv0, sf0, sv0, rv', sf', sv', cp', lv, hc0, h', hmo', hhv', hnx', hle', hbi', hcp', hpos', hcple',
      hlen', hlv', hex'⟩ := hex
    have e0 : rv1 = rv0 := IfCore.regs_unique h1.core hc0
    subst e0
    have hm0 : sf.mode = sf0.mode := hd_mode_eq h1.core hc0
    have hmeq : ifMeas ctx s3 = ifMeas ctx s1 := by
      rw [ifMeas_eq h'.core h'.core.state_at.hd_readNat_mode, ifMeas_eq h1.core h1.core.state_at.hd_readNat_mode,
        hmo', ← hm0, hhv', hle', hbi']
    exact hk s3 ⟨rv', sf', sv', cp', lv, h'.hd_mono (by rw [hmeq]; exact h1.meas), hmo'.trans hm0.symm, hhv', hnx',
      hcp', hpos', hcple', hlen', hlv', hex'⟩
  rcases s1 with ⟨regs, stk, m, os⟩
  rw [vcStmtGen_doWhileLoop_mk]
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨fun h => Bool.noConfusion h, 0, hit0⟩, fun nIt s2 hinv => ?_⟩
    obtain ⟨_, _, cp, hit⟩ := hinv
    exact hd_str_iter hStore _ s2 cp hit (fun s3 hit3 _ => ⟨fun h => Bool.noConfusion h, cp + 1, hit3⟩)
      hexit (fun s2 h => h)
  · simp only [↓reduceIte]
    refine ⟨⟨fun _ => rfl, 0, hit0⟩, fun nIt s2 hinv => ?_⟩
    obtain ⟨hmeas, cp, hit⟩ := hinv
    exact hd_str_iter hStore _ s2 cp hit
      (fun s3 hit3 hlt3 => ⟨by rw [hmeas rfl]; exact hlt3, fun _ => rfl, cp + 1, hit3⟩) hexit (fun s2 h => h)

/-- The guarded byte store `if (head && head->fld && state->length < head->fmax)
head->fld[state->length++] = (Bytef)len;` as the loop needs it. -/
abbrev HdStoreHyp (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) (fld fmax : String) : Prop :=
  ∀ (m0 : Nat) (rv' : IfRegs) (sf' : IfFields) (sv' : IfStkVals) (s' : SymState) (k' : ContPost),
    HdrState ctx m0 rv' sf' sv' s' → (∃ b, rv'.len = .int .u32 (BitVec.ofNat 32 b)) →
    (∀ s'' sf'', HdrState ctx m0 rv' sf'' sv' s'' → sf''.mode = sf'.mode → k'.normal s'') →
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k' s' (hdStrStore fld fmax)

/-- `case NAME:` with the loop annotation `hdStrInv` / `hdStrMeas`; open: the guarded store. -/
theorem vc_name_case_loop {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {rest : List AnnStmt}
    (hctr : IfHdrContracts ctx contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (h : HdrState ctx n rv sf sv s) (hmode : sf.mode.toNat = 16186) (hK : IfCaseK ctx n k)
    (hStore : HdStoreHyp ctx strict contracts "name" "name_max")
    (hnext : ∀ rv' sf' sv' s', HdrState ctx n rv' sf' sv' s' → sf'.mode.toNat = 16187 → sf'.length = 0 →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' rest) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (nameTail (hdStrInv ctx strict) hdStrMeas ++ rest) :=
  vc_name_case hctr hrest h hmode hK (hd_vc_str_loop hStore) hnext

/-- `case COMMENT:` with the loop annotation `hdStrInv` / `hdStrMeas`; open: the guarded store. -/
theorem vc_comment_case_loop {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {rest : List AnnStmt}
    (hctr : IfHdrContracts ctx contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (h : HdrState ctx n rv sf sv s) (hmode : sf.mode.toNat = 16187) (hK : IfCaseK ctx n k)
    (hStore : HdStoreHyp ctx strict contracts "comment" "comm_max")
    (hnext : ∀ rv' sf' sv' s', HdrState ctx n rv' sf' sv' s' → sf'.mode.toNat = 16188 →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' rest) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (commentTail (hdStrInv ctx strict) hdStrMeas ++ rest) :=
  vc_comment_case hctr hrest h hmode hK (hd_vc_str_loop hStore) hnext

end Zlib.Proof.InflateMain
