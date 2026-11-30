import Zlib.Proof.Inflate.Main.Dx.Fr

/-!
# `Zlib.Proof.InflateMainDxLenext` — `case LENEXT:` (`DxBody 16201 16202`)

`if (state->extra) { NEEDBITS(state->extra); state->length += BITS(state->extra);
DROPBITS(state->extra); state->back += state->extra; } state->was = state->length;
state->mode = DIST;` — from `IfHead` in LENEXT to `IfHead` in DIST (`dxInvStep`, `tl_head_mk`), or the
`NEEDBITS` exit to `inf_leave` (`tl_leave_nb`).  Open input: gap G50 (`DxG50`).
-/

namespace Zlib.Proof.InflateMain.Dx

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl
open Zlib.Proof.Infback (infStatePtrTy)

set_option maxRecDepth 200000

def dxExE : CExpr := .arrow (.var "state") "extra"

/-- The `extra` field as read from memory (the `NEEDBITS` count). -/
noncomputable def dxExFn (ctx : IfCtx) (s : SymState) : Nat :=
  (readNatField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "extra").getD 0

def dxNeedE (ctx : IfCtx) (strict : Bool) : AnnStmt :=
  .doWhileLoop
    (.block [
      .whileLoop (.binary .lt (.var "bits") (.cast (.int .u32) (.paren dxExE)))
        (ifPullbyteAnn .none .none .none .dec .dec .dec none none none)
        (ifNeedbitsInvM ctx strict (dxExFn ctx)) ifNeedbitsMeas ])
    (.lit 0) (fun s0 _ s1 => s1 = s0) (fun _ => 0)

def dxBitsE (e : CExpr) : CExpr :=
  .paren (.binary .bitAnd (.cast (.int .u32) (.var "hold"))
    (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 .U) (.paren e))) (.lit 1))))

def dxDropE (e : CExpr) : AnnStmt :=
  .doWhileLoop
    (.block [
      .expr (.assign .shrEq (.var "hold") (.paren e)),
      .expr (.assign .subEq (.var "bits") (.cast (.int .u32) (.paren e))) ])
    (.lit 0) (fun s0 _ s1 => s1 = s0) (fun _ => 0)

def dxLeIf (ctx : IfCtx) (strict : Bool) : AnnStmt :=
  .ifStmt dxExE
    (.block [dxNeedE ctx strict,
      .expr (.assign .addEq (.arrow (.var "state") "length") (dxBitsE dxExE)),
      dxDropE dxExE,
      .expr (.assign .addEq (.arrow (.var "state") "back") dxExE)])
    none

def dxLeB (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  [dxLeIf ctx strict,
   .expr (.assign .eq (.arrow (.var "state") "was") (.arrow (.var "state") "length")),
   .expr (.assign .eq (.arrow (.var "state") "mode") (.var "DIST"))]

theorem dx_leB_erase (ctx : IfCtx) (strict : Bool) : AnnStmt.eraseList (dxLeB ctx strict) = dxLenextItems := rfl

theorem dx_leB_nolabel (ctx : IfCtx) (strict : Bool) (lbl : String) :
    AnnStmt.annHasLabelList lbl (dxLeB ctx strict) = false := rfl

theorem dx_fl_extra (ctx : IfCtx) :
    fieldLayout? ctx.prog.tags (.structTy "inflate_state") "extra" = some (116, .int .u32) :=
  (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
    (by zlib_schema_field_tac : inflateStateSchema.field? "extra" = some _)
theorem dx_fl_length (ctx : IfCtx) :
    fieldLayout? ctx.prog.tags (.structTy "inflate_state") "length" = some (108, .int .u32) :=
  (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
    (by zlib_schema_field_tac : inflateStateSchema.field? "length" = some _)
theorem dx_fl_offset (ctx : IfCtx) :
    fieldLayout? ctx.prog.tags (.structTy "inflate_state") "offset" = some (112, .int .u32) :=
  (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
    (by zlib_schema_field_tac : inflateStateSchema.field? "offset" = some _)
theorem dx_fl_was (ctx : IfCtx) :
    fieldLayout? ctx.prog.tags (.structTy "inflate_state") "was" = some (8320, .int .u32) :=
  (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
    (by zlib_schema_field_tac : inflateStateSchema.field? "was" = some _)

theorem dx_rd_extra {ctx : IfCtx} {m : Mem} {sf : IfFields} (h : IfStateAt ctx m sf) :
    Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((116 : Nat) : Int)))
      (.int .u32) = some (.int .u32 sf.extra) :=
  h (116, 4, .int .u32, fun sf => .int .u32 sf.extra) (by simp [ifFieldTable])
theorem dx_rd_length {ctx : IfCtx} {m : Mem} {sf : IfFields} (h : IfStateAt ctx m sf) :
    Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((108 : Nat) : Int)))
      (.int .u32) = some (.int .u32 sf.length) :=
  h (108, 4, .int .u32, fun sf => .int .u32 sf.length) (by simp [ifFieldTable])
theorem dx_rd_offset {ctx : IfCtx} {m : Mem} {sf : IfFields} (h : IfStateAt ctx m sf) :
    Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((112 : Nat) : Int)))
      (.int .u32) = some (.int .u32 sf.offset) :=
  h (112, 4, .int .u32, fun sf => .int .u32 sf.offset) (by simp [ifFieldTable])

/-- `state->fld` (a `u32` field) read in a state that only knows `state` in its registers. -/
theorem dx_rd_s0 {ctx : IfCtx} {contracts : ContractEnv} {s0 : SymState} {fld : String} {off : Nat}
    {v : BitVec 32} {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hlu : s0.regs.lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy))
    (hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .int .u32))
    (hblk : ∃ blk, s0.mem.blocks ctx.iw.stBid = some blk)
    (hrd : Sem.readVal ctx.prog.tags s0.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + (off : Nat)))
      (.int .u32) = some (.int .u32 v))
    (hK : K (.int .u32 v) (.int .u32) s0 [] []) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s0 [] [] (.arrow (.var "state") fld) K := by
  rcases s0 with ⟨regs, stk, m, os⟩
  dsimp only at hlu hblk hrd
  rw [vcExprR_arrow_mk, vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual, infStatePtrTy]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  rw [hrd]
  exact ⟨rfl, hblk, (fun _ hp => by cases hp), hK⟩

theorem dx_vcBranch_both {k : IntKind} {v : BitVec k.bits} {Kt Kf : Prop} (ht : Kt) (hf : Kf) :
    vcBranch (.int k v) Kt Kf := by
  unfold vcBranch vcTruthy; exact ⟨fun _ => ht, fun _ => hf⟩

theorem dx_shl_one (x : Nat) : 1 <<< x = 2 ^ x := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

/-- The `if (state->extra) { … }` statement of LENEXT. -/
theorem dx_le_ifstmt {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s) (hX : sf.extra.toNat ≤ 15)
    (hLb : sf.length.toNat + (1 <<< sf.extra.toNat) - 1 ≤ 258) (hL1 : 1 ≤ sf.length.toNat)
    (hB0 : 0 ≤ sf.back.toInt) (hB15 : sf.back.toInt ≤ 15)
    (hg : ∀ rv' s', IfCore ctx rv' sf sv s' → rv'.have_ = 0 → NbAgree rv rv' → s'.mem = s.mem →
      k.onGoto "inf_leave" s')
    (hk : ∀ rv1 (L1 B1 : BitVec 32) s1, IfCore ctx rv1 { sf with length := L1, back := B1 } sv s1 →
      1 ≤ L1.toNat → L1.toNat ≤ 258 → 0 ≤ B1.toInt → B1.toInt ≤ 30 → rv1.ret = rv.ret →
      rv1.out = rv.out → rv1.have_ ≤ rv.have_ →
      ifProg rv1.left rv1.have_ rv1.bits ≤ ifProg rv.left rv.have_ rv.bits → rv1.left = rv.left →
      DxFr ctx s.mem s1.mem → s1.os = s.os → k.normal s1) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s (dxLeIf ctx strict) := by
  have h2X : 1 ≤ 2 ^ sf.extra.toNat := Nat.one_le_two_pow
  rw [dx_shl_one] at hLb
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold dxLeIf
  rw [vcStmtGen_ifStmt_none_mk]
  unfold dxExE
  refine if_read_state_u32 hc (dx_fl_extra ctx) (dx_rd_extra hc.state_at) (by simp) rfl ?_
  refine dx_vcBranch_both ?_ ?_
  rotate_left
  · exact hk rv sf.length sf.back _ hc hL1 (by omega) hB0 (by omega) rfl rfl (Nat.le_refl _)
      (Nat.le_refl _) rfl (DxFr.refl _ _) rfl
  rw [vcStmtGen_block_cons_mk]
  have hfn : dxExFn ctx ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ = sf.extra.toNat := by
    unfold dxExFn
    rw [IfStateAt.readNat_u32 hc.state_at (fld := "extra") (off := 116) (get := fun sf => sf.extra)
      (by simp [ifFieldTable]) (by zlib_schema_field_tac)]
    rfl
  refine if_seq1 (fun s1 => ∃ rv1, IfCore ctx rv1 sf sv s1 ∧ sf.extra.toNat ≤ rv1.bits ∧ NbAgree rv rv1 ∧
      rv1.have_ ≤ rv.have_ ∧ s1.mem = m ∧ s1.os = os) (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · unfold dxNeedE
    refine vc_needbitsM (e := dxExE) (nValFn := dxExFn ctx) (ik := .u32) (nbv := sf.extra) hc
      (by rw [hfn]; omega) (by rw [hfn]; rfl) ?_ ?_ ?_
    · intro rv1 s1 K hc1 _ _ hK
      exact if_read_state_u32 hc1 (dx_fl_extra ctx) (dx_rd_extra hc1.state_at) (by simp) rfl hK
    · intro rv' s' hc' h0 _ hag hmem _
      show k.onGoto "inf_leave" (s'.exitBlock _ _)
      rw [Zlib.Proof.Infback.exitBlock_same_len (s := s') (rLen := (mkIfRegs ctx rv).length)
        (sLen := ctx.stkEnv.length) (by rw [hc'.regs_eq]; rfl) (by rw [hc'.stack_eq])]
      exact hg rv' s' hc' h0 hag hmem
    · intro rv' s' hc' hle' _ hag hhv hmem hos
      exact ⟨rv', hc', by rw [← hfn]; exact hle', hag, hhv, hmem, hos⟩
  rintro s1 ⟨rv1, hc1, hb1, hag1, hhv1, hm1, ho1⟩
  have hh64 := hc1.hold_lt
  have hX32 : sf.extra.toNat < 32 := by omega
  have hnbv : valIntNum .u32 sf.extra = (sf.extra.toNat : Int) := rfl
  -- `state->length += BITS(state->extra);`
  refine if_seq1 (fun s2 => IfCore ctx rv1
      { sf with length := sf.length + BitVec.ofNat 32 (rv1.hold % 2 ^ sf.extra.toNat) } sv s2 ∧
      s2.regs = mkIfRegs ctx rv1 ∧ s2.os = s1.os ∧ MemMutRange s1.mem s2.mem ctx.iw.stBid 108 (108 + 4))
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · refine dx_vc_st_add_u32 (fld := "length") (foff := 108) hc1 (dx_fl_length ctx) (fun K hK => ?_)
      (hc1.state_at (108, 4, .int .u32, fun sf => .int .u32 sf.length) (by simp [ifFieldTable]))
      (by decide) (by decide)
      (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
      (fun s' hc' hr _ ho hmut => ⟨hc', hr, ho, hmut⟩)
    unfold dxBitsE
    exact dx_vc_bits_e (hold := rv1.hold) (by rw [hc1.regs_eq]; rfl) hh64 hX32 hnbv (by simp)
      (fun K' hK' => if_read_state_u32 hc1 (dx_fl_extra ctx) (dx_rd_extra hc1.state_at) (by simp) rfl hK') hK
  rintro s2 ⟨hc2, hr2, ho2, hmut2⟩
  -- `DROPBITS(state->extra);`
  refine if_seq1 (fun s3 => IfCore ctx { rv1 with hold := rv1.hold / 2 ^ sf.extra.toNat, bits := rv1.bits - sf.extra.toNat }
      { sf with length := sf.length + BitVec.ofNat 32 (rv1.hold % 2 ^ sf.extra.toNat) } sv s3 ∧
      s3.mem = s2.mem ∧ s3.os = s2.os)
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · unfold dxDropE
    refine vc_dropbits_expr (ik := .u32) (nbv := sf.extra) (n := sf.extra.toNat) hc2 hb1 hnbv ?_
      (fun s' hc' hm ho => ⟨hc', hm, ho⟩)
    intro s0 K hlu _ hm0 _ hK
    obtain ⟨stblk, hstb, _⟩ := hc2.base.st_meta
    exact dx_rd_s0 hlu (dx_fl_extra ctx) ⟨stblk, by rw [hm0]; exact hstb⟩
      (by rw [hm0]; exact dx_rd_extra (sf := { sf with length := sf.length + BitVec.ofNat 32 (rv1.hold % 2 ^ sf.extra.toNat) }) hc2.state_at) hK
  rintro s3 ⟨hc3, hm3, ho3⟩
  -- `state->back += state->extra;`
  rcases s3 with ⟨regs3, stk3, m3, os3⟩
  rw [vcStmtListGen_singleton_mk]
  refine dx_vc_back_add hc3 (fun K hK => if_read_state_u32 hc3 (dx_fl_extra ctx)
    (dx_rd_extra hc3.state_at) (by simp) rfl hK) (fun s' hc' hr hs ho hmut => ?_)
  show k.normal (s'.exitBlock _ _)
  rw [Zlib.Proof.Infback.exitBlock_same_len (s := s') (rLen := (mkIfRegs ctx rv).length)
    (sLen := ctx.stkEnv.length) (by rw [hc'.regs_eq]; rfl) (by rw [hc'.stack_eq])]
  have hW : (BitVec.ofNat 32 (rv1.hold % 2 ^ sf.extra.toNat)).toNat = rv1.hold % 2 ^ sf.extra.toNat := by
    rw [BitVec.toNat_ofNat]
    have : rv1.hold % 2 ^ sf.extra.toNat < 2 ^ sf.extra.toNat := Nat.mod_lt _ (by omega)
    have : 2 ^ sf.extra.toNat ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hX
    omega
  have hmodlt : rv1.hold % 2 ^ sf.extra.toNat < 2 ^ sf.extra.toNat := Nat.mod_lt _ (by omega)
  have hL1v : (sf.length + BitVec.ofNat 32 (rv1.hold % 2 ^ sf.extra.toNat)).toNat =
      sf.length.toNat + rv1.hold % 2 ^ sf.extra.toNat := by
    rw [BitVec.toNat_add, hW]
    have : sf.length.toNat + rv1.hold % 2 ^ sf.extra.toNat < 2 ^ 32 := by omega
    exact Nat.mod_eq_of_lt this
  have hX31 : sf.back.toInt + (sf.extra.toNat : Int) < 2 ^ 31 := by omega
  have hBv := dxBackAdd_toInt (w := sf.extra) hB0 hX31
  obtain ⟨a1, _, _, _, a5, _, a7, _, a9⟩ := hag1
  refine hk _ _ _ s' hc' (by rw [hL1v]; omega) (by rw [hL1v]; omega) (by rw [hBv]; omega)
    (by rw [hBv]; omega) a1 a5 hhv1 (by unfold ifProg; dsimp only; rw [a7]; omega) a7 ?_ ?_
  · have h1 : DxFr ctx m s2.mem := by rw [← hm1]; exact DxFr.of_mut hmut2 (Or.inl (by decide))
    have h2 : DxFr ctx s2.mem m3 := DxFr.of_eq hm3
    exact (h1.trans h2).trans (DxFr.of_mut hmut (Or.inr (by decide)))
  · dsimp only at ho3 ⊢
    rw [ho, ho3, ho2, ho1]

theorem dx_rd_back {ctx : IfCtx} {m : Mem} {sf : IfFields} (h : IfStateAt ctx m sf) :
    readIntField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "back" = some sf.back.toInt := by
  unfold readIntField?
  rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl,
    readField?_state_eq (ctx := ctx) (fd := ⟨"back", 8316, .int .i32, 4, 4⟩),
    h (8316, 4, .int .i32, fun sf => .int .i32 sf.back) (by simp [ifFieldTable])]
  rfl

theorem dx_meas_le {m m' l h b l' h' b' : Nat} (hm : 16199 ≤ m ∧ m ≤ 16205) (hm' : 16199 ≤ m' ∧ m' ≤ 16205)
    (hp : ifProg l' h' b' ≤ ifProg l h b) : ifMeasOf m' l' h' b' ≤ ifMeasOf m l h b := by
  have ht : ∀ x, 16199 ≤ x → x ≤ 16205 → ifTerminal x = false := by
    intro x h1 h2; show (decide (16208 ≤ x) || decide (x < 16180)) = false; simp; omega
  have hr : ∀ x, 16199 ≤ x → x ≤ 16205 → ifRank x = 3 := by
    intro x h1 h2
    show (if x = 16206 ∨ x = 16207 then 0 else if x = 16191 ∨ x = 16192 then 1
      else if x = 16194 ∨ x = 16195 then 2 else 3) = 3
    have n1 : ¬(x = 16206 ∨ x = 16207) := by omega
    have n2 : ¬(x = 16191 ∨ x = 16192) := by omega
    have n3 : ¬(x = 16194 ∨ x = 16195) := by omega
    simp only [n1, n2, n3, ↓reduceIte]
  unfold ifMeasOf
  rw [ht m hm.1 hm.2, ht m' hm'.1 hm'.2, hr m hm.1 hm.2, hr m' hm'.1 hm'.2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

/-- `case LENEXT:` as a falling-through body (modulo gap G50). -/
theorem dx_lenext_body {ctx : IfCtx} {strict : Bool} (hg50 : DxG50 ctx) :
    DxBody ctx strict 16201 16202 dxLenextItems := by
  refine ⟨dxLeB ctx strict, dx_leB_erase ctx strict, dx_leB_nolabel ctx strict, by simp [dxLeB], ?_⟩
  intro n kp R hK _ hRl hnext rv sf sv s hh hm hn
  have hc := hh.core
  have hmo : 16199 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by omega
  obtain ⟨lcode, dcode, lb, db, len, off, ex, was, back, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11,
    _, _, m1, _, _, _⟩ := (tlModeCl_of_inv hh.inv) sf.mode.toNat hc.state_at.readNat_mode |>.2.2 hmo
  obtain ⟨c1, c2, c3, c4, c5⟩ := m1 hm
  have eL : len = sf.length.toNat := by
    rw [IfStateAt.readNat_u32 hc.state_at (fld := "length") (off := 108) (get := fun sf => sf.length)
      (by simp [ifFieldTable]) (by zlib_schema_field_tac)] at g5
    exact (Option.some.inj g5).symm
  have eX : ex = sf.extra.toNat := by
    rw [IfStateAt.readNat_u32 hc.state_at (fld := "extra") (off := 116) (get := fun sf => sf.extra)
      (by simp [ifFieldTable]) (by zlib_schema_field_tac)] at g7
    exact (Option.some.inj g7).symm
  have eB : back = sf.back.toInt := by
    rw [dx_rd_back hc.state_at] at g9; exact (Option.some.inj g9).symm
  subst eL eX eB
  have hnl : ∀ (a b : AnnStmt), (∀ lbl, AnnStmt.annHasLabel lbl a = false) →
      (∀ lbl, AnnStmt.annHasLabel lbl b = false) → ∀ lbl, AnnStmt.annHasLabelList lbl (a :: b :: R) = false :=
    fun a b ha hb lbl => by simp only [AnnStmt.annHasLabelList, ha, hb, Bool.false_or]; exact hRl lbl
  have hnl1 : ∀ (a : AnnStmt), (∀ lbl, AnnStmt.annHasLabel lbl a = false) →
      ∀ lbl, AnnStmt.annHasLabelList lbl (a :: R) = false :=
    fun a ha lbl => by simp only [AnnStmt.annHasLabelList, ha, Bool.false_or]; exact hRl lbl
  show vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) kp s
    (dxLeIf ctx strict :: _ :: _ :: R)
  refine if_seq1 (fun s1 => ∃ (rv1 : IfRegs) (L1 B1 : BitVec 32), IfCore ctx rv1 { sf with length := L1, back := B1 } sv s1 ∧
      1 ≤ L1.toNat ∧ L1.toNat ≤ 258 ∧ 0 ≤ B1.toInt ∧ B1.toInt ≤ 30 ∧ rv1.ret = rv.ret ∧
      rv1.out = rv.out ∧ rv1.have_ ≤ rv.have_ ∧
      ifProg rv1.left rv1.have_ rv1.bits ≤ ifProg rv.left rv.have_ rv.bits ∧ rv1.left = rv.left ∧
      DxFr ctx s.mem s1.mem ∧ s1.os = s.os)
    (fun _ => rfl) (hnl _ _ (fun _ => rfl) (fun _ => rfl))
    (dx_le_ifstmt hc c2 c3 c1 c4 c5
      (fun rv' s' hc' h0 hag hmem => hK.2 s' (tl_leave_nb hh ⟨by omega, by omega⟩ hc' h0 hag hmem))
      (fun rv1 L1 B1 s1 hc1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
        ⟨rv1, L1, B1, hc1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩)) ?_
  rintro s1 ⟨rv1, L1, B1, hc1, hL1a, hL1b, hB1a, hB1b, hret1, hout1, hhv1, hprog1, hlf1, hfr1, hos1⟩
  -- `state->was = state->length;`
  refine if_seq1 (fun s2 => IfCore ctx rv1 { sf with length := L1, back := B1, was := L1 } sv s2 ∧
      s2.os = s1.os ∧ MemMutRange s1.mem s2.mem ctx.iw.stBid 8320 (8320 + 4))
    (fun _ => rfl) (hnl1 _ (fun _ => rfl)) ?_ ?_
  · refine vc_st_set_e (sf' := { sf with length := L1, back := B1, was := L1 }) hc1 (dx_fl_was ctx) rfl
      (fun K hK => if_read_state_u32 hc1 (dx_fl_length ctx) (dx_rd_length hc1.state_at) (by simp) rfl hK)
      (fun _ _ => Zlib.Proof.Infback.vcCast_u32_id _) ⟨_, rfl⟩ rfl (sizeofTy_int _ _) (alignofTy_int _ _)
      (by decide) (by decide) (by decide)
      (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
      (fun s' hc' _ _ ho hmut => ⟨hc', ho, hmut⟩)
  rintro s2 ⟨hc2, hos2, hmut2⟩
  -- `state->mode = DIST;`
  refine if_seq1 (fun s3 => IfCore ctx rv1 { sf with length := L1, back := B1, was := L1, mode := BitVec.ofNat 32 16202 } sv s3 ∧ s3.os = s2.os ∧ MemMutRange s2.mem s3.mem ctx.iw.stBid 8 (8 + 4))
    (fun _ => rfl) hRl ?_ ?_
  · exact vc_set_mode_mut hc2 rfl rfl
      (ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_DIST) (by decide)
      (fun s' hc' ho _ _ hmut => ⟨hc', ho, hmut⟩)
  rintro s3 ⟨hc3, hos3, hmut3⟩
  have hfrT : DxFr ctx s.mem s3.mem :=
    (hfr1.trans (DxFr.of_mut hmut2 (Or.inr (by decide)))).trans (DxFr.of_mut hmut3 (Or.inl (by decide)))
  have hmd3 : ({ sf with length := L1, back := B1, was := L1, mode := BitVec.ofNat 32 16202 } : IfFields).mode.toNat
      = 16202 := rfl
  have tabs := dx_tabs hg50 hh.inv hfrT
  have hinv3 : InflateStateInv ctx.prog.tags ctx.gEnv s3.mem ctx.strm ctx.iw :=
    dxInvStep hh.inv hc.state_at hc3.state_at rfl hmo (by rw [hmd3]; decide) hc.base hc3.base hc.frame
      hc3.frame tabs.1 tabs.2 ⟨by show -1 ≤ B1.toInt; omega, by show B1.toInt ≤ 256; omega⟩
      ⟨fun h => absurd h (by rw [hmd3]; decide), fun _ => ⟨hL1a, hL1b, rfl, hB1a, hB1b⟩,
        fun h => absurd h (by rw [hmd3]; decide), fun h => absurd h (by rw [hmd3]; decide)⟩
  have hmsg3 : IfMsgOk ctx s3.mem := IfMsgOk.of_pres hh.msg (hfrT.1 _ ctx.sb_ne_st)
    (fun b blk hb hk => hfrT.1 b (hc.glob_ne_st hb hk))
  have hh3 := tl_head_mk hh ⟨by omega, by omega⟩ hc3 hinv3 hmsg3 (by rw [hmd3]; decide)
    (fun _ => hret1.trans (hh.ret0 (by rw [hm]; decide))) hout1 hhv1 rfl rfl
    (fun b hb _ _ => hfrT.1 b hb) (hh.lf.2.2.of_sb_eq (hfrT.1 _ ctx.sb_ne_st)) (by first | rfl | assumption | exact (by assumption : NbAgree _ _).2.2.2.2.2.2.1)
    (hh.lf.1.2.2.1.of_oth hc (readField?_congr_block _ (hfrT.1 _ ctx.sb_ne_st)) (fun b _ _ hst => hfrT.1 b hst))
  refine hnext rv1 _ sv s3 hh3 hmd3 (fun hs => ?_)
  rw [hc3.ifMeas_eq']
  have := hn hs
  rw [hc.ifMeas_eq'] at this
  exact Nat.le_trans (dx_meas_le hmo (by rw [hmd3]; decide) hprog1) this

end Zlib.Proof.InflateMain.Dx
