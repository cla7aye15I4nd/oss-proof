import Zlib.Proof.Inflate.Main.Stored

/-!
# `Zlib.Proof.InflateMainTable` — the TABLE header (items 93..102), VC level

`if_bits_plus_expr` (`BITS(n) + c`), `vc_if_table_field` (`state->nlen/ndist/ncode = BITS(n) + c;`),
`vc_if_table_check` (`if (state->nlen > 286 || state->ndist > 30) { msg; mode = BAD; break; }`),
`vc_table_head` (the whole header up to `state->mode = LENLENS;`, continuation `ifLenlensAnn`).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (annotateInfbackListAux infStatePtrTy)

set_option maxRecDepth 200000

theorem if_bv_add_small {x c : Nat} :
    BitVec.ofNat IntKind.u32.bits x +
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (c : Int)).toInt =
      BitVec.ofNat IntKind.u32.bits (x + c) := by
  change BitVec.ofNat 32 x + BitVec.ofInt 32 (BitVec.ofInt 32 (c : Int)).toInt = _
  rw [BitVec.ofInt_toInt, BitVec.ofInt_natCast, BitVec.ofNat_add_ofNat]; rfl

/-- `BITS(n) + c` -/
theorem if_bits_plus_expr {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {n c : Nat} {sfx1 sfx2 sfx3 : LitSuffix} {lb1 lb2 lb3 : LitRadix} {raw1 raw2 raw3 : Option String}
    {sfx0 : LitSuffix} {lb0 : LitRadix} {raw0 : Option String}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hregs : s.regs = mkIfRegs ctx rv) (hh64 : rv.hold < 2 ^ 64) (hn : n < 31)
    (hmv : "hold" ∉ mv)
    (hK : K (.int .u32 (BitVec.ofNat 32 (rv.hold % 2 ^ n + c))) (.int .u32) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh
      (.binary .add
        (.paren (.binary .bitAnd (.cast (.int .u32) (.var "hold"))
          (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 sfx1 lb1 raw1) (.paren (.lit n .i32 sfx0 lb0 raw0))))
            (.lit 1 .i32 sfx2 lb2 raw2)))))
        (.lit c .i32 sfx3 lb3 raw3)) K := by
  have hlu_h : s.regs.lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := by rw [hregs]; rfl
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcExprR_binary_mk]
  have hnbv : valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits (n : Int)) = (n : Int) := by
    change (BitVec.ofInt 32 (n : Int)).toInt = (n : Int)
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  refine vc_bits_reg (ctx := ctx) (n := n) (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits n)
    hlu_h hh64 (by omega) hnbv hmv (fun K' hK' => by rw [vcExprR_lit_mk]; exact hK') ?_
  rw [vcExprR_lit_mk]
  have hL : Sem.ofIntCast .i32 (c : Int) = .int .i32 (BitVec.ofInt IntKind.i32.bits (c : Int)) := rfl
  rw [hL]
  erw [Zlib.Proof.Infback.vcBinary_add_u32_i32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [if_bv_add_small (x := rv.hold % 2 ^ n) (c := c)]
  exact hK

theorem IfCore.hold64 {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hc : IfCore ctx rv sf sv s) : rv.hold < 2 ^ 64 := by
  have h1 := hc.hold_lt; have h2 := hc.bits_le
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))

theorem if_fl_u32 (ctx : IfCtx) (fld : String) (off : Nat)
    (h : inflateStateSchema.field? fld = some ⟨fld, off, .int .u32, 4, 4⟩) :
    fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .int .u32) :=
  (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl h

/-- `state->fld = BITS(n) + c;` for a `u32` field (generic; `hsame` / `hnew` describe `sf'`). -/
theorem vc_if_table_field {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf sf' : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {fld : String} {off n c : Nat}
    {sfx1 sfx2 sfx3 : LitSuffix} {lb1 lb2 lb3 : LitRadix} {raw1 raw2 raw3 : Option String}
    {sfx0 : LitSuffix} {lb0 : LitRadix} {raw0 : Option String}
    (hc : IfCore ctx rv sf sv s) (hn : n < 31)
    (hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .int .u32))
    (hoff_al : off % 4 = 0) (hfit : off + 4 ≤ 8328)
    (hsame : ∀ e ∈ ifFieldTable, (e.1 + e.2.1 ≤ off ∨ off + 4 ≤ e.1) → e.2.2.2 sf' = e.2.2.2 sf)
    (hnew : ∀ e ∈ ifFieldTable, ¬ (e.1 + e.2.1 ≤ off ∨ off + 4 ≤ e.1) →
      e.1 = off ∧ e.2.2.1 = .int .u32 ∧ e.2.2.2 sf' = .int .u32 (BitVec.ofNat 32 (rv.hold % 2 ^ n + c)))
    (hk : ∀ s', IfCore ctx rv sf' sv s' → s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s'.os = s.os → MemMutRange s.mem s'.mem ctx.iw.stBid off (off + 4) → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") fld)
        (.binary .add
          (.paren (.binary .bitAnd (.cast (.int .u32) (.var "hold"))
            (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 sfx1 lb1 raw1) (.paren (.lit n .i32 sfx0 lb0 raw0))))
              (.lit 1 .i32 sfx2 lb2 raw2)))))
          (.lit c .i32 sfx3 lb3 raw3)))) :=
  vc_st_set_e (sf' := sf') (sz := 4) (al := 4) hc hfl rfl
    (fun _ hK => if_bits_plus_expr hc.regs_eq hc.hold64 hn List.not_mem_nil hK)
    (fun _ _ => Zlib.Proof.Infback.vcCast_u32_id _) ⟨_, rfl⟩ rfl (sizeofTy_int _ _) (alignofTy_int _ _)
    ⟨2, rfl⟩ hoff_al hfit hsame hnew hk

/-- `state->nlen = BITS(5) + 257;` etc. (one instance per field). -/
theorem vc_if_set_nlen {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {n c : Nat}
    {sfx1 sfx2 sfx3 : LitSuffix} {lb1 lb2 lb3 : LitRadix} {raw1 raw2 raw3 : Option String}
    {sfx0 : LitSuffix} {lb0 : LitRadix} {raw0 : Option String}
    (hc : IfCore ctx rv sf sv s) (hn : n < 31)
    (hk : ∀ s', IfCore ctx rv { sf with nlen := BitVec.ofNat 32 (rv.hold % 2 ^ n + c) } sv s' →
      s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s'.os = s.os → MemMutRange s.mem s'.mem ctx.iw.stBid 148 (148 + 4) → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") "nlen")
        (.binary .add
          (.paren (.binary .bitAnd (.cast (.int .u32) (.var "hold"))
            (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 sfx1 lb1 raw1) (.paren (.lit n .i32 sfx0 lb0 raw0))))
              (.lit 1 .i32 sfx2 lb2 raw2)))))
          (.lit c .i32 sfx3 lb3 raw3)))) :=
  vc_if_table_field hc hn (if_fl_u32 ctx "nlen" 148 (by zlib_schema_field_tac)) (by decide) (by decide)
    (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
    (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
    hk


theorem vc_if_set_ndist {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {n c : Nat}
    {sfx1 sfx2 sfx3 : LitSuffix} {lb1 lb2 lb3 : LitRadix} {raw1 raw2 raw3 : Option String}
    {sfx0 : LitSuffix} {lb0 : LitRadix} {raw0 : Option String}
    (hc : IfCore ctx rv sf sv s) (hn : n < 31)
    (hk : ∀ s', IfCore ctx rv { sf with ndist := BitVec.ofNat 32 (rv.hold % 2 ^ n + c) } sv s' →
      s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s'.os = s.os → MemMutRange s.mem s'.mem ctx.iw.stBid 152 (152 + 4) → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") "ndist")
        (.binary .add
          (.paren (.binary .bitAnd (.cast (.int .u32) (.var "hold"))
            (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 sfx1 lb1 raw1) (.paren (.lit n .i32 sfx0 lb0 raw0))))
              (.lit 1 .i32 sfx2 lb2 raw2)))))
          (.lit c .i32 sfx3 lb3 raw3)))) :=
  vc_if_table_field hc hn (if_fl_u32 ctx "ndist" 152 (by zlib_schema_field_tac)) (by decide) (by decide)
    (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
    (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
    hk


theorem vc_if_set_ncode {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {n c : Nat}
    {sfx1 sfx2 sfx3 : LitSuffix} {lb1 lb2 lb3 : LitRadix} {raw1 raw2 raw3 : Option String}
    {sfx0 : LitSuffix} {lb0 : LitRadix} {raw0 : Option String}
    (hc : IfCore ctx rv sf sv s) (hn : n < 31)
    (hk : ∀ s', IfCore ctx rv { sf with ncode := BitVec.ofNat 32 (rv.hold % 2 ^ n + c) } sv s' →
      s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s'.os = s.os → MemMutRange s.mem s'.mem ctx.iw.stBid 144 (144 + 4) → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") "ncode")
        (.binary .add
          (.paren (.binary .bitAnd (.cast (.int .u32) (.var "hold"))
            (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 sfx1 lb1 raw1) (.paren (.lit n .i32 sfx0 lb0 raw0))))
              (.lit 1 .i32 sfx2 lb2 raw2)))))
          (.lit c .i32 sfx3 lb3 raw3)))) :=
  vc_if_table_field hc hn (if_fl_u32 ctx "ncode" 144 (by zlib_schema_field_tac)) (by decide) (by decide)
    (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
    (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
    hk



theorem if_vcBinary_gt_u32_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 : BitVec IntKind.u32.bits) (bv2 : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .gt (.int .u32 bv1) (.int .u32) (.int .i32 bv2) (.int .i32) K =
      (True ∧ K (.int .i32 (if Sem.cmpOrd .gt (bv1.toNat : Int)
        ((BitVec.ofInt IntKind.u32.bits bv2.toInt).toNat : Int) then 1 else 0)) (.int .i32)) := by
  have hb : BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int) = bv1 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change (True ∧ K (.int .i32 (if Sem.cmpOrd .gt
    ((BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat : Int)
    ((BitVec.ofInt IntKind.u32.bits bv2.toInt).toNat : Int) then 1 else 0)) (.int .i32)) = _
  rw [hb]

/-- `state->fld` read for a `u32` field. -/
theorem if_read_state_u32 {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {fld : String} {off : Nat} {v : BitVec 32}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IfCore ctx rv sf sv s)
    (hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .int .u32))
    (hrd : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + (off : Nat)))
      (.int .u32) = some (.int .u32 v))
    (hmv : "state" ∉ mv) (hmh : mh = [])
    (hK : K (.int .u32 v) (.int .u32) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh
      (.arrow (.var "state") fld) K := by
  subst hmh
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st, vcVarCont_some]
  refine ⟨by decide, hmv, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  obtain ⟨stblk, hstb, _⟩ := hc.st_blk8328
  dsimp only at hrd
  rw [hrd]
  exact ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), hK⟩

/-- `if (state->nlen > 286 || state->ndist > 30) { msg; state->mode = BAD; break; }` -/
theorem vc_if_table_check {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {sfx1 sfx2 : LitSuffix} {lb1 lb2 : LitRadix} {raw1 raw2 : Option String}
    (hc : IfCore ctx rv sf sv s)
    (hbad : ∀ s' bid,
      IfCore ctx rv { sf with mode := BitVec.ofNat 32 M_BAD } sv s' →
      s'.os = s.os → s.mem.blocks bid = none → ctx.mIn.blocks bid = none →
      readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) →
      (∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) →
      IfBadChain ctx s.mem s'.mem → CString s'.mem (.ptr bid 0) → k.onBreak s')
    (hok : sf.nlen.toNat ≤ 286 → sf.ndist.toNat ≤ 30 → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt (.logOr (.binary .gt (.arrow (.var "state") "nlen") (.lit 286 .i32 sfx1 lb1 raw1))
          (.binary .gt (.arrow (.var "state") "ndist") (.lit 30 .i32 sfx2 lb2 raw2)))
        (.block [ .expr (.assign .eq (.arrow (.var "strm") "msg")
            (.cast (.ptr (.const_ (.int .i8))) (.strLit "too many length or distance symbols"))),
          .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")), .breakStmt ]) none) := by
  have r12 : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((148 : Nat) : Int)))
      (.int .u32) = some (.int .u32 sf.nlen) :=
    hc.state_at (148, 4, .int .u32, fun sf => .int .u32 sf.nlen) (by simp [ifFieldTable])
  have r13 : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((152 : Nat) : Int)))
      (.int .u32) = some (.int .u32 sf.ndist) :=
    hc.state_at (152, 4, .int .u32, fun sf => .int .u32 sf.ndist) (by simp [ifFieldTable])
  have hthen : vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.block [ .expr (.assign .eq (.arrow (.var "strm") "msg")
            (.cast (.ptr (.const_ (.int .i8))) (.strLit "too many length or distance symbols"))),
          .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")), .breakStmt ]) := by
    rcases s with ⟨regs, stk, m, os⟩
    have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
    have hstk0 : stk = ctx.stkEnv := hc.stack_eq
    subst hregs0 hstk0
    rw [vcStmtGen_block_cons_mk]
    refine vc_msg_bad_brkS (by decide) hc (fun s' bid hc' hos hr hs h1 h2 h3 h4 h5 h6 => ?_)
    try dsimp only
    rw [Zlib.Proof.Infback.exitBlock_same_len (by rw [hr]) (by rw [hs])]
    exact hbad s' bid hc' hos h1 h2 h3 h4 h5 h6
  have hfl1 := if_fl_u32 ctx "nlen" 148 (by zlib_schema_field_tac)
  have hfl2 := if_fl_u32 ctx "ndist" 152 (by zlib_schema_field_tac)
  have h286 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 286).toInt).toNat = 286 := rfl
  have h30 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 30).toInt).toNat = 30 := rfl
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_logOr_mk, vcExprR_binary_mk]
  refine if_read_state_u32 hc hfl1 r12 (by simp) rfl ?_
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [if_vcBinary_gt_u32_i32]
  refine ⟨trivial, ?_⟩
  erw [h286]
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun _ => ⟨fun _ => hthen, fun h => absurd (show (1 : BitVec 32) ≠ 0 by decide) h⟩, fun h1 => ?_⟩
  have f1 : sf.nlen.toNat ≤ 286 := Classical.byContradiction fun hcon => by
    have hg : (sf.nlen.toNat : Int) > 286 := by omega
    apply h1; simp [Sem.cmpOrd, hg, IntKind.bits]
  rw [vcExprR_binary_mk]
  refine if_read_state_u32 hc hfl2 r13 (by simp) rfl ?_
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [if_vcBinary_gt_u32_i32]
  refine ⟨trivial, ?_⟩
  erw [h30]
  try dsimp only
  refine ⟨fun _ => ⟨fun _ => hthen, fun h => absurd (show (1 : BitVec 32) ≠ 0 by decide) h⟩, fun h2 => ?_⟩
  have f2 : sf.ndist.toNat ≤ 30 := Classical.byContradiction fun hcon => by
    have hg : (sf.ndist.toNat : Int) > 30 := by omega
    apply h2; simp [Sem.cmpOrd, hg, IntKind.bits]
  exact ⟨fun h => absurd rfl h, fun _ => hok f1 f2⟩


/-- `NEEDBITS(14)` with the have-monotone loop invariant. -/
def ifNeedbits14Ann (ctx : IfCtx) (strict : Bool) : AnnStmt :=
  .doWhileLoop
    (.block [
      .whileLoop
        (.binary .lt (.var "bits") (.cast (.int .u32) (.paren (.lit 14))))
        (ifPullbyteAnn .none .none .none .dec .dec .dec none none none)
        (ifNeedbitsInv2 ctx strict (fun _ => 14)) ifNeedbitsMeas ])
    (.lit 0)
    (fun s0 _ s1 => s1 = s0) (fun _ => 0)

/-- Items 93..102: the TABLE header after `case TABLE:`. -/
def ifTableHeadAnn (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  ifNeedbits14Ann ctx strict :: (annotateInfbackListAux ifAnnCfg0 0 0 ((ifSwitchList.drop 94).take 9)).1

theorem erase_ifTableHeadAnn (ctx : IfCtx) (strict : Bool) :
    AnnStmt.eraseList (ifTableHeadAnn ctx strict) = (ifSwitchList.drop 93).take 10 := by
  rfl

/-- `state->have = 0;` -/
theorem vc_if_set_shave0 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {sfx : LitSuffix} {lb : LitRadix} {raw : Option String}
    (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s', IfCore ctx rv { sf with shave := 0 } sv s' →
      s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s'.os = s.os → MemMutRange s.mem s'.mem ctx.iw.stBid 156 (156 + 4) → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") "have") (.lit 0 .i32 sfx lb raw))) :=
  vc_st_set_e (sf' := { sf with shave := 0 }) (v := .int .i32 (BitVec.ofInt IntKind.i32.bits 0))
    (vty := .int .i32) (cv := .int .u32 0)
    (sz := 4) (al := 4) hc (if_fl_u32 ctx "have" 156 (by zlib_schema_field_tac)) rfl
    (fun K hK => by rcases s with ⟨_, _, _, _⟩; rw [vcExprR_lit_mk]; exact hK)
    (fun m K => by unfold vcCast vcPureCast?; rfl) ⟨_, rfl⟩ rfl (sizeofTy_int _ _) (alignofTy_int _ _)
    ⟨2, rfl⟩ (by decide) (by decide)
    (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
    (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
    hk

theorem if_mod_add_lt (h n c : Nat) (hn : n ≤ 5) (hc : c ≤ 257) : h % 2 ^ n + c < 2 ^ 32 := by
  have h1 : h % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  have h2 : 2 ^ n ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) hn
  have h3 : (2 : Nat) ^ 5 = 32 := by decide
  omega

def tabF1 (sf : IfFields) (h : Nat) : IfFields := { sf with nlen := BitVec.ofNat 32 (h % 2 ^ 5 + 257) }
def tabF2 (sf : IfFields) (h : Nat) : IfFields := { tabF1 sf h with ndist := BitVec.ofNat 32 (h / 2 ^ 5 % 2 ^ 5 + 1) }
def tabF3 (sf : IfFields) (h : Nat) : IfFields := { tabF2 sf h with ncode := BitVec.ofNat 32 (h / 2 ^ 5 / 2 ^ 5 % 2 ^ 4 + 4) }
def tabF4 (sf : IfFields) (h : Nat) : IfFields := { tabF3 sf h with shave := 0 }

/-- Flat fields after the TABLE header (`h` = `hold` after `NEEDBITS(14)`). -/
def tableFields (sf : IfFields) (h : Nat) : IfFields := { tabF4 sf h with mode := BitVec.ofNat 32 16197 }

/-- Intermediate memories of the TABLE header (`nlen`, `ndist`, `ncode` stores). -/
def IfTabChain (ctx : IfCtx) (m m3 : Mem) (sf : IfFields) (h : Nat) : Prop :=
  ∃ m1 m2, MemMutRange m m1 ctx.iw.stBid 148 (148 + 4) ∧ IfStateAt ctx m1 (tabF1 sf h) ∧
    MemMutRange m1 m2 ctx.iw.stBid 152 (152 + 4) ∧ IfStateAt ctx m2 (tabF2 sf h) ∧
    MemMutRange m2 m3 ctx.iw.stBid 144 (144 + 4) ∧ IfStateAt ctx m3 (tabF3 sf h)

/-- The TABLE header (items 93..102) followed by any tail. -/
theorem vc_table_head {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s)
    (hgN : ∀ rv' s', IfCore ctx rv' sf sv s' → rv'.have_ = 0 → rv'.bits < 14 →
      NbAgree rv rv' → s'.mem = s.mem → s'.os = s.os → k.onGoto "inf_leave" s')
    (hbad : ∀ (rv1 : IfRegs) (sf1 : IfFields) s' bid,
      NbAgree rv rv1 → 14 ≤ rv1.bits → rv1.have_ ≤ rv.have_ →
      IfCore ctx { rv1 with hold := rv1.hold / 2 ^ 5 / 2 ^ 5 / 2 ^ 4, bits := rv1.bits - 5 - 5 - 4 }
        { sf1 with mode := BitVec.ofNat 32 M_BAD } sv s' →
      sf1 = tabF3 sf rv1.hold →
      s'.os = s.os → ctx.mIn.blocks bid = none →
      readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) →
      (∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) →
      (∃ m3, IfTabChain ctx s.mem m3 sf rv1.hold ∧ m3.blocks bid = none ∧ IfBadChain ctx m3 s'.mem) →
      CString s'.mem (.ptr bid 0) →
      k.onBreak s')
    (htl : ∀ (rv1 : IfRegs) s',
      NbAgree rv rv1 → 14 ≤ rv1.bits → rv1.have_ ≤ rv.have_ →
      IfCore ctx { rv1 with hold := rv1.hold / 2 ^ 5 / 2 ^ 5 / 2 ^ 4, bits := rv1.bits - 5 - 5 - 4 }
        (tableFields sf rv1.hold) sv s' →
      s'.os = s.os → rv1.hold % 2 ^ 5 + 257 ≤ 286 → rv1.hold / 2 ^ 5 % 2 ^ 5 + 1 ≤ 30 →
      (∃ m3 m4, IfTabChain ctx s.mem m3 sf rv1.hold ∧ MemMutRange m3 m4 ctx.iw.stBid 156 (156 + 4) ∧
        IfStateAt ctx m4 (tabF4 sf rv1.hold) ∧ MemMutRange m4 s'.mem ctx.iw.stBid 8 (8 + 4)) →
      k.normal s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifTableHeadAnn ctx strict) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  show vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _
    (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: [_])
  rw [vcStmtListGen_cons_mk]
  refine vc_needbits2 (nValFn := fun _ => 14) (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 14)
    hc (by decide) (by decide)
    (fun rv1 s1 K _ _ _ hK => by rcases s1 with ⟨_, _, _, _⟩; rw [vcExprR_lit_mk]; exact hK)
    (fun rv' s' hc' h0 hb hag hm ho => ⟨rfl, hgN rv' s' hc' h0 hb hag hm ho⟩)
    (fun rv2 s2 hc2 hn _ hag hhv hm2 ho2 => ?_)
  rcases s2 with ⟨r2, st2, m2, os2⟩
  have hr2 := hc2.regs_eq
  have hs2 := hc2.stack_eq
  simp only at hr2 hs2 hm2 ho2
  subst r2 st2 m2 os2
  try dsimp only
  change 14 ≤ rv2.bits at hn
  change rv2.have_ ≤ rv.have_ at hhv
  -- nlen
  rw [vcStmtListGen_cons_mk]
  refine vc_if_set_nlen (n := 5) (c := 257) hc2 (by decide) (fun s3 hc3 hr3 hs3 ho3 hmut3 => ?_)
  rcases s3 with ⟨r3, st3, m3, os3⟩
  simp only at hr3 hs3 ho3
  subst r3 st3 os3
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_dropbits_expr (n := 5) (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 5) hc3
    (by omega) (by decide)
    (fun s0 K _ _ _ _ hK => by rcases s0 with ⟨_, _, _, _⟩; rw [vcExprR_lit_mk]; exact hK)
    (fun s4 hc4 hm4 ho4 => ?_)
  rcases s4 with ⟨r4, st4, m4, os4⟩
  have hr4 := hc4.regs_eq
  have hs4 := hc4.stack_eq
  simp only at hr4 hs4 hm4 ho4
  subst r4 st4 m4 os4
  try dsimp only
  -- ndist
  rw [vcStmtListGen_cons_mk]
  refine vc_if_set_ndist (n := 5) (c := 1) hc4 (by decide) (fun s5 hc5 hr5 hs5 ho5 hmut5 => ?_)
  rcases s5 with ⟨r5, st5, m5, os5⟩
  simp only at hr5 hs5 ho5
  subst r5 st5 os5
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_dropbits_expr (n := 5) (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 5) hc5
    (by dsimp only; omega) (by decide)
    (fun s0 K _ _ _ _ hK => by rcases s0 with ⟨_, _, _, _⟩; rw [vcExprR_lit_mk]; exact hK)
    (fun s6 hc6 hm6 ho6 => ?_)
  rcases s6 with ⟨r6, st6, m6, os6⟩
  have hr6 := hc6.regs_eq
  have hs6 := hc6.stack_eq
  simp only at hr6 hs6 hm6 ho6
  subst r6 st6 m6 os6
  try dsimp only
  -- ncode
  rw [vcStmtListGen_cons_mk]
  refine vc_if_set_ncode (n := 4) (c := 4) hc6 (by decide) (fun s7 hc7 hr7 hs7 ho7 hmut7 => ?_)
  rcases s7 with ⟨r7, st7, m7, os7⟩
  simp only at hr7 hs7 ho7
  subst r7 st7 os7
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_dropbits_expr (n := 4) (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 4) hc7
    (by dsimp only; omega) (by decide)
    (fun s0 K _ _ _ _ hK => by rcases s0 with ⟨_, _, _, _⟩; rw [vcExprR_lit_mk]; exact hK)
    (fun s8 hc8 hm8 ho8 => ?_)
  rcases s8 with ⟨r8, st8, m8, os8⟩
  have hr8 := hc8.regs_eq
  have hs8 := hc8.stack_eq
  simp only at hr8 hs8 hm8 ho8
  subst r8 st8 m8 os8
  try dsimp only
  -- the check
  rw [vcStmtListGen_cons_mk]
  refine vc_if_table_check hc8 (fun s' bid hc' hos h1 h2 h3 h4 h5 h6 =>
    hbad rv2 _ s' bid hag hn hhv hc' rfl hos h2 h3 h4
      ⟨_, ⟨_, _, hmut3, hc3.state_at, hmut5, hc5.state_at, hmut7, hc7.state_at⟩, h1, h5⟩ h6) ?_
  intro hnl hnd
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_if_set_shave0 hc8 (fun s9 hc9 hr9 hs9 ho9 hmut9 => ?_)
  rcases s9 with ⟨r9, st9, m9, os9⟩
  simp only at hr9 hs9 ho9
  subst r9 st9 os9
  try dsimp only
  rw [vcStmtListGen_singleton_mk]
  have henum : Sem.enumConst? ctx.prog.tags "LENLENS" = some ((16197 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_LENLENS
  refine vc_set_mode_mut hc9 rfl rfl
    (ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
    henum (by decide) (fun s10 hc10 hos10 hr10 hs10 hmut10 => ?_)
  rcases s10 with ⟨r10, st10, m10, os10⟩
  simp only at hr10 hs10 hos10
  subst r10 st10 os10
  try dsimp only
  have hnl' : rv2.hold % 2 ^ 5 + 257 ≤ 286 := by
    have := hnl; dsimp only at this
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (if_mod_add_lt _ _ _ (by decide) (by decide))] at this
  have hnd' : rv2.hold / 2 ^ 5 % 2 ^ 5 + 1 ≤ 30 := by
    have := hnd; dsimp only at this
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (if_mod_add_lt _ _ _ (by decide) (by decide))] at this
  exact htl rv2 _ hag hn hhv hc10 rfl hnl' hnd'
    ⟨_, _, ⟨_, _, hmut3, hc3.state_at, hmut5, hc5.state_at, hmut7, hc7.state_at⟩, hmut9, hc9.state_at, hmut10⟩

end Zlib.Proof.InflateMain
