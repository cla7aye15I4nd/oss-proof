import Zlib.Proof.Inflate.Main.Type
import Zlib.Proof.Inflate.Main.TypeStep
import Zlib.Proof.Infback.Modes.Stored

/-!
# `Zlib.Proof.InflateMainStored` — the STORED header (items 78..84)

`BYTEBITS(); NEEDBITS(32); if (length check) { msg; mode = BAD; break; }
state->length = (unsigned)hold & 0xffff; INITBITS(); state->mode = COPY_;
if (flush == Z_TREES) goto inf_leave;` then fall through to `case COPY_:` (`ifCopyAnn`).

Proved: `vc_stored_head` (VC level), `if_step_stored` (loop step from mode STORED, given
`IfCopyStep`), `if_step_copy_` (`IfCopyEntry → IfCopyStep`, items 85..86),
`if_step_copy_entry` (`IfCopyArm → IfCopyEntry`, items 87..88: `copy = state->length`),
`if_copy_arm` (`IfCopyBody → IfCopyArm`, items 89..91: `if (copy)` split, `mode = TYPE; break`
at rank 2 → 1).

`IfCopyBody` (now with the `copy != 0` branch fact `sf.length ≠ 0`) is proved in
`InflateMainCopy.if_copy_body` against `IfCtx.contracts`; `if_copy_step` / `if_copy_entry` there
close `IfCopyStep` / `IfCopyEntry` (only hypothesis: `strict → osIn.readBudget.isSome`).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (annotateInfbackListAux)

set_option maxRecDepth 200000

/-- `NEEDBITS(32)` with the have-monotone loop invariant. -/
def ifNeedbits32Ann (ctx : IfCtx) (strict : Bool) : AnnStmt :=
  .doWhileLoop
    (.block [
      .whileLoop
        (.binary .lt (.var "bits") (.cast (.int .u32) (.paren (.lit 32))))
        (ifPullbyteAnn .none .none .none .dec .dec .dec none none none)
        (ifNeedbitsInv2 ctx strict (fun _ => 32)) ifNeedbitsMeas ])
    (.lit 0)
    (fun s0 _ s1 => s1 = s0) (fun _ => 0)

/-- Items 78..: the STORED case body. -/
def ifStoredAnn (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  (annotateInfbackListAux ifAnnCfg0 0 0 [ifSwitchList[78]!]).1 ++ [ifNeedbits32Ann ctx strict] ++
  (annotateInfbackListAux ifAnnCfg0 0 0 (ifSwitchList.drop 80)).1

theorem erase_ifStoredAnn (ctx : IfCtx) (strict : Bool) :
    AnnStmt.eraseList (ifStoredAnn ctx strict) = ifSwitchList.drop 78 := by
  rfl

/-- Items 85..: `case COPY_:` onwards, as annotated inside `ifStoredAnn`. -/
def ifCopyAnn : List AnnStmt := (annotateInfbackListAux ifAnnCfg0 0 0 (ifSwitchList.drop 80)).1.drop 5

theorem erase_ifCopyAnn : AnnStmt.eraseList ifCopyAnn = ifSwitchList.drop 85 := by
  rfl

theorem ifStoredAnn_eq (ctx : IfCtx) (strict : Bool) :
    ifStoredAnn ctx strict =
      (annotateInfbackListAux ifAnnCfg0 0 0 [ifSwitchList[78]!]).1 ++ [ifNeedbits32Ann ctx strict] ++
      ((annotateInfbackListAux ifAnnCfg0 0 0 (ifSwitchList.drop 80)).1.take 5 ++ ifCopyAnn) := by
  unfold ifStoredAnn ifCopyAnn; rw [List.take_append_drop]

/-- `(unsigned)hold & 0xffff` -/
theorem if_hold_mask_expr {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hregs : s.regs = mkIfRegs ctx rv)
    (hh64 : rv.hold < 2 ^ 64)
    (hmv_hold : "hold" ∉ mv)
    (hK : K (.int .u32 (BitVec.ofNat 32 (rv.hold % 2 ^ 16))) (.int .u32) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh
      (.binary .bitAnd (.cast (.int .u32) (.var "hold")) (.lit 65535 .i32 .none .hex)) K := by
  have hlu_h : s.regs.lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := by
    rw [hregs]; rfl
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs hlu_h
  rw [vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_var_mk, hlu_h, vcVarCont_some]
  refine ⟨by decide, hmv_hold, Val.noConfusion, ?_⟩
  unfold vcCast vcPureCast?
  have hv_hold : valIntNum .u64 (BitVec.ofNat IntKind.u64.bits rv.hold) = (rv.hold : Int) := by
    change ((BitVec.ofNat 64 rv.hold).toNat : Int) = (rv.hold : Int)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh64]
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
  rw [hv_hold]
  dsimp only [Sem.ofIntCast]
  rw [BitVec.ofInt_natCast]
  rw [vcExprR_lit_mk]
  have hL : Sem.ofIntCast .i32 65535 = .int .i32 (BitVec.ofInt IntKind.i32.bits 65535) := rfl
  rw [hL, Zlib.Proof.Infback.vcBinary_bitAnd_u32_i32]
  refine ⟨trivial, ?_⟩
  have hc65 : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 65535).toInt =
      BitVec.ofNat 32 65535 := by
    change BitVec.ofInt 32 (BitVec.ofInt 32 65535).toInt = BitVec.ofNat 32 65535; decide
  rw [hc65]
  have hm := Zlib.Proof.Infback.ib_mask16 rv.hold
  change K (.int .u32 (BitVec.ofNat 32 rv.hold &&& BitVec.ofNat 32 65535)) (.int .u32) _ mv mh
  rw [hm]
  exact hK

/-- `state->length = (unsigned)hold & 0xffff;` -/
theorem vc_if_set_length {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s', IfCore ctx rv { sf with length := BitVec.ofNat 32 (rv.hold % 2 ^ 16) } sv s' →
      s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv → s'.os = s.os →
      MemMutRange s.mem s'.mem ctx.iw.stBid 108 (108 + 4) → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") "length")
        (.binary .bitAnd (.cast (.int .u32) (.var "hold")) (.lit 65535 .i32 .none .hex)))) := by
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "length" = some (108, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "length" = some _)
  have hh64 : rv.hold < 2 ^ 64 := by
    have h1 := hc.hold_lt; have h2 := hc.bits_le
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
  refine vc_st_set_e (sf' := { sf with length := BitVec.ofNat 32 (rv.hold % 2 ^ 16) })
    (sz := 4) (al := 4) hc hfl rfl
    (fun K hK => if_hold_mask_expr hc.regs_eq hh64 List.not_mem_nil hK)
    (fun m K => Zlib.Proof.Infback.vcCast_u32_id _) ⟨_, rfl⟩ rfl (sizeofTy_int _ _) (alignofTy_int _ _)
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

/-- `strm->msg = "..."; state->mode = BAD; break;` exporting the memory chain. -/
theorem vc_msg_bad_brk {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {str : String}
    (hsz_str : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hc : IfCore ctx rv sf sv s)
    (hk_brk : ∀ s' bid,
      IfCore ctx rv { sf with mode := BitVec.ofNat 32 M_BAD } sv s' →
      s'.os = s.os → s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s.mem.blocks bid = none → ctx.mIn.blocks bid = none →
      readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) →
      (∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) →
      IfBadChain ctx s.mem s'.mem →
      k.onBreak s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      [ .expr (.assign .eq (.arrow (.var "strm") "msg")
          (.cast (.ptr (.const_ (.int .i8))) (.strLit str))),
        .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")), .breakStmt ] := by
  have h := vcStmtListGen_append (ss1 := [ .expr (.assign .eq (.arrow (.var "strm") "msg")
          (.cast (.ptr (.const_ (.int .i8))) (.strLit str))),
        .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD"))]) (ss2 := [.breakStmt])
    (J := fun s' => k.onBreak s') (k := k) (s := s) (strict := strict) (prog := ctx.prog)
    (cfg := zlibPointerConfig) (contracts := contracts) (baseEnv := ctx.baseEnv) (retTy := .int .i32)
    (fun _ => rfl) (fun _ => rfl)
    (vc_msg_bad_nobreak hsz_str hc (fun s' bid a b c d e f g h' i _ => hk_brk s' bid a b c d e f g h' i))
    (fun s' h => by rcases s' with ⟨_, _, _, _⟩; exact vcStmtListGen_break_cons h)
  exact h

/-- `vc_msg_bad_brk` exporting the literal's C string (G29b). -/
theorem vc_msg_bad_brkS {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {str : String}
    (hsz_str : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hc : IfCore ctx rv sf sv s)
    (hk_brk : ∀ s' bid,
      IfCore ctx rv { sf with mode := BitVec.ofNat 32 M_BAD } sv s' →
      s'.os = s.os → s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s.mem.blocks bid = none → ctx.mIn.blocks bid = none →
      readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) →
      (∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) →
      IfBadChain ctx s.mem s'.mem → CString s'.mem (.ptr bid 0) →
      k.onBreak s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      [ .expr (.assign .eq (.arrow (.var "strm") "msg")
          (.cast (.ptr (.const_ (.int .i8))) (.strLit str))),
        .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")), .breakStmt ] := by
  have h := vcStmtListGen_append (ss1 := [ .expr (.assign .eq (.arrow (.var "strm") "msg")
          (.cast (.ptr (.const_ (.int .i8))) (.strLit str))),
        .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD"))]) (ss2 := [.breakStmt])
    (J := fun s' => k.onBreak s') (k := k) (s := s) (strict := strict) (prog := ctx.prog)
    (cfg := zlibPointerConfig) (contracts := contracts) (baseEnv := ctx.baseEnv) (retTy := .int .i32)
    (fun _ => rfl) (fun _ => rfl)
    (vc_msg_bad_nobreak hsz_str hc hk_brk)
    (fun s' h => by rcases s' with ⟨_, _, _, _⟩; exact vcStmtListGen_break_cons h)
  exact h


/-- `if ((hold & 0xffff) != ((hold >> 16) ^ 0xffff)) { msg; mode = BAD; break; }` -/
theorem vc_if_stored_check {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {sfx1 sfx2 sfx3 : LitSuffix} {lb1 lb2 lb3 : LitRadix} {raw1 raw2 raw3 : Option String}
    (hc : IfCore ctx rv sf sv s)
    (hbad : ∀ s' bid,
      IfCore ctx rv { sf with mode := BitVec.ofNat 32 M_BAD } sv s' →
      s'.os = s.os → s.mem.blocks bid = none → ctx.mIn.blocks bid = none →
      readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) →
      (∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) →
      IfBadChain ctx s.mem s'.mem → CString s'.mem (.ptr bid 0) → k.onBreak s')
    (hok : k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt
        (.binary .ne (.paren (.binary .bitAnd (.var "hold") (.lit 65535 .i32 sfx1 lb1 raw1)))
          (.paren (.binary .bitXor (.paren (.binary .shr (.var "hold") (.lit 16 .i32 sfx2 lb2 raw2)))
            (.lit 65535 .i32 sfx3 lb3 raw3))))
        (.block [ .expr (.assign .eq (.arrow (.var "strm") "msg")
            (.cast (.ptr (.const_ (.int .i8))) (.strLit "invalid stored block lengths"))),
          .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")), .breakStmt ]) none) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hlu_h : (mkIfRegs ctx rv).lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := rfl
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_binary_mk,
    vcExprR_var_mk, hlu_h, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  refine Zlib.Proof.Infback.ib_vcBinary_int ⟨trivial, ?_⟩
  try dsimp only
  rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_binary_mk,
    vcExprR_var_mk, hlu_h, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  refine Zlib.Proof.Infback.ib_vcBinary_int ⟨⟨by decide, by decide⟩, ?_⟩
  try dsimp only
  rw [vcExprR_lit_mk]
  refine Zlib.Proof.Infback.ib_vcBinary_int ⟨trivial, ?_⟩
  refine Zlib.Proof.Infback.ib_vcBinary_int ⟨trivial, ?_⟩
  try dsimp only
  refine Zlib.Proof.Infback.ib_vcBranch_int ?_ hok
  rw [vcStmtGen_block_cons_mk]
  refine vc_msg_bad_brkS (by decide) hc (fun s' bid hc' hos hr hs h1 h2 h3 h4 h5 h6 => ?_)
  try dsimp only
  rw [Zlib.Proof.Infback.exitBlock_same_len (by rw [hr]) (by rw [hs])]
  exact hbad s' bid hc' hos h1 h2 h3 h4 h5 h6

/-- The STORED header (items 78..84) followed by `ifCopyAnn`. -/
theorem vc_stored_head {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s)
    (hgN : ∀ rv' s', IfCore ctx rv' sf sv s' → rv'.have_ = 0 → rv'.bits < 32 →
      NbAgree { rv with hold := rv.hold / 2 ^ (rv.bits % 8), bits := rv.bits - rv.bits % 8 } rv' →
      s'.mem = s.mem → s'.os = s.os → k.onGoto "inf_leave" s')
    (hbad : ∀ (rv1 : IfRegs) s' bid,
      NbAgree { rv with hold := rv.hold / 2 ^ (rv.bits % 8), bits := rv.bits - rv.bits % 8 } rv1 →
      32 ≤ rv1.bits → rv1.have_ ≤ rv.have_ →
      IfCore ctx rv1 { sf with mode := BitVec.ofNat 32 M_BAD } sv s' →
      s'.os = s.os → s.mem.blocks bid = none → ctx.mIn.blocks bid = none →
      readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) →
      (∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) →
      IfBadChain ctx s.mem s'.mem → CString s'.mem (.ptr bid 0) → k.onBreak s')
    (hgt : ∀ (rv1 : IfRegs) s',
      NbAgree { rv with hold := rv.hold / 2 ^ (rv.bits % 8), bits := rv.bits - rv.bits % 8 } rv1 →
      32 ≤ rv1.bits → rv1.have_ ≤ rv.have_ →
      IfCore ctx { rv1 with hold := 0, bits := 0 }
        { sf with length := BitVec.ofNat 32 (rv1.hold % 2 ^ 16), mode := BitVec.ofNat 32 16194 } sv s' →
      s'.os = s.os → ctx.flush.toInt = 6 →
      (∃ m1, MemMutRange s.mem m1 ctx.iw.stBid 108 (108 + 4) ∧
        MemMutRange m1 s'.mem ctx.iw.stBid 8 (8 + 4)) → k.onGoto "inf_leave" s')
    (htl : ∀ (rv1 : IfRegs) s',
      NbAgree { rv with hold := rv.hold / 2 ^ (rv.bits % 8), bits := rv.bits - rv.bits % 8 } rv1 →
      32 ≤ rv1.bits → rv1.have_ ≤ rv.have_ →
      IfCore ctx { rv1 with hold := 0, bits := 0 }
        { sf with length := BitVec.ofNat 32 (rv1.hold % 2 ^ 16), mode := BitVec.ofNat 32 16194 } sv s' →
      s'.os = s.os → ctx.flush.toInt ≠ 6 →
      (∃ m1, MemMutRange s.mem m1 ctx.iw.stBid 108 (108 + 4) ∧
        MemMutRange m1 s'.mem ctx.iw.stBid 8 (8 + 4)) →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' ifCopyAnn) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifStoredAnn ctx strict) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [ifStoredAnn_eq]
  show vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _
    (_ :: _ :: _ :: _ :: _ :: _ :: _ :: ifCopyAnn)
  rw [vcStmtListGen_cons_mk]
  refine vc_bytebits hc (fun s1 hc1 hm1 ho1 => ?_)
  rcases s1 with ⟨r1, st1, m1, os1⟩
  have hr1 := hc1.regs_eq
  have hs1 := hc1.stack_eq
  simp only at hr1 hs1 hm1 ho1
  subst hr1 hs1 hm1 ho1
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_needbits2 (nValFn := fun _ => 32) (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 32)
    hc1 (by decide) (by decide)
    (fun rv1 s1 K _ _ _ hK => by rcases s1 with ⟨_, _, _, _⟩; rw [vcExprR_lit_mk]; exact hK)
    (fun rv' s' hc' h0 hb hag hm ho => ⟨rfl, hgN rv' s' hc' h0 hb hag hm ho⟩)
    (fun rv2 s2 hc2 hn _ hag hhv hm2 ho2 => ?_)
  rcases s2 with ⟨r2, st2, m2, os2⟩
  have hr2 := hc2.regs_eq
  have hs2 := hc2.stack_eq
  simp only at hr2 hs2 hm2 ho2
  subst hr2 hs2 hm2 ho2
  try dsimp only
  change 32 ≤ rv2.bits at hn
  change rv2.have_ ≤ rv.have_ at hhv
  rw [vcStmtListGen_cons_mk]
  refine vc_if_stored_check hc2 (fun s' bid hc' hos h1 h2 h3 h4 h5 h6 =>
    hbad rv2 s' bid hag hn hhv hc' hos h1 h2 h3 h4 h5 h6) ?_
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_if_set_length hc2 (fun s3 hc3 hr3 hs3 ho3 hmut3 => ?_)
  rcases s3 with ⟨r3, st3, m3, os3⟩
  simp only at hr3 hs3 ho3
  subst hr3 hs3 ho3
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_initbits hc3 (fun s4 hc4 hm4 ho4 => ?_)
  rcases s4 with ⟨r4, st4, m4, os4⟩
  have hr4 := hc4.regs_eq
  have hs4 := hc4.stack_eq
  simp only at hr4 hs4 hm4 ho4
  subst hr4 hs4 hm4 ho4
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  have henum : Sem.enumConst? ctx.prog.tags "COPY_" = some ((16194 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_COPY_
  refine vc_set_mode_mut hc4 rfl rfl
    (ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
    henum (by decide) (fun s5 hc5 hos5 hr5 hs5 hmut5 => ?_)
  rcases s5 with ⟨r5, st5, m5, os5⟩
  simp only at hr5 hs5 hos5
  subst hr5 hs5 hos5
  try dsimp only
  -- `if (flush == Z_TREES) goto inf_leave;`
  show vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _
    (.ifStmt (.binary .eq (.var "flush") (.lit 6)) (.gotoStmt "inf_leave") none :: ifCopyAnn)
  obtain ⟨a0, tl0, hct⟩ : ∃ a tl, ifCopyAnn = a :: tl := ⟨_, _, rfl⟩
  rw [hct, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
  have hlu : (mkIfRegs ctx { rv2 with hold := 0, bits := 0 }).lookup "flush" =
      some (.int .i32 ctx.flush, .int .i32) := rfl
  rw [hlu, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  try dsimp only [CTy.decay, Sem.ofIntCast]
  erw [Zlib.Proof.Infback.vcBinary_eq_i32_i32]
  refine ⟨trivial, ?_⟩
  have h6 : (BitVec.ofInt IntKind.i32.bits 6).toInt = 6 := by decide
  rw [h6]
  unfold vcBranch vcTruthy
  try dsimp only
  split
  · rename_i h6c
    have hf6 := h6c
    simp only [Sem.cmpOrd, decide_eq_true_eq, beq_iff_eq] at hf6
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    rw [vcStmtGen_gotoStmt_mk]
    try dsimp only
    rw [← hct]
    exact ⟨rfl, hgt rv2 _ hag hn hhv hc5 rfl hf6 ⟨_, hmut3, hmut5⟩⟩
  · rename_i h6c
    refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
    have hf6 : ctx.flush.toInt ≠ 6 := by
      intro h; apply h6c; simp only [Sem.cmpOrd, decide_eq_true_eq, beq_iff_eq]; exact h
    rw [← hct]
    exact htl rv2 _ hag hn hhv hc5 rfl hf6 ⟨_, hmut3, hmut5⟩


/-! ## STORED as a loop step -/

/-- **Open obligation** (hand-off): `case COPY_:` / `case COPY:` (`ifCopyAnn`) as a loop step from
any shared-invariant state in mode `COPY_` whose measure is at most `n`. -/
def IfCopyStep (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) (n : Nat) (kp : ContPost) : Prop :=
  ∀ rv sf sv s, IfHead ctx rv sf sv s → sf.mode.toNat = 16194 → (strict = true → ifMeas ctx s ≤ n) →
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp s ifCopyAnn

theorem if_step_stored {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {kp : ContPost} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hK : IfStepK ctx strict n kp) (hh : IfHead ctx rv sf sv s)
    (hn : strict = true → n = ifMeas ctx s)
    (hmode : sf.mode.toNat = 16193)
    (hcopy : IfCopyStep ctx strict contracts n kp) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp s
      (ifStoredAnn ctx strict) := by
  have hc := hh.core
  have hnt : ifTerminal sf.mode.toNat = false := by rw [hmode]; decide
  have hnb : sf.mode.toNat ≠ M_BAD := by rw [hmode]; decide
  have hret : rv.ret = .int .i32 0 := hh.ret0 hnb
  have hm0 : ifMeas ctx s = ifMeasOf sf.mode.toNat rv.left rv.have_ rv.bits := hc.ifMeas_eq'
  have hout_eq : rv.out = ctx.availOut0 := by
    rcases Nat.lt_or_ge rv.out ctx.availOut0 with hlt | hge
    · rcases hh.ghost.outReset hlt with h | h | h | h <;> (rw [hmode] at h; cases h)
    · exact Nat.le_antisymm hc.out_le hge
  have hstb' := hc.st_blk8328
  have hrange : 16181 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16208 := by rw [hmode]; decide
  have hnoin : ctx.mode0 = M_HEAD → ctx.bits0 = 0 → rv.have_ ≠ ctx.availIn0 := by
    intro hm0' hb0' hhv
    rcases (hh.ghost.noInput hm0' hb0' hhv).2.2 with h | h <;> (rw [hmode] at h; cases h)
  have hle := hc.in_buf.1
  refine vc_stored_head hc ?_ ?_ ?_ ?_
  · -- NEEDBITS(32) out of input
    intro rv' s' hc' h0 _ hag hm _
    obtain ⟨a1, _, _, _, a5, _, a7, _, a9⟩ := hag
    refine hK.2 s' ⟨rv', sf, sv, hc', by rw [hm]; exact hh.inv, ⟨?_, ?_⟩, by rw [hm]; exact hh.msg,
      ⟨0, a1.trans hret, fun _ => Or.inl h0, Or.inl rfl⟩, ?_,
      by rw [hm]; exact hh.lf.step_eq (Or.inr ⟨a7, a5, rfl⟩) rfl (fun h => by rw [← a7]; exact h)⟩
    · intro hm0' hb0' hhv
      exact absurd (by omega) (hnoin hm0' hb0')
    · intro hlt; rw [a5, hout_eq] at hlt; exact absurd hlt (Nat.lt_irrefl _)
    · intro r hr h1
      rw [a1, hret] at hr; injection hr with _ h; subst h; exact absurd h1 (by decide)
  · -- invalid stored block lengths
    intro rv1 s' bid hag hn32 hhv hc' _ _ hb2 hb3 hb4 ⟨mA, mB, hro, hmutS, hmutT⟩ hcs
    obtain ⟨a1, _, _, _, a5, _, a7, _, a9⟩ := hag
    have hg' : IfGhost ctx rv1 { sf with mode := BitVec.ofNat 32 M_BAD } := by
      refine ⟨fun hm0' hb0' hhv' => absurd (by omega) (hnoin hm0' hb0'), fun hlt => ?_⟩
      rw [a5, hout_eq] at hlt; exact absurd hlt (Nat.lt_irrefl _)
    obtain ⟨sblk, hsb, hsp, h0, hsize, _⟩ := hc.strm_bounds
    have hsbA : mA.blocks ctx.sb = some sblk := by
      rw [hro.2.1 _ (mem_lt_nextBlock hsb)]; exact hsb
    have invA := InflateStateInv.roExt rfl (by rw [hsb]; rfl) hro hh.inv
    have invB := InflateStateInv.of_strm_mut (ctx := ctx) invA hmutS ⟨sblk, hsbA, hsp, h0, hsize⟩
      (by omega)
    obtain ⟨stblk, hstb, _⟩ := hstb'
    have hstA : mA.blocks ctx.iw.stBid = s.mem.blocks ctx.iw.stBid := hro.2.1 _ (mem_lt_nextBlock hstb)
    have hmodeB : readNatField? ctx.prog.tags mB (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
        some sf.mode.toNat := by
      rw [readNatField?_congr_block _ ((hmutS.2.1 _ (Ne.symm ctx.sb_ne_st)).trans hstA)]
      exact hc.readNat_mode
    have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem ctx.strm ctx.iw :=
      InflateStateInv.of_mode (ctx := ctx) invB hmutT 16209 (by rw [hc'.readNat_mode]; rfl)
        (by decide) (by decide)
        (fun w hw _ => InflateStateInv.wbits8 invB hmodeB hrange hw)
    have hTA : IfTotals ctx mA := hh.lf.2.2.of_sb_eq (hro.2.1 _ (mem_lt_nextBlock hsb))
    have hTB : IfTotals ctx mB := hTA.of_sb_mut hmutS (Nat.le_refl _) ⟨sblk, hsbA, h0, hsize⟩
    refine hK.1 s' _ _ _ (IfHead.step_nonExtra
      (hlf := hh.lf.step (Or.inl (by dsimp only; decide)) rfl (hTB.of_sb_eq (hmutT.2.1 _ ctx.sb_ne_st))
        (hh.lf.1.2.1.of_oth (fun h => by first | exact h | (rw [← a7]; exact h)) (fun b hs h1 h2 => by
          rcases Option.isSome_iff_exists.mp hs with ⟨blk, hblk⟩
          rw [hmutT.2.1 b h2, hmutS.2.1 b h1, hro.2.1 b (mem_lt_nextBlock hblk)]))
        (by obtain ⟨blk, hb, hk, hp⟩ := hb4; exact IfMsgC.of_lit hb3 hb2 hb hk hp hcs))
      hh hc' hinv' hg' (IfMsgOk.of_fresh hb3 hb2 hb4)
      (fun h => absurd rfl h) rfl ⟨by dsimp only; decide, by dsimp only; decide⟩ (fun b hb => ?_))
      (fun hs => ?_)
    · obtain ⟨hbs, hbt, hbin⟩ := hh.headBlk_ok hb
      rcases Option.isSome_iff_exists.mp hbin with ⟨blk, hblk⟩
      have hlt : b < s.mem.nextBlock := Nat.lt_of_lt_of_le (mem_lt_nextBlock hblk) hc.frame.next_le
      rw [hmutT.2.1 b hbt, hmutS.2.1 b hbs, hro.2.1 b hlt]
    · rw [hc'.ifMeas_eq', hn hs, hm0]
      exact ifMeasOf_lt_of_terminal hnt (by dsimp only; decide)
  · -- `flush == Z_TREES`: leave in mode COPY_
    intro rv1 s' hag hn32 hhv hc' _ h6 ⟨m3, hmut3, hmut5⟩
    obtain ⟨a1, _, _, _, a5, _, a7, _, a9⟩ := hag
    obtain ⟨stblk, hstb, hstsz⟩ := hstb'
    obtain ⟨stblk3, hstb3, hmeta3, _⟩ := hmut3.2.2 stblk hstb
    have hstb3' : ∃ blk, m3.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size :=
      ⟨stblk3, hstb3, by rw [hmeta3.1]; exact hstsz⟩
    have hlen3 : ∃ l, readNatField? ctx.prog.tags m3 (.ptr ctx.iw.stBid 0) "inflate_state" "length" = some l := by
      have hrd : Sem.readVal ctx.prog.tags s'.mem ctx.iw.stBid (Int64.ofNat 108) (.int .u32) =
          some (.int .u32 (BitVec.ofNat 32 (rv1.hold % 2 ^ 16))) :=
        hc'.state_at (108, 4, .int .u32, fun sf => .int .u32 sf.length) (by simp [ifFieldTable])
      refine ⟨(BitVec.ofNat 32 (rv1.hold % 2 ^ 16)).toNat, ?_⟩
      rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl,
        ← ctx.st_readNat_pres (fld := "length") hmut5 hstb3' (by zlib_schema_field_tac) (by decide)]
      unfold readNatField?
      rw [readField?_state_eq (ctx := ctx) (fld := "length"), hrd]; rfl
    have inv3 := InflateStateInv.of_length (ctx := ctx) hh.inv hmut3 hlen3 (fun mode h => by
      rw [hc.readNat_mode] at h; injection h with h; rw [← h, hmode]; decide)
    have hmode3 : readNatField? ctx.prog.tags m3 (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
        some sf.mode.toNat :=
      (ctx.st_readNat_pres (fld := "mode") hmut3 ⟨stblk, hstb, hstsz⟩ (by zlib_schema_field_tac)
        (by decide)).trans hc.readNat_mode
    have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem ctx.strm ctx.iw :=
      InflateStateInv.of_mode (ctx := ctx) inv3 hmut5 16194 (by rw [hc'.readNat_mode]; rfl)
        (by decide) (by decide) (fun w hw _ => InflateStateInv.wbits8 inv3 hmode3 hrange hw)
    have hmsg' : IfMsgOk ctx s'.mem := IfMsgOk.of_pres hh.msg
      ((hmut5.2.1 _ ctx.sb_ne_st).trans (hmut3.2.1 _ ctx.sb_ne_st))
      (fun b blk hb hk => (hmut5.2.1 b (hc.glob_ne_st hb hk)).trans (hmut3.2.1 b (hc.glob_ne_st hb hk)))
    refine hK.2 s' ⟨_, _, sv, hc', hinv', ⟨fun hm0' hb0' hhv' => ?_, fun hlt => ?_⟩, hmsg',
      ⟨0, a1.trans hret, fun _ => Or.inr (Or.inr (Or.inr h6)), Or.inl rfl⟩, ?_,
      hh.lf.step_oth hh.core (Or.inl (by dsimp only; decide)) rfl (hh.lf.2.2.of_sb_eq ((hmut5.2.1 _ ctx.sb_ne_st).trans (hmut3.2.1 _ ctx.sb_ne_st)))
        (fun h => by first | exact h | (rw [← a7]; exact h)) (fun b _ _ h2 => (hmut5.2.1 b h2).trans (hmut3.2.1 b h2))
        (readField?_congr_block _ ((hmut5.2.1 _ ctx.sb_ne_st).trans (hmut3.2.1 _ ctx.sb_ne_st)))⟩
    · change rv1.have_ = ctx.availIn0 at hhv'
      exact absurd (by omega) (hnoin hm0' hb0')
    · change rv1.out < ctx.availOut0 at hlt
      rw [a5, hout_eq] at hlt; exact absurd hlt (Nat.lt_irrefl _)
    · intro r hr h1
      change rv1.ret = _ at hr
      rw [a1, hret] at hr; injection hr with _ h; subst h; exact absurd h1 (by decide)
  · -- fall through to `case COPY_:`
    intro rv1 s' hag hn32 hhv hc' _ _ ⟨m3, hmut3, hmut5⟩
    obtain ⟨a1, _, _, _, a5, _, a7, _, a9⟩ := hag
    obtain ⟨stblk, hstb, hstsz⟩ := hstb'
    obtain ⟨stblk3, hstb3, hmeta3, _⟩ := hmut3.2.2 stblk hstb
    have hstb3' : ∃ blk, m3.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size :=
      ⟨stblk3, hstb3, by rw [hmeta3.1]; exact hstsz⟩
    have hlen3 : ∃ l, readNatField? ctx.prog.tags m3 (.ptr ctx.iw.stBid 0) "inflate_state" "length" = some l := by
      have hrd : Sem.readVal ctx.prog.tags s'.mem ctx.iw.stBid (Int64.ofNat 108) (.int .u32) =
          some (.int .u32 (BitVec.ofNat 32 (rv1.hold % 2 ^ 16))) :=
        hc'.state_at (108, 4, .int .u32, fun sf => .int .u32 sf.length) (by simp [ifFieldTable])
      refine ⟨(BitVec.ofNat 32 (rv1.hold % 2 ^ 16)).toNat, ?_⟩
      rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl,
        ← ctx.st_readNat_pres (fld := "length") hmut5 hstb3' (by zlib_schema_field_tac) (by decide)]
      unfold readNatField?
      rw [readField?_state_eq (ctx := ctx) (fld := "length"), hrd]; rfl
    have inv3 := InflateStateInv.of_length (ctx := ctx) hh.inv hmut3 hlen3 (fun mode h => by
      rw [hc.readNat_mode] at h; injection h with h; rw [← h, hmode]; decide)
    have hmode3 : readNatField? ctx.prog.tags m3 (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
        some sf.mode.toNat :=
      (ctx.st_readNat_pres (fld := "mode") hmut3 ⟨stblk, hstb, hstsz⟩ (by zlib_schema_field_tac)
        (by decide)).trans hc.readNat_mode
    have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem ctx.strm ctx.iw :=
      InflateStateInv.of_mode (ctx := ctx) inv3 hmut5 16194 (by rw [hc'.readNat_mode]; rfl)
        (by decide) (by decide) (fun w hw _ => InflateStateInv.wbits8 inv3 hmode3 hrange hw)
    have hmsg' : IfMsgOk ctx s'.mem := IfMsgOk.of_pres hh.msg
      ((hmut5.2.1 _ ctx.sb_ne_st).trans (hmut3.2.1 _ ctx.sb_ne_st))
      (fun b blk hb hk => (hmut5.2.1 b (hc.glob_ne_st hb hk)).trans (hmut3.2.1 b (hc.glob_ne_st hb hk)))
    have hg' : IfGhost ctx { rv1 with hold := 0, bits := 0 }
        { sf with length := BitVec.ofNat 32 (rv1.hold % 2 ^ 16), mode := BitVec.ofNat 32 16194 } := by
      refine ⟨fun hm0' hb0' hhv' => ?_, fun hlt => ?_⟩
      · change rv1.have_ = ctx.availIn0 at hhv'
        exact absurd (by omega) (hnoin hm0' hb0')
      · change rv1.out < ctx.availOut0 at hlt
        rw [a5, hout_eq] at hlt; exact absurd hlt (Nat.lt_irrefl _)
    refine hcopy _ _ _ s' (IfHead.step_nonExtra (hlf := hh.lf.step_oth hh.core (Or.inl (by dsimp only; decide)) rfl (hh.lf.2.2.of_sb_eq ((hmut5.2.1 _ ctx.sb_ne_st).trans (hmut3.2.1 _ ctx.sb_ne_st)))
        (fun h => by first | exact h | (rw [← a7]; exact h)) (fun b _ _ h2 => (hmut5.2.1 b h2).trans (hmut3.2.1 b h2))
        (readField?_congr_block _ ((hmut5.2.1 _ ctx.sb_ne_st).trans (hmut3.2.1 _ ctx.sb_ne_st))))
      hh hc' hinv' hg' hmsg' (fun _ => a1.trans hret) rfl
      ⟨by dsimp only; decide, by dsimp only; decide⟩
      (fun b hb => (hmut5.2.1 b (hh.headBlk_ok hb).2.1).trans (hmut3.2.1 b (hh.headBlk_ok hb).2.1)))
      (by dsimp only; decide) (fun hs => ?_)
    rw [hc'.ifMeas_eq', hn hs, hm0]
    refine Nat.le_of_lt (ifMeasOf_lt_of_prog hnt ?_)
    unfold ifProg; dsimp only
    change rv1.left = rv.left at a7
    rw [a7]; change 32 ≤ rv1.bits at hn32
    have hb8 : rv.bits - rv.bits % 8 ≤ rv.bits := Nat.sub_le _ _
    change 8 * rv1.have_ + rv1.bits = 8 * rv.have_ + (rv.bits - rv.bits % 8) at a9
    omega


/-! ## `case COPY_:` / `case COPY:` up to `copy = state->length;` -/

/-- **Open obligation** (hand-off): items 89.. (`if (copy) { min; zmemcpy(put, next, copy);
have -= copy; next += copy; left -= copy; put += copy; state->length -= copy; break; }
state->mode = TYPE; break;`) as a loop step, from mode `COPY` with `copy == state->length`. -/
def IfCopyArm (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) (n : Nat) (kp : ContPost) : Prop :=
  ∀ rv sf sv s, IfHead ctx rv sf sv s → sf.mode.toNat = 16195 → rv.copy = .int .u32 sf.length →
    (strict = true → ifMeas ctx s ≤ n) →
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp s (ifCopyAnn.drop 4)

/-- Entry at `case COPY:` (items 87..). -/
def IfCopyEntry (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) (n : Nat) (kp : ContPost) : Prop :=
  ∀ rv sf sv s, IfHead ctx rv sf sv s → sf.mode.toNat = 16195 → (strict = true → ifMeas ctx s ≤ n) →
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp s (ifCopyAnn.drop 2)

theorem ifMeasOf_copy_eq (l h b : Nat) : ifMeasOf 16195 l h b = ifMeasOf 16194 l h b := by
  simp [ifMeasOf, ifTerminal, ifRank, M_DONE, M_HEAD, M_CHECK, M_LENGTH, M_TYPE, M_TYPEDO, M_COPY_,
    M_COPY]

theorem if_step_copy_entry {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {kp : ContPost} (harm : IfCopyArm ctx strict contracts n kp) :
    IfCopyEntry ctx strict contracts n kp := by
  intro rv sf sv s hh hmode hn
  have hc := hh.core
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  show vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp _
    (.caseStmt 16195 .nop :: _ :: _ :: _)
  rw [vcStmtListGen_cons_mk, vcStmtGen_caseStmt_mk, vcStmtGen_nop_mk]
  try dsimp only
  obtain ⟨a0, tl0, hct⟩ : ∃ a tl, ifCopyAnn.drop 4 = a :: tl := ⟨_, _, rfl⟩
  show vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp _
    (.expr (.assign .eq (.var "copy") (.arrow (.var "state") "length")) :: ifCopyAnn.drop 4)
  rw [hct, vcStmtListGen_cons_mk]
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "length" = some (108, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "length" = some _)
  obtain ⟨stblk, hstb, _⟩ := hc.st_blk8328
  have hrd : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((108 : Nat) : Int)))
      (.int .u32) = some (.int .u32 sf.length) :=
    hc.state_at (108, 4, .int .u32, fun sf => .int .u32 sf.length) (by simp [ifFieldTable])
  refine vc_reg_load_field (ctx := ctx) (b := ctx.iw.stBid) (boff := 0) rfl rfl rfl rfl hfl
    (fun _ _ h => CTy.noConfusion h) rfl ⟨stblk, hstb⟩ hrd
    (fun _ _ => Zlib.Proof.Infback.vcCast_u32_id _) ⟨_, rfl⟩ rfl ?_
  rw [← hct]
  have hregs : (mkIfRegs ctx rv).set "copy" (.int .u32 sf.length) (.int .u32) =
      mkIfRegs ctx { rv with copy := .int .u32 sf.length } := rfl
  rw [hregs]
  have hc' := hc.with_regs { rv with copy := .int .u32 sf.length } hc.ret_ty hc.len_ty hc.from_ty
    (Or.inl ⟨_, rfl⟩) hc.bits_le hc.hold_lt hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf
  refine harm _ _ _ _ (IfHead.step_nonExtra (hent := by rw [hmode]; decide)
    (hlf := hh.lf.step_eq (Or.inr ⟨rfl, rfl, rfl⟩) rfl (fun h => h)) hh hc' hh.inv ⟨hh.ghost.1, hh.ghost.2⟩ hh.msg (fun h => hh.ret0 h) rfl
    ⟨by rw [hmode]; decide, by rw [hmode]; decide⟩ (fun _ _ => rfl)) hmode rfl (fun hs => ?_)
  rw [hc'.ifMeas_eq']; rw [hc.ifMeas_eq'] at hn; exact hn hs

theorem if_step_copy_ {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {kp : ContPost} (hent : IfCopyEntry ctx strict contracts n kp) :
    IfCopyStep ctx strict contracts n kp := by
  intro rv sf sv s hh hmode hn
  have hc := hh.core
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  show vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp _
    (.caseStmt 16194 .nop :: .expr (.assign .eq (.arrow (.var "state") "mode") (.var "COPY")) ::
      ifCopyAnn.drop 2)
  obtain ⟨a0, tl0, hct⟩ : ∃ a tl, ifCopyAnn.drop 2 = a :: tl := ⟨_, _, rfl⟩
  rw [hct, vcStmtListGen_cons_mk, vcStmtGen_caseStmt_mk, vcStmtGen_nop_mk]
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  have henum : Sem.enumConst? ctx.prog.tags "COPY" = some ((16195 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_COPY
  refine vc_set_mode_mut hc rfl rfl
    (ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
    henum (by decide) (fun s' hc' _ hr hs hmut => ?_)
  rcases s' with ⟨r', st', m', os'⟩
  simp only at hr hs
  subst hr hs
  try dsimp only
  rw [← hct]
  have hrange : 16181 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16208 := by rw [hmode]; decide
  have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv m' ctx.strm ctx.iw :=
    InflateStateInv.of_mode (ctx := ctx) hh.inv hmut 16195 (by rw [hc'.readNat_mode]; rfl)
      (by decide) (by decide) (fun w hw _ => InflateStateInv.wbits8 hh.inv hc.readNat_mode hrange hw)
  have hg' : IfGhost ctx rv { sf with mode := BitVec.ofNat 32 16195 } := by
    refine ⟨fun hm0' hb0' hhv => ?_, fun hlt => ?_⟩
    · rcases (hh.ghost.noInput hm0' hb0' hhv).2.2 with h | h <;> (rw [hmode] at h; cases h)
    · rcases hh.ghost.outReset hlt with h | h | h | h <;> (rw [hmode] at h; cases h)
  refine hent _ _ _ _ (IfHead.step_nonExtra
    (hlf := hh.lf.step_oth hh.core (Or.inl (by dsimp only; decide)) rfl (hh.lf.2.2.of_sb_eq (hmut.2.1 _ ctx.sb_ne_st))
      (fun h => by first | exact h | (rw [← a7]; exact h)) (fun b _ _ h2 => hmut.2.1 b h2) (readField?_congr_block _ (hmut.2.1 _ ctx.sb_ne_st)))
    hh hc' hinv' hg'
    (IfMsgOk.of_pres hh.msg (hmut.2.1 _ ctx.sb_ne_st)
      (fun b blk hb hk => hmut.2.1 b (hc.glob_ne_st hb hk)))
    (fun _ => hh.ret0 (by rw [hmode]; decide)) rfl ⟨by dsimp only; decide, by dsimp only; decide⟩
    (fun b hb => hmut.2.1 b (hh.headBlk_ok hb).2.1)) rfl (fun hs => ?_)
  rw [hc'.ifMeas_eq']
  rw [hc.ifMeas_eq', hmode] at hn
  have := hn hs
  show ifMeasOf 16195 _ _ _ ≤ n
  rw [ifMeasOf_copy_eq]; exact this


/-! ## `if (copy) { … }  state->mode = TYPE; break;` -/

/-- The `if (copy)` body block (item 89's then-branch, annotated). -/
def ifCopyBody : AnnStmt :=
  match ifCopyAnn.drop 4 with
  | .ifStmt _ b _ :: _ => b
  | _ => .nop

/-- **Open obligation** (hand-off): the copy block `{ if (copy > have) copy = have; if (copy > left)
copy = left; if (copy == 0) goto inf_leave; zmemcpy(put, next, copy); have -= copy; next += copy;
left -= copy; put += copy; state->length -= copy; break; }`: every `break` re-establishes the shared
invariant at a strictly smaller measure, `goto inf_leave` establishes `IfLeavePost`. -/
def IfCopyBody (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) (n : Nat) : Prop :=
  ∀ rv sf sv s (k : ContPost), IfHead ctx rv sf sv s → sf.mode.toNat = 16195 →
    rv.copy = .int .u32 sf.length → sf.length ≠ 0 → (strict = true → ifMeas ctx s ≤ n) →
    (∀ s rv sf sv, IfHead ctx rv sf sv s → (strict = true → ifMeas ctx s < n) → k.onBreak s) →
    (∀ s, IfLeavePostG ctx s → k.onGoto "inf_leave" s) →
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s ifCopyBody

theorem if_copy_arm {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {kp : ContPost} (hK : IfStepK ctx strict n kp) (hbody : IfCopyBody ctx strict contracts n) :
    IfCopyArm ctx strict contracts n kp := by
  intro rv sf sv s hh hmode hcp hn
  have hc := hh.core
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  show vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp _
    (.ifStmt (.var "copy") ifCopyBody none ::
      .expr (.assign .eq (.arrow (.var "state") "mode") (.var "TYPE")) :: .breakStmt :: ifCopyAnn.drop 7)
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_var_mk]
  have hlu : (mkIfRegs ctx rv).lookup "copy" = some (.int .u32 sf.length, .int .u32) := by
    rw [← hcp]; rfl
  rw [hlu, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  unfold vcBranch vcTruthy
  refine ⟨fun hT => ?_, fun _ => ?_⟩
  · refine hbody rv sf sv _ _ hh hmode hcp hT hn (fun s' rv' sf' sv' hh' hlt => hK.1 s' rv' sf' sv' hh' hlt)
      (fun s' hp => ?_)
    try dsimp only
    split
    · rename_i heq; cases heq
    · exact ⟨rfl, hK.2 s' hp⟩
  · try dsimp only
    rw [vcStmtListGen_cons_mk]
    have henum : Sem.enumConst? ctx.prog.tags "TYPE" = some ((16191 : Nat) : Int) := by
      rw [ctx.h.prog_tags_eq]; exact enumConst_TYPE
    refine vc_set_mode_mut hc rfl rfl
      (ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      henum (by decide) (fun s' hc' _ hr hs hmut => ?_)
    rcases s' with ⟨r', st', m', os'⟩
    simp only at hr hs
    subst hr hs
    try dsimp only
    have hrange : 16181 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16208 := by rw [hmode]; decide
    have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv m' ctx.strm ctx.iw :=
      InflateStateInv.of_mode (ctx := ctx) hh.inv hmut 16191 (by rw [hc'.readNat_mode]; rfl)
        (by decide) (by decide) (fun w hw _ => InflateStateInv.wbits8 hh.inv hc.readNat_mode hrange hw)
    have hg' : IfGhost ctx rv { sf with mode := BitVec.ofNat 32 16191 } := by
      refine ⟨fun hm0' hb0' hhv => ?_, fun hlt => ?_⟩
      · rcases (hh.ghost.noInput hm0' hb0' hhv).2.2 with h | h <;> (rw [hmode] at h; cases h)
      · rcases hh.ghost.outReset hlt with h | h | h | h <;> (rw [hmode] at h; cases h)
    refine vcStmtListGen_break_cons (hK.1 _ _ _ _ (IfHead.step_nonExtra
      (hlf := hh.lf.step_oth hh.core (Or.inl (by dsimp only; decide)) rfl (hh.lf.2.2.of_sb_eq (hmut.2.1 _ ctx.sb_ne_st))
      (fun h => by first | exact h | (rw [← a7]; exact h)) (fun b _ _ h2 => hmut.2.1 b h2) (readField?_congr_block _ (hmut.2.1 _ ctx.sb_ne_st)))
      hh hc' hinv' hg'
      (IfMsgOk.of_pres hh.msg (hmut.2.1 _ ctx.sb_ne_st)
        (fun b blk hb hk => hmut.2.1 b (hc.glob_ne_st hb hk)))
      (fun _ => hh.ret0 (by rw [hmode]; decide)) rfl ⟨by dsimp only; decide, by dsimp only; decide⟩
      (fun b hb => hmut.2.1 b (hh.headBlk_ok hb).2.1)) (fun hs => ?_))
    rw [hc'.ifMeas_eq']
    rw [hc.ifMeas_eq', hmode] at hn
    refine Nat.lt_of_lt_of_le ?_ (hn hs)
    exact ifMeasOf_lt_of_rank (by decide) (Nat.le_refl _) (by dsimp only; decide)

end Zlib.Proof.InflateMain
