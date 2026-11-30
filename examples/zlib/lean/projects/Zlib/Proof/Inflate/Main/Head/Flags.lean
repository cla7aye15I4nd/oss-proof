import Zlib.Proof.Inflate.Main.Head.Hdr

/-!
# `Zlib.Proof.InflateMainHeadFlags` — `case FLAGS:` of `inflate()` (falls through into TIME)

* `vc_needbitsM`: local `NEEDBITS(n)` whose loop invariant also records `have' ≤ have`
  (the shared `vc_needbits` does not export it; needed for the ghost `noInput` in header modes).
* `vc_flags_case`: from `HdrState` at FLAGS, the body reaches BAD (`break`, smaller measure),
  `goto inf_leave` (`IfLeavePost`), or falls through with `HdrState` at TIME (`hnext`).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy vcStmtGen_doWhileZero)

set_option maxRecDepth 200000

def flagsTail (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  [ ifNeedAnnM ctx strict 16,
    .expr (.assign .eq (.arrow (.var "state") "flags") (.cast (.int .i32) (.paren (.var "hold")))),
    .ifStmt (.binary .ne (.paren (.binary .bitAnd (.arrow (.var "state") "flags")
      (.lit 255 .i32 .none .hex))) (.lit 8)) (ifBadBlock "unknown compression method") none,
    .ifStmt (.binary .bitAnd (.arrow (.var "state") "flags") (.lit 57344 .i32 .none .hex))
      (ifBadBlock "unknown header flags set") none,
    .ifStmt (.binary .ne (.arrow (.var "state") "head") (.lit 0))
      (.expr (.assign .eq (.arrow (.arrow (.var "state") "head") "text")
        (.cast (.int .i32) (.paren (.binary .bitAnd (.paren (.binary .shr (.var "hold") (.lit 8)))
          (.lit 1)))))) none,
    .ifStmt (ifHdrCrcCond 4) ifCrc2Ann none,
    ifInitBitsAnn,
    .expr (hdSetMode "TIME") ]

theorem ifSwitchList_flags (ctx : IfCtx) (strict : Bool) :
    (ifSwitchList.drop 17).take 9 = .caseStmt 16181 .nop :: AnnStmt.eraseList (flagsTail ctx strict) :=
  rfl

set_option linter.unusedSimpArgs false in
/-- Pure evaluation of any expression built from `state->flags`, `state->wrap`, `hold`, literals,
`&`, `!=`, `>>`, casts and `&&` (the header-mode conditions). -/
theorem hdr_cond_eval {ctx : IfCtx} {contracts : ContractEnv} {rv : IfRegs} {sf : IfFields}
    {sv : IfStkVals} {s : SymState} (hc : IfCore ctx rv sf sv s) (c : CExpr)
    (hcs : c = .binary .ne (.paren (.binary .bitAnd (.arrow (.var "state") "flags")
      (.lit 255 .i32 .none .hex))) (.lit 8) ∨
      c = .binary .bitAnd (.arrow (.var "state") "flags") (.lit 57344 .i32 .none .hex)) :
    CondEval ctx contracts s c True := by
  intro K hK
  rcases s with ⟨regs, stk, m, os⟩
  have hr : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hr
  have hlu_st : (mkIfRegs ctx rv).lookup "state" =
      some (.ptr ctx.iw.stBid 0, Zlib.Proof.Infback.infStatePtrTy) := rfl
  have hlu_h : (mkIfRegs ctx rv).lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := rfl
  have hfl_fl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "flags" = some (28, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "flags" = some _)
  have hfl_wr : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "wrap" = some (16, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "wrap" = some _)
  have h28 : Int64.ofInt ((0 : Int64).toInt + (28 : Nat)) = Int64.ofNat 28 := rfl
  have h16 : Int64.ofInt ((0 : Int64).toInt + (16 : Nat)) = Int64.ofNat 16 := rfl
  have hrd_fl := hc.state_at.rd_flags
  have hrd_wr := hc.state_at.rd_wrap
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  rcases hcs with rfl | rfl <;>
  · simp only [vcExprR_logAnd_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_arrow_mk,
      vcExprR_var_mk, hlu_st, hlu_h, vcVarCont_some, infStatePtrTy, CTy.unqual, CTy.decay, hfl_fl,
      hfl_wr, vcReadHeapPlace, h28, h16, hrd_fl, hrd_wr, vcExprR_lit_mk, vcExprR_cast_mk, Sem.ofIntCast,
      vcBranch, vcTruthy]
    repeat' (first | exact ⟨stblk, hstb⟩ | exact hK _ _ _ _ _ (fun _ => trivial) | decide | exact Val.noConfusion | exact List.not_mem_nil | exact (fun h => absurd h (by decide)) | trivial | rfl | apply And.intro | intro _)

/-- `case FLAGS:` -/
theorem vc_flags_case {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hctr : IfHdrContracts ctx contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (h : HdrState ctx n rv sf sv s) (hmode : sf.mode.toNat = 16181) (hK : IfCaseK ctx n k)
    (hnext : ∀ rv' sf' s', HdrState ctx n rv' sf' sv s' → sf'.mode.toNat = 16182 → rv'.bits = 0 →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' rest) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (flagsTail ctx strict ++ rest) := by
  have hnt : ifTerminal sf.mode.toNat = false := by rw [hmode]; decide
  -- `NEEDBITS(16)`
  refine if_seq1 (fun s2 => ∃ rv2, IfCore ctx rv2 sf sv s2 ∧ 16 ≤ rv2.bits ∧ NbAgree rv rv2 ∧
      rv2.have_ ≤ rv.have_ ∧ s2.mem = s.mem ∧ s2.os = s.os)
    (fun _ => rfl) (fun lbl => hrest lbl) ?_ ?_
  · unfold ifNeedAnnM
    refine vc_needbitsM (e := .lit ((16 : Nat) : Int)) (nValFn := fun _ => 16) (ik := .i32)
      (nbv := BitVec.ofInt IntKind.i32.bits ((16 : Nat) : Int)) h.core (by decide) rfl
      (fun rv1 s1 K _ _ _ hK => by rcases s1; rw [vcExprR_lit_mk]; exact hK) ?_ ?_
    · intro rv' s' hc' h0 _ hag hmem _
      exact hK.leave s' (hdr_leave_of_pull h hc' h0 hag hmem)
    · intro rv' s' hc' hlo _ hag hhv hmem hos
      exact ⟨rv', hc', hlo, hag, hhv, hmem, hos⟩
  rintro s2 ⟨rv2, hc2, hlo2, hag2, hhv2, hmem2, _⟩
  have h9 := hag2.2.2.2.2.2.2.2.2
  have h2 : HdrState ctx n rv2 sf sv s2 :=
    hdr_step h hc2 rfl h.lo h.hi (by rw [hmem2]; exact h.msg) (by rw [hmem2]; exact h.headOk)
      (by unfold ifProg; rw [hag2.2.2.2.2.2.2.1]; omega) hhv2 hag2.2.2.2.2.1 hag2.1
  -- `state->flags = (int)(hold);`
  have hfl_fl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "flags" = some (28, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "flags" = some _)
  refine if_seq1 (fun s3 => ∃ v, IfCore ctx rv2 { sf with flags := i32Of v } sv s3 ∧ SetFr ctx s2 s3)
    (fun _ => rfl) (fun lbl => hrest lbl) ?_ ?_
  · refine hd_vc_st_set_e (P := fun v t => (∃ bv : BitVec IntKind.i32.bits, v = .int .i32 bv) ∧ t = .int .i32)
      (cvf := fun v => v) (sff := fun v => { sf with flags := i32Of v }) (rty := .int .i32)
      h2.core hfl_fl rfl ?_
      (fun v t hP m K => by obtain ⟨⟨bv, rfl⟩, rfl⟩ := hP; exact vcCast_i32_id m bv K)
      (fun v t hP => by obtain ⟨⟨bv, rfl⟩, rfl⟩ := hP; exact ⟨_, rfl⟩) rfl
      (sizeofTy_int _ _) (alignofTy_int _ _) ⟨2, rfl⟩ rfl (by decide)
      (fun _ _ _ e he hd => by
          simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | rfl | exact absurd hd (by decide))
      (fun _ => rfl)
      (fun v t hP e he hnd => by
          obtain ⟨⟨bv, rfl⟩, rfl⟩ := hP
          simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact ⟨rfl, rfl, congrArg _ (BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat _ _).trans
              (Nat.mod_eq_of_lt bv.isLt)))⟩ | exact absurd (by decide) hnd)
      (fun v t s' _ hc' hfr => ⟨v, hc', hfr⟩)
    intro K hK
    rcases s2 with ⟨regs2, stk2, m2, os2⟩
    have hr2 : regs2 = mkIfRegs ctx rv2 := hc2.regs_eq
    subst hr2
    have hlu_h : (mkIfRegs ctx rv2).lookup "hold" =
        some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv2.hold), .int .u64) := rfl
    rw [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_var_mk, hlu_h, vcVarCont_some]
    exact ⟨rfl, List.not_mem_nil, Val.noConfusion, hK _ _ ⟨⟨_, rfl⟩, rfl⟩⟩
  rintro s3 ⟨v3, hc3, hfr3⟩
  have h3 : HdrState ctx n rv2 { sf with flags := i32Of v3 } sv s3 :=
    hdr_step h2 hc3 rfl (by dsimp only; exact h.lo) (by dsimp only; exact h.hi)
      (h2.msg.of_fr h2.core.frame hfr3) (h2.headOk.of_fr hfr3) (Nat.le_refl _) (Nat.le_refl _) rfl rfl
  have hcons3 := h3.cons
  -- the two BAD arms
  have hbadK : ∀ s' bid, IfCore ctx rv2 { { sf with flags := i32Of v3 } with mode := BitVec.ofNat 32 M_BAD } sv s' →
      ctx.mIn.blocks bid = none →
      readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) →
      (∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) →
      (∀ b, (s3.mem.blocks b).isSome = true → b ≠ ctx.iw.stBid → b ≠ ctx.sb →
        s'.mem.blocks b = s3.mem.blocks b) → (IfTotals ctx s3.mem → IfTotals ctx s'.mem) →
      CString s'.mem (.ptr bid 0) → k.onBreak s' := by
    intro s' bid hc' hin hrd hblk hfr htf hcs
    obtain ⟨hlt, hinv'⟩ := hdr_bad_brk (ifInvStep_holds ctx) h3.ws h3.core h3.inv
      (by rw [show ({ sf with flags := i32Of v3 } : IfFields).mode = sf.mode from rfl]; exact hnt)
      h3.headC h3.headOk hfr hcons3 hc' hin hrd hblk (htf h3.headOk.2) h3.ou hcs
    exact hK.brk s' (Nat.lt_of_lt_of_le hlt h3.meas) hinv'
  refine if_seq1 (fun s' => s' = s3) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_if_bad (by decide) hc3 (hdr_cond_eval hc3 _ (Or.inl rfl)) hbadK (fun _ => rfl)) ?_
  intro s' hs'; rw [hs']
  refine if_seq1 (fun s' => s' = s3) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_if_bad (by decide) hc3 (hdr_cond_eval hc3 _ (Or.inr rfl)) hbadK (fun _ => rfl)) ?_
  intro s' hs'; rw [hs']
  -- `if (state->head != Z_NULL) state->head->text = (int)((hold >> 8) & 1);`
  have hfl_tx : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) "text" =
      some (0, .int .i32) :=
    (gzHeaderLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "gz_header" (.structTy "gz_header_s")) rfl
      (by zlib_schema_field_tac : gzHeaderSchema.field? "text" = some _)
  refine if_seq1 (fun s5 => IfCore ctx rv2 { sf with flags := i32Of v3 } sv s5 ∧ IfHeadOk ctx s5.mem ∧
      IfMsgOk ctx s5.mem ∧ HdOutFr ctx s3.mem s5.mem) (fun _ => rfl) (fun lbl => hrest lbl)
    (headIfStore_holds hfl_tx (by decide) (by decide) (Or.inl (by decide)) ?_ hc3 h3.headC h3.headOk
      h3.inv h3.msg (fun s5 hc5 hho5 _ hm5 _ hfo => ⟨hc5, hho5, hm5, hfo⟩)) ?_
  · intro rvx sfx svx sx hcx K hK
    rcases sx with ⟨regsx, stkx, mx, osx⟩
    have hrx : regsx = mkIfRegs ctx rvx := hcx.regs_eq
    subst hrx
    have hlu_h : (mkIfRegs ctx rvx).lookup "hold" =
        some (.int .u64 (BitVec.ofNat IntKind.u64.bits rvx.hold), .int .u64) := rfl
    simp only [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_var_mk, hlu_h,
      vcVarCont_some, vcExprR_lit_mk, Sem.ofIntCast, CTy.decay]
    repeat' (first | exact hK _ | decide | exact Val.noConfusion | exact List.not_mem_nil | exact (fun h => absurd h (by decide)) | trivial | rfl | apply And.intro | intro _)
  rintro s5 ⟨hc5, hho5, hm5, hfo5⟩
  have h5 : HdrState ctx n rv2 { sf with flags := i32Of v3 } sv s5 :=
    hdr_step h3 hc5 rfl h3.lo h3.hi hm5 hho5 (Nat.le_refl _) (Nat.le_refl _) rfl rfl (hofr := hfo5)
  -- conditional `CRC2`
  refine if_seq1 (fun s6 => ∃ ck : BitVec 64, IfCore ctx rv2 { { sf with flags := i32Of v3 } with check := ck } sv s6 ∧
      SetFr ctx s5 s6) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_if_crc2 hctr hc5 (fun s' bv hc' hfr => ⟨bv, hc', hfr⟩)) ?_
  rintro s6 ⟨ck6, hc6, hfr6⟩
  have h6 : HdrState ctx n rv2 { { sf with flags := i32Of v3 } with check := ck6 } sv s6 :=
    hdr_step h5 hc6 rfl h3.lo h3.hi (h5.msg.of_fr h5.core.frame hfr6) (h5.headOk.of_fr hfr6)
      (Nat.le_refl _) (Nat.le_refl _) rfl rfl
  -- `INITBITS();`
  refine if_seq1 (fun s7 => IfCore ctx { rv2 with hold := 0, bits := 0 }
      { { sf with flags := i32Of v3 } with check := ck6 } sv s7 ∧ s7.mem = s6.mem)
    (fun _ => rfl) (fun lbl => hrest lbl) ?_ ?_
  · unfold ifInitBitsAnn ifDw0
    exact vc_initbits hc6 (fun s' hc' hm _ => ⟨hc', hm⟩)
  rintro s7 ⟨hc7, hm7⟩
  have h7 : HdrState ctx n { rv2 with hold := 0, bits := 0 }
      { { sf with flags := i32Of v3 } with check := ck6 } sv s7 :=
    hdr_step h6 hc7 rfl h3.lo h3.hi (by rw [hm7]; exact h6.msg) (by rw [hm7]; exact h6.headOk)
      (by unfold ifProg; dsimp only; omega) (Nat.le_refl _) rfl rfl
  -- `state->mode = TIME;`
  have hlu_g : ctx.baseEnv.lookup "TIME" = none :=
    baseEnv_lookup_none' ctx _ (by decide) (ctx.h.base.gEnv_lookup_none "TIME" (by decide))
  have henum : Sem.enumConst? ctx.prog.tags "TIME" = some ((16182 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_TIME
  rcases s7 with ⟨regs7, stk7, m7, os7⟩
  change vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _
    (.expr (hdSetMode "TIME") :: rest)
  refine if_seq1 (fun s8 => IfCore ctx { rv2 with hold := 0, bits := 0 }
      { { { sf with flags := i32Of v3 } with check := ck6 } with mode := BitVec.ofNat 32 16182 } sv s8 ∧
      SetFr ctx ⟨regs7, stk7, m7, os7⟩ s8) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_set_mode hc7 rfl rfl hlu_g henum (by decide) (fun s' hc' _ hblk => ⟨hc', SetFr.of_st hblk⟩)) ?_
  rintro s8 ⟨hc8, hfr8⟩
  exact hnext _ _ s8 (hdr_step h7 hc8 rfl (by dsimp only; decide) (by dsimp only; decide) (h7.msg.of_fr h7.core.frame hfr8)
    (h7.headOk.of_fr hfr8) (Nat.le_refl _) (Nat.le_refl _) rfl rfl) rfl rfl

end Zlib.Proof.InflateMain
