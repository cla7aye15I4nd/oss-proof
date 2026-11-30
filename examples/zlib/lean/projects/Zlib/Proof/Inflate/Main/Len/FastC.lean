import Zlib.Proof.Inflate.Main.Len.FastB

/-!
# `Zlib.Proof.InflateMainLenFastC` — `LnFastPostVC` from the spec-level `LnFastHeadOK`

`LOAD(); if (state->mode == TYPE) state->back = -1; break;` is proved (`vc_load`,
`ln_vc_type_back`, `ln_vc_backm1`); left open is `LnFastHeadOK` (spec-level, no VC): from the
callee's frozen post, the six `LOAD` reads, the flat state after `LOAD`, and the shared head at
the exit (after the `back = -1` store when `inflate_fast` left TYPE) with the measure below `n`.
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl
open Zlib.Proof.Infback (infStatePtrTy)

set_option maxRecDepth 200000

/-- `if (state->mode == TYPE) state->back = -1;` -/
theorem ln_vc_type_back {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s)
    (hmode : sf.mode.toNat = 16200 ∨ sf.mode.toNat = 16191 ∨ sf.mode.toNat = 16209)
    (htype : sf.mode.toNat = 16191 → ∀ s', IfCore ctx rv { sf with back := lnBM1 } sv s' →
      s'.os = s.os → MemMutRange s.mem s'.mem ctx.iw.stBid 8316 (8316 + 4) → k.normal s')
    (hok : sf.mode.toNat ≠ 16191 → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s lnTypeBack := by
  have hrd : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 8)
      (.typedef "inflate_mode" (.int .u32)) = some (.int .u32 sf.mode) := by
    simpa [Sem.readVal, CTy.unqual] using
      hc.state_at (8, 4, .int .u32, fun sf => .int .u32 sf.mode) (by simp [ifFieldTable])
  have hc0 := hc
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold lnTypeBack
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  have hfl_mode : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "mode" =
      some (8, .typedef "inflate_mode" (.int .u32)) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "mode" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_mode]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have h8 : Int64.ofInt ((0 : Int64).toInt + (8 : Nat)) = Int64.ofNat 8 := rfl
  obtain ⟨stblk, hstb, _⟩ := hc.st_blk8328
  dsimp only at hrd
  rw [h8, hrd]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  try dsimp only
  rw [vcExprR_var_mk]
  have hlu_b : (mkIfRegs ctx rv).lookup "TYPE" = none := rfl
  have hlu_bs : ctx.stkEnv.lookup "TYPE" = none := rfl
  have hlu_bb : ctx.baseEnv.lookup "TYPE" = none :=
    ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide))
  have hen : Sem.enumConst? ctx.prog.tags "TYPE" = some ((16191 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_TYPE
  rw [hlu_b, vcVarCont_none]
  try dsimp only
  rw [hlu_bs]
  try dsimp only
  rw [hlu_bb]
  try dsimp only
  rw [hen]
  try dsimp only
  refine Zlib.Proof.Infback.ib_vcBinary_int_ty rfl rfl ⟨trivial, ?_⟩
  refine ⟨fun hne => ?_, fun hz => ?_⟩
  · rcases hmode with h | h | h
    · exfalso; apply hne; rw [tl_bv_of_toNat h (by decide)]; decide
    · exact ln_vc_backm1 hc0 (htype h)
    · exfalso; apply hne; rw [tl_bv_of_toNat h (by decide)]; decide
  · rcases hmode with h | h | h
    · exact hok (by rw [h]; decide)
    · exfalso; apply hz; rw [tl_bv_of_toNat h (by decide)]; decide
    · exact hok (by rw [h]; decide)

/-- **Open** (spec-level): reading the callee's frozen post back into the shared head. -/
def LnFastHeadOK (ctx : IfCtx) (strict : Bool) : Prop :=
  ∀ rv sf sv s s1 (rv' : Val) (m' : Mem) (os' : OSState) (n : Nat),
    LnFastRestored ctx rv sf sv s s1 → (strict = true → ifMeas ctx s ≤ n) →
    FrozenInflateFastPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s1.mem s1.os (lnFastArgs ctx rv) rv' m' os' →
    ∃ (vput vnext : Val) (nl nh nho nbi : Nat),
      (∃ blk, m'.blocks ctx.sb = some blk) ∧ (∃ blk, m'.blocks ctx.iw.stBid = some blk) ∧
      Sem.readVal ctx.prog.tags m' ctx.sb (Int64.ofInt (ctx.soff.toInt + ((24 : Nat) : Int)))
        (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = some vput ∧
      Sem.readVal ctx.prog.tags m' ctx.sb (Int64.ofInt (ctx.soff.toInt + ((32 : Nat) : Int)))
        (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 nl)) ∧
      Sem.readVal ctx.prog.tags m' ctx.sb (Int64.ofInt (ctx.soff.toInt + ((0 : Nat) : Int)))
        (.ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) = some vnext ∧
      Sem.readVal ctx.prog.tags m' ctx.sb (Int64.ofInt (ctx.soff.toInt + ((8 : Nat) : Int)))
        (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 nh)) ∧
      Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 96) (.int .u64) =
        some (.int .u64 (BitVec.ofNat 64 nho)) ∧
      Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 104) (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 nbi)) ∧
      (vput = .null ∨ ∃ b o, vput = .ptr b o) ∧ (vnext = .null ∨ ∃ b o, vnext = .ptr b o) ∧
      ∃ (sf' : IfFields) (sv' : IfStkVals),
        IfCore ctx (loadRegs rv vput nl vnext nh nho nbi) sf' sv'
          ⟨mkIfRegs ctx (loadRegs rv vput nl vnext nh nho nbi), ctx.stkEnv, m', os'⟩ ∧
        (sf'.mode.toNat = 16200 ∨ sf'.mode.toNat = 16191 ∨ sf'.mode.toNat = 16209) ∧
        (sf'.mode.toNat ≠ 16191 →
          IfHead ctx (loadRegs rv vput nl vnext nh nho nbi) sf' sv'
            ⟨mkIfRegs ctx (loadRegs rv vput nl vnext nh nho nbi), ctx.stkEnv, m', os'⟩ ∧
          (strict = true → ifMeas ctx ⟨mkIfRegs ctx (loadRegs rv vput nl vnext nh nho nbi), ctx.stkEnv, m', os'⟩ < n)) ∧
        (sf'.mode.toNat = 16191 → ∀ s'', IfCore ctx (loadRegs rv vput nl vnext nh nho nbi) { sf' with back := lnBM1 } sv' s'' →
          s''.os = os' → MemMutRange m' s''.mem ctx.iw.stBid 8316 (8316 + 4) →
          IfHead ctx (loadRegs rv vput nl vnext nh nho nbi) { sf' with back := lnBM1 } sv' s'' ∧
          (strict = true → ifMeas ctx s'' < n))

theorem ln_fast_post {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    (hH : LnFastHeadOK ctx strict) : LnFastPostVC ctx strict contracts := by
  intro rv sf sv s s1 rv' m' os' n k hR hn hpo hbrk _
  obtain ⟨vput, vnext, nl, nh, nho, nbi, hsb, hst, hno, hao, hni, hai, hho, hbi, hvp, hvn,
    sf', sv', hcL, hmode, hnt, hty⟩ := hH rv sf sv s s1 rv' m' os' n hR hn hpo
  rw [vcStmtListGen_cons_mk]
  refine vc_load hsb hst hno hao hni hai hho hbi hvp hvn ?_
  dsimp only
  rw [vcStmtListGen_cons_mk]
  refine ln_vc_type_back hcL hmode (fun h s'' hc'' hos'' hmut'' => ?_) (fun hne => ?_)
  · obtain ⟨hh'', hme''⟩ := hty h s'' hc'' hos'' hmut''
    rcases s'' with ⟨r'', st'', m'', o''⟩
    have hr := hc''.regs_eq
    have hs := hc''.stack_eq
    simp only at hr hs
    subst hr hs
    dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
    exact hbrk _ _ _ _ hh'' hme''
  · obtain ⟨hh', hme'⟩ := hnt hne
    dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
    exact hbrk _ _ _ _ hh' hme'

end Zlib.Proof.InflateMain.Len
