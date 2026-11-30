import Zlib.Proof.Inflate.Main.Tbl.Call
import Zlib.Proof.Infback.Modes.Table.Table9

/-!
# `Zlib.Proof.InflateMainTblCodes` — items 106..108 of LENLENS and the `inflate_table(CODES)` pre

* `tl_vc_a106` (`state->next = state->codes;`), `tl_vc_a107` (`state->lencode = state->distcode =
  (const code *)(state->next);`), `tl_vc_a108` (`state->lenbits = 7;`).
* `tl_codes_pre`: `InflateTablePre` for `tlCodesArgs` (port of `InfbackModesTable6.ib_codes_pre`).
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

set_option maxRecDepth 200000

/-- `state->codes` decayed. -/
def tlPc (ctx : IfCtx) : Val := .ptr ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((1384 : Nat) : Int)))

theorem tlPc_eq (ctx : IfCtx) : tlPc ctx = .ptr ctx.iw.stBid 1384 := rfl

theorem tlPc_eq' (ctx : IfCtx) : tlPc ctx = .ptr ctx.iw.stBid (Int64.ofNat 1384) := rfl

theorem tl_read_state_ptrf {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {fld : String} {off : Nat}
    {pt : CTy} {v : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IfCore ctx rv sf sv s)
    (hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .ptr pt))
    (hrd : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + (off : Nat)))
      (.ptr pt) = some v)
    (hmv : "state" ∉ mv) (hmh : mh = [])
    (hK : K v (.ptr pt) s mv mh) :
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

theorem tl_fl_ptr (ctx : IfCtx) (fld : String) (off : Nat) (t : CTy)
    (h : inflateStateSchema.field? fld = some ⟨fld, off, .ptr t, 8, 8⟩) :
    fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .ptr t) :=
  (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl h

theorem tl_align_ptr (tags : TypeEnv) (t : CTy) : alignofTy tags (.ptr t) = 8 := by
  unfold alignofTy alignofAux; rfl

/-- `state->next = state->codes;` -/
theorem tl_vc_a106 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s', IfCore ctx rv { sf with snext := tlPc ctx } sv s' →
      s'.os = s.os → MemMutRange s.mem s'.mem ctx.iw.stBid 160 (160 + 8) → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s tlA106 :=
  vc_st_set_e (sf' := { sf with snext := tlPc ctx }) (v := tlPc ctx) (cv := tlPc ctx)
    (sz := 8) (al := 8) hc (tl_fl_ptr ctx "next" 160 codeCTy (by zlib_schema_field_tac)) rfl
    (fun K hK => tl_read_state_arr hc
      (tl_fl_arr ctx "codes" 1384 6928 codeCTy 1732 2 (by zlib_schema_field_tac)) (by simp) hK)
    (fun m K => vcCast_ptrTy_id m _ _ (Or.inr ⟨_, _, rfl⟩) K) (Or.inr ⟨_, _, rfl⟩) rfl
    (sizeofTy_ptr _ _) (tl_align_ptr _ _) ⟨1, rfl⟩ (by decide) (by decide)
    (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
    (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
    (fun s' hc' _ _ hos hmut => hk s' hc' hos hmut)

/-- `state->lenbits = 7;` -/
theorem tl_vc_a108 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s', IfCore ctx rv { sf with lenbits := 7 } sv s' →
      s'.os = s.os → MemMutRange s.mem s'.mem ctx.iw.stBid 136 (136 + 4) → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s tlA108 :=
  vc_st_set_e (sf' := { sf with lenbits := 7 }) (v := .int .i32 (BitVec.ofInt IntKind.i32.bits 7))
    (vty := .int .i32) (cv := .int .u32 7)
    (sz := 4) (al := 4) hc (if_fl_u32 ctx "lenbits" 136 (by zlib_schema_field_tac)) rfl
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
    (fun s' hc' _ _ hos hmut => hk s' hc' hos hmut)

/-- `state->lencode = state->distcode = (const code *)(state->next);` with `next = codes`. -/
theorem tl_vc_a107 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s) (hsn : sf.snext = tlPc ctx)
    (hk : ∀ s', IfCore ctx rv { sf with distcode := tlPc ctx, lencode := tlPc ctx } sv s' →
      s'.os = s.os → MemMutRange s.mem s'.mem ctx.iw.stBid 120 136 → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s tlA107 := by
  have hrd160 : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid
      (Int64.ofInt ((0 : Int64).toInt + ((160 : Nat) : Int))) (.ptr codeCTy) = some (tlPc ctx) := by
    rw [← hsn]; exact hc.state_at (160, 8, .ptr codeCTy, fun sf => sf.snext) (by simp [ifFieldTable])
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hfl_lc := tl_fl_ptr ctx "lencode" 120 codeConstTy (by zlib_schema_field_tac)
  have hfl_dc := tl_fl_ptr ctx "distcode" 128 codeConstTy (by zlib_schema_field_tac)
  have hfl_nx := tl_fl_ptr ctx "next" 160 codeCTy (by zlib_schema_field_tac)
  unfold tlA107
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlu_st,
    vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_lc]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_dc]
  try dsimp only
  rw [vcExprR_cast_mk, vcExprR_paren_mk]
  refine tl_read_state_ptrf hc hfl_nx hrd160 (by simp) rfl ?_
  rw [vcCast_ptrTy_id _ _ (tlPc ctx) (Or.inr ⟨_, _, rfl⟩)]
  obtain ⟨stblk, hstb, _⟩ := hc.st_blk8328
  have h128 : Int64.ofInt ((0 : Int64).toInt + ((128 : Nat) : Int)) = Int64.ofNat 128 := rfl
  have h120 : Int64.ofInt ((0 : Int64).toInt + ((120 : Nat) : Int)) = Int64.ofNat 120 := rfl
  rw [h128, h120]
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  refine ⟨⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  rw [vcCast_ptrTy_id _ _ (tlPc ctx) (Or.inr ⟨_, _, rfl⟩)]
  obtain ⟨m1, hwr1, hrd1, hmut1⟩ := writeVal_st_scalar (m := m) hc.base.st_meta 128 (.ptr codeConstTy)
    (tlPc ctx) (by rw [sizeofTy_ptr]; decide) (by rw [tl_align_ptr]; exact ⟨1, rfl⟩) (by rw [tl_align_ptr]) rfl
    (Or.inr ⟨_, _, rfl⟩)
  rw [sizeofTy_ptr] at hmut1
  refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩
  rw [hwr1]
  try dsimp only
  have hsa1 : IfStateAt ctx m1 { sf with distcode := tlPc ctx } :=
    IfStateAt.write1 (off := 128) (sz := 8) hc.state_at hc.base.st_meta hmut1 hrd1
      (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
  have hc1 := hc.step_st_mut hmut1 hsa1
  obtain ⟨stblk1, hstb1, _⟩ := hc1.st_blk8328
  refine ⟨⟨stblk1, hstb1⟩, fun p hp => ?_, ?_⟩
  · simp only [List.mem_singleton] at hp; subst hp
    refine Or.inr (Or.inr ?_)
    rw [sizeofTy_ptr]
    show (Int64.ofNat 120).toInt + ((8 : Nat) : Int) ≤ (Int64.ofNat 128).toInt
    rw [show (Int64.ofNat 120).toInt = 120 from rfl, show (Int64.ofNat 128).toInt = 128 from rfl]
    decide
  rw [vcCast_ptrTy_id _ _ (tlPc ctx) (Or.inr ⟨_, _, rfl⟩)]
  obtain ⟨m2, hwr2, hrd2, hmut2⟩ := writeVal_st_scalar (m := m1) hc1.base.st_meta 120 (.ptr codeConstTy)
    (tlPc ctx) (by rw [sizeofTy_ptr]; decide) (by rw [tl_align_ptr]; exact ⟨1, rfl⟩) (by rw [tl_align_ptr]) rfl
    (Or.inr ⟨_, _, rfl⟩)
  rw [sizeofTy_ptr] at hmut2
  refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩
  rw [hwr2]
  try dsimp only
  have hsa2 : IfStateAt ctx m2 { sf with distcode := tlPc ctx, lencode := tlPc ctx } :=
    IfStateAt.write1 (off := 120) (sz := 8) hsa1 hc1.base.st_meta hmut2 hrd2
      (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
  have hc2 := hc1.step_st_mut hmut2 hsa2
  exact hk _ hc2 rfl ((hmut1.widen (by omega) (by omega)).trans (hmut2.widen (by omega) (by omega)))

end Zlib.Proof.InflateMain.Tbl

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

/-- **Open** (hand-off, spec-level only, no VC left): the `inflate_table(CODES, ...)` call's pre
and the reading of its frozen post.  Depends on gap G40 (see the report / `InflateMainTblLenlens`
header): `InflateTablePost` does not bound its own `root0` (only `BitVec.ofNat 32 root0` is tied to
memory), so `root' ≤ 7` / `used ≤ 128` (needed by the mode-16198 clause) do not follow. -/
def TlCodesCallFacts (ctx : IfCtx) : Prop :=
  ∀ rv sf sv s, IfCore ctx rv sf sv s → sf.snext = tlPc ctx → sf.lenbits = 7 →
    (∀ i < 19, ∃ v : BitVec 16,
      Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat (168 + 2 * i)) (.int .u16) =
        some (.int .u16 v) ∧ v.toNat ≤ 7) →
    InflateTablePre ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (tlCodesArgs ctx) ∧
    ∀ rv' m' os', FrozenInflateTablePost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os
        (tlCodesArgs ctx) rv' m' os' →
      ∃ (r : BitVec 32) (L : Nat) (nx : Val), rv' = .int .i32 r ∧ os' = s.os ∧
        IfCore ctx rv { sf with snext := nx, lenbits := BitVec.ofNat 32 L } sv
          ⟨s.regs, s.stack, m', os'⟩ ∧
        (∃ m3, MemMutRange s.mem m3 ctx.iw.stBid 136 8312 ∧ ROExt m3 m' ∧
          m'.blocks ctx.iw.stBid = m3.blocks ctx.iw.stBid) ∧
        L ≤ 7 ∧ (∃ ni : Nat, ni ≤ 1732 ∧ nx = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * ni))) ∧
        (r = 0 → ∃ count, CodeTableValid ctx.prog.tags m' (.ptr ctx.iw.stBid 1384) L count false ∧
          count ≤ 128)

theorem tl_lens_pres {ctx : IfCtx} {m m' : Mem} {lo hi : Nat}
    (hstb : ∃ blk, m.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size)
    (hmut : MemMutRange m m' ctx.iw.stBid lo hi) (hhi : hi ≤ 168)
    (hl : ∀ i < 19, ∃ v : BitVec 16,
      Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat (168 + 2 * i)) (.int .u16) =
        some (.int .u16 v) ∧ v.toNat ≤ 7) :
    ∀ i < 19, ∃ v : BitVec 16,
      Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat (168 + 2 * i)) (.int .u16) =
        some (.int .u16 v) ∧ v.toNat ≤ 7 := fun i hi => by
  obtain ⟨v, hv, hvb⟩ := hl i hi
  refine ⟨v, ?_, hvb⟩
  rw [tl_st_readVal_disj' hstb hmut _ _ (by rw [sizeofTy_int]; change _ + 2 ≤ 8328; omega)
    (Or.inr (by omega))]
  exact hv

/-- `TlCodesPreVC` from the contract entry and the spec-level call facts. -/
theorem tl_codesPre_of {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    (hcon : IfHasContract contracts ctx.osIn Zlib.Inftrees.inftreesTU_fn_inflate_table
      (InflateTablePre ctx.prog ctx.gEnv ctx.m0 ctx.os0) (FrozenInflateTablePost ctx.prog ctx.gEnv ctx.m0 ctx.os0))
    (hF : TlCodesCallFacts ctx) :
    TlCodesPreVC ctx strict contracts := by
  intro rv sf sv s k hc hl hk
  rw [tl_segA_eq]
  have hstb0 := hc.st_blk8328
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtListGen_cons_mk]
  refine tl_vc_a106 hc (fun s1 hc1 hos1 hmut1 => ?_)
  rcases s1 with ⟨r1, st1, m1, os1⟩
  have hr1 := hc1.regs_eq
  have hs1 := hc1.stack_eq
  simp only at hr1 hs1 hos1
  subst hr1 hs1 hos1
  dsimp only
  rw [vcStmtListGen_cons_mk]
  refine tl_vc_a107 hc1 rfl (fun s2 hc2 hos2 hmut2 => ?_)
  rcases s2 with ⟨r2, st2, m2, os2⟩
  have hr2 := hc2.regs_eq
  have hs2 := hc2.stack_eq
  simp only at hr2 hs2 hos2
  subst hr2 hs2 hos2
  dsimp only
  rw [vcStmtListGen_cons_mk]
  refine tl_vc_a108 hc2 (fun s3 hc3 hos3 hmut3 => ?_)
  rcases s3 with ⟨r3, st3, m3, os3⟩
  have hr3 := hc3.regs_eq
  have hs3 := hc3.stack_eq
  simp only at hr3 hs3 hos3
  subst hr3 hs3 hos3
  dsimp only
  rw [vcStmtListGen_singleton_mk]
  have hl3 := tl_lens_pres hc2.st_blk8328 hmut3 (by omega)
    (tl_lens_pres hc1.st_blk8328 hmut2 (by omega) (tl_lens_pres hstb0 hmut1 (by omega) hl))
  obtain ⟨hpre, hpost⟩ := hF _ _ _ _ hc3 rfl rfl hl3
  refine tl_vc_codes_call hcon hc3 hpre (fun rv' m' os' hpo => ?_)
  obtain ⟨r, L, nx, hrv, hos', hc4, ⟨m4, hm34, hro4, hst4⟩, hL, hnx, hsucc⟩ := hpost rv' m' os' hpo
  subst hos'
  refine ⟨r, hrv, hk r L nx _ (hc4.with_regs _ (Or.inl ⟨_, rfl⟩) hc4.len_ty hc4.from_ty hc4.copy_ty
      hc4.bits_le hc4.hold_lt hc4.in_eq hc4.left_le hc4.out_le hc4.in_buf hc4.out_buf) rfl
    ⟨m4, ((hmut1.widen (by omega) (by omega)).trans ((hmut2.widen (by omega) (by omega)).trans
      (hmut3.widen (by omega) (by omega)))).trans (hm34.widen (by omega) (Nat.le_refl _)), hro4, hst4⟩
    hL hnx hsucc⟩

end Zlib.Proof.InflateMain.Tbl
