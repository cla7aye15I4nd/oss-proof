import Zlib.Proof.Inflate.Main.Tbl.Lens1

/-!
# `Zlib.Proof.InflateMainTblLens2` — generic `inflate_table` call for LENS / DISTS

* `tlTblArgs`, `tl_vc_table_call`: `ret = inflate_table(E, e2, e3, &(state->next), &(state->bf),
  state->work);` through the contract (port of `InfbackModesTable11.vc_table_call_gen`);
* `tl_table_pre`: the `InflateTablePre` instance (port of `InfbackModesTable9.ib_table_pre`);
* `tl_lens_plus_nlen_expr`: `state->lens + state->nlen`.
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (infStatePtrTy)

set_option maxRecDepth 200000

def tlTblArgs (ctx : IfCtx) (tc lo c bo : Nat) : List Val :=
  [.int .u32 (BitVec.ofNat 32 tc), .ptr ctx.iw.stBid (Int64.ofNat lo), .int .u32 (BitVec.ofNat 32 c),
   .ptr ctx.iw.stBid (Int64.ofNat 160), .ptr ctx.iw.stBid (Int64.ofNat bo),
   .ptr ctx.iw.stBid (Int64.ofNat 808)]

theorem tl_vc_table_call {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {en : String} {ev : Nat} {e2 e3 : CExpr} {bf : String} {lo bo c : Nat}
    (hcon : IfHasContract contracts ctx.osIn Zlib.Inftrees.inftreesTU_fn_inflate_table
      (InflateTablePre ctx.prog ctx.gEnv ctx.m0 ctx.os0) (FrozenInflateTablePost ctx.prog ctx.gEnv ctx.m0 ctx.os0))
    (hc : IfCore ctx rv sf sv s)
    (hen_r : (mkIfRegs ctx rv).lookup en = none) (hen_s : ctx.stkEnv.lookup en = none)
    (hen_b : ctx.baseEnv.lookup en = none) (hen : Sem.enumConst? ctx.prog.tags en = some (ev : Int))
    (hev : ev < 2 ^ 31) (hc32 : c < 2 ^ 32)
    (he2 : ∀ (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop) mv,
      "state" ∉ mv → K (.ptr ctx.iw.stBid (Int64.ofNat lo)) (CTy.int .u16).ptr s mv [] →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv [] e2 K)
    (he3 : ∀ (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop) mv,
      "state" ∉ mv → K (.int .u32 (BitVec.ofNat 32 c)) (.int .u32) s mv [] →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv [] e3 K)
    (hfl_bf : fieldLayout? ctx.prog.tags (.structTy "inflate_state") bf = some (bo, .int .u32))
    (hbo : Int64.ofInt ((0 : Int64).toInt + (bo : Nat)) = Int64.ofNat bo)
    (hpre : InflateTablePre ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (tlTblArgs ctx ev lo c bo))
    (hk : ∀ rv' m' os', FrozenInflateTablePost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os
        (tlTblArgs ctx ev lo c bo) rv' m' os' →
      ∃ r : BitVec 32, rv' = .int .i32 r ∧
        k.normal ⟨mkIfRegs ctx { rv with ret := .int .i32 r }, ctx.stkEnv, m', os'⟩) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.var "ret") (.call (.var "inflate_table")
        [.var en, e2, e3, .addrOf (.paren (.arrow (.var "state") "next")),
         .addrOf (.paren (.arrow (.var "state") bf)), .arrow (.var "state") "work"]))) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hos0 : os = ctx.osIn := hc.frame.os_eq
  subst hos0
  have hlu_ret : (mkIfRegs ctx rv).lookup "ret" = some (rv.ret, .int .i32) := rfl
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hlu_ret, vcDiscardAssignVarCont_some,
    vcExprR_call_mk]
  have hproto : ctx.prog.fnProtos "inflate_table" =
      some (fnDefSig Zlib.Inftrees.inftreesTU_fn_inflate_table) := ctx.h.prog_fnProtos_inflate_table
  refine if_var_fnProto rfl rfl (by decide) (by decide) (by decide) hproto ?_
  obtain ⟨cc, hc_lu, hc_sym, hc_ret, hc_ptys, hc_var, hc_pre, hc_post⟩ := hcon
  try dsimp only [fnDefSig, CTy.unqual]
  have hc_lu' : contracts "inflate_table" = some cc := hc_lu
  rw [hc_lu']
  refine ⟨hc_sym, hc_ret.symm, by rw [hc_ptys], hc_var.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hen_r, vcVarCont_none]
  try dsimp only
  rw [hen_s]
  try dsimp only
  rw [hen_b]
  try dsimp only
  rw [hen]
  try dsimp only
  rw [vcCallArgs_cons_mk]
  refine he2 _ _ (by simp) ?_
  rw [vcCallArgs_cons_mk]
  refine he3 _ _ (by simp) ?_
  rw [vcCallArgs_cons_mk, vcExprR_addrOf_mk, vcExprL_paren_mk, vcExprL_arrow_mk, vcExprR_var_mk,
    hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  have hfl_next : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "next" =
      some (160, .ptr codeCTy) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "next" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_next]
  try dsimp only
  rw [vcCallArgs_cons_mk, vcExprR_addrOf_mk, vcExprL_paren_mk, vcExprL_arrow_mk, vcExprR_var_mk,
    hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_bf]
  try dsimp only
  rw [vcCallArgs_cons_mk]
  refine tl_read_state_arr hc (tl_fl_arr ctx "work" 808 576 (.int .u16) 288 2 (by zlib_schema_field_tac))
    (by simp) ?_
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  have hpt' : cc.paramTys = [CTy.typedef "codetype" (.int .u32), (CTy.int .u16).ptr, .int .u32,
      codeCTy.ptr.ptr, (CTy.int .u32).ptr, (CTy.int .u16).ptr] := hc_ptys
  have hvar' : cc.variadic = false := hc_var
  rw [hpt', hvar']
  have e160 : Int64.ofInt ((0 : Int64).toInt + (160 : Nat)) = Int64.ofNat 160 := rfl
  have e808 : Int64.ofInt ((0 : Int64).toInt + (808 : Nat)) = Int64.ofNat 808 := rfl
  rw [e160, hbo, e808]
  erw [Zlib.Proof.Infback.ib_coerce_table_u32 (c0 := ev) (c1 := c) hev hc32]
  try dsimp only
  refine ⟨hc_pre m _ hpre, fun rv' m' os' hpo => ?_⟩
  rw [hc_post] at hpo
  obtain ⟨r, hrv, hkn⟩ := hk rv' m' os' hpo
  subst hrv
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_ret, vcDiscardAssignStepCont_some]
  simp only [Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.ofIntCast, CTy.unqual, CTy.isVoid,
    CTy.intKind?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum, ValScalarTyped]
  refine ⟨by trivial, ⟨_, rfl⟩, fun bv hbv => ?_⟩
  subst bv
  have hr : BitVec.ofInt 32 r.toInt = r := BitVec.ofInt_toInt
  erw [hr]
  exact hkn

theorem tl_u16_slice_readable {m : Mem} {b : BlockId} {stblk : Block} {tags : TypeEnv} {lo c : Nat}
    (hb : m.blocks b = some stblk) (hsz : 8328 ≤ stblk.size) (hlo : lo + 2 * c ≤ 8328)
    (hreads : ∀ i < c, ∃ v : BitVec 16,
      Sem.readVal tags m b (Int64.ofNat (lo + 2 * i)) (.int .u16) = some (.int .u16 v)) :
    Readable m (.ptr b (Int64.ofNat lo)) (2 * c) := by
  have hlim := stblk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hlo' : (Int64.ofNat lo).toInt = (lo : Int) := int64_ofNat_toInt (by omega)
  have hlon : (Int64.ofNat lo).toInt.toNat = lo := by rw [hlo', Int.toNat_natCast]
  refine ⟨b, Int64.ofNat lo, stblk, rfl, hb,
    inBounds_iff.mpr ⟨by rw [hlo']; omega, by rw [hlon]; omega⟩, fun j hj => ?_⟩
  let i := j / 2
  have hi : i < c := by omega
  obtain ⟨v, hrv⟩ := hreads i hi
  have hoff : (Int64.ofNat (lo + 2 * i)).toInt = ((lo + 2 * i : Nat) : Int) :=
    int64_ofNat_toInt (by omega)
  have hnat : (Int64.ofNat (lo + 2 * i)).toInt.toNat = lo + 2 * i := by rw [hoff, Int.toNat_natCast]
  have hin : Mem.inBounds stblk (Int64.ofNat (lo + 2 * i)) 2 = true :=
    inBounds_iff.mpr ⟨by omega, by rw [hnat]; omega⟩
  have hrb := readBytes_of_bounds hb hin
  rw [hnat] at hrb
  change m.readBytes b (Int64.ofNat (lo + 2 * i)) 2 =
    some [stblk.bytes (lo + 2 * i + 0), stblk.bytes (lo + 2 * i + 1)] at hrb
  rw [Nat.add_zero] at hrb
  obtain ⟨bs, hrb', v', hdec, _⟩ := Zlib.Proof.Infback.ib_readVal_u16_inv hb hrv
  rw [hrb] at hrb'; cases hrb'
  obtain ⟨⟨u0, h0⟩, ⟨u1, h1⟩⟩ := Zlib.Proof.Infback.ib_decodeInt_u16_bytes hdec
  rw [hlon]
  rcases (by omega : j = 2 * i ∨ j = 2 * i + 1) with hj' | hj'
  · refine ⟨u0, ?_⟩; rw [hj', ← h0]
  · refine ⟨u1, ?_⟩; rw [hj', ← h1, Nat.add_assoc]

theorem tl_table_pre {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} (hc : IfCore ctx rv sf sv s)
    (tc lo c bo root0 toff cap : Nat) (htc : tc ≤ 2)
    (hcodes : (tc = 0 → 1 ≤ c ∧ c ≤ 19) ∧ (tc = 1 → 1 ≤ c ∧ c ≤ 286) ∧ (tc = 2 → 1 ≤ c ∧ c ≤ 32))
    (hroot : (tc = 0 → 4 ≤ root0) ∧ (tc = 1 → 8 ≤ root0) ∧ (tc = 2 → 5 ≤ root0))
    (hr1 : 1 ≤ root0) (hr15 : root0 ≤ 15)
    (hlo : 168 ≤ lo) (hlo2 : lo + 2 * c ≤ 808) (hloe : lo % 2 = 0) (hbo : bo = 136 ∨ bo = 140)
    (hreads : ∀ i < c, ∃ v : BitVec 16,
      Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat (lo + 2 * i)) (.int .u16) =
        some (.int .u16 v) ∧ v.toNat ≤ (if tc = 0 then 7 else 15))
    (hrdT : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 160) huffCodeCTy.ptr =
      some (.ptr ctx.iw.stBid (Int64.ofNat toff)))
    (hrdB : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat bo) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 root0)))
    (htoff : 1384 ≤ toff) (htoffe : toff % 2 = 0) (hcap : inflateTableMinCap tc ≤ cap)
    (htcap : toff + 4 * cap ≤ 8312) :
    InflateTablePre ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (tlTblArgs ctx tc lo c bo) := by
  obtain ⟨stblk, hstb, _, hperm, hsz, _, hba⟩ := hc.base.st_meta
  have htcn : (BitVec.ofNat 32 tc).toNat = tc := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcn : (BitVec.ofNat 32 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hti : ∀ x, x ≤ 8328 → (Int64.ofNat x).toInt = (x : Int) := fun x hx => int64_ofNat_toInt (by omega)
  have hal2 := fun o (h : o % 2 = 0) (hb : o < 8328) =>
    Zlib.Proof.Infback.ib_st_aligned (blk := stblk) o 2 hba (by decide) ⟨4, rfl⟩ h (by omega)
  have hbo1 : 136 ≤ bo ∧ bo + 4 ≤ 160 ∧ bo % 4 = 0 := by omega
  refine ⟨hc.frame.libOk, BitVec.ofNat 32 tc, _, BitVec.ofNat 32 c, _, _, _, ctx.iw.stBid,
    ctx.iw.stBid, ctx.iw.stBid, ctx.iw.stBid, ctx.iw.stBid, Int64.ofNat lo, Int64.ofNat 160,
    Int64.ofNat bo, Int64.ofNat toff, Int64.ofNat 808, stblk, stblk, cap, root0, rfl,
    by rw [htcn]; exact htc, ?_⟩
  simp only [htcn, hcn]
  refine ⟨hcodes.1, hcodes.2.1, hcodes.2.2, hroot.1, hroot.2.1, hroot.2.2,
    trivial, tl_u16_slice_readable hstb hsz (by omega) (fun i hi => (hreads i hi).imp fun _ h => h.1),
    ⟨stblk, hstb, hal2 lo hloe (by omega)⟩, ?_,
    trivial, ⟨_, _, stblk, rfl, hstb, hperm,
      Zlib.Proof.Infback.ib_st_inBounds 160 _ hsz (by rw [sizeofTy_ptr]; decide),
      Zlib.Proof.Infback.ib_st_aligned 160 _ hba (by unfold alignofTy alignofAux; decide)
        ⟨1, by unfold alignofTy alignofAux; rfl⟩ (by unfold alignofTy alignofAux; rfl) (by decide)⟩,
    hrdT, hstb, hperm, hcap, Zlib.Proof.Infback.ib_st_inBounds toff _ hsz (by omega),
    hal2 toff htoffe (by omega),
    trivial, ⟨_, _, stblk, rfl, hstb, hperm,
      Zlib.Proof.Infback.ib_st_inBounds bo _ hsz (by rw [sizeofTy_int]; change _ + 4 ≤ _; omega),
      Zlib.Proof.Infback.ib_st_aligned bo _ hba (by rw [alignofTy_int]; decide) ⟨2, by rw [alignofTy_int]; rfl⟩
        (by rw [alignofTy_int]; change bo % 4 = 0; omega) (by omega)⟩,
    hrdB, hr1, hr15, trivial,
    ⟨_, _, stblk, rfl, hstb, hperm, Zlib.Proof.Infback.ib_st_inBounds 808 _ hsz (by decide)⟩, hstb,
    hal2 808 rfl (by decide), ?_⟩
  · intro i hi
    obtain ⟨v, hv, hvb⟩ := hreads i hi
    refine ⟨v, ?_, hvb⟩
    have he : Int64.ofInt ((Int64.ofNat lo).toInt + 2 * (i : Int)) = Int64.ofNat (lo + 2 * i) := by
      rw [hti lo (by omega), show (lo : Int) + 2 * (i : Int) = ((lo + 2 * i : Nat) : Int) by omega]
      exact Zlib.Proof.Infback.ib_i64_ofInt_nat _ (by omega)
    rw [he]; exact hv
  · simp only [DisjointByteRanges]
    rw [hti 160 (by decide), hti bo (by omega), hti toff (by omega), hti 808 (by decide), hti lo (by omega)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- `state->lens + state->nlen` -/
theorem tl_lens_plus_nlen_expr {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {mv : List String}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IfCore ctx rv sf sv s) (hmv : "state" ∉ mv) (hn : sf.nlen.toNat ≤ 320)
    (hK : K (.ptr ctx.iw.stBid (Int64.ofNat (168 + 2 * sf.nlen.toNat))) (CTy.int .u16).ptr s mv []) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv []
      (.binary .add (.arrow (.var "state") "lens") (.arrow (.var "state") "nlen")) K := by
  obtain ⟨stblk, hstb, _, _, hsz, _, _⟩ := hc.base.st_meta
  have r12 : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((148 : Nat) : Int)))
      (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sf.nlen.toNat)) := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hc.state_at (148, 4, .int .u32, fun sf => .int .u32 sf.nlen) (by simp [ifFieldTable])
  have hb10 : sf.nlen.toNat < 2 ^ 32 := by omega
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcExprR_binary_mk]
  refine tl_read_state_arr hc (tl_fl_arr ctx "lens" 168 640 (.int .u16) 320 2 (by zlib_schema_field_tac))
    hmv ?_
  refine if_read_state_u32 hc (if_fl_u32 ctx "nlen" 148 (by zlib_schema_field_tac)) r12 hmv rfl ?_
  dsimp only [CTy.decay]
  erw [vcBinary_ptr_add_int]
  have e168 : Int64.ofInt ((0 : Int64).toInt + (168 : Nat)) = Int64.ofNat 168 := rfl
  rw [e168]
  erw [Zlib.Proof.Infback.ib_applyBinary_ptr_add_u16 hstb (by decide)
    (by change 168 + 2 * sf.nlen.toNat ≤ _; omega) hb10]
  try dsimp only
  have he : Int64.ofInt ((Int64.ofNat 168).toInt + (sf.nlen.toNat : Int) * 2) =
      Int64.ofNat (168 + 2 * sf.nlen.toNat) := by
    rw [show (Int64.ofNat 168).toInt = 168 from rfl,
      show (168 : Int) + (sf.nlen.toNat : Int) * 2 = ((168 + 2 * sf.nlen.toNat : Nat) : Int) by omega]
    exact Zlib.Proof.Infback.ib_i64_ofInt_nat _ (by omega)
  rw [he]
  exact hK

end Zlib.Proof.InflateMain.Tbl
