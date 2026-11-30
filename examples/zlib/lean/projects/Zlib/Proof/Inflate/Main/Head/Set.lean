import Zlib.Proof.Inflate.Main.Head.Zlib
import Zlib.Proof.Inflate.Main.Head.Done
import Zlib.Proof.Deflate.WinReadHelpers

/-!
# `Zlib.Proof.InflateMainHeadSet` — HEAD items 10..14 (`HeadSetVC`) and the `adler32` / `crc32`
call machinery for `inflate()` header modes.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy)

set_option maxRecDepth 200000

/-- A contract-env entry for `sym` agreeing with `sp` (what `contractsFor_lookup` yields: same
signature and post, pre implied by `sp.pre` under the strict-mode read budget). -/
def HdCallC (contracts : ContractEnv) (st : Bool) (sym : String) (sp : CallContract) : Prop :=
  ∃ c, contracts sym = some c ∧ c.sym = sp.sym ∧ c.retTy = sp.retTy ∧ c.paramTys = sp.paramTys ∧
    c.variadic = sp.variadic ∧
    (∀ m os args, (st = true → os.readBudget.isSome = true) → sp.pre m os args → c.pre m os args) ∧
    c.post = sp.post

/-- The call-contract entries the header modes need (G29: matches `IfCtx.contracts strict`). -/
structure IfHdrContracts (ctx : IfCtx) (contracts : ContractEnv) where
  st : Bool
  bud : st = true → ctx.osIn.readBudget.isSome = true
  adler : HdCallC contracts st "adler32" (adler32_vcTermSpec (ext := zlibExt ctx.userExt) ctx.h.base).toCallContract
  crc : HdCallC contracts st "crc32" (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).toCallContract

theorem vcExprR_var_fnProto_if {ctx : IfCtx} {contracts : ContractEnv}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x : String} {rt : CTy} {ptys : List CTy} {va : Bool}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hreg : s.regs.lookup x = none) (hstk : s.stack.lookup x = none)
    (hng : x ∉ allGlobalVarNames) (hne : x ∉ allEnumConstNames) (hno : x ≠ "order")
    (hproto : ctx.prog.fnProtos x = some (rt, ptys, va))
    (hk : K (.fnPtr x) (.fnPtr rt ptys va) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh (.var x) K := by
  unfold vcExprR
  rw [hreg, hstk, baseEnv_lookup_none' ctx x hno (ctx.h.base.gEnv_lookup_none x hng),
    ctx.h.prog_tags_eq, enumConst_none_of_not_mem hne, hproto]
  exact hk

/-- Frame of the header-mode scalar stores: existing blocks other than the state and stream
cells are unchanged, and `strm->msg` is unchanged. -/
def SetFr (ctx : IfCtx) (s0 s : SymState) : Prop :=
  (∀ b, (s0.mem.blocks b).isSome = true → b ≠ ctx.iw.stBid → b ≠ ctx.sb → b ∉ ctx.stkBlks →
    s.mem.blocks b = s0.mem.blocks b) ∧
  readField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "msg" =
    readField? ctx.prog.tags s0.mem ctx.strm "z_stream_s" "msg" ∧
  (IfTotals ctx s0.mem → IfTotals ctx s.mem)

theorem SetFr.refl (ctx : IfCtx) (s : SymState) : SetFr ctx s s := ⟨fun _ _ _ _ _ => rfl, rfl, id⟩

theorem SetFr.trans {ctx : IfCtx} {s1 s2 s3 : SymState} (h1 : SetFr ctx s1 s2)
    (h2 : SetFr ctx s2 s3) : SetFr ctx s1 s3 :=
  ⟨fun b hs h1' h2' h3' => by
    have e := h1.1 b hs h1' h2' h3'
    rw [h2.1 b (by rw [e]; exact hs) h1' h2' h3', e], h2.2.1.trans h1.2.1, fun h => h2.2.2 (h1.2.2 h)⟩

/-- A frame step that only touches the state block. -/
theorem SetFr.of_st {ctx : IfCtx} {s s' : SymState}
    (h : ∀ b, b ≠ ctx.iw.stBid → s'.mem.blocks b = s.mem.blocks b) : SetFr ctx s s' :=
  ⟨fun b _ hne _ _ => h b hne, readField?_congr_block _ (h _ ctx.sb_ne_st), fun ht => hd_tot_ne_st ht h⟩

theorem IfMsgOk.of_fr {ctx : IfCtx} {s s' : SymState} {os : OSState} (h : IfMsgOk ctx s.mem)
    (hfr0 : IfFrame ctx s.mem os) (hf : SetFr ctx s s') :
    IfMsgOk ctx s'.mem := by
  intro msg0 h0
  obtain ⟨msg', hrd, hor⟩ := h msg0 h0
  refine ⟨msg', hf.2.1.trans hrd, ?_⟩
  rcases hor with h1 | ⟨b, blk, h1, h2, h3, h4, h5⟩
  · exact Or.inl h1
  · refine Or.inr ⟨b, blk, h1, h2, ?_, h4, h5⟩
    have hne_st : b ≠ ctx.iw.stBid := by
      intro he; subst he; obtain ⟨_, hstb0, _⟩ := ctx.hinv0.1; rw [h2] at hstb0; cases hstb0
    have hne_sb : b ≠ ctx.sb := by
      intro he; subst he
      rcases ctx.htc0 with ⟨_, _, sblk, hinj, hsb0, _⟩
      cases hinj; rw [h2] at hsb0; cases hsb0
    have hne_stk : b ∉ ctx.stkBlks := by
      intro hm
      obtain ⟨sblk, hsblk, hk⟩ := hfr0.stk_kind b hm
      rw [h3] at hsblk; cases hsblk; rw [h4] at hk; cases hk
    rw [hf.1 b (by rw [h3]; rfl) hne_st hne_sb hne_stk]; exact h3

theorem IfHeadOk.of_fr {ctx : IfCtx} {s s' : SymState} (h : IfHeadOk ctx s.mem) (hf : SetFr ctx s s') :
    IfHeadOk ctx s'.mem :=
  h.congr (fun b hb hs => hf.1 b hs (ctx.headBlk_ne_st hb) (ctx.headBlk_ne_sb hb)
    (ctx.not_stk_of_mIn (by rw [((ctx.hheadBlks b hb).1).choose_spec.1]; rfl))) (hf.2.2 h.2)

def ifAdlerInitE : CExpr :=
  .assign .eq (.arrow (.var "strm") "adler") (.assign .eq (.arrow (.var "state") "check")
    (.call (.var "adler32") [.lit 0 .i64 .L, .lit 0, .lit 0]))

theorem vc_adler_init {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hctr : IfHdrContracts ctx contracts) (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s' (bv : BitVec 64), IfCore ctx rv { sf with check := bv } sv s' → SetFr ctx s s' →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr ifAdlerInitE) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hlu_strm : (mkIfRegs ctx rv).lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy) := rfl
  have hfl_ad : fieldLayout? ctx.prog.tags (.structTy "z_stream_s") "adler" =
      some (96, .typedef "uLong" (.int .u64)) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "z_stream_s") rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "adler" = some _)
  have hfl_ad' : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "adler" =
      some (96, .typedef "uLong" (.int .u64)) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "adler" = some _)
  have hfl_ck : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "check" =
      some (40, .int .u64) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "check" = some _)
  have hlu_ad : (mkIfRegs ctx rv).lookup "adler32" = none := rfl
  have hstk_ad : ctx.stkEnv.lookup "adler32" = none := rfl
  have hbe_ad : ctx.baseEnv.lookup "adler32" = none :=
    baseEnv_lookup_none' ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ adler32_not_global)
  have hen_ad : Sem.enumConst? ctx.prog.tags "adler32" = none := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_none_of_not_mem adler32_not_enum
  have hpr_ad := Zlib.Proof.prog_fnProtos_adler32 ctx.h.base
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard ifAdlerInitE
  obtain ⟨cX, hluX, hsX, hrX, hpX, hvX, hpreX, hpostX⟩ := hctr.adler
  have hos0X : os = ctx.osIn := hc.frame.os_eq
  simp only [vcExprL_arrow_mk, vcExprR_var_mk, hlu_strm, hlu_st, vcVarCont_some,
    vcExprR_assign_arrow_mk, vcExprR_call_mk, infStatePtrTy, strmParamTy, CTy.decay, CTy.unqual,
    hfl_ad', hfl_ck, isAggTy, Bool.false_eq_true, ↓reduceIte, hlu_ad, vcVarCont_none,
    hstk_ad, hbe_ad, hen_ad, hpr_ad, hluX]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, rfl, List.not_mem_nil, Val.noConfusion,
    (by rw [hsX]; rfl), (by rw [hrX]; rfl), (by rw [hpX]; rfl), (by rw [hvX]; rfl), ?_⟩
  unfold vcCallArgs; rw [vcExprR_lit_mk]
  unfold vcCallArgs; rw [vcExprR_lit_mk]
  unfold vcCallArgs; rw [vcExprR_lit_mk]
  unfold vcCallArgs
  dsimp only [List.nil_append, List.cons_append, CTy.decay, symState_mem_mk, symState_os_mk]
  have hp_a : (adler32_vcTermSpec (ext := zlibExt ctx.userExt) ctx.h.base).paramTys =
      [.typedef "uLong" (.int .u64), .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
       .typedef "uInt" (.int .u32)] := rfl
  have hv_a : (adler32_vcTermSpec (ext := zlibExt ctx.userExt) ctx.h.base).variadic = false := rfl
  have hco : Sem.coerceCallArgs m (adler32_vcTermSpec (ext := zlibExt ctx.userExt) ctx.h.base).paramTys
      (adler32_vcTermSpec (ext := zlibExt ctx.userExt) ctx.h.base).variadic
      [(Sem.ofIntCast .i64 0, .int .i64), (Sem.ofIntCast .i32 0, .int .i32),
       (Sem.ofIntCast .i32 0, .int .i32)] = some [.int .u64 0, .null, .int .u32 0] := by
    rw [hp_a, hv_a]
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed]
  rw [hpX, hvX, hco]; dsimp only
  refine ⟨hpreX _ _ _ (fun hs => by rw [hos0X]; exact hctr.bud hs) ⟨0, .null, 0, rfl, Or.inl rfl, fun h1 => absurd h1 (by decide), fun _ => Or.inl rfl⟩, ?_⟩
  intro rv_ad m7 os7 hpoX
  rw [hpostX] at hpoX
  obtain ⟨rfl, hro7, bv_ad, rfl⟩ := hpoX
  have hc7 := hc.step_roExt hro7
  unfold vcAssignPlaceFinish
  obtain ⟨stblk, hstb, _⟩ := hc7.base.st_meta
  refine ⟨⟨stblk, hstb⟩, fun _ h => absurd h List.not_mem_nil, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine cast (Zlib.Proof.Infback.vcCast_u64_id (m := m7) bv_ad).symm ?_
  refine ⟨⟨_, rfl⟩, ?_⟩
  have h40 : Int64.ofInt ((0 : Int64).toInt + ((40 : Nat) : Int)) = Int64.ofNat 40 := rfl
  rw [h40]
  have hsz8 : sizeofTy ctx.prog.tags (.int .u64) = 8 := sizeofTy_int _ _
  have hal8 : alignofTy ctx.prog.tags (.int .u64) = 8 := alignofTy_int _ _
  obtain ⟨m8, hwr, hrd8, hmut8⟩ := writeVal_st_scalar (m := m7) hc7.base.st_meta 40 (.int .u64)
    (.int .u64 bv_ad) (by rw [hsz8]; decide) (by rw [hal8]; exact Nat.dvd_refl 8) (by rw [hal8]) rfl ⟨_, rfl⟩
  rw [hsz8] at hmut8
  change Sem.writeVal m7 ctx.iw.stBid (Int64.ofNat 40) (.int .u64) (.int .u64 bv_ad) = some m8 at hwr
  rw [hwr]
  try dsimp only
  have hsa8 : IfStateAt ctx m8 { sf with check := bv_ad } :=
    IfStateAt.write1 (sf' := { sf with check := bv_ad }) (off := 40) (sz := 8)
      hc7.state_at hc7.base.st_meta hmut8 hrd8
      (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
  have hc8 := hc7.step_st_mut hmut8 hsa8
  obtain ⟨sblk, hsb, hsp, h0, hsize, hal1⟩ := hc8.strm_bounds
  refine ⟨⟨sblk, hsb⟩, fun p hp => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact Or.inl (fun h => ctx.sb_ne_st h.symm)
  try dsimp only [Sem.assignOpToBin?]
  unfold vcCast
  rw [vcPureCast_uLong_self bv_ad]
  dsimp only
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, ?_⟩
  have hszl := sblk.sizeLt
  rw [ptrDiffLimit_val] at hszl
  have ho : (Int64.ofInt (ctx.soff.toInt + ((96 : Nat) : Int))).toInt = ctx.soff.toInt + 96 :=
    int64_ofInt_toInt (by omega) (by omega)
  have hszU : sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have halU : alignofTy ctx.prog.tags (.typedef "uLong" (.int .u64)) = 8 := by
    rw [← alignofTy_unqual]; exact alignofTy_int _ _
  have hin : Mem.inBounds sblk (Int64.ofInt (ctx.soff.toInt + ((96 : Nat) : Int)))
      (sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64))) = true := by
    rw [inBounds_iff, ho, hszU]; omega
  have halg : Mem.isAligned sblk (Int64.ofInt (ctx.soff.toInt + ((96 : Nat) : Int)))
      (alignofTy ctx.prog.tags (.typedef "uLong" (.int .u64))) = true := by
    rw [halU]
    unfold Mem.isAligned at hal1 ⊢
    rw [ho]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal1 ⊢
    omega
  obtain ⟨m9, hwr9, hrd9, hmut9⟩ :=
    Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
      (off := Int64.ofInt (ctx.soff.toInt + ((96 : Nat) : Int))) (ty := .typedef "uLong" (.int .u64))
      (v := .int .u64 bv_ad) hsb hsp hin halg rfl (by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩)
  have htn : (Int64.ofInt (ctx.soff.toInt + ((96 : Nat) : Int))).toInt.toNat =
      ctx.soff.toInt.toNat + 96 := by rw [ho]; omega
  rw [htn, hszU] at hmut9
  have hc9 := hc8.step_sb_mut hmut9 (by omega) (by omega) (Or.inr (by omega))
  rw [hwr9]
  refine hk _ bv_ad hc9 ⟨fun b hs hne_st hne_sb _ => ?_, ?_, ?_⟩
  · dsimp only
    rw [hmut9.2.1 b hne_sb, hmut8.2.1 b hne_st]
    rcases Option.isSome_iff_exists.mp hs with ⟨_, hb⟩
    exact hro7.2.1 b (mem_lt_nextBlock hb)
  · dsimp only
    have hsb8 : m8.blocks ctx.sb = m7.blocks ctx.sb := hmut8.2.1 _ ctx.sb_ne_st
    have hsb7 : m7.blocks ctx.sb = m.blocks ctx.sb := by
      obtain ⟨sb0, hsb0, _⟩ := hc.strm_bounds
      rw [hro7.2.1 _ (mem_lt_nextBlock hsb0)]
    obtain ⟨sb8, hsb8', _, h08, hsz8', _⟩ := hc8.strm_bounds
    rw [ctx.strm_field_pres (fld := "msg") (fd := ⟨"msg", 48, .ptr (.const_ (.int .i8)), 8, 8⟩)
      hsb8' h08 hsz8' hmut9 (by rw [sizeofTy_ptr]; decide) (by rw [sizeofTy_ptr]; dsimp only; omega)]
    show readField? ctx.prog.tags m8 (.ptr ctx.sb ctx.soff) _ _ = readField? ctx.prog.tags m (.ptr ctx.sb ctx.soff) _ _
    rw [readField?_congr_block _ hsb8, readField?_congr_block _ hsb7]
  · intro ht
    obtain ⟨sb0, hsb0, _⟩ := hc.strm_bounds
    obtain ⟨sb8, hsb8', _, h08, hsz8', _⟩ := hc8.strm_bounds
    have had : ∃ a, readNatField? ctx.prog.tags m9 ctx.strm "z_stream_s" "adler" = some a := by
      unfold readNatField?
      rw [readField?_strm_eq (fd := ⟨"adler", 96, .typedef "uLong" (.int .u64), 8, 8⟩)]
      erw [hrd9]
      exact ⟨_, rfl⟩
    exact ((ht.of_roExt hro7 (by rw [hsb0]; rfl)).of_sb_eq (hmut8.2.1 _ ctx.sb_ne_st)).of_adler hmut9
      (by omega) (by omega) ⟨sb8, hsb8', h08, hsz8'⟩ had

/-- `state->fld = e;` for a pure `e` whose values satisfy `P`; each value `v` casts to
`cvf v` and the flat table becomes `sff v`. -/
theorem hd_vc_st_set_e {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {fld : String} {e : CExpr} {foff sz al : Nat} {fty rty : CTy} {P : Val → CTy → Prop}
    {cvf : Val → Val} {sff : Val → IfFields}
    (hc : IfCore ctx rv sf sv s)
    (hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (foff, fty))
    (hagg : isAggTy fty = false)
    (he : ∀ K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop,
      (∀ v t, P v t → K v t s [] []) →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] e K)
    (hcast : ∀ v t, P v t → ∀ (m : Mem) (K : Val → CTy → Prop), vcCast m fty v K = K (cvf v) fty)
    (hvt : ∀ v t, P v t → ValScalarTyped fty (cvf v)) (hnc : fty.isConst = false)
    (hsz : sizeofTy ctx.prog.tags fty = sz) (hal : alignofTy ctx.prog.tags fty = al)
    (hal8 : al ∣ 8) (hoff_al : foff % al = 0) (hfit : foff + sz ≤ 8328)
    (hsame : ∀ v t, P v t → ∀ e ∈ ifFieldTable, (e.1 + e.2.1 ≤ foff ∨ foff + sz ≤ e.1) →
      e.2.2.2 (sff v) = e.2.2.2 sf)
    (hrty : ∀ mm : Mem, Sem.readVal ctx.prog.tags mm ctx.iw.stBid (Int64.ofNat foff) fty =
      Sem.readVal ctx.prog.tags mm ctx.iw.stBid (Int64.ofNat foff) rty)
    (hnew : ∀ v t, P v t → ∀ e ∈ ifFieldTable, ¬ (e.1 + e.2.1 ≤ foff ∨ foff + sz ≤ e.1) →
      e.1 = foff ∧ e.2.2.1 = rty ∧ e.2.2.2 (sff v) = cvf v)
    (hk : ∀ v t s', P v t → IfCore ctx rv (sff v) sv s' → SetFr ctx s s' → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") fld) e)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  simp only [hagg, Bool.false_eq_true, ↓reduceIte]
  refine he _ (fun v t hP => ?_)
  have hmeta := hc.base.st_meta
  obtain ⟨stblk, hstb, _⟩ := id hmeta
  have h0 : Int64.ofInt ((0 : Int64).toInt + (foff : Int)) = Int64.ofNat foff := by
    have : (0 : Int64).toInt = 0 := rfl
    rw [this, Int.zero_add]; rfl
  rw [h0]
  obtain ⟨m2, hwr, hrd, hmut⟩ := writeVal_st_scalar (m := m) hmeta foff fty (cvf v)
    (by rw [hsz]; exact hfit) (by rw [hal]; exact hal8) (by rw [hal]; exact hoff_al) hnc (hvt v t hP)
  rw [hsz] at hmut
  have hrd' : Sem.readVal ctx.prog.tags m2 ctx.iw.stBid (Int64.ofNat foff) rty = some (cvf v) := by
    rw [← hrty]; exact hrd
  have hsa := IfStateAt.write1 (sf' := sff v) (off := foff) (sz := sz)
    hc.state_at hmeta hmut hrd' (hsame v t hP) (hnew v t hP)
  have hc2 := hc.step_st_mut hmut hsa
  unfold vcAssignPlaceFinish
  refine ⟨⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  try dsimp only [Sem.assignOpToBin?]
  rw [hcast v t hP]
  refine ⟨hvt v t hP, ?_⟩
  rw [hwr]
  try dsimp only
  exact hk v t _ hP hc2 (SetFr.of_st (fun b hb => hmut.2.1 b hb))

theorem vcBinary_bitAnd_u64_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (a : BitVec IntKind.u64.bits) (b : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .bitAnd (.int .u64 a) (.int .u64) (.int .i32 b) (.int .i32) K =
      (True ∧ K (.int .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u64 a) &&&
        BitVec.ofInt IntKind.u64.bits (valIntNum .i32 b))) (.int .u64)) := rfl

def hzS2 (sf1 : IfFields) (L : Nat) : IfFields := { sf1 with dmax := BitVec.ofNat 32 (2 ^ L) }
def hzS3 (sf1 : IfFields) (L : Nat) : IfFields :=
  { hzS2 sf1 L with flags := BitVec.ofInt IntKind.i32.bits 0 }
def hzS4 (sf1 : IfFields) (L : Nat) (bv : BitVec 64) : IfFields := { hzS3 sf1 L with check := bv }

def hdModeOf (v : Val) : BitVec 32 :=
  match v with
  | .int _ bv => BitVec.ofNat 32 bv.toNat
  | _ => 0

/-- Items 10..14 of HEAD. -/
theorem headSetVC_holds {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    (hctr : IfHdrContracts ctx contracts) : HeadSetVC ctx strict contracts := by
  intro rv sf sv s k L hc hlen hL8 hL15 hwbL hmsg hho hk
  have hlu_len : (mkIfRegs ctx rv).lookup "len" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits L), .int .u32) := by
    show some (rv.len, CTy.int IntKind.u32) = _; rw [hlen]; rfl
  have hLn : (BitVec.ofNat IntKind.u32.bits L).toNat = L :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (show L < 2 ^ 32 by omega))
  have h4 : sizeofTy ctx.prog.tags (.int .u32) = 4 := sizeofTy_int _ _
  have a4 : alignofTy ctx.prog.tags (.int .u32) = 4 := alignofTy_int _ _
  have h4i : sizeofTy ctx.prog.tags (.int .i32) = 4 := sizeofTy_int _ _
  have a4i : alignofTy ctx.prog.tags (.int .i32) = 4 := alignofTy_int _ _
  have hfl_wb : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "wbits" = some (68, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "wbits" = some _)
  have hfl_dm : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "dmax" = some (32, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "dmax" = some _)
  have hfl_fl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "flags" = some (28, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "flags" = some _)
  have hfl_md : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "mode" =
      some (8, .typedef "inflate_mode" (.int .u32)) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "mode" = some _)
  -- item 10: `if (state->wbits == 0) state->wbits = len;`
  refine if_seq1 (fun s1 => ∃ sf1, IfCore ctx rv sf1 sv s1 ∧ SetFr ctx s s1 ∧
      sf1 = { sf with wbits := sf1.wbits } ∧
      ((sf.wbits ≠ 0 ∧ sf1.wbits = sf.wbits) ∨ (sf.wbits = 0 ∧ sf1.wbits.toNat = L)))
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · rcases s with ⟨regs, stk, m, os⟩
    have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
    subst hregs0
    show vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) _ _
      (.ifStmt (.binary .eq (.arrow (.var "state") "wbits") (.lit 0))
        (.expr (.assign .eq (.arrow (.var "state") "wbits") (.var "len"))) none)
    rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk]
    have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
    rw [hlu_st, vcVarCont_some]
    refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
    dsimp only [CTy.decay, CTy.unqual]
    rw [hfl_wb]
    unfold vcReadHeapPlace
    dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
    have h68 : Int64.ofInt ((0 : Int64).toInt + (68 : Nat)) = Int64.ofNat 68 := rfl
    obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
    rw [h68, hc.state_at.rd_wbits]
    refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
    dsimp only
    rw [vcExprR_lit_mk]
    dsimp only [CTy.decay, Sem.ofIntCast]
    erw [Zlib.Proof.Infback.vcBinary_eq_u32_i32 sf.wbits (BitVec.ofInt IntKind.i32.bits 0)]
    refine ⟨trivial, ?_⟩
    unfold vcBranch vcTruthy
    dsimp only
    have hz : ((BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 0).toInt).toNat : Int) = 0 := rfl
    rw [hz]
    refine ⟨fun hne => ?_, fun heq => ?_⟩
    · have hw0 : sf.wbits = 0 := by
        split at hne
        · rename_i hcm
          apply BitVec.eq_of_toNat_eq
          have h2 : (sf.wbits.toNat : Int) = 0 := (cmpOrd_eq_true_iff.mp hcm).trans rfl
          show sf.wbits.toNat = 0
          omega
        · exact absurd rfl hne
      refine hd_vc_st_set_e (P := fun v t => v = .int .u32 (BitVec.ofNat IntKind.u32.bits L) ∧ t = .int .u32)
        (cvf := fun v => v) (sff := fun _ => { sf with wbits := BitVec.ofNat 32 L }) (rty := .int .u32)
        hc hfl_wb rfl
        (fun K hK => by rw [vcExprR_var_mk, hlu_len, vcVarCont_some]
                        exact ⟨rfl, List.not_mem_nil, Val.noConfusion, hK _ _ ⟨rfl, rfl⟩⟩)
        (fun v t hP m K => by obtain ⟨rfl, rfl⟩ := hP; exact Zlib.Proof.Infback.vcCast_u32_id _)
        (fun v t hP => by obtain ⟨rfl, rfl⟩ := hP; exact ⟨_, rfl⟩) rfl h4 a4 ⟨2, rfl⟩ rfl (by decide)
        (fun _ _ _ e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
        (fun _ => rfl)
        (fun _ _ _ e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | (obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›; exact ⟨rfl, rfl, rfl⟩) | exact absurd (by decide) hnd)
        (fun v t s' hP hc' hfr => ⟨_, hc', hfr, rfl, Or.inr ⟨hw0, by show (BitVec.ofNat 32 L).toNat = L; exact hLn⟩⟩)
    · have hw0 : sf.wbits ≠ 0 := by
        split at heq
        · exact absurd (by decide) heq
        · rename_i hcm; intro h0; apply hcm; exact cmpOrd_eq_true_iff.mpr (by rw [h0]; rfl)
      exact ⟨sf, hc, SetFr.refl _ _, rfl, Or.inl ⟨hw0, rfl⟩⟩
  rintro s1 ⟨sf1, hc1, hfr1, hsf1, hwb1⟩
  -- item 11: `state->dmax = 1U << len;`
  refine if_seq1 (fun s2 => IfCore ctx rv (hzS2 sf1 L) sv s2 ∧ SetFr ctx s s2)
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · refine hd_vc_st_set_e (P := fun v t => v = .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ L)) ∧ t = .int .u32)
      (cvf := fun v => v) (sff := fun _ => hzS2 sf1 L) (rty := .int .u32)
      hc1 hfl_dm rfl ?_
      (fun v t hP m K => by obtain ⟨rfl, rfl⟩ := hP; exact Zlib.Proof.Infback.vcCast_u32_id _)
      (fun v t hP => by obtain ⟨rfl, rfl⟩ := hP; exact ⟨_, rfl⟩) rfl h4 a4 ⟨2, rfl⟩ rfl (by decide)
      (fun _ _ _ e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun _ => rfl)
      (fun _ _ _ e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | (obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›; exact ⟨rfl, rfl, rfl⟩) | exact absurd (by decide) hnd)
      (fun v t s' hP hc' hfr => ⟨hc', hfr1.trans hfr⟩)
    intro K hK
    rcases s1 with ⟨regs1, stk1, m1, os1⟩
    have hr1 : regs1 = mkIfRegs ctx rv := hc1.regs_eq
    subst hr1
    rw [vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_var_mk, hlu_len, vcVarCont_some]
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
    dsimp only [Sem.ofIntCast, CTy.decay]
    rw [Zlib.Proof.Infback.vcBinary_shl_u32]
    have hvn : valIntNum .u32 (BitVec.ofNat IntKind.u32.bits L) = (L : Int) := by
      show ((BitVec.ofNat IntKind.u32.bits L).toNat : Int) = L; rw [hLn]
    rw [hvn]
    refine ⟨⟨by omega, by omega⟩, hK _ _ ⟨?_, rfl⟩⟩
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Int.toNat_natCast]
    show (BitVec.ofInt 32 1).toNat <<< L % 2 ^ 32 = (BitVec.ofNat 32 (2 ^ L)).toNat
    have h1 : (BitVec.ofInt 32 1).toNat = 1 := rfl
    rw [h1, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.one_mul]
  rintro s2 ⟨hc2, hfr2⟩
  -- item 12: `state->flags = 0;`
  refine if_seq1 (fun s3 => IfCore ctx rv (hzS3 sf1 L) sv s3 ∧ SetFr ctx s s3)
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · refine hd_vc_st_set_e (P := fun v t => v = .int .i32 (BitVec.ofInt IntKind.i32.bits 0) ∧ t = .int .i32)
      (cvf := fun v => v) (sff := fun _ => hzS3 sf1 L) (rty := .int .i32)
      hc2 hfl_fl rfl
      (fun K hK => by rcases s2; rw [vcExprR_lit_mk]; exact hK _ _ ⟨rfl, rfl⟩)
      (fun v t hP m K => by obtain ⟨rfl, rfl⟩ := hP; exact vcCast_i32_id _ _ _)
      (fun v t hP => by obtain ⟨rfl, rfl⟩ := hP; exact ⟨_, rfl⟩) rfl h4i a4i ⟨2, rfl⟩ rfl (by decide)
      (fun _ _ _ e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun _ => rfl)
      (fun _ _ _ e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | (obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›; exact ⟨rfl, rfl, rfl⟩) | exact absurd (by decide) hnd)
      (fun v t s' hP hc' hfr => ⟨hc', hfr2.trans hfr⟩)
  rintro s3 ⟨hc3, hfr3⟩
  -- item 13: `strm->adler = state->check = adler32(0L, Z_NULL, 0);`
  refine if_seq1 (fun s4 => ∃ bv : BitVec 64, IfCore ctx rv (hzS4 sf1 L bv) sv s4 ∧ SetFr ctx s s4)
    (fun _ => rfl) (fun _ => rfl) (vc_adler_init hctr hc3 (fun s' bv hc' hfr => ⟨bv, hc', hfr3.trans hfr⟩)) ?_
  rintro s4 ⟨bv4, hc4, hfr4⟩
  -- item 14: `state->mode = hold & 0x200 ? DICTID : TYPE;`
  rcases s4 with ⟨regs4, stk4, m4, os4⟩
  change vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _ [_]
  rw [vcStmtListGen_singleton_mk]
  refine hd_vc_st_set_e (P := fun v t => (v = .int .i32 (BitVec.ofInt IntKind.i32.bits 16189) ∨
      v = .int .i32 (BitVec.ofInt IntKind.i32.bits 16191)) ∧ t = .int .i32)
    (cvf := fun v => .int .u32 (hdModeOf v))
    (sff := fun v => { hzS4 sf1 L bv4 with mode := hdModeOf v }) (rty := .int .u32) (sz := 4) (al := 4)
    hc4 hfl_md rfl ?_
    (fun v t hP m K => by obtain ⟨rfl | rfl, rfl⟩ := hP <;> rfl)
    (fun v t hP => ⟨_, rfl⟩) rfl
    (by rw [← sizeofTy_unqual]; exact sizeofTy_int _ _) (by rw [← alignofTy_unqual]; exact alignofTy_int _ _)
    ⟨2, rfl⟩ rfl (by decide)
    (fun _ _ _ e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
    (fun mm => by simp [Sem.readVal, CTy.unqual])
    (fun _ _ _ e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
    (fun v t s' hP hc' hfr => ?_)
  · intro K hK
    have hr4 : regs4 = mkIfRegs ctx rv := hc4.regs_eq
    have hs4 : stk4 = ctx.stkEnv := hc4.stack_eq
    subst hr4 hs4
    have hlu_h : (mkIfRegs ctx rv).lookup "hold" =
        some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := rfl
    have hen1 : Sem.enumConst? ctx.prog.tags "DICTID" = some 16189 := by
      rw [ctx.h.prog_tags_eq]; exact enumConst_DICTID
    have hen2 : Sem.enumConst? ctx.prog.tags "TYPE" = some 16191 := by
      rw [ctx.h.prog_tags_eq]; exact enumConst_TYPE
    have hbe1 : ctx.baseEnv.lookup "DICTID" = none :=
      baseEnv_lookup_none' ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide))
    have hbe2 : ctx.baseEnv.lookup "TYPE" = none :=
      baseEnv_lookup_none' ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide))
    rw [vcExprR_cond_mk, vcExprR_binary_mk, vcExprR_var_mk, hlu_h, vcVarCont_some]
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    dsimp only [Sem.ofIntCast, CTy.decay]
    rw [vcBinary_bitAnd_u64_i32]
    refine ⟨trivial, ?_⟩
    unfold vcBranch vcTruthy
    dsimp only
    have hl1 : (mkIfRegs ctx rv).lookup "DICTID" = none := rfl
    have hl2 : (mkIfRegs ctx rv).lookup "TYPE" = none := rfl
    have hs1 : ctx.stkEnv.lookup "DICTID" = none := rfl
    have hs2 : ctx.stkEnv.lookup "TYPE" = none := rfl
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · rw [vcExprR_var_mk, hl1, vcVarCont_none]
      simp only [hs1, hbe1, hen1]
      exact hK _ _ ⟨Or.inl rfl, rfl⟩
    · rw [vcExprR_var_mk, hl2, vcVarCont_none]
      simp only [hs2, hbe2, hen2]
      exact hK _ _ ⟨Or.inr rfl, rfl⟩
  · have hfr5 := hfr4.trans hfr
    refine hk s' _ hc' (hmsg.of_fr hc.frame hfr5) (hho.of_fr hfr5) (HdOutFr.of_oth hc hfr5.1 hfr5.2.1) ⟨?_, ?_, ?_⟩
    · rw [hsf1]; try rfl
    · obtain ⟨rfl | rfl, rfl⟩ := hP
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · show (sf.wbits ≠ 0 ∧ sf1.wbits = sf.wbits) ∨ (sf.wbits = 0 ∧ sf1.wbits.toNat = L)
      exact hwb1

end Zlib.Proof.InflateMain
