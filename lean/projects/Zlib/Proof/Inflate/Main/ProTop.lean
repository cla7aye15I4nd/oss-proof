import Zlib.Proof.Inflate.Main.ProMain
import Zlib.Proof.Inflate.Main.ProChk
import Zlib.Proof.Inflate.Main.CtxMk
import Zlib.Proof.Inflate.Main.SpecTop

/-!
# `Zlib.Proof.InflateMainProTop` — `IfAfterDeclsW`: statements `[15..]` of `inflate()`

Statement `[15]` (the entry check, `vc_if_chk_null` / `vc_if_chk_ptr` against the
`inflateStateCheck` spec; both error returns satisfy the post by `ifp_post_null` /
`ifp_post_unchanged`), then the context `ifCtxOfPre` and `if_pro_mainW`.
-/

namespace Zlib.Proof.InflateMain

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (ModeW IbStkBlk contractsFor contractsFor_lookup)

theorem ifa_rf_strm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {sb : BlockId} {soff : Int64} {fld : String}
    {fd : FieldDesc} (hf : zStreamSchema.field? fld = some fd := by zlib_schema_field_tac) :
    readField? prog.tags m (.ptr sb soff) "z_stream_s" fld =
      Sem.readVal prog.tags m sb (Int64.ofInt (soff.toInt + fd.off)) fd.ty := by
  have hok := zStreamLayoutOK_of_init h
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? prog.tags (.structTy "z_stream_s") fld = some (fd.off, fd.ty) := by
    rw [← hname]; exact hok.fieldLayoutSome fd hmem
  unfold readField?
  simp only [hfl, bind, Option.bind]

/-- The exit memory of a post-declaration state is unchanged from the entry memory. -/
theorem ifa_exit_unchanged {tags : TypeEnv} {R : RegEnv} {mm : Mem} {os : OSState} {s : SymState}
    {hb lb bb : BlockId} (hd : IfDeclPost tags R mm os s hb lb bb) {m' : Mem}
    (hU : MemBlocksUnchanged s.mem m') (R' : RegEnv) :
    MemBlocksUnchanged mm (⟨R', s.stack, m', os⟩ : SymState).exitFn := by
  obtain ⟨_, hstk, _, hnb, hhl, hlb, hnext, hoth, c1, c2, c3⟩ := hd
  unfold SymState.exitFn
  dsimp only
  rw [hstk]
  show MemBlocksUnchanged mm (m'.freeStack [bb, lb, hb])
  have hlbn : mm.nextBlock ≤ lb := Nat.le_trans hnb (Nat.le_of_lt hhl)
  have hbb : mm.nextBlock ≤ bb := Nat.le_trans hlbn (Nat.le_of_lt hlb)
  refine ⟨by rw [freeStack_nextBlock]; exact Nat.le_trans hbb (Nat.le_trans (Nat.le_succ bb) (by have := hU.1; rw [hnext] at this; exact this)),
    fun b => ?_⟩
  have hfr : ∀ x, mm.nextBlock ≤ x → mm.blocks x = none := fun x hx => mm.fresh x hx
  have key : ∀ ty, b ∈ ([bb, lb, hb] : List BlockId) → mm.nextBlock ≤ b → IbStkBlk tags s.mem b ty →
      (m'.freeStack [bb, lb, hb]).blocks b = mm.blocks b := by
    intro ty hin hle c
    obtain ⟨blk, hblk, hk, _⟩ := c
    rw [hfr b hle]
    exact freeStack_blocks_mem_stack m' _ hin ((hU.2 b).trans hblk) hk
  by_cases e1 : b = hb
  · subst e1; exact key _ (by simp) hnb c1
  by_cases e2 : b = lb
  · subst e2; exact key _ (by simp) hlbn c2
  by_cases e3 : b = bb
  · subst e3; exact key _ (by simp) hbb c3
  have hnin : b ∉ ([bb, lb, hb] : List BlockId) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (e | e | e)
    · exact e3 e
    · exact e2 e
    · exact e1 e
  rw [freeStack_blocks_not_mem m' _ hnin, hU.2 b, hoth b e1 e2 e3]

/-- Blocks of the entry memory are unchanged by the declarations; the three cells were fresh. -/
theorem ifa_decl_facts {tags : TypeEnv} {R : RegEnv} {mm : Mem} {os : OSState} {s : SymState}
    {hb lb bb : BlockId} (hd : IfDeclPost tags R mm os s hb lb bb) :
    (∀ b, b ∉ ([bb, lb, hb] : List BlockId) → s.mem.blocks b = mm.blocks b) ∧
    (∀ b ∈ ([bb, lb, hb] : List BlockId), mm.blocks b = none) ∧
    (∀ b, (mm.blocks b).isSome = true → s.mem.blocks b = mm.blocks b) ∧
    mm.blocks hb = none ∧ mm.blocks lb = none ∧ mm.blocks bb = none ∧
    hb ≠ lb ∧ hb ≠ bb ∧ lb ≠ bb ∧ mm.nextBlock ≤ hb ∧ mm.nextBlock ≤ lb ∧ mm.nextBlock ≤ bb ∧
    mm.nextBlock ≤ s.mem.nextBlock := by
  obtain ⟨_, _, _, hnb, hhl, hlb, hnext, hoth, _⟩ := hd
  have hlbn : mm.nextBlock ≤ lb := Nat.le_trans hnb (Nat.le_of_lt hhl)
  have hbb : mm.nextBlock ≤ bb := Nat.le_trans hlbn (Nat.le_of_lt hlb)
  have f1 := mm.fresh hb hnb
  have f2 := mm.fresh lb hlbn
  have f3 := mm.fresh bb hbb
  have hnot : ∀ b, b ∉ ([bb, lb, hb] : List BlockId) → s.mem.blocks b = mm.blocks b := by
    intro b hb'
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb'
    exact hoth b hb'.2.2 hb'.2.1 hb'.1
  refine ⟨hnot, ?_, fun b hs => hnot b ?_, f1, f2, f3, Nat.ne_of_lt hhl,
    Nat.ne_of_lt (Nat.lt_trans hhl hlb), Nat.ne_of_lt hlb, hnb, hlbn, hbb, ?_⟩
  · intro b hb'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl | rfl
    · exact f3
    · exact f2
    · exact f1
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl)
    · rw [f3] at hs; cases hs
    · rw [f2] at hs; cases hs
    · rw [f1] at hs; cases hs
  · rw [hnext]; exact Nat.le_trans hbb (Nat.le_succ bb)

/-- `IfEntryMemOK` right after the entry check. -/
theorem ifa_memOK (ctx : IfCtx) {R : RegEnv} {os : OSState} {s : SymState} {m2 : Mem}
    (hd : IfDeclPost ctx.prog.tags R ctx.mIn os s ctx.hereBid ctx.lastBid ctx.hbufBid)
    (hU : MemBlocksUnchanged s.mem m2) :
    IfEntryMemOK ctx m2 ∧ m2.blocks ctx.iw.stBid = ctx.mIn.blocks ctx.iw.stBid := by
  obtain ⟨hnot, hfr, hsame, _, _, _, _, _, _, g1, g2, g3, hnbD⟩ := ifa_decl_facts hd
  obtain ⟨_, _, _, _, _, _, _, _, c1, c2, c3⟩ := hd
  have hst : (ctx.mIn.blocks ctx.iw.stBid).isSome = true := by
    obtain ⟨stblk0, hstb0, _⟩ := ctx.hinv0.1; rw [hstb0]; rfl
  have hnot2 : ∀ b, b ∉ ctx.stkBlks → m2.blocks b = ctx.mIn.blocks b := fun b hb =>
    (hU.2 b).trans (hnot b hb)
  have tr : ∀ b ty, IbStkBlk ctx.prog.tags s.mem b ty → IbStkBlk ctx.prog.tags m2 b ty := by
    intro b ty c
    obtain ⟨blk, hblk, r⟩ := c
    exact ⟨blk, (hU.2 b).trans hblk, r⟩
  refine ⟨⟨fun b _ hb => hnot2 b hb, Or.inl ((hU.2 _).trans (hsame _ hst)),
    ⟨tr _ _ c1, tr _ _ c2, tr _ _ c3⟩, fun b hn hs => ?_, ?_, Nat.le_trans hnbD hU.1,
    libGlobalsOk_of_regSlotExt _ hfr hnot2 ctx.hlib0⟩, (hU.2 _).trans (hsame _ hst)⟩
  · by_cases hb : b ∈ ctx.stkBlks
    · exact hb
    · rw [hnot2 b hb, hn] at hs; cases hs
  · intro b hb
    simp only [IfCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact g3
    · exact g2
    · exact g1

/-- `IfAfterDeclsW` from the callee specs and the loop gaps. -/
theorem if_afterDecls {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (isc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) inflateTU_fn_inflateStateCheck
      (InflateStateCheckPre prog gEnv m0 os0) (InflateStateCheckPost prog gEnv m0 os0))
    (upd : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) inflateTU_fn_updatewindow
      (UpdatewindowPre prog gEnv m0 os0) (FrozenUpdatewindowPost prog gEnv m0 os0))
    (fixed : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inftrees.inftreesTU_fn_inflate_fixed
      (InflateFixedPre prog gEnv m0 os0) (FrozenInflateFixedPost prog gEnv m0 os0))
    (table : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inftrees.inftreesTU_fn_inflate_table
      (InflateTablePre prog gEnv m0 os0) (FrozenInflateTablePost prog gEnv m0 os0))
    (fast : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inffast.inffastTU_fn_inflate_fast
      (InflateFastPre prog gEnv m0 os0) (FrozenInflateFastPost prog gEnv m0 os0))
    (hgaps : ∀ (ctx : IfCtx) (strict : Bool), (strict = true → ctx.osIn.readBudget.isSome = true) →
      IfLoopGaps ctx strict) :
    IfAfterDeclsW prog gEnv m0 os0 (zlibExt userExt) := by
  intro m os strmPtr flush hpre strict W hm hbud Q cur env blks k s' hb lb bb cur1 env1 blks1 m1' hk hd hr
  obtain ⟨hlib, sp, fl, hargs, hcase⟩ := hpre
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨rfl, hfl⟩ := hargs
  cases hfl
  obtain ⟨hnot, hfr, hsame, f1, f2, f3, n12, n13, n23, _, _, _, _⟩ := ifa_decl_facts hd
  have hlibD : LibGlobalsOk prog gEnv m0 os0 s'.mem os := libGlobalsOk_of_regSlotExt _ hfr hnot hlib
  have hd' := hd
  rcases s' with ⟨R, stk, mD, osD⟩
  obtain ⟨hregs, hstk, hos, _⟩ := hd'
  dsimp only at hregs hstk hos hlibD hsame
  subst hregs hstk
  subst osD
  -- the `inflateStateCheck` contract
  let chk : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt) :=
    SafeSpecEnv.insert (zlibLibcSafeSpecEnv h.base userExt) isc.spec.toSafeSpec
  have hsym : isc.spec.toSafeSpec.sym = "inflateStateCheck" := by
    change isc.spec.sym = _; rw [isc.sym_eq]; rfl
  have hlu : chk "inflateStateCheck" = some isc.spec.toSafeSpec := by
    show SafeSpecEnv.insert _ _ _ = _
    rw [← hsym]; exact SafeSpecEnv.insert_self _ _
  obtain ⟨c, hc_lu, hc_sym, hc_ret, hc_ptys, hc_var, hc_pre, hc_post⟩ :=
    contractsFor_lookup (strict := strict) hlu
  have hc_sym' : c.sym = "inflateStateCheck" := hc_sym.trans hsym
  have hc_ret' : c.retTy = inflateTU_fn_inflateStateCheck.retTy := hc_ret.trans isc.retTy_eq
  have hc_ptys' : c.paramTys = inflateTU_fn_inflateStateCheck.params.map (·.ty) :=
    hc_ptys.trans isc.paramTys_eq
  have hc_var' : c.variadic = false := hc_var.trans isc.variadic_eq
  have hc_pre' : ∀ args, InflateStateCheckPre prog gEnv m0 os0 mD os args → c.pre mD os args := by
    intro args hp
    refine hc_pre mD os args hbud ?_
    change isc.spec.pre mD os args
    rw [isc.pre_eq]; exact hp
  have hc_post' : ∀ args rv m' os', c.post mD os args rv m' os' →
      InflateStateCheckPost prog gEnv m0 os0 mD os args rv m' os' := by
    intro args rv m' os' hp
    rw [hc_post] at hp
    change isc.spec.post mD os args rv m' os' at hp
    rw [isc.post_eq] at hp; exact hp
  have hbaseLu : ((prog.fnStatics "inflate") ++ prog.globalEnv).lookup "inflateStateCheck" = none := by
    obtain ⟨b_ord, _, hst, _⟩ := h.inflate_statics_prop
    rw [hst, h.globalEnv_eq, List.singleton_append, lookup_cons_ne _ (by decide)]
    exact h.base.gEnv_lookup_none _ (by decide)
  rw [show inflateFnStmts.drop 15 = ifChkAnn.erase :: inflateFnStmts.drop 16 from rfl]
  rcases hcase with rfl | ⟨sb, soff, iw, nextIn, nextOut, availIn, availOut, rfl, htc, hinv, hti, hto,
    hsbno, hfresh, hsbm0, hsberr, hnin, hain, hnout, haout, hinb, houtb, hio, hout0, hheadAll, hheadLast⟩
  · -- `strm == Z_NULL`
    refine Zlib.Proof.Infback.wpMode_cons_nogoto hm chk _ _ (fun _ => False) hk hr
      (vc_if_chk_null h rfl rfl rfl hbaseLu hc_lu hc_sym' hc_ret' hc_ptys' hc_var'
        (hc_pre' _ ⟨hlibD, .null, rfl, Or.inl rfl⟩) (hc_post' _)
        (fun m' hU => ifp_post_null hlib (ifa_exit_unchanged hd hU _))) (fun _ _ _ _ _ _ hf => hf.elim)
  -- `strm` is a pointer
  have hsbS : (m.blocks sb).isSome = true := by
    rcases htc with ⟨_, _, sblk0, hinj, hsb0, _⟩; cases hinj; rw [hsb0]; rfl
  have hsbD : mD.blocks sb = m.blocks sb := hsame sb hsbS
  have Fs : ∀ fld, readField? prog.tags mD (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hsbD
  have hinvD : InflateStateInv prog.tags gEnv mD (.ptr sb soff) iw := by
    refine InflateStateInv.congr_blocks rfl (fun b hb' => ?_) ⟨Fs _, Fs _, Fs _, Fs _⟩
      (fun b blk hb' _ _ => hsame b (by rw [hb']; rfl)) hinv
    obtain ⟨blk, hblk, _⟩ := hinv.owned_heap b hb'
    exact hsame b (by rw [hblk]; rfl)
  have r_ai := ifa_rf_strm h (m := m) (sb := sb) (soff := soff) (fld := "avail_in")
  have hlt_in : availIn < 2 ^ 32 := ifh_nat_lt (k := .u32) r_ai rfl rfl hain
  have hai : readField? prog.tags mD (.ptr sb soff) "z_stream_s" "avail_in" =
      some (.int .u32 (BitVec.ofNat 32 availIn)) := by
    rw [Fs]; exact r_ai.trans (ifh_nat_rv (k := .u32) r_ai rfl rfl hain)
  have r_ni := ifa_rf_strm h (m := m) (sb := sb) (soff := soff) (fld := "next_in")
  have r_no := ifa_rf_strm h (m := m) (sb := sb) (soff := soff) (fld := "next_out")
  have hnin_shape : nextIn = .null ∨ ∃ b o, nextIn = .ptr b o :=
    readVal_ptr_shape' (r_ni.symm.trans hnin)
  have hnout_sh : nextOut = .null ∨ ∃ b o, nextOut = .ptr b o :=
    readVal_ptr_shape' (r_no.symm.trans hnout)
  refine Zlib.Proof.Infback.wpMode_cons_nogoto hm chk _ _
    (fun s => s.regs = ifDeclRegs ++ ifEntryRegs (.ptr sb soff) flush ∧
      s.stack = [("hbuf", bb, .array (.int .u8) (some 4)), ("last", lb, codeCTy), ("here", hb, codeCTy)] ∧
      s.os = os ∧ MemBlocksUnchanged mD s.mem ∧ nextOut ≠ .null ∧ (nextIn = .null → availIn = 0)) hk hr
    (vc_if_chk_ptr h rfl rfl rfl hbaseLu hc_lu hc_sym' hc_ret' hc_ptys' hc_var'
      (hc_pre' _ ⟨hlibD, _, rfl, Or.inr ⟨iw, hinvD⟩⟩) (hc_post' _)
      ((Fs _).trans hnout) ((Fs _).trans hnin) hai
      (fun m' hU => ifp_post_unchanged hlib hinv hti hto hnin hain hnout haout
        (ifa_exit_unchanged hd hU _) (Or.inr (by decide)))
      (fun m' hU hnn hz => ⟨rfl, rfl, rfl, hU, hnn, fun he => by
        have := hz he
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_in] at this; exact this⟩)) ?_
  rintro cur2 ⟨R2, stk2, m2, os2⟩ env2 blks2 m2' hr2 ⟨hR2, hS2, hO2, hU2, hnn, hz⟩
  dsimp only at hR2 hS2 hO2 hU2
  subst hR2 hS2
  subst os2
  obtain ⟨b_ord, _, hord_lu, _⟩ := h.inflate_statics_prop
  have hnout_shape : ∃ b o, nextOut = .ptr b o := by
    rcases hnout_sh with h0 | h1
    · exact absurd h0 hnn
    · exact h1
  let ctx : IfCtx := ifCtxOfPre h userExt m os sb soff iw flush nextIn nextOut availIn availOut
    hlib htc hinv hti hto hsbno hfresh hsbm0 hsberr hnin hain hnout haout hinb houtb hio (hout0 hnn)
    hheadAll hheadLast b_ord hord_lu isc upd fixed table fast hb lb bb ⟨f1, f2, f3⟩ ⟨n12, n13, n23⟩
    hnn hnin_shape (fun hpos he => by have := hz he; omega) hnout_shape
  have hbaseEq : (prog.fnStatics "inflate") ++ prog.globalEnv = ctx.baseEnv := by
    rw [hord_lu, h.globalEnv_eq]; rfl
  rw [hbaseEq] at hk hr2
  obtain ⟨hmem, hst⟩ := ifa_memOK ctx (s := ⟨_, _, mD, os⟩) hd hU2
  exact if_pro_mainW (ctx := ctx) hbud hm hk hr2 hmem hst (fun _ _ _ hp => hp) (hgaps ctx strict hbud)

end Zlib.Proof.InflateMain
