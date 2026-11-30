import Zlib.Proof.Trees.Flush.Block.BLPre

/-!
# `_tr_flush_block` stage (ii): the two `build_tree` calls and `max_blindex = build_bl_tree(s)`
(`Zlib.Proof.TreesFlushBlockBLCall`)

`tfb_proPosRest_of_tail`: `TfbProPosRestObl` from `TfbProPosTailObl` (the `opt_lenb` /
`static_lenb` assignments and the `min` choice), with the two `BuildTreePost`s and the
`BuildBlTreePost` as explicit facts.
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup

theorem tfb_ctr_blt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (trFlushBlockSpecEnv h userExt).toContracts "build_bl_tree" =
      some (TreesBlTree.buildBlTreeSpec h userExt).spec.toCallContract := by
  have e1 : (biWindupSpec h userExt).spec.sym = "bi_windup" := (biWindupSpec h userExt).sym_eq
  have e2 : (initBlockSpec h userExt).spec.sym = "init_block" := (initBlockSpec h userExt).sym_eq
  have e3 : (TreesSend.sendAllTreesSpec h userExt).spec.sym = "send_all_trees" :=
    (TreesSend.sendAllTreesSpec h userExt).sym_eq
  have e4 : (TreesCompress.compressBlockSpec h userExt).spec.sym = "compress_block" :=
    (TreesCompress.compressBlockSpec h userExt).sym_eq
  have e5 : (trStoredBlockRawSpec h userExt).spec.sym = "_tr_stored_block" := (trStoredBlockRawSpec h userExt).sym_eq
  have e6 : (TreesBlTree.buildBlTreeSpec h userExt).spec.sym = "build_bl_tree" :=
    (TreesBlTree.buildBlTreeSpec h userExt).sym_eq
  rw [SpecEnv.toContracts_apply]; dsimp only [trFlushBlockSpecEnv, Zlib.Proof.SpecEnv.insert, insertSpec]
  rw [e1, e2, e3, e4, e5, e6]
  simp

/-- Registers after `max_blindex = build_bl_tree(s)`. -/
def tfbRegsBl (st : BlockId) (bufPtr : Val) (storedLen : BV64) (last : BV32) (bv : BV32) : RegEnv :=
  ("max_blindex", .int .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 bv)), .int .i32) ::
  ("static_lenb", .undef, .typedef "ulg" (.int .u64)) ::
  ("opt_lenb", .undef, .typedef "ulg" (.int .u64)) ::
  tfbParamRegs st bufPtr storedLen last

theorem tfb_blt_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J : SymState → Prop)
    {ms : Mem} {os : OSState} {st : BlockId} {bufPtr : Val} {storedLen : BV64} {last : BV32}
    (hpre : TreesBlTree.BuildBlTreePre prog gEnv m0 os0 ms os [.ptr st 0])
    (hk : ∀ m4 (bv : BV32), TreesBlTree.BuildBlTreePost prog gEnv m0 os0 ms os [.ptr st 0] (.int .i32 bv) m4 os →
      J { regs := tfbRegsBl st bufPtr storedLen last bv, stack := [], mem := m4, os := os }) :
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void (kJ J)
      { regs := tfbRegs0 st bufPtr storedLen last, stack := [], mem := ms, os := os }
      (.expr (.assign .eq (.var "max_blindex") (.call (.var "build_bl_tree") [.var "s"]))) := by
  let fbl := TreesBlTree.buildBlTreeSpec h userExt
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [tfbRegs0, tfbParamRegs]
  simp only [RegEnv.lookup, beq_iff_eq, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_build_bl_tree ?_
  dsimp only [CTy.unqual]; rw [tfb_ctr_blt h userExt]; dsimp only [CallSpec.toCallContract]
  refine ⟨fbl.sym_eq.symm, fbl.retTy_eq.symm, by rw [fbl.paramTys_eq], fbl.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, CTy.decay]
  have hco : Sem.coerceCallArgs ms fbl.spec.paramTys fbl.spec.variadic
      [(.ptr st 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))] = some [.ptr st 0] := by
    rw [fbl.paramTys_eq, fbl.variadic_eq]
    exact coerceCallArgs_singleton_scalar (Or.inr ⟨st, 0, rfl⟩)
  rw [hco]; dsimp only; rw [fbl.pre_eq]
  refine ⟨hpre, ?_⟩
  intro rv m4 os4 hpost
  rw [fbl.post_eq] at hpost
  have hp' := hpost
  rcases hp' with ⟨hos4, _, _, _, _, _, _, _, _, _, _, _, hrv, _⟩
  subst hos4 hrv
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  simp only [RegEnv.lookup, beq_iff_eq, ↓reduceIte]
  rw [vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine TreesBuild.vcCast_int_pure (k2 := .i32) rfl ⟨⟨_, rfl⟩, fun _ hv => ?_⟩
  subst hv
  exact hk m4 _ hpost

theorem tfb_blkMut_libGlobalsOk_rw {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os : OSState}
    {bid : BlockId} {P : Nat → Prop} {s0 : Block}
    (hs0 : m.blocks bid = some s0) (hp : s0.perm = .rw)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (h : BlkMut m m' bid P) :
    LibGlobalsOk prog gEnv m0 os0 m' os := by
  refine LocalEffect.to_libGlobalsOk hlib (h.to_localEffect (os := os) hs0)
    (fun x hm0x hne => ⟨fun ht => touchesBlock_nil x ht, ?_, fun hf => False.elim hf⟩)
  intro heq; subst x
  rcases Option.isSome_iff_exists.mp hm0x with ⟨blk0, hblk0⟩
  have hro0 := hlib.2.1.1 bid blk0 hblk0 hne
  have hinit := (hlib.2.2.roGlobals bid hm0x hne).trans hblk0
  rw [hs0, Option.some.injEq] at hinit; subst hinit
  rw [hp] at hro0
  rcases hro0 with ⟨h1, h2⟩
  first | exact absurd h1 (by decide) | exact absurd h2 (by decide)

def tfbPosTail : List AnnStmt := tfbPosRest.drop 3

theorem tfbPosRest_eq3 : tfbPosRest =
    .expr (.call (.var "build_tree") [.var "s",
      .cast (.ptr (.typedef "tree_desc" (.structTy "tree_desc_s"))) (.paren (.addrOf (.paren (.arrow (.var "s") "l_desc"))))]) ::
    .expr (.call (.var "build_tree") [.var "s",
      .cast (.ptr (.typedef "tree_desc" (.structTy "tree_desc_s"))) (.paren (.addrOf (.paren (.arrow (.var "s") "d_desc"))))]) ::
    .expr (.assign .eq (.var "max_blindex") (.call (.var "build_bl_tree") [.var "s"])) :: tfbPosTail := rfl

theorem tfbPosTail_cons : ∃ a l, tfbPosTail = a :: l := ⟨_, _, rfl⟩

/-- Remaining stage (ii) obligation: `opt_lenb`, `static_lenb` and the `min` choice, from the facts
established by the three calls. -/
def TfbProPosTailObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J0pos : TfbJoin) : Prop :=
  ∀ m os dw bufPtr storedLen last (sb : BlockId) (soff : Int64) (dwI : DeflateWitness)
    (m1 m2 m3 m4 : Mem) (bv : BV32) (litBuf n : Nat) (pblk : Block),
    TrFlushBlockPre prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    (∃ lvl, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl ∧ 0 < lvl) →
    dwI.stBid = dw.stBid → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dwI →
    TfbDtEff prog.tags m m1 sb soff → TfbSymFacts prog.tags m1 dwI litBuf n pblk →
    BuildTreePost prog m1 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.lit.descOff)] .void m2 os →
    BuildTreePost prog m2 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.dist.descOff)] .void m3 os →
    TreesBlTree.BuildBlTreePost prog gEnv m0 os0 m3 os [.ptr dw.stBid 0] (.int .i32 bv) m4 os →
    vcStmtListGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (tfbBlkK (J0pos m os dw bufPtr storedLen last))
      { regs := tfbRegsBl dw.stBid bufPtr storedLen last bv, stack := [], mem := m4, os := os } tfbPosTail

theorem tfb_proPosRest_of_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J0pos : TfbJoin)
    (htail : TfbProPosTailObl h userExt J0pos) : TfbProPosRestObl h userExt J0pos := by
  intro m os dw bufPtr storedLen last m1 hpre hlv ⟨sb, soff, dwI, hst, hinv, heff⟩
  have hlib := hpre.1
  have hpre' := hpre
  rcases hpre' with ⟨_, sPtr, bufPtr', storedLen', last', strmPtr, sb', soff', dw', _, _, _, _,
    hargs, _, hsp, hstrm, hinv', htc, _, _, _, hsb_own, _⟩
  subst hsp hstrm
  have heff' := heff
  obtain ⟨⟨P, hbm, _⟩, _⟩ := heff'
  have hst' : dw'.stBid = dwI.stBid := (tfb_args_head hargs.symm).trans hst.symm
  obtain ⟨es, ed⟩ := tfb_inv_unique hinv' hinv hst'
  injection es with e1 e2; subst e1 e2
  obtain ⟨_, _, sblk, hpeq, hsblk, hsp, _⟩ := htc
  cases hpeq
  have hlib1 := tfb_blkMut_libGlobalsOk_rw hsblk hsp hlib hbm
  obtain ⟨_, _, _, _, _, _, _, hsb_st, _⟩ := tfb_distinct hinv (ed ▸ hsb_own)
  have hst1 : m1.blocks dwI.stBid = m.blocks dwI.stBid := hbm.otherEq _ (fun e => hsb_st e.symm)
  obtain ⟨litBuf, n, pblk, hsym, _⟩ := tfb_symFacts hinv hst1
  obtain ⟨a, l, hal⟩ := tfbPosTail_cons
  rw [tfbPosRest_eq3, vcStmtListGen_cons_mk, ← hst]
  refine vcStmtGen_mono (kJ_le _ _ (fun s hs => hs)) ?_
  refine tfb_bt_vc h userExt _ rfl rfl fd_l_desc rfl (tfb_btPre_lit h hinv hlib1 hst1 hsym) (fun m2 hpostL => ?_)
  obtain ⟨hlib2, hpreD⟩ := tfb_btPre_dist h hinv hlib1 hst1 hsym hpostL
  dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vcStmtGen_mono (kJ_le _ _ (fun s hs => hs)) ?_
  refine tfb_bt_vc h userExt _ rfl rfl fd_d_desc rfl hpreD (fun m3 hpostD => ?_)
  dsimp only
  rw [hal, vcStmtListGen_cons_mk]
  refine vcStmtGen_mono (kJ_le _ _ (fun s hs => hs)) ?_
  refine tfb_blt_vc h userExt _ (tfb_blPre h hinv hlib1 hst1 hsym hpostL hpostD) (fun m4 bv hpostBl => ?_)
  dsimp only
  have := htail m os dw bufPtr storedLen last _ _ dwI m1 m2 m3 m4 bv litBuf n pblk hpre hlv hst hinv heff hsym
    (hst ▸ hpostL) (hst ▸ hpostD) (hst ▸ hpostBl)
  rw [hal, ← hst] at this
  exact this

end Zlib.Proof.TreesFlushBlock
