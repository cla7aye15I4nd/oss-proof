import Zlib.Proof.Trees.Flush.Block.BTPre

/-!
# `_tr_flush_block` stage (ii): the `build_tree(s, &s->x_desc)` call statement
(`Zlib.Proof.TreesFlushBlockBTCall`)
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.Math.Trees

theorem tfb_ctr_bt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (trFlushBlockSpecEnv h userExt).toContracts "build_tree" =
      some (TreesBuildTree.buildTreeSpec h userExt).spec.toCallContract := by
  have e1 : (biWindupSpec h userExt).spec.sym = "bi_windup" := (biWindupSpec h userExt).sym_eq
  have e2 : (initBlockSpec h userExt).spec.sym = "init_block" := (initBlockSpec h userExt).sym_eq
  have e3 : (TreesSend.sendAllTreesSpec h userExt).spec.sym = "send_all_trees" :=
    (TreesSend.sendAllTreesSpec h userExt).sym_eq
  have e4 : (TreesCompress.compressBlockSpec h userExt).spec.sym = "compress_block" :=
    (TreesCompress.compressBlockSpec h userExt).sym_eq
  have e5 : (trStoredBlockRawSpec h userExt).spec.sym = "_tr_stored_block" := (trStoredBlockRawSpec h userExt).sym_eq
  have e6 : (TreesBlTree.buildBlTreeSpec h userExt).spec.sym = "build_bl_tree" :=
    (TreesBlTree.buildBlTreeSpec h userExt).sym_eq
  have e7 : (TreesBuildTree.buildTreeSpec h userExt).spec.sym = "build_tree" :=
    (TreesBuildTree.buildTreeSpec h userExt).sym_eq
  rw [SpecEnv.toContracts_apply]; dsimp only [trFlushBlockSpecEnv, Zlib.Proof.SpecEnv.insert, insertSpec]
  rw [e1, e2, e3, e4, e5, e6, e7]
  simp

/-- One `build_tree(s, (tree_desc *)(&(s->descFld)));` statement. -/
theorem tfb_bt_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J : SymState → Prop)
    {r : RegEnv} {ms : Mem} {os : OSState} {st : BlockId} {descFld : String} {fd : FieldDesc} {tk : TreeKind}
    (hreg : r.lookup "s" = some (.ptr st 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hnone : r.lookup "build_tree" = none)
    (hfd : internalStateSchema.field? descFld = some fd) (hoff : fd.off = tk.descOff)
    (hpre : BuildTreePre prog ms os [.ptr st 0, .ptr st (Int64.ofNat tk.descOff)])
    (hk : ∀ m2, BuildTreePost prog ms os [.ptr st 0, .ptr st (Int64.ofNat tk.descOff)] .void m2 os →
      J { regs := r, stack := [], mem := m2, os := os }) :
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void (kJ J)
      { regs := r, stack := [], mem := ms, os := os }
      (.expr (.call (.var "build_tree") [.var "s",
        .cast (.ptr (.typedef "tree_desc" (.structTy "tree_desc_s"))) (.paren (.addrOf (.paren (.arrow (.var "s") descFld))))])) := by
  let fbt := TreesBuildTree.buildTreeSpec h userExt
  rw [vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base hnone rfl (by decide) (by decide) h.prog_fnProtos_build_tree ?_
  dsimp only [CTy.unqual]; rw [tfb_ctr_bt h userExt]; dsimp only [CallSpec.toCallContract]
  refine ⟨fbt.sym_eq.symm, fbt.retTy_eq.symm, by rw [fbt.paramTys_eq], fbt.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcR_var hreg (by decide) Val.noConfusion ?_
  rw [vcCallArgs_cons_mk]
  simp only [vcExprR_paren_mk, vcExprR_cast_mk, vcExprR_addrOf_mk, vcExprL_paren_mk]
  refine TreesBlTree.vcExprL_stDesc (sVar := "s") h.prog_tags_eq hreg hfd (TreesBlTree.vcCast_ptr_self ?_)
  rw [vcCallArgs_nil_mk]; dsimp only [List.nil_append, List.cons_append, CTy.decay]
  have hco : Sem.coerceCallArgs ms fbt.spec.paramTys fbt.spec.variadic
      [(.ptr st 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
       (.ptr st (Int64.ofNat fd.off), .ptr (.typedef "tree_desc" (.structTy "tree_desc_s")))] =
      some [.ptr st 0, .ptr st (Int64.ofNat fd.off)] := by
    rw [fbt.paramTys_eq, fbt.variadic_eq]; rfl
  rw [hco]; dsimp only; rw [fbt.pre_eq, hoff]
  refine ⟨hpre, ?_⟩
  intro rv m2 os2 hpost
  rw [fbt.post_eq] at hpost
  have hp' := hpost
  rcases hp' with ⟨rfl, rfl, _⟩
  exact hk m2 hpost

/-- Facts of a `BuildTreePost` for a known tree kind. -/
theorem tfb_btPost_facts {prog : Prog} {m m' : Mem} {os os' : OSState} {rv : Val} {st : BlockId} {tk : TreeKind}
    (hpost : BuildTreePost prog m os [.ptr st 0, .ptr st (Int64.ofNat tk.descOff)] rv m' os') :
    BlkMut m m' st (BuildTreeModByte tk) ∧
    (∃ o : BitVec 64, Sem.readVal prog.tags m' st 5912 (.int .u64) = some (.int .u64 o)) ∧
    (∃ o : BitVec 64, Sem.readVal prog.tags m' st 5920 (.int .u64) = some (.int .u64 o)) ∧
    (∀ i < tk.treeCap, ∃ fc dl : BitVec 16,
      Sem.readVal prog.tags m' st (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal prog.tags m' st (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) ∧
    (∀ i < 573, ∃ dv : BitVec 8,
      Sem.readVal prog.tags m' st (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 dv)) := by
  rcases hpost with ⟨_, _, st', tk', _, _, _, _, _, _, harg, _, _, _, hbm, _, _, _, _, _, _, _, _, _, _, _,
    hcap, _, hdep, hopt', hstat', _⟩
  injection harg with hp1 t1; injection hp1 with hst' _; subst hst'
  injection t1 with hp2 _; injection hp2 with _ htk
  have etk : tk' = tk := TreeKind.descOff_inj (by
    have := congrArg Int64.toInt htk
    rw [@int64_ofNat_toInt tk'.descOff (by have := tk'.bounds; omega),
      @int64_ofNat_toInt tk.descOff (by have := tk.bounds; omega)] at this
    omega)
  subst etk
  exact ⟨hbm, ⟨_, hopt'⟩, ⟨_, hstat'⟩, hcap, hdep⟩

theorem tfb_btPre_dist {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m m1 m2 : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {litBuf n : Nat} {pblk : Block} {rv : Val}
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hlib1 : LibGlobalsOk prog gEnv m0 os0 m1 os)
    (hst : m1.blocks dw.stBid = m.blocks dw.stBid)
    (hsym : TfbSymFacts prog.tags m1 dw litBuf n pblk)
    (hpostL : BuildTreePost prog m1 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.lit.descOff)] rv m2 os) :
    LibGlobalsOk prog gEnv m0 os0 m2 os ∧
    BuildTreePre prog m2 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.dist.descOff)] := by
  obtain ⟨sblk, hb, hp, hsz, hba, hk⟩ := tfb_stblk h hinv hst
  obtain ⟨hbm, ⟨o, ho⟩, ⟨sl, hsl⟩, _, hdep⟩ := tfb_btPost_facts hpostL
  obtain ⟨sblk2, hb2, hmeta, _⟩ := hbm.blkRel sblk hb
  have hlib2 := hbm.libGlobalsOk hb hk hlib1
  have hc := hinv.1
  rcases hc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hdesc, _, _, h61, _, _, _, _, _⟩
  rcases hdesc with ⟨b_sld, b_sdd, b_sbld, hsld, hsdd, hsbld, _, _, r3, r4, _, _⟩
  obtain ⟨_, hlb2, hn, _, _, hD, _⟩ := hsym
  have hW := TreesNearOpt.symDtreeFreq_weight_le pblk litBuf n
  have hrv1 : ∀ off ty, Sem.readVal prog.tags m1 dw.stBid off ty = Sem.readVal prog.tags m dw.stBid off ty :=
    fun off ty => readVal_eq_of_blocks_eq prog.tags hst off ty
  have hsz16 : sizeofTy prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  have hrv2 : ∀ off (ty : CTy), sizeofTy prog.tags ty ≤ 8 → 2504 ≤ off →
      (off + sizeofTy prog.tags ty ≤ 2912 ∨ (2916 ≤ off ∧ off + sizeofTy prog.tags ty ≤ 2976)) →
      Sem.readVal prog.tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m1 dw.stBid (Int64.ofNat off) ty := by
    intro off ty _ hlo hhi
    refine hbm.readVal_nat_unchanged hb (by omega) (fun j hj => ?_)
    dsimp only [BuildTreeModByte, TreeKind.treeOff, TreeKind.treeCap, TreeKind.elems, TreeKind.descOff]
    omega
  refine ⟨hlib2, dw.stBid, sblk2, .dist, symDtreeFreq pblk litBuf n, o, sl, rfl, hb2,
    hmeta.2.2.1.trans hp, by rw [hmeta.1]; exact hsz, by rw [hmeta.2.2.2.2]; exact hba,
    treeDescMemOk_of_init .dist h hlib2 b_sld b_sdd b_sbld hsld hsdd hsbld (fun he => absurd he (by decide))
      (fun _ => ⟨(hrv2 2928 _ (by rw [sizeofTy_ptr]; exact Nat.le_refl 8) (by decide) (Or.inr ⟨by decide, by rw [sizeofTy_ptr]; decide⟩)).trans
          ((hrv1 _ _).trans r3),
        (hrv2 2944 _ (by rw [sizeofTy_ptr]; exact Nat.le_refl 8) (by decide) (Or.inr ⟨by decide, by rw [sizeofTy_ptr]; decide⟩)).trans ((hrv1 _ _).trans r4)⟩)
      (fun he => absurd he (by decide)),
    ho, hsl,
    fun i hi => ⟨by
      have h1 : symDtreeFreq pblk litBuf n i ≤ rs (symDtreeFreq pblk litBuf n) 30 := le_rs hi
      omega, (hrv2 (2504 + 4 * i) (.int .u16) (by rw [hsz16]; decide) (by omega) (Or.inl (by dsimp only [TreeKind.elems] at hi; rw [hsz16]; omega))).trans (hD i hi)⟩,
    fun i hi => by
      obtain ⟨fc, dl, a, b⟩ := h61 i (by dsimp only [TreeKind.treeCap, TreeKind.elems] at hi; omega)
      dsimp only [TreeKind.treeCap, TreeKind.elems] at hi
      exact ⟨fc, dl, (hrv2 (2504 + 4 * i) (.int .u16) (by rw [hsz16]; decide) (by omega) (Or.inl (by rw [hsz16]; omega))).trans ((hrv1 _ _).trans a),
        (hrv2 (2504 + 4 * i + 2) (.int .u16) (by rw [hsz16]; decide) (by omega) (Or.inl (by rw [hsz16]; omega))).trans ((hrv1 _ _).trans b)⟩,
    hdep⟩

end Zlib.Proof.TreesFlushBlock
