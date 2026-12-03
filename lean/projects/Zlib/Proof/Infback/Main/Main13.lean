import Zlib.Proof.Infback.Main.Main12

/-!
# `Zlib.Proof.InfbackMain13` — statement 13 at the `ModeW` level (the `Z_STREAM_ERROR` return
postcondition) and `IbAfterDeclsW` from the post-NULL-check obligation `IbAfterNullW`
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_exit_blocks {tags : TypeEnv} {R : RegEnv} {mm : Mem} {os : OSState} {s : SymState}
    {nb hb lb : BlockId} (hp : IbDeclPost tags R mm os s nb hb lb) :
    ∀ b, s.exitFn.blocks b = mm.blocks b := by
  obtain ⟨_, hstk, _, hnb, hhb, hlb, _, hoth, ⟨bn, hbn, hkn, _⟩, ⟨bh, hbh, hkh, _⟩, ⟨bl, hbl, hkl, _⟩⟩ := hp
  intro b
  unfold SymState.exitFn
  rw [hstk]
  simp only [List.map_cons, List.map_nil]
  by_cases h1 : b = nb
  · rw [h1, freeStack_blocks_mem_stack _ _ (by simp) hbn hkn, mm.fresh nb hnb]
  by_cases h2 : b = hb
  · rw [h2, freeStack_blocks_mem_stack _ _ (by simp) hbh hkh,
      mm.fresh hb (Nat.le_trans hnb (Nat.le_of_lt hhb))]
  by_cases h3 : b = lb
  · rw [h3, freeStack_blocks_mem_stack _ _ (by simp) hbl hkl,
      mm.fresh lb (Nat.le_trans hnb (Nat.le_of_lt (Nat.lt_trans hhb hlb)))]
  rw [freeStack_blocks_not_mem _ _ (by simp [h1, h2, h3]), hoth b h1 h2 h3]

theorem ib_retQ_unchanged {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    {v : ClientView} {owned : BlockSet} {mm m'' : Mem} {os : OSState} {a0 a1 a2 a3 a4 : Val}
    (hInv : ZlibInv prog gEnv m0 os0 v owned mm os)
    (hb : ∀ b, m''.blocks b = mm.blocks b) (hle : mm.nextBlock ≤ m''.nextBlock) (r : BitVec 32) :
    IbRetQ prog gEnv m0 os0 userWrite userIn v owned mm os [a0, a1, a2, a3, a4] (.int .i32 r) m'' os := by
  refine ⟨owned, v, by simp [Zlib.Infback.inflateBack_contract],
    fun key _ _ _ => by simp [Mem.readBytes, hb key.1], ?_, C99.Proof.ownershipStep_same,
    ⟨rfl, id, fun b hb' => Or.inl hb'⟩, ⟨fun b _ _ => hb b, fun b blk hnone hs _ => ?_⟩,
    fun b blk hs _ => ?_, hInv.empty_owned⟩
  · exact hInv.roExt ⟨hle, fun b _ => hb b, fun b blk hge hs => by
      rw [hb, mm.fresh _ hge] at hs; cases hs⟩
  · rw [hb, hnone] at hs; cases hs
  · rw [hb] at hs; exact Or.inl (by rw [hs]; rfl)

/-- Prologue obligation from statement 14 on (`state = strm->state;` ... `left = state->wsize;`,
then `IbCtx` / `IbLoopInv`), given `strm = &sb+soff` with a non-NULL state (statement 13 passed). -/
def IbAfterNullW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (userWrite userIn : BlockSet) (userExt : ExtHandler) : Prop :=
  (∀ ctx : IbCtx, IbTailOK ctx) →
  ∀ v owned m os (sb : BlockId) (soff : Int64) (a1 a2 a3 a4 : Val),
    ZlibInv prog gEnv m0 os0 v owned m os →
    IbCbPre prog m0 userWrite userIn userExt v owned m [.ptr sb soff, a1, a2, a3, a4] →
    inflateBack_contract.pre prog.tags owned v m [.ptr sb soff, a1, a2, a3, a4] →
    Zlib.Spec.ArgsWellTyped prog inflateBack_contract.paramTys false [.ptr sb soff, a1, a2, a3, a4] →
    (∀ a ∈ [.ptr sb soff, a1, a2, a3, a4],
      Zlib.Spec.DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) →
    StreamCallGuard prog.tags owned v m inflateBack_contract [.ptr sb soff, a1, a2, a3, a4] →
    ∀ {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop},
      ModeW prog zlibPointerConfig (zlibExt userExt) strict W →
      (strict = true → os.readBudget.isSome = true) →
    ∀ (Q : Val → Mem → OSState → Prop) (cur : FrameScope) (env : Env) (blks : List BlockId) (k : Cont)
      (s' : SymState) (nb hb lb : BlockId) (cur1 : FrameScope) (env1 : Env) (blks1 : List BlockId)
      (m1' : Mem) (kpB : ContPost),
    ContOKGen prog zlibPointerConfig W (prog.fnStatics "inflateBack" ++ prog.globalEnv) Q
      infbackTU_fn_inflateBack.retTy [cur] kpB (.blockEnd env blks k) →
    (∀ rv m' os', kpB.onReturn rv m' os' =
      IbPostC (IbRetQ prog gEnv m0 os0 userWrite userIn v owned m os [.ptr sb soff, a1, a2, a3, a4]) m os
        [.ptr sb soff, a1, a2, a3, a4] rv m' os') →
    IbDeclPost prog.tags (ibParamRegs [.ptr sb soff, a1, a2, a3, a4]) m os s' nb hb lb →
    Refines prog.tags (prog.fnStatics "inflateBack" ++ prog.globalEnv) cur1 [cur] s' env1 blks1 m1' →
    W Q (.running (.stmt .nop) env1 blks1 m1' s'.os
      (.stmts (infbackFnStmts.drop 14) (.blockEnd env blks k)))

theorem ibAfterDeclsW_of_afterNull {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite userIn : BlockSet} {userExt : ExtHandler}
    (hafter : IbAfterNullW prog gEnv m0 os0 userWrite userIn userExt) :
    IbAfterDeclsW prog gEnv m0 os0 userWrite userIn userExt := by
  intro htl v owned m os args hInv hcbp hpre hawt hdisj hmodStream strict W hm hbud Q cur env blks k s' nb hb lb
    cur1 env1 blks1 m1' hk hpost hr
  obtain ⟨a0, a1, a2, a3, a4, rfl, _⟩ := argsWellTyped_5 hawt
  have hsr : StreamAlive prog.tags owned v m a0 .inflateBack := by
    have hpre' := hpre
    dsimp only [inflateBack_contract] at hpre'
    exact hpre'.1.1
  rw [show infbackFnStmts.drop 13 = ibNullCheckA.erase :: infbackFnStmts.drop 14 from rfl]
  have hpost' := id hpost
  obtain ⟨hregs, hstk, hos, hnb, hhb, hlb, hnext, hoth, _⟩ := hpost'
  rcases s' with ⟨regs, stk, mem, os'⟩
  dsimp only at hregs hstk hos hnext hoth
  subst os'
  rcases hsr with rfl | ⟨⟨sb, soff, rfl, hhas⟩, htc, _⟩
  · -- `strm == Z_NULL`: `return Z_STREAM_ERROR;`
    refine wpMode_cons_nogoto hm (fun _ => none) ibNullCheckA (infbackFnStmts.drop 14) (fun _ => False)
      hk hr ?_ (fun _ _ _ _ _ _ h => h.elim)
    refine vc_null_check_null hregs ?_
    intro m'' hb'' hle''
    have hex := ib_exit_blocks hpost
    refine ⟨_, castVal_int_self m'' .i32 _, ib_retQ_unchanged hInv (fun b => (hb'' b).trans (hex b))
      (Nat.le_trans (by
        simp only [SymState.exitFn, freeStack_nextBlock]; rw [hnext]
        exact Nat.le_trans hnb (Nat.le_trans (Nat.le_of_lt hhb) (Nat.le_trans (Nat.le_of_lt hlb)
          (Nat.le_succ lb)))) hle'') _⟩
  · obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hkind, hsw_inv, _, _, _⟩ := hInv.lookup_stream hhas
    cases sw with
    | deflate _ | inflate _ => cases hkind
    | inflateBack ibw =>
      have hibw : InflateBackInv prog.tags m (.ptr sb soff) ibw := hsw_inv
      rcases htc with ⟨_, _, sblk0, hpt_tc, hsb0, _⟩; cases hpt_tc
      have hsb_lt : sb < m.nextBlock := by
        exact Nat.lt_of_not_le fun hc => by rw [m.fresh _ hc] at hsb0; cases hsb0
      have hsb_mem : mem.blocks sb = m.blocks sb :=
        hoth sb (Nat.ne_of_lt (Nat.lt_of_lt_of_le hsb_lt hnb))
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le hsb_lt (Nat.le_trans hnb (Nat.le_of_lt hhb))))
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le hsb_lt (Nat.le_trans hnb (Nat.le_of_lt (Nat.lt_trans hhb hlb)))))
      have hst : readField? prog.tags mem (.ptr sb soff) "z_stream_s" "state" = some (.ptr ibw.stBid 0) :=
        (readField?_congr_block _ hsb_mem).trans hibw.2.2.2.2.2.2.1
      refine wpMode_cons_nogoto hm (fun _ => none) ibNullCheckA (infbackFnStmts.drop 14)
        (fun s2 => s2 = ⟨regs, stk, mem, os⟩) hk hr ?_ ?_
      · exact vc_null_check_ptr hregs (zStreamLayoutOK_of_init hInv.toAllProps) hst
          ⟨sblk0, hsb_mem.trans hsb0⟩ rfl
      · rintro cur2 s2 env2 blks2 m2 hr2 rfl
        exact hafter htl v owned m os sb soff a1 a2 a3 a4 hInv hcbp hpre hawt hdisj hmodStream hm hbud Q cur env blks k
          ⟨regs, stk, mem, os⟩ nb hb lb cur2 env2 blks2 m2 _ hk (fun _ _ _ => rfl) hpost hr2

/-- `inflateBack_safe` from `LenTailW` and the post-NULL-check prologue obligation. -/
theorem inflateBack_safe_afterNull {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite userIn : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (htail : ∀ (ctx : IbCtx) strict, LenTailW ctx strict)
    (hafter : IbAfterNullW prog gEnv m0 os0 userWrite userIn userExt) :
    ContractSafeCbLocal (IbCbPre prog m0 userWrite userIn userExt) prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) (fun b => userWrite b ∨ userIn b)
      Zlib.Infback.inflateBack_contract :=
  inflateBack_safe_afterDecls h htail (ibAfterDeclsW_of_afterNull hafter)

end Zlib.Proof.Infback
