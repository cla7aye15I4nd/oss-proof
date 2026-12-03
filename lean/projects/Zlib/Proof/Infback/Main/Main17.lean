import Zlib.Proof.Infback.Main.Main16

/-!
# `Zlib.Proof.InfbackMain17` — `IbAfterStateW` from `IbAfterStateW'` (callback assumption at every
view, window not a stream block) via `safeUserCallbacks_of_hcb` and `IbWinNotStream`

`IbWinNotStream` is the fact behind `IbCtx.hno_win_stream`; it is used in
`IbFrame.restore_zlibInv` (another stream's `z_stream` block must not be the window block, which
`inflateBack` writes). `ZlibInv` does not imply it: after `inflateBackInit_`, a later
`deflateInit_` / `inflateInit_` may place a new `z_stream` inside the (unowned) window buffer.
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- The window block of a live `inflateBack` stream is not itself a stream block. -/
def IbWinNotStream (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ v owned m os (sb : BlockId) (soff : Int64) (ibw : InflateBackWitness),
    ZlibInv prog gEnv m0 os0 v owned m os → ((sb, soff), .inflateBack) ∈ v.streams →
    InflateBackInv prog.tags m (.ptr sb soff) ibw → ∀ key k, (key, k) ∈ v.streams → key.1 ≠ ibw.winBid

/-- The window fact in the form the `requires` clause on `inflateBack`
(`!view.hasStreamBlock(st->window)`) gives through the contract precondition. -/
def IbWinNotStreamPre (prog : Prog) : Prop :=
  ∀ owned v m (args : List Val), inflateBack_contract.pre prog.tags owned v m args →
    ∀ sp b, args[0]? = some sp →
      PtrBlock ((readField? prog.tags m ((readField? prog.tags m sp "z_stream_s" "state").getD .null)
        "inflate_state" "window").getD .null) = some b →
      ∀ key k, (key, k) ∈ v.streams → key.1 ≠ b

theorem ibWinNotStream_of_pre {prog : Prog} (hw : IbWinNotStreamPre prog)
    {owned : BlockSet} {v : ClientView} {m : Mem} {sb : BlockId} {soff : Int64} {a1 a2 a3 a4 : Val}
    {ibw : InflateBackWitness}
    (hpre : inflateBack_contract.pre prog.tags owned v m [.ptr sb soff, a1, a2, a3, a4])
    (hibw : InflateBackInv prog.tags m (.ptr sb soff) ibw) :
    ∀ key k, (key, k) ∈ v.streams → key.1 ≠ ibw.winBid :=
  hw owned v m _ hpre (.ptr sb soff) ibw.winBid rfl (by
    rw [hibw.2.2.2.2.2.2.1, Option.getD_some, hibw.2.2.2.2.2.2.2.2.2.2.1]; rfl)

/-- Obligation after statement 14 (statements 15..24 and building `IbCtx` / `IbLoopInv`). The two
callback clauses `InCellMeta` / `HeapStable` are not implied by `SafeUserCallbacksIn` (see the
hand-off); `IbCtx` needs them. -/
def IbAfterStateW' (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (userWrite userIn : BlockSet) (userExt : ExtHandler) : Prop :=
  InCellMeta userExt → HeapStable userExt →
  (∀ ctx : IbCtx, IbTailOK ctx) →
  ∀ v owned m os (sb : BlockId) (soff : Int64) (a1 a2 a3 a4 : Val) (ibw : InflateBackWitness),
    ZlibInv prog gEnv m0 os0 v owned m os →
    IbCbPre prog m0 userWrite userIn userExt v owned m [.ptr sb soff, a1, a2, a3, a4] →
    inflateBack_contract.pre prog.tags owned v m [.ptr sb soff, a1, a2, a3, a4] →
    Zlib.Spec.ArgsWellTyped prog inflateBack_contract.paramTys false [.ptr sb soff, a1, a2, a3, a4] →
    (∀ a ∈ [.ptr sb soff, a1, a2, a3, a4],
      Zlib.Spec.DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) →
    StreamCallGuard prog.tags owned v m inflateBack_contract [.ptr sb soff, a1, a2, a3, a4] →
    ((sb, soff), .inflateBack) ∈ v.streams →
    InflateBackInv prog.tags m (.ptr sb soff) ibw →
    (∀ key k, (key, k) ∈ v.streams → key.1 ≠ ibw.winBid) →
    ∀ {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop},
      ModeW prog zlibPointerConfig (zlibExt userExt) strict W →
      (strict = true → os.readBudget.isSome = true) →
    ∀ (Q : Val → Mem → OSState → Prop) (cur : FrameScope) (env : Env) (blks : List BlockId) (k : Cont)
      (regs : RegEnv) (stk : Env) (mem : Mem) (nb hb lb : BlockId) (cur1 : FrameScope) (env1 : Env)
      (blks1 : List BlockId) (m1' : Mem) (kpB : ContPost),
    ContOKGen prog zlibPointerConfig W (prog.fnStatics "inflateBack" ++ prog.globalEnv) Q
      infbackTU_fn_inflateBack.retTy [cur] kpB (.blockEnd env blks k) →
    (∀ rv m' os', kpB.onReturn rv m' os' =
      IbPostC (IbRetQ prog gEnv m0 os0 userWrite userIn v owned m os [.ptr sb soff, a1, a2, a3, a4]) m os
        [.ptr sb soff, a1, a2, a3, a4] rv m' os') →
    IbDeclPost prog.tags (ibParamRegs [.ptr sb soff, a1, a2, a3, a4]) m os ⟨regs, stk, mem, os⟩ nb hb lb →
    Refines prog.tags (prog.fnStatics "inflateBack" ++ prog.globalEnv) cur1 [cur]
      ⟨regs.set "state" (.ptr ibw.stBid 0) (.ptr (.structTy "inflate_state")), stk, mem, os⟩
      env1 blks1 m1' →
    W Q (.running (.stmt .nop) env1 blks1 m1' os
      (.stmts (infbackFnStmts.drop 15) (.blockEnd env blks k)))

theorem ibAfterStateW_of' {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite userIn : BlockSet} {userExt : ExtHandler}
    (hcell : InCellMeta userExt) (hheap : HeapStable userExt)
    (hwin : IbWinNotStreamPre prog)
    (hafter : IbAfterStateW' prog gEnv m0 os0 userWrite userIn userExt) :
    IbAfterStateW prog gEnv m0 os0 userWrite userIn userExt := by
  intro htl v owned m os sb soff a1 a2 a3 a4 ibw hInv hcbp hpre hawt hdisj hmodStream hhas hibw
  exact hafter hcell hheap htl v owned m os sb soff a1 a2 a3 a4 ibw hInv hcbp hpre hawt hdisj hmodStream
    hhas hibw (ibWinNotStream_of_pre hwin hpre hibw)

/-- `IbWinNotStreamPre` is implied by the `inflateBack` precondition (its window-not-a-stream
`requires` clause). -/
theorem ibWinNotStreamPre_holds (prog : Prog) : IbWinNotStreamPre prog := by
  intro owned v m args hpre sp b hsp hb key k hk hkb
  match args, hpre with
  | [strm, a1, a2, a3, a4], hpre =>
    dsimp only [inflateBack_contract] at hpre
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hsp
    subst hsp
    rcases hpre.2.2.2.1 with hnull | hall
    · subst hnull; simp [readField?, PtrBlock] at hb
    · cases hst : readField? prog.tags m strm "z_stream_s" "state" with
      | none => rw [hst, Option.getD_none] at hb; simp [readField?, PtrBlock] at hb
      | some st =>
        rw [hst, Option.getD_some] at hb
        cases hw : readField? prog.tags m st "inflate_state" "window" with
        | none => simp [hw, PtrBlock] at hb
        | some w =>
          rw [hw, Option.getD_some] at hb
          exact hall st hst w hw ⟨key, k, hk, by rw [hb, hkb]⟩

theorem ib_inCellMeta_of_safe {tags : TypeEnv} {m0 : Mem} {v : ClientView}
    {owned userWrite userIn : BlockSet} {userExt : ExtHandler}
    (hs : SafeUserCallbacks tags m0 v owned userWrite userIn userExt) : InCellMeta userExt :=
  fun _ _ _ _ _ _ _ _ _ he blk hb => safeUserCallbacks_inCellMeta hs he blk hb

theorem ib_heapStable_of_safe {tags : TypeEnv} {m0 : Mem} {v : ClientView}
    {owned userWrite userIn : BlockSet} {userExt : ExtHandler}
    (hs : SafeUserCallbacks tags m0 v owned userWrite userIn userExt) : HeapStable userExt :=
  fun _ _ _ _ _ _ _ he => safeUserCallbacks_heapStable hs he

/-- `IbAfterStateW` from `IbAfterStateW'` with no further assumption: the callback clauses come from
the per-call `SafeUserCallbacks`, the window fact from the precondition. -/
theorem ibAfterStateW_of_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite userIn : BlockSet} {userExt : ExtHandler}
    (hafter : IbAfterStateW' prog gEnv m0 os0 userWrite userIn userExt) :
    IbAfterStateW prog gEnv m0 os0 userWrite userIn userExt := by
  intro htl v owned m os sb soff a1 a2 a3 a4 ibw hInv hcbp hpre hawt hdisj hmodStream hhas hibw
  exact hafter (ib_inCellMeta_of_safe hcbp.2.2.1) (ib_heapStable_of_safe hcbp.2.2.1) htl
    v owned m os sb soff a1 a2 a3 a4 ibw hInv hcbp hpre hawt hdisj hmodStream
    hhas hibw (ibWinNotStream_of_pre (ibWinNotStreamPre_holds prog) hpre hibw)

end Zlib.Proof.Infback
