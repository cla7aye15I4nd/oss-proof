import Zlib.Proof.InflateMainProChain
import Zlib.Proof.InflateMainArms

/-!
# `Zlib.Proof.InflateMainProMain` — statements `[16..]` of `inflate` from the post-check state

`if_pro_chainW` (statements `[16..21]`) followed by `if_main_tail_epi` (the loop and the epilogue);
the loop invariant at the first loop head is `IfEntryMemOK.head`.  The open inputs of
`if_main_tail_epi` are bundled as `IfLoopGaps`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (ModeW)

/-- The open inputs of `if_main_tail_epi` (gaps G29b/G31/G32 `hgS`/`hgU`/`hgUf`, G33 `dir`,
the LENLENS tail `tl`/`hlen`, and the arms of other agents `others`). -/
structure IfLoopGaps (ctx : IfCtx) (strict : Bool) : Prop where
  gS : ∀ s rv sf sv, IfCore ctx rv (restoreFields rv sf) sv s →
      IfMsgStrE ctx s.mem ∧
      (StreamAccumulatorsInit ctx.prog.tags ctx.mIn ctx.strm →
        StreamAccumulatorsInit ctx.prog.tags s.mem ctx.strm) ∧
      readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
        readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head" ∧
      (∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ rv.left < ctx.availOut0 →
        s.mem.blocks b = ctx.mIn.blocks b)
  gU : ∀ s rv sf sv m' os', IfCore ctx rv (restoreFields rv sf) sv s →
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 0) m' os' →
      ctx.iw.win?.isSome = true →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
        readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head"
  gUf : ∀ s rv sf sv (r : BitVec 32) m' os', IfCore ctx rv (restoreFields rv sf) sv s →
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 r) m' os' →
      r ≠ 0 →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
        readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head"
  dir : ∀ (kp : ContPost), IfRetKG ctx kp →
    ∀ s rv sf sv m' os' mF, (∀ r : BitVec 32, rv.ret = .int .i32 r → r.toInt = 1 → ctx.mode0 = M_HEAD → ctx.bits0 = 0 →
        rv.have_ < ctx.availIn0) →
      IfCore ctx rv (restoreFields rv sf) sv s → IfRetOk ctx rv →
      InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw → IfMsgOk ctx s.mem →
      IfRestored ctx rv s.mem → IfLeaveFacts ctx rv (restoreFields rv sf) s.mem →
      IfWinCond ctx rv (restoreFields rv sf) →
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 0) m' os' →
      ctx.iw.win? = none →
      (∃ m1 m2, MemMutRange m' m1 ctx.sb (ctx.soff.toInt.toNat + 16) (ctx.soff.toInt.toNat + 16 + 8) ∧
        MemMutRange m1 m2 ctx.sb (ctx.soff.toInt.toNat + 40) (ctx.soff.toInt.toNat + 40 + 8) ∧
        MemMutRange m2 mF ctx.iw.stBid 48 (48 + 8)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 a)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 a)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.iw.stBid (Int64.ofNat 48) (.int .u64) = some (.int .u64 a)) →
      ∀ J : SymState → Prop,
        (∀ m'', IfPostQ ctx rv m'' os' ∨ IfPostDirect ctx kp rv m'' os' → J (ifTailSt ctx rv m'' os')) →
        vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32)
          { ifLeaveK kp.onReturn with normal := J } (ifTailSt ctx rv mF os') ((ifLeaveAnn.drop 7).take 2)
  len : ∃ tl : List AnnStmt, AnnStmt.eraseList tl = ifSwitchList.drop 103 ∧
    (∀ lbl, AnnStmt.annHasLabelList lbl tl = false) ∧
    (∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      IfLenlensStep ctx strict (ctx.contracts strict) n kp tl)
  others : ∀ v i, (v, i) ∈ ifCaseTbl → v ∉ ifMineVals →
      IfArmOK ctx strict (ifSwitchList.drop (i + 1)) v

theorem IfCtx.avail32 (ctx : IfCtx) : ctx.availIn0 < 2 ^ 32 ∧ ctx.availOut0 < 2 ^ 32 :=
  ⟨ifh_nat_lt (k := .u32) (readField?_strm_eq (ctx := ctx) (m := ctx.mIn) (fld := "avail_in")) rfl rfl ctx.hain,
   ifh_nat_lt (k := .u32) (readField?_strm_eq (ctx := ctx) (m := ctx.mIn) (fld := "avail_out")) rfl rfl
     ctx.haout⟩

/-- Statements `[16..]` (through the loop and the epilogue). -/
theorem if_pro_mainW {ctx : IfCtx} {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {env : Env} {blks : List BlockId} {m1 m : Mem}
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer
      ⟨ifDeclRegs ++ ifEntryRegs ctx.strm ctx.flush, ctx.stkEnv, m, ctx.osIn⟩ env blks m1)
    (hmem : IfEntryMemOK ctx m) (hst : m.blocks ctx.iw.stBid = ctx.mIn.blocks ctx.iw.stBid)
    (hret : IfRetKG ctx kp) (hg : IfLoopGaps ctx strict) :
    W Q (.running (.stmt .nop) env blks m1 ctx.osIn (.stmts (inflateFnStmts.drop 16) k)) := by
  refine if_pro_chainW hm hk hr hmem hst (fun cur1 env1 blks1 m1' mH nho hmH hnho hb39 hr1 => ?_)
  obtain ⟨hi32, ho32⟩ := ctx.avail32
  obtain ⟨tl, htl, hno, hlen⟩ := hg.len
  exact if_main_tail_epi (s := ⟨mkIfRegs ctx (ifRvE ctx nho ctx.bits0), ctx.stkEnv, mH, ctx.osIn⟩)
    hbud hm hk hr1 ⟨_, _, _, hmH.head rfl hb39 hnho hi32 ho32, fun _ => rfl⟩ hret
    hg.gS hg.gU hg.gUf (hg.dir kp hret) htl hno hlen hg.others
