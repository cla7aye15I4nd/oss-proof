import Zlib.Proof.InflateMainProTop
import Zlib.Proof.InflateMainHeadAll
import Zlib.Proof.InflateMainLenLen_
import Zlib.Proof.InflateMainTblFacts
import Zlib.Proof.InflateMainPreMono

/-!
# `Zlib.Proof.InflateMainSafeTop` — `inflateSpecG`: the `FrozenCallSafeSpec` of `inflate()`

`inflateSpec` (`InflateMainSpecTop`) with `IfAfterDeclsW` discharged by `if_afterDecls`, the
proved arms plugged in (`hda_*` of the header agent, `Len.lna_lit`, `Len.lna_len_`,
`Tbl.tla_lenlens_G40`, the owner's eleven inside `if_main_loop`), and the rest as named inputs:
* `IfOpenArms` — the arms not yet proved (CODELENS, LEN, LENEXT, DIST, DISTEXT, MATCH) and the
  fall-through continuations `TlCodelensStep` / `LnLenStep` that `tla_lenlens_G40` / `lna_len_` take;
* `IfOpenGaps` — G29b/G31/G32 (`gS`/`gU`/`gUf`), G33 (`dir`), TABLE's LENLENS tail (`len`),
  `HdDictGap`;
* the callee specs and the `CallSafeSpec` framing obligations `hpost_ext` / `hpost_stack` /
  `hpost_drop` (`pre_mono` is `ifpm_pre_mono`).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

/-- Arms of other agents not yet proved, and the step continuations of the plugged arms. -/
structure IfOpenArms (ctx : IfCtx) (strict : Bool) : Prop where
  codelens : IfArmOK ctx strict (ifSwitchList.drop 114) 16198
  len : IfArmOK ctx strict (ifSwitchList.drop 131) 16200
  lenext : IfArmOK ctx strict (ifSwitchList.drop 144) 16201
  dist : IfArmOK ctx strict (ifSwitchList.drop 148) 16202
  distext : IfArmOK ctx strict (ifSwitchList.drop 157) 16203
  match_ : IfArmOK ctx strict (ifSwitchList.drop 160) 16204
  g40 : Tbl.TlG40 ctx
  cl : ∃ rest : List AnnStmt, AnnStmt.eraseList rest = ifSwitchList.drop 113 ∧
    (∀ lbl, AnnStmt.annHasLabelList lbl rest = false) ∧
    ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      Tbl.TlCodelensStep ctx strict (ctx.contracts strict) n kp rest
  lnStep : ∃ restLen : List AnnStmt, AnnStmt.eraseList restLen = ifSwitchList.drop 130 ∧
    ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      Len.LnLenStep ctx strict (ctx.contracts strict) n kp restLen

/-- Every arm outside the owner's list. -/
theorem if_others {ctx : IfCtx} {strict : Bool}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true) (hdg : HdDictGap ctx)
    (ha : IfOpenArms ctx strict) :
    ∀ v i, (v, i) ∈ ifCaseTbl → v ∉ ifMineVals → IfArmOK ctx strict (ifSwitchList.drop (i + 1)) v := by
  obtain ⟨rest, hrr, hnor, hcl⟩ := ha.cl
  obtain ⟨restLen, hrl, hln⟩ := ha.lnStep
  intro v i hv hnm
  simp only [ifCaseTbl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | exact (hnm (by decide)).elim
    | exact hda_head hbud | exact hda_flags hbud | exact hda_time hbud | exact hda_os hbud
    | exact hda_exlen hbud | exact hda_extra hbud | exact hda_name hbud | exact hda_comment hbud
    | exact hda_hcrc hbud | exact hda_dictid hbud hdg | exact hda_dict hbud hdg
    | exact hda_check hbud | exact hda_length hbud
    | exact hda_head | exact hda_flags | exact hda_time | exact hda_os | exact hda_exlen
    | exact hda_extra | exact hda_name | exact hda_comment | exact hda_dictid hdg | exact hda_dict hdg
    | exact hda_check | exact hda_length
    | exact Tbl.tla_lenlens_G40 hbud ha.g40 hrr hnor hcl | exact Len.lna_len_ hrl hln | exact Len.lna_lit
    | exact ha.codelens | exact ha.len | exact ha.lenext | exact ha.dist | exact ha.distext
    | exact ha.match_

/-- The loop gaps other than the arms. -/
structure IfOpenGaps (ctx : IfCtx) (strict : Bool) : Prop where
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
    ∀ s rv sf sv m' os' mF, IfCore ctx rv (restoreFields rv sf) sv s → IfRetOk ctx rv →
      InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw → IfMsgOk ctx s.mem →
      IfRestored ctx rv s.mem → IfLeaveFacts ctx rv (restoreFields rv sf) s.mem →
      IfWinCond ctx rv (restoreFields rv sf) →
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 0) m' os' →
      ctx.iw.win? = none →
      (∃ m1 m2, MemMutRange m' m1 ctx.sb (ctx.soff.toInt.toNat + 16) (ctx.soff.toInt.toNat + 16 + 8) ∧
        MemMutRange m1 m2 ctx.sb (ctx.soff.toInt.toNat + 40) (ctx.soff.toInt.toNat + 40 + 8) ∧
        MemMutRange m2 mF ctx.iw.stBid 48 (48 + 8)) →
      ∀ J : SymState → Prop,
        (∀ m'', IfPostQ ctx rv m'' os' ∨ IfPostDirect ctx kp rv m'' os' → J (ifTailSt ctx rv m'' os')) →
        vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32)
          { ifLeaveK kp.onReturn with normal := J } (ifTailSt ctx rv mF os') ((ifLeaveAnn.drop 7).take 2)
  len : ∃ tl : List AnnStmt, AnnStmt.eraseList tl = ifSwitchList.drop 103 ∧
    (∀ lbl, AnnStmt.annHasLabelList lbl tl = false) ∧
    (∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      IfLenlensStep ctx strict (ctx.contracts strict) n kp tl)
  dict : HdDictGap ctx

/-- **`inflate()` call spec** against `InflatePreG` / `FrozenInflatePostLG`. -/
noncomputable def inflateSpecG {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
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
    (harms : ∀ (ctx : IfCtx) (strict : Bool), IfOpenArms ctx strict)
    (hgaps : ∀ (ctx : IfCtx) (strict : Bool), IfOpenGaps ctx strict)
    (hpost_ext : ∀ m0' os0' args rv m1 m2 os', m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      FrozenInflatePostLG prog gEnv m0 os0 m0' os0' args rv m1 os' →
      FrozenInflatePostLG prog gEnv m0 os0 m0' os0' args rv m2 os')
    (hpost_stack : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} (bs : List BlockId),
      m_clean.nextBlock ≤ m.nextBlock →
      (∀ b ∈ bs, m_clean.blocks b = none) →
      (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) →
      (∀ b ∈ bs, b < m.nextBlock) →
      (∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack) →
      InflatePreG prog gEnv m0 os0 m_clean os args →
      FrozenInflatePostLG prog gEnv m0 os0 m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧
      (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
        ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack))
    (hpost_drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val}
      (bs : List BlockId),
      m_clean.nextBlock ≤ m.nextBlock →
      (∀ b ∈ bs, m_clean.blocks b = none) →
      (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) →
      (∀ b ∈ bs, b < m.nextBlock) →
      (∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack) →
      InflatePreG prog gEnv m0 os0 m_clean os args →
      FrozenInflatePostLG prog gEnv m0 os0 m os args rv m_after os' →
      FrozenInflatePostLG prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os') :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) inflateTU_fn_inflate
      (InflatePreG prog gEnv m0 os0) (FrozenInflatePostLG prog gEnv m0 os0) :=
  inflateSpec h hpost_ext (@fun _ _ _ _ bs => ifpm_pre_mono bs) @hpost_stack @hpost_drop
    (if_afterDecls h isc upd fixed table fast (fun ctx strict hbud =>
      ⟨(hgaps ctx strict).gS, (hgaps ctx strict).gU, (hgaps ctx strict).gUf, (hgaps ctx strict).dir,
        (hgaps ctx strict).len, if_others hbud (hgaps ctx strict).dict (harms ctx strict)⟩))

end Zlib.Proof.InflateMain
