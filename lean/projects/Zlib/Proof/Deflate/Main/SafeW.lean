import Zlib.Proof.Deflate.Main.Top
import Zlib.Proof.Deflate.Main.DispBody
import Zlib.Proof.Deflate.Main.Init.Ret
import Zlib.Proof.Deflate.Main.DBPre

/-!
# `deflate()` — `DeflateSafeOblW.extra` from the frozen precondition (`Zlib.Proof.DeflateMainSafeW`)

Newest top-level theorems: `deflateSpecW_of_tail27` / `deflate_safe_of_tail27` (this file). Remaining named
hypotheses: `DMInitExitsB` (`DeflateMainInitRet`: INIT_STATE return and fall-through, only in the case that the
leading block flushed), `DMGzStates`, `DMTrailer` (second agent), `DMDBCall` (block-function call), `DMDBRet` (need_more /
finish_started return), `DMDBDone` (block_done then-block), `DMDBFinDone` (finish_done → `DMTrlPre`)
(`DeflateMainDispBody`), `DeflateSafeOblW2` (`preImp`,
`postImp`, `lfRange`, `m11`).

The slack and `pending_out` parts of `DMExtraRest` follow from `DeflatePre` (its `DeflateRestSlack` conjunct) and
`DeflateStateInv`; only the `last_flush` range and the local M11 clause stay as obligations.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- Narrowed `ZlibInv` bridge: `preImp`, `postImp`, the `last_flush` range, and M11. -/
structure DeflateSafeOblW2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userWrite : BlockSet) :
    Prop extends DeflateSafeObl prog gEnv m0 os0 userWrite where
  lfRange : ∀ v owned m os args,
    ZlibInv prog gEnv m0 os0 v owned m os →
    deflate_contract.pre prog.tags owned v m args →
    Zlib.Spec.ArgsWellTyped prog deflate_contract.paramTys false args →
    ∀ sb soff (flush : BitVec IntKind.i32.bits) dw, args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    ∀ lf, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf → -2 ≤ lf ∧ lf ≤ 5
  m11 : ∀ v owned m os args,
    ZlibInv prog gEnv m0 os0 v owned m os →
    deflate_contract.pre prog.tags owned v m args →
    Zlib.Spec.ArgsWellTyped prog deflate_contract.paramTys false args →
    ∀ sb soff (flush : BitVec IntKind.i32.bits) dw, args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    ∀ lvl mt, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt →
      (lvl ≠ 0 ∨ mt = 0) → dmM11HeadClause prog.tags m dw

theorem DeflateSafeOblW2.toW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    (o : DeflateSafeOblW2 prog gEnv m0 os0 userWrite) : DeflateSafeOblW prog gEnv m0 os0 userWrite where
  preImp := o.preImp
  postImp := o.postImp
  extra := fun v owned m os args hi hc hw => by
    have hpre := o.preImp v owned m os args hi hc hw
    refine ⟨fun sb soff flush dw ha hinv sn se ss bs lvl bv r1 r2 r3 r4 r5 r6 => ?_,
      o.lfRange v owned m os args hi hc hw, fun sb soff flush dw ha hinv hp => ?_,
      o.m11 v owned m os args hi hc hw⟩
    · subst ha
      exact dm_slack_st6 hinv (dm_pre_slack hpre hinv) sn se ss bs lvl bv r1 r2 r3 r4 r5 r6
    · obtain ⟨lb, pbs, pOut, pd, _, _, _, _, _, _, _, _, _, r1, r2, _, r4, r5, _, _, _, _, _, _, _, _, _, k1, _, k3, _,
        _, _, _, _, k9, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have epd : pd = 0 := by rw [hp] at r5; exact (Option.some.inj r5).symm
      have epo : pOut = 0 := k9 epd
      subst epo; simpa using r4

end Zlib.Proof
