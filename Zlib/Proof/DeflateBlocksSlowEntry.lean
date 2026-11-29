import Zlib.Proof.DeflateBlocksSlowS
import Zlib.Proof.DeflateBlocksCallees

/-!
# `deflate_slow`: the loop-entry obligation (`Zlib.Proof.DeflateBlocksSlowEntry`)

`SlowLazyExtra` follows from `DeflateStateInv` (`slowLazyExtra_of_inv`); what remains of
`SlowEntryObl` is the head bound at entry (`SlowEntryHeadObl`, i.e. M11).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem slowLazyExtra_of_inv {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m strmPtr dw) : SlowLazyExtra tags m dw := by
  intro ma ml ms ss look wsize hma hml hms hss hlk hws
  rcases hinv with ⟨hcore, ⟨_, _, hmatch⟩, _, _⟩
  rcases hcore.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, wsS, _, _, _, r2, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    bsS, mlS, _, maS, ssS, msS, lkS, _, _, _, _, _, insS, _, _, _,
    q1, q2, _, q4, q5, q6, q7, _, _, _, _, _, q13, _, _, _, _, _, _, _, _, c7, c8, _, _, _, c12, _⟩
  rcases hcore.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lastFlush, level, strategy, _, _, _, r3, r5, _, _, r6, _, _⟩
  have e1 : maS = ma := Option.some.inj (q4.symm.trans hma)
  have e2 : mlS = ml := Option.some.inj (q2.symm.trans hml)
  have e3 : msS = ms := Option.some.inj (q6.symm.trans hms)
  have e4 : ssS = ss := Option.some.inj (q5.symm.trans hss)
  have e5 : wsS = wsize := Option.some.inj (r2.symm.trans hws)
  subst e1 e2 e3 e4 e5
  have hm3 := (hmatch mlS maS lkS level strategy lastFlush bsS ssS insS q2 q4 q7 r5 r6 r3 q1 q5 q13).1
  refine ⟨c7, c8, fun h3 => ?_⟩
  have hma1 := (hm3 h3).1
  exact ⟨hma1, (c12 ⟨hma1, h3⟩).1, (c12 ⟨hma1, h3⟩).2⟩

/-- Narrowed: the head bound at loop entry (M11). -/
def SlowEntryHeadObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m os stBid flush, DeflateSlowPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] →
    ∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      FastHeadBound prog.tags m dw

/-- (A2) `SlowEntryHeadObl` (M11 at entry) discharged: the frozen invariant now contains
`DeflateHeadHorizon`, and the slow pre has `0 < level`. -/
theorem dbA2_slowEntryHead_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    SlowEntryHeadObl prog gEnv m0 os0 := by
  intro m os stBid flush hp sb soff dw hst hinv
  obtain ⟨⟨_, sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩, _⟩ := hp
  have e := (List.cons.inj hargs2).1
  subst e hst
  exact dbA2_fhb_of_inv hinv hlvl (by omega)

theorem slowEntryObl_of_head {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hH : SlowEntryHeadObl prog gEnv m0 os0) : SlowEntryObl prog gEnv m0 os0 :=
  fun m os stBid flush hp sb soff dw hst hinv => ⟨slowLazyExtra_of_inv hinv, hH m os stBid flush hp sb soff dw hst hinv⟩

/-- `deflate_slow` with its lazy-match loop invariant; remaining: the entry head bound (M11), one
iteration, and the tail. -/
noncomputable def deflateSlowSpec_closedS2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
   
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hH : SlowEntryHeadObl prog gEnv m0 os0)
    (hbody : SlowBodyVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (htail : SlowTailVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (DeflateSlowPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateSlowSpec_closedS h userExt _ _ _ _ insInv insMeas (slowEntryObl_of_head hH) hbody htail

end Zlib.Proof
