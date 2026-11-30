import Zlib.Proof.Trees.Flush.Block.Windup
import Zlib.Proof.Trees.Flush.Block.Tail

/-!
# `_tr_flush_block` stage (vi) glue (`Zlib.Proof.TreesFlushBlockTailGlue`)

`TfbJ3` (join after the arm choice) and `tfb_htail`: the `htail` obligation of `tfbRest_of_stages`.
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild

theorem tfb_inv_unique {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {strm1 strm2 : Val} {dw1 dw2 : DeflateWitness}
    (h1 : DeflateStateInv tags gEnv m strm1 dw1) (h2 : DeflateStateInv tags gEnv m strm2 dw2)
    (hst : dw1.stBid = dw2.stBid) : strm1 = strm2 ∧ dw1 = dw2 := by
  rcases h1.1 with ⟨_, _, _, _, _, _, _, r_s1, _, _, _, _, hw1, hp1, _⟩
  rcases h2.1 with ⟨_, _, _, _, _, _, _, r_s2, _, _, _, _, hw2, hp2, _⟩
  rcases hw1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, r_w1, _, r_p1, _, _, _, hh1, _⟩
  rcases hw2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, r_w2, _, r_p2, _, _, _, hh2, _⟩
  rcases hh1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_h1, _⟩
  rcases hh2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_h2, _⟩
  rcases hp1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_b1, _⟩
  rcases hp2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_b2, _⟩
  rw [hst] at r_s1 r_w1 r_p1 r_h1 r_b1
  have es : strm1 = strm2 := Option.some.inj (r_s1.symm.trans r_s2)
  have ew : dw1.winBid = dw2.winBid := (Val.ptr.inj (Option.some.inj (r_w1.symm.trans r_w2))).1
  have ep : dw1.prevBid = dw2.prevBid := (Val.ptr.inj (Option.some.inj (r_p1.symm.trans r_p2))).1
  have eh : dw1.headBid = dw2.headBid := (Val.ptr.inj (Option.some.inj (r_h1.symm.trans r_h2))).1
  have eb : dw1.pbufBid = dw2.pbufBid := (Val.ptr.inj (Option.some.inj (r_b1.symm.trans r_b2))).1
  refine ⟨es, ?_⟩
  cases dw1; cases dw2; dsimp only at hst ew ep eh eb; subst hst ew ep eh eb; rfl

theorem tfb_distinct {tags : TypeEnv} {gEnv : Env} {m : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} (hinv : DeflateStateInv tags gEnv m (.ptr sb soff) dw) (hsb : sb ∉ dw.ownedList) :
    dw.winBid ≠ dw.stBid ∧ dw.prevBid ≠ dw.stBid ∧ dw.headBid ≠ dw.stBid ∧ dw.pbufBid ≠ dw.stBid ∧
    dw.winBid ≠ dw.pbufBid ∧ dw.prevBid ≠ dw.pbufBid ∧ dw.headBid ≠ dw.pbufBid ∧
    sb ≠ dw.stBid ∧ sb ≠ dw.pbufBid := by
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at hnd hsb
  exact ⟨fun e => hnd.1.1 e.symm, fun e => hnd.1.2.1 e.symm, fun e => hnd.1.2.2.1 e.symm,
    fun e => hnd.1.2.2.2 e.symm, hnd.2.1.2.2, hnd.2.2.1.2, hnd.2.2.2.1, hsb.1, hsb.2.2.2.2⟩

/-- Join after the arm choice (before `init_block`). -/
def TfbJ3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : TfbJoin :=
  fun m os dw bufPtr storedLen last s =>
    s.stack = [] ∧ s.os = os ∧
    (∃ v1 v2 v3, s.regs = ("max_blindex", v3, .int .i32) :: ("static_lenb", v2, .typedef "ulg" (.int .u64)) ::
        ("opt_lenb", v1, .typedef "ulg" (.int .u64)) :: tfbParamRegs dw.stBid bufPtr storedLen last) ∧
    ∃ sb soff dwI, dwI.stBid = dw.stBid ∧ DeflateStateInv prog.tags gEnv m (.ptr sb soff) dwI ∧
      TfbArmDone prog gEnv m0 os0 m os dwI sb soff s.mem

theorem tfb_htail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    ∀ m os dw bufPtr storedLen last (s : SymState),
      TrFlushBlockPre prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
      TfbJ3 prog gEnv m0 os0 m os dw bufPtr storedLen last s →
      vcStmtListGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
        (tfbK (FrozenTrFlushBlockPost prog gEnv m0 os0 m os
          [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last])) s tfbTail := by
  intro m os dw bufPtr storedLen last s hpre hJ
  rcases hpre with ⟨_, sPtr, bufPtr', storedLen', last', strmPtr, sb', soff', dw', lvl, pend, bv, pbsz,
    hargs, _, hsp, hstrm, hinv', _, hstatus, hlvl, _, hsb_own, hpo, _, _, _, _, hlvl0, _, _⟩
  subst hsp hstrm
  have hst' : dw'.stBid = dw.stBid := tfb_args_head hargs.symm
  rcases s with ⟨r, stk, ms, oss⟩
  rcases hJ with ⟨hstk, hos, ⟨v1, v2, v3, hr⟩, sb, soff, dwI, hstI, hinvI, harm⟩
  dsimp only at hstk hos hr harm
  subst hstk hos hr
  obtain ⟨es, ed⟩ := tfb_inv_unique hinvI hinv' (hstI.trans hst'.symm)
  injection es with e1 e2; subst e1 e2 ed
  have hdw : dwI.stBid = dw.stBid := hstI
  obtain ⟨hwin_st, hprev_st, hhead_st, hpb_st, hwin_pb, hprev_pb, hhead_pb, hsb_st, hsb_pb⟩ :=
    tfb_distinct hinvI hsb_own
  have hlvl_or : ∀ level matches0,
      readIntField? prog.tags m (.ptr dwI.stBid 0) "internal_state" "level" = some level →
      readNatField? prog.tags m (.ptr dwI.stBid 0) "internal_state" "matches" = some matches0 →
      level ≠ 0 ∨ matches0 = 0 := by
    intro level matches0 hl hm
    have hl' : level = lvl := Option.some.inj (hl.symm.trans hlvl)
    subst hl'
    by_cases hle : level ≤ 0
    · exact Or.inr (Option.some.inj (hm.symm.trans (hlvl0 hle).1))
    · exact Or.inl (by omega)
  obtain ⟨s0, s3, hs0, hs3, _, hk3, hp3, hsz3, hba3⟩ := harm.2.1
  rw [← hdw]
  refine tfb_tail_vc h userExt ⟨dwI.stBid, s3, rfl, hs3, hp3, hsz3, hba3⟩ (fun m4 hpost4 => ?_)
  obtain ⟨hdone4, hbits4⟩ := tfb_done_of_init h hwin_st hprev_st hhead_st hpb_st hsb_st harm hpost4
  refine ⟨fun _ => tfb_post_of_done hinvI hstatus hlvl_or hdone4, fun _ => ?_⟩
  obtain ⟨hpre5, hk5⟩ := tfb_done_of_windup h hwin_st hprev_st hhead_st hwin_pb hprev_pb hhead_pb hsb_st hsb_pb
    hinvI hstatus hlvl_or hpo hdone4 hbits4
  exact ⟨hpre5, fun m5 hpost5 => tfb_post_of_done hinvI hstatus hlvl_or (hk5 m5 hpost5)⟩

end Zlib.Proof.TreesFlushBlock
