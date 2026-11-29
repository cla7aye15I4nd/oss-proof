import Zlib.Proof.DeflateBlocksFinishW
import Zlib.Proof.DeflateBlocksRleDistGlue

/-!
# Bridge to the consolidated frozen block pre/post (`Zlib.Proof.DeflateBlocksFrozenBridge`)

The chain is proved against the pre-merge block predicates (`dbA1_…O`, `DeflateFastPre2`). The frozen
`DeflateFastPre` (`DeflateBlockPre` now ends with `DeflateRestSlack ∧ last_flush ≠ -2`) implies
`DeflateFastPre2` (the local `DeflateBlockLoopExtra` = `last_flush ≠ -2` + slack I1 + I2), and the
pre-merge post plus `DeflateRestSlack` at the exit memory is the frozen `FrozenDeflateBlockPost`.
The remaining obligation is the exit slack, `dbA1_ExitSlackObl`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- Generic conversion of a frozen call spec along a stronger pre and a post implication. -/
noncomputable def dbA1_FrozenCallSpec_convert {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {fn : FnDef}
    {Pre1 Pre2 : Mem → OSState → List Val → Prop} {Post1 Post2 : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (f : FrozenCallSpec prog cfg ext fn Pre1 Post1)
    (hpre : ∀ m os args, Pre2 m os args → Pre1 m os args)
    (hpost : ∀ m os args rv m' os', Pre2 m os args → Post1 m os args rv m' os' → Post2 m os args rv m' os')
    (hmono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → Pre2 m_clean os args → Pre2 m os args)
    (hstack : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → Pre2 m_clean os args → Post2 m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧
      (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack → ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack))
    (hdrop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → Pre2 m_clean os args → Post2 m os args rv m_after os' →
      Post2 m_clean os args rv (dropBlks m_after bs) os') :
    FrozenCallSpec prog cfg ext fn Pre2 Post2 :=
  { spec := {
      sym := f.spec.sym, paramTys := f.spec.paramTys, retTy := f.spec.retTy, variadic := f.spec.variadic,
      pre := Pre2, post := Post2,
      pre_mono := fun bs h1 h2 h3 h4 h5 hp => hmono ⟨h1, h2, h3, h4, h5⟩ hp,
      post_stack := fun bs h1 h2 h3 h4 h5 hp hq => hstack ⟨h1, h2, h3, h4, h5⟩ hp hq,
      post_drop := fun bs h1 h2 h3 h4 h5 hp hq => hdrop ⟨h1, h2, h3, h4, h5⟩ hp hq,
      sound := fun hd hs hp hco hpre' hcont => f.spec.sound hd hs hp hco
        (by rw [f.pre_eq]; exact hpre _ _ _ hpre')
        fun rv m' os' hpo => hcont rv m' os' (hpost _ _ _ _ _ _ hpre' (by rw [← f.post_eq]; exact hpo)),
      sound_safe := fun hd hs hp hco hpre' hcont => f.spec.sound_safe hd hs hp hco
        (by rw [f.pre_eq]; exact hpre _ _ _ hpre')
        fun rv m' os' hpo => hcont rv m' os' (hpost _ _ _ _ _ _ hpre' (by rw [← f.post_eq]; exact hpo)) },
    sym_eq := f.sym_eq, paramTys_eq := f.paramTys_eq, retTy_eq := f.retTy_eq, variadic_eq := f.variadic_eq,
    pre_eq := rfl, post_eq := rfl }

theorem dbA1_slack_stBid {tags : TypeEnv} {m : Mem} {dw dw' : DeflateWitness} (he : dw.stBid = dw'.stBid)
    (h : DeflateRestSlack tags m dw) : DeflateRestSlack tags m dw' := by
  unfold DeflateRestSlack at *; rw [← he]; exact h

/-- The frozen pre implies the local `DeflateFastPre2`. -/
theorem dbA1_fastPre2_of_frozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val}
    (hp : DeflateFastPre prog gEnv m0 os0 m os args) : DeflateFastPre2 prog gEnv m0 os0 m os args := by
  rcases hp with ⟨⟨hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, a1, a2, a3, a4, a5, a6, a7, a8, a9,
      a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, hslk, hlf⟩,
      sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩
  subst a2 a3
  have hinv := a7
  have esP := (List.cons.inj (a1.symm.trans hargs2)).1
  subst esP
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8,
    w9, w10, w11, w12, w13, w14, w15, _hh,
    bsS, mlS, pmS, maS, ssS, msS, lkS, plS, mcS, mlzS, gmS, nmS, insS, slS, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, wb, wbytes⟩
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lfS, level, _, _, _, _, r3, r5, _⟩
  obtain ⟨stS, rst, _⟩ := hinv.1.2.2.2.2.2.2.2.2.1
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, snP, seP, _, _, _, _, bv, _, _,
    _, _, _, _, _, _, rP7, rP8, _, _, _, _, r13, _⟩
  refine ⟨⟨⟨hlib, _, flush, _, sb, soff, dw, nI, nO, aI, aO, a1, rfl, rfl, a4, a5, a6, a7, a8, a9, a10, a11,
      a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25⟩, _, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩,
    dw.stBid, flush, a1, hlf, fun sn se h1 h2 => ?_, fun ss bs sn se h1 h2 h3 h4 => ?_, fun bvv h6 => ?_,
    fun sn ss bs ma pl st lf h1 h2 h3 h4 h5 h7 h8 => ?_⟩
  · exact (hslk sn se ssS bsS level bv maS plS mlS stS lfS h1 h2 q5 q1 r5 r13 q4 q8 q2 rst r3).1
  · have f1 : ssS = ss := Option.some.inj (q5.symm.trans h1)
    have f2 : bsS = bs := Option.some.inj (q1.symm.trans h2)
    subst f1 f2
    have hma0 : maS = 0 := Option.some.inj (q4.symm.trans hma)
    refine ⟨maS, q4, by omega, by omega, ?_⟩
    have := (hslk sn se ssS bsS level bv maS plS mlS stS lfS h3 h4 q5 q1 r5 r13 q4 q8 q2 rst r3).2.1
    omega
  · have e : bvv = bv := Option.some.inj (h6.symm.trans r13)
    subst e
    exact (hslk snP seP ssS bsS level bvv maS plS mlS stS lfS rP7 rP8 q5 q1 r5 r13 q4 q8 q2 rst r3).2.2.2.1
  · obtain ⟨_, _, _, _, i5, i6, i7, i8, i9, i10⟩ :=
      hslk sn seP ss bs level bv ma pl mlS st lf h1 rP8 h2 h3 r5 r13 h4 h5 q2 h7 h8
    have f1 : ssS = ss := Option.some.inj (q5.symm.trans h2)
    have f2 : bsS = bs := Option.some.inj (q1.symm.trans h3)
    have f4 : (0 : Int) = ma := Option.some.inj (hma.symm.trans h4)
    subst f1 f2 f4
    refine ⟨Or.inl rfl, by omega, i5, i6, i7, i8, fun a b ml hml => ?_, i10⟩
    have := Option.some.inj (q2.symm.trans hml); subst this; exact i9 a b

/-- Pre-merge post plus the exit slack is the frozen post. -/
theorem dbA1_frozenPost_of_O {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hpo : dbA1_FrozenBlockPostO prog gEnv m0 os0 m os args rv m' os')
    (_hs : ∀ dw : DeflateWitness, args.head? = some (.ptr dw.stBid 0) → DeflateRestSlack prog.tags m' dw) :
    FrozenDeflateBlockPost prog gEnv m0 os0 m os args rv m' os' := hpo

theorem dbA1_O_of_frozenPost {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hpo : FrozenDeflateBlockPost prog gEnv m0 os0 m os args rv m' os') :
    dbA1_FrozenBlockPostO prog gEnv m0 os0 m os args rv m' os' ∧
      ∀ dw : DeflateWitness, args.head? = some (.ptr dw.stBid 0) → DeflateRestSlack prog.tags m' dw := by
  refine ⟨hpo, fun dw' hd => ?_⟩
  rcases hpo with ⟨⟨hos, hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO',
      look', mav', pend', r, hargs, hsp, hstrm, hret, hr, hinv, hinv', hacc, hmsg, r_ni, r_ai, r_no, r_ao,
      r_ni', r_ai', r_no', r_ao', r_lk', r_mav', r_pd', haI, haO, hni_eq, hni_lt, hno_eq, hno_lt,
      hr13, hr1, hr2, hr23, hr0, htup, hflds, hpres, hfp, hspp, hnhl, hslk⟩, fz⟩
  rw [hargs, hsp] at hd
  simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at hd
  exact dbA1_slack_stBid hd hslk

/-- The chain post strengthened by the exit slack (what each block function must establish to meet the
frozen post). -/
def dbA1_BlockPostOS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  dbA1_FrozenBlockPostO prog gEnv m0 os0 m os args rv m' os' ∧
    ∀ dw : DeflateWitness, args.head? = some (.ptr dw.stBid 0) → DeflateRestSlack prog.tags m' dw

/-- Frozen-typed spec from a chain spec whose post also carries the exit slack. -/
noncomputable def dbA1_toFrozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {fn : FnDef}
    (f : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) fn
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_BlockPostOS prog gEnv m0 os0))
    (hmono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → DeflateFastPre prog gEnv m0 os0 m_clean os args →
      DeflateFastPre prog gEnv m0 os0 m os args) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) fn
      (DeflateFastPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  dbA1_FrozenCallSpec_convert f (fun _ _ _ hp => dbA1_fastPre2_of_frozen hp)
    (fun _ _ _ _ _ _ _ hpo => dbA1_frozenPost_of_O hpo.1 hpo.2)
    hmono
    (fun hslot hp hpo => deflateBlockPost_stack hslot (dbA1_fastPre2_of_frozen hp) (dbA1_O_of_frozenPost hpo).1)
    (fun {m_clean m m_after os os' args rv bs} hslot hp hpo => by
      obtain ⟨hO, hsl⟩ := dbA1_O_of_frozenPost hpo
      refine dbA1_frozenPost_of_O (deflateBlockPost_drop hslot (dbA1_fastPre2_of_frozen hp) hO) (fun dw hd => ?_)
      have hsl' := hsl dw hd
      have hp2 := dbA1_fastPre2_of_frozen hp
      rcases hp2 with ⟨⟨⟨_, sPtr, flush, strmPtr, sb, soff, dw0, _, _, _, _, hargs, hsp, _, _, _, _, hinv0, _⟩, _⟩, _⟩
      rw [hargs, hsp] at hd
      simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at hd
      obtain ⟨s0, hs0, _⟩ := hinv0.1.2.1
      have hnm : dw.stBid ∉ bs := hd ▸ hslot.not_mem_of_some hs0
      exact DeflateRestSlack.congr_block (dropBlks_blocks_not_mem _ _ hnm) hsl')

end Zlib.Proof
