import Zlib.Proof.DeflateBlocksFastM11
import Zlib.Proof.DeflateBlocksSlowTail

/-!
# `deflate_fast` tail with the M11 exit clause (`Zlib.Proof.DeflateBlocksFastTail3`)

Proves `FastTailVCS3`: from a break state with `FastM11At`, the tail establishes `FastBlockPost3`
(frozen post and `FastM11At` at the returned memory). The exit clause does not need head-block or
`hash_size` frames: after `insert = min(strstart, 2)` the strict-head clause of `DeflateStateInv`
(`hv + insert < strstart`) already gives `hv = 0 ∨ hv + 3 ≤ strstart` (`m11_of_insertMin`), and the
callee posts keep `insert`, `strstart`, `level` (`_tr_flush_block`'s unchanged-field list, the
`block_start` write, `flush_pending`'s "all but four fields" frame) and re-establish `DeflateStateInv`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

theorem bs_fields_disjoint :
    internalStateSchema.fields.all (fun f =>
      decide (f.name = "block_start") || decide (f.off + f.sz ≤ 152) || decide (160 ≤ f.off)) = true := by
  decide

theorem bs_field_untouched {fld : String} (hnf : fld ≠ "block_start") :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz, ¬ (152 ≤ fd.off + j ∧ fd.off + j < 152 + 8) := by
  intro fd hmem hname j hj hmod
  subst hname
  have := List.all_eq_true.mp bs_fields_disjoint fd hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with (h | h) | h
  · exact hnf h
  all_goals omega

/-- `insert = min(strstart, 2)` plus the strict-head clause gives the M11 clause. -/
theorem m11_of_insertMin {tags : TypeEnv} {gEnv : Env} {m : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {ss : Nat} {lvl : Int}
    (hinv : DeflateStateInv tags gEnv m (.ptr sb soff) dw)
    (hss : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hins : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "insert" = some (min ss 2))
    (hlvl : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : lvl ≠ 0) :
    M11HeadClause tags m dw := by
  intro ss' look hsize hss' _ hhs i hi
  have e : ss' = ss := Option.some.inj (hss'.symm.trans hss)
  subst e
  rcases hinv with ⟨hcore, _, hstrict, _⟩
  rcases hcore.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, wsize, _, _, _, w2, _⟩
  obtain ⟨matches_, rmt⟩ : ∃ mt, readNatField? tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt := by
    rcases hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, mt, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, rmt, _⟩
    exact ⟨mt, rmt⟩
  obtain ⟨hh1, _⟩ := hstrict lvl matches_ hsize wsize ss' (min ss' 2) hlvl rmt hhs w2 hss hins
  obtain ⟨hv, hrd, hc⟩ := hh1 (Or.inl hlvl0) i hi
  exact ⟨hv, hrd, by omega⟩

/-- `FastM11At` after `FLUSH_BLOCK_ONLY`, from `insert = min(strstart,2)` before it. -/
theorem fastM11At_after_flush {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m m1 m2 m3 : Mem} {os os1 os3 : OSState} {stBid sb soff' : BlockId} {soff : Int64} {soffB : Int64}
    {ss : Nat} {lvl : Int} {args : List Val} {rv : Val}
    (hins : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "insert" = some (min ss 2))
    (hss : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hlvl : readIntField? prog.tags m (.ptr stBid 0) "internal_state" "level" = some lvl) (hlvl0 : lvl ≠ 0)
    (hstrm : readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr soff' soffB))
    (hsbne : soff' ≠ stBid)
    (hargs : args.head? = some (.ptr stBid 0))
    (hT : FrozenTrFlushBlockPost prog gEnv m0 os0 m os args .void m1 os1)
    (hbm : BlkMut m1 m2 stBid (fun i => 152 ≤ i ∧ i < 152 + 8))
    (hstrm2 : readField? prog.tags m2 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hF : FrozenFlushPendingPost prog gEnv m0 os0 m2 os1 [.ptr sb soff] rv m3 os3) :
    FastM11At prog.tags m3 stBid := by
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  rcases hT with ⟨⟨_, _, _, sPtr, bufP, sl', last', strmPtr, sbT, soffT, dwT, hargsT, hsp, hstrmP, hinvT, hinvT1,
    _, _, hfl, _⟩, _⟩
  subst hsp hstrmP hargsT
  simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at hargs
  subst hargs
  -- strm at m, m1, m2 and the identification of the stream pointer
  have hstrmT := hinvT.1.2.2.2.2.2.2.2.1
  have e1 := hstrmT.symm.trans hstrm
  simp only [Option.some.injEq, Val.ptr.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨s1, hs1, _⟩ := hinvT1.1.2.1
  have hun12 : ∀ fld, fld ≠ "block_start" → readField? prog.tags m2 (.ptr dwT.stBid 0) "internal_state" fld =
      readField? prog.tags m1 (.ptr dwT.stBid 0) "internal_state" fld := fun fld hf =>
    hbm.readField?_unchanged hok hcs hs1 (bs_field_untouched hf)
  have e2 := ((hun12 "strm" (by decide)).trans ((hfl "strm" (by decide)).trans hstrmT)).symm.trans hstrm2
  simp only [Option.some.injEq, Val.ptr.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  -- the state pointer of the stream at m2
  have hstate1 := hinvT1.1.2.2.1
  have hstate2 : readField? prog.tags m2 (.ptr sbT soffT) "z_stream_s" "state" =
      readField? prog.tags m1 (.ptr sbT soffT) "z_stream_s" "state" := readField?_congr_block _ (hbm.otherEq _ hsbne)
  rcases hF with ⟨⟨_, _, _, strmPtr', sb', soff'', dw', nO, nO', aO, aO', pd, pd', bv, bv', hargsF, hstrmF,
    hinv2', hinv3', _, _, hint, _⟩, _⟩
  subst hstrmF
  have e0 : Val.ptr sbT soffT = .ptr sb' soff'' := List.head_eq_of_cons_eq hargsF
  simp only [Val.ptr.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  have hst := (hstate2.trans hstate1).symm.trans hinv2'.1.2.2.1
  simp only [Option.some.injEq, Val.ptr.injEq, and_true] at hst
  -- fields at m3
  have hf3 : ∀ fld, fld ∈ (["insert", "strstart", "level"] : List String) →
      readField? prog.tags m3 (.ptr dwT.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dwT.stBid 0) "internal_state" fld := by
    intro fld hm
    rw [hst]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · rw [hint _ (by decide), ← hst, hun12 _ (by decide), hfl _ (by decide)]
    · rw [hint _ (by decide), ← hst, hun12 _ (by decide), hfl _ (by decide)]
    · rw [hint _ (by decide), ← hst, hun12 _ (by decide), hfl _ (by decide)]
  have hins3 : readNatField? prog.tags m3 (.ptr dw'.stBid 0) "internal_state" "insert" = some (min ss 2) := by
    rw [← hst]; unfold readNatField? at hins ⊢; rw [hf3 _ (by decide)]; exact hins
  have hss3 : readNatField? prog.tags m3 (.ptr dw'.stBid 0) "internal_state" "strstart" = some ss := by
    rw [← hst]; unfold readNatField? at hss ⊢; rw [hf3 _ (by decide)]; exact hss
  have hlvl3 : readIntField? prog.tags m3 (.ptr dw'.stBid 0) "internal_state" "level" = some lvl := by
    rw [← hst]; unfold readIntField? at hlvl ⊢; rw [hf3 _ (by decide)]; exact hlvl
  have := fastM11At_of_inv (m11_of_insertMin hinv3' hss3 hins3 hlvl3 hlvl0) hinv3'
  rw [← hst] at this
  exact this

/-- A continuation whose normal / return goals may assume `P` of the memory. -/
def augC (K : ContPost) (P : Mem → Prop) : ContPost :=
  { K with normal := fun s => P s.mem → K.normal s, onReturn := fun rv m os => P m → K.onReturn rv m os }

theorem flushBlockObl_aug {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {K : ContPost} {r : RegEnv} {m : Mem} {os : OSState} {stBid : BlockId} {lastV : Int} {P : Mem → Prop}
    (hO : FlushBlockObl prog gEnv m0 os0 (augC K P) r m os stBid lastV)
    (hP : ∀ (bufPtr : Val) (sl : BitVec IntKind.u64.bits) (m1 : Mem) (os1 : OSState) (m2 : Mem)
        (sb : BlockId) (soff : Int64) (rv : Val) (m3 : Mem) (os3 : OSState),
      FrozenTrFlushBlockPost prog gEnv m0 os0 m os
        [.ptr stBid 0, bufPtr, .int .u64 sl, .int .i32 (BitVec.ofInt 32 lastV)] .void m1 os1 →
      BlkMut m1 m2 stBid (fun i => 152 ≤ i ∧ i < 152 + 8) →
      readField? prog.tags m2 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      FrozenFlushPendingPost prog gEnv m0 os0 m2 os1 [.ptr sb soff] rv m3 os3 → P m3) :
    FlushBlockObl prog gEnv m0 os0 K r m os stBid lastV := by
  obtain ⟨hs_r, hreg1, hreg2, hreg_nm, hreg_fs, hlast, winBid, bs, ss, hbs, hbs0, hlen32, hwin, hss, hwb, hk⟩ := hO
  refine ⟨hs_r, hreg1, hreg2, hreg_nm, hreg_fs, hlast, winBid, bs, ss, hbs, hbs0, hlen32, hwin, hss, hwb,
    fun bufPtr sl hb hsl => ?_⟩
  obtain ⟨hpre, hpost⟩ := hk bufPtr sl hb hsl
  refine ⟨hpre, fun m1 os1 hp => ?_⟩
  obtain ⟨sblk1, sb, soff, a1, a2, a3, a4, a5, hk2⟩ := hpost m1 os1 hp
  refine ⟨sblk1, sb, soff, a1, a2, a3, a4, a5, fun m2 hbm hrd => ?_⟩
  obtain ⟨b1, b2, hk3⟩ := hk2 m2 hbm hrd
  refine ⟨b1, b2, fun rv m3 os3 hp3 => ?_⟩
  obtain ⟨aO, c1, c2, c3, c4, hN, hN0, hR0, hR2⟩ := hk3 rv m3 os3 hp3
  have hPm := hP bufPtr sl m1 os1 m2 sb soff rv m3 os3 hp hbm b1 hp3
  exact ⟨aO, c1, c2, c3, c4, fun x => hN x hPm, fun a b pdv c d => hN0 a b pdv c d hPm,
    fun a b => hR0 a b hPm, fun a b => hR2 a b hPm⟩


theorem post3_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m' : Mem} {os os' : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {rv : Val}
    (hp : FrozenDeflateBlockPost prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] rv m' os')
    (hM : FastM11At prog.tags m' stBid) :
    FastBlockPost3 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] rv m' os' := by
  refine ⟨hp, fun st fl ha => ?_⟩
  have e := (List.cons.inj ha).1
  injection e with e1 _
  subst e1
  exact hM

theorem fastM11At_of_post {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m' : Mem} {os os' : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {rv : Val} {ss : Nat} {lvl : Int}
    (hp : FrozenDeflateBlockPost prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] rv m' os')
    (hins : readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "insert" = some (min ss 2))
    (hss : readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hlvl : readIntField? prog.tags m' (.ptr stBid 0) "internal_state" "level" = some lvl) (hlvl0 : lvl ≠ 0) :
    FastM11At prog.tags m' stBid := by
  rcases hp with ⟨⟨_, _, sPtr, fl', strmPtr, sb, soff, dw, _, _, _, _, _, _, _, _, _, _, _, _, hargs, hsp, hstrmp,
    _, _, _, hinv', _⟩, _⟩
  subst hsp hstrmp
  have e := (List.cons.inj hargs).1
  injection e with e1 _
  subst e1
  exact fastM11At_of_inv (m11_of_insertMin hinv' hss hins hlvl hlvl0) hinv'

theorem fastTailVCM3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hG : FastTailGlueM prog gEnv m0 os0)
    (K : ContPost) (s0 s2 : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (hl1 : s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hl2 : s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32))
    (hr0 : s0.regs = fastRegs0S stBid flush) (hs0 : s0.stack = [])
    (hbrk : HuffBreakStateS fastScratch prog gEnv m0 os0 s0 s2)
    (hM11 : ∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv s2.mem (.ptr sb soff) dw →
      M11HeadClause prog.tags s2.mem dw)
    (hR3 : ∀ rv m' os', FastBlockPost3 prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') :
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s2 (fastTailS prog gEnv m0 os0 insInv insMeas) := by
  obtain ⟨r, stk, m, os⟩ := s2
  have hstk : stk = [] := hbrk.2.1.trans hs0
  subst hstk
  have hregs := hbrk.2.2.1
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hf_r : r.lookup "flush" = some (.int .i32 flush, .int .i32) := (hregs "flush" (by decide)).trans hl2
  have hn_fd : r.lookup "finish_done" = none := by rw [hregs _ (by decide), hr0]; rfl
  have hn_bd : r.lookup "block_done" = none := by rw [hregs _ (by decide), hr0]; rfl
  obtain ⟨sblk, ssq, hsb, hrw, hsz, hal, hssq, hss32, hk⟩ := hG s0 r m os stBid flush hl1 hl2 hr0 hs0 hbrk hM11
  have hok0 := internalStateLayoutOK_of_init h
  obtain ⟨_, r_ss⟩ := readField?_u32_of_readNatField?_bl hok0 rfl (by deflate_schema_field_tac) rfl hssq
  have hcs0 := internalStateSchemaComplete_of_init h
  -- break-state facts: level, stream pointer
  obtain ⟨_, _, _, stB, fl, sbB, soffB, hlS, _, hpre, _⟩ := hbrk
  rw [hl1] at hlS
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hlS
  subst hlS
  rcases hpre with ⟨⟨⟨_, sPtr, flp, strmPtr, sbI, soffI, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _, _, _, _, _, _, hsbI, _⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have hsb' := hsbI
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hstrmI := hinv.1.2.2.2.2.2.2.2.1
  rw [show fastTailS prog gEnv m0 os0 insInv insMeas =
      fastTail0S prog gEnv m0 os0 insInv insMeas :: huffTailRest prog gEnv m0 os0 from rfl,
    huffTailRest_shapeF, vcStmtListGen_cons_mk, fastTail0_shape, vcStmtGen_expr_mk]
  refine vc_insertMin h hs_r r_ss hss32 hsb hrw hsz hal (fun m' hbm hrd => ?_)
  obtain ⟨hfin, hnfin⟩ := hk m' hbm hrd
  have hun : ∀ fld, fld ≠ "insert" → readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    hbm.readField?_unchanged hok0 hcs0 hsb (insert_field_untouched hf)
  have hins' := readNatField?_of_readVal_u32_bl hok0 (fld := "insert")
    (fd := ⟨"insert", 5932, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hrd (by omega)
  have hss' : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "strstart" = some ssq := by
    unfold readNatField? at hssq ⊢; rw [hun _ (by decide)]; exact hssq
  have hlvl' : readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "level" = some lvl := by
    unfold readIntField? at hlvl ⊢; rw [hun _ (by decide)]; exact hlvl
  have hstrm' := (hun "strm" (by decide)).trans hstrmI
  have hPfl : ∀ (bufPtr : Val) (sl : BitVec IntKind.u64.bits) (m1 : Mem) (os1 : OSState) (m2 : Mem)
      (sb : BlockId) (soff : Int64) (rv : Val) (m3 : Mem) (os3 : OSState) (lastV : Int),
      FrozenTrFlushBlockPost prog gEnv m0 os0 m' os
        [.ptr dw.stBid 0, bufPtr, .int .u64 sl, .int .i32 (BitVec.ofInt 32 lastV)] .void m1 os1 →
      BlkMut m1 m2 dw.stBid (fun i => 152 ≤ i ∧ i < 152 + 8) →
      readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      FrozenFlushPendingPost prog gEnv m0 os0 m2 os1 [.ptr sb soff] rv m3 os3 →
      FastM11At prog.tags m3 dw.stBid :=
    fun _ _ _ _ _ _ _ _ _ _ _ hT hbm2 hs2 hF =>
      fastM11At_after_flush h hins' hss' hlvl' (by omega) hstrm' hsb'.1 rfl hT hbm2 hs2 hF
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk, hf_r, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
  rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [i32_rt_bl]
  by_cases hf4 : valIntNum .i32 flush = 4
  · rw [cmpOrd_eq_true (by rw [hf4]; decide)]
    refine vcBranch_one_fb ?_
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
    refine flushBlock_vc h (flushBlockObl_aug (P := fun mm => FastM11At prog.tags mm dw.stBid)
      (hfin hf4 _ (fun m3 os3 hp hM3 => ?_) (fun rv m3 os3 hp hM3 => hR3 rv m3 os3 (post3_of hp hM3)))
      (fun a b c d e f g i j k hT hbm2 hs2 hF => hPfl a b c d e f g i j k 1 hT hbm2 hs2 hF))
    try dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
    refine vcExprR_var_enum h.base hn_fd rfl (by decide)
      enumConst_finish_done ?_
    simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
    refine vcCast_of_pure (rv := .int .u32 3) rfl ?_
    simp only [SymState.exitFn_of_stack_nil]
    exact hR3 _ _ _ (post3_of hp hM3)
  · rw [cmpOrd_eq_false (by rw [show valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 4) = 4 from by decide]; exact hf4)]
    refine vcBranch_zero_fb ?_
    obtain ⟨sn, hsn, hsn1, hsn0⟩ := hnfin hf4
    have hok := internalStateLayoutOK_of_init h
    obtain ⟨hsn32, hsn_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hsn
    try dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
    refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hsn_rf ?_
    by_cases hz : sn = 0
    · subst hz
      unfold vcBranch vcTruthy
      refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
      try dsimp only
      rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
      refine vcExprR_var_enum h.base hn_bd rfl (by decide)
        enumConst_block_done ?_
      simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
      refine vcCast_of_pure (rv := .int .u32 1) rfl ?_
      simp only [SymState.exitFn_of_stack_nil]
      exact hR3 _ _ _ (post3_of (hsn0 rfl) (fastM11At_of_post (hsn0 rfl) hins' hss' hlvl' (by omega)))
    · unfold vcBranch vcTruthy
      refine ⟨fun _ => ?_, fun hc => False.elim (hc ?_)⟩
      · refine flushBlock_vc h (flushBlockObl_aug (P := fun mm => FastM11At prog.tags mm dw.stBid)
          (hsn1 hz _ (fun m3 os3 hp hM3 => ?_) (fun rv m3 os3 hp hM3 => hR3 rv m3 os3 (post3_of hp hM3)))
          (fun a b c d e f g i j k hT hbm2 hs2 hF => hPfl a b c d e f g i j k 0 hT hbm2 hs2 hF))
        try dsimp only
        rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
        refine vcExprR_var_enum h.base hn_bd rfl (by decide)
          enumConst_block_done ?_
        simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
        refine vcCast_of_pure (rv := .int .u32 1) rfl ?_
        simp only [SymState.exitFn_of_stack_nil]
        exact hR3 _ _ _ (post3_of hp hM3)
      · intro hc0
        apply hz
        have := congrArg BitVec.toNat hc0
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsn32] at this
        omega




theorem fastTailVCS3_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    FastTailVCS3 prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 s2 stBid flush hl1 hl2 hr0 hs0 hbrk hM hR3
  exact fastTailVCM3 h userExt ffw ftfb ffp flm
    (fastTailGlue_of_finishM h (fastFinishObl_of_emptyS h (fastFinishEmptyObl_holdsS h)))
    K s0 s2 stBid flush hl1 hl2 hr0 hs0 hbrk
    (fun sb soff dw hst hinv => by subst hst; exact fastM11At_inv hM hinv) hR3

/-- `deflate_fast` with the M11 clause in its precondition and RE-ESTABLISHED at every exit
(`FastBlockPost3`); the tail is proved, one loop iteration (`FastBodyVCS3`) remains. -/
noncomputable def deflateFastSpecM11_2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hbody : FastBodyVCS3 prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre3 prog gEnv m0 os0) (FastBlockPost3 prog gEnv m0 os0) :=
  deflateFastSpecM11 h userExt hHdrSmall insInv insMeas hbody (fastTailVCS3_of h userExt _ _ _ _ insInv insMeas)

end Zlib.Proof
