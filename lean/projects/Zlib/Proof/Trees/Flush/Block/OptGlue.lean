import Zlib.Proof.Trees.Flush.Block.Opt

/-!
# `_tr_flush_block` stage (ii): the join `TfbJ0pos` and `TfbProPosTailObl` (`Zlib.Proof.TreesFlushBlockOptGlue`)
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup

theorem tfb_readField_of_readVal {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {st : BlockId}
    {fld : String} {fd : FieldDesc} {k : IntKind} {v : Val}
    (hfd : internalStateSchema.field? fld = some fd) (hku : fd.ty.unqual = .int k)
    (hrv : Sem.readVal prog.tags m st (Int64.ofNat fd.off) (.int k) = some v) :
    readField? prog.tags m (.ptr st 0) "internal_state" fld = some v := by
  unfold readField?
  have hfl : fieldLayout? prog.tags (.structTy "internal_state") fld = some (fd.off, fd.ty) := by
    change fieldLayout? prog.tags internalStateSchema.ty fld = some (fd.off, fd.ty)
    rw [h.prog_tags_eq, ← (StructSchema.field?_mem hfd).2]
    exact internalStateLayoutOK.fieldLayoutSome fd (StructSchema.field?_mem hfd).1
  simp only [hfl, bind, Option.bind]
  have hoff_eq : Int64.ofInt ((0 : Int64).toInt + (fd.off : Int)) = Int64.ofNat fd.off := by
    rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]; exact int64_ofInt_natCast_b fd.off
  rw [hoff_eq]
  unfold Sem.readVal at hrv ⊢; rw [hku]; exact hrv

theorem tfb_strategy_lo : ∀ f ∈ internalStateSchema.fields, f.name = "strategy" → f.off + f.sz ≤ 212 := by
  decide

theorem tfb_strategy_unchanged {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m m' : Mem} {st : BlockId} {s0 : Block} {P : Nat → Prop}
    (hs0 : m.blocks st = some s0) (hbm : BlkMut m m' st P) (hP : ∀ i, P i → 212 ≤ i) :
    readField? prog.tags m' (.ptr st 0) "internal_state" "strategy" =
      readField? prog.tags m (.ptr st 0) "internal_state" "strategy" :=
  hbm.readField?_unchanged (internalStateLayoutOK_of_init h)
    (h.base.prog_tags_eq ▸ internalStateSchemaComplete) hs0
    (fun fd hfd hn j hj hp => by have := tfb_strategy_lo fd hfd hn; have := hP _ hp; omega)

/-- Join after the `level > 0` prologue branch. -/
def TfbJ0pos (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : TfbJoin :=
  fun m os dw bufPtr storedLen last s =>
    ∃ (sb : BlockId) (soff : Int64) (dwI : DeflateWitness) (m1 m2 m3 m4 : Mem) (bv : BV32)
      (litBuf n : Nat) (pblk : Block) (ol sl : BV64) (stg : BV32) (olb : BV64),
      dwI.stBid = dw.stBid ∧ DeflateStateInv prog.tags gEnv m (.ptr sb soff) dwI ∧
      TfbDtEff prog.tags m m1 sb soff ∧ TfbSymFacts prog.tags m1 dwI litBuf n pblk ∧
      BuildTreePost prog m1 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.lit.descOff)] .void m2 os ∧
      BuildTreePost prog m2 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.dist.descOff)] .void m3 os ∧
      TreesBlTree.BuildBlTreePost prog gEnv m0 os0 m3 os [.ptr dw.stBid 0] (.int .i32 bv) m4 os ∧
      readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "opt_len" = some (.int .u64 ol) ∧
      readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "static_len" = some (.int .u64 sl) ∧
      readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "strategy" = some (.int .i32 stg) ∧
      (olb = tfbLenb sl ∨ olb = tfbLenb ol) ∧
      ((tfbLenb sl).toNat ≤ (tfbLenb ol).toNat ∨ stg.toInt = 4 → olb = tfbLenb sl) ∧
      (¬((tfbLenb sl).toNat ≤ (tfbLenb ol).toNat ∨ stg.toInt = 4) → olb = tfbLenb ol) ∧
      (∃ lvl, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl ∧ 0 < lvl) ∧
      s = { regs := tfbRegsMin dw.stBid bufPtr storedLen last bv olb (tfbLenb sl), stack := [], mem := m4, os := os }

theorem tfb_proPosTail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    TfbProPosTailObl h userExt (TfbJ0pos prog gEnv m0 os0) := by
  intro m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk hpre hlv hst hinv heff hsym
    hpostL hpostD hpostBl
  have hpbl := hpostBl
  rcases hpbl with ⟨_, _, stB, _, _, _, _, _, _, _, _, harg, _, _, _, _, _, _, _, _, _, hbmBl, _, _, _, _,
    hopt', hstat', _⟩
  injection harg with e1; injection e1 with e1'; subst e1'
  have hol := tfb_readField_of_readVal h fd_opt_len rfl hopt'
  have hsl := tfb_readField_of_readVal h fd_static_len rfl hstat'
  -- `strategy` is unchanged since the entry
  obtain ⟨_, _, _, _, _, _, _, hsb_st, _⟩ := tfb_distinct hinv (by
    rcases hpre with ⟨_, _, _, _, _, _, sb', soff', dw', _, _, _, _, hargs, _, hsp, hstrm, hinv', _, _, _, _,
      hsb_own, _⟩
    subst hsp hstrm
    obtain ⟨es, ed⟩ := tfb_inv_unique hinv' hinv ((tfb_args_head hargs.symm).trans hst.symm)
    injection es with e1 e2; subst e1 e2 ed; exact hsb_own)
  have heff' := heff
  obtain ⟨⟨P, hbm1, _⟩, _⟩ := heff'
  have hst1 : m1.blocks dwI.stBid = m.blocks dwI.stBid := hbm1.otherEq _ (fun e => hsb_st e.symm)
  obtain ⟨sblk1, hsblk1, _, _, _, _⟩ := tfb_stblk h hinv hst1
  obtain ⟨hbmL, _⟩ := tfb_btPost_facts hpostL
  obtain ⟨hbmD, _⟩ := tfb_btPost_facts hpostD
  rw [← hst] at hbmL hbmD hbmBl
  obtain ⟨sblk2, hsblk2, _, _⟩ := hbmL.blkRel sblk1 hsblk1
  obtain ⟨sblk3, hsblk3, _, _⟩ := hbmD.blkRel sblk2 hsblk2
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, s0, _, _, _, _, _, _, _, h5, _, _⟩
  obtain ⟨_, _, hrv5⟩ := readVal_i32_of_readIntField?_schema (internalStateLayoutOK_of_init h) rfl fd_strategy rfl h5
  have hfl := (internalStateLayoutOK_of_init h).fieldLayoutSome _ (StructSchema.field?_mem fd_strategy).1
  rw [show internalStateSchema.ty = .structTy "internal_state" from rfl] at hfl
  have hstg0 : readField? prog.tags m (.ptr dwI.stBid 0) "internal_state" "strategy" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits s0)) := by
    unfold readField?; simp only [hfl, bind, Option.bind]; exact hrv5
  have hge212L : ∀ i, BuildTreeModByte .lit i → 212 ≤ i := by
    intro i hi; dsimp only [BuildTreeModByte, TreeKind.treeOff, TreeKind.descOff, TreeKind.treeCap, TreeKind.elems] at hi
    omega
  have hge212D : ∀ i, BuildTreeModByte .dist i → 212 ≤ i := by
    intro i hi; dsimp only [BuildTreeModByte, TreeKind.treeOff, TreeKind.descOff, TreeKind.treeCap, TreeKind.elems] at hi
    omega
  have hstg : readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "strategy" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits s0)) := by
    rw [← hst]
    refine (tfb_strategy_unchanged h hsblk3 hbmBl (fun i hi => ?_)).trans
      ((tfb_strategy_unchanged h hsblk2 hbmD hge212D).trans
        ((tfb_strategy_unchanged h hsblk1 hbmL hge212L).trans
          ((readField?_congr_block prog.tags hst1).trans hstg0)))
    dsimp only [TreesBlTree.BuildBlTreeModByte, BuildTreeModByte, TreeKind.treeOff, TreeKind.descOff,
      TreeKind.treeCap, TreeKind.elems] at hi
    omega
  exact tfb_tail3_vc h userExt _ hol hsl hstg (fun olb h1 h2 h3 =>
    ⟨sb, soff, dwI, m1, m2, m3, m4, bv, litBuf, n, pblk, _, _, _, olb, hst, hinv, heff, hsym,
      hpostL, hpostD, hpostBl, hol, hsl, hstg, h1, h2, h3, hlv, rfl⟩)

end Zlib.Proof.TreesFlushBlock
