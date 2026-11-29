import Zlib.Proof.DeflateBlocksRleScan

/-!
# `deflate_fast`: emission / `if (bflush) FLUSH_BLOCK(s, 0)` split (`Zlib.Proof.DeflateBlocksFastRest`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

def fastEmitListS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : List AnnStmt :=
  match fastRest2S prog gEnv m0 os0 insInv insMeas with
  | [a, b, c, _] => [fastS2S prog gEnv m0 os0 insInv insMeas, a, b, c]
  | _ => []

def fastS6S (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match fastRest2S prog gEnv m0 os0 insInv insMeas with
  | [_, _, _, d] => d
  | _ => .nop

theorem fastRest_shapeS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    fastS2S prog gEnv m0 os0 insInv insMeas :: fastRest2S prog gEnv m0 os0 insInv insMeas =
      fastEmitListS prog gEnv m0 os0 insInv insMeas ++ [fastS6S prog gEnv m0 os0 insInv insMeas] := rfl

theorem fastS6_shapeS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    fastS6S prog gEnv m0 os0 insInv insMeas = .ifStmt (.var "bflush") (flushBlockAnn 0) none := rfl

/-- Narrowed obligation: `match_length = 0`, the run-length scan and the match / literal arms. -/
def FastEmitVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0S stBid flush → s0.stack = [] →
    HuffMidS fastScratch prog gEnv m0 os0 s0 n s1 →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      HuffEmittedS fastScratch prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (fastEmitListS prog gEnv m0 os0 insInv insMeas)

/-- Narrowed obligation 1b-ii: the `FLUSH_BLOCK(s, 0)` block when `bflush != 0`. -/
def FastFlushBlockVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (s0 s2 : SymState) (n : Nat) (stBid : BlockId) (flush bfv : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0S stBid flush → s0.stack = [] →
    HuffEmittedS fastScratch prog gEnv m0 os0 s0 n s2 →
    s2.regs.lookup "bflush" = some (.int .i32 bfv, .int .i32) → bfv.toInt ≠ 0 →
    (∀ s3, s3.regs.length = s2.regs.length → s3.stack.length = s2.stack.length →
      blockLoopMeas prog.tags s3 < n →
      blockLoopInvS fastScratch prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s3) s3 → K.normal s3) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → dbK3_GM prog gEnv m0 os0 s0.mem m' stBid →
      K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s2 (flushBlockAnn 0)

theorem fastRestVC_ofS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {ffw : FillWindowSpec2 prog gEnv m0 os0 userExt} {ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt}
    {ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt} {flm : LongestMatchSpecB prog gEnv m0 os0 userExt}
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hE : FastEmitVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (hF : FastFlushBlockVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm) :
    FastRestVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 s1 n stBid flush hl1 hl2 hr0 hs0 hmid hN hR
  rw [fastRest_shapeS]
  refine vcStmtListGen_append (J := fun s2 => s2.regs.length = s1.regs.length ∧
      s2.stack.length = s1.stack.length ∧ HuffEmittedS fastScratch prog gEnv m0 os0 s0 n s2)
    (fun _ => rfl) (fun _ => rfl) (hE _ s0 s1 n stBid flush hl1 hl2 hr0 hs0 hmid
      (fun s2 hl hs he => ⟨hl, hs, he⟩)) ?_
  rintro s2 ⟨hl, hs, he⟩
  obtain ⟨r, stk, m, os⟩ := s2
  rw [vcStmtListGen_singleton_mk, fastS6_shapeS, vcStmtGen_ifStmt_none_mk]
  obtain ⟨hos, hstk, hregs, stBid', flush', bfv, hl1', hl2', hbf, hpre, hcomp, hmeas, hz, hnz, hty, hg⟩ := id he
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  rw [vcExprR_var_mk, hbf, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  unfold vcBranch vcTruthy
  dsimp only
  have key : bfv.toInt = 0 ↔ bfv = 0 := by
    constructor
    · intro h0; apply BitVec.eq_of_toInt_eq; simpa using h0
    · rintro rfl; rfl
  refine ⟨fun hne => hF K s0 _ n stBid flush bfv hl1 hl2 hr0 hs0 he hbf (fun h0 => hne (key.mp h0))
      (fun s3 h1 h2 hm hi => hN s3 (h1.trans hl) (h2.trans hs) hm hi) hR, fun hz0 => ?_⟩
  have hb0 : bfv = 0 := by simpa using hz0
  exact hN _ hl hs hmeas ⟨hos, hstk, hregs, ⟨_, hbf⟩, stBid, flush, hl1, hl2, hz (key.mpr hb0), hcomp, rfl, hty, hg⟩

/-- Narrowed semantic obligation for the in-loop `FLUSH_BLOCK(s, 0)`: from a post-emission state with
`bflush != 0`, the `FLUSH_BLOCK` obligations `FlushBlockObl` hold for the loop continuation. -/
def FastFlushGlueS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (s0 : SymState) (r : RegEnv) (m : Mem) (os : OSState) (n : Nat) (stBid : BlockId)
    (flush bfv : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0S stBid flush → s0.stack = [] →
    HuffEmittedS fastScratch prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os } →
    r.lookup "bflush" = some (.int .i32 bfv, .int .i32) → bfv.toInt ≠ 0 →
    (∀ s3, s3.regs.length = r.length → s3.stack.length = 0 →
      blockLoopMeas prog.tags s3 < n →
      blockLoopInvS fastScratch prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s3) s3 → K.normal s3) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → dbK3_GM prog gEnv m0 os0 s0.mem m' stBid →
      K.onReturn rv m' os') →
    FlushBlockObl prog gEnv m0 os0 K r m os stBid 0

theorem fastFlushBlockVC_of_glueS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (hG : FastFlushGlueS prog gEnv m0 os0) :
    FastFlushBlockVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm := by
  intro K s0 s2 n stBid flush bfv hl1 hl2 hr0 hs0 hem hbf hbf0 hN hR
  obtain ⟨r, stk, m, os⟩ := s2
  have hstk : stk = [] := hem.2.1.trans hs0
  subst hstk
  exact flushBlock_vc h (hG K s0 r m os n stBid flush bfv hl1 hl2 hr0 hs0 hem hbf hbf0 hN hR)


/-- A continuation whose normal / return goals may assume `P` of the memory. -/
def dbK3_augC (K : ContPost) (P : Mem → Prop) : ContPost :=
  { K with normal := fun s => P s.mem → K.normal s, onReturn := fun rv m os => P m → K.onReturn rv m os }

theorem dbK3_flushBlockObl_aug {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {K : ContPost} {r : RegEnv} {m : Mem} {os : OSState} {stBid : BlockId} {lastV : Int} {P : Mem → Prop}
    (hO : FlushBlockObl prog gEnv m0 os0 (dbK3_augC K P) r m os stBid lastV)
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

/-- M11 transfers along a step keeping `head`, `hash_size`, `strstart`, `lookahead` and the head block. -/
theorem dbK3_m11_transport {tags : TypeEnv} {m m' : Mem} {stBid hb : BlockId}
    (hM : dbK3_M11At tags m stBid)
    (hhd : readField? tags m (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0))
    (hf : ∀ fld, fld ∈ (["head", "hash_size", "strstart", "lookahead"] : List String) →
      readField? tags m' (.ptr stBid 0) "internal_state" fld = readField? tags m (.ptr stBid 0) "internal_state" fld)
    (hhb : m'.blocks hb = m.blocks hb)
    (hst : ∃ sblk : Block, m'.blocks stBid = some sblk ∧ sblk.kind = .heap) :
    dbK3_M11At tags m' stBid := by
  obtain ⟨hb', sblk, hblk, hhd', _, _, hhb', hk2, hcl⟩ := hM
  have e : hb' = hb := by have := Option.some.inj (hhd'.symm.trans hhd); injection this
  subst e
  obtain ⟨sblk', hs', hk'⟩ := hst
  refine ⟨hb', sblk', hblk, (hf "head" (by simp)).trans hhd, hs', hk', hhb.trans hhb', hk2,
    fun ss look hsize r1 r2 r3 i hi => ?_⟩
  unfold readNatField? at r1 r2 r3
  rw [hf _ (by simp)] at r1 r2 r3
  obtain ⟨hv, hrd, hc⟩ := hcl ss look hsize r1 r2 r3 i hi
  exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhb]; exact hrd, hc⟩

/-- M11 survives the in-loop `FLUSH_BLOCK` (`_tr_flush_block`, `block_start` store, `flush_pending`),
given `dbK3_TfbHash` for `_tr_flush_block`. -/
theorem dbK3_m11_after_flush {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m m1 m2 m3 : Mem} {os os1 os3 : OSState} {stBid sb : BlockId} {soff : Int64}
    {flush : BitVec IntKind.i32.bits} {bufPtr : Val} {sl : BitVec IntKind.u64.bits} {lastV : Int} {rv : Val}
    (hp : dbA1_FastPreO prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush])
    (hTfb : dbK3_TfbHash prog gEnv m0 os0)
    (hM : dbK3_M11At prog.tags m stBid)
    (hT : FrozenTrFlushBlockPost prog gEnv m0 os0 m os
      [.ptr stBid 0, bufPtr, .int .u64 sl, .int .i32 (BitVec.ofInt 32 lastV)] .void m1 os1)
    (hbm : BlkMut m1 m2 stBid (fun i => 152 ≤ i ∧ i < 152 + 8))
    (hs2 : readField? prog.tags m2 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hF : FrozenFlushPendingPost prog gEnv m0 os0 m2 os1 [.ptr sb soff] rv m3 os3) :
    dbK3_M11At prog.tags m3 stBid := by
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  rcases hp with ⟨⟨hlib, sPtr, flush', strmPtr, sbP, soffP, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      htc, hinv, hstatus, hti, hto, hlvl_or, hpo, hpend, hsb, _, _, _, r_ni, r_ai, r_no, r_ao, _, hwr,
      hdisj, _⟩, _⟩
  subst hsp hstrmp
  have hA : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
    exact hargs.1
  subst hA
  have hnd0 := hinv.1.1
  have hTfb' := hTfb _ _ _ _ _ _ hT dw.stBid rfl
  rcases hT with ⟨⟨_, _, _, sPtrT, bufT, slT, lastT, strmT, sbT, soffT, dwT, hargsT, hspT, hstrmT, hinvT, hinvT1,
    _, _, hfl, hzfl, _, hfpT, _, _⟩, _⟩
  subst hspT hstrmT
  have ed : dw.stBid = dwT.stBid := by
    have := (List.cons.inj hargsT).1; injection this
  have es0 := hinvT.1.2.2.2.2.2.2.2.1
  rw [← ed] at es0
  have es := hinv.1.2.2.2.2.2.2.2.1.symm.trans es0
  simp only [Option.some.injEq, Val.ptr.injEq] at es
  obtain ⟨es1, es2⟩ := es
  subst sbT soffT
  have hdw : dw = dwT := deflateWitness_eq_of_inv hinv hinvT ed
  subst dwT
  -- the head pointer at m
  have hM0 := hM
  obtain ⟨hb, _, hblk0, hhd, _, _, hhb, _, _⟩ := hM0
  have hhdI : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "head" = some (.ptr dw.headBid 0) := by
    rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhash, _⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, f6, _⟩ := hhash
    exact f6
  have ehb : hb = dw.headBid := by have := Option.some.inj (hhd.symm.trans hhdI); injection this
  subst hb
  have hHS : dw.headBid ≠ dw.stBid := fun e => by simp [DeflateWitness.ownedList, e] at hnd0
  have hHP : dw.headBid ≠ dw.pbufBid := fun e => by simp [DeflateWitness.ownedList, e] at hnd0
  have hHB : dw.headBid ≠ sbP := fun e => hsb (by simp [DeflateWitness.ownedList, e])
  -- step 1: `_tr_flush_block`
  have e1 : m1.blocks dw.headBid = m.blocks dw.headBid :=
    hfpT.1 _ (by rw [hhb]; rfl) (fun hc => by rcases hc with hc | hc | hc <;> contradiction)
  have hf1 : ∀ fld, fld ∈ (["head", "hash_size", "strstart", "lookahead"] : List String) →
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact hTfb' _ (by simp [dbK3_hashFields])
    · exact hTfb' _ (by simp [dbK3_hashFields])
    · exact hfl _ (by simp)
    · exact hfl _ (by simp)
  obtain ⟨sblk1, hsb1, hk1, _⟩ := hinvT1.1.2.1
  have hM1 := dbK3_m11_transport hM hhdI hf1 e1 ⟨sblk1, hsb1, hk1⟩
  -- step 2: `block_start` store
  have hf2 : ∀ fld, fld ∈ (["head", "hash_size", "strstart", "lookahead"] : List String) →
      readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hm
    have hne : fld ≠ "block_start" := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> decide
    exact hbm.readField?_unchanged hok hcs hsb1 (blockStart_field_untouched hne)
  obtain ⟨s2b, hs2b, hmeta2, _⟩ := hbm.blkRel sblk1 hsb1
  have hM2 := dbK3_m11_transport hM1 ((hf1 "head" (by simp)).trans hhdI) hf2 (hbm.otherEq _ hHS)
    ⟨s2b, hs2b, hmeta2.2.2.2.1.trans hk1⟩
  -- step 3: `flush_pending`
  have hsbne : sbP ≠ dw.stBid := fun e => hsb (by simp [DeflateWitness.ownedList, e])
  have hstrm2 : readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sbP soffP) :=
    (hbm.readField?_unchanged hok hcs hsb1 (blockStart_field_untouched (by decide))).trans
      ((hfl "strm" (by simp)).trans hinv.1.2.2.2.2.2.2.2.1)
  have es2 := hs2.symm.trans hstrm2
  simp only [Option.some.injEq, Val.ptr.injEq] at es2
  obtain ⟨es21, es22⟩ := es2
  subst sb soff
  rcases hF with ⟨⟨_, _, _, strmF, sbF, soffF, dwF, nOF, nOF', aOF, aOF', pdF, pdF', bvF, bvF', hargsF, hstrmF,
    hinvF, hinvF', _, _, hintF, r_noF, r_aoF, _, _, _, _, _, _, _, _, hrestF⟩, -⟩
  subst hstrmF
  have e0 : Val.ptr sbP soffP = .ptr sbF soffF := List.head_eq_of_cons_eq hargsF
  simp only [Val.ptr.injEq] at e0
  obtain ⟨e01, e02⟩ := e0
  subst sbF soffF
  have hstate2 : readField? prog.tags m2 (.ptr sbP soffP) "z_stream_s" "state" =
      readField? prog.tags m1 (.ptr sbP soffP) "z_stream_s" "state" :=
    readField?_congr_block _ (hbm.otherEq _ hsbne)
  have hst := (hstate2.trans hinvT1.1.2.2.1).symm.trans hinvF.1.2.2.1
  simp only [Option.some.injEq, Val.ptr.injEq, and_true] at hst
  have hh2 : readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "head" = some (.ptr dw.headBid 0) :=
    (hf2 "head" (by simp)).trans ((hf1 "head" (by simp)).trans hhdI)
  have hhdF : readField? prog.tags m2 (.ptr dwF.stBid 0) "internal_state" "head" = some (.ptr dwF.headBid 0) := by
    rcases hinvF.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhash, _⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, f6, _⟩ := hhash
    exact f6
  rw [← hst, hh2] at hhdF
  have ehF : dw.headBid = dwF.headBid := by
    have := Option.some.inj hhdF; injection this
  have hndF := hinvF.1.1
  have hHPF : dw.headBid ≠ dwF.pbufBid := fun e => by
    rw [ehF] at e; simp [DeflateWitness.ownedList, e] at hndF
  -- `next_out` at m2 is the `next_out` of m
  have hno2 : readField? prog.tags m2 (.ptr sbP soffP) "z_stream_s" "next_out" = some nO :=
    (readField?_congr_block _ (hbm.otherEq _ hsbne)).trans ((hzfl "next_out" (by simp)).trans r_no)
  have enO : nOF = nO := Option.some.inj (r_noF.symm.trans hno2)
  subst enO
  have eaO : aOF = aO := Option.some.inj (r_aoF.symm.trans (by
    unfold readNatField?
    rw [readField?_congr_block _ (hbm.otherEq _ hsbne), hzfl "avail_out" (by simp)]
    exact r_ao))
  dsimp only at hrestF
  have hfpF := hrestF.2.2.2.2.2.2.1
  have e3 : m3.blocks dw.headBid = m2.blocks dw.headBid := by
    refine hfpF.1 _ (by rw [hbm.otherEq _ hHS, e1, hhb]; rfl) ?_
    rintro (hc | hc | ⟨_, hc⟩ | ⟨hlen, hc⟩)
    · exact hHB hc
    · exact hHS (hc.trans hst.symm)
    · exact hHPF hc
    · exact (hdisj.resolve_left (by omega)) _ hc (Or.inl (by simp [DeflateWitness.ownedList]))
  have hf3 : ∀ fld, fld ∈ (["head", "hash_size", "strstart", "lookahead"] : List String) →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hm
    rw [hst]
    refine hintF fld ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨sblk3, hsb3, hk3, _⟩ := hinvF'.1.2.1
  rw [← hst] at hsb3
  exact dbK3_m11_transport hM2 hh2 hf3 e3 ⟨sblk3, hsb3, hk3⟩

/-- `FastFlushGlueS` holds. -/
theorem fastFlushGlue_holdsS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : FastFlushGlueS prog gEnv m0 os0 := by
  intro K s0 r m os n stBid flush bfv hl1 hl2 hr0 hs0 hem hbf hbf0 hN hR
  obtain ⟨hos, _, hregs, stBid', flush', bfv', hl1', hl2', hbf', hFP, hcomp, hmeas, _, hnz, hty, hg⟩ := hem
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  have ebf : bfv' = bfv := by
    rw [hbf] at hbf'
    simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hbf'
    exact hbf'.symm
  subst ebf
  obtain ⟨⟨sn, hsn, hsn0⟩, hlf⟩ := hnz hbf0
  dsimp only at hos hregs hFP hcomp hmeas hsn hlf
  subst hos
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hn : ∀ x, x ∉ fastScratch → x ≠ "flush" → x ≠ "s" → r.lookup x = s0.regs.lookup x :=
    fun x h1 _ _ => hregs x h1
  refine dbK3_flushBlockObl_aug (P := fun mm => dbK3_TfbHash prog gEnv m0 os0 →
      dbK3_M11At prog.tags m stBid → dbK3_M11At prog.tags mm stBid) (flushBlockObl_of_fastPre h hs_r (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (Or.inl rfl) hFP hsn hsn0 hlf
    (fun m3 hstep hpre2 hlk _ hP => ?_) (fun m3 hstep hao _ hsl hP => ?_) (fun _ _ _ hl => absurd hl (by decide))
    (fun _ _ _ hl => absurd hl (by decide)))
    (fun _ _ _ _ _ _ _ _ _ _ hT hbm2 hs2 hF hTfb hM => dbK3_m11_after_flush h hFP hTfb hM hT hbm2 hs2 hF)
  · have hle := blockLoopMeas_step_le (stk := []) (stk' := []) (os3 := s0.os) (os' := s0.os) hs_r hstep hlk
    refine hN _ rfl rfl (by omega) ⟨rfl, hs0.symm, hregs, ⟨_, hbf⟩, stBid, flush, hl1, hl2, hpre2,
      fun _ _ _ hh => hcomp _ _ _ (deflateBlockPost_of_step hFP hstep hh), rfl, hty,
      fun e a c => hP a.2 (hg e a c)⟩
  · exact hR _ _ _ (hcomp _ _ _ (deflateBlockPost_of_step hFP hstep
      (blockPost_refl_of_step (hslkX := hsl) hstep hao (Or.inl (by decide)) (fun h => absurd h (by decide)))))
      (fun a c => hP a.2 (hg rfl a c))


/-- `deflate_fast` with the finished callees: prologue and in-loop `FLUSH_BLOCK` proved; remaining are the
insert-loop annotation, the narrowed emission `FastEmitVCS` (`hash_head = NIL`, `INSERT_STRING`,
`longest_match`, match / literal arms) and the narrowed tail `FastTailVCS`. -/
noncomputable def deflateFastSpec_closedAll2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
   
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hE : FastEmitVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (h3 : FastTailVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateFastSpec_closedAll h userExt insInv insMeas
    (fastRestVC_ofS hE (fastFlushBlockVC_of_glueS h userExt _ _ _ _ (fastFlushGlue_holdsS h))) h3

end Zlib.Proof
