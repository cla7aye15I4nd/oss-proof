import Zlib.Proof.DeflateBlocksFastTail
import Zlib.Proof.DeflateBlocksFastLm

/-!
# `deflate_fast` with the M11 head clause carried in pre, loop invariant and post
(`Zlib.Proof.DeflateBlocksFastM11`)

M11 (`head[i] = 0 ∨ head[i] + MIN_MATCH ≤ strstart + lookahead`) is destined for the shared
invariant, so here it is an explicit extra clause of the local precondition `DeflateFastPre3`,
of the `for (;;)` invariant `fastLoopInvS3`, and of the local post `FastBlockPost3` (every exit must
re-establish it). `FastM11At m stBid` states it for the `head` block that the state's `head` field
points to; `fastM11At_inv` turns it into `M11HeadClause` for any invariant witness.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- M11 at memory `m` for the state block `stBid` and the `head` block its `head` field points to. -/
def FastM11At (tags : TypeEnv) (m : Mem) (stBid : BlockId) : Prop :=
  ∃ (hb : BlockId) (sblk hblk : Block),
    readField? tags m (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0) ∧
    m.blocks stBid = some sblk ∧ sblk.kind = .heap ∧ m.blocks hb = some hblk ∧ hblk.kind = .heap ∧
    M11HeadClause tags m ⟨stBid, stBid, stBid, hb, stBid⟩

theorem fastM11At_inv {tags : TypeEnv} {gEnv : Env} {m : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (h : FastM11At tags m dw.stBid) (hinv : DeflateStateInv tags gEnv m (.ptr sb soff) dw) :
    M11HeadClause tags m dw := by
  obtain ⟨hb, _, _, hhd, _, _, _, _, hm⟩ := h
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhash, _⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, f6, _⟩ := hhash
  have e : hb = dw.headBid := by
    have := Option.some.inj (hhd.symm.trans f6); injection this
  subst e
  exact hm

theorem fastM11At_of_inv {tags : TypeEnv} {gEnv : Env} {m : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hm : M11HeadClause tags m dw) (hinv : DeflateStateInv tags gEnv m (.ptr sb soff) dw) :
    FastM11At tags m dw.stBid := by
  obtain ⟨sblk, hsb, hk, _⟩ := hinv.1.2.1
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhash, _⟩
  obtain ⟨_, _, _, _, _, hblk, _, _, _, _, _, _, _, _, _, _, _, _, f6, hmb, k1, _⟩ := hhash
  exact ⟨dw.headBid, sblk, hblk, f6, hsb, hk, hmb, k1, hm⟩

/-- `FastM11At` only depends on the heap blocks present in `m1`. -/
theorem fastM11At_congr {tags : TypeEnv} {m1 m2 : Mem} {stBid : BlockId}
    (h : FastM11At tags m1 stBid)
    (hag : ∀ b blk, m1.blocks b = some blk → blk.kind = .heap → m2.blocks b = m1.blocks b) :
    FastM11At tags m2 stBid := by
  obtain ⟨hb, sblk, hblk, hhd, hsb, hk, hhb, hk2, hm⟩ := h
  have e1 := hag _ _ hsb hk
  have e2 := hag _ _ hhb hk2
  refine ⟨hb, sblk, hblk, (readField?_congr_block tags e1).trans hhd, e1.trans hsb, hk, e2.trans hhb, hk2, ?_⟩
  intro ss look hs h1 h2 h3 i hi
  rw [readNatField?_congr_block tags e1] at h1 h2 h3
  obtain ⟨hv, hrd, hc⟩ := hm ss look hs h1 h2 h3 i hi
  exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags e2]; exact hrd, hc⟩

/-- The local precondition: `DeflateFastPre2` plus M11. -/
def DeflateFastPre3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  DeflateFastPre2 prog gEnv m0 os0 m os args ∧
  ∀ stBid flush, args = [.ptr stBid 0, .int .i32 flush] → FastM11At prog.tags m stBid

/-- The local post: the frozen post plus M11 re-established at the returned memory. -/
def FastBlockPost3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenDeflateBlockPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ stBid flush, args = [.ptr stBid 0, .int .i32 flush] → FastM11At prog.tags m' stBid

theorem deflateFastPre3_mono {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem}
    {os0 os : OSState} {args : List Val} {bs : List BlockId}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateFastPre3 prog gEnv m0 os0 m_clean os args) :
    DeflateFastPre3 prog gEnv m0 os0 m os args :=
  ⟨deflateFastPre2_mono h hslot hp.1, fun st fl ha =>
    fastM11At_congr (hp.2 st fl ha) (fun b _ hb _ => hslot.agree b (hslot.not_mem_of_some hb))⟩

theorem fastBlockPost3_ext {prog : Prog} {gEnv : Env} {m0 m m1 m2 : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FastBlockPost3 prog gEnv m0 os0 m os args rv m1 os') :
    FastBlockPost3 prog gEnv m0 os0 m os args rv m2 os' :=
  ⟨deflateBlockPost_ext hle hblks hpo.1, fun st fl ha =>
    fastM11At_congr (hpo.2 st fl ha) (fun b _ _ _ => hblks b)⟩

theorem fastBlockPost3_stack {prog : Prog} {gEnv : Env} {m0 m_clean m m' : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateFastPre3 prog gEnv m0 os0 m_clean os args)
    (hpo : FastBlockPost3 prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) :=
  deflateBlockPost_stack hslot hp.1 hpo.1

theorem fastBlockPost3_drop {prog : Prog} {gEnv : Env} {m0 m_clean m m_after : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateFastPre3 prog gEnv m0 os0 m_clean os args)
    (hpo : FastBlockPost3 prog gEnv m0 os0 m os args rv m_after os') :
    FastBlockPost3 prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  have hstk := (deflateBlockPost_stack hslot hp.1 hpo.1).2.1
  refine ⟨deflateBlockPost_drop hslot hp.1 hpo.1, fun st fl ha => fastM11At_congr (hpo.2 st fl ha) ?_⟩
  intro b blk hb hk
  have hnot : b ∉ bs := by
    intro hmem
    obtain ⟨sblk, hsb, hsk⟩ := hslot.is_stack b hmem
    have := hstk b hmem sblk hsb hsk
    rw [hb, Option.some.injEq] at this
    subst this
    rw [hk] at hsk; cases hsk
  exact dropBlks_blocks_not_mem m_after bs hnot

/-- The strengthened `for (;;)` invariant. -/
def fastLoopInvS3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    SymState → Nat → SymState → Prop := fun s0 k s1 =>
  blockLoopInvS fastScratch prog gEnv m0 os0 s0 k s1 ∧
  ∃ stBid, s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧ FastM11At prog.tags s1.mem stBid

def fastAnnCfgS3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnConfig where
  loops := fun
    | 0 => some { inv := fastLoopInvS3 prog gEnv m0 os0, meas := blockLoopMeas prog.tags }
    | 1 => some { inv := insInv, meas := insMeas }
    | _ => none

def deflateFastAnnS3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  annotateCStmt (fastAnnCfgS3 prog gEnv m0 os0 insInv insMeas) deflateTU_fn_deflate_fast.body

theorem deflateFastAnnS3_erase (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    (deflateFastAnnS3 prog gEnv m0 os0 insInv insMeas).erase = deflateTU_fn_deflate_fast.body :=
  erase_annotateCStmt _ _

/-- Same body and tail as the unstrengthened annotation; only the loop invariant differs. -/
theorem deflateFastAnn_shapeS3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    deflateFastAnnS3 prog gEnv m0 os0 insInv insMeas =
      .block (.decl { name := "hash_head", ty := .typedef "IPos" (.int .u32) } ::
        .decl { name := "bflush", ty := .int .i32 } ::
        .forLoop none none none (fastForBodyS prog gEnv m0 os0 insInv insMeas) (fastLoopInvS3 prog gEnv m0 os0)
          (blockLoopMeas prog.tags) :: fastTail0S prog gEnv m0 os0 insInv insMeas ::
          fastTailRestS prog gEnv m0 os0 insInv insMeas) := rfl

def DeflateFastVCS3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  vcFn prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm) deflateTU_fn_deflate_fast
    (deflateFastAnnS3 prog gEnv m0 os0 insInv insMeas) (DeflateFastPre3 prog gEnv m0 os0)
    (FastBlockPost3 prog gEnv m0 os0)

noncomputable def deflateFastSpecS3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hvc : DeflateFastVCS3 prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre3 prog gEnv m0 os0) (FastBlockPost3 prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local (deflateBlocksSpecEnv ffw ftfb ffp flm) deflateTU_fn_deflate_fast
    (deflateFastAnnS3 prog gEnv m0 os0 insInv insMeas) (DeflateFastPre3 prog gEnv m0 os0)
    (FastBlockPost3 prog gEnv m0 os0)
    h.prog_fns_deflate_fast (deflateFastAnnS3_erase prog gEnv m0 os0 insInv insMeas)
    (by intro p hp; simp [deflateTU_fn_deflate_fast] at hp; rcases hp with rfl | rfl <;> rfl)
    (Or.inl rfl) fastBlockPost3_ext (deflateFastPre3_mono h) fastBlockPost3_stack
    fastBlockPost3_drop hvc

/-- Narrowed: one iteration of the loop body preserves the M11-strengthened invariant. This is
`FastBodyVCS` with M11 added to the incoming state and to every continuation (normal / continue /
break), and the strengthened post at the `need_more` return. -/
def FastBodyVCS3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0S stBid flush → s0.stack = [] →
    fastLoopInvS3 prog gEnv m0 os0 s0 n s1 →
    (∀ s2, blockLoopMeas prog.tags s2 < n →
      fastLoopInvS3 prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.normal s2) →
    (∀ s2, blockLoopMeas prog.tags s2 < n →
      fastLoopInvS3 prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.onContinue s2) →
    (∀ s2, HuffBreakStateS fastScratch prog gEnv m0 os0 s0 s2 → FastM11At prog.tags s2.mem stBid →
      K.onBreak s2) →
    (∀ rv m' os', FastBlockPost3 prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (fastForBodyS prog gEnv m0 os0 insInv insMeas)

/-- Narrowed: the tail from a `break` state with M11, establishing the strengthened post. -/
def FastTailVCS3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s2 : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0S stBid flush → s0.stack = [] →
    HuffBreakStateS fastScratch prog gEnv m0 os0 s0 s2 → FastM11At prog.tags s2.mem stBid →
    (∀ rv m' os', FastBlockPost3 prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s2 (fastTailS prog gEnv m0 os0 insInv insMeas)

theorem deflateFastVC_ofS3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hbody : FastBodyVCS3 prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (htail : FastTailVCS3 prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    DeflateFastVCS3 prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  unfold DeflateFastVCS3
  rw [vcFn_nonVoid rfl rfl rfl, deflateFastAnn_shapeS3]
  rintro m os args _ _ hp
  obtain ⟨stBid, flush, hargs, _⟩ := hp.1.2
  subst hargs
  dsimp only [deflateTU_fn_deflate_fast, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map, List.take]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by simp [sizeofTy, IntKind.bytes, IntKind.bits, ptrDiffLimit_val],
    by simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits], rfl, ?_⟩
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  apply vcStmtGen_forLoop_intro
  · exact ⟨⟨rfl, rfl, fun _ _ => rfl, ⟨_, rfl⟩, stBid, flush, rfl, rfl, hp.1, blockPostComposes_refl, rfl,
      (fun x hx => by simp only [fastScratch, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact ⟨_, _, _, rfl, rfl⟩)⟩,
      stBid, rfl, hp.2 stBid flush rfl⟩
  · intro n s1 hinv
    exact hbody _ _ s1 n stBid flush rfl rfl rfl rfl hinv (fun s2 h1 h2 => ⟨h1, h2⟩) (fun s2 h1 h2 => ⟨h1, h2⟩)
      (fun s2 hb hm => htail _ _ s2 stBid flush rfl rfl rfl rfl hb hm (fun rv m' os' h => h)) (fun rv m' os' h => h)

/-- `deflate_fast` against the M11-strengthened pre/post (M11 carried in and re-established at every
exit), with the finished callees; remaining: the strengthened body and tail obligations. -/
noncomputable def deflateFastSpecM11 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hbody : FastBodyVCS3 prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (htail : FastTailVCS3 prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre3 prog gEnv m0 os0) (FastBlockPost3 prog gEnv m0 os0) :=
  deflateFastSpecS3 h userExt _ _ _ _ insInv insMeas (deflateFastVC_ofS3 h userExt _ _ _ _ insInv insMeas hbody htail)

/-- The strengthened invariant gives the earlier `fastLoopInvS` (head bound for every witness). -/
theorem fastLoopInvS_of_S3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {s0 s1 : SymState} {k : Nat}
    (h : fastLoopInvS3 prog gEnv m0 os0 s0 k s1) : fastLoopInvS prog gEnv m0 os0 s0 k s1 := by
  obtain ⟨hb, stBid, hl, hm⟩ := h
  refine ⟨hb, fun st hl' sb soff dw hst hinv => ?_⟩
  rw [hl] at hl'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hl'
  subst hl'
  subst hst
  exact fastHeadBound_of_M11 (fastM11At_inv hm hinv)

/-- M11 at a `break` state turns into F3's per-witness form. -/
theorem m11HeadClause_of_break {prog : Prog} {gEnv : Env} {m : Mem} {stBid : BlockId}
    (hm : FastM11At prog.tags m stBid) :
    ∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      M11HeadClause prog.tags m dw := fun _ _ dw hst hinv => by
  subst hst; exact fastM11At_inv hm hinv

end Zlib.Proof
