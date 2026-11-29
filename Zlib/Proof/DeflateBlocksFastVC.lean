import Zlib.Proof.DeflateBlocksCallees

/-!
# `deflate_fast`: packaging, entry, loop introduction and the body split (`Zlib.Proof.DeflateBlocksFastVC`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- `deflate_fast` has two loops: `for (;;)` (index 0, `blockLoopInv`) and the `max_insert_length` insert loop
`do { strstart++; INSERT_STRING } while (--match_length != 0)` (index 1, given by the caller). -/
def fastAnnCfg (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnConfig where
  loops := fun
    | 0 => some { inv := blockLoopInv prog gEnv m0 os0, meas := blockLoopMeas prog.tags }
    | 1 => some { inv := insInv, meas := insMeas }
    | _ => none

def deflateFastAnn (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  annotateCStmt (fastAnnCfg prog gEnv m0 os0 insInv insMeas) deflateTU_fn_deflate_fast.body

theorem deflateFastAnn_erase (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    (deflateFastAnn prog gEnv m0 os0 insInv insMeas).erase = deflateTU_fn_deflate_fast.body :=
  erase_annotateCStmt _ _

/-- The remaining VC of `deflate_fast` for a chosen run-length scan invariant / measure. -/
def DeflateFastVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  vcFn prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm) deflateTU_fn_deflate_fast
    (deflateFastAnn prog gEnv m0 os0 insInv insMeas) (DeflateFastPre2 prog gEnv m0 os0)
    (FrozenDeflateBlockPost prog gEnv m0 os0)

noncomputable def deflateFastSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hvc : DeflateFastVC prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre2 prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local (deflateBlocksSpecEnv ffw ftfb ffp flm) deflateTU_fn_deflate_fast
    (deflateFastAnn prog gEnv m0 os0 insInv insMeas) (DeflateFastPre2 prog gEnv m0 os0)
    (FrozenDeflateBlockPost prog gEnv m0 os0)
    h.prog_fns_deflate_fast (deflateFastAnn_erase prog gEnv m0 os0 insInv insMeas)
    (by intro p hp; simp [deflateTU_fn_deflate_fast] at hp; rcases hp with rfl | rfl <;> rfl)
    (Or.inl rfl) deflateBlockPost_ext (deflateFastPre2_mono h) deflateBlockPost_stack
    deflateBlockPost_drop hvc


def fastTail0 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match deflateFastAnn prog gEnv m0 os0 insInv insMeas with
  | .block (_ :: _ :: _ :: t :: _) => t
  | _ => .nop

def fastTailRest (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : List AnnStmt :=
  match deflateFastAnn prog gEnv m0 os0 insInv insMeas with
  | .block (_ :: _ :: _ :: _ :: t) => t
  | _ => []

def fastTail (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : List AnnStmt :=
  fastTail0 prog gEnv m0 os0 insInv insMeas :: fastTailRest prog gEnv m0 os0 insInv insMeas

def fastRegs0 (stBid : BlockId) (flush : BitVec IntKind.i32.bits) : RegEnv :=
  [("bflush", .undef, .int .i32), ("hash_head", .undef, .typedef "IPos" (.int .u32)),
   ("flush", .int .i32 flush, .int .i32), ("s", .ptr stBid 0, huffSPtrTy)]

/-- The annotated `for (;;)` body of `deflate_fast`. -/
def fastForBody (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match deflateFastAnn prog gEnv m0 os0 insInv insMeas with
  | .block (_ :: _ :: .forLoop _ _ _ b _ _ :: _) => b
  | _ => .nop

theorem deflateFastAnn_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    deflateFastAnn prog gEnv m0 os0 insInv insMeas =
      .block (.decl { name := "hash_head", ty := .typedef "IPos" (.int .u32) } ::
        .decl { name := "bflush", ty := .int .i32 } ::
        .forLoop none none none (fastForBody prog gEnv m0 os0 insInv insMeas) (blockLoopInv prog gEnv m0 os0)
          (blockLoopMeas prog.tags) :: fastTail0 prog gEnv m0 os0 insInv insMeas ::
          fastTailRest prog gEnv m0 os0 insInv insMeas) := rfl

/-- Narrowed obligation 1: one iteration of the `deflate_fast` loop body from an invariant state. -/
def FastBodyVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0 stBid flush → s0.stack = [] →
    blockLoopInv prog gEnv m0 os0 s0 n s1 →
    (∀ s2, blockLoopMeas prog.tags s2 < n →
      blockLoopInv prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.normal s2) →
    (∀ s2, blockLoopMeas prog.tags s2 < n →
      blockLoopInv prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.onContinue s2) →
    (∀ s2, HuffBreakState prog gEnv m0 os0 s0 s2 → K.onBreak s2) →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (fastForBody prog gEnv m0 os0 insInv insMeas)

/-- Narrowed obligation 2: the statements after the loop (`insert = min(strstart, 2)`, the two
`FLUSH_BLOCK` sites, the returns), from a `break` state. -/
def FastTailVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s2 : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0 stBid flush → s0.stack = [] →
    HuffBreakState prog gEnv m0 os0 s0 s2 →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s2 (fastTail prog gEnv m0 os0 insInv insMeas)

theorem deflateFastVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hbody : FastBodyVC prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (htail : FastTailVC prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    DeflateFastVC prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  unfold DeflateFastVC
  rw [vcFn_nonVoid rfl rfl rfl, deflateFastAnn_shape]
  rintro m os args _ _ hp
  obtain ⟨stBid, flush, hargs, _⟩ := hp.2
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
  · exact ⟨rfl, rfl, fun _ _ => rfl, ⟨_, rfl⟩, stBid, flush, rfl, rfl, hp, blockPostComposes_refl, rfl⟩
  · intro n s1 hinv
    exact hbody _ _ s1 n stBid flush rfl rfl rfl rfl hinv (fun s2 h1 h2 => ⟨h1, h2⟩) (fun s2 h1 h2 => ⟨h1, h2⟩)
      (fun s2 hb => htail _ _ s2 stBid flush rfl rfl rfl rfl hb (fun rv m' os' h => h)) (fun rv m' os' h => h)


def fastS1 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match fastForBody prog gEnv m0 os0 insInv insMeas with
  | .block (s :: _) => s
  | _ => .nop

def fastS2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match fastForBody prog gEnv m0 os0 insInv insMeas with
  | .block (_ :: s :: _) => s
  | _ => .nop

def fastRest2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : List AnnStmt :=
  match fastForBody prog gEnv m0 os0 insInv insMeas with
  | .block (_ :: _ :: t) => t
  | _ => []

theorem fastForBody_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    fastForBody prog gEnv m0 os0 insInv insMeas =
      .block (fastS1 prog gEnv m0 os0 insInv insMeas :: fastS2 prog gEnv m0 os0 insInv insMeas ::
        fastRest2 prog gEnv m0 os0 insInv insMeas) := rfl

/-- Narrowed obligation 1a: the prologue `if (s->lookahead < MIN_LOOKAHEAD) { fill_window(s); ... }`. -/
def FastS1VC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0 stBid flush → s0.stack = [] →
    blockLoopInv prog gEnv m0 os0 s0 n s1 →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      HuffMid prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      HuffBreakState prog gEnv m0 os0 s0 s2 → K.onBreak s2) →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (fastS1 prog gEnv m0 os0 insInv insMeas)

/-- Narrowed obligation 1b: `hash_head = NIL`, `INSERT_STRING`, `longest_match`, the match / literal arms,
`if (bflush) FLUSH_BLOCK(s, 0)`, from a `HuffMid` state. -/
def FastRestVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0 stBid flush → s0.stack = [] →
    HuffMid prog gEnv m0 os0 s0 n s1 →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      blockLoopMeas prog.tags s2 < n →
      blockLoopInv prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.normal s2) →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (fastS2 prog gEnv m0 os0 insInv insMeas :: fastRest2 prog gEnv m0 os0 insInv insMeas)

theorem fastBodyVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {ffw : FillWindowSpec2 prog gEnv m0 os0 userExt} {ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt}
    {ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt} {flm : LongestMatchSpecB prog gEnv m0 os0 userExt}
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (h1 : FastS1VC prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (h2 : FastRestVC prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    FastBodyVC prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 s1 n stBid flush hl1 hl2 hr0 hs0 hinv hN _ hB hR
  obtain ⟨r, stk, m, os⟩ := s1
  rw [fastForBody_shape, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine h1 _ s0 _ n stBid flush hl1 hl2 hr0 hs0 hinv ?_ ?_ hR
  · intro s2 hl hs hmid
    refine h2 _ s0 s2 n stBid flush hl1 hl2 hr0 hs0 hmid ?_ hR
    intro s3 hl3 hs3 hm3 hi3
    show K.normal (s3.exitBlock r.length stk.length)
    rw [SymState.exitBlock_self_bl s3 (hl3.trans hl) (hs3.trans hs)]
    exact hN s3 hm3 hi3
  · intro s2 hl hs hb
    show K.onBreak (s2.exitBlock r.length stk.length)
    rw [SymState.exitBlock_self_bl s2 hl hs]
    exact hB s2 hb


/-- `deflate_fast` as a `FrozenCallSpec` from `h`, `userExt`, the two finished callees (`HdrSmallObl`),
the insert-loop annotation and the three narrowed segments. -/
noncomputable def deflateFastSpec_closed {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (h1 : FastS1VC prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (h2 : FastRestVC prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (h3 : FastTailVC prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre2 prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  deflateFastSpec h userExt (fillWindowSpec2_closed h userExt) (trFlushBlockSpecF_closed h userExt hHdrSmall)
    (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas
    (deflateFastVC_of h userExt _ _ _ _ insInv insMeas (fastBodyVC_of h1 h2) h3)

end Zlib.Proof
