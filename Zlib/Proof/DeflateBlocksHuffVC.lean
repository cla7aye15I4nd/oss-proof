import Zlib.Proof.DeflateBlocksTallyDist

/-!
# `deflate_huff` body VC: function entry, loop introduction, and the narrowed obligations
(`Zlib.Proof.DeflateBlocksHuffVC`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

def huffRetTy : CTy := .typedef "block_state" (.int .u32)

def huffSPtrTy : CTy := .ptr (.typedef "deflate_state" (.structTy "internal_state"))

/-- Registers at the loop entry. -/
def huffRegs0 (stBid : BlockId) (flush : BitVec IntKind.i32.bits) : RegEnv :=
  [("bflush", .undef, .int .i32), ("flush", .int .i32 flush, .int .i32), ("s", .ptr stBid 0, huffSPtrTy)]

/-- The annotated `for (;;)` body of `deflate_huff`. -/
def huffForBody (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match deflateHuffAnn prog gEnv m0 os0 with
  | .block (_ :: .forLoop _ _ _ b _ _ :: _) => b
  | _ => .nop

/-- The statements after the loop (`s->insert = 0; if (flush == Z_FINISH) ...; return block_done;`). -/
def huffTail0 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match deflateHuffAnn prog gEnv m0 os0 with
  | .block (_ :: _ :: t :: _) => t
  | _ => .nop

def huffTailRest (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : List AnnStmt :=
  match deflateHuffAnn prog gEnv m0 os0 with
  | .block (_ :: _ :: _ :: t) => t
  | _ => []

def huffTail (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : List AnnStmt :=
  huffTail0 prog gEnv m0 os0 :: huffTailRest prog gEnv m0 os0

theorem deflateHuffAnn_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    deflateHuffAnn prog gEnv m0 os0 =
      .block (.decl { name := "bflush", ty := .int .i32 } ::
        .forLoop none none none (huffForBody prog gEnv m0 os0) (blockLoopInv prog gEnv m0 os0)
          (blockLoopMeas prog.tags) :: huffTail0 prog gEnv m0 os0 :: huffTailRest prog gEnv m0 os0) := rfl

/-- State reached by `break` (input exhausted, `flush != Z_NO_FLUSH`). -/
def HuffBreakState (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 s2 : SymState) : Prop :=
  s2.os = s0.os ∧ s2.stack = s0.stack ∧
  (∀ x, x ≠ "bflush" → s2.regs.lookup x = s0.regs.lookup x) ∧
  ∃ stBid flush sb soff,
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) ∧
    DeflateFastPre2 prog gEnv m0 os0 s2.mem s2.os [.ptr stBid 0, .int .i32 flush] ∧
    BlockPostComposes prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush] s2.mem ∧
    readNatField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "lookahead" = some 0 ∧
    readField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    readNatField? prog.tags s2.mem (.ptr sb soff) "z_stream_s" "avail_in" = some 0 ∧
    flush.toInt ≠ 0

/-- Narrowed obligation 1: one iteration of the loop body from an invariant state. -/
def HuffBodyVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = huffRegs0 stBid flush → s0.stack = [] →
    blockLoopInv prog gEnv m0 os0 s0 n s1 →
    (∀ s2, blockLoopMeas prog.tags s2 < n →
      blockLoopInv prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.normal s2) →
    (∀ s2, blockLoopMeas prog.tags s2 < n →
      blockLoopInv prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.onContinue s2) →
    (∀ s2, HuffBreakState prog gEnv m0 os0 s0 s2 → K.onBreak s2) →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (huffForBody prog gEnv m0 os0)

/-- Narrowed obligation 2: the statements after the loop, from a `break` state. -/
def HuffTailVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (s0 s2 : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = huffRegs0 stBid flush → s0.stack = [] →
    HuffBreakState prog gEnv m0 os0 s0 s2 →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s2 (huffTail prog gEnv m0 os0)

theorem deflateHuffVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (hbody : HuffBodyVC prog gEnv m0 os0 userExt ffw ftfb ffp flm)
    (htail : HuffTailVC prog gEnv m0 os0 userExt ffw ftfb ffp flm) :
    DeflateHuffVC prog gEnv m0 os0 userExt ffw ftfb ffp flm := by
  unfold DeflateHuffVC
  rw [vcFn_nonVoid rfl rfl rfl, deflateHuffAnn_shape]
  rintro m os args _ _ hp
  obtain ⟨stBid, flush, hargs, _⟩ := hp.2
  subst hargs
  dsimp only [deflateTU_fn_deflate_huff, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map, List.take]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk]
  apply vcStmtGen_forLoop_intro
  · exact ⟨rfl, rfl, fun _ _ => rfl, ⟨_, rfl⟩, stBid, flush, rfl, rfl, hp, blockPostComposes_refl, rfl⟩
  · intro n s1 hinv
    exact hbody _ _ s1 n stBid flush rfl rfl rfl rfl hinv (fun s2 h1 h2 => ⟨h1, h2⟩) (fun s2 h1 h2 => ⟨h1, h2⟩)
      (fun s2 hb => htail _ _ s2 stBid flush rfl rfl rfl rfl hb (fun rv m' os' h => h)) (fun rv m' os' h => h)

end Zlib.Proof

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem SymState.exitBlock_self_bl (s : SymState) {L S : Nat} (hl : s.regs.length = L)
    (hs : s.stack.length = S) : s.exitBlock L S = s := by
  obtain ⟨r, stk, m, os⟩ := s
  simp only at hl hs
  subst hl hs
  simp only [SymState.exitBlock, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]

def huffS1 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match huffForBody prog gEnv m0 os0 with
  | .block (s :: _) => s
  | _ => .nop

def huffS2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match huffForBody prog gEnv m0 os0 with
  | .block (_ :: s :: _) => s
  | _ => .nop

def huffRest2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : List AnnStmt :=
  match huffForBody prog gEnv m0 os0 with
  | .block (_ :: _ :: t) => t
  | _ => []

theorem huffForBody_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    huffForBody prog gEnv m0 os0 =
      .block (huffS1 prog gEnv m0 os0 :: huffS2 prog gEnv m0 os0 :: huffRest2 prog gEnv m0 os0) := rfl

/-- State after the `if (lookahead == 0) { fill_window ... }` prologue (no exit taken). -/
def HuffMid (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat)
    (s2 : SymState) : Prop :=
  s2.os = s0.os ∧ s2.stack = s0.stack ∧
  (∀ x, x ≠ "bflush" → s2.regs.lookup x = s0.regs.lookup x) ∧
  (∃ v, s2.regs.lookup "bflush" = some (v, .int .i32)) ∧
  ∃ stBid flush,
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) ∧
    DeflateFastPre2 prog gEnv m0 os0 s2.mem s2.os [.ptr stBid 0, .int .i32 flush] ∧
    BlockPostComposes prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush] s2.mem ∧
    (∃ look, readNatField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "lookahead" = some look ∧
      1 ≤ look) ∧
    blockLoopMeas prog.tags s2 = n

/-- Narrowed obligation 1a: the prologue `if (s->lookahead == 0) { fill_window(s); ... }`. -/
def HuffS1VC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = huffRegs0 stBid flush → s0.stack = [] →
    blockLoopInv prog gEnv m0 os0 s0 n s1 →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      HuffMid prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      HuffBreakState prog gEnv m0 os0 s0 s2 → K.onBreak s2) →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (huffS1 prog gEnv m0 os0)

/-- Narrowed obligation 1b: `match_length = 0`, the inline tally, `lookahead--; strstart++`,
`if (bflush) FLUSH_BLOCK(s, 0)`, from a `HuffMid` state. -/
def HuffRestVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = huffRegs0 stBid flush → s0.stack = [] →
    HuffMid prog gEnv m0 os0 s0 n s1 →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      blockLoopMeas prog.tags s2 < n →
      blockLoopInv prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.normal s2) →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (huffS2 prog gEnv m0 os0 :: huffRest2 prog gEnv m0 os0)

theorem huffBodyVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {ffw : FillWindowSpec2 prog gEnv m0 os0 userExt} {ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt}
    {ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt} {flm : LongestMatchSpecB prog gEnv m0 os0 userExt}
    (h1 : HuffS1VC prog gEnv m0 os0 userExt ffw ftfb ffp flm)
    (h2 : HuffRestVC prog gEnv m0 os0 userExt ffw ftfb ffp flm) :
    HuffBodyVC prog gEnv m0 os0 userExt ffw ftfb ffp flm := by
  intro K s0 s1 n stBid flush hl1 hl2 hr0 hs0 hinv hN _ hB hR
  obtain ⟨r, stk, m, os⟩ := s1
  rw [huffForBody_shape, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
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

end Zlib.Proof
