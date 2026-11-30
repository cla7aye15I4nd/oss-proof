import Zlib.Proof.Deflate.Stored.Decls

/-!
# `deflate_stored`: the first-loop body split into the length computation (statements 1-10) and the
emission (statements 11-18) (`Zlib.Proof.DeflateStoredBody`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem SymState.exitBlock_self_ds (s : SymState) {L S : Nat} (hl : s.regs.length = L)
    (hs : s.stack.length = S) : s.exitBlock L S = s := by
  obtain ⟨r, stk, m, os⟩ := s
  simp only at hl hs
  subst hl hs
  simp only [SymState.exitBlock, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]

/-- First statement of the loop body (`len = MAX_STORED;`). -/
def dsBodyHd (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match dsDoBody prog gEnv m0 os0 with
  | .block (a :: _) => a
  | _ => .nop

/-- Statements 2-10: `have = ...; if (avail_out < have) break; ...; last = ...;`. -/
def dsBodyATl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : List AnnStmt :=
  match dsDoBody prog gEnv m0 os0 with
  | .block (_ :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: _) => [a2, a3, a4, a5, a6, a7, a8, a9, a10]
  | _ => []

/-- Statements 11-18: `_tr_stored_block`, the four length bytes, `flush_pending`, the two copies. -/
def dsBodyB (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : List AnnStmt :=
  match dsDoBody prog gEnv m0 os0 with
  | .block (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: b) => b
  | _ => []

theorem dsDoBody_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    dsDoBody prog gEnv m0 os0 =
      .block (dsBodyHd prog gEnv m0 os0 :: (dsBodyATl prog gEnv m0 os0 ++ dsBodyB prog gEnv m0 os0)) := rfl

/-- State after statement 10 (`last = flush == Z_FINISH && all ? 1 : 0;`): the loop did not break, the
locals hold the computed lengths, memory is that of the loop head. -/
def DsMidA (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat)
    (s2 : SymState) : Prop :=
  s2.os = s0.os ∧ s2.stack = s0.stack ∧
  (∀ x, x ∉ dsLoopLocals → s2.regs.lookup x = s0.regs.lookup x) ∧
  ∃ stBid flush mb sb soff, ∃ len left hv : BitVec IntKind.u32.bits, ∃ allv lastv : BitVec IntKind.i32.bits,
    ∃ bv aIn aOut ss : Nat, ∃ bks : Int,
    s0.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) ∧
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) ∧
    s0.regs.lookup "min_block" = some (.int .u32 mb, .int .u32) ∧
    s2.regs.lookup "len" = some (.int .u32 len, .int .u32) ∧
    s2.regs.lookup "left" = some (.int .u32 left, .int .u32) ∧
    s2.regs.lookup "have" = some (.int .u32 hv, .int .u32) ∧
    s2.regs.lookup "all" = some (.int .i32 allv, .int .i32) ∧
    s2.regs.lookup "last" = some (.int .i32 lastv, .int .i32) ∧
    StoredLoopState prog gEnv m0 os0 s0.mem s2.mem s2.os stBid flush ∧
    storedLoopMeas prog.tags s2 = n ∧
    readField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    readNatField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "bi_valid" = some bv ∧
    readNatField? prog.tags s2.mem (.ptr sb soff) "z_stream_s" "avail_in" = some aIn ∧
    readNatField? prog.tags s2.mem (.ptr sb soff) "z_stream_s" "avail_out" = some aOut ∧
    readNatField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
    readIntField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "block_start" = some bks ∧
    (bv + 42) / 8 ≤ aOut ∧ hv.toNat = aOut - (bv + 42) / 8 ∧
    (left.toNat : Int) = (ss : Int) - bks ∧
    len.toNat = min (if left.toNat < 65535 ∧ aIn < 65535 - left.toNat then left.toNat + aIn else 65535)
      hv.toNat ∧
    (allv = 0 ∨ allv = 1) ∧ (allv = 1 ↔ (left.toNat ≤ len.toNat ∧ len.toNat - left.toNat = aIn)) ∧
    ¬ (len.toNat < mb.toNat ∧ ((len.toNat = 0 ∧ flush.toInt ≠ 4) ∨ flush.toInt = 0 ∨ allv = 0)) ∧
    lastv = (if flush.toInt = 4 ∧ allv = 1 then 1 else 0)

/-- Obligation (segment 2a): statements 1-10 from the loop head. -/
def DsBodyAVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    storedLoopInv prog gEnv m0 os0 s0 n s1 →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      DsMidA prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      StoredLoopExit prog gEnv m0 os0 s0 s2 → K.onBreak s2) →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      K s1 (dsBodyHd prog gEnv m0 os0 :: dsBodyATl prog gEnv m0 os0)

/-- Obligation (segment 2b): statements 11-18 from a `DsMidA` state. -/
def DsBodyBVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s2 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsMidA prog gEnv m0 os0 s0 n s2 →
    (∀ s3, s3.regs.length = s2.regs.length → s3.stack.length = s2.stack.length →
      StoredIterEnd prog gEnv m0 os0 s0 n s3 → K.normal s3) →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      K s2 (dsBodyB prog gEnv m0 os0)

theorem dsBody_noLabel_A (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (lbl : String) :
    AnnStmt.annHasLabelList lbl (dsBodyHd prog gEnv m0 os0 :: dsBodyATl prog gEnv m0 os0) = false := rfl

theorem dsBody_noLabel_B (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (lbl : String) :
    AnnStmt.annHasLabelList lbl (dsBodyB prog gEnv m0 os0) = false := rfl

theorem dsBodyVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hA : DsBodyAVC h userExt) (hB : DsBodyBVC h userExt) :
    DsBodyVC h userExt := by
  intro K s0 s1 n stBid flush mb used hr0 hs0 hent hinv hN _ hBrk hR
  obtain ⟨r, stk, m, os⟩ := s1
  rw [dsDoBody_shape, vcStmtGen_block_cons_mk]
  show vcStmtListGen _ _ _ _ _ _ _ _ ((dsBodyHd prog gEnv m0 os0 :: dsBodyATl prog gEnv m0 os0) ++
    dsBodyB prog gEnv m0 os0)
  refine vcStmtListGen_append (J := fun s2 => s2.regs.length = r.length ∧ s2.stack.length = stk.length ∧
      DsMidA prog gEnv m0 os0 s0 n s2)
    (dsBody_noLabel_A prog gEnv m0 os0) (dsBody_noLabel_B prog gEnv m0 os0) ?_ ?_
  · exact hA _ s0 _ n stBid flush mb used hr0 hs0 hent hinv (fun s2 hl hs hm => ⟨hl, hs, hm⟩)
      (fun s2 hl hs hx => by
        show K.onBreak (s2.exitBlock r.length stk.length)
        rw [SymState.exitBlock_self_ds s2 hl hs]; exact hBrk s2 hx)
  · rintro s2 ⟨hl, hs, hm⟩
    exact hB _ s0 s2 n stBid flush mb used hr0 hs0 hent hm
      (fun s3 hl3 hs3 he => by
        show K.normal (s3.exitBlock r.length stk.length)
        rw [SymState.exitBlock_self_ds s3 (hl3.trans hl) (hs3.trans hs)]; exact hN s3 he) hR

/-- Top-level packaging: `deflate_stored` against `DeflateStoredPre2` / `FrozenDeflateBlockPost`,
given the remaining narrowed obligations (segments 2a, 2b, and 3-4). -/
noncomputable def deflateStoredSpecOf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hA : DsBodyAVC h userExt) (hB : DsBodyBVC h userExt) (htail : DsTailVC h userExt) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_stored
      (DeflateStoredPre2 prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  deflateStoredSpecOfVC h userExt (deflateStoredVC_of (dsBodyVC_of hA hB) htail)

end Zlib.Proof
