import Zlib.Proof.Trees.Flush.Block.Entry

/-!
# `_tr_flush_block`: stage decomposition of the body VC (`Zlib.Proof.TreesFlushBlockStages`)

`tfbRest_of_stages` splits `TfbRestObl` at two join points chosen by the caller:

* `J0` — after `if (s->level > 0) {…} else {…}` (stage ii; `tfbIf0`),
* `J3` — after the three-arm block choice (stages iii-v; `tfbIf3`),

leaving the tail `init_block(s); if (last) bi_windup(s);` (stage vi; `tfbTail`).
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore

def tfbIf0 : AnnStmt :=
  match tfbRest with
  | a :: _ => a
  | _ => .nop

def tfbIf3 : AnnStmt :=
  match tfbRest with
  | _ :: b :: _ => b
  | _ => .nop

def tfbTail : List AnnStmt := tfbRest.drop 2

theorem tfbRest_eq : tfbRest = tfbIf0 :: tfbIf3 :: tfbTail := rfl

def tfbInit : AnnStmt :=
  match tfbTail with
  | a :: _ => a
  | _ => .nop

def tfbIf7 : AnnStmt :=
  match tfbTail with
  | _ :: b :: _ => b
  | _ => .nop

theorem tfbTail_eq : tfbTail = [tfbInit, tfbIf7] := rfl

/-- Join continuation: normal exit into `J`, no other exits. -/
def kJ (J : SymState → Prop) : ContPost :=
  { normal := J
    onBreak := fun _ => False
    onContinue := fun _ => False
    onReturn := fun _ _ _ => False
    onGoto := fun _ _ => False }

theorem kJ_le (J : SymState → Prop) (k : ContPost) (hJ : ∀ s, J s → k.normal s) : (kJ J).Le k :=
  ⟨hJ, fun _ h => h.elim, fun _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ h => h.elim⟩

/-- Parameters of the join predicates: pre-state memory/OS and the four arguments. -/
abbrev TfbJoin := Mem → OSState → DeflateWitness → Val → BV64 → BV32 → SymState → Prop

theorem tfbRest_of_stages {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J0 J3 : TfbJoin)
    (hpro : ∀ m os dw bufPtr storedLen last,
      TrFlushBlockPre prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
      vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
        (kJ (J0 m os dw bufPtr storedLen last))
        { regs := tfbRegs0 dw.stBid bufPtr storedLen last, stack := [], mem := m, os := os } tfbIf0)
    (harm : ∀ m os dw bufPtr storedLen last (s : SymState),
      TrFlushBlockPre prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
      (bufPtr = .null ∨ ∃ pb poff, bufPtr = .ptr pb poff) →
      J0 m os dw bufPtr storedLen last s →
      vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
        (kJ (J3 m os dw bufPtr storedLen last)) s tfbIf3)
    (htail : ∀ m os dw bufPtr storedLen last (s : SymState),
      TrFlushBlockPre prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
      J3 m os dw bufPtr storedLen last s →
      vcStmtListGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
        (tfbK (FrozenTrFlushBlockPost prog gEnv m0 os0 m os
          [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last])) s tfbTail) :
    TfbRestObl h userExt := by
  intro m os dw bufPtr storedLen last hpre hbt
  rw [tfbRest_eq, vcStmtListGen_cons_mk]
  refine vcStmtGen_mono (kJ_le _ _ (fun s hs => ?_)) (hpro m os dw bufPtr storedLen last hpre)
  rcases s with ⟨r, stk, ms, oss⟩
  dsimp only
  rw [tfbTail_eq, vcStmtListGen_cons_mk]
  refine vcStmtGen_mono (kJ_le _ _ (fun s3 hs3 => ?_)) (harm m os dw bufPtr storedLen last _ hpre hbt hs)
  have := htail m os dw bufPtr storedLen last s3 hpre hs3
  rw [tfbTail_eq] at this
  exact this

end Zlib.Proof.TreesFlushBlock
