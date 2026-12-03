import Libpsl.Proof.LookupFile
import Libpsl.Proof.ApiHistory
import Libpsl.Proof.Psl.BuiltinApi
import Libpsl.Proof.Psl.PrivateScalars
import Libpsl.Proof.Psl.MetadataApi
import Libpsl.Proof.Psl.VersionApi
import Libpsl.Proof.Psl.CheckVersion
import Libpsl.Proof.Handles.FreeString
import Libpsl.Proof.Handles.FreeApi
import Libpsl.Proof.Psl.OutdatedApi
import Libpsl.Proof.Psl.Utf8LowerApi
import Libpsl.Proof.Psl.Sep.QueryErrno
import Libpsl.Proof.Psl.Sep.LoaderErrno

/-!
# Complete Sequential Memory Safety for `Libpsl` (`Libpsl.Proof.SequentialSafety`)

Closes `Libpsl.Spec.Goal.api_safety` and `Libpsl.Spec.Goal.sequential_safety` across ALL 22/22
public APIs in `Libpsl.apiContracts` and arbitrary finite `ApiAction` histories:
1. Proves `ErrnoGlobal4 view.errnoBlock m` is preserved across every C99 small step and every
   `RuntimeContracts` external call in `["stat"]` (`psl_builtin_outdated`) and
   `["strlen", "malloc", "strcpy"]` (`psl_str_to_utf8lower`), matching the `ErrnoGlobal4`
   preservation already returned by `QueryErrno` (5 query APIs), `LoaderErrno` (3 loader APIs),
   and `FramePreserved` (remaining 12 non-errno-modifying APIs).
2. Combines all 22 unconditional `ApiCallSafeAt` proofs into `all_api_contracts_safe_and_errno4`.
3. Inducts over `Star (ApiAction prog gEnv ext view) m0 m` to maintain
   `ApiGlobalsKept prog m0 m ∧ ErrnoGlobal4 view.errnoBlock m`, proving `Goal.api_safety` and
   `Goal.sequential_safety := ⟨Libpsl.Proof.lookup_safety, api_safety⟩`.
-/

namespace Libpsl.Proof

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic
open Libpsl.Spec Libpsl.Psl Libpsl.Contract Libpsl.External Libpsl.Proof.Psl

/-! ## 1. `ErrnoGlobal4` Preservation across C99 Small Steps & Restricted Externals -/

private def seqStateOS? : RunState → Option OSState
  | .running _ _ _ _ os _ => some os
  | .returned _ _ os => some os
  | .ub => none

private def seqStateMem? : RunState → Option Mem
  | .running _ _ _ m _ _ => some m
  | .returned _ m _ => some m
  | .ub => none

private def seqDetStepOSMem : DetStep → Option (OSState × Mem)
  | .next s' => do let o ← seqStateOS? s'; let m ← seqStateMem? s'; return (o, m)
  | .readUndefInt _ _ _ _ _ _ _ m os _ => some (os, m)
  | .allocStr _ _ _ _ _ _ m os _ => some (os, m)
  | .allocLocal _ _ _ _ _ m os _ => some (os, m)
  | .callFn _ _ _ _ _ _ _ m os _ => some (os, m)

theorem writeBytes_preserves_errnoGlobal4 {eBlk : BlockId} {m m' : Mem}
    {dst : BlockId} {off : Int64} {bs : List MemByte}
    (hg : ErrnoGlobal4 eBlk m) (hw : m.writeBytes dst off bs = some m') :
    ErrnoGlobal4 eBlk m' := by
  obtain ⟨blk, hb, hk, hp, hsz⟩ := hg
  by_cases hEq : eBlk = dst
  · subst hEq
    exact ⟨_, writeBytes_blocks_eq hb hw, hk, hp, hsz⟩
  · exact ⟨blk, (writeBytes_blocks_ne hw hEq).trans hb, hk, hp, hsz⟩

private theorem writeVal_preserves_errnoGlobal4 {eBlk : BlockId} {m m' : Mem}
    {dst : BlockId} {off : Int64} {ty : CTy} {v : Val}
    (hg : ErrnoGlobal4 eBlk m) (hw : writeVal m dst off ty v = some m') :
    ErrnoGlobal4 eBlk m' := by
  obtain ⟨bs, hwb⟩ := writeVal_writeBytes hw
  exact writeBytes_preserves_errnoGlobal4 hg hwb

private theorem writePlace_preserves_errnoGlobal4 {tags : TypeEnv} {eBlk : BlockId} {m m' : Mem}
    {dst : BlockId} {off : Int64} {ty : CTy} {rv r : ExprRes}
    (hg : ErrnoGlobal4 eBlk m) (hw : writePlace tags m dst off ty rv = some (r, m')) :
    ErrnoGlobal4 eBlk m' := by
  obtain ⟨bs, hwb⟩ := writePlace_writeBytes hw
  exact writeBytes_preserves_errnoGlobal4 hg hwb

theorem alloc_preserves_errnoGlobal4 {eBlk : BlockId} {m : Mem} {sz al : Nat}
    {perm : Perm} {kind : AllocKind} {base : UInt64} {init : Nat → MemByte}
    {hsz : sz < ptrDiffLimit} {hal : 0 < al} {hba : base.toNat % al = 0}
    (hg : ErrnoGlobal4 eBlk m) :
    ErrnoGlobal4 eBlk (m.alloc sz al perm kind base init hsz hal hba).2 := by
  obtain ⟨blk, hb, hk, hp, hszE⟩ := hg
  have hne : eBlk ≠ m.nextBlock := Nat.ne_of_lt (lt_nextBlock_of_some hb)
  exact ⟨blk, (alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne).trans hb, hk, hp, hszE⟩

theorem free_preserves_errnoGlobal4 {eBlk b : BlockId} {m m' : Mem}
    (hg : ErrnoGlobal4 eBlk m) (hf : m.free b = some m') :
    ErrnoGlobal4 eBlk m' := by
  obtain ⟨blk, hb, hk, hp, hsz⟩ := hg
  exact ⟨blk, free_preserves_global hb hk hf, hk, hp, hsz⟩

theorem freeStack_preserves_errnoGlobal4 {eBlk : BlockId} {m : Mem} (bids : List BlockId)
    (hg : ErrnoGlobal4 eBlk m) : ErrnoGlobal4 eBlk (m.freeStack bids) := by
  obtain ⟨blk, hb, hk, hp, hsz⟩ := hg
  exact ⟨blk, freeStack_blocks_mem_nonstack m bids hb (by rw [hk]; decide), hk, hp, hsz⟩

private theorem unwindBreak_preserves_errnoGlobal4 {eBlk : BlockId} {m m' : Mem}
    {env env' : Env} {blks blks' : List BlockId} {k k' : Cont}
    (hg : ErrnoGlobal4 eBlk m) (hu : unwindBreak m env blks k = some (env', blks', m', k')) :
    ErrnoGlobal4 eBlk m' := by
  induction k generalizing m env blks with
  | stmts _ rest ih => exact ih hg hu
  | blockEnd _ _ rest ih => exact ih (freeStack_preserves_errnoGlobal4 blks hg) hu
  | loop _ _ _ _ _ | switchCont _ => cases hu; exact hg
  | stop _ | callFrame _ _ _ _ _ _ _ => cases hu

private theorem unwindContinue_preserves_errnoGlobal4 {eBlk : BlockId} {m m' : Mem}
    {env env' : Env} {blks blks' : List BlockId} {k k' : Cont}
    {c? stp? : Option CExpr} {body : CStmt} {isDo : Bool}
    (hg : ErrnoGlobal4 eBlk m)
    (hu : unwindContinue m env blks k = some (c?, stp?, body, isDo, env', blks', m', k')) :
    ErrnoGlobal4 eBlk m' := by
  induction k generalizing m env blks with
  | stmts _ rest ih | switchCont rest ih => exact ih hg hu
  | blockEnd _ _ rest ih => exact ih (freeStack_preserves_errnoGlobal4 blks hg) hu
  | loop _ _ _ _ _ => cases hu; exact hg
  | stop _ | callFrame _ _ _ _ _ _ _ => cases hu

private theorem unwindReturn_preserves_errnoGlobal4 {eBlk : BlockId} {m m' : Mem}
    {env' : Env} {blks blks' : List BlockId} {rt : CTy} {fs : List ExprFrame}
    {ctx : ExprCtx} {k k' : Cont}
    (hg : ErrnoGlobal4 eBlk m)
    (hu : unwindReturn m blks k = some (env', blks', rt, m', fs, ctx, k')) :
    ErrnoGlobal4 eBlk m' := by
  induction k generalizing m blks with
  | stmts _ rest ih | loop _ _ _ _ rest ih | switchCont rest ih => exact ih hg hu
  | blockEnd _ _ rest ih => exact ih (freeStack_preserves_errnoGlobal4 blks hg) hu
  | callFrame _ _ _ _ _ _ _ => cases hu; exact freeStack_preserves_errnoGlobal4 blks hg
  | stop _ => cases hu

private theorem gotoInCont_preserves_errnoGlobal4 {eBlk : BlockId} {lbl : String} {m m' : Mem}
    {env env' : Env} {blks blks' : List BlockId} {st' : CStmt} {k k' : Cont}
    (hg : ErrnoGlobal4 eBlk m)
    (hu : gotoInCont lbl m env blks k = some (st', env', blks', m', k')) :
    ErrnoGlobal4 eBlk m' := by
  induction k generalizing m env blks with
  | stop _ => cases hu
  | stmts ss rest ih =>
    unfold gotoInCont at hu
    cases hfind : findInStmts lbl env blks rest ss with
    | some r => rw [hfind] at hu; cases hu; exact hg
    | none => rw [hfind] at hu; exact ih hg hu
  | blockEnd _ _ rest ih => exact ih (freeStack_preserves_errnoGlobal4 blks hg) hu
  | loop c? stp? body isDo rest ih =>
    unfold gotoInCont at hu
    cases hfind : findInStmt lbl env blks body (.loop c? stp? body isDo rest) with
    | some r => rw [hfind] at hu; cases hu; exact hg
    | none => rw [hfind] at hu; exact ih hg hu
  | switchCont rest ih => exact ih hg hu
  | callFrame re rb rt fnBody fs ctx rest =>
    unfold gotoInCont at hu
    cases hfind : findInStmt lbl env blks fnBody (.callFrame re rb rt fnBody fs ctx rest) with
    | some r => rw [hfind] at hu; cases hu; exact hg
    | none => rw [hfind] at hu; cases hu

private theorem pushCallParams_preserves_errnoGlobal4 {tags : TypeEnv} {eBlk : BlockId}
    {m m' : Mem} {base : Nat → UInt64} {idx : Nat} {ps : List (Param × Val)}
    {env env' : Env} {blks blks' : List BlockId}
    (hg : ErrnoGlobal4 eBlk m)
    (hp : pushCallParams tags m base idx ps env blks = some (env', blks', m')) :
    ErrnoGlobal4 eBlk m' := by
  induction ps generalizing idx m env blks with
  | nil => cases hp; exact hg
  | cons hd tl ih =>
    rcases hd with ⟨p, v⟩
    unfold pushCallParams at hp
    dsimp only at hp
    split at hp
    · split at hp
      · split at hp
        · simp only [Option.bind_eq_some_iff] at hp
          obtain ⟨m2, hwr, hrest⟩ := hp
          exact ih (writeVal_preserves_errnoGlobal4 (alloc_preserves_errnoGlobal4 hg) hwr) hrest
        · cases hp
      · cases hp
    · cases hp

private theorem stepCompInit_mem_eq {ty : CTy} {buf : List MemByte} {fs : List ExprFrame}
    {m m' : Mem} {mods mods' : ModSet} {todo : List (Nat × CTy × Sum CExpr (List UInt8))}
    {es' : ExprState} (h : Sem.stepCompInit ty buf fs m mods todo = some (es', m', mods')) :
    m' = m := by
  induction todo generalizing buf with
  | nil => cases h; rfl
  | cons hd tl ih =>
    rcases hd with ⟨off, fty, item⟩
    cases item with
    | inl _ => cases h; rfl
    | inr _ =>
      unfold Sem.stepCompInit at h
      simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨buf1, _, h1⟩ := h; exact ih h1

private theorem stepExprPure_preserves_errnoGlobal4 {prog : Prog} {cfg : PointerConfig}
    {eBlk : BlockId} {env : Env} {m m' : Mem} {mods mods' : ModSet} {es es' : ExprState}
    (hg : ErrnoGlobal4 eBlk m)
    (h : stepExprPure prog cfg env m mods es = some (es', m', mods')) :
    ErrnoGlobal4 eBlk m' := by
  unfold stepExprPure at h
  split at h
  all_goals try cases h
  all_goals try exact hg
  all_goals try (
    simp only [Option.map_eq_some_iff] at h
    rcases h with ⟨_, _, h1⟩; cases h1; exact hg)
  all_goals try (
    simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure,
      Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, _, rfl, rfl⟩; exact hg)
  · split at h
    · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, h1⟩; cases h1; exact hg
    · split at h
      · cases h; exact hg
      · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, h1⟩; cases h1; exact hg
  · split at h <;> cases h
    exact hg
  · simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, _, _, m1, hwb, _, rfl, _⟩
    exact writeBytes_preserves_errnoGlobal4 hg hwb
  · simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, _, _, m1, hwb, _, rfl, _⟩
    exact writeBytes_preserves_errnoGlobal4 hg hwb
  · split at h
    all_goals first
      | (simp only [bind, Option.bind_eq_some_iff] at h; rcases h with ⟨_, _, hsc⟩; rw [stepCompInit_mem_eq hsc]; exact hg)
      | (split at h <;> cases h <;> exact hg)
  · simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure] at h
    rcases h with ⟨b, _, h1⟩; cases b <;> (cases h1; exact hg)
  · simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure] at h
    rcases h with ⟨b, _, h1⟩; cases b <;> (cases h1; exact hg)
  · split at h
    · split at h
      · simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, _, _, rfl, _⟩; exact hg
      · cases h
    · simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure] at h
      rcases h with ⟨_, _, h1⟩
      split at h1
      · cases h1; exact hg
      · cases h1
    · cases h
  · split at h
    · simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure] at h
      rcases h with ⟨_, _, _, _, h1⟩
      split at h1
      · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨_, _, _, rfl, _⟩; exact hg
      · cases h1
    · cases h
  · simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, _, _, _, rfl, _⟩; exact hg
  · split at h
    · split at h
      · simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, _, _, _, _, rfl, _⟩; exact hg
      · cases h
    · cases h
  · dsimp only at h
    simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure] at h
    rcases h with ⟨_, _, h1⟩
    split at h1
    · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨⟨_, m1⟩, hwp, _, rfl, _⟩
      exact writePlace_preserves_errnoGlobal4 hg hwp
    · split at h1
      · split at h1
        · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h1
          rcases h1 with ⟨_, _, ⟨_, m1⟩, hwp, _, rfl, _⟩
          exact writePlace_preserves_errnoGlobal4 hg hwp
        · cases h1
      · simp only [Option.bind_eq_some_iff] at h1
        rcases h1 with ⟨_, _, h2⟩
        split at h2
        · simp only [Option.bind_eq_some_iff] at h2
          rcases h2 with ⟨⟨_, iv⟩, _, h3⟩
          split at h3
          · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h3
            rcases h3 with ⟨_, _, _, _, _, rfl, _⟩; exact hg
          · cases h3
        · cases h2
  · dsimp only at h
    simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, _, _, _, _, m1, hwv, _, rfl, _⟩
    exact writeVal_preserves_errnoGlobal4 hg hwv
  · simp only [bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨_, _, hsc⟩; rw [stepCompInit_mem_eq hsc]; exact hg

private theorem stepDet_preserves_os_errnoGlobal4 {prog : Prog} {cfg : PointerConfig}
    {eBlk : BlockId} {s : RunState} {d : DetStep}
    (hd : stepDet prog cfg s = some d)
    (hos : ∀ o, seqStateOS? s = some o → o.errnoBlk = eBlk)
    (hgl : ∀ m, seqStateMem? s = some m → ErrnoGlobal4 eBlk m) :
    ∀ o m, seqDetStepOSMem d = some (o, m) → o.errnoBlk = eBlk ∧ ErrnoGlobal4 eBlk m := by
  cases s with
  | ub | returned _ _ _ => cases hd
  | running ctrl env blks m os k =>
    have hos0 : os.errnoBlk = eBlk := hos os rfl
    have hgl0 : ErrnoGlobal4 eBlk m := hgl m rfl
    cases ctrl with
    | expr es ctx mods =>
      cases es with
      | eval w e fs =>
        cases w <;> cases e <;> unfold stepDet at hd <;> dsimp only at hd
        all_goals try (cases hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩)
        all_goals (
          simp only [Option.map_eq_some_iff] at hd
          rcases hd with ⟨⟨_, m', _⟩, hp, rfl⟩
          intro o' m'' h; cases h
          exact ⟨hos0, stepExprPure_preserves_errnoGlobal4 hgl0 hp⟩)
      | ret rv fs =>
        cases fs with
        | nil =>
          cases rv with
          | lval _ _ _ =>
            cases ctx <;> unfold stepDet at hd <;> dsimp only at hd <;>
              first
              | (cases hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩)
              | (cases hd; dsimp only [seqDetStepOSMem]; split <;> (intro o' m' h; cases h; exact ⟨hos0, hgl0⟩))
              | cases hd
          | structVal bs _ =>
            cases ctx with
            | returnVal =>
              unfold stepDet at hd; dsimp only at hd
              cases hsu : k.topRetTy.unqual <;> simp only [hsu] at hd
              all_goals first
                | cases hd
                | (split at hd <;> cases hd <;> (
                    cases hu : unwindReturn m blks k with
                    | none =>
                      intro o' m' h
                      simp only [seqDetStepOSMem, seqStateOS?, seqStateMem?, bind, Option.bind, pure,
                        Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact ⟨hos0, freeStack_preserves_errnoGlobal4 blks hgl0⟩
                    | some res =>
                      rcases res with ⟨_, _, _, m', _, _, _⟩
                      intro o' m'' h
                      simp only [seqDetStepOSMem, seqStateOS?, seqStateMem?, bind, Option.bind, pure,
                        Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact ⟨hos0, unwindReturn_preserves_errnoGlobal4 hgl0 hu⟩))
            | _ =>
              unfold stepDet at hd; dsimp only at hd
              first
              | (cases hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩)
              | (cases hd; dsimp only [seqDetStepOSMem]; split <;> (intro o' m' h; cases h; exact ⟨hos0, hgl0⟩))
              | cases hd
          | rval v ty =>
            cases ctx <;> unfold stepDet at hd <;> dsimp only at hd
            · cases v <;> (cases hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩)
            · cases hv : k.topRetTy.isVoid with
              | true =>
                simp only [hv, ↓reduceIte, Option.some.injEq] at hd; subst hd
                cases hu : unwindReturn m blks k with
                | none =>
                  intro o' m' h
                  simp only [seqDetStepOSMem, seqStateOS?, seqStateMem?, bind, Option.bind, pure,
                    Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  exact ⟨hos0, freeStack_preserves_errnoGlobal4 blks hgl0⟩
                | some res =>
                  rcases res with ⟨_, _, _, m', _, _, _⟩
                  intro o' m'' h
                  simp only [seqDetStepOSMem, seqStateOS?, seqStateMem?, bind, Option.bind, pure,
                    Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  exact ⟨hos0, unwindReturn_preserves_errnoGlobal4 hgl0 hu⟩
              | false =>
                simp only [hv, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hd
                rcases hd with ⟨cv, _, rfl⟩
                cases hu : unwindReturn m blks k with
                | none =>
                  intro o' m' h
                  simp only [seqDetStepOSMem, seqStateOS?, seqStateMem?, bind, Option.bind, pure,
                    Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  exact ⟨hos0, freeStack_preserves_errnoGlobal4 blks hgl0⟩
                | some res =>
                  rcases res with ⟨_, _, _, m', _, _, _⟩
                  intro o' m'' h
                  simp only [seqDetStepOSMem, seqStateOS?, seqStateMem?, bind, Option.bind, pure,
                    Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  exact ⟨hos0, unwindReturn_preserves_errnoGlobal4 hgl0 hu⟩
            · cases v <;> (cases hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩)
            · simp only [Option.bind_some, Option.map_eq_some_iff] at hd
              rcases hd with ⟨b, _, rfl⟩
              intro o' m'' h; cases h; exact ⟨hos0, hgl0⟩
            · simp only [Option.bind_some, Option.map_eq_some_iff] at hd
              rcases hd with ⟨b, _, rfl⟩; cases b <;> (intro o' m' h; cases h; exact ⟨hos0, hgl0⟩)
            · simp only [Option.bind_some, Option.map_eq_some_iff] at hd
              rcases hd with ⟨b, _, rfl⟩; cases b <;> (intro o' m' h; cases h; exact ⟨hos0, hgl0⟩)
            · simp only [Option.bind_some, Option.map_eq_some_iff] at hd
              rcases hd with ⟨b, _, rfl⟩; cases b <;> (intro o' m' h; cases h; exact ⟨hos0, hgl0⟩)
            · cases v <;> (cases hd; dsimp only [seqDetStepOSMem]; split <;> (intro o' m' h; cases h; exact ⟨hos0, hgl0⟩))
            · simp only [Option.bind_some, Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨_, iv⟩, _, rfl⟩
              cases findSwitchTarget iv _ <;> (intro o' m' h; cases h; exact ⟨hos0, hgl0⟩)
        | cons f rest =>
          cases f with
          | derefF w =>
            cases w <;> cases rv <;> unfold stepDet at hd <;> dsimp only at hd
            all_goals try (
              simp only [Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨_, m', _⟩, hp, rfl⟩
              intro o' m'' h; cases h; exact ⟨hos0, stepExprPure_preserves_errnoGlobal4 hgl0 hp⟩)
            rename_i v ty
            cases v <;> dsimp only at hd
            all_goals try (
              simp only [Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨_, m', _⟩, hp, rfl⟩
              intro o' m'' h; cases h; exact ⟨hos0, stepExprPure_preserves_errnoGlobal4 hgl0 hp⟩)
            cases hp : stepExprPure prog cfg env m mods (.ret (.rval (.ptr _ _) ty) (.derefF .rval :: rest)) with
            | some res =>
              rcases res with ⟨_, m', _⟩; rw [hp, Option.some.injEq] at hd; subst hd
              intro o' m'' h; cases h; exact ⟨hos0, stepExprPure_preserves_errnoGlobal4 hgl0 hp⟩
            | none =>
              rw [hp] at hd; simp only [Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨_, _⟩, _, rfl⟩; intro o' m'' h; cases h; exact ⟨hos0, hgl0⟩
          | callFnF args =>
            cases args <;> cases rv <;> unfold stepDet at hd <;> dsimp only at hd
            all_goals try (
              simp only [Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨_, m', _⟩, hp, rfl⟩
              intro o' m'' h; cases h; exact ⟨hos0, stepExprPure_preserves_errnoGlobal4 hgl0 hp⟩)
            rename_i v ty
            cases v <;> dsimp only at hd
            all_goals try (
              simp only [Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨_, m', _⟩, hp, rfl⟩
              intro o' m'' h; cases h; exact ⟨hos0, stepExprPure_preserves_errnoGlobal4 hgl0 hp⟩)
            cases hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩
          | callArgF sym fnTy done todo =>
            cases todo <;> cases rv <;> unfold stepDet at hd <;> dsimp only at hd
            all_goals first
              | (cases hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩)
              | (simp only [Option.map_eq_some_iff] at hd
                 rcases hd with ⟨⟨_, m', _⟩, hp, rfl⟩
                 intro o' m'' h; cases h; exact ⟨hos0, stepExprPure_preserves_errnoGlobal4 hgl0 hp⟩)
              | (rename_i v _; cases v <;> (dsimp only at hd; cases hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩))
          | unaryF _ | binLhsF _ _ | binRhsF _ _ _ | logAndF _ | logAndEndF | logOrF _ | logOrEndF
          | condF _ _ | commaF _ | castF _ | addrOfF | indexBaseF _ _ | indexIdxF _ _ _
          | memberF _ _ | arrowF _ _ | assignLhsF _ _ | assignRhsF _ _ _ _ | incDecF _
          | compInitF _ _ _ _ _ =>
            unfold stepDet at hd; dsimp only at hd
            simp only [Option.map_eq_some_iff] at hd
            rcases hd with ⟨⟨_, m', _⟩, hp, rfl⟩
            intro o' m'' h; cases h; exact ⟨hos0, stepExprPure_preserves_errnoGlobal4 hgl0 hp⟩
    | stmt st =>
      cases st with
      | nop =>
        cases k with
        | stmts ss _ => cases ss <;> (cases hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩)
        | switchCont _ | stop _ | callFrame _ _ _ _ _ _ _ =>
          cases hd; intro o' m' h; cases h
          first | exact ⟨hos0, hgl0⟩ | exact ⟨hos0, freeStack_preserves_errnoGlobal4 blks hgl0⟩
        | blockEnd _ _ _ =>
          cases hd; intro o' m' h; cases h; exact ⟨hos0, freeStack_preserves_errnoGlobal4 blks hgl0⟩
        | loop c? stp? body isDo rest =>
          cases hd; dsimp only [seqDetStepOSMem, loopNext]
          cases isDo <;> cases stp? <;> cases c? <;> (intro o' m' h; cases h; exact ⟨hos0, hgl0⟩)
      | expr _ | decl _ | ifStmt _ _ _ | whileStmt _ _ | doWhileStmt _ _
      | switchStmt _ _ | caseStmt _ _ | defaultStmt _ | labelStmt _ _ | fallthrough =>
        cases hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩
      | asmStmt _ _ _ _ => cases hd
      | decls ds =>
        cases ds with
        | nil => cases hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩
        | cons d rest =>
          unfold stepDet at hd; dsimp only at hd
          cases hs : d.isStatic with
          | true => simp only [hs, ↓reduceIte, Option.some.injEq] at hd; subst hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩
          | false =>
            simp only [hs, Bool.false_eq_true, ↓reduceIte] at hd
            cases hi : d.init? with
            | none => simp only [hi, Option.some.injEq] at hd; subst hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩
            | some iv => cases iv <;> simp only [hi] at hd <;> first | (cases hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩) | cases hd
      | block ss => cases ss <;> (cases hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩)
      | forStmt init? c? _ _ => cases init? <;> cases c? <;> (cases hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩)
      | breakStmt =>
        unfold stepDet at hd; dsimp only at hd
        simp only [Option.map_eq_some_iff] at hd
        rcases hd with ⟨⟨_, _, m', _⟩, hu, rfl⟩
        intro o' m'' h; cases h; exact ⟨hos0, unwindBreak_preserves_errnoGlobal4 hgl0 hu⟩
      | continueStmt =>
        unfold stepDet at hd; dsimp only at hd
        simp only [Option.map_eq_some_iff] at hd
        rcases hd with ⟨⟨c?, stp?, body, isDo, _, _, m', _⟩, hu, rfl⟩
        have hgl' := unwindContinue_preserves_errnoGlobal4 hgl0 hu
        dsimp only [seqDetStepOSMem, loopNext]
        cases isDo <;> cases stp? <;> cases c? <;> (intro o' m'' h; cases h; exact ⟨hos0, hgl'⟩)
      | gotoStmt _ =>
        unfold stepDet at hd; dsimp only at hd
        simp only [Option.map_eq_some_iff] at hd
        rcases hd with ⟨⟨_, _, _, m', _⟩, hu, rfl⟩
        intro o' m'' h; cases h; exact ⟨hos0, gotoInCont_preserves_errnoGlobal4 hgl0 hu⟩
      | returnStmt e? =>
        cases e? with
        | none =>
          unfold stepDet at hd; dsimp only at hd
          cases hv : k.topRetTy.isVoid with
          | true =>
            simp only [hv, ↓reduceIte, Option.some.injEq] at hd; subst hd
            cases hu : unwindReturn m blks k with
            | none =>
              intro o' m' h
              simp only [seqDetStepOSMem, seqStateOS?, seqStateMem?, bind, Option.bind, pure,
                Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact ⟨hos0, freeStack_preserves_errnoGlobal4 blks hgl0⟩
            | some res =>
              rcases res with ⟨_, _, _, m', _, _, _⟩
              intro o' m'' h
              simp only [seqDetStepOSMem, seqStateOS?, seqStateMem?, bind, Option.bind, pure,
                Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact ⟨hos0, unwindReturn_preserves_errnoGlobal4 hgl0 hu⟩
          | false => simp only [hv, Bool.false_eq_true, ↓reduceIte] at hd; cases hd
        | some _ => cases hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩

private theorem star_restrictExtErrno_preserves_errnoGlobal4 {prog : Prog} {cfg : PointerConfig}
    {ext : ExtHandler} {extSyms : List String} {eBlk : BlockId}
    (hExtInv : ∀ sym ∈ extSyms, ∀ args m1 o1 rv m2 o2,
      ext sym args m1 o1 (.ok rv m2 o2) →
      o2.errnoBlk = o1.errnoBlk ∧ (ErrnoGlobal4 eBlk m1 → ErrnoGlobal4 eBlk m2))
    {s0 s : RunState}
    (hsafe : Safe prog cfg (restrictExtErrno ext extSyms eBlk) s0)
    (hos0 : ∀ o, seqStateOS? s0 = some o → o.errnoBlk = eBlk)
    (he4_0 : ∀ m, seqStateMem? s0 = some m → ErrnoGlobal4 eBlk m)
    (hstar : Star (Step prog cfg ext) s0 s) :
    Star (Step prog cfg (restrictExtErrno ext extSyms eBlk)) s0 s ∧
    (∀ o, seqStateOS? s = some o → o.errnoBlk = eBlk) ∧
    (∀ m, seqStateMem? s = some m → ErrnoGlobal4 eBlk m) := by
  induction hstar with
  | refl => exact ⟨.refl _, hos0, he4_0⟩
  | @tail _ sNext _ hstep ih =>
    obtain ⟨hstarR, hos1, hgl1⟩ := ih
    cases hstep with
    | det hd =>
      have hdet := stepDet_preserves_os_errnoGlobal4 hd hos1 hgl1
      refine ⟨.tail hstarR (.det hd), ?_, ?_⟩
      · intro o ho
        cases sNext with
        | ub => simp [seqStateOS?] at ho
        | running _ _ _ m _ _ => cases ho; exact (hdet o m rfl).1
        | returned _ m _ => cases ho; exact (hdet o m rfl).1
      · intro m hm
        cases sNext with
        | ub => simp [seqStateMem?] at hm
        | running _ _ _ _ o _ => cases hm; exact (hdet o m rfl).2
        | returned _ _ o => cases hm; exact (hdet o m rfl).2
    | det_ub hd =>
      exact ⟨.tail hstarR (.det_ub hd), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | readUndefInt hd v =>
      have hdet := stepDet_preserves_os_errnoGlobal4 hd hos1 hgl1 _ _ rfl
      exact ⟨.tail hstarR (.readUndefInt hd v),
        (fun _ ho => by cases ho; exact hdet.1),
        (fun _ hm => by cases hm; exact hdet.2)⟩
    | strLit hd hsz ha =>
      have hdet := stepDet_preserves_os_errnoGlobal4 hd hos1 hgl1 _ _ rfl
      refine ⟨.tail hstarR (.strLit hd hsz ha),
        (fun _ ho => by cases ho; exact hdet.1), fun _ hm => ?_⟩
      cases hm
      have hm1 := (congrArg Prod.snd ha).symm
      dsimp only at hm1
      rw [hm1]
      exact alloc_preserves_errnoGlobal4 hdet.2
    | localDecl hd hsz hal hba ha hwr =>
      have hdet := stepDet_preserves_os_errnoGlobal4 hd hos1 hgl1 _ _ rfl
      refine ⟨.tail hstarR (.localDecl hd hsz hal hba ha hwr),
        (fun _ ho => by cases ho; exact hdet.1), fun _ hm => ?_⟩
      cases hm
      have hm1 := (congrArg Prod.snd ha).symm
      dsimp only at hm1
      have h1 := hm1 ▸ alloc_preserves_errnoGlobal4 hdet.2
      split at hwr
      · exact hwr ▸ h1
      · rcases hwr with ⟨_, hwb⟩
        exact writePlace_preserves_errnoGlobal4 h1 hwb
    | localDecl_ub hd hbad =>
      exact ⟨.tail hstarR (.localDecl_ub hd hbad), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | call_internal hd hfn hco hp =>
      have hdet := stepDet_preserves_os_errnoGlobal4 hd hos1 hgl1 _ _ rfl
      exact ⟨.tail hstarR (.call_internal hd hfn hco hp),
        (fun _ ho => by cases ho; exact hdet.1),
        (fun _ hm => by cases hm; exact pushCallParams_preserves_errnoGlobal4 hdet.2 hp)⟩
    | call_internal_ub hd hfn hbad =>
      exact ⟨.tail hstarR (.call_internal_ub hd hfn hbad), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | call_ext_ub hd hnfn hbad =>
      exact ⟨.tail hstarR (.call_ext_ub hd hnfn hbad), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | call_ext hd hnfn hsig hco hext =>
      rename_i sym _ _ _ _ _ coerced _ _ _ _ m os out _
      have hdet := stepDet_preserves_os_errnoGlobal4 hd hos1 hgl1 os m rfl
      by_cases hmem : sym ∈ extSyms
      · cases out with
        | ub =>
          exact ⟨.tail hstarR (Step.call_ext (out := .ub) hd hnfn hsig hco
              (by simp [restrictExtErrno, hmem, hdet.1, hext])),
            (fun _ h => by cases h), (fun _ h => by cases h)⟩
        | ok rv m' os' =>
          have hinv := hExtInv sym hmem coerced m os rv m' os' hext
          exact ⟨.tail hstarR (Step.call_ext (out := .ok rv m' os') hd hnfn hsig hco
              (by simp [restrictExtErrno, hmem, hdet.1, hext])),
            (fun _ ho => by cases ho; exact hinv.1.trans hdet.1),
            (fun _ hm => by cases hm; exact hinv.2 hdet.2)⟩
      · have hub : Step prog cfg (restrictExtErrno ext extSyms eBlk) _ .ub :=
          Step.call_ext (out := .ub) hd hnfn hsig hco (by simp [restrictExtErrno, hmem])
        exact False.elim (hsafe .ub (.tail hstarR hub) rfl)

private theorem callState_os_mem_eq {prog : Prog} {gEnv : Env} {m : Mem} {os : OSState}
    {fnName : String} {args : List Val} {s0 : RunState}
    (hcs : callState prog gEnv m os fnName args = some s0) :
    (∀ o, seqStateOS? s0 = some o → o = os) ∧
    (∀ m1, seqStateMem? s0 = some m1 → m1 = m) := by
  unfold callState at hcs
  cases hp : prog.fnProtos fnName with
  | none => rw [hp] at hcs; cases hcs
  | some proto =>
    rcases proto with ⟨retTy, paramTys, variadic⟩
    rw [hp] at hcs
    simp only [bind, Option.bind, pure, Pure.pure] at hcs
    cases hrev : args.reverse <;> rw [hrev] at hcs <;>
    · simp only [Option.some.injEq] at hcs; subst s0
      exact ⟨fun _ h => by cases h; rfl, fun _ h => by cases h; rfl⟩

private theorem writeErrno_preserves_errnoGlobal4 {eBlk : BlockId} {m m' : Mem}
    {os : OSState} {e : Int32}
    (he4 : ErrnoGlobal4 eBlk m) (hwr : Libc.writeErrno m os e = some m') :
    ErrnoGlobal4 eBlk m' := by
  unfold Libc.writeErrno at hwr
  exact writeBytes_preserves_errnoGlobal4 he4 hwr

private theorem stat_ext_inv {prog : Prog} {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {eBlk : BlockId}
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen) :
    ∀ sym ∈ ["stat"], ∀ args m1 o1 rv m2 o2,
      ext sym args m1 o1 (.ok rv m2 o2) →
      o2.errnoBlk = o1.errnoBlk ∧ (ErrnoGlobal4 eBlk m1 → ErrnoGlobal4 eBlk m2) := by
  intro sym hmem args m1 o1 rv m2 o2 hok
  simp only [List.mem_singleton] at hmem; subst hmem
  have hst := (hRT.stdio.stat args m1 o1 (.ok rv m2 o2)).mp hok
  generalize hfn : "stat" = fn at hst
  cases hst with
  | stat_ok _ _ _ _ _ _ _ _ _ _ _ hwr =>
    exact ⟨rfl, fun he => writeBytes_preserves_errnoGlobal4 he hwr⟩
  | stat_error _ _ _ _ _ _ _ _ _ _ _ _ _ hwr herr =>
    exact ⟨rfl, fun he => writeErrno_preserves_errnoGlobal4 (writeBytes_preserves_errnoGlobal4 he hwr) herr⟩
  | stat_error_unchanged _ _ _ _ _ _ _ _ herr =>
    refine ⟨rfl, fun he => ?_⟩
    rcases herr with rfl | ⟨_, _, _, hwr⟩
    · exact he
    · exact writeErrno_preserves_errnoGlobal4 he hwr
  | _ => exact absurd hfn (by decide)

private theorem utf8lower_ext_inv {prog : Prog} {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {eBlk : BlockId}
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen) :
    ∀ sym ∈ ["strlen", "malloc", "strcpy"], ∀ args m1 o1 rv m2 o2,
      ext sym args m1 o1 (.ok rv m2 o2) →
      o2.errnoBlk = o1.errnoBlk ∧ (ErrnoGlobal4 eBlk m1 → ErrnoGlobal4 eBlk m2) := by
  intro sym hmem args m1 o1 rv m2 o2 hok
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · have h := (hRT.coreLibc.strlen args m1 o1 (.ok rv m2 o2)).mp hok
    generalize hfn : "strlen" = fn at h
    cases h
    case strlen_ok => exact ⟨rfl, id⟩
    case lseek_ok =>
      subst hfn; exact absurd (by assumption : "strlen" = "lseek" ∨ "strlen" = "lseek64") (by decide)
    case printf_zero =>
      subst hfn; exact absurd (by assumption : "strlen" = "snprintf" ∨ "strlen" = "vsnprintf") (by decide)
    case printf_ok =>
      subst hfn; exact absurd (by assumption : "strlen" = "snprintf" ∨ "strlen" = "vsnprintf") (by decide)
    all_goals exact absurd hfn (by decide)
  · have h := (hRT.coreLibc.malloc args m1 o1 (.ok rv m2 o2)).mp hok
    obtain ⟨hosEq, hcase⟩ := h
    refine ⟨congrArg OSState.errnoBlk hosEq, fun he => ?_⟩
    rcases hcase with ⟨_, herr⟩ | ⟨_, _, _, hlib⟩
    · rcases herr with rfl | ⟨hwr, _⟩
      · exact he
      · exact writeErrno_preserves_errnoGlobal4 he hwr
    · have hlib' : ∃ osB, Libc.ExtOk "malloc" args m1 o1 rv m2 osB := ⟨o1, hlib⟩
      obtain ⟨osB, hlib2⟩ := hlib'
      generalize hfn : "malloc" = fn at hlib2
      cases hlib2
      case malloc_ok ha =>
        have hm2 := (congrArg Prod.snd ha).symm
        dsimp only at hm2
        rw [hm2]
        exact alloc_preserves_errnoGlobal4 he
      case malloc_null => exact he
      case lseek_ok =>
        subst hfn; exact absurd (by assumption : "malloc" = "lseek" ∨ "malloc" = "lseek64") (by decide)
      case printf_zero =>
        subst hfn; exact absurd (by assumption : "malloc" = "snprintf" ∨ "malloc" = "vsnprintf") (by decide)
      case printf_ok =>
        subst hfn; exact absurd (by assumption : "malloc" = "snprintf" ∨ "malloc" = "vsnprintf") (by decide)
      all_goals exact absurd hfn (by decide)
  · have hs : Strings.StrcpyStep args m1 o1 rv m2 o2 := by
      simpa [Strings.StringOutcome] using (hRT.strings.strcpy args m1 o1 (.ok rv m2 o2)).mp hok
    cases hs with
    | copy _ _ _ _ _ _ _ _ _ _ _ hwr =>
      exact ⟨rfl, fun he => writeBytes_preserves_errnoGlobal4 he hwr⟩

/-! ## 2. All 22 Public API Contracts: `ApiCallSafeAt` + `ErrnoGlobal4` Preservation -/

private theorem errnoGlobal4_of_frame {eBlk : BlockId} {m m' : Mem} {allowed : BlockSet}
    (he4 : ErrnoGlobal4 eBlk m) (hframe : FramePreserved m m' allowed) (hnot : ¬ allowed eBlk) :
    ErrnoGlobal4 eBlk m' := by
  obtain ⟨blk, hb, hk, hp, hsz⟩ := he4
  exact ⟨blk, (hframe.1 eBlk (by simp [hb]) hnot).trans hb, hk, hp, hsz⟩

/-- Every one of the 22 exported `Libpsl.apiContracts` is unconditionally `ApiCallSafeAt`
and preserves `ErrnoGlobal4 view.errnoBlock` under `ApiGlobalsKept` and `ErrnoGlobal4`. -/
theorem all_api_contracts_safe_and_errno4 {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (he4 : ErrnoGlobal4 view.errnoBlock m) :
    ∀ c ∈ Libpsl.apiContracts,
      ApiCallSafeAt prog gEnv ext view m c ∧
      (∀ os args s0, os.errnoBlk = view.errnoBlock →
        c.pre prog.tags (fun _ => False) view m args →
        ArgsWellTyped c.paramTys args →
        callState prog gEnv m os c.fnName args = some s0 →
        ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
          ErrnoGlobal4 view.errnoBlock m') := by
  intro c hc
  change c ∈ [psl_is_public_suffix_contract, psl_is_public_suffix2_contract,
    psl_unregistrable_domain_contract, psl_registrable_domain_contract,
    psl_load_file_contract, psl_load_fp_contract, psl_free_contract, psl_builtin_contract,
    psl_suffix_count_contract, psl_suffix_exception_count_contract, psl_suffix_wildcard_count_contract,
    psl_builtin_file_time_contract, psl_builtin_sha1sum_contract, psl_builtin_filename_contract,
    psl_builtin_outdated_contract, psl_dist_filename_contract, psl_get_version_contract,
    psl_check_version_number_contract, psl_is_cookie_domain_acceptable_contract,
    psl_free_string_contract, psl_str_to_utf8lower_contract, psl_latest_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1. `psl_is_public_suffix`
    exact psl_is_public_suffix_api_safe init hRT hview hkept he4
  · -- 2. `psl_is_public_suffix2`
    exact psl_is_public_suffix2_api_safe init hRT hview hkept he4
  · -- 3. `psl_unregistrable_domain`
    exact psl_unregistrable_domain_api_safe init hRT hview hkept he4
  · -- 4. `psl_registrable_domain`
    exact psl_registrable_domain_api_safe init hRT hview hkept he4
  · -- 5. `psl_load_file`
    refine ⟨psl_load_file_api_safe init hRT hview hkept he4, fun os args s0 he hp ht hcs ret m' os' hst => ?_⟩
    exact ((psl_load_file_runtime_safe_errno init hRT hview hkept he4 he hp ht hcs).2 ret m' os' hst).2.1
  · -- 6. `psl_load_fp`
    refine ⟨psl_load_fp_api_safe_errno init hRT hview hkept he4, fun os args s0 he hp ht hcs ret m' os' hst => ?_⟩
    exact ((psl_load_fp_runtime_safe_errno init hRT hview hkept he4 he hp ht hcs).2 ret m' os' hst).2.1
  · -- 7. `psl_free`
    have hsafe := Libpsl.Proof.Handles.psl_free_api_safe init hRT hview hkept
    refine ⟨hsafe, fun os args s0 he hp ht hcs ret m' os' hst => ?_⟩
    have hfr := ((hsafe os args s0 he hp ht hcs).2 ret m' os' hst).2.2
    have ⟨eblk, hmb, hgk, _, _⟩ := he4
    refine errnoGlobal4_of_frame he4 hfr ?_
    simp only [psl_free_contract]
    cases args with
    | nil => simp
    | cons p rest =>
      cases rest with
      | nil => simp [contextBlockSet, hmb, hgk]
      | cons _ _ => simp
  · -- 8. `psl_builtin`
    have hsafe := builtin_api_safe init hview ext m
    refine ⟨hsafe, fun os args s0 he hp ht hcs ret m' os' hst => ?_⟩
    exact errnoGlobal4_of_frame he4 ((hsafe os args s0 he hp ht hcs).2 ret m' os' hst).2.2
      (by simp [psl_builtin_contract]; cases args <;> simp)
  · -- 9. `psl_suffix_count`
    have hsafe : ApiCallSafeAt prog gEnv ext view m psl_suffix_count_contract :=
      psl_suffix_count_api_safe init hview hkept.2
    refine ⟨hsafe, fun os args s0 he hp ht hcs ret m' os' hst => ?_⟩
    exact errnoGlobal4_of_frame he4 ((hsafe os args s0 he hp ht hcs).2 ret m' os' hst).2.2
      (by simp [psl_suffix_count_contract]; split <;> simp)
  · -- 10. `psl_suffix_exception_count`
    have hsafe : ApiCallSafeAt prog gEnv ext view m psl_suffix_exception_count_contract :=
      psl_suffix_exception_count_api_safe init hview hkept.2
    refine ⟨hsafe, fun os args s0 he hp ht hcs ret m' os' hst => ?_⟩
    exact errnoGlobal4_of_frame he4 ((hsafe os args s0 he hp ht hcs).2 ret m' os' hst).2.2
      (by simp [psl_suffix_exception_count_contract]; split <;> simp)
  · -- 11. `psl_suffix_wildcard_count`
    have hsafe : ApiCallSafeAt prog gEnv ext view m psl_suffix_wildcard_count_contract :=
      psl_suffix_wildcard_count_api_safe init hview hkept.2
    refine ⟨hsafe, fun os args s0 he hp ht hcs ret m' os' hst => ?_⟩
    exact errnoGlobal4_of_frame he4 ((hsafe os args s0 he hp ht hcs).2 ret m' os' hst).2.2
      (by simp [psl_suffix_wildcard_count_contract]; split <;> simp)
  · -- 12. `psl_builtin_file_time`
    have hsafe : ApiCallSafeAt prog gEnv ext view m psl_builtin_file_time_contract :=
      psl_builtin_file_time_api_safe init hkept.2
    refine ⟨hsafe, fun os args s0 he hp ht hcs ret m' os' hst => ?_⟩
    exact errnoGlobal4_of_frame he4 ((hsafe os args s0 he hp ht hcs).2 ret m' os' hst).2.2
      (by simp [psl_builtin_file_time_contract]; cases args <;> simp)
  · -- 13. `psl_builtin_sha1sum`
    have hsafe : ApiCallSafeAt prog gEnv ext view m psl_builtin_sha1sum_contract :=
      psl_builtin_sha1sum_api_safe init hkept.1
    refine ⟨hsafe, fun os args s0 he hp ht hcs ret m' os' hst => ?_⟩
    exact errnoGlobal4_of_frame he4 ((hsafe os args s0 he hp ht hcs).2 ret m' os' hst).2.2
      (by simp [psl_builtin_sha1sum_contract]; cases args <;> simp)
  · -- 14. `psl_builtin_filename`
    have hsafe : ApiCallSafeAt prog gEnv ext view m psl_builtin_filename_contract :=
      psl_builtin_filename_api_safe init hkept.1
    refine ⟨hsafe, fun os args s0 he hp ht hcs ret m' os' hst => ?_⟩
    exact errnoGlobal4_of_frame he4 ((hsafe os args s0 he hp ht hcs).2 ret m' os' hst).2.2
      (by simp [psl_builtin_filename_contract]; cases args <;> simp)
  · -- 15. `psl_builtin_outdated`
    obtain ⟨hsafe, hrestr⟩ := psl_builtin_outdated_api_safe_with_restrict init hRT hview hkept
    refine ⟨hsafe, fun os args s0 he hp ht hcs ret m' os' hst => ?_⟩
    obtain ⟨hos0, hm0⟩ := callState_os_mem_eq hcs
    have hpres := star_restrictExtErrno_preserves_errnoGlobal4 (stat_ext_inv hRT)
      (hrestr os args s0 he hp ht hcs)
      (fun o ho => by rw [hos0 o ho, he])
      (fun m1 hm1 => by rw [hm0 m1 hm1]; exact he4)
      hst
    exact hpres.2.2 m' rfl
  · -- 16. `psl_dist_filename`
    have hsafe : ApiCallSafeAt prog gEnv ext view m psl_dist_filename_contract :=
      psl_dist_filename_api_safe init hkept.1
    refine ⟨hsafe, fun os args s0 he hp ht hcs ret m' os' hst => ?_⟩
    exact errnoGlobal4_of_frame he4 ((hsafe os args s0 he hp ht hcs).2 ret m' os' hst).2.2
      (by simp [psl_dist_filename_contract]; cases args <;> simp)
  · -- 17. `psl_get_version`
    have hsafe : ApiCallSafeAt prog gEnv ext view m psl_get_version_contract :=
      psl_get_version_api_safe init ext m
    refine ⟨hsafe, fun os args s0 he hp ht hcs ret m' os' hst => ?_⟩
    exact errnoGlobal4_of_frame he4 ((hsafe os args s0 he hp ht hcs).2 ret m' os' hst).2.2
      (by simp [psl_get_version_contract]; cases args <;> simp)
  · -- 18. `psl_check_version_number`
    have hsafe : ApiCallSafeAt prog gEnv ext view m psl_check_version_number_contract :=
      psl_check_version_number_api_safe init
    refine ⟨hsafe, fun os args s0 he hp ht hcs ret m' os' hst => ?_⟩
    exact errnoGlobal4_of_frame he4 ((hsafe os args s0 he hp ht hcs).2 ret m' os' hst).2.2
      (by simp [psl_check_version_number_contract]; split <;> simp)
  · -- 19. `psl_is_cookie_domain_acceptable`
    exact psl_is_cookie_domain_acceptable_api_safe init hRT hview hkept he4
  · -- 20. `psl_free_string`
    have hsafe : ApiCallSafeAt prog gEnv ext view m psl_free_string_contract :=
      Libpsl.Proof.Handles.free_string_api_safe init hRT m
    refine ⟨hsafe, fun os args s0 he hp ht hcs ret m' os' hst => ?_⟩
    have hfr := ((hsafe os args s0 he hp ht hcs).2 ret m' os' hst).2.2
    have ⟨eblk, hmb, hgk, _, _⟩ := he4
    refine errnoGlobal4_of_frame he4 hfr ?_
    simp only [psl_free_string_contract] at hp ⊢
    cases args with
    | nil => simp
    | cons sv rest =>
      cases rest with
      | cons _ _ => simp
      | nil =>
        simp only [writes, List.mem_singleton]
        rintro ⟨_, rfl, hptr⟩
        rcases hp with rfl | ⟨id, _, obj, rfl, _, hblk, hheap⟩
        · simp [PtrBlock] at hptr
        · change some id = some view.errnoBlock at hptr
          cases hptr
          rw [hmb] at hblk; cases hblk
          simp [hgk] at hheap
  · -- 21. `psl_str_to_utf8lower`
    obtain ⟨hsafe, hrestr⟩ := psl_str_to_utf8lower_safe_with_restrict init hRT hview hkept
    refine ⟨hsafe, fun os args s0 he hp ht hcs ret m' os' hst => ?_⟩
    obtain ⟨hos0, hm0⟩ := callState_os_mem_eq hcs
    have hpres := star_restrictExtErrno_preserves_errnoGlobal4 (utf8lower_ext_inv hRT)
      (hrestr os args s0 he hp ht hcs)
      (fun o ho => by rw [hos0 o ho, he])
      (fun m1 hm1 => by rw [hm0 m1 hm1]; exact he4)
      hst
    exact hpres.2.2 m' rfl
  · -- 22. `psl_latest`
    refine ⟨psl_latest_api_safe init hRT hview hkept he4, fun os args s0 he hp ht hcs ret m' os' hst => ?_⟩
    exact ((psl_latest_runtime_safe_errno init hRT hview hkept he4 he hp ht hcs).2 ret m' os' hst).2.1

/-! ## 3. Sequential History Induction & `Goal.sequential_safety` -/

/-- Every reachable memory along any finite `ApiAction` history preserves BOTH
`ApiGlobalsKept prog m0 m` and `ErrnoGlobal4 view.errnoBlock m`. -/
theorem api_history_globals_and_errno {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {m0 m : Mem} {os0 : OSState} {view : Libpsl.Contract.ApiView}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hhist : Star (ApiAction prog gEnv ext view) m0 m) :
    ApiGlobalsKept prog m0 m ∧ ErrnoGlobal4 view.errnoBlock m := by
  have he4_0 : ErrnoGlobal4 view.errnoBlock m0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, herrEq⟩ := hview
    rw [herrEq]
    exact errnoGlobal4_of_initProg init
  have hprivInit := privateStaticScalarsInitialized_of_initProg init
  have ⟨_, _, _, _, _, _, _, ⟨errnoBlk0, herrnoMem0, _, herrnoRw⟩, _⟩ := hview
  induction hhist with
  | refl =>
    exact ⟨⟨fun _ _ h _ _ => h, fun _ _ _ h => h⟩, he4_0⟩
  | tail _ action ih =>
    obtain ⟨hkept, he4⟩ := ih
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- `RoGlobalsKept`
      intro b blk hinit hglobal hro
      have hold := hkept.1 b blk hinit hglobal hro
      cases action with
      | call member pre typed enter sameOs _ _ run =>
        have hsafe := (all_api_contracts_safe_and_errno4 init hRT hview hkept he4 _ member).1
        have hframe := ((hsafe _ _ _ sameOs pre typed enter).2 _ _ _ run).2.2
        have hne : b ≠ view.errnoBlock := by
          intro heq; subst b
          rw [herrnoMem0] at hinit; cases hinit; simp [herrnoRw] at hro
        exact (hframe.1 b (by simp [hold])
          (api_modifies_excludes_readonly member pre hold hglobal hro hne)).trans hold
      | alloc =>
        exact (alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt (lt_nextBlock_of_some hold))).trans hold
      | write _ _ hw => exact writeBytes_preserves_ro hold hro hw
      | free _ hf => exact free_preserves_global hold hglobal hf
      | leave stack _ => exact freeStack_blocks_mem_nonstack _ stack hold (by simp [hglobal])
    · -- `PrivateStaticScalarsKept`
      intro b blk hpriv hinit
      have hold := hkept.2 b blk hpriv hinit
      obtain ⟨initBlk, hinitPres, hinitGlobal, _⟩ := hprivInit b hpriv
      have hblkEq : initBlk = blk := Option.some.inj (hinitPres.symm.trans hinit)
      have hglobal : blk.kind = .global := by simpa [hblkEq] using hinitGlobal
      cases action with
      | call member pre typed enter sameOs clientOS clientArgs run =>
        have hsafe := (all_api_contracts_safe_and_errno4 init hRT hview hkept he4 _ member).1
        have hframe := ((hsafe _ _ _ sameOs pre typed enter).2 _ _ _ run).2.2
        have hne : b ≠ view.errnoBlock := by
          intro heq; subst b
          have hvis : ClientVisibleBlock prog view.errnoBlock := by simpa [sameOs] using clientOS.1
          exact hvis hpriv
        exact (hframe.1 b (by simp [hold])
          (api_modifies_excludes_private_static member pre clientArgs hpriv hold hglobal hne)).trans hold
      | alloc =>
        exact (alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt (lt_nextBlock_of_some hold))).trans hold
      | write hvis _ hw =>
        rename_i dst _ _ _
        by_cases hEq : b = dst
        · subst hEq; exact False.elim (hvis hpriv)
        · exact (writeBytes_blocks_ne hw hEq).trans hold
      | free _ hf => exact free_preserves_global hold hglobal hf
      | leave stack hvis =>
        have hnot : b ∉ stack := fun hb => hvis b hb hpriv
        rw [freeStack_blocks_not_mem _ stack hnot, hold]
    · -- `ErrnoGlobal4`
      cases action with
      | call member pre typed enter sameOs _ _ run =>
        exact (all_api_contracts_safe_and_errno4 init hRT hview hkept he4 _ member).2
          _ _ _ sameOs pre typed enter _ _ _ run
      | alloc => exact alloc_preserves_errnoGlobal4 he4
      | write _ _ hw => exact writeBytes_preserves_errnoGlobal4 he4 hw
      | free _ hf => exact free_preserves_errnoGlobal4 he4 hf
      | leave stack _ => exact freeStack_preserves_errnoGlobal4 stack he4

/-- Complete sequential API safety for all 22 exported `src/psl.c` APIs. -/
theorem api_safety : Libpsl.Spec.Goal.api_safety := by
  intro gb sb lb eb prog gEnv m0 os0 ext isOpen view init hRT hview
  have hkept0 : ApiGlobalsKept prog m0 m0 := ⟨fun _ _ h _ _ => h, fun _ _ _ h => h⟩
  have he4_0 : ErrnoGlobal4 view.errnoBlock m0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, herrEq⟩ := hview
    rw [herrEq]
    exact errnoGlobal4_of_initProg init
  refine ⟨fun c hc => (all_api_contracts_safe_and_errno4 init hRT hview hkept0 he4_0 c hc).1,
    fun m hhist => ?_⟩
  obtain ⟨hkept, he4⟩ := api_history_globals_and_errno init hRT hview hhist
  exact ⟨hkept, fun c hc => (all_api_contracts_safe_and_errno4 init hRT hview hkept he4 c hc).1⟩

/-- Complete sequential safety for the entire `libpsl` archive (`lookup` + all 22 public APIs). -/
theorem sequential_safety : Libpsl.Spec.Goal.sequential_safety :=
  ⟨Libpsl.Proof.lookup_safety, api_safety⟩

end Libpsl.Proof
