import Libpsl.Proof.Psl.Sep.Table
import Libpsl.Proof.Psl.Sep.LookupSuffix
import Libpsl.Proof.Psl.Sep.DomainNull
import Libpsl.Proof.Psl.LibcFnValid
import Libpsl.Proof.Psl.ApiView
import Libpsl.Proof.Psl.PrivateScalars
import Libpsl.Proof.Psl.MetadataApi
import Libpsl.Proof.LinkedLookup
import Libpsl.Proof.InitBuiltin
import C99.Proof.InitContents

/-!
# Whole-Library `SepLogic` Verification & Public Query API Adequacy (`Libpsl.Proof.Psl.Sep.QueryApi`)

Composes the complete separation-logic proofs of all **47 internal & public C functions**
(`10` in `lookup_string_in_fixed_set.c`, `32` in `psl.c`, and `5` in the `lookup_suffix`
/ `vector_find` / `suffix_compare` subsystem) together with verified `FnValid` proofs for
all **9 external libc functions** (`strlen`, `strchr`, `memcpy`, `memchr`, `free`, `malloc`,
`strcpy`, `strcmp`, `strncmp`) against the initialized linked program `initProg Libpsl.allFiles`.

Exports:
1. `psl_all47_runtime_tableValid` and `psl_all47_pure_tableValid`: full 47-function
   `TableValid` for `Libpsl.allFiles` with **zero unproven internal hypotheses**.
2. Full operational adequacy theorems (`Safe` + `os'` + exact public contract postcondition
   + existing-block preservation + `FramePreserved`) for all **5 public query APIs**:
   - `psl_is_public_suffix`
   - `psl_is_public_suffix2`
   - `psl_unregistrable_domain`
   - `psl_registrable_domain`
   - `psl_is_cookie_domain_acceptable`
   across all 4 context representations (`&builtin_psl`, loaded DAFSA, loaded empty, loaded
   vector with `0 ≤ cur ≤ 2^30`) and both `Libpsl.External.RuntimeContracts` and pure
   `Machine.Libc.ExtStep` + `Libpsl.External.Strings.StringsContracts`.
-/

namespace Libpsl.Proof.Psl

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic Libpsl.Spec Libpsl.Psl Libpsl.External

set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000

/-! ## 1. Global-Block & Errno-Pinned Restricted External Handler -/

/-- Block `b` is live in memory `m` with `.global` allocation kind. -/
def GlobalAt (b : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ blk.kind = .global

/-- External handler restricted to `extSyms` and pinned to `os.errnoBlk = eBlk` and
`GlobalAt eBlk m` on allowed calls. -/
def restrictExtErrnoGlobal (ext : ExtHandler) (extSyms : List String) (eBlk : BlockId) :
    ExtHandler :=
  fun f args m os out =>
    if f ∈ extSyms then
      os.errnoBlk = eBlk ∧ GlobalAt eBlk m ∧ ext f args m os out
    else out = .ub

private def stateOS? : RunState → Option OSState
  | .running _ _ _ _ os _ => some os
  | .returned _ _ os => some os
  | .ub => none

private def stateMem? : RunState → Option Mem
  | .running _ _ _ m _ _ => some m
  | .returned _ m _ => some m
  | .ub => none

private def detStepOSMem : DetStep → Option (OSState × Mem)
  | .next s' => do let o ← stateOS? s'; let m ← stateMem? s'; return (o, m)
  | .readUndefInt _ _ _ _ _ _ _ m os _ => some (os, m)
  | .allocStr _ _ _ _ _ _ m os _ => some (os, m)
  | .allocLocal _ _ _ _ _ m os _ => some (os, m)
  | .callFn _ _ _ _ _ _ _ m os _ => some (os, m)

private theorem writeBytes_preserves_globalAt {eBlk : BlockId} {m m' : Mem}
    {dst : BlockId} {off : Int64} {bs : List MemByte}
    (hg : GlobalAt eBlk m) (hw : m.writeBytes dst off bs = some m') :
    GlobalAt eBlk m' := by
  obtain ⟨blk, hb, hk⟩ := hg
  by_cases hEq : eBlk = dst
  · subst hEq
    exact ⟨_, writeBytes_blocks_eq hb hw, hk⟩
  · exact ⟨blk, (writeBytes_blocks_ne hw hEq).trans hb, hk⟩

private theorem writeVal_preserves_globalAt {eBlk : BlockId} {m m' : Mem}
    {dst : BlockId} {off : Int64} {ty : CTy} {v : Val}
    (hg : GlobalAt eBlk m) (hw : writeVal m dst off ty v = some m') :
    GlobalAt eBlk m' := by
  obtain ⟨bs, hwb⟩ := writeVal_writeBytes hw
  exact writeBytes_preserves_globalAt hg hwb

private theorem writePlace_preserves_globalAt {tags : TypeEnv} {eBlk : BlockId} {m m' : Mem}
    {dst : BlockId} {off : Int64} {ty : CTy} {rv r : ExprRes}
    (hg : GlobalAt eBlk m) (hw : writePlace tags m dst off ty rv = some (r, m')) :
    GlobalAt eBlk m' := by
  obtain ⟨bs, hwb⟩ := writePlace_writeBytes hw
  exact writeBytes_preserves_globalAt hg hwb

private theorem alloc_preserves_globalAt {eBlk : BlockId} {m : Mem} {sz al : Nat}
    {perm : Perm} {kind : AllocKind} {base : UInt64} {init : Nat → MemByte}
    {hsz : sz < ptrDiffLimit} {hal : 0 < al} {hba : base.toNat % al = 0}
    (hg : GlobalAt eBlk m) :
    GlobalAt eBlk (m.alloc sz al perm kind base init hsz hal hba).2 := by
  obtain ⟨blk, hb, hk⟩ := hg
  have hne : eBlk ≠ m.nextBlock := Nat.ne_of_lt (lt_nextBlock_of_some hb)
  exact ⟨blk, (alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne).trans hb, hk⟩

private theorem freeStack_preserves_globalAt {eBlk : BlockId} {m : Mem} (bids : List BlockId)
    (hg : GlobalAt eBlk m) : GlobalAt eBlk (m.freeStack bids) := by
  obtain ⟨blk, hb, hk⟩ := hg
  exact ⟨blk, freeStack_blocks_mem_nonstack m bids hb (by rw [hk]; decide), hk⟩

private theorem unwindBreak_preserves_globalAt {eBlk : BlockId} {m m' : Mem}
    {env env' : Env} {blks blks' : List BlockId} {k k' : Cont}
    (hg : GlobalAt eBlk m) (hu : unwindBreak m env blks k = some (env', blks', m', k')) :
    GlobalAt eBlk m' := by
  induction k generalizing m env blks with
  | stmts _ rest ih => exact ih hg hu
  | blockEnd _ _ rest ih => exact ih (freeStack_preserves_globalAt blks hg) hu
  | loop _ _ _ _ _ | switchCont _ => cases hu; exact hg
  | stop _ | callFrame _ _ _ _ _ _ _ => cases hu

private theorem unwindContinue_preserves_globalAt {eBlk : BlockId} {m m' : Mem}
    {env env' : Env} {blks blks' : List BlockId} {k k' : Cont}
    {c? stp? : Option CExpr} {body : CStmt} {isDo : Bool}
    (hg : GlobalAt eBlk m)
    (hu : unwindContinue m env blks k = some (c?, stp?, body, isDo, env', blks', m', k')) :
    GlobalAt eBlk m' := by
  induction k generalizing m env blks with
  | stmts _ rest ih | switchCont rest ih => exact ih hg hu
  | blockEnd _ _ rest ih => exact ih (freeStack_preserves_globalAt blks hg) hu
  | loop _ _ _ _ _ => cases hu; exact hg
  | stop _ | callFrame _ _ _ _ _ _ _ => cases hu

private theorem unwindReturn_preserves_globalAt {eBlk : BlockId} {m m' : Mem}
    {env' : Env} {blks blks' : List BlockId} {rt : CTy} {fs : List ExprFrame}
    {ctx : ExprCtx} {k k' : Cont}
    (hg : GlobalAt eBlk m)
    (hu : unwindReturn m blks k = some (env', blks', rt, m', fs, ctx, k')) :
    GlobalAt eBlk m' := by
  induction k generalizing m blks with
  | stmts _ rest ih | loop _ _ _ _ rest ih | switchCont rest ih => exact ih hg hu
  | blockEnd _ _ rest ih => exact ih (freeStack_preserves_globalAt blks hg) hu
  | callFrame _ _ _ _ _ _ _ => cases hu; exact freeStack_preserves_globalAt blks hg
  | stop _ => cases hu

private theorem gotoInCont_preserves_globalAt {eBlk : BlockId} {lbl : String} {m m' : Mem}
    {env env' : Env} {blks blks' : List BlockId} {st' : CStmt} {k k' : Cont}
    (hg : GlobalAt eBlk m)
    (hu : gotoInCont lbl m env blks k = some (st', env', blks', m', k')) :
    GlobalAt eBlk m' := by
  induction k generalizing m env blks with
  | stop _ => cases hu
  | stmts ss rest ih =>
    unfold gotoInCont at hu
    cases hfind : findInStmts lbl env blks rest ss with
    | some r => rw [hfind] at hu; cases hu; exact hg
    | none => rw [hfind] at hu; exact ih hg hu
  | blockEnd _ _ rest ih => exact ih (freeStack_preserves_globalAt blks hg) hu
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

private theorem pushCallParams_preserves_globalAt {tags : TypeEnv} {eBlk : BlockId}
    {m m' : Mem} {base : Nat → UInt64} {idx : Nat} {ps : List (Param × Val)}
    {env env' : Env} {blks blks' : List BlockId}
    (hg : GlobalAt eBlk m)
    (hp : pushCallParams tags m base idx ps env blks = some (env', blks', m')) :
    GlobalAt eBlk m' := by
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
          exact ih (writeVal_preserves_globalAt (alloc_preserves_globalAt hg) hwr) hrest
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

private theorem stepExprPure_preserves_globalAt {prog : Prog} {cfg : PointerConfig}
    {eBlk : BlockId} {env : Env} {m m' : Mem} {mods mods' : ModSet} {es es' : ExprState}
    (hg : GlobalAt eBlk m)
    (h : stepExprPure prog cfg env m mods es = some (es', m', mods')) :
    GlobalAt eBlk m' := by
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
  · simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, _, _, m1, hwb, _, rfl, _⟩
    exact writeBytes_preserves_globalAt hg hwb
  · simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, _, _, m1, hwb, _, rfl, _⟩
    exact writeBytes_preserves_globalAt hg hwb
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
        rcases h with ⟨_, _, _, _, _, _, _, rfl, _⟩; exact hg
      · cases h
    · cases h
  · dsimp only at h
    simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure] at h
    rcases h with ⟨_, _, h1⟩
    split at h1
    · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨⟨_, m1⟩, hwp, _, rfl, _⟩
      exact writePlace_preserves_globalAt hg hwp
    · split at h1
      · split at h1
        · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h1
          rcases h1 with ⟨_, _, ⟨_, m1⟩, hwp, _, rfl, _⟩
          exact writePlace_preserves_globalAt hg hwp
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
    exact writeVal_preserves_globalAt hg hwv
  · simp only [bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨_, _, hsc⟩; rw [stepCompInit_mem_eq hsc]; exact hg

private theorem stepDet_preserves_os_globalAt {prog : Prog} {cfg : PointerConfig}
    {eBlk : BlockId} {s : RunState} {d : DetStep}
    (hd : stepDet prog cfg s = some d)
    (hos : ∀ o, stateOS? s = some o → o.errnoBlk = eBlk)
    (hgl : ∀ m, stateMem? s = some m → GlobalAt eBlk m) :
    ∀ o m, detStepOSMem d = some (o, m) → o.errnoBlk = eBlk ∧ GlobalAt eBlk m := by
  cases s with
  | ub | returned _ _ _ => cases hd
  | running ctrl env blks m os k =>
    have hos0 : os.errnoBlk = eBlk := hos os rfl
    have hgl0 : GlobalAt eBlk m := hgl m rfl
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
          exact ⟨hos0, stepExprPure_preserves_globalAt hgl0 hp⟩)
      | ret rv fs =>
        cases fs with
        | nil =>
          cases rv with
          | lval _ _ _ =>
            cases ctx <;> unfold stepDet at hd <;> dsimp only at hd <;>
              first
              | (cases hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩)
              | (cases hd; dsimp only [detStepOSMem]; split <;> (intro o' m' h; cases h; exact ⟨hos0, hgl0⟩))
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
                      simp only [detStepOSMem, stateOS?, stateMem?, bind, Option.bind, pure,
                        Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact ⟨hos0, freeStack_preserves_globalAt blks hgl0⟩
                    | some res =>
                      rcases res with ⟨_, _, _, m', _, _, _⟩
                      intro o' m'' h
                      simp only [detStepOSMem, stateOS?, stateMem?, bind, Option.bind, pure,
                        Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact ⟨hos0, unwindReturn_preserves_globalAt hgl0 hu⟩))
            | _ =>
              unfold stepDet at hd; dsimp only at hd
              first
              | (cases hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩)
              | (cases hd; dsimp only [detStepOSMem]; split <;> (intro o' m' h; cases h; exact ⟨hos0, hgl0⟩))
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
                  simp only [detStepOSMem, stateOS?, stateMem?, bind, Option.bind, pure,
                    Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  exact ⟨hos0, freeStack_preserves_globalAt blks hgl0⟩
                | some res =>
                  rcases res with ⟨_, _, _, m', _, _, _⟩
                  intro o' m'' h
                  simp only [detStepOSMem, stateOS?, stateMem?, bind, Option.bind, pure,
                    Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  exact ⟨hos0, unwindReturn_preserves_globalAt hgl0 hu⟩
              | false =>
                simp only [hv, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hd
                rcases hd with ⟨cv, _, rfl⟩
                cases hu : unwindReturn m blks k with
                | none =>
                  intro o' m' h
                  simp only [detStepOSMem, stateOS?, stateMem?, bind, Option.bind, pure,
                    Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  exact ⟨hos0, freeStack_preserves_globalAt blks hgl0⟩
                | some res =>
                  rcases res with ⟨_, _, _, m', _, _, _⟩
                  intro o' m'' h
                  simp only [detStepOSMem, stateOS?, stateMem?, bind, Option.bind, pure,
                    Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  exact ⟨hos0, unwindReturn_preserves_globalAt hgl0 hu⟩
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
            · cases v <;> (cases hd; dsimp only [detStepOSMem]; split <;> (intro o' m' h; cases h; exact ⟨hos0, hgl0⟩))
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
              intro o' m'' h; cases h; exact ⟨hos0, stepExprPure_preserves_globalAt hgl0 hp⟩)
            rename_i v ty
            cases v <;> dsimp only at hd
            all_goals try (
              simp only [Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨_, m', _⟩, hp, rfl⟩
              intro o' m'' h; cases h; exact ⟨hos0, stepExprPure_preserves_globalAt hgl0 hp⟩)
            cases hp : stepExprPure prog cfg env m mods (.ret (.rval (.ptr _ _ _) ty) (.derefF .rval :: rest)) with
            | some res =>
              rcases res with ⟨_, m', _⟩; rw [hp, Option.some.injEq] at hd; subst hd
              intro o' m'' h; cases h; exact ⟨hos0, stepExprPure_preserves_globalAt hgl0 hp⟩
            | none =>
              rw [hp] at hd; simp only [Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨_, _⟩, _, rfl⟩; intro o' m'' h; cases h; exact ⟨hos0, hgl0⟩
          | callFnF args =>
            cases args <;> cases rv <;> unfold stepDet at hd <;> dsimp only at hd
            all_goals try (
              simp only [Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨_, m', _⟩, hp, rfl⟩
              intro o' m'' h; cases h; exact ⟨hos0, stepExprPure_preserves_globalAt hgl0 hp⟩)
            rename_i v ty
            cases v <;> dsimp only at hd
            all_goals try (
              simp only [Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨_, m', _⟩, hp, rfl⟩
              intro o' m'' h; cases h; exact ⟨hos0, stepExprPure_preserves_globalAt hgl0 hp⟩)
            cases hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩
          | callArgF sym fnTy done todo =>
            cases todo <;> cases rv <;> unfold stepDet at hd <;> dsimp only at hd
            all_goals first
              | (cases hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩)
              | (simp only [Option.map_eq_some_iff] at hd
                 rcases hd with ⟨⟨_, m', _⟩, hp, rfl⟩
                 intro o' m'' h; cases h; exact ⟨hos0, stepExprPure_preserves_globalAt hgl0 hp⟩)
              | (rename_i v _; cases v <;> (dsimp only at hd; cases hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩))
          | unaryF _ | binLhsF _ _ | binRhsF _ _ _ | logAndF _ | logAndEndF | logOrF _ | logOrEndF
          | condF _ _ | commaF _ | castF _ | addrOfF | indexBaseF _ _ | indexIdxF _ _ _
          | memberF _ _ | arrowF _ _ | assignLhsF _ _ | assignRhsF _ _ _ _ | incDecF _
          | compInitF _ _ _ _ _ =>
            unfold stepDet at hd; dsimp only at hd
            simp only [Option.map_eq_some_iff] at hd
            rcases hd with ⟨⟨_, m', _⟩, hp, rfl⟩
            intro o' m'' h; cases h; exact ⟨hos0, stepExprPure_preserves_globalAt hgl0 hp⟩
    | stmt st =>
      cases st with
      | nop =>
        cases k with
        | stmts ss _ => cases ss <;> (cases hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩)
        | switchCont _ | stop _ | callFrame _ _ _ _ _ _ _ =>
          cases hd; intro o' m' h; cases h
          first | exact ⟨hos0, hgl0⟩ | exact ⟨hos0, freeStack_preserves_globalAt blks hgl0⟩
        | blockEnd _ _ _ =>
          cases hd; intro o' m' h; cases h; exact ⟨hos0, freeStack_preserves_globalAt blks hgl0⟩
        | loop c? stp? body isDo rest =>
          cases hd; dsimp only [detStepOSMem, loopNext]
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
        intro o' m'' h; cases h; exact ⟨hos0, unwindBreak_preserves_globalAt hgl0 hu⟩
      | continueStmt =>
        unfold stepDet at hd; dsimp only at hd
        simp only [Option.map_eq_some_iff] at hd
        rcases hd with ⟨⟨c?, stp?, body, isDo, _, _, m', _⟩, hu, rfl⟩
        have hgl' := unwindContinue_preserves_globalAt hgl0 hu
        dsimp only [detStepOSMem, loopNext]
        cases isDo <;> cases stp? <;> cases c? <;> (intro o' m'' h; cases h; exact ⟨hos0, hgl'⟩)
      | gotoStmt _ =>
        unfold stepDet at hd; dsimp only at hd
        simp only [Option.map_eq_some_iff] at hd
        rcases hd with ⟨⟨_, _, _, m', _⟩, hu, rfl⟩
        intro o' m'' h; cases h; exact ⟨hos0, gotoInCont_preserves_globalAt hgl0 hu⟩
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
              simp only [detStepOSMem, stateOS?, stateMem?, bind, Option.bind, pure,
                Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact ⟨hos0, freeStack_preserves_globalAt blks hgl0⟩
            | some res =>
              rcases res with ⟨_, _, _, m', _, _, _⟩
              intro o' m'' h
              simp only [detStepOSMem, stateOS?, stateMem?, bind, Option.bind, pure,
                Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact ⟨hos0, unwindReturn_preserves_globalAt hgl0 hu⟩
          | false => simp only [hv, Bool.false_eq_true, ↓reduceIte] at hd; cases hd
        | some _ => cases hd; intro o' m' h; cases h; exact ⟨hos0, hgl0⟩

theorem star_restrictExtErrnoGlobal_of_safe {prog : Prog} {cfg : PointerConfig}
    {ext : ExtHandler} {extSyms : List String} {eBlk : BlockId}
    (hExtInv : ∀ sym ∈ extSyms, ∀ args m1 o1 rv m2 o2,
      ext sym args m1 o1 (.ok rv m2 o2) →
      o2.errnoBlk = o1.errnoBlk ∧ (GlobalAt eBlk m1 → GlobalAt eBlk m2))
    {s0 s : RunState}
    (hsafe : Safe prog cfg (restrictExtErrnoGlobal ext extSyms eBlk) s0)
    (hos0 : ∀ o, stateOS? s0 = some o → o.errnoBlk = eBlk)
    (hgl0 : ∀ m, stateMem? s0 = some m → GlobalAt eBlk m)
    (hstar : Star (Step prog cfg ext) s0 s) :
    Star (Step prog cfg (restrictExtErrnoGlobal ext extSyms eBlk)) s0 s ∧
    (∀ o, stateOS? s = some o → o.errnoBlk = eBlk) ∧
    (∀ m, stateMem? s = some m → GlobalAt eBlk m) := by
  induction hstar with
  | refl => exact ⟨.refl _, hos0, hgl0⟩
  | @tail _ sNext _ hstep ih =>
    obtain ⟨hstarR, hos1, hgl1⟩ := ih
    cases hstep with
    | det hd =>
      have hdet := stepDet_preserves_os_globalAt hd hos1 hgl1
      refine ⟨.tail hstarR (.det hd), ?_, ?_⟩
      · intro o ho
        cases sNext with
        | ub => simp [stateOS?] at ho
        | running _ _ _ m _ _ => cases ho; exact (hdet o m rfl).1
        | returned _ m _ => cases ho; exact (hdet o m rfl).1
      · intro m hm
        cases sNext with
        | ub => simp [stateMem?] at hm
        | running _ _ _ _ o _ => cases hm; exact (hdet o m rfl).2
        | returned _ _ o => cases hm; exact (hdet o m rfl).2
    | det_ub hd => exact ⟨.tail hstarR (.det_ub hd), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | readUndefInt hd v =>
      have hdet := stepDet_preserves_os_globalAt hd hos1 hgl1 _ _ rfl
      exact ⟨.tail hstarR (.readUndefInt hd v),
        (fun _ h => by cases h; exact hdet.1), (fun _ h => by cases h; exact hdet.2)⟩
    | strLit hd hsz ha =>
      have hdet := stepDet_preserves_os_globalAt hd hos1 hgl1 _ _ rfl
      refine ⟨.tail hstarR (.strLit hd hsz ha), (fun _ h => by cases h; exact hdet.1), fun _ h => ?_⟩
      cases h
      have hm' := (congrArg Prod.snd ha).symm
      dsimp only at hm'
      rw [hm']; exact alloc_preserves_globalAt hdet.2
    | localDecl hd hsz hal hba ha hwr =>
      have hdet := stepDet_preserves_os_globalAt hd hos1 hgl1 _ _ rfl
      refine ⟨.tail hstarR (.localDecl hd hsz hal hba ha hwr),
        (fun _ h => by cases h; exact hdet.1), fun _ h => ?_⟩
      cases h
      have hm1 := congrArg Prod.snd ha
      dsimp only at hm1
      split at hwr
      · rw [hwr, ← hm1]
        exact alloc_preserves_globalAt hdet.2
      · obtain ⟨_, hw⟩ := hwr
        exact writePlace_preserves_globalAt (by rw [← hm1]; exact alloc_preserves_globalAt hdet.2) hw
    | localDecl_ub hd hbad =>
      exact ⟨.tail hstarR (.localDecl_ub hd hbad), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | call_internal hd hfn hco hp =>
      have hdet := stepDet_preserves_os_globalAt hd hos1 hgl1 _ _ rfl
      exact ⟨.tail hstarR (.call_internal hd hfn hco hp),
        (fun _ h => by cases h; exact hdet.1),
        (fun _ h => by cases h; exact pushCallParams_preserves_globalAt hdet.2 hp)⟩
    | call_internal_ub hd hfn hbad =>
      exact ⟨.tail hstarR (.call_internal_ub hd hfn hbad), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | call_ext_ub hd hnfn hbad =>
      exact ⟨.tail hstarR (.call_ext_ub hd hnfn hbad), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | call_ext hd hnfn hsig hco hext =>
      rename_i sym _ _ _ _ _ coerced _ _ _ _ m os out _
      have hdet := stepDet_preserves_os_globalAt hd hos1 hgl1 os m rfl
      by_cases hmem : sym ∈ extSyms
      · cases out with
        | ub =>
          exact ⟨.tail hstarR (Step.call_ext (out := .ub) hd hnfn hsig hco
              (by simp [restrictExtErrnoGlobal, hmem, hdet.1, hdet.2, hext])),
            (fun _ h => by cases h), (fun _ h => by cases h)⟩
        | ok rv m' os' =>
          have hinv := hExtInv sym hmem coerced m os rv m' os' hext
          exact ⟨.tail hstarR (Step.call_ext (out := .ok rv m' os') hd hnfn hsig hco
              (by simp [restrictExtErrnoGlobal, hmem, hdet.1, hdet.2, hext])),
            (fun _ h => by cases h; exact hinv.1.trans hdet.1),
            (fun _ h => by cases h; exact hinv.2 hdet.2)⟩
      · have hub : Step prog cfg (restrictExtErrnoGlobal ext extSyms eBlk) _ .ub :=
          Step.call_ext (out := .ub) hd hnfn hsig hco (by simp [restrictExtErrnoGlobal, hmem])
        exact False.elim (hsafe .ub (.tail hstarR hub) rfl)

/-! ## 2. All 9 External Libc `FnValid` Proofs for `Libpsl.PslSafety` -/

private theorem comparisonByte_of_fbytes {m : Mem} {b : BlockId} {blk : Block} {o : Int}
    {n i : Nat} (hb : m.blocks b = some blk) (h0 : 0 ≤ o) (hsz : o.toNat + n ≤ blk.size)
    (hby : ∀ j, j < n → ∃ u : UInt8, blk.bytes (o.toNat + j) = .byte u) (hi : i < n) :
    ∃ u : UInt8, Strings.comparisonByte m b (Int64.ofInt o) i = some u := by
  have hto : (Int64.ofInt o).toInt = o :=
    ofInt_off_toInt (n := blk.size) h0 (by omega) blk.sizeLt
  have hin : Mem.inBounds blk (Int64.ofInt o) (i + 1) = true := by
    rw [inBounds_iff]; rw [hto]; exact ⟨h0, by omega⟩
  obtain ⟨u, hu⟩ := hby i hi
  refine ⟨u, ?_⟩
  unfold Strings.comparisonByte
  simp only [hb, hin, guard_true, hto, hu, bind, Option.bind, pure, Pure.pure]

private theorem strncmpAt_of_fbytes {m : Mem} {b1 b2 : BlockId} {blk1 blk2 : Block}
    {o1 o2 : Int} {n : Nat}
    (hb1 : m.blocks b1 = some blk1) (h01 : 0 ≤ o1) (hsz1 : o1.toNat + n ≤ blk1.size)
    (hby1 : ∀ j, j < n → ∃ u : UInt8, blk1.bytes (o1.toNat + j) = .byte u)
    (hb2 : m.blocks b2 = some blk2) (h02 : 0 ≤ o2) (hsz2 : o2.toNat + n ≤ blk2.size)
    (hby2 : ∀ j, j < n → ∃ u : UInt8, blk2.bytes (o2.toNat + j) = .byte u) :
    ∀ d i, i + d = n →
      ∃ expected : Int32,
        Strings.strncmpAt m b1 b2 (Int64.ofInt o1) (Int64.ofInt o2) i d = some expected := by
  intro d
  induction d with
  | zero => intro i _; exact ⟨0, rfl⟩
  | succ d ih =>
    intro i hi
    obtain ⟨x, hx⟩ := comparisonByte_of_fbytes hb1 h01 hsz1 hby1 (i := i) (by omega)
    obtain ⟨y, hy⟩ := comparisonByte_of_fbytes hb2 h02 hsz2 hby2 (i := i) (by omega)
    dsimp only [Strings.strncmpAt]
    rw [hx, hy]
    simp only [bind, Option.bind, pure, Pure.pure]
    split
    · exact ⟨-1, rfl⟩
    · split
      · exact ⟨1, rfl⟩
      · split
        · exact ⟨0, rfl⟩
        · exact ih (i + 1) (by omega)

/-- `strncmp` verified against `Libpsl.External.Strings.StringStep`. -/
theorem strncmp_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    (hnfn : prog.fns "strncmp" = none)
    (hok : ∀ args m os ret m' os', ext "strncmp" args m os (.ok ret m' os') →
      Strings.StringStep "strncmp" args m os ret m' os')
    (hub : ∀ args m os, ext "strncmp" args m os .ub →
      ¬ ∃ ret m' os', Strings.StringStep "strncmp" args m os ret m' os') (n : Nat) :
    FnValid prog cfg ext G n "strncmp" Libpsl.PslSafety.strncmpSpec := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨rfl, hl⟩ := hpre
  obtain ⟨⟨h01, blk1, hF1, hsz1, hby1⟩, ⟨h02, blk2, hF2, hsz2, hby2⟩⟩ := hro
  have hb1 : m.blocks g.b1 = some blk1 := hH.2 g.b1 blk1 (.inr hF1)
  have hb2 : m.blocks g.b2 = some blk2 := hH.2 g.b2 blk2 (.inr hF2)
  obtain ⟨expected, hexp⟩ := strncmpAt_of_fbytes hb1 h01 hsz1 hby1 hb2 h02 hsz2 hby2
    g.n.toNat 0 (Nat.zero_add _)
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact hub _ m os hbad ⟨_, m, os,
      Strings.StringStep.strncmp g.b1 g.b2 _ _ g.n expected expected m os hexp rfl⟩
  · intro ret m' os' hext
    have hstep := hok _ _ _ _ _ _ hext
    generalize hfn : "strncmp" = fn at hstep
    cases hstep
    case strncmp r _ _ =>
      exact hk _ _ _ h ⟨⟨r.toBitVec, rfl⟩, hl⟩ hH
    all_goals exact absurd hfn (by decide)

private theorem extOk_malloc_inv {n : BitVec 64} {fn : String} {args : List Val}
    {mA mB : Mem} {osA osB : OSState} {retA : Val}
    (hext : Libc.ExtOk fn args mA osA retA mB osB) (hfn : fn = "malloc")
    (hargs : args = [.int .u64 n]) :
    osB = osA ∧
      ((retA = .null ∧ mB = mA) ∨
       (retA = .ptr mA.nextBlock 0 ∧ mA.blocks mA.nextBlock = none ∧
         ∃ blk, mB.blocks mA.nextBlock = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw ∧
           blk.size = n.toNat ∧ ∀ b, b ≠ mA.nextBlock → mB.blocks b = mA.blocks b)) := by
  cases hext
  case malloc_null => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  case malloc_ok k hsz base hba bid halloc =>
    injection hargs with hhead; injection hhead with _ hbv
    have hkn : k = n.toNat := by
      have hto := congrArg BitVec.toNat hbv
      have hlt64 : k < 2 ^ 64 := Nat.lt_trans hsz (by rw [ptrDiffLimit_val]; decide)
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] using hto
    subst hkn
    have hbid : bid = mA.nextBlock := (congrArg Prod.fst halloc).symm
    have hmB : mB = (mA.alloc n.toNat 16 .rw .heap base (fun _ => .undef) hsz (by decide) hba).2 :=
      (congrArg Prod.snd halloc).symm
    subst hbid hmB
    exact ⟨rfl, .inr ⟨rfl, mA.fresh _ (Nat.le_refl _), _,
      alloc_blocks_eq _ _ _ _ _ _ _ _ _ _, rfl, rfl, rfl,
      fun b hne => alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne⟩⟩
  case lseek_ok =>
    subst hfn; exact absurd (by assumption : "malloc" = "lseek" ∨ "malloc" = "lseek64") (by decide)
  case printf_zero =>
    subst hfn
    exact absurd (by assumption : "malloc" = "snprintf" ∨ "malloc" = "vsnprintf") (by decide)
  case printf_ok =>
    subst hfn
    exact absurd (by assumption : "malloc" = "snprintf" ∨ "malloc" = "vsnprintf") (by decide)
  all_goals exact absurd hfn (by decide)

/-- `malloc` (`mallocSpecOpt none`) against pure `Machine.Libc.ExtOk`. -/
theorem malloc_opt_none_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    (hnfn : prog.fns "malloc" = none)
    (hok : ∀ args m os ret m' os', ext "malloc" args m os (.ok ret m' os') →
      Libc.ExtOk "malloc" args m os ret m' os')
    (hub : ∀ args m os, ext "malloc" args m os .ub →
      ¬ ∃ ret m' os', Libc.ExtOk "malloc" args m os ret m' os') (n : Nat) :
    FnValid prog cfg ext G n "malloc" (Libpsl.PslSafety.mallocSpecOpt none) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre _ hH _ hk
  obtain ⟨⟨bv, rfl⟩, rfl⟩ := hpre
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    have hbv : BitVec.ofNat 64 bv.toNat = bv := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt bv.isLt
    exact hub _ m os hbad ⟨.null, m, os, by simpa [hbv] using Libc.ExtOk.malloc_null bv.toNat m os⟩
  · intro ret m' os' hext
    obtain ⟨rfl, hcase⟩ := extOk_malloc_inv (hok _ _ _ _ _ _ hext) rfl rfl
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, hfresh, blk, hblk, hkind, hperm, hsize, hother⟩
    · exact hk _ _ _ PMem.empty (.inl ⟨rfl, rfl⟩) hH
    · obtain ⟨hH', _⟩ := hH.add_fresh hfresh hother hblk
      rw [PMem.union_empty_right] at hH'
      exact hk _ _ _ _ (.inr ⟨_, bv, rfl, rfl, blk, rfl, hkind, hperm, hsize⟩) hH'

/-- `malloc` (`mallocSpecOpt (some eBlk)`) against `RuntimeContracts.coreLibc.malloc` under
`restrictExtErrnoGlobal` (where `GlobalAt eBlk m` and `NoGlobalAt (some eBlk) F` imply `F eBlk = none`). -/
theorem malloc_opt_errno_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    {eBlk : BlockId} (hnfn : prog.fns "malloc" = none)
    (hok : ∀ args m os ret m' os', ext "malloc" args m os (.ok ret m' os') →
      os.errnoBlk = eBlk ∧ GlobalAt eBlk m ∧ MallocOk args m os ret m' os')
    (hub : ∀ args m os, ext "malloc" args m os .ub →
      ¬ ∃ ret m' os', MallocOk args m os ret m' os') (n : Nat) :
    FnValid prog cfg ext G n "malloc" (Libpsl.PslSafety.mallocSpecOpt (some eBlk)) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨⟨bv, rfl⟩, rfl⟩ := hpre
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact hub _ m os hbad ⟨.null, m, os, rfl, .inl ⟨rfl, .inl rfl⟩⟩
  · intro ret m' os' hext
    obtain ⟨hos, ⟨eblk, hm_e, hk_e⟩, rfl, hcase⟩ := hok _ _ _ _ _ _ hext
    have hFe : F eBlk = none := by
      cases hfe : F eBlk with
      | none => rfl
      | some blk =>
        have hEq := hH.2 eBlk blk (.inr hfe)
        rw [hm_e] at hEq
        cases hEq
        exact absurd hk_e (hro eblk hfe)
    rcases hcase with ⟨rfl, herr⟩ | ⟨b, off, rfl, hlib⟩
    · rcases herr with rfl | ⟨hwr, _⟩
      · exact hk _ _ _ PMem.empty (.inl ⟨rfl, rfl⟩) hH
      · unfold Libc.writeErrno at hwr
        rw [hos] at hwr
        have hH' : Holds m' PMem.empty F := by
          refine ⟨fun _ => .inl rfl, ?_⟩
          intro x bx hmem
          rcases hmem with hl | hr
          · cases hl
          · have hne : x ≠ eBlk := by intro heq; subst heq; rw [hFe] at hr; cases hr
            exact (writeBytes_blocks_ne hwr hne).trans (hH.2 x bx (.inr hr))
        exact hk _ _ _ PMem.empty (.inl ⟨rfl, rfl⟩) hH'
    · obtain ⟨_, hcase2⟩ := extOk_malloc_inv (n := bv) hlib rfl rfl
      rcases hcase2 with ⟨hnull, _⟩ | ⟨hptr, hfresh, blk, hblk, hkind, hperm, hsize, hother⟩
      · cases hnull
      · cases hptr
        obtain ⟨hH', _⟩ := hH.add_fresh hfresh hother hblk
        rw [PMem.union_empty_right] at hH'
        exact hk _ _ _ _ (.inr ⟨_, bv, rfl, rfl, blk, rfl, hkind, hperm, hsize⟩) hH'

/-- Spec-namespace adapters from `Libpsl.Proof.Psl.*` (`LibcFnValid.lean`) to `Libpsl.PslSafety.*`. -/
theorem psl_strcpy_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    (hnfn : prog.fns "strcpy" = none)
    (hok : ∀ args m os ret m' os', ext "strcpy" args m os (.ok ret m' os') →
      Strings.StrcpyStep args m os ret m' os')
    (hub : ∀ args m os, ext "strcpy" args m os .ub →
      ¬ ∃ ret m' os', Strings.StrcpyStep args m os ret m' os') (n : Nat) :
    FnValid prog cfg ext G n "strcpy" (Libpsl.PslSafety.strcpySpec prog.tags) := by
  intro j hj s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH hG hk
  let g' : StrcpyG := ⟨g.bd, g.kd, g.cap, g.vals, g.bs, g.os, g.n⟩
  exact strcpy_fnValid hnfn hok hub n j hj s fnTy argVals fs ctx env blks m os k args g' h F
    hd hsig hco hpre hro hH hG (fun rv m' os' h' hpost hH' => hk rv m' os' h' hpost hH')

theorem psl_strcmp_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    (hnfn : prog.fns "strcmp" = none)
    (hok : ∀ args m os ret m' os', ext "strcmp" args m os (.ok ret m' os') →
      Strings.StringStep "strcmp" args m os ret m' os')
    (hub : ∀ args m os, ext "strcmp" args m os .ub →
      ¬ ∃ ret m' os', Strings.StringStep "strcmp" args m os ret m' os') (n : Nat) :
    FnValid prog cfg ext G n "strcmp" Libpsl.PslSafety.strcmpSpec := by
  intro j hj s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH hG hk
  let g' : StrCmpG := ⟨g.b1, g.o1, g.n1, g.b2, g.o2, g.n2⟩
  exact strcmp_fnValid hnfn hok hub n j hj s fnTy argVals fs ctx env blks m os k args g' h F
    hd hsig hco hpre hro hH hG hk

theorem psl_memcpy_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    (hnfn : prog.fns "memcpy" = none)
    (hok : ∀ args m os ret m' os', ext "memcpy" args m os (.ok ret m' os') →
      Libc.ExtOk "memcpy" args m os ret m' os')
    (hub : ∀ args m os, ext "memcpy" args m os .ub →
      ¬ ∃ ret m' os', Libc.ExtOk "memcpy" args m os ret m' os') (n : Nat) :
    FnValid prog cfg ext G n "memcpy" (Libpsl.PslSafety.memcpySpec prog.tags) := by
  intro j hj s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH hG hk
  let g' : MemcpyG := ⟨g.bd, g.kd, g.cap, g.vals, g.od, g.bs, g.os, g.len, g.n⟩
  exact memcpy_fnValid hnfn hok hub n j hj s fnTy argVals fs ctx env blks m os k args g' h F
    hd hsig hco hpre hro hH hG hk

theorem psl_memchr_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    (hnfn : prog.fns "memchr" = none)
    (hok : ∀ args m os ret m' os', ext "memchr" args m os (.ok ret m' os') →
      Libc.ExtOk "memchr" args m os ret m' os')
    (hub : ∀ args m os, ext "memchr" args m os .ub →
      ¬ ∃ ret m' os', Libc.ExtOk "memchr" args m os ret m' os') (n : Nat) :
    FnValid prog cfg ext G n "memchr" (Libpsl.PslSafety.memchrSpec prog.tags) := by
  intro j hj s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH hG hk
  let g' : MemchrG := ⟨g.b, g.o, g.len, g.n⟩
  exact memchr_fnValid hnfn hok hub n j hj s fnTy argVals fs ctx env blks m os k args g' h F
    hd hsig hco hpre hro hH hG hk

/-! ## 3. Full Linked Program & Initialized Globals for `Libpsl.allFiles` -/

private theorem initGlobs_lookup_none {prog : Prog} {base strBase : Nat → UInt64}
    {idx ns : Nat} {env env' : Env} {m m' : Mem} {ns' : Nat}
    {items : List (Linkage × VarDecl)} {name : String}
    (hlookup : env.lookup name = none)
    (hmem : name ∉ items.map (fun item => item.2.name))
    (hinit : initProg.initGlobs base strBase prog idx ns env m items = some (env', m', ns')) :
    env'.lookup name = none := by
  induction items generalizing idx ns env m env' m' ns' with
  | nil =>
    simp only [initProg.initGlobs, Option.some.injEq, Prod.mk.injEq] at hinit
    obtain ⟨rfl, rfl, rfl⟩ := hinit
    exact hlookup
  | cons item rest ih =>
    rcases item with ⟨link, d⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hmem
    unfold initProg.initGlobs at hinit
    simp only [bind, Option.bind] at hinit
    split at hinit
    · exact ih hlookup hmem.2 hinit
    · split at hinit
      · cases hinit
      · next result _ =>
        rcases result with ⟨bid, ty, m1, ns1⟩
        have hne : d.name ≠ name := fun heq => hmem.1 heq.symm
        have hlookup' : ((d.name, bid, ty) :: env).lookup name = none := by
          simp [List.lookup, hne.symm, hlookup]
        exact ih hlookup' hmem.2 hinit

private theorem allFiles_global_names :
    (progOfTUs Libpsl.allFiles).globals.map (fun item => item.2.name) =
      ["multibyte_length_table", "kDafsa", "_psl_file_time", "_psl_nsuffixes",
       "_psl_nexceptions", "_psl_nwildcards", "_psl_sha1_checksum", "_psl_filename",
       "builtin_psl", "_psl_dist_filename", "maxint"] := by
  rw [Libpsl.Proof.linked_globalEntries, List.map_append, Libpsl.Proof.psl_globalNames]
  rfl

private theorem gEnv_lookup_none_of_not_global {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    {name : String}
    (hne : name ≠ "errno")
    (hnot : name ∉ ["multibyte_length_table", "kDafsa", "_psl_file_time", "_psl_nsuffixes",
       "_psl_nexceptions", "_psl_nwildcards", "_psl_sha1_checksum", "_psl_filename",
       "builtin_psl", "_psl_dist_filename", "maxint"]) :
    gEnv.lookup name = none := by
  obtain ⟨eBid, mE, env1, m1, ns1, _, _, _, hg, _, rfl, _, _, _, _⟩ :=
    Libpsl.Proof.initProg_stages init
  refine initGlobs_lookup_none (by simp [List.lookup, hne]) ?_ hg
  rwa [allFiles_global_names]

private theorem prog_eq_mkProg_psl {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0)) :
    prog = Libpsl.PslSafety.mkProg Libpsl.allFiles gEnv prog.fnStatics := by
  unfold initProg at init
  simp only [bind, Option.bind] at init
  split at init
  · cases init
  · next pe _ =>
    rcases pe with ⟨eBid, mE⟩; dsimp only at init
    split at init
    · cases init
    · next pg _ =>
      rcases pg with ⟨env1, m1, ns1⟩; dsimp only at init
      split at init
      · cases init
      · next ps _ =>
        rcases ps with ⟨fnStat, m2⟩
        simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at init
        obtain ⟨rfl, rfl, rfl, rfl⟩ := init
        rfl

private theorem lookupLinked_allFiles {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0)) :
    Libpsl.LookupSafety.Linked prog := by
  have hpeq := prog_eq_mkProg_psl init
  have hst : ∀ f, prog.fnStatics f = [] := fun f => Libpsl.Proof.initialized_static_env_empty init
  have hpt := VCGen.Call.initProg_progOfTUs init
  refine {
    GetMultibyteLength := by rw [hpt.2.1]; rfl
    NextPos := by rw [hpt.2.1]; rfl
    GetNextOffset := by rw [hpt.2.1]; rfl
    IsEOL := by rw [hpt.2.1]; rfl
    IsMatchUnchecked := by rw [hpt.2.1]; rfl
    IsMatch := by rw [hpt.2.1]; rfl
    IsEndCharMatch := by rw [hpt.2.1]; rfl
    GetReturnValue := by rw [hpt.2.1]; rfl
    LookupStringInFixedSet := by rw [hpt.2.1]; rfl
    GetUtfMode := by rw [hpt.2.1]; rfl
    proto_GetMultibyteLength := by rw [hpt.2.2.1]; rfl
    proto_NextPos := by rw [hpt.2.2.1]; rfl
    proto_GetNextOffset := by rw [hpt.2.2.1]; rfl
    proto_IsEOL := by rw [hpt.2.2.1]; rfl
    proto_IsMatchUnchecked := by rw [hpt.2.2.1]; rfl
    proto_IsMatch := by rw [hpt.2.2.1]; rfl
    proto_IsEndCharMatch := by rw [hpt.2.2.1]; rfl
    proto_GetReturnValue := by rw [hpt.2.2.1]; rfl
    no_enum := by
      intro x hx
      rw [hpt.1, enumConst?_eq_C]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    unbound := by
      intro f x _ hx
      rw [hst f, List.nil_append, hpt.2.2.2]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact gEnv_lookup_none_of_not_global init (by decide) (by decide)
  }

private theorem lsLinked_allFiles {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0)) :
    Libpsl.PslSafety.LSLinked prog := by
  have hst : ∀ f, prog.fnStatics f = [] := fun f => Libpsl.Proof.initialized_static_env_empty init
  have hpt := VCGen.Call.initProg_progOfTUs init
  refine {
    suffix_compare := by rw [hpt.2.1]; rfl
    suffix_compare_array := by rw [hpt.2.1]; rfl
    vector_get := by rw [hpt.2.1]; rfl
    vector_find := by rw [hpt.2.1]; rfl
    lookup_suffix := by rw [hpt.2.1]; rfl
    proto_strncmp := by rw [hpt.2.2.1]; rfl
    proto_suffix_compare := by rw [hpt.2.2.1]; rfl
    proto_vector_get := by rw [hpt.2.2.1]; rfl
    proto_vector_find := by rw [hpt.2.2.1]; rfl
    proto_LookupStringInFixedSet := by rw [hpt.2.2.1]; rfl
    proto_memchr := by rw [hpt.2.2.1]; rfl
    ctx_layout := by rw [hpt.1]; exact hasLayout_of_tags 4 rfl ⟨_, rfl⟩ rfl
    no_enum := by
      intro x hx
      rw [hpt.1, enumConst?_eq_C]
      simp only [Libpsl.PslSafety.lsCallees, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    unbound := by
      intro f x _ hx
      rw [hst f, List.nil_append, hpt.2.2.2]
      simp only [Libpsl.PslSafety.lsCallees, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact gEnv_lookup_none_of_not_global init (by decide) (by decide)
  }

theorem pslLinked_allFiles {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0)) :
    Libpsl.PslSafety.Linked prog := by
  have hpeq := prog_eq_mkProg_psl init
  have hst : ∀ f, f ∈ Libpsl.PslSafety.callers ++ ["adapt"] → prog.fnStatics f = [] :=
    fun f _ => Libpsl.Proof.initialized_static_env_empty init
  have hg : ∀ x, x ∈ Libpsl.PslSafety.callees ++
      (Libpsl.PslSafety.punycodeConsts.map (·.1) ++ Libpsl.PslSafety.encodeConsts.map (·.1)) →
      gEnv.lookup x = none := by
    intro x hx
    simp only [Libpsl.PslSafety.callees, Libpsl.PslSafety.punycodeConsts,
      Libpsl.PslSafety.encodeConsts, List.mem_append, List.map, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      ((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)) <;>
      exact gEnv_lookup_none_of_not_global init (by decide) (by decide)
  rw [hpeq]
  exact Libpsl.PslSafety.linked_allFiles gEnv prog.fnStatics hst hg

private theorem initStatics_mem_eq_all {staticBase strBase : Nat → UInt64}
    {prog0 : Prog} {gEnv : Env} {idx ns : Nat} {m m' : Mem}
    {acc acc' : List (String × Env)} {fns : List FnDef}
    (hno : ∀ f ∈ fns, collectFnStatics f.body = [])
    (hinit : initProg.initStatics staticBase strBase prog0 gEnv idx ns m acc fns =
      some (acc', m')) : m' = m := by
  induction fns generalizing idx ns m m' acc acc' with
  | nil =>
    simp only [initProg.initStatics, Option.some.injEq, Prod.mk.injEq] at hinit
    exact hinit.2.symm
  | cons f rest ih =>
    unfold initProg.initStatics at hinit
    rw [hno f (.head _)] at hinit
    simp only [List.foldlM_nil, bind, Option.bind, pure, Pure.pure] at hinit
    exact ih (fun g hg => hno g (.tail _ hg)) hinit

private theorem linked_maxint_decl {link : Linkage} {d : VarDecl}
    (hmem : (link, d) ∈ (progOfTUs Libpsl.allFiles).globals)
    (hname : d.name = "maxint") : d = pslTU_global_maxint := by
  rw [Libpsl.Proof.linked_globalEntries, Libpsl.Proof.psl_globalEntries] at hmem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h <;> cases h <;>
    first
    | rfl
    | simp [Libpsl.Lookup.lookupTU_global_multibyte_length_table, pslTU_global_kDafsa,
        pslTU_global__psl_file_time, pslTU_global__psl_nsuffixes, pslTU_global__psl_nexceptions,
        pslTU_global__psl_nwildcards, pslTU_global__psl_sha1_checksum, pslTU_global__psl_filename,
        pslTU_global_builtin_psl, pslTU_global__psl_dist_filename] at hname

private theorem linked_kDafsa_decl {link : Linkage} {d : VarDecl}
    (hmem : (link, d) ∈ (progOfTUs Libpsl.allFiles).globals)
    (hname : d.name = "kDafsa") : d = pslTU_global_kDafsa := by
  rw [Libpsl.Proof.linked_globalEntries, Libpsl.Proof.psl_globalEntries] at hmem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h <;> cases h <;>
    first
    | rfl
    | simp [Libpsl.Lookup.lookupTU_global_multibyte_length_table,
        pslTU_global__psl_file_time, pslTU_global__psl_nsuffixes, pslTU_global__psl_nexceptions,
        pslTU_global__psl_nwildcards, pslTU_global__psl_sha1_checksum, pslTU_global__psl_filename,
        pslTU_global_builtin_psl, pslTU_global__psl_dist_filename, pslTU_global_maxint] at hname

private theorem linked_builtin_decl_eq {link : Linkage} {d : VarDecl}
    (hmem : (link, d) ∈ (progOfTUs Libpsl.allFiles).globals)
    (hname : d.name = "builtin_psl") : d = pslTU_global_builtin_psl := by
  rw [Libpsl.Proof.linked_globalEntries, Libpsl.Proof.psl_globalEntries] at hmem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h <;> cases h <;>
    first
    | rfl
    | simp [Libpsl.Lookup.lookupTU_global_multibyte_length_table, pslTU_global_kDafsa,
        pslTU_global__psl_file_time, pslTU_global__psl_nsuffixes, pslTU_global__psl_nexceptions,
        pslTU_global__psl_nwildcards, pslTU_global__psl_sha1_checksum, pslTU_global__psl_filename,
        pslTU_global__psl_dist_filename, pslTU_global_maxint] at hname

private theorem readVal_perm_irrel {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {blk : Block}
    {off : Int64} {ty : CTy} {p : Perm}
    (h1 : m1.blocks b = some blk) (h2 : m2.blocks b = some { blk with perm := p }) :
    Sem.readVal tags m1 b off ty = Sem.readVal tags m2 b off ty := by
  unfold Sem.readVal
  cases ty.unqual <;>
    (simp only [CTy.intKind?, Mem.readBytes, Mem.isAligned, Mem.inBounds, h1, h2, bind, Option.bind]; try rfl)

/-- `maxint` is initialized as a read-only global holding `(punycode_uint)(-1)`. -/
theorem init_psl_maxint {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0)) :
    ∃ b blk, prog.globalEnv.lookup "maxint" = some (b, Libpsl.PslSafety.maxintTy) ∧
      m0.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧
      Sem.readVal prog.tags m0 b 0 Libpsl.PslSafety.maxintTy =
        some (.int .u32 (BitVec.ofInt 32 (-1))) := by
  obtain ⟨eBid, mE, env1, m1, ns1, fnStat, m2, _, hg, hs, rfl, rfl, _, hgenv, _⟩ :=
    Libpsl.Proof.initProg_stages init
  have hm01 : m0 = m1 := initStatics_mem_eq_all Libpsl.Proof.allFiles_noStatics hs
  have hpt := VCGen.Call.initProg_progOfTUs init
  let P : BlockId → CTy → Mem → Prop := fun bid ty mem =>
    ty = Libpsl.PslSafety.maxintTy ∧
    ∃ blk, mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧
      Sem.readVal (progOfTUs Libpsl.allFiles).tags mem bid 0 Libpsl.PslSafety.maxintTy =
        some (.int .u32 (BitVec.ofInt 32 (-1)))
  have hnew : ∀ {e : Env} {mem : Mem} {i n : Nat} {link : Linkage} {d : VarDecl}
      {bid : BlockId} {ty : CTy} {mm : Mem} {nn : Nat},
      (link, d) ∈ (progOfTUs Libpsl.allFiles).globals → d.name = "maxint" →
      allocVarInit (progOfTUs Libpsl.allFiles) e mem gb lb i n d = some (bid, ty, mm, nn) →
        P bid ty mm := by
    intro e mem i n link d bid ty mm nn hmember hname halloc
    have hd := linked_maxint_decl hmember hname
    subst d
    have hinitM : pslTU_global_maxint.init? = some (.expr (.unary .neg (.lit 1 .i32))) := rfl
    have hresM : resolveDeclTy pslTU_global_maxint.ty pslTU_global_maxint.init? =
        Libpsl.PslSafety.maxintTy := rfl
    have hroM : Libpsl.PslSafety.maxintTy.isReadOnly = true := rfl
    obtain ⟨mA, mB, nsA, hchk, hwr, hty, hblkOut⟩ := allocVarInit_writeInitVal hinitM halloc
    obtain ⟨blk0, hblk0, _, _, _, hkind0, _, _⟩ := allocChecked_new_block_contents hchk
    have hwr' : writeInitVal (progOfTUs Libpsl.allFiles) e mA lb bid 0 Libpsl.PslSafety.maxintTy
        (.expr (.unary .neg (.lit 1 .i32))) n = some (mB, nsA) := by simpa [hresM] using hwr
    have hnotStr : ∀ (s : String) (elem : CTy) (len : Option Nat),
        Libpsl.PslSafety.maxintTy.unqual = .array elem len →
        CExpr.unary .neg (.lit 1 .i32) ≠ .strLit s := by
      intro s elem len harr; cases harr
    have hnotBytes : ∀ (bs : List UInt8) (elem : CTy) (len : Option Nat),
        Libpsl.PslSafety.maxintTy.unqual = .array elem len →
        CExpr.unary .neg (.lit 1 .i32) ≠ .bytesLit bs := by
      intro bs elem len harr; cases harr
    rw [writeInitVal.eq_3 _ _ _ _ _ _ _ _ _ hnotStr hnotBytes] at hwr'
    have heval : evalConstExpr (progOfTUs Libpsl.allFiles) e mA lb n (.unary .neg (.lit 1 .i32)) =
        some (.int .i32 (BitVec.ofInt 32 (-1)), .int .i32, mA, n) := by
      have hpro : IntKind.i32.promote = .i32 := by decide
      have h1 : (BitVec.ofInt 32 1).toInt = 1 := by decide
      have hrng : IntKind.i32.inRange (-1) = true := by decide
      simp only [evalConstExpr, evalUnary, ofIntCast, valAsInt?, IntKind.signed, hpro,
        IntKind.bits, ofIntExact, hrng, h1, ↓reduceIte, bind, Option.bind, pure, Pure.pure]
      rfl
    rw [heval] at hwr'
    simp only [bind, Option.bind, Option.map_eq_some_iff, Prod.mk.injEq] at hwr'
    rcases hwr' with ⟨mw, hwrite, rfl, rfl⟩
    have hweq : writeVal mA bid 0 Libpsl.PslSafety.maxintTy.stripConst
          (.int .i32 (BitVec.ofInt 32 (-1))) =
        writeVal mA bid 0 (.int .u32) (.int .u32 (BitVec.ofInt 32 (-1))) := by
      have hneg : BitVec.ofInt 32 (-1) = BitVec.ofInt 32 4294967295 := by decide
      have h1 : valAsInt? (.int .i32 (BitVec.ofInt 32 (-1))) = some (.i32, -1) := by decide
      have h2 : valAsInt? (.int .u32 (BitVec.ofInt 32 (-1))) = some (.u32, 4294967295) := by decide
      unfold writeVal
      simp only [CTy.stripConst, CTy.isConst, CTy.unqual, CTy.intKind?, IntKind.bits,
        h1, h2, bind, Option.bind]
      rw [hneg]
      rfl
    have hwrite' : writeVal mA bid 0 (.int .u32) (.int .u32 (BitVec.ofInt 32 (-1))) = some mw := by
      rwa [← hweq]
    have hrd_u32 := readVal_writeVal_same_int (progOfTUs Libpsl.allFiles).tags hblk0 hwrite'
    have hrd_max : Sem.readVal (progOfTUs Libpsl.allFiles).tags mw bid 0 Libpsl.PslSafety.maxintTy =
        some (.int .u32 (BitVec.ofInt 32 (-1))) := by
      simpa [Sem.readVal, Libpsl.PslSafety.maxintTy, Libpsl.PslSafety.pcUint, CTy.unqual] using hrd_u32
    obtain ⟨blkW, hblkW, hmetaW⟩ := writeVal_preserves_metadata hblk0 hwrite
    have hblkFinal : mm.blocks bid = some { blkW with perm := .ro } := by
      rw [hblkOut, hresM, hroM, hblkW]; rfl
    have hrdFinal := (readVal_perm_irrel hblkW hblkFinal).symm.trans hrd_max
    exact ⟨hty.trans hresM, { blkW with perm := .ro }, hblkFinal,
      hmetaW.2.2.2.1.trans hkind0, rfl, hrdFinal⟩
  have hkeep : ∀ {e : Env} {mem : Mem} {i n : Nat} {link : Linkage} {d : VarDecl}
      {bid : BlockId} {ty : CTy} {newBid : BlockId} {newTy : CTy} {mm : Mem} {nn : Nat},
      (link, d) ∈ (progOfTUs Libpsl.allFiles).globals → P bid ty mem →
      allocVarInit (progOfTUs Libpsl.allFiles) e mem gb lb i n d =
        some (newBid, newTy, mm, nn) → P bid ty mm := by
    intro e mem i n link d bid ty newBid newTy mm nn _ ⟨hty, blk, hblk, hkind, hperm, hrd⟩ halloc
    have hblk' := allocVarInit_preserves_block hblk halloc
    exact ⟨hty, blk, hblk', hkind, hperm,
      (readVal_eq_of_block_eq (hblk'.trans hblk.symm)).trans hrd⟩
  have hin : ∀ {bid : BlockId} {ty : CTy},
      [("errno", eBid, .int .i32)].lookup "maxint" = some (bid, ty) → P bid ty mE := by
    intro bid ty hlk; simp [List.lookup] at hlk
  have hQfinal : ∀ {bid ty}, gEnv.lookup "maxint" = some (bid, ty) → P bid ty m1 :=
    initGlobs_binding_property (name := "maxint") P hnew hkeep hin hg
  have hmem : "maxint" ∈ (progOfTUs Libpsl.allFiles).globals.map (fun item => item.2.name) := by
    rw [allFiles_global_names]; decide
  obtain ⟨⟨bid, ty⟩, hbind⟩ := Option.isSome_iff_exists.mp
    (initProg_global_lookup_isSome_of_mem hmem init)
  obtain ⟨rfl, blk, hblk1, hkind, hperm, hrd1⟩ := hQfinal hbind
  refine ⟨bid, blk, by rw [hgenv]; exact hbind, by rw [hm01]; exact hblk1, hkind, hperm, ?_⟩
  rw [hpt.1, hm01]; exact hrd1

/-- Every initialized byte of a block produces a readable `ArrBlk` of `u8` (or `const i8`). -/
private theorem arrBlk_of_concrete_bytes {tags : TypeEnv} {el : CTy} {k : IntKind} {len : Nat}
    {blk : Block} (hunqual : el.unqual = .int k) (hk1 : k.bytes = 1) (hkal : k.align = 1)
    (hsz : len ≤ blk.size) (hby : ∀ i, i < len → ∃ u : UInt8, blk.bytes i = .byte u) :
    ArrBlk tags el len blk := by
  have helSz : sizeofTy tags el = 1 := by
    rw [sizeofTy_scalar tags (sk := .int k) (by simp [scalarKind?, hunqual])]; exact hk1
  refine ⟨by rw [helSz, Nat.mul_one]; exact hsz, fun i hi m b hb => ?_⟩
  rw [helSz, Int.ofNat_one, Int.mul_one]
  have hto : (Int64.ofInt (i : Int)).toInt = (i : Int) :=
    ofInt_off_toInt (n := blk.size) (by omega) (by omega) blk.sizeLt
  have hal : Mem.isAligned blk (Int64.ofInt (i : Int)) k.align = true := by
    rw [hkal, isAligned_iff]; refine ⟨by rw [hto]; omega, by decide, Nat.mod_one _⟩
  have hin : Mem.inBounds blk (Int64.ofInt (i : Int)) k.bytes = true := by
    rw [hk1, inBounds_iff]; refine ⟨by rw [hto]; omega, by rw [hto]; omega⟩
  obtain ⟨bv, hrd⟩ := readVal_int_of_bytes tags hb hal hin (by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simpa [hto] using hby i hi)
  exact ⟨.int k bv, by unfold Sem.readVal; simp only [hunqual]; exact hrd⟩

/-- `kDafsa[56267]` is initialized as a read-only global block with 56267 concrete bytes. -/
theorem init_psl_kDafsa {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0)) :
    ∃ bk blk, prog.globalEnv.lookup "kDafsa" =
        some (bk, .array (.const_ (.int .u8)) (some 56267)) ∧
      m0.blocks bk = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧
      ArrBlk prog.tags (.int .u8) 56267 blk := by
  obtain ⟨eBid, mE, env1, m1, ns1, fnStat, m2, _, hg, hs, rfl, rfl, _, hgenv, _⟩ :=
    Libpsl.Proof.initProg_stages init
  have hm01 : m0 = m1 := initStatics_mem_eq_all Libpsl.Proof.allFiles_noStatics hs
  let kTy : CTy := .array (.const_ (.int .u8)) (some 56267)
  let P : BlockId → CTy → Mem → Prop := fun bid ty mem =>
    ty = kTy ∧
    ∃ blk, mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧
      56267 ≤ blk.size ∧ ∀ i, i < 56267 → ∃ u : UInt8, blk.bytes i = .byte u
  have hnew : ∀ {e : Env} {mem : Mem} {i n : Nat} {link : Linkage} {d : VarDecl}
      {bid : BlockId} {ty : CTy} {mm : Mem} {nn : Nat},
      (link, d) ∈ (progOfTUs Libpsl.allFiles).globals → d.name = "kDafsa" →
      allocVarInit (progOfTUs Libpsl.allFiles) e mem gb lb i n d = some (bid, ty, mm, nn) →
        P bid ty mm := by
    intro e mem i n link d bid ty mm nn hmember hname halloc
    have hd := linked_kDafsa_decl hmember hname
    subst d
    have hinitK : pslTU_global_kDafsa.init? = some (.intSeq .dec pslTU_vals_kDafsa) := rfl
    have hresK : resolveDeclTy pslTU_global_kDafsa.ty pslTU_global_kDafsa.init? = kTy := rfl
    have hroK : kTy.isReadOnly = true := rfl
    obtain ⟨mA, mB, nsA, hchk, hwr, hty, hblkOut⟩ := allocVarInit_writeInitVal hinitK halloc
    have hszK : max 1 (sizeofTy (progOfTUs Libpsl.allFiles).tags kTy) = 56267 := by
      simp only [kTy, sizeofTy, sizeofAux]; rfl
    have hchk' : allocChecked mem 56267
        (max 1 (alignofTy (progOfTUs Libpsl.allFiles).tags kTy)) .rw .global (gb i)
        (fun _ => .byte 0) = some (bid, mA) := by simpa [hresK, hszK] using hchk
    obtain ⟨blk0, hblk0, hsz0, _, _, hkind0, _, hbytes0⟩ := allocChecked_new_block_contents hchk'
    have hwr' : writeInitVal (progOfTUs Libpsl.allFiles) e mA lb bid 0 kTy
        (.intSeq .dec pslTU_vals_kDafsa) n = some (mB, nsA) := by simpa [hresK] using hwr
    have hun : kTy.unqual = .array (.const_ (.int .u8)) (some 56267) := rfl
    have hleaf : kTy.arrayLeafIntKind? = some .u8 := rfl
    unfold writeInitVal at hwr'
    simp only [hun, hleaf, Option.map_eq_some_iff, Prod.mk.injEq] at hwr'
    obtain ⟨mB', hw, rfl, -⟩ := hwr'
    have hb2 := writeBytes_blocks_eq hblk0 hw
    have hbs : ∀ x ∈ (pslTU_vals_kDafsa.toList.flatMap fun v =>
        Mem.encodeInt IntKind.u8 (BitVec.ofInt IntKind.u8.bits v)), ∃ u, x = .byte u := by
      intro x hx
      simp only [List.mem_flatMap, Mem.encodeInt, List.mem_map] at hx
      obtain ⟨_, _, _, _, rfl⟩ := hx
      exact ⟨_, rfl⟩
    let blkW : Block := { blk0 with bytes := (fun idx =>
      if (0 : Int64).toInt.toNat ≤ idx ∧
         idx < (0 : Int64).toInt.toNat + (pslTU_vals_kDafsa.toList.flatMap fun v =>
            Mem.encodeInt IntKind.u8 (BitVec.ofInt IntKind.u8.bits v)).length then
        (pslTU_vals_kDafsa.toList.flatMap fun v =>
            Mem.encodeInt IntKind.u8 (BitVec.ofInt IntKind.u8.bits v))[idx - (0 : Int64).toInt.toNat]?.getD .undef
      else blk0.bytes idx) }
    have hblkFinal : mm.blocks bid = some { blkW with perm := .ro } := by
      rw [hblkOut, hresK, hroK, hb2]; rfl
    refine ⟨hty.trans hresK, { blkW with perm := .ro }, hblkFinal, hkind0, rfl,
      by simp [blkW, hsz0], fun idx _ => ?_⟩
    dsimp only [blkW]
    split
    · next hlt =>
      rw [List.getElem?_eq_getElem (by simpa using hlt.2), Option.getD_some]
      exact hbs _ (List.getElem_mem _)
    · exact ⟨0, hbytes0 idx⟩
  have hkeep : ∀ {e : Env} {mem : Mem} {i n : Nat} {link : Linkage} {d : VarDecl}
      {bid : BlockId} {ty : CTy} {newBid : BlockId} {newTy : CTy} {mm : Mem} {nn : Nat},
      (link, d) ∈ (progOfTUs Libpsl.allFiles).globals → P bid ty mem →
      allocVarInit (progOfTUs Libpsl.allFiles) e mem gb lb i n d =
        some (newBid, newTy, mm, nn) → P bid ty mm := by
    intro e mem i n link d bid ty newBid newTy mm nn _ ⟨hty, blk, hblk, hkind, hperm, hsz, hby⟩ halloc
    exact ⟨hty, blk, allocVarInit_preserves_block hblk halloc, hkind, hperm, hsz, hby⟩
  have hin : ∀ {bid : BlockId} {ty : CTy},
      [("errno", eBid, .int .i32)].lookup "kDafsa" = some (bid, ty) → P bid ty mE := by
    intro bid ty hlk; simp [List.lookup] at hlk
  have hQfinal : ∀ {bid ty}, gEnv.lookup "kDafsa" = some (bid, ty) → P bid ty m1 :=
    initGlobs_binding_property (name := "kDafsa") P hnew hkeep hin hg
  have hmem : "kDafsa" ∈ (progOfTUs Libpsl.allFiles).globals.map (fun item => item.2.name) := by
    rw [allFiles_global_names]; decide
  obtain ⟨⟨bid, ty⟩, hbind⟩ := Option.isSome_iff_exists.mp
    (initProg_global_lookup_isSome_of_mem hmem init)
  obtain ⟨rfl, blk, hblk1, hkind, hperm, hsz, hby⟩ := hQfinal hbind
  refine ⟨bid, blk, by rw [hgenv]; exact hbind, by rw [hm01]; exact hblk1, hkind, hperm,
    arrBlk_of_concrete_bytes rfl rfl rfl hsz hby⟩

/-- `builtin_psl` is bound with exact type `Libpsl.PslSafety.builtinTy`. -/
theorem init_psl_builtin_ty {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0)) :
    ∃ b, prog.globalEnv.lookup "builtin_psl" = some (b, Libpsl.PslSafety.builtinTy) := by
  obtain ⟨eBid, mE, env1, m1, ns1, _, _, _, hg, _, rfl, _, _, hgenv, _⟩ :=
    Libpsl.Proof.initProg_stages init
  let P : BlockId → CTy → Mem → Prop := fun bid ty _ => bid = bid ∧ ty = Libpsl.PslSafety.builtinTy
  have hnew : ∀ {e : Env} {mem : Mem} {i n : Nat} {link : Linkage} {d : VarDecl}
      {bid : BlockId} {ty : CTy} {mm : Mem} {nn : Nat},
      (link, d) ∈ (progOfTUs Libpsl.allFiles).globals → d.name = "builtin_psl" →
      allocVarInit (progOfTUs Libpsl.allFiles) e mem gb lb i n d = some (bid, ty, mm, nn) →
        P bid ty mm := by
    intro e mem i n link d bid ty mm nn hmember hname halloc
    have hd := linked_builtin_decl_eq hmember hname
    subst d
    unfold allocVarInit at halloc
    simp only [pslTU_global_builtin_psl, resolveDeclTy, bind, Option.bind, pure, Pure.pure] at halloc
    split at halloc
    · cases halloc
    · simp only [Option.some.injEq, Prod.mk.injEq] at halloc
      exact ⟨rfl, halloc.2.1.symm⟩
  have hkeep : ∀ {e : Env} {mem : Mem} {i n : Nat} {link : Linkage} {d : VarDecl}
      {bid : BlockId} {ty : CTy} {newBid : BlockId} {newTy : CTy} {mm : Mem} {nn : Nat},
      (link, d) ∈ (progOfTUs Libpsl.allFiles).globals → P bid ty mem →
      allocVarInit (progOfTUs Libpsl.allFiles) e mem gb lb i n d =
        some (newBid, newTy, mm, nn) → P bid ty mm := fun _ h _ => h
  have hin : ∀ {bid : BlockId} {ty : CTy},
      [("errno", eBid, .int .i32)].lookup "builtin_psl" = some (bid, ty) → P bid ty mE := by
    intro bid ty hlk; simp [List.lookup] at hlk
  have hQfinal : ∀ {bid ty}, gEnv.lookup "builtin_psl" = some (bid, ty) → P bid ty m1 :=
    fun {bid ty} => initGlobs_binding_property (name := "builtin_psl") P hnew hkeep hin hg
  have hmem : "builtin_psl" ∈ (progOfTUs Libpsl.allFiles).globals.map (fun item => item.2.name) := by
    rw [allFiles_global_names]; decide
  obtain ⟨⟨bid, ty⟩, hbind⟩ := Option.isSome_iff_exists.mp
    (initProg_global_lookup_isSome_of_mem hmem init)
  have hty := (hQfinal hbind).2
  subst hty
  exact ⟨bid, by rw [hgenv]; exact hbind⟩

/-- Convert `TableReady` into `ArrBlk` for `multibyte_length_table`. -/
private theorem arrBlk_of_tableReady {tags : TypeEnv} {m : Mem} {bt : BlockId} {blk : Block}
    (hb : m.blocks bt = some blk) (ht : Libpsl.Proof.TableReady m bt) :
    ArrBlk tags (.const_ (.int .i8)) 16 blk := by
  obtain ⟨blk', hb', _, hhi, hby⟩ := ht
  rw [hb] at hb'; cases hb'
  refine arrBlk_of_concrete_bytes rfl rfl rfl (by omega) (fun i hi => ?_)
  simpa using hby i hi

/-- Persistent global heaplet collecting the 7 read globals of `Libpsl.allFiles`. -/
private def queryGlobalsPMem (m0 : Mem) (blks : List BlockId) : PMem :=
  fun b => if b ∈ blks then m0.blocks b else none

/-- Generalized global heaplet extraction for any `view` whose `errnoBlock` is disjoint from
all read-only globals and private static scalars (used both sequentially and per-thread in
concurrent pool simulation). -/
theorem init_all_query_globals_of_disj {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {view : Libpsl.Contract.ApiView} {bBuilt : BlockId} {tyBuilt : CTy}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hlkBuilt : (prog.fnStatics "psl_builtin" ++ prog.globalEnv).lookup "builtin_psl" = some (bBuilt, tyBuilt))
    (hviewBuilt : ∀ x, view.builtin x ↔ x = bBuilt)
    (hkept : ApiGlobalsKept prog m0 m)
    (hroNe : ∀ {b blk}, m0.blocks b = some blk → blk.kind = .global → blk.perm = .ro → b ≠ view.errnoBlock)
    (hprivNe : ∀ {b}, PrivateStaticScalarBlock prog b → b ≠ view.errnoBlock) :
    ∃ (bBuiltin : BlockId) (G : PMem),
      (∀ x, view.builtin x ↔ x = bBuiltin) ∧
      (∀ b blk, G b = some blk → m.blocks b = some blk ∧ b ≠ view.errnoBlock) ∧
      Libpsl.LookupSafety.Globals prog G ∧
      Libpsl.PslSafety.LSGlobals prog G bBuiltin ∧
      Libpsl.PslSafety.Globals prog G (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) := by
  have hst : ∀ f, prog.fnStatics f = [] := fun f => Libpsl.Proof.initialized_static_env_empty init
  obtain ⟨bBuilt', hlkBuiltTy⟩ := init_psl_builtin_ty init
  have hbBuiltEq : bBuilt' = bBuilt := by
    rw [hst "psl_builtin", List.nil_append] at hlkBuilt
    rw [hlkBuiltTy] at hlkBuilt; cases hlkBuilt; rfl
  subst hbBuiltEq
  have hbuiltAll : ∀ f, (prog.fnStatics f ++ prog.globalEnv).lookup "builtin_psl" =
      some (bBuilt', Libpsl.PslSafety.builtinTy) := fun f => by
    rw [hst f, List.nil_append]; exact hlkBuiltTy
  obtain ⟨bt, _, tblk, hlkT, _, _, hbt0, htk, htp, htReady⟩ :=
    Libpsl.Proof.linked_init_table_env init
  obtain ⟨bk, kblk, hlkK, hbk0, hkk, hkp, hkArr⟩ := init_psl_kDafsa init
  obtain ⟨bm, mblk, hlkM, hbm0, hmk, hmp, hmRd⟩ := init_psl_maxint init
  obtain ⟨bNs, blkNs, hlkNs, hprivNs, _, hbNs0, _, _, hrdNs⟩ := init_psl_nsuffixes init
  obtain ⟨bNe, blkNe, hlkNe, hprivNe', _, hbNe0, _, _, hrdNe⟩ := init_psl_nexceptions init
  obtain ⟨bNw, blkNw, hlkNw, hprivNw, _, hbNw0, _, _, hrdNw⟩ := init_psl_nwildcards init
  obtain ⟨bFt, blkFt, hlkFt, hprivFt, _, hbFt0, _, _, hrdFt⟩ := init_psl_file_time init
  obtain ⟨bSha, tySha, hlkSha, htySha, _, _, _, _, _⟩ := Libpsl.Proof.init_sha1_cstring init
  obtain ⟨bFn, tyFn, hlkFn, htyFn, _, _, _, _, _⟩ := Libpsl.Proof.init_filename_cstring init
  obtain ⟨bDf, tyDf, hlkDf, htyDf, _, _, _, _, _⟩ := Libpsl.Proof.dist_init_cstring init
  have hpt := VCGen.Call.initProg_progOfTUs init
  let gBlks : List BlockId := [bt, bk, bm, bNs, bNe, bNw, bFt]
  let G : PMem := queryGlobalsPMem m0 gBlks
  have hGin : ∀ b, b ∈ gBlks → G b = m0.blocks b := fun b hb => by simp [G, queryGlobalsPMem, hb]
  refine ⟨bBuilt', G, hviewBuilt, ?_, ?_, ?_, ?_⟩
  · intro b blk hGb
    simp only [G, queryGlobalsPMem] at hGb
    split at hGb
    · rename_i hmem
      simp only [gBlks, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hbt0] at hGb; cases hGb; exact ⟨hkept.1 b tblk hbt0 htk htp, hroNe hbt0 htk htp⟩
      · rw [hbk0] at hGb; cases hGb; exact ⟨hkept.1 b kblk hbk0 hkk hkp, hroNe hbk0 hkk hkp⟩
      · rw [hbm0] at hGb; cases hGb; exact ⟨hkept.1 b mblk hbm0 hmk hmp, hroNe hbm0 hmk hmp⟩
      · rw [hbNs0] at hGb; cases hGb; exact ⟨hkept.2 b blkNs hprivNs hbNs0, hprivNe hprivNs⟩
      · rw [hbNe0] at hGb; cases hGb; exact ⟨hkept.2 b blkNe hprivNe' hbNe0, hprivNe hprivNe'⟩
      · rw [hbNw0] at hGb; cases hGb; exact ⟨hkept.2 b blkNw hprivNw hbNw0, hprivNe hprivNw⟩
      · rw [hbFt0] at hGb; cases hGb; exact ⟨hkept.2 b blkFt hprivFt hbFt0, hprivNe hprivFt⟩
    · cases hGb
  · refine ⟨bt, tblk, by rw [hst, List.nil_append]; exact hlkT,
      by rw [hGin bt (by simp [gBlks])]; exact hbt0, arrBlk_of_tableReady hbt0 htReady⟩
  · refine ⟨hbuiltAll "lookup_suffix", bk, by rw [hst, List.nil_append]; exact hlkK,
      ⟨kblk, by rw [hGin bk (by simp [gBlks])]; exact hbk0, hkArr⟩⟩
  · refine {
      maxint := ⟨bm, by rw [hst, List.nil_append]; exact hlkM,
        fval_of_readVal (by rw [hGin bm (by simp [gBlks])]; exact hbm0) hbm0 hmRd⟩
      builtin := fun f _ => hbuiltAll f
      nsuffixes := ⟨bNs, BitVec.ofInt 32 10231, by rw [hst, List.nil_append]; exact hlkNs,
        fval_of_readVal (by rw [hGin bNs (by simp [gBlks])]; exact hbNs0) hbNs0 hrdNs⟩
      nexceptions := ⟨bNe, BitVec.ofInt 32 8, by rw [hst, List.nil_append]; exact hlkNe,
        fval_of_readVal (by rw [hGin bNe (by simp [gBlks])]; exact hbNe0) hbNe0 hrdNe⟩
      nwildcards := ⟨bNw, BitVec.ofInt 32 281, by rw [hst, List.nil_append]; exact hlkNw,
        fval_of_readVal (by rw [hGin bNw (by simp [gBlks])]; exact hbNw0) hbNw0 hrdNw⟩
      file_time := ⟨bFt, BitVec.ofInt 64 1784989194, by rw [hst, List.nil_append]; exact hlkFt,
        fval_of_readVal (by rw [hGin bFt (by simp [gBlks])]; exact hbFt0) hbFt0 hrdFt⟩
      sha1 := ⟨bSha, by
        rw [hst, List.nil_append, hpt.2.2.2]
        have hlen : Libpsl.Proof.builtinSha1String.utf8ByteSize + 1 = 41 := by decide
        simpa [htySha, hlen] using hlkSha⟩
      filename := ⟨bFn, by
        rw [hst, List.nil_append, hpt.2.2.2]
        have hlen : Libpsl.Proof.builtinFilenameString.utf8ByteSize + 1 = 23 := by decide
        simpa [htyFn, hlen] using hlkFn⟩
      dist_filename := ⟨bDf, by
        rw [hst, List.nil_append, hpt.2.2.2]
        simpa [htyDf] using hlkDf⟩
    }

/-- Extract the persistent global heaplet `G` satisfying all 3 `Globals` records
(`LookupSafety.Globals`, `PslSafety.LSGlobals`, and `PslSafety.Globals`) and preserved
by `ApiGlobalsKept prog m0 m` with every block distinct from `view.errnoBlock`. -/
theorem init_all_query_globals {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {isOpen : Libpsl.External.Stdio.OpenStream} {view : Libpsl.Contract.ApiView}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m) :
    ∃ (bBuiltin : BlockId) (G : PMem),
      (∀ x, view.builtin x ↔ x = bBuiltin) ∧
      (∀ b blk, G b = some blk → m.blocks b = some blk ∧ b ≠ view.errnoBlock) ∧
      Libpsl.LookupSafety.Globals prog G ∧
      Libpsl.PslSafety.LSGlobals prog G bBuiltin ∧
      Libpsl.PslSafety.Globals prog G (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) := by
  obtain ⟨bBuilt, _, _, hlkBuilt, _, _, _, ⟨eblk0, heblk0, _, heperm0⟩,
    hviewBuilt, _, herrnoEq⟩ := hview
  refine init_all_query_globals_of_disj init hlkBuilt hviewBuilt hkept
    (fun {b blk} hb _ hp heq => by subst heq; rw [heblk0] at hb; cases hb; rw [heperm0] at hp; cases hp)
    (fun {b} hpriv heq => ?_)
  subst heq
  obtain ⟨bNs, _, hlkNs, _, hneNs, _⟩ := init_psl_nsuffixes init
  obtain ⟨bNe, _, hlkNe, _, hneNe, _⟩ := init_psl_nexceptions init
  obtain ⟨bNw, _, hlkNw, _, hneNw, _⟩ := init_psl_nwildcards init
  obtain ⟨bFt, _, hlkFt, _, hneFt, _⟩ := init_psl_file_time init
  obtain ⟨d, ty, hd, hint, hro, hlk⟩ := hpriv
  have hpt := VCGen.Call.initProg_progOfTUs init
  have hd' : (.static_, d) ∈ (progOfTUs Libpsl.allFiles).globals := by
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hg⟩ := Libpsl.Proof.initProg_stages init
    rwa [← hg]
  rw [Libpsl.Proof.linked_globalEntries, Libpsl.Proof.psl_globalEntries] at hd'
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd'
  rcases hd' with h | h | h | h | h | h | h | h | h | h | h
  · cases h; simp [Libpsl.Lookup.lookupTU_global_multibyte_length_table, CTy.isIntLike, CTy.unqual] at hint
  · cases h; simp [pslTU_global_kDafsa, CTy.isIntLike, CTy.unqual] at hint
  · cases h; simp [pslTU_global__psl_file_time] at hlk; rw [hlkFt] at hlk; cases hlk; exact hneFt herrnoEq
  · cases h; simp [pslTU_global__psl_nsuffixes] at hlk; rw [hlkNs] at hlk; cases hlk; exact hneNs herrnoEq
  · cases h; simp [pslTU_global__psl_nexceptions] at hlk; rw [hlkNe] at hlk; cases hlk; exact hneNe herrnoEq
  · cases h; simp [pslTU_global__psl_nwildcards] at hlk; rw [hlkNw] at hlk; cases hlk; exact hneNw herrnoEq
  · cases h; simp [pslTU_global__psl_sha1_checksum, CTy.isIntLike, CTy.unqual] at hint
  · cases h; simp [pslTU_global__psl_filename, CTy.isIntLike, CTy.unqual] at hint
  · cases h; simp [pslTU_global_builtin_psl, CTy.isIntLike, CTy.unqual] at hint
  · cases h; simp [pslTU_global__psl_dist_filename, CTy.isIntLike, CTy.unqual] at hint
  · cases h; simp [pslTU_global_maxint, CTy.isReadOnly] at hro

/-- The 9 external libc functions invoked along the entire query/IDNA/suffix subsystem. -/
def queryExtSyms : List String :=
  ["strlen", "strchr", "memcpy", "memchr", "free", "malloc", "strcpy", "strcmp", "strncmp"]

theorem queryExt_fn_none {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    {f : String} (hf : f ∈ queryExtSyms) : prog.fns f = none := by
  have hpt := VCGen.Call.initProg_progOfTUs init
  rw [hpt.2.1]
  simp only [queryExtSyms, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **All 47 verified C functions (`10` lookup + `5` lookup_suffix + `32` psl.c) are valid
simultaneously in `Libpsl.allFiles` with ZERO unproven internal hypotheses.** -/
theorem psl_all47_tableValid {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} {G : PMem} {bBuiltin : BlockId} {eBlk? : Option BlockId}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hGlL : Libpsl.LookupSafety.Globals prog G)
    (hGlLS : Libpsl.PslSafety.LSGlobals prog G bBuiltin)
    (hGlP : Libpsl.PslSafety.Globals prog G (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin))
    (hstrlen : ∀ n, FnValid prog strictPointerConfig ext G n "strlen" strlenSpec)
    (hstrchr : ∀ n, FnValid prog strictPointerConfig ext G n "strchr" strchrSpec)
    (hmemcpy : ∀ n, FnValid prog strictPointerConfig ext G n "memcpy"
      (Libpsl.PslSafety.memcpySpec prog.tags))
    (hmemchr : ∀ n, FnValid prog strictPointerConfig ext G n "memchr"
      (Libpsl.PslSafety.memchrSpec prog.tags))
    (hfree : ∀ n, FnValid prog strictPointerConfig ext G n "free" freeSpec)
    (hmalloc : ∀ n, FnValid prog strictPointerConfig ext G n "malloc"
      (Libpsl.PslSafety.mallocSpecOpt eBlk?))
    (hstrcpy : ∀ n, FnValid prog strictPointerConfig ext G n "strcpy"
      (Libpsl.PslSafety.strcpySpec prog.tags))
    (hstrcmp : ∀ n, FnValid prog strictPointerConfig ext G n "strcmp"
      Libpsl.PslSafety.strcmpSpec)
    (hstrncmp : ∀ n, FnValid prog strictPointerConfig ext G n "strncmp"
      Libpsl.PslSafety.strncmpSpec) :
    ∀ n, TableValid prog strictPointerConfig ext G
      (Libpsl.PslSafety.Γ (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) eBlk? prog.tags) n := by
  have hLook : ∀ n, FnValid prog strictPointerConfig ext G n "LookupStringInFixedSet"
      (Libpsl.LookupSafety.lookupSpec prog.tags) := fun n =>
    Libpsl.LookupSafety.lookup_safety (lookupLinked_allFiles init) hGlL n
      "LookupStringInFixedSet" _ rfl
  have hLs : ∀ n, FnValid prog strictPointerConfig ext G n "lookup_suffix"
      (Libpsl.PslSafety.lookupSuffixSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) prog.tags) :=
    Libpsl.PslSafety.lookup_suffix_valid (lsLinked_allFiles init) hGlLS hLook hmemchr hstrncmp
  exact Libpsl.PslSafety.psl_safety (pslLinked_allFiles init) hGlP
    (Libpsl.PslSafety.queryCtxReads prog.tags bBuiltin)
    hstrlen hstrchr hmemcpy hmemchr hfree hmalloc hstrcpy hstrcmp hLs

/-- All 47 C functions valid under `RuntimeContracts` with `withObserver (restrictExtErrnoGlobal ...)`. -/
theorem psl_all47_runtime_tableValid {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} {isOpen : Libpsl.External.Stdio.OpenStream}
    {G : PMem} {bBuiltin eBlk : BlockId} {obs : String} {Q : Val → Mem → OSState → Prop}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hobs : obs ∉ queryExtSyms)
    (hGlL : Libpsl.LookupSafety.Globals prog G)
    (hGlLS : Libpsl.PslSafety.LSGlobals prog G bBuiltin)
    (hGlP : Libpsl.PslSafety.Globals prog G (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)) :
    ∀ n, TableValid prog strictPointerConfig
      (withObserver (restrictExtErrnoGlobal ext queryExtSyms eBlk) obs Q) G
      (Libpsl.PslSafety.Γ (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) (some eBlk) prog.tags) n := by
  have hne : ∀ s, s ∈ queryExtSyms → s ≠ obs := fun s hs heq => hobs (heq ▸ hs)
  refine psl_all47_tableValid init hGlL hGlLS hGlP ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact strlen_fnValid (queryExt_fn_none init (by simp [queryExtSyms]))
      (fun args m os ret m' os' h => by
        rw [withObserver_ne _ _ _ (hne "strlen" (by simp [queryExtSyms]))] at h
        simp only [restrictExtErrnoGlobal, show "strlen" ∈ queryExtSyms by decide, ↓reduceIte] at h
        exact (hRT.coreLibc.strlen args m os (.ok ret m' os')).mp h.2.2)
      (fun args m os h => by
        rw [withObserver_ne _ _ _ (hne "strlen" (by simp [queryExtSyms]))] at h
        simp only [restrictExtErrnoGlobal, show "strlen" ∈ queryExtSyms by decide, ↓reduceIte] at h
        exact (hRT.coreLibc.strlen args m os .ub).mp h.2.2)
  · exact strchr_fnValid (queryExt_fn_none init (by simp [queryExtSyms]))
      (fun args m os ret m' os' h => by
        rw [withObserver_ne _ _ _ (hne "strchr" (by simp [queryExtSyms]))] at h
        simp only [restrictExtErrnoGlobal, show "strchr" ∈ queryExtSyms by decide, ↓reduceIte] at h
        simpa [Strings.StringOutcome] using (hRT.strings.strchr args m os (.ok ret m' os')).mp h.2.2)
      (fun args m os h => by
        rw [withObserver_ne _ _ _ (hne "strchr" (by simp [queryExtSyms]))] at h
        simp only [restrictExtErrnoGlobal, show "strchr" ∈ queryExtSyms by decide, ↓reduceIte] at h
        simpa [Strings.StringOutcome] using (hRT.strings.strchr args m os .ub).mp h.2.2)
  · exact psl_memcpy_fnValid (queryExt_fn_none init (by simp [queryExtSyms]))
      (fun args m os ret m' os' h => by
        rw [withObserver_ne _ _ _ (hne "memcpy" (by simp [queryExtSyms]))] at h
        simp only [restrictExtErrnoGlobal, show "memcpy" ∈ queryExtSyms by decide, ↓reduceIte] at h
        exact (hRT.coreLibc.memcpy args m os (.ok ret m' os')).mp h.2.2)
      (fun args m os h => by
        rw [withObserver_ne _ _ _ (hne "memcpy" (by simp [queryExtSyms]))] at h
        simp only [restrictExtErrnoGlobal, show "memcpy" ∈ queryExtSyms by decide, ↓reduceIte] at h
        exact (hRT.coreLibc.memcpy args m os .ub).mp h.2.2)
  · exact psl_memchr_fnValid (queryExt_fn_none init (by simp [queryExtSyms]))
      (fun args m os ret m' os' h => by
        rw [withObserver_ne _ _ _ (hne "memchr" (by simp [queryExtSyms]))] at h
        simp only [restrictExtErrnoGlobal, show "memchr" ∈ queryExtSyms by decide, ↓reduceIte] at h
        exact (hRT.coreLibc.memchr args m os (.ok ret m' os')).mp h.2.2)
      (fun args m os h => by
        rw [withObserver_ne _ _ _ (hne "memchr" (by simp [queryExtSyms]))] at h
        simp only [restrictExtErrnoGlobal, show "memchr" ∈ queryExtSyms by decide, ↓reduceIte] at h
        exact (hRT.coreLibc.memchr args m os .ub).mp h.2.2)
  · exact free_fnValid (queryExt_fn_none init (by simp [queryExtSyms]))
      (fun args m os ret m' os' h => by
        rw [withObserver_ne _ _ _ (hne "free" (by simp [queryExtSyms]))] at h
        simp only [restrictExtErrnoGlobal, show "free" ∈ queryExtSyms by decide, ↓reduceIte] at h
        exact (hRT.coreLibc.free args m os (.ok ret m' os')).mp h.2.2)
      (fun args m os h => by
        rw [withObserver_ne _ _ _ (hne "free" (by simp [queryExtSyms]))] at h
        simp only [restrictExtErrnoGlobal, show "free" ∈ queryExtSyms by decide, ↓reduceIte] at h
        exact (hRT.coreLibc.free args m os .ub).mp h.2.2)
  · exact malloc_opt_errno_fnValid (queryExt_fn_none init (by simp [queryExtSyms]))
      (fun args m os ret m' os' h => by
        rw [withObserver_ne _ _ _ (hne "malloc" (by simp [queryExtSyms]))] at h
        simp only [restrictExtErrnoGlobal, show "malloc" ∈ queryExtSyms by decide, ↓reduceIte] at h
        exact ⟨h.1, h.2.1, (hRT.coreLibc.malloc args m os (.ok ret m' os')).mp h.2.2⟩)
      (fun args m os h => by
        rw [withObserver_ne _ _ _ (hne "malloc" (by simp [queryExtSyms]))] at h
        simp only [restrictExtErrnoGlobal, show "malloc" ∈ queryExtSyms by decide, ↓reduceIte] at h
        exact (hRT.coreLibc.malloc args m os .ub).mp h.2.2)
  · exact psl_strcpy_fnValid (queryExt_fn_none init (by simp [queryExtSyms]))
      (fun args m os ret m' os' h => by
        rw [withObserver_ne _ _ _ (hne "strcpy" (by simp [queryExtSyms]))] at h
        simp only [restrictExtErrnoGlobal, show "strcpy" ∈ queryExtSyms by decide, ↓reduceIte] at h
        simpa [Strings.StringOutcome] using (hRT.strings.strcpy args m os (.ok ret m' os')).mp h.2.2)
      (fun args m os h => by
        rw [withObserver_ne _ _ _ (hne "strcpy" (by simp [queryExtSyms]))] at h
        simp only [restrictExtErrnoGlobal, show "strcpy" ∈ queryExtSyms by decide, ↓reduceIte] at h
        simpa [Strings.StringOutcome] using (hRT.strings.strcpy args m os .ub).mp h.2.2)
  · exact psl_strcmp_fnValid (queryExt_fn_none init (by simp [queryExtSyms]))
      (fun args m os ret m' os' h => by
        rw [withObserver_ne _ _ _ (hne "strcmp" (by simp [queryExtSyms]))] at h
        simp only [restrictExtErrnoGlobal, show "strcmp" ∈ queryExtSyms by decide, ↓reduceIte] at h
        simpa [Strings.StringOutcome] using (hRT.strings.strcmp args m os (.ok ret m' os')).mp h.2.2)
      (fun args m os h => by
        rw [withObserver_ne _ _ _ (hne "strcmp" (by simp [queryExtSyms]))] at h
        simp only [restrictExtErrnoGlobal, show "strcmp" ∈ queryExtSyms by decide, ↓reduceIte] at h
        simpa [Strings.StringOutcome] using (hRT.strings.strcmp args m os .ub).mp h.2.2)
  · exact strncmp_fnValid (queryExt_fn_none init (by simp [queryExtSyms]))
      (fun args m os ret m' os' h => by
        rw [withObserver_ne _ _ _ (hne "strncmp" (by simp [queryExtSyms]))] at h
        simp only [restrictExtErrnoGlobal, show "strncmp" ∈ queryExtSyms by decide, ↓reduceIte] at h
        simpa [Strings.StringOutcome] using (hRT.strings.strncmp args m os (.ok ret m' os')).mp h.2.2)
      (fun args m os h => by
        rw [withObserver_ne _ _ _ (hne "strncmp" (by simp [queryExtSyms]))] at h
        simp only [restrictExtErrnoGlobal, show "strncmp" ∈ queryExtSyms by decide, ↓reduceIte] at h
        simpa [Strings.StringOutcome] using (hRT.strings.strncmp args m os .ub).mp h.2.2)

/-- External handler matching pure `Machine.Libc.ExtStep` for core libc (`malloc`/`free`/`strlen`/
`memcpy`/`memchr`) and `Libpsl.External.Strings.StringsContracts` for string routines. -/
structure PureQueryExt (ext : ExtHandler) : Prop where
  malloc : ∀ args m os out, ext "malloc" args m os out ↔ Libc.ExtStep "malloc" args m os out
  free : ∀ args m os out, ext "free" args m os out ↔ Libc.ExtStep "free" args m os out
  strlen : ∀ args m os out, ext "strlen" args m os out ↔ Libc.ExtStep "strlen" args m os out
  memcpy : ∀ args m os out, ext "memcpy" args m os out ↔ Libc.ExtStep "memcpy" args m os out
  memchr : ∀ args m os out, ext "memchr" args m os out ↔ Libc.ExtStep "memchr" args m os out
  strings : Strings.StringsContracts ext

/-- All 47 C functions valid under `PureQueryExt` (`eBlk? = none`, no errno mutations). -/
theorem psl_all47_pure_tableValid {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} {G : PMem} {bBuiltin : BlockId} {obs : String}
    {Q : Val → Mem → OSState → Prop}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hP : PureQueryExt ext)
    (hobs : obs ∉ queryExtSyms)
    (hGlL : Libpsl.LookupSafety.Globals prog G)
    (hGlLS : Libpsl.PslSafety.LSGlobals prog G bBuiltin)
    (hGlP : Libpsl.PslSafety.Globals prog G (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)) :
    ∀ n, TableValid prog strictPointerConfig
      (withObserver (restrictExt ext queryExtSyms) obs Q) G
      (Libpsl.PslSafety.Γ (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) none prog.tags) n := by
  have hne : ∀ s, s ∈ queryExtSyms → s ≠ obs := fun s hs heq => hobs (heq ▸ hs)
  refine psl_all47_tableValid init hGlL hGlLS hGlP ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact strlen_fnValid (queryExt_fn_none init (by simp [queryExtSyms]))
      (fun args m os ret m' os' h => by
        rw [withObserver_ne _ _ _ (hne "strlen" (by simp [queryExtSyms])),
          restrictExt_mem _ _ (by simp [queryExtSyms])] at h
        exact (hP.strlen args m os (.ok ret m' os')).mp h)
      (fun args m os h => by
        rw [withObserver_ne _ _ _ (hne "strlen" (by simp [queryExtSyms])),
          restrictExt_mem _ _ (by simp [queryExtSyms])] at h
        exact (hP.strlen args m os .ub).mp h)
  · exact strchr_fnValid (queryExt_fn_none init (by simp [queryExtSyms]))
      (fun args m os ret m' os' h => by
        rw [withObserver_ne _ _ _ (hne "strchr" (by simp [queryExtSyms])),
          restrictExt_mem _ _ (by simp [queryExtSyms])] at h
        simpa [Strings.StringOutcome] using (hP.strings.strchr args m os (.ok ret m' os')).mp h)
      (fun args m os h => by
        rw [withObserver_ne _ _ _ (hne "strchr" (by simp [queryExtSyms])),
          restrictExt_mem _ _ (by simp [queryExtSyms])] at h
        simpa [Strings.StringOutcome] using (hP.strings.strchr args m os .ub).mp h)
  · exact psl_memcpy_fnValid (queryExt_fn_none init (by simp [queryExtSyms]))
      (fun args m os ret m' os' h => by
        rw [withObserver_ne _ _ _ (hne "memcpy" (by simp [queryExtSyms])),
          restrictExt_mem _ _ (by simp [queryExtSyms])] at h
        exact (hP.memcpy args m os (.ok ret m' os')).mp h)
      (fun args m os h => by
        rw [withObserver_ne _ _ _ (hne "memcpy" (by simp [queryExtSyms])),
          restrictExt_mem _ _ (by simp [queryExtSyms])] at h
        exact (hP.memcpy args m os .ub).mp h)
  · exact psl_memchr_fnValid (queryExt_fn_none init (by simp [queryExtSyms]))
      (fun args m os ret m' os' h => by
        rw [withObserver_ne _ _ _ (hne "memchr" (by simp [queryExtSyms])),
          restrictExt_mem _ _ (by simp [queryExtSyms])] at h
        exact (hP.memchr args m os (.ok ret m' os')).mp h)
      (fun args m os h => by
        rw [withObserver_ne _ _ _ (hne "memchr" (by simp [queryExtSyms])),
          restrictExt_mem _ _ (by simp [queryExtSyms])] at h
        exact (hP.memchr args m os .ub).mp h)
  · exact free_fnValid (queryExt_fn_none init (by simp [queryExtSyms]))
      (fun args m os ret m' os' h => by
        rw [withObserver_ne _ _ _ (hne "free" (by simp [queryExtSyms])),
          restrictExt_mem _ _ (by simp [queryExtSyms])] at h
        exact (hP.free args m os (.ok ret m' os')).mp h)
      (fun args m os h => by
        rw [withObserver_ne _ _ _ (hne "free" (by simp [queryExtSyms])),
          restrictExt_mem _ _ (by simp [queryExtSyms])] at h
        exact (hP.free args m os .ub).mp h)
  · exact malloc_opt_none_fnValid (queryExt_fn_none init (by simp [queryExtSyms]))
      (fun args m os ret m' os' h => by
        rw [withObserver_ne _ _ _ (hne "malloc" (by simp [queryExtSyms])),
          restrictExt_mem _ _ (by simp [queryExtSyms])] at h
        exact (hP.malloc args m os (.ok ret m' os')).mp h)
      (fun args m os h => by
        rw [withObserver_ne _ _ _ (hne "malloc" (by simp [queryExtSyms])),
          restrictExt_mem _ _ (by simp [queryExtSyms])] at h
        exact (hP.malloc args m os .ub).mp h)
  · exact psl_strcpy_fnValid (queryExt_fn_none init (by simp [queryExtSyms]))
      (fun args m os ret m' os' h => by
        rw [withObserver_ne _ _ _ (hne "strcpy" (by simp [queryExtSyms])),
          restrictExt_mem _ _ (by simp [queryExtSyms])] at h
        simpa [Strings.StringOutcome] using (hP.strings.strcpy args m os (.ok ret m' os')).mp h)
      (fun args m os h => by
        rw [withObserver_ne _ _ _ (hne "strcpy" (by simp [queryExtSyms])),
          restrictExt_mem _ _ (by simp [queryExtSyms])] at h
        simpa [Strings.StringOutcome] using (hP.strings.strcpy args m os .ub).mp h)
  · exact psl_strcmp_fnValid (queryExt_fn_none init (by simp [queryExtSyms]))
      (fun args m os ret m' os' h => by
        rw [withObserver_ne _ _ _ (hne "strcmp" (by simp [queryExtSyms])),
          restrictExt_mem _ _ (by simp [queryExtSyms])] at h
        simpa [Strings.StringOutcome] using (hP.strings.strcmp args m os (.ok ret m' os')).mp h)
      (fun args m os h => by
        rw [withObserver_ne _ _ _ (hne "strcmp" (by simp [queryExtSyms])),
          restrictExt_mem _ _ (by simp [queryExtSyms])] at h
        simpa [Strings.StringOutcome] using (hP.strings.strcmp args m os .ub).mp h)
  · exact strncmp_fnValid (queryExt_fn_none init (by simp [queryExtSyms]))
      (fun args m os ret m' os' h => by
        rw [withObserver_ne _ _ _ (hne "strncmp" (by simp [queryExtSyms])),
          restrictExt_mem _ _ (by simp [queryExtSyms])] at h
        simpa [Strings.StringOutcome] using (hP.strings.strncmp args m os (.ok ret m' os')).mp h)
      (fun args m os h => by
        rw [withObserver_ne _ _ _ (hne "strncmp" (by simp [queryExtSyms])),
          restrictExt_mem _ _ (by simp [queryExtSyms])] at h
        simpa [Strings.StringOutcome] using (hP.strings.strncmp args m os .ub).mp h)

/-! ## 4. Bridging `Contract.contextValid` & `CString` to `QueryCtxOk` & `PslCStr` -/

/-- Every suffix entry's `label` pointer is disjoint from a given block (e.g. `view.errnoBlock`). -/
def EntryLabelsDisjoint (tags : TypeEnv) (m : Mem) (p : Val) (eBlk : BlockId) : Prop :=
  ∀ v entries count i rule label lb lo,
    Contract.field? tags m p Contract.ctxTy "suffixes" = some v →
    Contract.field? tags m v Contract.vectorTy "entry" = some entries →
    Contract.natField? tags m v Contract.vectorTy "cur" = some count →
    i < count →
    Contract.vectorSlot? tags m entries i = some rule →
    Contract.field? tags m rule Contract.entryTy "label" = some label →
    label = .ptr lb lo → lb ≠ eBlk

private theorem field?_unfold {tags : TypeEnv} {m : Mem} {b : BlockId} {sty fty : CTy}
    {fname : String} {foff : Nat} {v : Val}
    (hfl : fieldLayout? tags sty fname = some (foff, fty))
    (hf : Contract.field? tags m (.ptr b 0) sty fname = some v) :
    Sem.readVal tags m b (Int64.ofInt (foff : Int)) fty = some v := by
  unfold Contract.field? at hf
  simp only [hfl, Int64.toInt_zero, Int.zero_add, bind, Option.bind] at hf
  exact hf

private theorem natField?_i32 {tags : TypeEnv} {m : Mem} {b : BlockId} {sty : CTy}
    {fname : String} {foff : Nat} {n : Nat}
    (hfl : fieldLayout? tags sty fname = some (foff, .int .i32))
    (hn : Contract.natField? tags m (.ptr b 0) sty fname = some n) :
    ∃ bv : BitVec 32, Sem.readVal tags m b (Int64.ofInt (foff : Int)) (.int .i32) =
        some (.int .i32 bv) ∧ 0 ≤ bv.toInt ∧ bv.toInt.toNat = n := by
  unfold Contract.natField? at hn
  simp only [bind, Option.bind] at hn
  cases hf : Contract.field? tags m (.ptr b 0) sty fname with
  | none => rw [hf] at hn; cases hn
  | some v =>
    rw [hf] at hn
    have hrd := field?_unfold hfl hf
    obtain ⟨bv, rfl⟩ := readVal_int_value_shape hrd
    simp only [IntKind.signed, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hn
    split at hn
    · rename_i hge
      cases hn
      exact ⟨bv, hrd, hge, rfl⟩
    · cases hn

private theorem natField?_u16 {tags : TypeEnv} {m : Mem} {b : BlockId} {sty : CTy}
    {fname : String} {foff : Nat} {n : Nat}
    (hfl : fieldLayout? tags sty fname = some (foff, .int .u16))
    (hn : Contract.natField? tags m (.ptr b 0) sty fname = some n) :
    ∃ bv : BitVec 16, Sem.readVal tags m b (Int64.ofInt (foff : Int)) (.int .u16) =
        some (.int .u16 bv) ∧ bv.toNat = n := by
  unfold Contract.natField? at hn
  simp only [bind, Option.bind] at hn
  cases hf : Contract.field? tags m (.ptr b 0) sty fname with
  | none => rw [hf] at hn; cases hn
  | some v =>
    rw [hf] at hn
    have hrd := field?_unfold hfl hf
    obtain ⟨bv, rfl⟩ := readVal_int_value_shape hrd
    simp only [IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq] at hn
    exact ⟨bv, hrd, hn⟩

private theorem natField?_sizeT {tags : TypeEnv} {m : Mem} {b : BlockId} {sty : CTy}
    {fname : String} {foff : Nat} {n : Nat}
    (hfl : fieldLayout? tags sty fname = some (foff, Libpsl.PslSafety.sizeT))
    (hn : Contract.natField? tags m (.ptr b 0) sty fname = some n) :
    ∃ bv : BitVec 64, Sem.readVal tags m b (Int64.ofInt (foff : Int)) Libpsl.PslSafety.sizeT =
        some (.int .u64 bv) ∧ bv.toNat = n := by
  unfold Contract.natField? at hn
  simp only [bind, Option.bind] at hn
  cases hf : Contract.field? tags m (.ptr b 0) sty fname with
  | none => rw [hf] at hn; cases hn
  | some v =>
    rw [hf] at hn
    have hrd := field?_unfold hfl hf
    have hrd' : Sem.readVal tags m b (Int64.ofInt (foff : Int)) (.int .u64) = some v := by
      simpa [Sem.readVal, Libpsl.PslSafety.sizeT, CTy.unqual] using hrd
    obtain ⟨bv, rfl⟩ := readVal_int_value_shape hrd'
    simp only [IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq] at hn
    exact ⟨bv, hrd, hn⟩

private theorem fbytes_of_readable {m : Mem} {F : PMem} {b : BlockId} {off : Int64} {n : Nat}
    (hF : ∀ blk, m.blocks b = some blk → F b = some blk)
    (hr : C99.Spec.Readable m (.ptr b off) n) :
    Libpsl.PslSafety.FBytes F b off.toInt n := by
  obtain ⟨b', off', blk, hptr, hb, hin, hby⟩ := hr
  cases hptr
  have hbounds := inBounds_iff.mp hin
  exact ⟨hbounds.1, blk, hF blk hb, by omega, hby⟩

private theorem farr_u8_of_readable {tags : TypeEnv} {m : Mem} {F : PMem} {b : BlockId} {n : Nat}
    (hF : ∀ blk, m.blocks b = some blk → F b = some blk)
    (hr : C99.Spec.Readable m (.ptr b 0) n) :
    FArr tags F b (.int .u8) n := by
  obtain ⟨b', off', blk, hptr, hb, hin, hby⟩ := hr
  cases hptr
  have hbounds := inBounds_iff.mp hin
  refine ⟨blk, hF blk hb, arrBlk_of_concrete_bytes rfl rfl rfl (by simpa using hbounds.2) ?_⟩
  intro i hi; simpa using hby i hi

private theorem entryRO_of_entryReadable {tags : TypeEnv} {m : Mem} {F : PMem} {eb : BlockId}
    (hF_heap : ∀ b blk, m.blocks b = some blk → blk.kind = .heap → F b = some blk)
    (hF_lbl : ∀ lb lo, Contract.field? tags m (.ptr eb 0) Contract.entryTy "label" = some (.ptr lb lo) →
      ∀ blk, m.blocks lb = some blk → F lb = some blk)
    (he : Contract.entryReadable tags m (.ptr eb 0)) :
    Libpsl.PslSafety.EntryRO tags F eb := by
  obtain ⟨⟨eb', blk, hptr, hmb, hkind, hin, hal⟩,
    label, len, nlabels, flags, hfl_lbl, hfl_len, hread, hfl_nl, hfl_fl⟩ := he
  cases hptr
  have hlay := Libpsl.PslSafety.hasLayout_entryL tags
  have hszE : sizeofTy tags Contract.entryTy = 144 := by
    have hs := Libpsl.PslSafety.hasSize_entryL tags
    exact hs.size
  have halE : alignofTy tags Contract.entryTy = 8 := by
    have hs := Libpsl.PslSafety.hasSize_entryL tags
    exact hs.align
  have hszBlk : 144 ≤ blk.size := by
    have hb := (inBounds_iff.mp hin).2; rw [hszE] at hb; simpa using hb
  have halBlk : blk.baseAddr.toNat % 8 = 0 := by
    have ha := (isAligned_iff.mp hal).2.2; rw [halE] at ha; simpa using ha
  have hfl0 : fieldLayout? tags Contract.entryTy "label" = some (128, Libpsl.PslSafety.strP) :=
    hlay.field "label" 128 _ rfl
  have hfl1 : fieldLayout? tags Contract.entryTy "length" = some (136, .int .u16) :=
    hlay.field "length" 136 _ rfl
  have hfl2 : fieldLayout? tags Contract.entryTy "nlabels" = some (138, .int .u8) :=
    hlay.field "nlabels" 138 _ rfl
  have hfl3 : fieldLayout? tags Contract.entryTy "flags" = some (139, .int .u8) :=
    hlay.field "flags" 139 _ rfl
  have ⟨lb, lo, lblk, hlbl_eq, _, _, _⟩ := hread
  subst hlbl_eq
  obtain ⟨elen, hrd_len, helenEq⟩ := natField?_u16 hfl1 hfl_len
  have hrd_lbl := field?_unfold hfl0 hfl_lbl
  have hrd_nl := field?_unfold hfl2 hfl_nl
  have hrd_fl := field?_unfold hfl3 hfl_fl
  obtain ⟨nl, rfl⟩ := readVal_int_value_shape hrd_nl
  obtain ⟨fl, rfl⟩ := readVal_int_value_shape hrd_fl
  let evals : String → Option Val := fun f =>
    if f = "label" then some (.ptr lb lo)
    else if f = "length" then some (.int .u16 elen)
    else if f = "nlabels" then some (.int .u8 nl)
    else if f = "flags" then some (.int .u8 fl)
    else none
  have hobj : FObj tags F eb Libpsl.PslSafety.entryL evals := by
    refine ⟨blk, hF_heap eb blk hmb hkind, hszBlk, halBlk, rfl, ?_⟩
    intro o f ty x hcell hx m' hm'
    have heq := readVal_eq_of_block_eq (tags := tags) (off := Int64.ofInt (o : Int)) (ty := ty)
      (hm'.trans hmb.symm)
    rw [heq]
    simp only [SLayout.cellAt, Libpsl.PslSafety.entryL, cellAtList] at hcell
    split at hcell
    · subst o; cases hcell; simp only [evals, ↓reduceIte, Option.some.injEq] at hx; subst x; exact hrd_lbl
    · split at hcell
      · subst o; cases hcell; simp only [evals, show "length" ≠ "label" by decide, ↓reduceIte, Option.some.injEq] at hx; subst x; exact hrd_len
      · split at hcell
        · subst o; cases hcell; simp only [evals, show "nlabels" ≠ "label" by decide, show "nlabels" ≠ "length" by decide, ↓reduceIte, Option.some.injEq] at hx; subst x; exact hrd_nl
        · split at hcell
          · subst o; cases hcell; simp only [evals, show "flags" ≠ "label" by decide, show "flags" ≠ "length" by decide, show "flags" ≠ "nlabels" by decide, ↓reduceIte, Option.some.injEq] at hx; subst x; exact hrd_fl
          · cases hcell
  have hloEq : Int64.ofInt lo.toInt = lo := int64_ofInt_toInt_self lo
  have hfby : Libpsl.PslSafety.FBytes F lb lo.toInt elen.toNat := by
    have hfb1 := fbytes_of_readable (hF_lbl lb lo hfl_lbl) hread
    obtain ⟨h0, blkL, hFl, hszL, hbyL⟩ := hfb1
    exact ⟨h0, blkL, hFl, by omega, fun j hj => hbyL j (by omega)⟩
  exact ⟨evals, lb, lo.toInt, elen, nl, fl, hobj, by simp [evals, hloEq],
    by simp [evals], by simp [evals], by simp [evals], hfby⟩

private theorem vectorRO_of_vectorReadable {tags : TypeEnv} {m : Mem} {F : PMem} {vb : BlockId}
    (hF_heap : ∀ b blk, m.blocks b = some blk → blk.kind = .heap → F b = some blk)
    (hF_lbl : ∀ entries count i rule lb lo,
      Contract.field? tags m (.ptr vb 0) Contract.vectorTy "entry" = some entries →
      Contract.natField? tags m (.ptr vb 0) Contract.vectorTy "cur" = some count →
      i < count →
      Contract.vectorSlot? tags m entries i = some rule →
      Contract.field? tags m rule Contract.entryTy "label" = some (.ptr lb lo) →
      ∀ blk, m.blocks lb = some blk → F lb = some blk)
    (hv : Contract.vectorReadable tags m (.ptr vb 0)) :
    Libpsl.PslSafety.VectorRO tags F vb := by
  obtain ⟨⟨vb', vblk, hptr, hmv, hvkind, hvin, hval⟩,
    cap, count, entries, vb2, ab, hptr2, hentEq, _, hcmp, hmax, hcur, hle, hent,
    ⟨ablk, hmab, hakind, hain, haal⟩, hitems⟩ := hv
  cases hptr; cases hptr2; subst hentEq
  have hlay := Libpsl.PslSafety.hasLayout_vecL tags
  have hszV : sizeofTy tags Contract.vectorTy = 24 := by
    have hs := hasSize_of_tags (tags := tags) (sty := Contract.vectorTy) (L := Libpsl.PslSafety.vecL)
      4 (by rfl) (by cases tags <;> simp [Nat.ble]) rfl rfl
    exact hs.size
  have halV : alignofTy tags Contract.vectorTy = 8 := by
    have hs := hasSize_of_tags (tags := tags) (sty := Contract.vectorTy) (L := Libpsl.PslSafety.vecL)
      4 (by rfl) (by cases tags <;> simp [Nat.ble]) rfl rfl
    exact hs.align
  have hszBlk : 24 ≤ vblk.size := by
    have hb := (inBounds_iff.mp hvin).2; rw [hszV] at hb; simpa using hb
  have halBlk : vblk.baseAddr.toNat % 8 = 0 := by
    have ha := (isAligned_iff.mp hval).2.2; rw [halV] at ha; simpa using ha
  have hfl0 : fieldLayout? tags Contract.vectorTy "cmp" = some (0, Libpsl.PslSafety.cmpT) :=
    hlay.field "cmp" 0 _ rfl
  have hfl1 : fieldLayout? tags Contract.vectorTy "entry" = some (8, .ptr (.ptr Libpsl.PslSafety.entryT)) :=
    hlay.field "entry" 8 _ rfl
  have hfl2 : fieldLayout? tags Contract.vectorTy "max" = some (16, .int .i32) :=
    hlay.field "max" 16 _ rfl
  have hfl3 : fieldLayout? tags Contract.vectorTy "cur" = some (20, .int .i32) :=
    hlay.field "cur" 20 _ rfl
  have hrd_cmp := field?_unfold hfl0 hcmp
  have hrd_ent := field?_unfold hfl1 hent
  obtain ⟨maxv, hrd_max, _, _⟩ := natField?_i32 hfl2 hmax
  obtain ⟨curv, hrd_cur, hcur0, hcurEq⟩ := natField?_i32 hfl3 hcur
  let vvals : String → Option Val := fun f =>
    if f = "cmp" then some (.fnPtr "suffix_compare_array")
    else if f = "entry" then some (.ptr ab 0)
    else if f = "max" then some (.int .i32 maxv)
    else if f = "cur" then some (.int .i32 curv)
    else none
  have hvobj : FObj tags F vb Libpsl.PslSafety.vecL vvals := by
    refine ⟨vblk, hF_heap vb vblk hmv hvkind, hszBlk, halBlk, rfl, ?_⟩
    intro o f ty x hcell hx m' hm'
    have heq := readVal_eq_of_block_eq (tags := tags) (off := Int64.ofInt (o : Int)) (ty := ty)
      (hm'.trans hmv.symm)
    rw [heq]
    simp only [SLayout.cellAt, Libpsl.PslSafety.vecL, cellAtList] at hcell
    split at hcell
    · subst o; cases hcell; simp only [vvals, ↓reduceIte, Option.some.injEq] at hx; subst x; exact hrd_cmp
    · split at hcell
      · subst o; cases hcell; simp only [vvals, show "entry" ≠ "cmp" by decide, ↓reduceIte, Option.some.injEq] at hx; subst x; exact hrd_ent
      · split at hcell
        · subst o; cases hcell; simp only [vvals, show "max" ≠ "cmp" by decide, show "max" ≠ "entry" by decide, ↓reduceIte, Option.some.injEq] at hx; subst x; exact hrd_max
        · split at hcell
          · subst o; cases hcell; simp only [vvals, show "cur" ≠ "cmp" by decide, show "cur" ≠ "entry" by decide, show "cur" ≠ "max" by decide, ↓reduceIte, Option.some.injEq] at hx; subst x; exact hrd_cur
          · cases hcell
  have hszPtr : sizeofTy tags Contract.entryPtrTy = 8 := sizeofTy_scalar tags (sk := .ptr) rfl
  have halPtr : alignofTy tags Contract.entryPtrTy = 8 := alignofTy_scalar tags (sk := .ptr) rfl
  have hasz : curv.toInt.toNat * 8 ≤ ablk.size := by
    have hb := (inBounds_iff.mp hain).2
    rw [hszPtr] at hb
    have hmul : curv.toInt.toNat * 8 ≤ cap * 8 := Nat.mul_le_mul_right 8 (by omega)
    simpa using Nat.le_trans hmul (by simpa using hb)
  have haal8 : Mem.isAligned ablk 0 8 = true := by rwa [halPtr] at haal
  have hitemEx : ∀ i, i < count → ∃ eb : BlockId,
      Contract.vectorSlot? tags m (.ptr ab 0) i = some (.ptr eb 0) ∧
      Contract.entryReadable tags m (.ptr eb 0) := by
    intro i hi
    obtain ⟨rule, hslot, hentR, _, _, _⟩ := hitems i hi
    have ⟨⟨eb, _, hreq, _, _, _, _⟩, _⟩ := hentR
    subst hreq
    exact ⟨eb, hslot, hentR⟩
  classical
  let entPtrs : Nat → BlockId := fun i =>
    if hi : i < count then (hitemEx i hi).choose else 0
  refine ⟨vvals, ab, maxv, curv, entPtrs, hvobj, by simp [vvals], by simp [vvals],
    by simp [vvals], by simp [vvals], hcur0, ablk, hF_heap ab ablk hmab hakind,
    hasz, haal8, fun i hi => ?_⟩
  have hiC : i < count := by omega
  have hspec := (hitemEx i hiC).choose_spec
  have hptrEq : entPtrs i = (hitemEx i hiC).choose := by simp [entPtrs, hiC]
  rw [hptrEq]
  refine ⟨?_, entryRO_of_entryReadable hF_heap (fun lb lo hfl =>
      hF_lbl (.ptr ab 0) count i (.ptr (hitemEx i hiC).choose 0) lb lo hent hcur hiC hspec.1 hfl)
    hspec.2⟩
  intro m' b' hm'
  have hEq : Sem.readVal tags m' b' (Int64.ofInt ((i : Int) * 8)) (.ptr Libpsl.PslSafety.entryT) =
      Sem.readVal tags m ab (Int64.ofInt ((i : Int) * 8)) Contract.entryPtrTy := by
    unfold Sem.readVal
    simp only [Contract.entryPtrTy, CTy.unqual, hm', hmab, Mem.readBytes, bind, Option.bind]
  have hslot' : Sem.readVal tags m ab (Int64.ofInt ((i : Int) * 8)) Contract.entryPtrTy =
      some (.ptr (hitemEx i hiC).choose 0) := by
    have hmulEq : ((i * 8 : Nat) : Int) = (i : Int) * 8 := Int.natCast_mul i 8
    rw [← hmulEq]
    have hEqSlot : Sem.readVal tags m ab (Int64.ofInt ((i * 8 : Nat) : Int)) Contract.entryPtrTy =
        Contract.vectorSlot? tags m (.ptr ab 0) i := by
      unfold Contract.vectorSlot?
      simp only [hszPtr, Int64.toInt_zero, Int.zero_add]
    exact hEqSlot.trans hspec.1
  exact hEq.trans hslot'

/-- Convert `Contract.contextValid` into `QueryCtxOk`. -/
theorem queryCtxOk_of_contextValid {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {view : Libpsl.Contract.ApiView}
    {bBuiltin pb : BlockId} {po : Int64} {F : PMem}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hviewBuilt : ∀ x, view.builtin x ↔ x = bBuiltin)
    (hF_heap : ∀ b blk, m.blocks b = some blk → blk.kind = .heap → F b = some blk)
    (hF_lbl : ∀ v entries count i rule lb lo,
      Contract.field? prog.tags m (.ptr pb po) Contract.ctxTy "suffixes" = some v →
      Contract.field? prog.tags m v Contract.vectorTy "entry" = some entries →
      Contract.natField? prog.tags m v Contract.vectorTy "cur" = some count →
      i < count →
      Contract.vectorSlot? prog.tags m entries i = some rule →
      Contract.field? prog.tags m rule Contract.entryTy "label" = some (.ptr lb lo) →
      ∀ blk, m.blocks lb = some blk → F lb = some blk)
    (hctx : Contract.contextValid prog.tags view m (.ptr pb po)) :
    Libpsl.PslSafety.QueryCtxOk prog.tags bBuiltin pb po F := by
  rcases hctx with ⟨b', hptr, hbi⟩ | hloaded
  · cases hptr
    exact ⟨rfl, .inl ((hviewBuilt pb).mp hbi)⟩
  · obtain ⟨⟨cb', cblk, hptr, hmcb, hckind, hcin, hcal⟩,
      cb2, hptr2, dafsa, suffixes, hfd, hfs, ⟨ns, hfns⟩, ⟨ne, hfne⟩, ⟨nw, hfnw⟩, hkind⟩ := hloaded
    cases hptr; cases hptr2
    have hpt := VCGen.Call.initProg_progOfTUs init
    have hlay : HasLayout prog.tags (.structTy "psl_ctx_st") Libpsl.PslSafety.ctxL :=
      (lsLinked_allFiles init).ctx_layout
    have hszCtx : HasSize (progOfTUs Libpsl.allFiles).tags Contract.ctxTy Libpsl.PslSafety.ctxL :=
      hasSize_of_tags 4 (by rfl) (by rfl) rfl rfl
    have hszC : sizeofTy prog.tags Contract.ctxTy = 40 := by rw [hpt.1]; exact hszCtx.size
    have halC : alignofTy prog.tags Contract.ctxTy = 8 := by rw [hpt.1]; exact hszCtx.align
    have hszBlk : 40 ≤ cblk.size := by
      have hb := (inBounds_iff.mp hcin).2; rw [hszC] at hb; simp at hb; omega
    have halBlk : cblk.baseAddr.toNat % 8 = 0 := by
      have ha := (isAligned_iff.mp hcal).2.2; rw [halC] at ha; simpa using ha
    have hfl_suf : fieldLayout? prog.tags Contract.ctxTy "suffixes" =
        some (0, .ptr Libpsl.PslSafety.vectorT) := by
      simpa [fieldLayout?, Contract.ctxTy, CTy.unqual] using hlay.field "suffixes" 0 _ rfl
    have hfl_daf : fieldLayout? prog.tags Contract.ctxTy "dafsa" =
        some (8, .ptr (.int .u8)) := by
      simpa [fieldLayout?, Contract.ctxTy, CTy.unqual] using hlay.field "dafsa" 8 _ rfl
    have hfl_dsz : fieldLayout? prog.tags Contract.ctxTy "dafsa_size" =
        some (16, Libpsl.PslSafety.sizeT) := by
      simpa [fieldLayout?, Contract.ctxTy, CTy.unqual] using hlay.field "dafsa_size" 16 _ rfl
    have hfl_ns : fieldLayout? prog.tags Contract.ctxTy "nsuffixes" = some (24, .int .i32) := by
      simpa [fieldLayout?, Contract.ctxTy, CTy.unqual] using hlay.field "nsuffixes" 24 _ rfl
    have hfl_ne : fieldLayout? prog.tags Contract.ctxTy "nexceptions" = some (28, .int .i32) := by
      simpa [fieldLayout?, Contract.ctxTy, CTy.unqual] using hlay.field "nexceptions" 28 _ rfl
    have hfl_nw : fieldLayout? prog.tags Contract.ctxTy "nwildcards" = some (32, .int .i32) := by
      simpa [fieldLayout?, Contract.ctxTy, CTy.unqual] using hlay.field "nwildcards" 32 _ rfl
    have hrd_daf := field?_unfold hfl_daf hfd
    have hrd_suf := field?_unfold hfl_suf hfs
    obtain ⟨xns, hrd_ns, _, _⟩ := natField?_i32 hfl_ns hfns
    obtain ⟨xne, hrd_ne, _, _⟩ := natField?_i32 hfl_ne hfne
    obtain ⟨xnw, hrd_nw, _, _⟩ := natField?_i32 hfl_nw hfnw
    rcases hkind with ⟨rfl, hsufCase, _, _⟩ | ⟨rfl, _, dszN, hfdsz, ⟨db, dblk, rfl, _, hmdb, hdkind⟩, hdread⟩
    · -- Non-DAFSA (`dafsa == NULL`): either empty (`suffixes == NULL`) or vector
      let vals : String → Option Val := fun f =>
        if f = "suffixes" then some suffixes
        else if f = "dafsa" then some .null
        else if f = "nsuffixes" then some (.int .i32 xns)
        else if f = "nexceptions" then some (.int .i32 xne)
        else if f = "nwildcards" then some (.int .i32 xnw)
        else none
      have hobj : FObj prog.tags F pb Libpsl.PslSafety.ctxL vals := by
        refine ⟨cblk, hF_heap pb cblk hmcb hckind, hszBlk, halBlk, rfl, ?_⟩
        intro o f ty x hcell hx m' hm'
        have heq := readVal_eq_of_block_eq (tags := prog.tags) (off := Int64.ofInt (o : Int)) (ty := ty)
          (hm'.trans hmcb.symm)
        rw [heq]
        simp only [SLayout.cellAt, Libpsl.PslSafety.ctxL, cellAtList] at hcell
        split at hcell
        · subst o; cases hcell; simp only [vals, ↓reduceIte, Option.some.injEq] at hx; subst x; exact hrd_suf
        · split at hcell
          · subst o; cases hcell; simp only [vals, show "dafsa" ≠ "suffixes" by decide, ↓reduceIte, Option.some.injEq] at hx; subst x; exact hrd_daf
          · split at hcell
            · subst o; cases hcell; simp [vals] at hx
            · split at hcell
              · subst o; cases hcell; simp only [vals, show "nsuffixes" ≠ "suffixes" by decide, show "nsuffixes" ≠ "dafsa" by decide, ↓reduceIte, Option.some.injEq] at hx; subst x; exact hrd_ns
              · split at hcell
                · subst o; cases hcell; simp only [vals, show "nexceptions" ≠ "suffixes" by decide, show "nexceptions" ≠ "dafsa" by decide, show "nexceptions" ≠ "nsuffixes" by decide, ↓reduceIte, Option.some.injEq] at hx; subst x; exact hrd_ne
                · split at hcell
                  · subst o; cases hcell; simp only [vals, show "nwildcards" ≠ "suffixes" by decide, show "nwildcards" ≠ "dafsa" by decide, show "nwildcards" ≠ "nsuffixes" by decide, show "nwildcards" ≠ "nexceptions" by decide, ↓reduceIte, Option.some.injEq] at hx; subst x; exact hrd_nw
                  · cases hcell
      refine ⟨rfl, .inr ⟨vals, hobj, ⟨xns, by simp [vals]⟩, ⟨xne, by simp [vals]⟩,
        ⟨xnw, by simp [vals]⟩, ?_⟩⟩
      rcases hsufCase with rfl | ⟨hvecR, _⟩
      · exact .inr (.inl ⟨by simp [vals], by simp [vals]⟩)
      · have ⟨⟨vb, _, hveq, _, _, _, _⟩, _⟩ := hvecR
        subst hveq
        refine .inr (.inr ⟨by simp [vals], vb, by simp [vals],
          vectorRO_of_vectorReadable hF_heap (fun entries count i rule lb lo =>
            hF_lbl (.ptr vb 0) entries count i rule lb lo hfs)
            hvecR⟩)
    · -- Loaded DAFSA (`dafsa = .ptr db 0`, `suffixes = .null`)
      obtain ⟨dszV, hrd_dsz, hdszEq⟩ := natField?_sizeT hfl_dsz hfdsz
      let vals : String → Option Val := fun f =>
        if f = "suffixes" then some .null
        else if f = "dafsa" then some (.ptr db 0)
        else if f = "dafsa_size" then some (.int .u64 dszV)
        else if f = "nsuffixes" then some (.int .i32 xns)
        else if f = "nexceptions" then some (.int .i32 xne)
        else if f = "nwildcards" then some (.int .i32 xnw)
        else none
      have hobj : FObj prog.tags F pb Libpsl.PslSafety.ctxL vals := by
        refine ⟨cblk, hF_heap pb cblk hmcb hckind, hszBlk, halBlk, rfl, ?_⟩
        intro o f ty x hcell hx m' hm'
        have heq := readVal_eq_of_block_eq (tags := prog.tags) (off := Int64.ofInt (o : Int)) (ty := ty)
          (hm'.trans hmcb.symm)
        rw [heq]
        simp only [SLayout.cellAt, Libpsl.PslSafety.ctxL, cellAtList] at hcell
        split at hcell
        · subst o; cases hcell; simp only [vals, ↓reduceIte, Option.some.injEq] at hx; subst x; exact hrd_suf
        · split at hcell
          · subst o; cases hcell; simp only [vals, show "dafsa" ≠ "suffixes" by decide, ↓reduceIte, Option.some.injEq] at hx; subst x; exact hrd_daf
          · split at hcell
            · subst o; cases hcell; simp only [vals, show "dafsa_size" ≠ "suffixes" by decide, show "dafsa_size" ≠ "dafsa" by decide, ↓reduceIte, Option.some.injEq] at hx; subst x; exact hrd_dsz
            · split at hcell
              · subst o; cases hcell; simp only [vals, show "nsuffixes" ≠ "suffixes" by decide, show "nsuffixes" ≠ "dafsa" by decide, show "nsuffixes" ≠ "dafsa_size" by decide, ↓reduceIte, Option.some.injEq] at hx; subst x; exact hrd_ns
              · split at hcell
                · subst o; cases hcell; simp only [vals, show "nexceptions" ≠ "suffixes" by decide, show "nexceptions" ≠ "dafsa" by decide, show "nexceptions" ≠ "dafsa_size" by decide, show "nexceptions" ≠ "nsuffixes" by decide, ↓reduceIte, Option.some.injEq] at hx; subst x; exact hrd_ne
                · split at hcell
                  · subst o; cases hcell; simp only [vals, show "nwildcards" ≠ "suffixes" by decide, show "nwildcards" ≠ "dafsa" by decide, show "nwildcards" ≠ "dafsa_size" by decide, show "nwildcards" ≠ "nsuffixes" by decide, show "nwildcards" ≠ "nexceptions" by decide, ↓reduceIte, Option.some.injEq] at hx; subst x; exact hrd_nw
                  · cases hcell
      have hdFarr : FArr prog.tags F db (.int .u8) dszV.toNat :=
        farr_u8_of_readable (fun blk hblk => by
          rw [hmdb] at hblk; cases hblk; exact hF_heap db dblk hmdb hdkind)
          (hdszEq ▸ hdread)
      exact ⟨rfl, .inr ⟨vals, hobj, ⟨xns, by simp [vals]⟩, ⟨xne, by simp [vals]⟩,
        ⟨xnw, by simp [vals]⟩, .inl ⟨db, dszV, by simp [vals], by simp [vals], hdFarr⟩⟩⟩

/-- A C string's entire byte interval, including its terminator, lies in its pointer's origin. -/
theorem pslCStr_of_cString_origin {tags : TypeEnv} {m : Mem} {F : PMem} {b : BlockId} {off : Int64}
    {origin : Option PtrOrigin} (hF : ∀ blk, m.blocks b = some blk → F b = some blk)
    (hcs : C99.Spec.CString m (.ptr b off origin)) :
    ∃ n, Libpsl.PslSafety.PslCStr tags F b (.int .i8) off.toInt n ∧
      PtrOrigin.covers origin off.toInt (n + 1) = true := by
  obtain ⟨_, _, n, _, hptr, hlen, hbound⟩ := hcs
  cases hptr
  have ⟨blk, hb⟩ : ∃ blk, m.blocks b = some blk := by
    unfold Mem.strlenAt at hlen
    cases hmb : m.blocks b with
    | none => rw [hmb] at hlen; cases hlen
    | some blk => exact ⟨blk, rfl⟩
  obtain ⟨h0, hsb⟩ := strBlk_of_strlenAt hb hlen
  exact ⟨n, ⟨h0, blk, hF blk hb, hsb⟩, hbound⟩

theorem pslCStr_of_cString {tags : TypeEnv} {m : Mem} {F : PMem} {b : BlockId} {off : Int64}
    {origin : Option PtrOrigin} (hF : ∀ blk, m.blocks b = some blk → F b = some blk)
    (hcs : C99.Spec.CString m (.ptr b off origin)) :
    ∃ n, Libpsl.PslSafety.PslCStr tags F b (.int .i8) off.toInt n := by
  obtain ⟨n, hstr, _⟩ := pslCStr_of_cString_origin (tags := tags) hF hcs
  exact ⟨n, hstr⟩

/-- Any suffix pointer returned by `psl_unregistrable_domain` / `psl_registrable_domain`
is either `NULL` or a valid `CString` in BOTH pre-state `m` and post-state `m'`. -/
private theorem cString_of_domain_ret {tags : TypeEnv} {m m' : Mem} {h' F : PMem}
    {b : BlockId} {o : Int} {n : Nat} {rv : Val} {origin : Option PtrOrigin}
    (hH0 : Holds m PMem.empty F) (hH' : Holds m' h' F)
    (hstr : Libpsl.PslSafety.PslCStr tags F b (.int .i8) o n)
    (hrv : rv = .null ∨ ∃ j : Nat, rv = .ptr b (Int64.ofInt (o + j)) origin ∧ j ≤ n)
    (hbound : PtrOrigin.covers origin o (n + 1) = true := by rfl) :
    (rv = .null ∨ C99.Spec.CString m rv) ∧ (rv = .null ∨ C99.Spec.CString m' rv) := by
  rcases hrv with rfl | ⟨j, rfl, hj⟩
  · exact ⟨.inl rfl, .inl rfl⟩
  · have htail : FStr F b (o + j) (n - j) := hstr.fstr.tail (by omega) (by omega)
    have htailBound := C99.Proof.covers_subrange hbound (k := j) (count := n - j + 1) (by omega)
    exact ⟨.inr (cString_of_fstr hH0 htail origin htailBound), .inr (cString_of_fstr hH' htail origin htailBound)⟩

/-! ## 5. Adequacy Theorems for All 5 Public Query APIs -/

private theorem extOk_os_globalAt {eBlk : BlockId} {fn : String} {args : List Val}
    {m1 m2 : Mem} {o1 o2 : OSState} {rv : Val}
    (h : Libc.ExtOk fn args m1 o1 rv m2 o2)
    (hfn : fn = "strlen" ∨ fn = "memcpy" ∨ fn = "memchr" ∨ fn = "free" ∨ fn = "malloc") :
    o2.errnoBlk = o1.errnoBlk ∧ (GlobalAt eBlk m1 → GlobalAt eBlk m2) := by
  cases h with
  | malloc_null => exact ⟨rfl, id⟩
  | malloc_ok _ _ _ _ _ _ _ _ ha =>
    refine ⟨rfl, fun hg => ?_⟩
    have hm2 : m2 = (m1.alloc _ _ _ _ _ _ _ _ _).2 := (congrArg Prod.snd ha).symm
    rw [hm2]; exact alloc_preserves_globalAt hg
  | free_null => exact ⟨rfl, id⟩
  | free_ok _ _ _ _ hf =>
    exact ⟨rfl, fun ⟨blk, hb, hk⟩ => ⟨blk, free_preserves_global hb hk hf, hk⟩⟩
  | memcpy_ok _ _ _ _ _ _ _ _ _ _ _ hwr =>
    exact ⟨rfl, fun hg => writeBytes_preserves_globalAt hg hwr⟩
  | strlen_ok => exact ⟨rfl, id⟩
  | memchr_ok => exact ⟨rfl, id⟩
  | lseek_ok _ hls =>
    exfalso; rcases hfn with rfl | rfl | rfl | rfl | rfl <;> simp at hls
  | printf_zero _ hpr =>
    exfalso; rcases hfn with rfl | rfl | rfl | rfl | rfl <;> simp at hpr
  | printf_ok _ hpr =>
    exfalso; rcases hfn with rfl | rfl | rfl | rfl | rfl <;> simp at hpr
  | _ => exfalso; rcases hfn with h1 | h1 | h1 | h1 | h1 <;> simp at h1

private theorem stringStep_os_globalAt {eBlk : BlockId} {fn : String} {args : List Val}
    {m1 m2 : Mem} {o1 o2 : OSState} {rv : Val}
    (h : Strings.StringStep fn args m1 o1 rv m2 o2) :
    o2 = o1 ∧ (GlobalAt eBlk m1 → GlobalAt eBlk m2) := by
  cases h with
  | atoi_range _ _ _ _ _ _ _ _ herr _ =>
    exact ⟨rfl, fun hg => by unfold Libc.writeErrno at herr; exact writeBytes_preserves_globalAt hg herr⟩
  | _ => exact ⟨rfl, id⟩

theorem runtime_queryExt_inv {prog : Prog} {ext : ExtHandler}
    {isOpen : Libpsl.External.Stdio.OpenStream} {eBlk : BlockId}
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen) :
    ∀ sym ∈ queryExtSyms, ∀ args m1 o1 rv m2 o2,
      ext sym args m1 o1 (.ok rv m2 o2) →
      o2.errnoBlk = o1.errnoBlk ∧ (GlobalAt eBlk m1 → GlobalAt eBlk m2) := by
  intro sym hmem args m1 o1 rv m2 o2 hok
  simp only [queryExtSyms, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact extOk_os_globalAt ((hRT.coreLibc.strlen args m1 o1 (.ok rv m2 o2)).mp hok) (.inl rfl)
  · have h := stringStep_os_globalAt (eBlk := eBlk) (by
      simpa [Strings.StringOutcome] using (hRT.strings.strchr args m1 o1 (.ok rv m2 o2)).mp hok)
    exact ⟨congrArg OSState.errnoBlk h.1, h.2⟩
  · exact extOk_os_globalAt ((hRT.coreLibc.memcpy args m1 o1 (.ok rv m2 o2)).mp hok) (.inr (.inl rfl))
  · exact extOk_os_globalAt ((hRT.coreLibc.memchr args m1 o1 (.ok rv m2 o2)).mp hok) (.inr (.inr (.inl rfl)))
  · exact extOk_os_globalAt ((hRT.coreLibc.free args m1 o1 (.ok rv m2 o2)).mp hok) (.inr (.inr (.inr (.inl rfl))))
  · obtain ⟨rfl, hcase⟩ := (hRT.coreLibc.malloc args m1 o1 (.ok rv m2 o2)).mp hok
    refine ⟨rfl, fun hg => ?_⟩
    rcases hcase with ⟨_, rfl | ⟨hwr, _⟩⟩ | ⟨_, _, _, hlib⟩
    · exact hg
    · unfold Libc.writeErrno at hwr; exact writeBytes_preserves_globalAt hg hwr
    · exact (extOk_os_globalAt hlib (.inr (.inr (.inr (.inr rfl))))).2 hg
  · have h : Strings.StrcpyStep args m1 o1 rv m2 o2 := by
      simpa [Strings.StringOutcome] using (hRT.strings.strcpy args m1 o1 (.ok rv m2 o2)).mp hok
    cases h with
    | copy _ _ _ _ _ _ _ _ _ _ _ hwr _ => exact ⟨rfl, fun hg => writeBytes_preserves_globalAt hg hwr⟩
  · have h := stringStep_os_globalAt (eBlk := eBlk) (by
      simpa [Strings.StringOutcome] using (hRT.strings.strcmp args m1 o1 (.ok rv m2 o2)).mp hok)
    exact ⟨congrArg OSState.errnoBlk h.1, h.2⟩
  · have h := stringStep_os_globalAt (eBlk := eBlk) (by
      simpa [Strings.StringOutcome] using (hRT.strings.strncmp args m1 o1 (.ok rv m2 o2)).mp hok)
    exact ⟨congrArg OSState.errnoBlk h.1, h.2⟩

private theorem pure_queryExt_os_eq {ext : ExtHandler} (hP : PureQueryExt ext) :
    ∀ sym ∈ queryExtSyms, ∀ args m1 o1 rv m2 o2,
      ext sym args m1 o1 (.ok rv m2 o2) → o2 = o1 := by
  intro sym hmem args m1 o1 rv m2 o2 hok
  have hext_os : ∀ {fn args m1 o1 rv m2 o2}, Libc.ExtOk fn args m1 o1 rv m2 o2 →
      (fn = "strlen" ∨ fn = "memcpy" ∨ fn = "memchr" ∨ fn = "free" ∨ fn = "malloc") →
      o2 = o1 := by
    intro fn args m1 o1 rv m2 o2 h hf
    cases h <;> first | rfl | (rcases hf with h1 | h1 | h1 | h1 | h1 <;> simp at h1)
  simp only [queryExtSyms, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hext_os ((hP.strlen args m1 o1 (.ok rv m2 o2)).mp hok) (.inl rfl)
  · exact (stringStep_os_globalAt (eBlk := 0) (by
      simpa [Strings.StringOutcome] using (hP.strings.strchr args m1 o1 (.ok rv m2 o2)).mp hok)).1
  · exact hext_os ((hP.memcpy args m1 o1 (.ok rv m2 o2)).mp hok) (.inr (.inl rfl))
  · exact hext_os ((hP.memchr args m1 o1 (.ok rv m2 o2)).mp hok) (.inr (.inr (.inl rfl)))
  · exact hext_os ((hP.free args m1 o1 (.ok rv m2 o2)).mp hok) (.inr (.inr (.inr (.inl rfl))))
  · exact hext_os ((hP.malloc args m1 o1 (.ok rv m2 o2)).mp hok) (.inr (.inr (.inr (.inr rfl))))
  · have h : Strings.StrcpyStep args m1 o1 rv m2 o2 := by
      simpa [Strings.StringOutcome] using (hP.strings.strcpy args m1 o1 (.ok rv m2 o2)).mp hok
    cases h; rfl
  · exact (stringStep_os_globalAt (eBlk := 0) (by
      simpa [Strings.StringOutcome] using (hP.strings.strcmp args m1 o1 (.ok rv m2 o2)).mp hok)).1
  · exact (stringStep_os_globalAt (eBlk := 0) (by
      simpa [Strings.StringOutcome] using (hP.strings.strncmp args m1 o1 (.ok rv m2 o2)).mp hok)).1

/-- Generic adequacy wrapper for a read-only query API under `RuntimeContracts`. -/
theorem query_runtime_adequacy {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {isOpen : Libpsl.External.Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {fnName : String} {S : FnSpec}
    {args : List Val} {s0 : RunState} {bBuiltin : BlockId} {G : PMem}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hGlL : Libpsl.LookupSafety.Globals prog G)
    (hGlLS : Libpsl.PslSafety.LSGlobals prog G bBuiltin)
    (hGlP : Libpsl.PslSafety.Globals prog G (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin))
    (hG_ok : ∀ b blk, G b = some blk → m.blocks b = some blk ∧ b ≠ view.errnoBlock)
    (hf : Libpsl.PslSafety.Γ (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
      (some view.errnoBlock) prog.tags fnName = some S)
    (hproto : prog.fnProtos fnName = some (S.retTy, S.paramTys, S.variadic))
    (hnonva : S.variadic = false)
    (hparamKind : ∀ ty ∈ S.paramTys, match ty.unqual with
      | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ _ | .vaList | .void => True
      | _ => False)
    (herrno : os.errnoBlk = view.errnoBlock)
    (hgl_e : GlobalAt view.errnoBlock m)
    (htyped : ArgsWellTyped S.paramTys args)
    (hcs : callState prog gEnv m os fnName args = some s0)
    (g : S.ghost)
    (hSpre : S.pre g args PMem.empty)
    (hSro : S.ro g args (frameOutside m (Contract.freshErrno view m)))
    (hret : ∀ rv h' m', S.post g args rv h' →
      S.retTy.isVoid = true ∨ ∃ cv, castVal m' S.retTy rv = some cv) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os'.errnoBlk = view.errnoBlock ∧
      RetPost S g args (frameOutside m (Contract.freshErrno view m)) ret m' ∧
      (∀ b, (m.blocks b).isSome → b ≠ view.errnoBlock → m'.blocks b = m.blocks b) ∧
      FramePreserved m m' (Contract.freshErrno view m) := by
  obtain ⟨defs, hundef⟩ := initProg_fin_fns init
  let reserved := defs ++ queryExtSyms
  have hundefR : ∀ obs, obs ∉ reserved → prog.fns obs = none :=
    fun obs hnr => hundef obs (fun hm => hnr (List.mem_append_left _ hm))
  have hΓR : ∀ obs Q, obs ∉ reserved → ∀ n,
      TableValid prog strictPointerConfig
        (withObserver (restrictExtErrnoGlobal ext queryExtSyms view.errnoBlock) obs Q) G
        (Libpsl.PslSafety.Γ (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
          (some view.errnoBlock) prog.tags) n :=
    fun obs Q hnr => psl_all47_runtime_tableValid init hRT
      (fun hm => hnr (List.mem_append_right _ hm)) hGlL hGlLS hGlP
  have hco : coerceCallArgs m S.paramTys S.variadic (args.map (·, .void)) = some args := by
    rw [hnonva]; exact coerceCallArgs_of_valHasCTy m htyped.1 hparamKind htyped.2
  let allowed := Contract.freshErrno view m
  let F := frameOutside m allowed
  have hH : Holds m PMem.empty F := holds_frameOutside (fun _ _ hb => by cases hb)
  have hGSub : PMem.Sub G F := sub_frameOutside (fun b blk hb => by
    obtain ⟨hmb, hne⟩ := hG_ok b blk hb
    exact ⟨hmb, by simp [allowed, Contract.freshErrno, hmb, hne]⟩)
  have hd := stepDet_of_callState (cfg := strictPointerConfig) hproto hcs
  obtain ⟨hsafe_r, hres_r⟩ := tableValid_adequacy
    (cfg := strictPointerConfig)
    (ext := restrictExtErrnoGlobal ext queryExtSyms view.errnoBlock)
    (G := G)
    (Γ := Libpsl.PslSafety.Γ (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
      (some view.errnoBlock) prog.tags)
    (f := fnName) (S := S)
    reserved hundefR hΓR hf hd rfl hco hSpre hSro hH hGSub hret
  have hinit_s0 : (∀ o, stateOS? s0 = some o → o.errnoBlk = view.errnoBlock) ∧
      (∀ m1, stateMem? s0 = some m1 → GlobalAt view.errnoBlock m1) := by
    unfold callState at hcs
    rw [hproto] at hcs
    simp only [bind, Option.bind, pure, Pure.pure] at hcs
    cases hrev : args.reverse <;> rw [hrev] at hcs <;>
    · simp only [Option.some.injEq] at hcs; subst s0
      exact ⟨fun _ h => by cases h; exact herrno, fun _ h => by cases h; exact hgl_e⟩
  have hExtInv := runtime_queryExt_inv (eBlk := view.errnoBlock) hRT
  refine ⟨fun s' hstar => hsafe_r s'
      (star_restrictExtErrnoGlobal_of_safe hExtInv hsafe_r hinit_s0.1 hinit_s0.2 hstar).1,
    fun ret m' os' hstar => ?_⟩
  obtain ⟨hstar_r, hos', _⟩ :=
    star_restrictExtErrnoGlobal_of_safe hExtInv hsafe_r hinit_s0.1 hinit_s0.2 hstar
  have hretPost := hres_r ret m' os' hstar_r
  have hpreex : ∀ b, (m.blocks b).isSome → b ≠ view.errnoBlock → m'.blocks b = m.blocks b := by
    intro b hsome hne
    obtain ⟨_, h', _, hH', _⟩ := hretPost
    exact holds_frameOutside_preexisting hH' b hsome (by
      obtain ⟨blk, hmb⟩ := Option.isSome_iff_exists.mp hsome
      simp [Contract.freshErrno, hmb, hne])
  refine ⟨hos' os' rfl, hretPost, hpreex, ?_, ?_⟩
  · intro b hsome hnot
    exact hpreex b hsome (fun heq => hnot (.inr heq))
  · intro b _ hnone _ hnot
    exact absurd (.inl (by simp [hnone])) hnot

/-- Generic adequacy wrapper for a read-only query API under `PureQueryExt` (`eBlk? = none`). -/
private theorem query_pure_adequacy {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {fnName : String} {S : FnSpec}
    {args : List Val} {s0 : RunState} {bBuiltin : BlockId} {G : PMem}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hP : PureQueryExt ext)
    (hGlL : Libpsl.LookupSafety.Globals prog G)
    (hGlLS : Libpsl.PslSafety.LSGlobals prog G bBuiltin)
    (hGlP : Libpsl.PslSafety.Globals prog G (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin))
    (hG_ok : ∀ b blk, G b = some blk → m.blocks b = some blk)
    (hf : Libpsl.PslSafety.Γ (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
      none prog.tags fnName = some S)
    (hproto : prog.fnProtos fnName = some (S.retTy, S.paramTys, S.variadic))
    (hnonva : S.variadic = false)
    (hparamKind : ∀ ty ∈ S.paramTys, match ty.unqual with
      | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ _ | .vaList | .void => True
      | _ => False)
    (htyped : ArgsWellTyped S.paramTys args)
    (hcs : callState prog gEnv m os fnName args = some s0)
    (g : S.ghost)
    (hSpre : S.pre g args PMem.empty)
    (hSro : S.ro g args (frameOutside m (fun b => (m.blocks b).isNone)))
    (hret : ∀ rv h' m', S.post g args rv h' →
      S.retTy.isVoid = true ∨ ∃ cv, castVal m' S.retTy rv = some cv) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os' = os ∧
      RetPost S g args (frameOutside m (fun b => (m.blocks b).isNone)) ret m' ∧
      (∀ b, (m.blocks b).isSome → m'.blocks b = m.blocks b) ∧
      FramePreserved m m' (fun b => (m.blocks b).isNone) := by
  obtain ⟨defs, hundef⟩ := initProg_fin_fns init
  let reserved := defs ++ queryExtSyms
  have hundefR : ∀ obs, obs ∉ reserved → prog.fns obs = none :=
    fun obs hnr => hundef obs (fun hm => hnr (List.mem_append_left _ hm))
  have hΓR : ∀ obs Q, obs ∉ reserved → ∀ n,
      TableValid prog strictPointerConfig
        (withObserver (restrictExt ext queryExtSyms) obs Q) G
        (Libpsl.PslSafety.Γ (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
          none prog.tags) n :=
    fun obs Q hnr => psl_all47_pure_tableValid init hP
      (fun hm => hnr (List.mem_append_right _ hm)) hGlL hGlLS hGlP
  have hco : coerceCallArgs m S.paramTys S.variadic (args.map (·, .void)) = some args := by
    rw [hnonva]; exact coerceCallArgs_of_valHasCTy m htyped.1 hparamKind htyped.2
  let allowed : BlockSet := fun b => (m.blocks b).isNone
  let F := frameOutside m allowed
  have hH : Holds m PMem.empty F := holds_frameOutside (fun _ _ hb => by cases hb)
  have hGSub : PMem.Sub G F := sub_frameOutside (fun b blk hb => by
    have hmb := hG_ok b blk hb
    exact ⟨hmb, by simp [allowed, hmb]⟩)
  have hd := stepDet_of_callState (cfg := strictPointerConfig) hproto hcs
  obtain ⟨hsafe_r, hres_r⟩ := tableValid_adequacy
    (cfg := strictPointerConfig) (ext := restrictExt ext queryExtSyms) (G := G)
    (Γ := Libpsl.PslSafety.Γ (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) none prog.tags)
    (f := fnName) (S := S)
    reserved hundefR hΓR hf hd rfl hco hSpre hSro hH hGSub hret
  have hOS_r : ∀ sym args' m1 o1 rv m2 o2,
      restrictExt ext queryExtSyms sym args' m1 o1 (.ok rv m2 o2) → o2 = o1 := by
    intro sym args' m1 o1 rv m2 o2 hok
    by_cases hm : sym ∈ queryExtSyms
    · rw [restrictExt_mem _ _ hm] at hok
      exact pure_queryExt_os_eq hP sym hm args' m1 o1 rv m2 o2 hok
    · simp [restrictExt, hm] at hok
  refine ⟨safe_of_safe_restrict hsafe_r, fun ret m' os' hstar => ?_⟩
  have hstar_r := star_restrict_of_safe hsafe_r hstar
  have hretPost := hres_r ret m' os' hstar_r
  have hosEq : os' = os := by
    have hos0 : ∀ s1, callState prog gEnv m os fnName args = some s1 →
        ∀ ret' m1 os1, Star (Step prog strictPointerConfig (restrictExt ext queryExtSyms))
          s1 (.returned ret' m1 os1) → os1 = os := by
      intro s1 hcs1 ret' m1 os1 hst
      unfold callState at hcs1
      rw [hproto] at hcs1
      simp only [bind, Option.bind, pure, Pure.pure] at hcs1
      cases hrev : args.reverse <;> rw [hrev] at hcs1 <;>
      · simp only [Option.some.injEq] at hcs1; subst s1
        exact (star_os_inv (R := fun o1 o2 => o2 = o1) (fun _ => rfl)
          (fun _ _ _ h1 h2 => h2.trans h1) hOS_r rfl hst)
    exact hos0 s0 hcs ret m' os' hstar_r
  have hpreex : ∀ b, (m.blocks b).isSome → m'.blocks b = m.blocks b := by
    intro b hsome
    obtain ⟨_, h', _, hH', _⟩ := hretPost
    exact holds_frameOutside_preexisting hH' b hsome (by
      obtain ⟨blk, hmb⟩ := Option.isSome_iff_exists.mp hsome
      simp [hmb])
  refine ⟨hosEq, hretPost, hpreex, fun b hsome _ => hpreex b hsome,
    fun b _ hnone _ hnot => absurd (by simp [hnone]) hnot⟩

private theorem frameOutside_freshErrno_heap {m : Mem} {view : Libpsl.Contract.ApiView}
    (hgl : GlobalAt view.errnoBlock m) :
    ∀ b blk, m.blocks b = some blk → blk.kind = .heap →
      frameOutside m (Contract.freshErrno view m) b = some blk := by
  intro b blk hb hk
  have hne : b ≠ view.errnoBlock := by
    intro heq; subst heq; obtain ⟨eblk, he, hek⟩ := hgl
    rw [hb] at he; cases he; rw [hk] at hek; cases hek
  rw [frameOutside_of_not_allowed (by simp [Contract.freshErrno, hb, hne]), hb]

theorem frameOutside_freshErrno_noGlobal {m : Mem} {view : Libpsl.Contract.ApiView} :
    Libpsl.PslSafety.NoGlobalAt (some view.errnoBlock) (frameOutside m (Contract.freshErrno view m)) := by
  intro blk hF
  rw [frameOutside_of_allowed (by simp [Contract.freshErrno])] at hF
  cases hF

theorem valHasCTy_ptr_cases {ty : CTy} {v : Val} (h : ValHasCTy (.ptr ty) v) :
    v = .null ∨ ∃ b o, v = .ptr b o := by
  cases v <;> simp [ValHasCTy, CTy.unqual] at h
  · exact .inr ⟨_, _, rfl⟩
  · exact .inl rfl

theorem valHasCTy_i32_cases {v : Val} (h : ValHasCTy (.int .i32) v) :
    ∃ x : BitVec 32, v = .int .i32 x := by
  cases v <;> simp [ValHasCTy, CTy.unqual] at h
  rcases h with ⟨rfl, _⟩; exact ⟨_, rfl⟩

theorem castVal_ptr_self {m : Mem} {ty : CTy} {v : Val}
    (hv : v = .null ∨ ∃ b o, v = .ptr b o) : castVal m (.ptr ty) v = some v := by
  rcases hv with rfl | ⟨b, o, rfl⟩ <;> simp [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]

/-! ### 5.1 `psl_is_public_suffix` -/

/-- Full operational adequacy of `psl_is_public_suffix` under `RuntimeContracts` across all
4 context kinds (builtin, DAFSA, empty, vector `cur ≤ 2^30`) and all domains (ASCII & non-ASCII). -/
theorem psl_is_public_suffix_runtime_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {isOpen : Libpsl.External.Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {args : List Val} {s0 : RunState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (hgl_e : GlobalAt view.errnoBlock m)
    (herrno : os.errnoBlk = view.errnoBlock)
    (hpre : psl_is_public_suffix_contract.pre prog.tags (fun _ => False) view m args)
    (htyped : ArgsWellTyped psl_is_public_suffix_contract.paramTys args)
    (hcs : callState prog gEnv m os "psl_is_public_suffix" args = some s0)
    (hlbls : ∀ p, args[0]? = some p → EntryLabelsDisjoint prog.tags m p view.errnoBlock)
    (hdomNe : ∀ b o, args[1]? = some (.ptr b o) → b ≠ view.errnoBlock) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os'.errnoBlk = view.errnoBlock ∧
      psl_is_public_suffix_contract.post prog.tags (fun _ => False) view m args ret m' view ∧
      (∀ b, (m.blocks b).isSome → b ≠ view.errnoBlock → m'.blocks b = m.blocks b) ∧
      FramePreserved m m' (Contract.freshErrno view m) := by
  obtain ⟨bBuiltin, G, hviewBuilt, hG_ok, hGlL, hGlLS, hGlP⟩ :=
    init_all_query_globals init hview hkept
  have hpt := VCGen.Call.initProg_progOfTUs init
  have hlen := htyped.1
  rcases args with _ | ⟨pv, _ | ⟨dv, _ | _⟩⟩ <;>
    try (simp [psl_is_public_suffix_contract, pslTU_fn_psl_is_public_suffix] at hlen)
  have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp [psl_is_public_suffix_contract, pslTU_fn_psl_is_public_suffix]))
  have hdv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.strP dv (by simp [psl_is_public_suffix_contract, pslTU_fn_psl_is_public_suffix]))
  let F := frameOutside m (Contract.freshErrno view m)
  have hpre' : (pv = .null ∨ Contract.contextValid prog.tags view m pv) ∧
      (dv = .null ∨ C99.Spec.CString m dv) := by
    simpa [psl_is_public_suffix_contract] using hpre
  have hGex : ∃ g : Libpsl.PslSafety.PslG,
      (Libpsl.PslSafety.publicSuffixSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
        (some view.errnoBlock) prog.tags).pre g [pv, dv] PMem.empty ∧
      (Libpsl.PslSafety.publicSuffixSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
        (some view.errnoBlock) prog.tags).ro g [pv, dv] F := by
    rcases hpv with rfl | ⟨pb, po, rfl⟩
    · rcases hdv with rfl | ⟨b, o, rfl⟩
      · exact ⟨⟨0, 0, 0, 0, 0⟩, ⟨⟨.null, .null, rfl, .inl rfl, .inl rfl⟩, rfl⟩,
          fun h _ => absurd rfl h⟩
      · exact ⟨⟨0, 0, b, o.toInt, 0⟩,
          ⟨⟨.null, .ptr b o, rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩,
          fun h _ => absurd rfl h⟩
    · rcases hdv with rfl | ⟨b, o, rfl⟩
      · exact ⟨⟨pb, po, 0, 0, 0⟩, ⟨⟨.ptr pb po, .null, rfl, .inr rfl, .inl rfl⟩, rfl⟩,
          fun _ h => absurd rfl h⟩
      · have hctx : Contract.contextValid prog.tags view m (.ptr pb po) :=
          hpre'.1.resolve_left (by simp)
        have hF_dom : ∀ blk, m.blocks b = some blk → F b = some blk := fun blk hb => by
          dsimp only [F]
          rw [frameOutside_of_not_allowed (by simp [Contract.freshErrno, hb, hdomNe b o rfl]), hb]
        obtain ⟨sn, hstr⟩ := pslCStr_of_cString (tags := prog.tags) hF_dom (hpre'.2.resolve_left (by simp))
        have hok := queryCtxOk_of_contextValid init hviewBuilt (frameOutside_freshErrno_heap hgl_e)
          (fun v ent cnt i rule lb lo h1 h2 h3 h4 h5 h6 blk hmb => by
            have hne := hlbls (.ptr pb po) rfl v ent cnt i rule (.ptr lb lo) lb lo h1 h2 h3 h4 h5 h6 rfl
            rw [frameOutside_of_not_allowed (by simp [Contract.freshErrno, hmb, hne]), hmb])
          hctx
        exact ⟨⟨pb, po, b, o.toInt, sn⟩,
          ⟨⟨.ptr pb po, .ptr b o, rfl, .inr rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩,
          fun _ _ => ⟨hok, hstr, frameOutside_freshErrno_noGlobal⟩⟩
  obtain ⟨g, hSpre, hSro⟩ := hGex
  obtain ⟨hsafe, hres⟩ := query_runtime_adequacy init hRT hGlL hGlLS hGlP hG_ok
    (S := Libpsl.PslSafety.publicSuffixSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
      (some view.errnoBlock) prog.tags)
    rfl (by rw [hpt.2.2.1]; rfl) rfl
    (by simp [Libpsl.PslSafety.publicSuffixSpec, Libpsl.PslSafety.pslP, Libpsl.PslSafety.strP, CTy.unqual])
    herrno hgl_e htyped hcs g hSpre hSro
    (fun rv _ _ ⟨⟨x, hrv⟩, _⟩ => by subst hrv; exact .inr ⟨_, castVal_int_self (k := .i32) x rfl⟩)
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos', ⟨rv, h', ⟨⟨x, rfl⟩, _⟩, _, hcast⟩, hpreex, hframe⟩ := hres ret m' os' hstar
  have hcast' : castVal m' (.int .i32) (.int .i32 x) = some ret := hcast
  rw [castVal_int_self (k := .i32) x rfl] at hcast'
  cases hcast'
  exact ⟨hos', by simp [psl_is_public_suffix_contract], hpreex, hframe⟩

/-- Full operational adequacy of `psl_is_public_suffix` under `PureQueryExt` (`os' = os`,
every pre-existing block untouched, no `EntryLabelsDisjoint` / `hdomNe` needed). -/
theorem psl_is_public_suffix_pure_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {isOpen : Libpsl.External.Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {args : List Val} {s0 : RunState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hP : PureQueryExt ext)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (hpre : psl_is_public_suffix_contract.pre prog.tags (fun _ => False) view m args)
    (htyped : ArgsWellTyped psl_is_public_suffix_contract.paramTys args)
    (hcs : callState prog gEnv m os "psl_is_public_suffix" args = some s0) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os' = os ∧
      psl_is_public_suffix_contract.post prog.tags (fun _ => False) view m args ret m' view ∧
      (∀ b, (m.blocks b).isSome → m'.blocks b = m.blocks b) ∧
      FramePreserved m m' (fun b => (m.blocks b).isNone) := by
  obtain ⟨bBuiltin, G, hviewBuilt, hG_ok, hGlL, hGlLS, hGlP⟩ :=
    init_all_query_globals init hview hkept
  have hpt := VCGen.Call.initProg_progOfTUs init
  have hlen := htyped.1
  rcases args with _ | ⟨pv, _ | ⟨dv, _ | _⟩⟩ <;>
    try (simp [psl_is_public_suffix_contract, pslTU_fn_psl_is_public_suffix] at hlen)
  have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp [psl_is_public_suffix_contract, pslTU_fn_psl_is_public_suffix]))
  have hdv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.strP dv (by simp [psl_is_public_suffix_contract, pslTU_fn_psl_is_public_suffix]))
  let F := frameOutside m (fun b => (m.blocks b).isNone)
  have hFall : ∀ b blk, m.blocks b = some blk → F b = some blk := fun b blk hb => by
    dsimp only [F]
    rw [frameOutside_of_not_allowed (by simp [hb]), hb]
  have hpre' : (pv = .null ∨ Contract.contextValid prog.tags view m pv) ∧
      (dv = .null ∨ C99.Spec.CString m dv) := by
    simpa [psl_is_public_suffix_contract] using hpre
  have hGex : ∃ g : Libpsl.PslSafety.PslG,
      (Libpsl.PslSafety.publicSuffixSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
        none prog.tags).pre g [pv, dv] PMem.empty ∧
      (Libpsl.PslSafety.publicSuffixSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
        none prog.tags).ro g [pv, dv] F := by
    rcases hpv with rfl | ⟨pb, po, rfl⟩
    · rcases hdv with rfl | ⟨b, o, rfl⟩
      · exact ⟨⟨0, 0, 0, 0, 0⟩, ⟨⟨.null, .null, rfl, .inl rfl, .inl rfl⟩, rfl⟩,
          fun h _ => absurd rfl h⟩
      · exact ⟨⟨0, 0, b, o.toInt, 0⟩,
          ⟨⟨.null, .ptr b o, rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩,
          fun h _ => absurd rfl h⟩
    · rcases hdv with rfl | ⟨b, o, rfl⟩
      · exact ⟨⟨pb, po, 0, 0, 0⟩, ⟨⟨.ptr pb po, .null, rfl, .inr rfl, .inl rfl⟩, rfl⟩,
          fun _ h => absurd rfl h⟩
      · have hctx : Contract.contextValid prog.tags view m (.ptr pb po) :=
          hpre'.1.resolve_left (by simp)
        obtain ⟨sn, hstr⟩ := pslCStr_of_cString (tags := prog.tags) (hFall b) (hpre'.2.resolve_left (by simp))
        have hok := queryCtxOk_of_contextValid init hviewBuilt (fun b blk hb _ => hFall b blk hb)
          (fun _ _ _ _ _ lb _ _ _ _ _ _ _ blk hmb => hFall lb blk hmb)
          hctx
        exact ⟨⟨pb, po, b, o.toInt, sn⟩,
          ⟨⟨.ptr pb po, .ptr b o, rfl, .inr rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩,
          fun _ _ => ⟨hok, hstr, trivial⟩⟩
  obtain ⟨g, hSpre, hSro⟩ := hGex
  obtain ⟨hsafe, hres⟩ := query_pure_adequacy init hP hGlL hGlLS hGlP
    (fun b blk hb => (hG_ok b blk hb).1)
    (S := Libpsl.PslSafety.publicSuffixSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
      none prog.tags)
    rfl (by rw [hpt.2.2.1]; rfl) rfl
    (by simp [Libpsl.PslSafety.publicSuffixSpec, Libpsl.PslSafety.pslP, Libpsl.PslSafety.strP, CTy.unqual])
    htyped hcs g hSpre hSro
    (fun rv _ _ ⟨⟨x, hrv⟩, _⟩ => by subst hrv; exact .inr ⟨_, castVal_int_self (k := .i32) x rfl⟩)
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos', ⟨rv, h', ⟨⟨x, rfl⟩, _⟩, _, hcast⟩, hpreex, hframe⟩ := hres ret m' os' hstar
  have hcast' : castVal m' (.int .i32) (.int .i32 x) = some ret := hcast
  rw [castVal_int_self (k := .i32) x rfl] at hcast'
  cases hcast'
  exact ⟨hos', by simp [psl_is_public_suffix_contract], hpreex, hframe⟩

/-! ### 5.2 `psl_is_public_suffix2` -/

/-- Full operational adequacy of `psl_is_public_suffix2` under `RuntimeContracts`. -/
theorem psl_is_public_suffix2_runtime_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {isOpen : Libpsl.External.Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {args : List Val} {s0 : RunState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (hgl_e : GlobalAt view.errnoBlock m)
    (herrno : os.errnoBlk = view.errnoBlock)
    (hpre : psl_is_public_suffix2_contract.pre prog.tags (fun _ => False) view m args)
    (htyped : ArgsWellTyped psl_is_public_suffix2_contract.paramTys args)
    (hcs : callState prog gEnv m os "psl_is_public_suffix2" args = some s0)
    (hlbls : ∀ p, args[0]? = some p → EntryLabelsDisjoint prog.tags m p view.errnoBlock)
    (hdomNe : ∀ b o, args[1]? = some (.ptr b o) → b ≠ view.errnoBlock) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os'.errnoBlk = view.errnoBlock ∧
      psl_is_public_suffix2_contract.post prog.tags (fun _ => False) view m args ret m' view ∧
      (∀ b, (m.blocks b).isSome → b ≠ view.errnoBlock → m'.blocks b = m.blocks b) ∧
      FramePreserved m m' (Contract.freshErrno view m) := by
  obtain ⟨bBuiltin, G, hviewBuilt, hG_ok, hGlL, hGlLS, hGlP⟩ :=
    init_all_query_globals init hview hkept
  have hpt := VCGen.Call.initProg_progOfTUs init
  have hlen := htyped.1
  rcases args with _ | ⟨pv, _ | ⟨dv, _ | ⟨tv, _ | _⟩⟩⟩ <;>
    try (simp [psl_is_public_suffix2_contract, pslTU_fn_psl_is_public_suffix2] at hlen)
  have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp [psl_is_public_suffix2_contract, pslTU_fn_psl_is_public_suffix2]))
  have hdv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.strP dv (by simp [psl_is_public_suffix2_contract, pslTU_fn_psl_is_public_suffix2]))
  obtain ⟨tyv, rfl⟩ := valHasCTy_i32_cases (htyped.2 (.int .i32) tv (by simp [psl_is_public_suffix2_contract, pslTU_fn_psl_is_public_suffix2]))
  let F := frameOutside m (Contract.freshErrno view m)
  have hpre' : (pv = .null ∨ Contract.contextValid prog.tags view m pv) ∧
      (dv = .null ∨ C99.Spec.CString m dv) := by
    simpa [psl_is_public_suffix2_contract] using hpre
  have hGex : ∃ g : Libpsl.PslSafety.PslG,
      (Libpsl.PslSafety.publicSuffix2Spec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
        (some view.errnoBlock) prog.tags).pre g [pv, dv, .int .i32 tyv] PMem.empty ∧
      (Libpsl.PslSafety.publicSuffix2Spec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
        (some view.errnoBlock) prog.tags).ro g [pv, dv, .int .i32 tyv] F := by
    rcases hpv with rfl | ⟨pb, po, rfl⟩
    · rcases hdv with rfl | ⟨b, o, rfl⟩
      · exact ⟨⟨0, 0, 0, 0, 0⟩, ⟨⟨.null, .null, tyv, rfl, .inl rfl, .inl rfl⟩, rfl⟩,
          fun h _ => absurd rfl h⟩
      · exact ⟨⟨0, 0, b, o.toInt, 0⟩,
          ⟨⟨.null, .ptr b o, tyv, rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩,
          fun h _ => absurd rfl h⟩
    · rcases hdv with rfl | ⟨b, o, rfl⟩
      · exact ⟨⟨pb, po, 0, 0, 0⟩, ⟨⟨.ptr pb po, .null, tyv, rfl, .inr rfl, .inl rfl⟩, rfl⟩,
          fun _ h => absurd rfl h⟩
      · have hctx : Contract.contextValid prog.tags view m (.ptr pb po) :=
          hpre'.1.resolve_left (by simp)
        have hF_dom : ∀ blk, m.blocks b = some blk → F b = some blk := fun blk hb => by
          dsimp only [F]
          rw [frameOutside_of_not_allowed (by simp [Contract.freshErrno, hb, hdomNe b o rfl]), hb]
        obtain ⟨sn, hstr⟩ := pslCStr_of_cString (tags := prog.tags) hF_dom (hpre'.2.resolve_left (by simp))
        have hok := queryCtxOk_of_contextValid init hviewBuilt (frameOutside_freshErrno_heap hgl_e)
          (fun v ent cnt i rule lb lo h1 h2 h3 h4 h5 h6 blk hmb => by
            have hne := hlbls (.ptr pb po) rfl v ent cnt i rule (.ptr lb lo) lb lo h1 h2 h3 h4 h5 h6 rfl
            rw [frameOutside_of_not_allowed (by simp [Contract.freshErrno, hmb, hne]), hmb])
          hctx
        exact ⟨⟨pb, po, b, o.toInt, sn⟩,
          ⟨⟨.ptr pb po, .ptr b o, tyv, rfl, .inr rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩,
          fun _ _ => ⟨hok, hstr, frameOutside_freshErrno_noGlobal⟩⟩
  obtain ⟨g, hSpre, hSro⟩ := hGex
  obtain ⟨hsafe, hres⟩ := query_runtime_adequacy init hRT hGlL hGlLS hGlP hG_ok
    (S := Libpsl.PslSafety.publicSuffix2Spec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
      (some view.errnoBlock) prog.tags)
    rfl (by rw [hpt.2.2.1]; rfl) rfl
    (by simp [Libpsl.PslSafety.publicSuffix2Spec, Libpsl.PslSafety.pslP, Libpsl.PslSafety.strP, CTy.unqual])
    herrno hgl_e htyped hcs g hSpre hSro
    (fun rv _ _ ⟨⟨x, hrv⟩, _⟩ => by subst hrv; exact .inr ⟨_, castVal_int_self (k := .i32) x rfl⟩)
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos', ⟨rv, h', ⟨⟨x, rfl⟩, _⟩, _, hcast⟩, hpreex, hframe⟩ := hres ret m' os' hstar
  have hcast' : castVal m' (.int .i32) (.int .i32 x) = some ret := hcast
  rw [castVal_int_self (k := .i32) x rfl] at hcast'
  cases hcast'
  exact ⟨hos', by simp [psl_is_public_suffix2_contract], hpreex, hframe⟩

/-- Full operational adequacy of `psl_is_public_suffix2` under `PureQueryExt`. -/
theorem psl_is_public_suffix2_pure_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {isOpen : Libpsl.External.Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {args : List Val} {s0 : RunState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hP : PureQueryExt ext)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (hpre : psl_is_public_suffix2_contract.pre prog.tags (fun _ => False) view m args)
    (htyped : ArgsWellTyped psl_is_public_suffix2_contract.paramTys args)
    (hcs : callState prog gEnv m os "psl_is_public_suffix2" args = some s0) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os' = os ∧
      psl_is_public_suffix2_contract.post prog.tags (fun _ => False) view m args ret m' view ∧
      (∀ b, (m.blocks b).isSome → m'.blocks b = m.blocks b) ∧
      FramePreserved m m' (fun b => (m.blocks b).isNone) := by
  obtain ⟨bBuiltin, G, hviewBuilt, hG_ok, hGlL, hGlLS, hGlP⟩ :=
    init_all_query_globals init hview hkept
  have hpt := VCGen.Call.initProg_progOfTUs init
  have hlen := htyped.1
  rcases args with _ | ⟨pv, _ | ⟨dv, _ | ⟨tv, _ | _⟩⟩⟩ <;>
    try (simp [psl_is_public_suffix2_contract, pslTU_fn_psl_is_public_suffix2] at hlen)
  have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp [psl_is_public_suffix2_contract, pslTU_fn_psl_is_public_suffix2]))
  have hdv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.strP dv (by simp [psl_is_public_suffix2_contract, pslTU_fn_psl_is_public_suffix2]))
  obtain ⟨tyv, rfl⟩ := valHasCTy_i32_cases (htyped.2 (.int .i32) tv (by simp [psl_is_public_suffix2_contract, pslTU_fn_psl_is_public_suffix2]))
  let F := frameOutside m (fun b => (m.blocks b).isNone)
  have hFall : ∀ b blk, m.blocks b = some blk → F b = some blk := fun b blk hb => by
    dsimp only [F]
    rw [frameOutside_of_not_allowed (by simp [hb]), hb]
  have hpre' : (pv = .null ∨ Contract.contextValid prog.tags view m pv) ∧
      (dv = .null ∨ C99.Spec.CString m dv) := by
    simpa [psl_is_public_suffix2_contract] using hpre
  have hGex : ∃ g : Libpsl.PslSafety.PslG,
      (Libpsl.PslSafety.publicSuffix2Spec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
        none prog.tags).pre g [pv, dv, .int .i32 tyv] PMem.empty ∧
      (Libpsl.PslSafety.publicSuffix2Spec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
        none prog.tags).ro g [pv, dv, .int .i32 tyv] F := by
    rcases hpv with rfl | ⟨pb, po, rfl⟩
    · rcases hdv with rfl | ⟨b, o, rfl⟩
      · exact ⟨⟨0, 0, 0, 0, 0⟩, ⟨⟨.null, .null, tyv, rfl, .inl rfl, .inl rfl⟩, rfl⟩,
          fun h _ => absurd rfl h⟩
      · exact ⟨⟨0, 0, b, o.toInt, 0⟩,
          ⟨⟨.null, .ptr b o, tyv, rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩,
          fun h _ => absurd rfl h⟩
    · rcases hdv with rfl | ⟨b, o, rfl⟩
      · exact ⟨⟨pb, po, 0, 0, 0⟩, ⟨⟨.ptr pb po, .null, tyv, rfl, .inr rfl, .inl rfl⟩, rfl⟩,
          fun _ h => absurd rfl h⟩
      · have hctx : Contract.contextValid prog.tags view m (.ptr pb po) :=
          hpre'.1.resolve_left (by simp)
        obtain ⟨sn, hstr⟩ := pslCStr_of_cString (tags := prog.tags) (hFall b) (hpre'.2.resolve_left (by simp))
        have hok := queryCtxOk_of_contextValid init hviewBuilt (fun b blk hb _ => hFall b blk hb)
          (fun _ _ _ _ _ lb _ _ _ _ _ _ _ blk hmb => hFall lb blk hmb)
          hctx
        exact ⟨⟨pb, po, b, o.toInt, sn⟩,
          ⟨⟨.ptr pb po, .ptr b o, tyv, rfl, .inr rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩,
          fun _ _ => ⟨hok, hstr, trivial⟩⟩
  obtain ⟨g, hSpre, hSro⟩ := hGex
  obtain ⟨hsafe, hres⟩ := query_pure_adequacy init hP hGlL hGlLS hGlP
    (fun b blk hb => (hG_ok b blk hb).1)
    (S := Libpsl.PslSafety.publicSuffix2Spec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
      none prog.tags)
    rfl (by rw [hpt.2.2.1]; rfl) rfl
    (by simp [Libpsl.PslSafety.publicSuffix2Spec, Libpsl.PslSafety.pslP, Libpsl.PslSafety.strP, CTy.unqual])
    htyped hcs g hSpre hSro
    (fun rv _ _ ⟨⟨x, hrv⟩, _⟩ => by subst hrv; exact .inr ⟨_, castVal_int_self (k := .i32) x rfl⟩)
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos', ⟨rv, h', ⟨⟨x, rfl⟩, _⟩, _, hcast⟩, hpreex, hframe⟩ := hres ret m' os' hstar
  have hcast' : castVal m' (.int .i32) (.int .i32 x) = some ret := hcast
  rw [castVal_int_self (k := .i32) x rfl] at hcast'
  cases hcast'
  exact ⟨hos', by simp [psl_is_public_suffix2_contract], hpreex, hframe⟩

/-! ### 5.3 `psl_unregistrable_domain` & 5.4 `psl_registrable_domain` -/

theorem domain_null_adequacy {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {pv : Val} {s0 : RunState} {fnName : String}
    (hfn : fnName = "psl_unregistrable_domain" ∨ fnName = "psl_registrable_domain")
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hpv : pv = .null ∨ ∃ b o, pv = .ptr b o)
    (htyped : ArgsWellTyped [Libpsl.PslSafety.pslP, Libpsl.PslSafety.strP] [pv, .null])
    (hcs : callState prog gEnv m os fnName [pv, .null] = some s0) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os' = os ∧ ret = .null ∧ FramePreserved m m' (fun _ => False) := by
  obtain ⟨defs, hundef⟩ := initProg_fin_fns init
  have hpt := VCGen.Call.initProg_progOfTUs init
  let S := Libpsl.PslSafety.domainNullSpec
  have hfnDef : ∃ fn : FnDef, prog.fns fnName = some fn ∧ FnDefOK fn S ∧
      ∀ (ext' : ExtHandler) (n : Nat),
        BodyValid prog strictPointerConfig ext' PMem.empty n fnName fn S := by
    rcases hfn with rfl | rfl
    · exact ⟨pslTU_fn_psl_unregistrable_domain, by rw [hpt.2.1]; rfl, ⟨rfl, rfl, rfl⟩,
        fun _ n => Libpsl.PslSafety.psl_unregistrable_domain_null_body n⟩
    · exact ⟨pslTU_fn_psl_registrable_domain, by rw [hpt.2.1]; rfl, ⟨rfl, rfl, rfl⟩,
        fun _ n => Libpsl.PslSafety.psl_registrable_domain_null_body n⟩
  obtain ⟨fn, hfnEq, hok, hbody⟩ := hfnDef
  have hproto : prog.fnProtos fnName = some (S.retTy, S.paramTys, S.variadic) := by
    rw [hpt.2.2.1]; rcases hfn with rfl | rfl <;> rfl
  let Γ0 : SpecTable := SpecTable.ofList [(fnName, S)]
  have hΓ0 : ∀ (ext' : ExtHandler) (n : Nat),
      TableValid prog strictPointerConfig ext' PMem.empty Γ0 n :=
    fun ext' => table_valid_ofList [(fnName, S)]
      ⟨.body fn hfnEq hok (fun n _ => hbody ext' n), trivial⟩
  have hco : coerceCallArgs m S.paramTys S.variadic ([pv, .null].map (·, .void)) = some [pv, .null] :=
    coerceCallArgs_of_valHasCTy m htyped.1
      (by simp [S, Libpsl.PslSafety.domainNullSpec, Libpsl.PslSafety.pslP, Libpsl.PslSafety.strP, CTy.unqual])
      htyped.2
  have hcan : Canon .ptr pv := by rcases hpv with rfl | ⟨b, o, rfl⟩ <;> simp [Canon]
  obtain ⟨hsafe, hres⟩ := tableValid_callState_pure_adequacy
    (cfg := strictPointerConfig) (ext := ext) (G := PMem.empty) (Γ := Γ0) (f := fnName) (S := S)
    (allowed := fun _ => False) (g := pv) (h := PMem.empty)
    defs hundef hΓ0 (by simp [Γ0, SpecTable.ofList]) hproto hcs hco
    ⟨rfl, hcan, rfl⟩ (fun _ _ hb => by cases hb) trivial (fun _ _ hb => by cases hb)
    (fun rv _ m' ⟨hrv, _⟩ => .inr ⟨.null, by subst hrv; exact castVal_ptr_self (.inl rfl)⟩)
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos', ⟨rv, h', ⟨rfl, _⟩, _, hcast⟩, hframe⟩ := hres ret m' os' hstar
  have hcast' : castVal m' Libpsl.PslSafety.strP .null = some ret := hcast
  rw [castVal_ptr_self (.inl rfl)] at hcast'
  cases hcast'
  exact ⟨hos', rfl, hframe⟩

private theorem domain_query_runtime_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {isOpen : Libpsl.External.Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {args : List Val} {s0 : RunState}
    {fnName : String}
    (hfn : fnName = "psl_unregistrable_domain" ∨ fnName = "psl_registrable_domain")
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (hgl_e : GlobalAt view.errnoBlock m)
    (herrno : os.errnoBlk = view.errnoBlock)
    (hpre : ∃ pv dv, args = [pv, dv] ∧
      (pv = .null ∨ Contract.contextValid prog.tags view m pv) ∧
      (dv = .null ∨ C99.Spec.CString m dv))
    (htyped : ArgsWellTyped [Libpsl.PslSafety.pslP, Libpsl.PslSafety.strP] args)
    (hcs : callState prog gEnv m os fnName args = some s0)
    (hlbls : ∀ p, args[0]? = some p → EntryLabelsDisjoint prog.tags m p view.errnoBlock)
    (hdomNe : ∀ b o, args[1]? = some (.ptr b o) → b ≠ view.errnoBlock) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os'.errnoBlk = view.errnoBlock ∧
      (ret = .null ∨ C99.Spec.CString m ret) ∧
      (ret = .null ∨ C99.Spec.CString m' ret) ∧
      (∀ b, (m.blocks b).isSome → b ≠ view.errnoBlock → m'.blocks b = m.blocks b) ∧
      FramePreserved m m' (Contract.freshErrno view m) := by
  obtain ⟨pv, dv, rfl, hpPre, hdPre⟩ := hpre
  have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp))
  have hdv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.strP dv (by simp))
  rcases hdv with rfl | ⟨b, o, rfl⟩
  · -- `domain == NULL`: pure early return `NULL`
    obtain ⟨hsafe, hres⟩ := domain_null_adequacy hfn init hpv htyped hcs
    refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
    obtain ⟨rfl, rfl, hframe⟩ := hres ret m' os' hstar
    refine ⟨herrno, .inl rfl, .inl rfl, fun b hsome _ => hframe.1 b hsome id, ?_, ?_⟩
    · intro b hsome _; exact hframe.1 b hsome id
    · intro b blk hnone hsome hnot
      exact absurd (.inl (by simp [hnone])) hnot
  · -- `domain = .ptr b o`
    obtain ⟨bBuiltin, G, hviewBuilt, hG_ok, hGlL, hGlLS, hGlP⟩ :=
      init_all_query_globals init hview hkept
    have hpt := VCGen.Call.initProg_progOfTUs init
    let F := frameOutside m (Contract.freshErrno view m)
    have hH0 : Holds m PMem.empty F := holds_frameOutside (fun _ _ hb => by cases hb)
    have hF_dom : ∀ blk, m.blocks b = some blk → F b = some blk := fun blk hb => by
      dsimp only [F]
      rw [frameOutside_of_not_allowed (by simp [Contract.freshErrno, hb, hdomNe b o rfl]), hb]
    obtain ⟨sn, hstr⟩ := pslCStr_of_cString (tags := prog.tags) hF_dom (hdPre.resolve_left (by simp))
    have hGex : ∃ g : Libpsl.PslSafety.PslG, g.b = b ∧ g.o = o.toInt ∧ g.n = sn ∧
        (Libpsl.PslSafety.unregistrableDomainSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
          (some view.errnoBlock) prog.tags).pre g [pv, .ptr b o] PMem.empty ∧
        (Libpsl.PslSafety.unregistrableDomainSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
          (some view.errnoBlock) prog.tags).ro g [pv, .ptr b o] F := by
      rcases hpv with rfl | ⟨pb, po, rfl⟩
      · exact ⟨⟨0, 0, b, o.toInt, sn⟩, rfl, rfl, rfl,
          ⟨⟨.null, .ptr b o, rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩,
          fun h _ => absurd rfl h⟩
      · have hctx : Contract.contextValid prog.tags view m (.ptr pb po) :=
          hpPre.resolve_left (by simp)
        have hok := queryCtxOk_of_contextValid init hviewBuilt (frameOutside_freshErrno_heap hgl_e)
          (fun v ent cnt i rule lb lo h1 h2 h3 h4 h5 h6 blk hmb => by
            have hne := hlbls (.ptr pb po) rfl v ent cnt i rule (.ptr lb lo) lb lo h1 h2 h3 h4 h5 h6 rfl
            rw [frameOutside_of_not_allowed (by simp [Contract.freshErrno, hmb, hne]), hmb])
          hctx
        exact ⟨⟨pb, po, b, o.toInt, sn⟩, rfl, rfl, rfl,
          ⟨⟨.ptr pb po, .ptr b o, rfl, .inr rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩,
          fun _ _ => ⟨hok, hstr, frameOutside_freshErrno_noGlobal⟩⟩
    obtain ⟨g, hgb, hgo, hgn, hSpre, hSro⟩ := hGex
    let S := Libpsl.PslSafety.unregistrableDomainSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
      (some view.errnoBlock) prog.tags
    have hlookupS : Libpsl.PslSafety.Γ (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
        (some view.errnoBlock) prog.tags fnName = some S := by
      rcases hfn with rfl | rfl <;> rfl
    have hprotoS : prog.fnProtos fnName = some (S.retTy, S.paramTys, S.variadic) := by
      rw [hpt.2.2.1]; rcases hfn with rfl | rfl <;> rfl
    have hretCast : ∀ rv h' m', S.post g [pv, .ptr b o] rv h' →
        S.retTy.isVoid = true ∨ ∃ cv, castVal m' S.retTy rv = some cv := by
      rintro rv h' m' ⟨hrv, _⟩
      refine .inr ⟨rv, castVal_ptr_self ?_⟩
      rcases hrv with rfl | ⟨j, rfl, _⟩
      · exact .inl rfl
      · exact .inr ⟨_, _, rfl⟩
    obtain ⟨hsafe, hres⟩ := query_runtime_adequacy init hRT hGlL hGlLS hGlP hG_ok
      hlookupS hprotoS rfl
      (by simp [S, Libpsl.PslSafety.unregistrableDomainSpec, Libpsl.PslSafety.pslP, Libpsl.PslSafety.strP, CTy.unqual])
      herrno hgl_e htyped hcs g hSpre hSro hretCast
    refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
    obtain ⟨hos', ⟨rv, h', ⟨hrv, _⟩, hH', hcast⟩, hpreex, hframe⟩ := hres ret m' os' hstar
    have hrvPtr : rv = .null ∨ ∃ b' o', rv = .ptr b' o' := by
      rcases hrv with rfl | ⟨j, rfl, _⟩
      · exact .inl rfl
      · exact .inr ⟨_, _, rfl⟩
    have hretEq : ret = rv := by
      have hcast' : castVal m' Libpsl.PslSafety.strP rv = some ret := hcast
      rw [castVal_ptr_self hrvPtr] at hcast'
      exact (Option.some.inj hcast').symm
    subst hretEq
    rw [hgb, hgo, hgn] at hrv
    obtain ⟨hcsM, hcsM'⟩ := cString_of_domain_ret hH0 hH' hstr hrv
    exact ⟨hos', hcsM, hcsM', hpreex, hframe⟩

private theorem domain_query_pure_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {isOpen : Libpsl.External.Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {args : List Val} {s0 : RunState}
    {fnName : String}
    (hfn : fnName = "psl_unregistrable_domain" ∨ fnName = "psl_registrable_domain")
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hP : PureQueryExt ext)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (hpre : ∃ pv dv, args = [pv, dv] ∧
      (pv = .null ∨ Contract.contextValid prog.tags view m pv) ∧
      (dv = .null ∨ C99.Spec.CString m dv))
    (htyped : ArgsWellTyped [Libpsl.PslSafety.pslP, Libpsl.PslSafety.strP] args)
    (hcs : callState prog gEnv m os fnName args = some s0) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os' = os ∧
      (ret = .null ∨ C99.Spec.CString m ret) ∧
      (ret = .null ∨ C99.Spec.CString m' ret) ∧
      (∀ b, (m.blocks b).isSome → m'.blocks b = m.blocks b) ∧
      FramePreserved m m' (fun b => (m.blocks b).isNone) := by
  obtain ⟨pv, dv, rfl, hpPre, hdPre⟩ := hpre
  have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp))
  have hdv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.strP dv (by simp))
  rcases hdv with rfl | ⟨b, o, rfl⟩
  · obtain ⟨hsafe, hres⟩ := domain_null_adequacy hfn init hpv htyped hcs
    refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
    obtain ⟨rfl, rfl, hframe⟩ := hres ret m' os' hstar
    exact ⟨rfl, .inl rfl, .inl rfl, fun b hsome => hframe.1 b hsome id,
      fun b hsome _ => hframe.1 b hsome id,
      fun b _ hnone _ hnot => absurd (by simp [hnone]) hnot⟩
  · obtain ⟨bBuiltin, G, hviewBuilt, hG_ok, hGlL, hGlLS, hGlP⟩ :=
      init_all_query_globals init hview hkept
    have hpt := VCGen.Call.initProg_progOfTUs init
    let F := frameOutside m (fun b => (m.blocks b).isNone)
    have hH0 : Holds m PMem.empty F := holds_frameOutside (fun _ _ hb => by cases hb)
    have hFall : ∀ b' blk, m.blocks b' = some blk → F b' = some blk := fun b' blk hb => by
      dsimp only [F]
      rw [frameOutside_of_not_allowed (by simp [hb]), hb]
    obtain ⟨sn, hstr⟩ := pslCStr_of_cString (tags := prog.tags) (hFall b) (hdPre.resolve_left (by simp))
    have hGex : ∃ g : Libpsl.PslSafety.PslG, g.b = b ∧ g.o = o.toInt ∧ g.n = sn ∧
        (Libpsl.PslSafety.unregistrableDomainSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
          none prog.tags).pre g [pv, .ptr b o] PMem.empty ∧
        (Libpsl.PslSafety.unregistrableDomainSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
          none prog.tags).ro g [pv, .ptr b o] F := by
      rcases hpv with rfl | ⟨pb, po, rfl⟩
      · exact ⟨⟨0, 0, b, o.toInt, sn⟩, rfl, rfl, rfl,
          ⟨⟨.null, .ptr b o, rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩,
          fun h _ => absurd rfl h⟩
      · have hctx : Contract.contextValid prog.tags view m (.ptr pb po) :=
          hpPre.resolve_left (by simp)
        have hok := queryCtxOk_of_contextValid init hviewBuilt (fun b' blk hb _ => hFall b' blk hb)
          (fun _ _ _ _ _ lb _ _ _ _ _ _ _ blk hmb => hFall lb blk hmb)
          hctx
        exact ⟨⟨pb, po, b, o.toInt, sn⟩, rfl, rfl, rfl,
          ⟨⟨.ptr pb po, .ptr b o, rfl, .inr rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩,
          fun _ _ => ⟨hok, hstr, trivial⟩⟩
    obtain ⟨g, hgb, hgo, hgn, hSpre, hSro⟩ := hGex
    let S := Libpsl.PslSafety.unregistrableDomainSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
      none prog.tags
    have hlookupS : Libpsl.PslSafety.Γ (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
        none prog.tags fnName = some S := by
      rcases hfn with rfl | rfl <;> rfl
    have hprotoS : prog.fnProtos fnName = some (S.retTy, S.paramTys, S.variadic) := by
      rw [hpt.2.2.1]; rcases hfn with rfl | rfl <;> rfl
    have hretCast : ∀ rv h' m', S.post g [pv, .ptr b o] rv h' →
        S.retTy.isVoid = true ∨ ∃ cv, castVal m' S.retTy rv = some cv := by
      rintro rv h' m' ⟨hrv, _⟩
      refine .inr ⟨rv, castVal_ptr_self ?_⟩
      rcases hrv with rfl | ⟨j, rfl, _⟩
      · exact .inl rfl
      · exact .inr ⟨_, _, rfl⟩
    obtain ⟨hsafe, hres⟩ := query_pure_adequacy init hP hGlL hGlLS hGlP
      (fun b' blk hb => (hG_ok b' blk hb).1)
      hlookupS hprotoS rfl
      (by simp [S, Libpsl.PslSafety.unregistrableDomainSpec, Libpsl.PslSafety.pslP, Libpsl.PslSafety.strP, CTy.unqual])
      htyped hcs g hSpre hSro hretCast
    refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
    obtain ⟨hos', ⟨rv, h', ⟨hrv, _⟩, hH', hcast⟩, hpreex, hframe⟩ := hres ret m' os' hstar
    have hrvPtr : rv = .null ∨ ∃ b' o', rv = .ptr b' o' := by
      rcases hrv with rfl | ⟨j, rfl, _⟩
      · exact .inl rfl
      · exact .inr ⟨_, _, rfl⟩
    have hretEq : ret = rv := by
      have hcast' : castVal m' Libpsl.PslSafety.strP rv = some ret := hcast
      rw [castVal_ptr_self hrvPtr] at hcast'
      exact (Option.some.inj hcast').symm
    subst hretEq
    rw [hgb, hgo, hgn] at hrv
    obtain ⟨hcsM, hcsM'⟩ := cString_of_domain_ret hH0 hH' hstr hrv
    exact ⟨hos', hcsM, hcsM', hpreex, hframe⟩

/-- Full operational adequacy of `psl_unregistrable_domain` under `RuntimeContracts`. -/
theorem psl_unregistrable_domain_runtime_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {isOpen : Libpsl.External.Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {args : List Val} {s0 : RunState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (hgl_e : GlobalAt view.errnoBlock m)
    (herrno : os.errnoBlk = view.errnoBlock)
    (hpre : psl_unregistrable_domain_contract.pre prog.tags (fun _ => False) view m args)
    (htyped : ArgsWellTyped psl_unregistrable_domain_contract.paramTys args)
    (hcs : callState prog gEnv m os "psl_unregistrable_domain" args = some s0)
    (hlbls : ∀ p, args[0]? = some p → EntryLabelsDisjoint prog.tags m p view.errnoBlock)
    (hdomNe : ∀ b o, args[1]? = some (.ptr b o) → b ≠ view.errnoBlock) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os'.errnoBlk = view.errnoBlock ∧
      psl_unregistrable_domain_contract.post prog.tags (fun _ => False) view m args ret m' view ∧
      (ret = .null ∨ C99.Spec.CString m' ret) ∧
      (∀ b, (m.blocks b).isSome → b ≠ view.errnoBlock → m'.blocks b = m.blocks b) ∧
      FramePreserved m m' (Contract.freshErrno view m) := by
  have hlen := htyped.1
  rcases args with _ | ⟨pv, _ | ⟨dv, _ | _⟩⟩ <;>
    try (simp [psl_unregistrable_domain_contract, pslTU_fn_psl_unregistrable_domain] at hlen)
  have hpre' : ∃ pv' dv', [pv, dv] = [pv', dv'] ∧
      (pv' = .null ∨ Contract.contextValid prog.tags view m pv') ∧
      (dv' = .null ∨ C99.Spec.CString m dv') := by
    refine ⟨pv, dv, rfl, ?_⟩
    simpa [psl_unregistrable_domain_contract] using hpre
  obtain ⟨hsafe, hres⟩ := domain_query_runtime_safe (.inl rfl) init hRT hview hkept hgl_e herrno
    hpre' htyped hcs hlbls hdomNe
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos', hcsM, hcsM', hpreex, hframe⟩ := hres ret m' os' hstar
  exact ⟨hos', by simpa [psl_unregistrable_domain_contract] using hcsM', hcsM', hpreex, hframe⟩

/-- Full operational adequacy of `psl_unregistrable_domain` under `PureQueryExt`. -/
theorem psl_unregistrable_domain_pure_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {isOpen : Libpsl.External.Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {args : List Val} {s0 : RunState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hP : PureQueryExt ext)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (hpre : psl_unregistrable_domain_contract.pre prog.tags (fun _ => False) view m args)
    (htyped : ArgsWellTyped psl_unregistrable_domain_contract.paramTys args)
    (hcs : callState prog gEnv m os "psl_unregistrable_domain" args = some s0) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os' = os ∧
      psl_unregistrable_domain_contract.post prog.tags (fun _ => False) view m args ret m' view ∧
      (ret = .null ∨ C99.Spec.CString m' ret) ∧
      (∀ b, (m.blocks b).isSome → m'.blocks b = m.blocks b) ∧
      FramePreserved m m' (fun b => (m.blocks b).isNone) := by
  have hlen := htyped.1
  rcases args with _ | ⟨pv, _ | ⟨dv, _ | _⟩⟩ <;>
    try (simp [psl_unregistrable_domain_contract, pslTU_fn_psl_unregistrable_domain] at hlen)
  have hpre' : ∃ pv' dv', [pv, dv] = [pv', dv'] ∧
      (pv' = .null ∨ Contract.contextValid prog.tags view m pv') ∧
      (dv' = .null ∨ C99.Spec.CString m dv') := by
    refine ⟨pv, dv, rfl, ?_⟩
    simpa [psl_unregistrable_domain_contract] using hpre
  obtain ⟨hsafe, hres⟩ := domain_query_pure_safe (.inl rfl) init hP hview hkept
    hpre' htyped hcs
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos', hcsM, hcsM', hpreex, hframe⟩ := hres ret m' os' hstar
  exact ⟨hos', by simpa [psl_unregistrable_domain_contract] using hcsM', hcsM', hpreex, hframe⟩

/-- Full operational adequacy of `psl_registrable_domain` under `RuntimeContracts`. -/
theorem psl_registrable_domain_runtime_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {isOpen : Libpsl.External.Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {args : List Val} {s0 : RunState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (hgl_e : GlobalAt view.errnoBlock m)
    (herrno : os.errnoBlk = view.errnoBlock)
    (hpre : psl_registrable_domain_contract.pre prog.tags (fun _ => False) view m args)
    (htyped : ArgsWellTyped psl_registrable_domain_contract.paramTys args)
    (hcs : callState prog gEnv m os "psl_registrable_domain" args = some s0)
    (hlbls : ∀ p, args[0]? = some p → EntryLabelsDisjoint prog.tags m p view.errnoBlock)
    (hdomNe : ∀ b o, args[1]? = some (.ptr b o) → b ≠ view.errnoBlock) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os'.errnoBlk = view.errnoBlock ∧
      psl_registrable_domain_contract.post prog.tags (fun _ => False) view m args ret m' view ∧
      (ret = .null ∨ C99.Spec.CString m' ret) ∧
      (∀ b, (m.blocks b).isSome → b ≠ view.errnoBlock → m'.blocks b = m.blocks b) ∧
      FramePreserved m m' (Contract.freshErrno view m) := by
  have hlen := htyped.1
  rcases args with _ | ⟨pv, _ | ⟨dv, _ | _⟩⟩ <;>
    try (simp [psl_registrable_domain_contract, pslTU_fn_psl_registrable_domain] at hlen)
  have hpre' : ∃ pv' dv', [pv, dv] = [pv', dv'] ∧
      (pv' = .null ∨ Contract.contextValid prog.tags view m pv') ∧
      (dv' = .null ∨ C99.Spec.CString m dv') := by
    refine ⟨pv, dv, rfl, ?_⟩
    simpa [psl_registrable_domain_contract] using hpre
  obtain ⟨hsafe, hres⟩ := domain_query_runtime_safe (.inr rfl) init hRT hview hkept hgl_e herrno
    hpre' htyped hcs hlbls hdomNe
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos', hcsM, hcsM', hpreex, hframe⟩ := hres ret m' os' hstar
  exact ⟨hos', by simpa [psl_registrable_domain_contract] using hcsM', hcsM', hpreex, hframe⟩

/-- Full operational adequacy of `psl_registrable_domain` under `PureQueryExt`. -/
theorem psl_registrable_domain_pure_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {isOpen : Libpsl.External.Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {args : List Val} {s0 : RunState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hP : PureQueryExt ext)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (hpre : psl_registrable_domain_contract.pre prog.tags (fun _ => False) view m args)
    (htyped : ArgsWellTyped psl_registrable_domain_contract.paramTys args)
    (hcs : callState prog gEnv m os "psl_registrable_domain" args = some s0) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os' = os ∧
      psl_registrable_domain_contract.post prog.tags (fun _ => False) view m args ret m' view ∧
      (ret = .null ∨ C99.Spec.CString m' ret) ∧
      (∀ b, (m.blocks b).isSome → m'.blocks b = m.blocks b) ∧
      FramePreserved m m' (fun b => (m.blocks b).isNone) := by
  have hlen := htyped.1
  rcases args with _ | ⟨pv, _ | ⟨dv, _ | _⟩⟩ <;>
    try (simp [psl_registrable_domain_contract, pslTU_fn_psl_registrable_domain] at hlen)
  have hpre' : ∃ pv' dv', [pv, dv] = [pv', dv'] ∧
      (pv' = .null ∨ Contract.contextValid prog.tags view m pv') ∧
      (dv' = .null ∨ C99.Spec.CString m dv') := by
    refine ⟨pv, dv, rfl, ?_⟩
    simpa [psl_registrable_domain_contract] using hpre
  obtain ⟨hsafe, hres⟩ := domain_query_pure_safe (.inr rfl) init hP hview hkept
    hpre' htyped hcs
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos', hcsM, hcsM', hpreex, hframe⟩ := hres ret m' os' hstar
  exact ⟨hos', by simpa [psl_registrable_domain_contract] using hcsM', hcsM', hpreex, hframe⟩

/-! ### 5.5 `psl_is_cookie_domain_acceptable` -/

/-- Full operational adequacy of `psl_is_cookie_domain_acceptable` under `RuntimeContracts`. -/
theorem psl_is_cookie_domain_acceptable_runtime_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {isOpen : Libpsl.External.Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {args : List Val} {s0 : RunState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (hgl_e : GlobalAt view.errnoBlock m)
    (herrno : os.errnoBlk = view.errnoBlock)
    (hpre : psl_is_cookie_domain_acceptable_contract.pre prog.tags (fun _ => False) view m args)
    (htyped : ArgsWellTyped psl_is_cookie_domain_acceptable_contract.paramTys args)
    (hcs : callState prog gEnv m os "psl_is_cookie_domain_acceptable" args = some s0)
    (hlbls : ∀ p, args[0]? = some p → EntryLabelsDisjoint prog.tags m p view.errnoBlock)
    (hhostNe : ∀ b o, args[1]? = some (.ptr b o) → b ≠ view.errnoBlock)
    (hcookNe : ∀ b o, args[2]? = some (.ptr b o) → b ≠ view.errnoBlock) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os'.errnoBlk = view.errnoBlock ∧
      psl_is_cookie_domain_acceptable_contract.post prog.tags (fun _ => False) view m args ret m' view ∧
      (∀ b, (m.blocks b).isSome → b ≠ view.errnoBlock → m'.blocks b = m.blocks b) ∧
      FramePreserved m m' (Contract.freshErrno view m) := by
  obtain ⟨bBuiltin, G, hviewBuilt, hG_ok, hGlL, hGlLS, hGlP⟩ :=
    init_all_query_globals init hview hkept
  have hpt := VCGen.Call.initProg_progOfTUs init
  have hlen := htyped.1
  rcases args with _ | ⟨pv, _ | ⟨hv, _ | ⟨cv, _ | _⟩⟩⟩ <;>
    try (simp [psl_is_cookie_domain_acceptable_contract, pslTU_fn_psl_is_cookie_domain_acceptable] at hlen)
  have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp [psl_is_cookie_domain_acceptable_contract, pslTU_fn_psl_is_cookie_domain_acceptable]))
  have hhv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.strP hv (by simp [psl_is_cookie_domain_acceptable_contract, pslTU_fn_psl_is_cookie_domain_acceptable]))
  have hcv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.strP cv (by simp [psl_is_cookie_domain_acceptable_contract, pslTU_fn_psl_is_cookie_domain_acceptable]))
  let F := frameOutside m (Contract.freshErrno view m)
  have hpre' : (pv = .null ∨ Contract.contextValid prog.tags view m pv) ∧
      (hv = .null ∨ C99.Spec.CString m hv) ∧ (cv = .null ∨ C99.Spec.CString m cv) := by
    simpa [psl_is_cookie_domain_acceptable_contract] using hpre
  have hGex : ∃ g : Libpsl.PslSafety.CookieG,
      (Libpsl.PslSafety.cookieSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
        (some view.errnoBlock) prog.tags).pre g [pv, hv, cv] PMem.empty ∧
      (Libpsl.PslSafety.cookieSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
        (some view.errnoBlock) prog.tags).ro g [pv, hv, cv] F := by
    rcases hpv with rfl | ⟨pb, po, rfl⟩
    · rcases hhv with rfl | ⟨bh, oh, rfl⟩
      · rcases hcv with rfl | ⟨bc, oc, rfl⟩
        · exact ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨⟨.null, .null, .null, rfl, .inl rfl, .inl rfl, .inl rfl⟩, rfl⟩, fun h _ _ => absurd rfl h⟩
        · exact ⟨⟨0, 0, 0, 0, 0, bc, oc.toInt, 0⟩, ⟨⟨.null, .null, .ptr bc oc, rfl, .inl rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩, fun h _ _ => absurd rfl h⟩
      · rcases hcv with rfl | ⟨bc, oc, rfl⟩
        · exact ⟨⟨0, 0, bh, oh.toInt, 0, 0, 0, 0⟩, ⟨⟨.null, .ptr bh oh, .null, rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self]), .inl rfl⟩, rfl⟩, fun h _ _ => absurd rfl h⟩
        · exact ⟨⟨0, 0, bh, oh.toInt, 0, bc, oc.toInt, 0⟩, ⟨⟨.null, .ptr bh oh, .ptr bc oc, rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self]), .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩, fun h _ _ => absurd rfl h⟩
    · rcases hhv with rfl | ⟨bh, oh, rfl⟩
      · rcases hcv with rfl | ⟨bc, oc, rfl⟩
        · exact ⟨⟨pb, po, 0, 0, 0, 0, 0, 0⟩, ⟨⟨.ptr pb po, .null, .null, rfl, .inr rfl, .inl rfl, .inl rfl⟩, rfl⟩, fun _ h _ => absurd rfl h⟩
        · exact ⟨⟨pb, po, 0, 0, 0, bc, oc.toInt, 0⟩, ⟨⟨.ptr pb po, .null, .ptr bc oc, rfl, .inr rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩, fun _ h _ => absurd rfl h⟩
      · rcases hcv with rfl | ⟨bc, oc, rfl⟩
        · exact ⟨⟨pb, po, bh, oh.toInt, 0, 0, 0, 0⟩, ⟨⟨.ptr pb po, .ptr bh oh, .null, rfl, .inr rfl, .inr (by rw [int64_ofInt_toInt_self]), .inl rfl⟩, rfl⟩, fun _ _ h => absurd rfl h⟩
        · have hctx : Contract.contextValid prog.tags view m (.ptr pb po) :=
            hpre'.1.resolve_left (by simp)
          have hF_h : ∀ blk, m.blocks bh = some blk → F bh = some blk := fun blk hb => by
            dsimp only [F]
            rw [frameOutside_of_not_allowed (by simp [Contract.freshErrno, hb, hhostNe bh oh rfl]), hb]
          have hF_c : ∀ blk, m.blocks bc = some blk → F bc = some blk := fun blk hb => by
            dsimp only [F]
            rw [frameOutside_of_not_allowed (by simp [Contract.freshErrno, hb, hcookNe bc oc rfl]), hb]
          obtain ⟨nh, hstrH⟩ := pslCStr_of_cString (tags := prog.tags) hF_h (hpre'.2.1.resolve_left (by simp))
          obtain ⟨nc, hstrC⟩ := pslCStr_of_cString (tags := prog.tags) hF_c (hpre'.2.2.resolve_left (by simp))
          have hok := queryCtxOk_of_contextValid init hviewBuilt (frameOutside_freshErrno_heap hgl_e)
            (fun v ent cnt i rule lb lo h1 h2 h3 h4 h5 h6 blk hmb => by
              have hne := hlbls (.ptr pb po) rfl v ent cnt i rule (.ptr lb lo) lb lo h1 h2 h3 h4 h5 h6 rfl
              rw [frameOutside_of_not_allowed (by simp [Contract.freshErrno, hmb, hne]), hmb])
            hctx
          exact ⟨⟨pb, po, bh, oh.toInt, nh, bc, oc.toInt, nc⟩,
            ⟨⟨.ptr pb po, .ptr bh oh, .ptr bc oc, rfl, .inr rfl,
              .inr (by rw [int64_ofInt_toInt_self]), .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩,
            fun _ _ _ => ⟨hok, hstrH, hstrC, frameOutside_freshErrno_noGlobal⟩⟩
  obtain ⟨g, hSpre, hSro⟩ := hGex
  obtain ⟨hsafe, hres⟩ := query_runtime_adequacy init hRT hGlL hGlLS hGlP hG_ok
    (S := Libpsl.PslSafety.cookieSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
      (some view.errnoBlock) prog.tags)
    rfl (by rw [hpt.2.2.1]; rfl) rfl
    (by simp [Libpsl.PslSafety.cookieSpec, Libpsl.PslSafety.pslP, Libpsl.PslSafety.strP, CTy.unqual])
    herrno hgl_e htyped hcs g hSpre hSro
    (fun rv _ _ ⟨⟨x, hrv⟩, _⟩ => by subst hrv; exact .inr ⟨_, castVal_int_self (k := .i32) x rfl⟩)
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos', ⟨rv, h', ⟨⟨x, rfl⟩, _⟩, _, hcast⟩, hpreex, hframe⟩ := hres ret m' os' hstar
  have hcast' : castVal m' (.int .i32) (.int .i32 x) = some ret := hcast
  rw [castVal_int_self (k := .i32) x rfl] at hcast'
  cases hcast'
  exact ⟨hos', by simp [psl_is_cookie_domain_acceptable_contract], hpreex, hframe⟩

/-- Full operational adequacy of `psl_is_cookie_domain_acceptable` under `PureQueryExt`. -/
theorem psl_is_cookie_domain_acceptable_pure_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {isOpen : Libpsl.External.Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {args : List Val} {s0 : RunState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hP : PureQueryExt ext)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (hpre : psl_is_cookie_domain_acceptable_contract.pre prog.tags (fun _ => False) view m args)
    (htyped : ArgsWellTyped psl_is_cookie_domain_acceptable_contract.paramTys args)
    (hcs : callState prog gEnv m os "psl_is_cookie_domain_acceptable" args = some s0) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os' = os ∧
      psl_is_cookie_domain_acceptable_contract.post prog.tags (fun _ => False) view m args ret m' view ∧
      (∀ b, (m.blocks b).isSome → m'.blocks b = m.blocks b) ∧
      FramePreserved m m' (fun b => (m.blocks b).isNone) := by
  obtain ⟨bBuiltin, G, hviewBuilt, hG_ok, hGlL, hGlLS, hGlP⟩ :=
    init_all_query_globals init hview hkept
  have hpt := VCGen.Call.initProg_progOfTUs init
  have hlen := htyped.1
  rcases args with _ | ⟨pv, _ | ⟨hv, _ | ⟨cv, _ | _⟩⟩⟩ <;>
    try (simp [psl_is_cookie_domain_acceptable_contract, pslTU_fn_psl_is_cookie_domain_acceptable] at hlen)
  have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp [psl_is_cookie_domain_acceptable_contract, pslTU_fn_psl_is_cookie_domain_acceptable]))
  have hhv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.strP hv (by simp [psl_is_cookie_domain_acceptable_contract, pslTU_fn_psl_is_cookie_domain_acceptable]))
  have hcv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.strP cv (by simp [psl_is_cookie_domain_acceptable_contract, pslTU_fn_psl_is_cookie_domain_acceptable]))
  let F := frameOutside m (fun b => (m.blocks b).isNone)
  have hFall : ∀ b blk, m.blocks b = some blk → F b = some blk := fun b blk hb => by
    dsimp only [F]
    rw [frameOutside_of_not_allowed (by simp [hb]), hb]
  have hpre' : (pv = .null ∨ Contract.contextValid prog.tags view m pv) ∧
      (hv = .null ∨ C99.Spec.CString m hv) ∧ (cv = .null ∨ C99.Spec.CString m cv) := by
    simpa [psl_is_cookie_domain_acceptable_contract] using hpre
  have hGex : ∃ g : Libpsl.PslSafety.CookieG,
      (Libpsl.PslSafety.cookieSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
        none prog.tags).pre g [pv, hv, cv] PMem.empty ∧
      (Libpsl.PslSafety.cookieSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
        none prog.tags).ro g [pv, hv, cv] F := by
    rcases hpv with rfl | ⟨pb, po, rfl⟩
    · rcases hhv with rfl | ⟨bh, oh, rfl⟩
      · rcases hcv with rfl | ⟨bc, oc, rfl⟩
        · exact ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨⟨.null, .null, .null, rfl, .inl rfl, .inl rfl, .inl rfl⟩, rfl⟩, fun h _ _ => absurd rfl h⟩
        · exact ⟨⟨0, 0, 0, 0, 0, bc, oc.toInt, 0⟩, ⟨⟨.null, .null, .ptr bc oc, rfl, .inl rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩, fun h _ _ => absurd rfl h⟩
      · rcases hcv with rfl | ⟨bc, oc, rfl⟩
        · exact ⟨⟨0, 0, bh, oh.toInt, 0, 0, 0, 0⟩, ⟨⟨.null, .ptr bh oh, .null, rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self]), .inl rfl⟩, rfl⟩, fun h _ _ => absurd rfl h⟩
        · exact ⟨⟨0, 0, bh, oh.toInt, 0, bc, oc.toInt, 0⟩, ⟨⟨.null, .ptr bh oh, .ptr bc oc, rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self]), .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩, fun h _ _ => absurd rfl h⟩
    · rcases hhv with rfl | ⟨bh, oh, rfl⟩
      · rcases hcv with rfl | ⟨bc, oc, rfl⟩
        · exact ⟨⟨pb, po, 0, 0, 0, 0, 0, 0⟩, ⟨⟨.ptr pb po, .null, .null, rfl, .inr rfl, .inl rfl, .inl rfl⟩, rfl⟩, fun _ h _ => absurd rfl h⟩
        · exact ⟨⟨pb, po, 0, 0, 0, bc, oc.toInt, 0⟩, ⟨⟨.ptr pb po, .null, .ptr bc oc, rfl, .inr rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩, fun _ h _ => absurd rfl h⟩
      · rcases hcv with rfl | ⟨bc, oc, rfl⟩
        · exact ⟨⟨pb, po, bh, oh.toInt, 0, 0, 0, 0⟩, ⟨⟨.ptr pb po, .ptr bh oh, .null, rfl, .inr rfl, .inr (by rw [int64_ofInt_toInt_self]), .inl rfl⟩, rfl⟩, fun _ _ h => absurd rfl h⟩
        · have hctx : Contract.contextValid prog.tags view m (.ptr pb po) :=
            hpre'.1.resolve_left (by simp)
          obtain ⟨nh, hstrH⟩ := pslCStr_of_cString (tags := prog.tags) (hFall bh) (hpre'.2.1.resolve_left (by simp))
          obtain ⟨nc, hstrC⟩ := pslCStr_of_cString (tags := prog.tags) (hFall bc) (hpre'.2.2.resolve_left (by simp))
          have hok := queryCtxOk_of_contextValid init hviewBuilt (fun b blk hb _ => hFall b blk hb)
            (fun _ _ _ _ _ lb _ _ _ _ _ _ _ blk hmb => hFall lb blk hmb)
            hctx
          exact ⟨⟨pb, po, bh, oh.toInt, nh, bc, oc.toInt, nc⟩,
            ⟨⟨.ptr pb po, .ptr bh oh, .ptr bc oc, rfl, .inr rfl,
              .inr (by rw [int64_ofInt_toInt_self]), .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩,
            fun _ _ _ => ⟨hok, hstrH, hstrC, trivial⟩⟩
  obtain ⟨g, hSpre, hSro⟩ := hGex
  obtain ⟨hsafe, hres⟩ := query_pure_adequacy init hP hGlL hGlLS hGlP
    (fun b blk hb => (hG_ok b blk hb).1)
    (S := Libpsl.PslSafety.cookieSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
      none prog.tags)
    rfl (by rw [hpt.2.2.1]; rfl) rfl
    (by simp [Libpsl.PslSafety.cookieSpec, Libpsl.PslSafety.pslP, Libpsl.PslSafety.strP, CTy.unqual])
    htyped hcs g hSpre hSro
    (fun rv _ _ ⟨⟨x, hrv⟩, _⟩ => by subst hrv; exact .inr ⟨_, castVal_int_self (k := .i32) x rfl⟩)
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos', ⟨rv, h', ⟨⟨x, rfl⟩, _⟩, _, hcast⟩, hpreex, hframe⟩ := hres ret m' os' hstar
  have hcast' : castVal m' (.int .i32) (.int .i32 x) = some ret := hcast
  rw [castVal_int_self (k := .i32) x rfl] at hcast'
  cases hcast'
  exact ⟨hos', by simp [psl_is_cookie_domain_acceptable_contract], hpreex, hframe⟩

end Libpsl.Proof.Psl
