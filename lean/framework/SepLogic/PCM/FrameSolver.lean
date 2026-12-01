import Lean
import Std.Tactic.BVDecide
import SepLogic.PCM.Atoms

/-!
# MetaM AC Frame-Canceling Entailment Solver & Pure VC Backend (`SepLogic.PCM.FrameSolver`)

Kernel-verified goal-directed spatial reasoning tactics for `SepLogic.PCM`, with
ZERO hardcoded atom-count limits (eliminating the 16-atom cliff and manual `c_perm`):

- **`pcm_cancel`**: AC-cancels matching atoms across LHS and RHS `psep` / `psepList`
  in arbitrary order (supporting arbitrary heap sizes, duplicable `BlockInfo`
  duplication/deduplication, fractional `full ↔ half ∗ half` splitting/merging,
  `Entails`, `Equiv`, and `PCMSt` goals).
- **`pcm_frame`**: given `P ⊢ Q ∗ ?Frame` (or `∃ Frame, P ⊢ Q ∗ Frame`,
  `P ⊢ ?Frame ∗ Q`, or `PCMSt m (Q ∗ ?Frame) F`), automatically matches and
  extracts the required footprint `Q` (preserving duplicable `BlockInfo` in `?Frame`
  and splitting `full` atoms into `half` when requested), instantiating `?Frame`
  with the exact untouched remainder and closing the entailment.
- **`pcm_pure`**: discharges pure side conditions (and leading `⌜p⌝` assertions)
  via `assumption` / `rfl` / `decide` / `omega`, falling back to Lean 4.36's
  `grind` and `bv_decide` (for `BitVec` goals).
-/

namespace SepLogic.PCM

open Lean Meta Elab Tactic

/-! ## O(1) Kernel Proof Combinators Used by the MetaM Solver -/

theorem flatten_atom_step (A : PProp) (acc : List PProp) :
    A ∗ psepList acc ⊣⊢ psepList (A :: acc) :=
  Equiv.refl _

theorem extract_head_step (A : PProp) (rest : List PProp) :
    psepList (A :: rest) ⊣⊢ A ∗ psepList rest :=
  Equiv.refl _

theorem entails_of_equiv_both {P P' Q Q' : PProp}
    (hP : P ⊣⊢ P') (hQ : Q ⊣⊢ Q') (h : P' ⊢ Q') : P ⊢ Q :=
  hP.mp.trans (h.trans hQ.mpr)

theorem entails_of_equiv_left {P P' Q : PProp} (hP : P ⊣⊢ P') (h : P' ⊢ Q) : P ⊢ Q :=
  hP.mp.trans h

theorem entails_of_equiv_right {P Q Q' : PProp} (hQ : Q ⊣⊢ Q') (h : P ⊢ Q') : P ⊢ Q :=
  h.trans hQ.mpr

theorem dup_extract_step (X : PProp) [Duplicable X] (rest : List PProp) :
    X ∗ psepList rest ⊢ X ∗ psepList (X :: rest) :=
  (psep_mono_left (duplicable_dup X)).trans (psep_assoc X X (psepList rest)).mp

theorem split_extract_step {A B C : PProp} (hsplit : A ⊢ B ∗ C) (rest : List PProp) :
    A ∗ psepList rest ⊢ B ∗ psepList (C :: rest) :=
  (psep_mono_left hsplit).trans (psep_assoc B C (psepList rest)).mp

theorem merge_extract_step {A1 A2 B : PProp} (hmerge : A1 ∗ A2 ⊢ B) (rest : List PProp) :
    A1 ∗ (A2 ∗ psepList rest) ⊢ B ∗ psepList rest :=
  (psep_assoc A1 A2 (psepList rest)).mpr.trans (psep_mono_left hmerge)

theorem dedup_blockInfo_step {b : Machine.BlockId} {bm : BlockMeta} {rest : List PProp} :
    BlockInfo b bm ∗ (BlockInfo b bm ∗ psepList rest) ⊢ psepList (BlockInfo b bm :: rest) :=
  (psep_assoc (BlockInfo b bm) (BlockInfo b bm) (psepList rest)).mpr.trans
    (psep_mono_left (BlockInfo_dup_equiv b bm).mp)

theorem frame_base_step (rem : List PProp) :
    psepList rem ⊢ psepList [] ∗ psepList rem :=
  (psep_emp_left (psepList rem)).mpr

theorem frame_cons_step {q : PProp} {ls lsAfter qs rem : List PProp}
    (hStep : psepList ls ⊢ q ∗ psepList lsAfter)
    (hRec : psepList lsAfter ⊢ psepList qs ∗ psepList rem) :
    psepList ls ⊢ psepList (q :: qs) ∗ psepList rem :=
  hStep.trans ((psep_mono_right hRec).trans (psep_assoc q (psepList qs) (psepList rem)).mpr)

theorem frame_finish {P Q Frame : PProp} {ls qs rem : List PProp}
    (hP : P ⊣⊢ psepList ls)
    (hQ : Q ⊣⊢ psepList qs)
    (hCore : psepList ls ⊢ psepList qs ∗ psepList rem)
    (hRem : psepList rem ⊣⊢ Frame) :
    P ⊢ Q ∗ Frame :=
  hP.mp.trans (hCore.trans (psep_mono hQ.mpr hRem.mp))

theorem frame_comm_finish {P Q Frame : PProp} (h : P ⊢ Q ∗ Frame) : P ⊢ Frame ∗ Q :=
  h.trans (psep_comm Q Frame).mp

theorem cancel_step_matched {ls lsAfter rs rsAfter : List PProp} {r : PProp}
    (hR : psepList rs ⊣⊢ r ∗ psepList rsAfter)
    (hMatch : psepList ls ⊢ r ∗ psepList lsAfter)
    (hRest : psepList lsAfter ⊢ psepList rsAfter) :
    psepList ls ⊢ psepList rs :=
  (hMatch.trans (psep_mono_right hRest)).trans hR.mpr

theorem extract_cons_at (hd : PProp) {X : PProp} {rest rest' : List PProp}
    (h : psepList rest ⊣⊢ X ∗ psepList rest') :
    psepList (hd :: rest) ⊣⊢ X ∗ psepList (hd :: rest') :=
  extract_cons_step h

theorem reify_cons_step (A : PProp) {R : PProp} {rest : List PProp}
    (h : psepList rest ⊣⊢ R) :
    psepList (A :: rest) ⊣⊢ A ∗ R :=
  psep_congr (Equiv.refl A) h

theorem UninitFrac_frac_half (b o n : Nat) :
    UninitFrac b o Frac.full n ⊣⊢ UninitFrac b o Frac.half n ∗ UninitFrac b o Frac.half n := by
  have h := UninitFrac_frac_add Frac.half_compat b o n
  rwa [Frac.half_add_half] at h

theorem UninitFrac_frac_split (b o : Nat) (q : Frac) (n : Nat) :
    UninitFrac b o q n ⊣⊢
      UninitFrac b o (Frac.split q).1 n ∗ UninitFrac b o (Frac.split q).2 n := by
  have h := UninitFrac_frac_add (Frac.split_compat q) b o n
  rwa [Frac.split_add q] at h

/-! ## MetaM AC Flattening, Extraction & Smart Atom Matching -/

namespace Solver

private def mkPPropType : Expr := mkConst ``PProp

private def mkPPropList (xs : List Expr) : MetaM Expr :=
  mkListLit mkPPropType xs

private def mkSepExpr (a b : Expr) : Expr :=
  mkApp2 (mkConst ``psep) a b

private def mkSepListExpr (xs : List Expr) : MetaM Expr := do
  return mkApp (mkConst ``psepList) (← mkPPropList xs)

/-- Recursively flatten a spatial assertion `e` onto accumulator `acc`, producing
`(atoms, h : e ∗ psepList acc ⊣⊢ psepList atoms)` in O(N) proof size. -/
partial def flattenOnto (e : Expr) (acc : List Expr) : MetaM (List Expr × Expr) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``pemp 0 then
    let accList ← mkPPropList acc
    return (acc, mkApp (mkConst ``flatten_emp_step) accList)
  else if e.isAppOfArity ``psep 2 then
    let a := e.appFn!.appArg!
    let b := e.appArg!
    let (acc1, hB) ← flattenOnto b acc
    let (acc2, hA) ← flattenOnto a acc1
    let h ← mkAppM ``flatten_sep_step #[hB, hA]
    return (acc2, h)
  else if e.isAppOfArity ``psepList 1 then
    let arg ← instantiateMVars e.appArg!
    if arg.isAppOfArity ``List.nil 1 then
      let accList ← mkPPropList acc
      return (acc, mkApp (mkConst ``flatten_emp_step) accList)
    else if arg.isAppOfArity ``List.cons 3 then
      let hd := arg.appFn!.appArg!
      let tl := arg.appArg!
      let tlSep := mkApp (mkConst ``psepList) tl
      let (acc1, hTl) ← flattenOnto tlSep acc
      let (acc2, hHd) ← flattenOnto hd acc1
      let h ← mkAppM ``flatten_sep_step #[hTl, hHd]
      return (acc2, h)
    else
      let accList ← mkPPropList acc
      return (e :: acc, mkApp2 (mkConst ``flatten_atom_step) e accList)
  else
    let accList ← mkPPropList acc
    return (e :: acc, mkApp2 (mkConst ``flatten_atom_step) e accList)

/-- Flatten `e` into `(atoms, h : e ⊣⊢ psepList atoms)`. -/
def flatten (e : Expr) : MetaM (List Expr × Expr) := do
  let (atoms, h) ← flattenOnto e []
  let hFin ← mkAppM ``flatten_finish #[h]
  return (atoms, hFin)

/-- Reify a `List Expr` of atoms back into clean `∗`-separated `PProp` (no trailing `∗ pemp`),
returning `(cleanExpr, h : psepList xs ⊣⊢ cleanExpr)`. -/
def reifyClean : List Expr → MetaM (Expr × Expr)
  | [] => return (mkConst ``pemp, mkApp (mkConst ``Equiv.refl) (mkConst ``pemp))
  | [a] => return (a, mkApp (mkConst ``psepList_singleton) a)
  | a :: rest => do
    let (rExpr, hRest) ← reifyClean rest
    let h ← mkAppM ``reify_cons_step #[a, hRest]
    return (mkSepExpr a rExpr, h)

/-- Extract element at index `i` from `xs`, returning `(elem, xsWithoutI, h : psepList xs ⊣⊢ elem ∗ psepList xsWithoutI)`. -/
def extractAt : List Expr → Nat → MetaM (Expr × List Expr × Expr)
  | [], _ => throwError "pcm solver: internal error: extractAt out of bounds"
  | x :: rest, 0 => do
    let restList ← mkPPropList rest
    return (x, rest, mkApp2 (mkConst ``extract_head_step) x restList)
  | hd :: rest, i + 1 => do
    let (x, rest', hSub) ← extractAt rest i
    let h ← mkAppM ``extract_cons_at #[hd, hSub]
    return (x, hd :: rest', h)

/-- Check if two `Expr`s are defEq without mutating outer metavariables. -/
def isDefEqNoAssign (a b : Expr) : MetaM Bool :=
  withNewMCtxDepth <| isDefEq a b

/-- Descriptor of a fraction-bearing spatial atom: head name, arity, fraction argument index,
and the `*_frac_half` / `*_frac_split` / `*_frac_add` theorem names. -/
private structure FracAtomKind where
  headName  : Name
  arity     : Nat
  fracIdx   : Nat
  halfThm   : Name
  splitThm  : Name
  addThm    : Name

private def fracAtomKinds : List FracAtomKind :=
  [ { headName := ``PointsToRaw,  arity := 4, fracIdx := 2,
      halfThm := ``PointsToRaw_frac_half, splitThm := ``PointsToRaw_frac_split, addThm := ``PointsToRaw_frac_add },
    { headName := ``PointsTo,     arity := 6, fracIdx := 3,
      halfThm := ``PointsTo_frac_half,    splitThm := ``PointsTo_frac_split,    addThm := ``PointsTo_frac_add },
    { headName := ``ArrayAt,      arity := 6, fracIdx := 3,
      halfThm := ``ArrayAt_frac_half,     splitThm := ``ArrayAt_frac_split,     addThm := ``ArrayAt_frac_add },
    { headName := ``StructFields, arity := 5, fracIdx := 3,
      halfThm := ``StructFields_frac_half, splitThm := ``StructFields_frac_split, addThm := ``StructFields_frac_add },
    { headName := ``UninitFrac,   arity := 4, fracIdx := 2,
      halfThm := ``UninitFrac_frac_half,  splitThm := ``UninitFrac_frac_split,  addThm := ``UninitFrac_frac_add } ]

private def matchFracHead (e : Expr) : Option (FracAtomKind × Array Expr) :=
  fracAtomKinds.findSome? fun k =>
    if e.isAppOfArity k.headName k.arity then
      some (k, e.getAppArgs)
    else none

private def sameNonFracArgs (k : FracAtomKind) (a1 a2 : Array Expr) : MetaM Bool := do
  for idx in [:k.arity] do
    if idx != k.fracIdx then
      if !(← isDefEqNoAssign a1[idx]! a2[idx]!) then
        return false
  return true

/-- Try to fractionally split `lhsAtom` to satisfy `rhsAtom`:
returns `some (remAtom, hSplit : lhsAtom ⊢ rhsAtom ∗ remAtom)`. -/
def trySplitFrac (lhsAtom rhsAtom : Expr) : MetaM (Option (Expr × Expr)) := do
  let lhsAtom ← instantiateMVars lhsAtom
  let rhsAtom ← instantiateMVars rhsAtom
  let some (kL, argsL) := matchFracHead lhsAtom | return none
  let some (kR, argsR) := matchFracHead rhsAtom | return none
  if kL.headName != kR.headName then return none
  if !(← sameNonFracArgs kL argsL argsR) then return none
  let qL := argsL[kL.fracIdx]!
  let qR := argsR[kL.fracIdx]!
  let fullE := mkConst ``Frac.full
  let halfE := mkConst ``Frac.half
  -- Build non-fraction argument array for `*_frac_half`
  let mut nonFracArgs : Array Expr := #[]
  for idx in [:kL.arity] do
    if idx != kL.fracIdx then
      nonFracArgs := nonFracArgs.push argsL[idx]!
  -- Case 1: `full ⊢ half ∗ half`
  if (← isDefEqNoAssign qL fullE) && (← isDefEqNoAssign qR halfE) then
    let hEqv := mkAppN (mkConst kL.halfThm) nonFracArgs
    let hSplit ← mkAppM ``Equiv.mp #[hEqv]
    return some (rhsAtom, hSplit)
  -- Case 2: `q ⊢ (split q).1 ∗ (split q).2` (note `(split q).1 = (split q).2 = halfOf q`)
  let splitQ := mkApp (mkConst ``Frac.split) qL
  let half1 ← mkAppM ``Prod.fst #[splitQ]
  let half2 ← mkAppM ``Prod.snd #[splitQ]
  if (← isDefEqNoAssign qR half1) || (← isDefEqNoAssign qR half2) then
    -- `*_frac_split` argument order: check `PointsToRaw`/`UninitFrac` vs `PointsTo`/`ArrayAt`/`StructFields`
    let splitArgs : Array Expr :=
      if kL.headName == ``PointsToRaw then #[argsL[0]!, argsL[1]!, qL, argsL[3]!]
      else if kL.headName == ``UninitFrac then #[argsL[0]!, argsL[1]!, qL, argsL[3]!]
      else if kL.headName == ``PointsTo then #[argsL[0]!, argsL[1]!, argsL[2]!, qL, argsL[4]!, argsL[5]!]
      else if kL.headName == ``ArrayAt then #[argsL[0]!, argsL[1]!, argsL[2]!, qL, argsL[4]!, argsL[5]!]
      else #[argsL[0]!, argsL[1]!, argsL[2]!, qL, argsL[4]!]
    let hEqv := mkAppN (mkConst kL.splitThm) splitArgs
    let hSplit ← mkAppM ``Equiv.mp #[hEqv]
    let remArgs := argsL.set! kL.fracIdx half2
    let remAtom := mkAppN (mkConst kL.headName) remArgs
    return some (remAtom, hSplit)
  return none

/-- Try to merge two matching `Frac.half` atoms in `ls` to satisfy a `Frac.full` `rhsAtom`:
returns `some (lsRest, hStep : psepList ls ⊢ rhsAtom ∗ psepList lsRest)`. -/
def tryMergeFrac (ls : List Expr) (rhsAtom : Expr) : MetaM (Option (List Expr × Expr)) := do
  let rhsAtom ← instantiateMVars rhsAtom
  let some (kR, argsR) := matchFracHead rhsAtom | return none
  let qR := argsR[kR.fracIdx]!
  if !(← isDefEqNoAssign qR (mkConst ``Frac.full)) then return none
  let halfAtom := mkAppN (mkConst kR.headName) (argsR.set! kR.fracIdx (mkConst ``Frac.half))
  -- Find two distinct indices in `ls` matching `halfAtom`
  let mut idx1? : Option Nat := none
  let mut idx2? : Option Nat := none
  for idx in [:ls.length] do
    if ← isDefEqNoAssign ls[idx]! halfAtom then
      match idx1? with
      | none => idx1? := some idx
      | some _ => idx2? := some idx; break
  let some i1 := idx1? | return none
  let some i2 := idx2? | return none
  -- Extract `i1`, then extract `i2 - 1`
  let (_, ls1, hExt1) ← extractAt ls i1
  let (_, ls2, hExt2) ← extractAt ls1 (i2 - 1)
  -- `psepList ls ⊣⊢ halfAtom ∗ psepList ls1 ⊣⊢ halfAtom ∗ (halfAtom ∗ psepList ls2)`
  let hExt12 ← mkAppM ``Equiv.trans #[hExt1, ← mkAppM ``psep_congr #[mkApp (mkConst ``Equiv.refl) halfAtom, hExt2]]
  let mut nonFracArgs : Array Expr := #[]
  for idx in [:kR.arity] do
    if idx != kR.fracIdx then
      nonFracArgs := nonFracArgs.push argsR[idx]!
  let hEqv := mkAppN (mkConst kR.halfThm) nonFracArgs
  let hMerge ← mkAppM ``Equiv.mpr #[hEqv]
  let ls2List ← mkPPropList ls2
  let hMergeStep ← mkAppM ``merge_extract_step #[hMerge, ls2List]
  let hStep ← mkAppM ``entails_of_equiv_left #[hExt12, hMergeStep]
  return some (ls2, hStep)

/-- Deduplicate any identical `BlockInfo b bm` pairs in `ls`, returning
`(ls', h : psepList ls ⊢ psepList ls')`. -/
partial def dedupBlockInfo (ls : List Expr) : MetaM (List Expr × Expr) := do
  -- Search for two indices `i < j` with identical `BlockInfo b bm`
  let mut pair? : Option (Nat × Nat) := none
  for i in [:ls.length] do
    let li ← instantiateMVars ls[i]!
    if li.isAppOfArity ``BlockInfo 2 then
      for j in [i + 1 : ls.length] do
        if ← isDefEqNoAssign li ls[j]! then
          pair? := some (i, j)
          break
    if pair?.isSome then break
  match pair? with
  | none =>
    let lsSep ← mkSepListExpr ls
    return (ls, mkApp (mkConst ``Entails.refl) lsSep)
  | some (i, j) =>
    let (bi, ls1, hExt1) ← extractAt ls i
    let (_, ls2, hExt2) ← extractAt ls1 (j - 1)
    let hExt12 ← mkAppM ``Equiv.trans #[hExt1, ← mkAppM ``psep_congr #[mkApp (mkConst ``Equiv.refl) bi, hExt2]]
    let b := bi.appFn!.appArg!
    let bm := bi.appArg!
    let ls2List ← mkPPropList ls2
    let hDedup := mkApp3 (mkConst ``dedup_blockInfo_step) b bm ls2List
    let hOne ← mkAppM ``entails_of_equiv_left #[hExt12, hDedup]
    let (lsFinal, hRest) ← dedupBlockInfo (bi :: ls2)
    let hAll ← mkAppM ``Entails.trans #[hOne, hRest]
    return (lsFinal, hAll)

/-- Match a single RHS atom `r` against LHS atom list `ls`, returning
`some (lsAfter, h : psepList ls ⊢ r ∗ psepList lsAfter)`.
If `keepDup = true` and the matched atom has a `Duplicable` instance, a copy is retained in `lsAfter`. -/
def matchOneAtom (ls : List Expr) (r : Expr) (keepDup : Bool) (allowUnify : Bool := false) :
    MetaM (Option (List Expr × Expr)) := do
  let r ← instantiateMVars r
  -- Pass 1: Exact defEq match (no outer mvar assignment)
  for idx in [:ls.length] do
    if ← isDefEqNoAssign ls[idx]! r then
      let (l, rest, hExt) ← extractAt ls idx
      if keepDup then
        let dupInst? ← synthInstance? (mkApp (mkConst ``Duplicable) l)
        if let some _ := dupInst? then
          let hDup ← mkAppM ``dup_extract_step #[l, ← mkPPropList rest]
          let hStep ← mkAppM ``entails_of_equiv_left #[hExt, hDup]
          return some (l :: rest, hStep)
      let hStep ← mkAppM ``Equiv.mp #[hExt]
      return some (rest, hStep)
  -- Pass 2: Fractional splitting (`full` → `half ∗ half`, or `q` → `split q`)
  for idx in [:ls.length] do
    if let some (remAtom, hSplit) ← trySplitFrac ls[idx]! r then
      let (_, rest, hExt) ← extractAt ls idx
      let hSplitStep ← mkAppM ``split_extract_step #[hSplit, ← mkPPropList rest]
      let hStep ← mkAppM ``entails_of_equiv_left #[hExt, hSplitStep]
      return some (remAtom :: rest, hStep)
  -- Pass 3: Fractional merging (`half ∗ half` → `full`)
  if let some res ← tryMergeFrac ls r then
    return some res
  -- Pass 4: Optional unifying match (for schematic RHS atoms containing mvars)
  if allowUnify then
    for idx in [:ls.length] do
      if ← isDefEq ls[idx]! r then
        let (l, rest, hExt) ← extractAt ls idx
        if keepDup then
          let dupInst? ← synthInstance? (mkApp (mkConst ``Duplicable) l)
          if let some _ := dupInst? then
            let hDup ← mkAppM ``dup_extract_step #[l, ← mkPPropList rest]
            let hStep ← mkAppM ``entails_of_equiv_left #[hExt, hDup]
            return some (l :: rest, hStep)
        let hStep ← mkAppM ``Equiv.mp #[hExt]
        return some (rest, hStep)
  return none

/-- Check whether `r` also occurs in `rs` after index `rIdx`. -/
private def occursLater (rs : List Expr) (rIdx : Nat) (r : Expr) : MetaM Bool := do
  for j in [rIdx + 1 : rs.length] do
    if ← isDefEqNoAssign rs[j]! r then
      return true
  return false

/-- Core AC cancellation loop on `psepList ls ⊢ psepList rs`.
Returns `(lsRem, rsRem, buildProof)` where `buildProof` maps a proof of
`psepList lsRem ⊢ psepList rsRem` to a proof of `psepList ls ⊢ psepList rs`. -/
partial def cancelLoop (ls rs : List Expr) (rIdx : Nat) :
    MetaM (List Expr × List Expr × (Expr → MetaM Expr)) := do
  if rIdx ≥ rs.length then
    return (ls, rs, fun h => pure h)
  let r := rs[rIdx]!
  let dupNeeded ← occursLater rs rIdx r
  match ← matchOneAtom ls r dupNeeded (allowUnify := false) with
  | some (lsAfter, hMatch) =>
    let (_, rsAfter, hExtR) ← extractAt rs rIdx
    let (lsRem, rsRem, k) ← cancelLoop lsAfter rsAfter rIdx
    let build := fun hRem => do
      let hRest ← k hRem
      mkAppM ``cancel_step_matched #[hExtR, hMatch, hRest]
    return (lsRem, rsRem, build)
  | none =>
    cancelLoop ls rs (rIdx + 1)

/-- Core frame extraction loop: given `ls` and required footprint `qs`, matches every
atom in `qs` (preserving `Duplicable` atoms in the frame and splitting fractions on demand),
returning `(remAtoms, h : psepList ls ⊢ psepList qs ∗ psepList remAtoms)`. -/
def frameExtractAll (ls : List Expr) : List Expr → MetaM (List Expr × Expr)
  | [] => do
    let h := mkApp (mkConst ``frame_base_step) (← mkPPropList ls)
    return (ls, h)
  | q :: qs => do
    match ← matchOneAtom ls q (keepDup := true) (allowUnify := true) with
    | none =>
      throwError "pcm_frame: could not match required atom\n  {q}\nin available heap atoms ({ls.length} atoms)"
    | some (lsAfter, hStep) =>
      let (rem, hRec) ← frameExtractAll lsAfter qs
      let h ← mkAppM ``frame_cons_step #[hStep, hRec]
      return (rem, h)

/-- Run AC cancellation on an `Entails P Q` goal. -/
def runCancelOnEntails (mvarId : MVarId) : MetaM (List MVarId) := mvarId.withContext do
  let target ← instantiateMVars (← mvarId.getType)
  unless target.isAppOfArity ``Entails 2 do
    throwError "pcm_cancel: expected goal of the form `P ⊢ Q`, got:\n  {target}"
  let lhs := target.appFn!.appArg!
  let rhs := target.appArg!
  let (ls0, hL) ← flatten lhs
  let (rs0, hR) ← flatten rhs
  let (ls1, hDedup) ← dedupBlockInfo ls0
  let (lsRem, rsRem, build) ← cancelLoop ls1 rs0 0
  if lsRem.isEmpty && rsRem.isEmpty then
    let hEmp := mkApp (mkConst ``Entails.refl) (mkConst ``pemp)
    let hCore ← build hEmp
    let hLAll ← mkAppM ``Entails.trans #[← mkAppM ``Equiv.mp #[hL], hDedup]
    let hFull ← mkAppM ``Entails.trans #[hLAll, ← mkAppM ``Entails.trans #[hCore, ← mkAppM ``Equiv.mpr #[hR]]]
    mvarId.assign hFull
    return []
  else
    let (lClean, hLClean) ← reifyClean lsRem
    let (rClean, hRClean) ← reifyClean rsRem
    let remGoalType := mkApp2 (mkConst ``Entails) lClean rClean
    let remMVar ← mkFreshExprSyntheticOpaqueMVar remGoalType
    let hRemList ← mkAppM ``entails_of_equiv_both #[hLClean, hRClean, remMVar]
    let hCore ← build hRemList
    let hLAll ← mkAppM ``Entails.trans #[← mkAppM ``Equiv.mp #[hL], hDedup]
    let hFull ← mkAppM ``Entails.trans #[hLAll, ← mkAppM ``Entails.trans #[hCore, ← mkAppM ``Equiv.mpr #[hR]]]
    mvarId.assign hFull
    return [remMVar.mvarId!]

/-- Run frame inference on `P ⊢ Q ∗ ?Frame` or `P ⊢ ?Frame ∗ Q`. -/
def runFrameOnEntails (mvarId : MVarId) : MetaM Unit := mvarId.withContext do
  let target ← instantiateMVars (← mvarId.getType)
  unless target.isAppOfArity ``Entails 2 do
    throwError "pcm_frame: expected goal of the form `P ⊢ Q ∗ ?Frame`, got:\n  {target}"
  let lhs := target.appFn!.appArg!
  let rhs ← instantiateMVars target.appArg!
  unless rhs.isAppOfArity ``psep 2 do
    throwError "pcm_frame: expected RHS of the form `Q ∗ ?Frame` or `?Frame ∗ Q`, got:\n  {rhs}"
  let r1 ← instantiateMVars rhs.appFn!.appArg!
  let r2 ← instantiateMVars rhs.appArg!
  let (qExpr, frameMVar, swapped) ←
    if r2.isMVar then pure (r1, r2.mvarId!, false)
    else if r1.isMVar then pure (r2, r1.mvarId!, true)
    else throwError "pcm_frame: neither side of `∗` on RHS is an unassigned frame metavariable:\n  {rhs}"
  let (ls, hP) ← flatten lhs
  let (qs, hQ) ← flatten qExpr
  let (rem, hCore) ← frameExtractAll ls qs
  let (frameExpr, hRem) ← reifyClean rem
  frameMVar.assign frameExpr
  let hMain ← mkAppM ``frame_finish #[hP, hQ, hCore, hRem]
  let hFinal ← if swapped then mkAppM ``frame_comm_finish #[hMain] else pure hMain
  mvarId.assign hFinal

end Solver

/-! ## User-Facing Tactics (`pcm_cancel`, `pcm_frame`, `pcm_pure`) -/

/-- AC spatial entailment canceler for `SepLogic.PCM`.
Handles `P ⊢ Q`, `P ⊣⊢ Q`, and `PCMSt m Q F` (matching a `PCMSt m P F` hypothesis in context),
with arbitrary heap sizes (no 16-atom cliff), duplicable `BlockInfo`, and fractional splitting/merging. -/
elab "pcm_cancel" : tactic => do
  let mvarId ← getMainGoal
  mvarId.withContext do
    let target ← instantiateMVars (← mvarId.getType)
    if target.isAppOfArity ``Equiv 2 then
      evalTactic (← `(tactic| apply SepLogic.PCM.Equiv.of_entails))
      let goals ← getGoals
      let mut nextGoals : List MVarId := []
      for g in goals do
        nextGoals := nextGoals ++ (← Solver.runCancelOnEntails g)
      setGoals nextGoals
    else if target.isAppOfArity ``Entails 2 then
      let rem ← Solver.runCancelOnEntails mvarId
      replaceMainGoal rem
    else if target.isAppOfArity ``PCMSt 3 then
      let mExpr := target.appFn!.appFn!.appArg!
      let qExpr := target.appFn!.appArg!
      let fExpr := target.appArg!
      let lctx ← getLCtx
      let mut candidates : List LocalDecl := []
      for decl in lctx do
        if !decl.isImplementationDetail then
          let ty ← instantiateMVars decl.type
          if ty.isAppOfArity ``PCMSt 3 then
            if (← Solver.isDefEqNoAssign ty.appFn!.appFn!.appArg! mExpr) &&
               (← Solver.isDefEqNoAssign ty.appArg! fExpr) then
              candidates := decl :: candidates
      if candidates.isEmpty then
        throwError "pcm_cancel: no matching `PCMSt` hypothesis found in context for:\n  {target}"
      let mut solved := false
      let mut lastErr : Option Exception := none
      for decl in candidates do
        let st ← saveState
        try
          let hConseq ← mkAppOptM ``PCMSt.conseq #[none, none, some qExpr, none, some decl.toExpr]
          let newGoals ← mvarId.apply hConseq
          let mut nextGoals : List MVarId := []
          for g in newGoals do
            if !(← g.isAssigned) then
              nextGoals := nextGoals ++ (← Solver.runCancelOnEntails g)
          if nextGoals.isEmpty then
            setGoals []
            solved := true
            break
          else if candidates.length == 1 then
            setGoals nextGoals
            solved := true
            break
          else
            restoreState st
        catch e =>
          lastErr := some e
          restoreState st
      if !solved then
        match lastErr with
        | some e => throw e
        | none =>
          -- Fallback to most recent candidate and leave its reduced subgoal
          let decl := candidates.head!
          let hConseq ← mkAppOptM ``PCMSt.conseq #[none, none, some qExpr, none, some decl.toExpr]
          let newGoals ← mvarId.apply hConseq
          let mut nextGoals : List MVarId := []
          for g in newGoals do
            if !(← g.isAssigned) then
              nextGoals := nextGoals ++ (← Solver.runCancelOnEntails g)
          setGoals nextGoals
    else
      throwError "pcm_cancel: expected `P ⊢ Q`, `P ⊣⊢ Q`, or `PCMSt`, got:\n  {target}"

private partial def evalPcmFrame : TacticM Unit := do
  let mvarId ← getMainGoal
  let target ← mvarId.withContext do instantiateMVars (← mvarId.getType)
  if target.isAppOfArity ``Exists 2 then
    let subGoals ← mvarId.withContext do
      let ty := target.appFn!.appArg!
      let pred := target.appArg!
      let u ← getLevel ty
      let frameMVar ← mkFreshExprMVar (some ty)
      let hIntro := mkApp3 (mkConst ``Exists.intro [u]) ty pred frameMVar
      mvarId.apply hIntro
    -- Keep only the body goal; `frameMVar` will be assigned when framing the body
    setGoals [subGoals.head!]
    evalPcmFrame
  else if target.isAppOfArity ``Entails 2 then
    Solver.runFrameOnEntails mvarId
    replaceMainGoal []
  else if target.isAppOfArity ``PCMSt 3 then
    mvarId.withContext do
      let mExpr := target.appFn!.appFn!.appArg!
      let qExpr := target.appFn!.appArg!
      let fExpr := target.appArg!
      let lctx ← getLCtx
      let mut candidates : List LocalDecl := []
      for decl in lctx do
        if !decl.isImplementationDetail then
          let ty ← instantiateMVars decl.type
          if ty.isAppOfArity ``PCMSt 3 then
            if (← Solver.isDefEqNoAssign ty.appFn!.appFn!.appArg! mExpr) &&
               (← Solver.isDefEqNoAssign ty.appArg! fExpr) then
              candidates := decl :: candidates
      if candidates.isEmpty then
        throwError "pcm_frame: no matching `PCMSt` hypothesis found in context for:\n  {target}"
      let mut solved := false
      let mut lastErr : Option Exception := none
      for decl in candidates do
        let st ← saveState
        try
          let hConseq ← mkAppOptM ``PCMSt.conseq #[none, none, some qExpr, none, some decl.toExpr]
          let subGoals ← mvarId.apply hConseq
          for g in subGoals do
            if !(← g.isAssigned) then
              Solver.runFrameOnEntails g
          solved := true
          break
        catch e =>
          lastErr := some e
          restoreState st
      if !solved then
        match lastErr with
        | some e => throw e
        | none => throwError "pcm_frame: could not frame goal from any `PCMSt` hypothesis"
    replaceMainGoal []
  else
    throwError "pcm_frame: expected `P ⊢ Q ∗ ?Frame`, `∃ Frame, ...`, or `PCMSt`, got:\n  {target}"

/-- Automated spatial frame inference tactic for `SepLogic.PCM`.
Handles:
- `P ⊢ Q ∗ ?Frame` (and `P ⊢ ?Frame ∗ Q`),
- `∃ Frame, P ⊢ Q ∗ Frame` (instantiates `Frame` with the exact remaining atoms),
- `PCMSt m (Q ∗ ?Frame) F` (matching a `PCMSt m P F` hypothesis in context),
- `∃ Frame, PCMSt m (Q ∗ Frame) F` (matching a `PCMSt m P F` hypothesis in context).
Preserves duplicable `BlockInfo` atoms in `?Frame` and splits `Frac.full` into `Frac.half` on demand. -/
elab "pcm_frame" : tactic => evalPcmFrame

/-- Pure VC solver backend for `SepLogic.PCM`:
strips leading `pemp ⊢ ⌜p⌝` when present, then discharges pure obligations via
`assumption` / `rfl` / `decide` / `omega`, falling back to Lean 4.36's `grind`
and `bv_decide` (for pure `BitVec` goals). -/
macro "pcm_pure" : tactic =>
  `(tactic| (
    try apply SepLogic.PCM.ppure_intro
    first
      | assumption
      | rfl
      | decide
      | omega
      | grind
      | bv_decide))

end SepLogic.PCM
