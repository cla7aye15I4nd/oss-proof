import SepLogic.PCM.AutoSegment
import C99.DSL

/-!
# Tests for `SepLogic.PCM.Segment` and `SepLogic.PCM.AutoSegment`

One struct of eight fields and a few functions over it, each proved in a way that the
path-by-path stepper cannot afford or cannot express:

1. `pick`: eight consecutive `if`s (256 paths), proved by `pcm_big` with eight joins.
   `mask`: `if` / `else if` chains that or bits into a local, the shape of a parser of flag
   characters: joins inside the branches of other joins.
2. `guard`: early `return`s, which leave their `if` without being merged, followed by a join.
3. `choose`: a pointer that differs between the merged paths; the dereference after the join
   is stuck until the join is opened again, which `pcm_big` does by itself.
4. Segments stated on their own (`SegValid`): proved by `pcm_seg`, used by `pcm_cut`, composed
   by `SegValid.append`, and *assumed*: a function proved relative to a segment hypothesis.
5. A segment with an abnormal exit (`return`), used with `pcm_cut` and `pcm_exit_cases`.
6. `pcm_big with tac`: a goal the stepper cannot advance is handed to `tac`, and the run
   resumes inside the same joins. `pcm_run` (6b to 6e): a pointer that may be `NULL`, signed
   arithmetic defined because of a guard, calls of proved callees, and cells handed over
   without their value. `pcm_explore` (6f): arithmetic that needs a precondition.
-/

set_option maxRecDepth 100000

namespace SepLogic.PCM.SegmentTests

open Machine C99 C99.Sem C99.Spec C99.DSL SepLogic.PCM

def sQ : TagDef :=
  .structDef
    [ ("f0", .int .u64), ("f1", .int .u64), ("f2", .int .u64), ("f3", .int .u64)
    , ("f4", .int .u64), ("f5", .int .u64), ("f6", .int .u64), ("f7", .int .u64) ]

/-- `if (a == i) x = r->f<i>;` -/
def pickStmt (i : Nat) (fld : String) : CStmt :=
  .ifStmt (.binary .eq (.var "a") (.lit i .u64))
    (.expr (.assign .eq (.var "x") (.arrow (.var "r") fld))) none

def qPtr : CTy := .ptr (.structTy "q_s")

def fnPick : FnDef :=
  { name := "pick"
    retTy := .int .u64
    params := [{ name := "r", ty := qPtr }, { name := "a", ty := .int .u64 }]
    body := .block
      [ .decl { name := "x", ty := .int .u64, init? := some (.expr (.lit 0 .u64)) }
      , .ifStmt (.binary .eq (.var "a") (.lit 0 .u64))
          (.expr (.assign .eq (.var "x") (.arrow (.var "r") "f0"))) none
      , .ifStmt (.binary .eq (.var "a") (.lit 1 .u64))
          (.expr (.assign .eq (.var "x") (.arrow (.var "r") "f1"))) none
      , .ifStmt (.binary .eq (.var "a") (.lit 2 .u64))
          (.expr (.assign .eq (.var "x") (.arrow (.var "r") "f2"))) none
      , .ifStmt (.binary .eq (.var "a") (.lit 3 .u64))
          (.expr (.assign .eq (.var "x") (.arrow (.var "r") "f3"))) none
      , .ifStmt (.binary .eq (.var "a") (.lit 4 .u64))
          (.expr (.assign .eq (.var "x") (.arrow (.var "r") "f4"))) none
      , .ifStmt (.binary .eq (.var "a") (.lit 5 .u64))
          (.expr (.assign .eq (.var "x") (.arrow (.var "r") "f5"))) none
      , .ifStmt (.binary .eq (.var "a") (.lit 6 .u64))
          (.expr (.assign .eq (.var "x") (.arrow (.var "r") "f6"))) none
      , .ifStmt (.binary .eq (.var "a") (.lit 7 .u64))
          (.expr (.assign .eq (.var "x") (.arrow (.var "r") "f7"))) none
      , .returnStmt (some (.var "x")) ] }

/-- Two early returns, then a read and a conditional read. -/
def fnGuard : FnDef :=
  { name := "guard"
    retTy := .int .u64
    params := [{ name := "r", ty := qPtr }, { name := "a", ty := .int .u64 }]
    body := .block
      [ .ifStmt (.binary .eq (.var "a") (.lit 0 .u64)) (.returnStmt (some (.lit 1 .u64))) none
      , .ifStmt (.binary .eq (.var "a") (.lit 1 .u64)) (.returnStmt (some (.lit 2 .u64))) none
      , .decl { name := "x", ty := .int .u64, init? := some (.expr (.arrow (.var "r") "f0")) }
      , .ifStmt (.binary .eq (.var "a") (.lit 2 .u64))
          (.expr (.assign .eq (.var "x") (.arrow (.var "r") "f1"))) none
      , .returnStmt (some (.var "x")) ] }

/-- A pointer to one of two fields, chosen by `a`, then read. -/
def fnChoose : FnDef :=
  { name := "choose"
    retTy := .int .u64
    params := [{ name := "r", ty := qPtr }, { name := "a", ty := .int .u64 }]
    body := .block
      [ .decl { name := "p", ty := .ptr (.int .u64)
                init? := some (.expr (.addrOf (.arrow (.var "r") "f0"))) }
      , .ifStmt (.binary .eq (.var "a") (.lit 1 .u64))
          (.expr (.assign .eq (.var "p") (.addrOf (.arrow (.var "r") "f1")))) none
      , .returnStmt (some (.deref (.var "p"))) ] }

/-- Two conditional reads; proved from segments in section 4. -/
def fnPick2 : FnDef :=
  { name := "pick2"
    retTy := .int .u64
    params := [{ name := "r", ty := qPtr }, { name := "a", ty := .int .u64 }]
    body := .block
      [ .decl { name := "x", ty := .int .u64, init? := some (.expr (.lit 0 .u64)) }
      , pickStmt 0 "f0"
      , pickStmt 1 "f1"
      , .returnStmt (some (.var "x")) ] }

/-- `if` / `else if` chains that set bits of a local: a join inside a branch of another join,
and a value one path leaves as it was initialised while another computes it. -/
def fnMask : FnDef :=
  { name := "mask"
    retTy := .int .u32
    params := [{ name := "r", ty := qPtr }, { name := "a", ty := .int .u64 }]
    body := .block
      [ .decl { name := "x", ty := .int .u32, init? := some (.expr (.lit 0)) }
      , .ifStmt (.binary .eq (.var "a") (.lit 1 .u64))
          (.expr (.assign .orEq (.var "x") (.lit 4)))
          (some (.ifStmt (.binary .ne (.var "a") (.lit 0 .u64))
            (.expr (.assign .orEq (.var "x") (.lit 8))) none))
      , .ifStmt (.binary .eq (.var "a") (.lit 2 .u64))
          (.expr (.assign .orEq (.var "x") (.lit 16)))
          (some (.ifStmt (.binary .eq (.var "a") (.lit 3 .u64))
            (.block [ .expr (.assign .orEq (.var "x") (.lit 16))
                    , .expr (.assign .orEq (.var "x") (.lit 32)) ])
            (some (.ifStmt (.binary .ne (.var "a") (.lit 0 .u64))
              (.expr (.assign .orEq (.var "x") (.lit 8))) none))))
      , .returnStmt (some (.var "x")) ] }

/-- A reader that accepts `NULL`. -/
def fnOpt : FnDef :=
  { name := "opt"
    retTy := .int .u64
    params := [{ name := "r", ty := qPtr }, { name := "a", ty := .int .u64 }]
    body := .block
      [ .ifStmt (.unary .logNot (.var "r")) (.returnStmt (some (.lit 0 .u64))) none
      , .returnStmt (some (.arrow (.var "r") "f0")) ] }

/-- Signed arithmetic that is defined only because of the tests in front of it. -/
def fnScale : FnDef :=
  { name := "scale"
    retTy := .int .i64
    params := [{ name := "r", ty := qPtr }, { name := "a", ty := .int .i64 }]
    body := .block
      [ .ifStmt (.binary .lt (.var "a") (.lit 1 .i64)) (.returnStmt (some (.lit 0 .i64))) none
      , .ifStmt (.binary .ge (.var "a") (.lit 1000 .i64))
          (.returnStmt (some (.binary .div (.lit 7 .i64)
            (.binary .div (.var "a") (.lit 1000 .i64))))) none
      , .returnStmt (some (.binary .mul (.var "a") (.lit 1000 .i64))) ] }

/-- Two callees and a caller: a call in a declaration, a call in a branch, a call after the
join. -/
def fnMin2 : FnDef :=
  { name := "min2"
    retTy := .int .u64
    params := [{ name := "a", ty := .int .u64 }, { name := "b", ty := .int .u64 }]
    body := .block
      [ .ifStmt (.binary .lt (.var "a") (.var "b")) (.returnStmt (some (.var "a"))) none
      , .returnStmt (some (.var "b")) ] }

def fnGet0 : FnDef :=
  { name := "get0"
    retTy := .int .u64
    params := [{ name := "r", ty := qPtr }]
    body := .block [ .returnStmt (some (.arrow (.var "r") "f0")) ] }

def fnUse : FnDef :=
  { name := "use"
    retTy := .int .u64
    params := [{ name := "r", ty := qPtr }, { name := "a", ty := .int .u64 }]
    body := .block
      [ .decl { name := "x", ty := .int .u64,
                init? := some (.expr (.call (.var "get0") [.var "r"])) }
      , .ifStmt (.binary .lt (.var "a") (.var "x"))
          (.expr (.assign .eq (.var "x")
            (.call (.var "min2") [.var "x", .arrow (.var "r") "f1"]))) none
      , .returnStmt (some (.call (.var "min2") [.var "x", .var "a"])) ] }

/-- A writer: one field always, another on one path only. -/
def fnSet0 : FnDef :=
  { name := "set0"
    retTy := .void
    params := [{ name := "r", ty := qPtr }, { name := "a", ty := .int .u64 }]
    body := .block
      [ .expr (.assign .eq (.arrow (.var "r") "f0") (.var "a"))
      , .ifStmt (.binary .lt (.var "a") (.lit 5 .u64))
          (.expr (.assign .eq (.arrow (.var "r") "f1") (.var "a"))) none ] }

/-- A caller that has written one of the fields before it calls the writer. -/
def fnInit : FnDef :=
  { name := "init"
    retTy := .int .u64
    params := [{ name := "r", ty := qPtr }, { name := "a", ty := .int .u64 }]
    body := .block
      [ .expr (.assign .eq (.arrow (.var "r") "f1") (.var "a"))
      , .expr (.call (.var "set0") [.var "r", .var "a"])
      , .returnStmt (some (.var "a")) ] }

/-- `if (a < 0) return 0; return a * 1000;` -/
def fnKilo : FnDef :=
  { name := "kilo"
    retTy := .int .i64
    params := [{ name := "a", ty := .int .i64 }]
    body := .block
      [ .ifStmt (.binary .lt (.var "a") (.lit 0 .i64)) (.returnStmt (some (.lit 0 .i64))) none
      , .returnStmt (some (.binary .mul (.var "a") (.lit 1000 .i64))) ] }

def prog : Prog :=
  { tags := [("q_s", sQ)], globals := [], globalEnv := []
    fnProtos := fun s => match s with
      | "pick" => some (.int .u64, [qPtr, .int .u64], false)
      | "guard" => some (.int .u64, [qPtr, .int .u64], false)
      | "choose" => some (.int .u64, [qPtr, .int .u64], false)
      | "pick2" => some (.int .u64, [qPtr, .int .u64], false)
      | "mask" => some (.int .u32, [qPtr, .int .u64], false)
      | "opt" => some (.int .u64, [qPtr, .int .u64], false)
      | "scale" => some (.int .i64, [qPtr, .int .i64], false)
      | "min2" => some (.int .u64, [.int .u64, .int .u64], false)
      | "get0" => some (.int .u64, [qPtr], false)
      | "use" => some (.int .u64, [qPtr, .int .u64], false)
      | "set0" => some (.void, [qPtr, .int .u64], false)
      | "init" => some (.int .u64, [qPtr, .int .u64], false)
      | "kilo" => some (.int .i64, [.int .i64], false)
      | _ => none
    fns := fun s => match s with
      | "pick" => some fnPick
      | "guard" => some fnGuard
      | "choose" => some fnChoose
      | "pick2" => some fnPick2
      | "mask" => some fnMask
      | "opt" => some fnOpt
      | "scale" => some fnScale
      | "min2" => some fnMin2
      | "get0" => some fnGet0
      | "use" => some fnUse
      | "set0" => some fnSet0
      | "init" => some fnInit
      | "kilo" => some fnKilo
      | _ => none
    fnStatics := fun _ => [] }

derive_c_layout layoutQ in prog.tags type (.structTy "q_s")

/-- The eight fields, readable with fraction `q`, field `i` holding `vals i`. -/
def Fields (b : BlockId) (o : Nat) (q : Frac) (vals : Nat → Val) : PProp :=
  PointsTo prog.tags b (o + 0) q (.int .u64) (vals 0) ∗
  PointsTo prog.tags b (o + 8) q (.int .u64) (vals 1) ∗
  PointsTo prog.tags b (o + 16) q (.int .u64) (vals 2) ∗
  PointsTo prog.tags b (o + 24) q (.int .u64) (vals 3) ∗
  PointsTo prog.tags b (o + 32) q (.int .u64) (vals 4) ∗
  PointsTo prog.tags b (o + 40) q (.int .u64) (vals 5) ∗
  PointsTo prog.tags b (o + 48) q (.int .u64) (vals 6) ∗
  PointsTo prog.tags b (o + 56) q (.int .u64) (vals 7)

/-- A reader of the struct: the first argument points at offset `o` of block `b`, the struct is
readable there and is returned unchanged. -/
def specReader : PCMFnSpec where
  paramTys := [qPtr, .int .u64]
  retTy := .int .u64
  ghost := BlockId × Nat × Frac × (Nat → Val)
  pre := fun g args =>
    ⌜args.head? = some (.ptr g.1 (Int64.ofInt (g.2.1 : Int))) ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    Fields g.1 g.2.1 g.2.2.1 g.2.2.2
  post := fun g _ rv => ⌜PCMRetCanon (.int .u64) rv⌝ ∗ Fields g.1 g.2.1 g.2.2.1 g.2.2.2

/-! ## 1. Eight consecutive `if`s -/

theorem valid_pick (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid prog cfg ext n "pick" specReader := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  have hfl0 := @layoutQ_field_f0
  have hfl1 := @layoutQ_field_f1
  have hfl2 := @layoutQ_field_f2
  have hfl3 := @layoutQ_field_f3
  have hfl4 := @layoutQ_field_f4
  have hfl5 := @layoutQ_field_f5
  have hfl6 := @layoutQ_field_f6
  have hfl7 := @layoutQ_field_f7
  pcm_enter
  rcases _g with ⟨bS, o, q, vals⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  subst heq
  dsimp only [Fields] at _hSt hk hlim
  pcm_big

/-! ## 1b. Nested chains over a local

The shape of a real parser of flag characters: every statement is an `if` / `else if` chain that
ors bits into a local. The inner chains are merged first, then each statement, and the local is
an integer of a known kind after every merge. -/

/-- `specReader` for a function that returns `unsigned int`. -/
def specMask : PCMFnSpec where
  paramTys := [qPtr, .int .u64]
  retTy := .int .u32
  ghost := BlockId × Nat × Frac × (Nat → Val)
  pre := fun g args =>
    ⌜args.head? = some (.ptr g.1 (Int64.ofInt (g.2.1 : Int))) ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    Fields g.1 g.2.1 g.2.2.1 g.2.2.2
  post := fun g _ rv => ⌜PCMRetCanon (.int .u32) rv⌝ ∗ Fields g.1 g.2.1 g.2.2.1 g.2.2.2

theorem valid_mask (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid prog cfg ext n "mask" specMask := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  pcm_enter
  rcases _g with ⟨bS, o, q, vals⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  subst heq
  dsimp only [Fields] at _hSt hk hlim
  pcm_big

/-! ## 2. Early returns -/

theorem valid_guard (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid prog cfg ext n "guard" specReader := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  have hfl0 := @layoutQ_field_f0
  have hfl1 := @layoutQ_field_f1
  pcm_enter
  rcases _g with ⟨bS, o, q, vals⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  subst heq
  dsimp only [Fields] at _hSt hk hlim
  pcm_big

/-! ## 3. A join that has to be opened again -/

theorem valid_choose (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid prog cfg ext n "choose" specReader := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  have hfl0 := @layoutQ_field_f0
  have hfl1 := @layoutQ_field_f1
  pcm_enter
  rcases _g with ⟨bS, o, q, vals⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  subst heq
  dsimp only [Fields] at _hSt hk hlim
  pcm_big

/-! ## 4. Segments stated on their own -/

/-- The environment of `pick2` after its declaration of `x`. -/
abbrev envPick2 (bX bA bR : BlockId) : Env :=
  ("x", bX, .int .u64) :: ("a", bA, .int .u64) :: ("r", bR, qPtr) ::
    (prog.fnStatics "pick2" ++ prog.globalEnv)

/-- What `if (a == i) x = r->f<i>;` needs: the three locals and the one field it may read. -/
abbrev PickPre (bX bA bR bS : BlockId) (o off : Nat) (q : Frac) (xv av fv : Val) : PProp :=
  StackSlot prog.tags bX (.int .u64) xv ∗
  StackSlot prog.tags bA (.int .u64) av ∗
  StackSlot prog.tags bR qPtr (.ptr bS (Int64.ofInt (o : Int))) ∗
  PointsTo prog.tags bS (o + off) q (.int .u64) fv

/-- One conditional read, as a segment: `x` ends with some value, nothing else changes. -/
theorem seg_pick0 (cfg : PointerConfig) (ext : ExtHandler) (bX bA bR bS : BlockId) (o : Nat)
    (q : Frac) (xb ab : BitVec 64) (fv : Val) (hlim : o + 56 < ptrDiffLimit) :
    SegValid prog cfg ext (envPick2 bX bA bR) (pickStmt 0 "f0") []
      (PickPre bX bA bR bS o 0 q (.int .u64 xb) (.int .u64 ab) fv)
      (fun xb' : BitVec 64 => PickPre bX bA bR bS o 0 q (.int .u64 xb') (.int .u64 ab) fv)
      SegExit.never := by
  have hfl0 := @layoutQ_field_f0
  dsimp only [envPick2, pickStmt, PickPre]
  pcm_seg

theorem seg_pick1 (cfg : PointerConfig) (ext : ExtHandler) (bX bA bR bS : BlockId) (o : Nat)
    (q : Frac) (xb ab : BitVec 64) (fv : Val) (hlim : o + 56 < ptrDiffLimit) :
    SegValid prog cfg ext (envPick2 bX bA bR) (pickStmt 1 "f1") []
      (PickPre bX bA bR bS o 8 q (.int .u64 xb) (.int .u64 ab) fv)
      (fun xb' : BitVec 64 => PickPre bX bA bR bS o 8 q (.int .u64 xb') (.int .u64 ab) fv)
      SegExit.never := by
  have hfl1 := @layoutQ_field_f1
  dsimp only [envPick2, pickStmt, PickPre]
  pcm_seg

/-- The statement of a conditional-read segment, for field `fld` at offset `off`. -/
abbrev PickSeg (cfg : PointerConfig) (ext : ExtHandler) (i off : Nat) (fld : String) : Prop :=
  ∀ (bX bA bR bS : BlockId) (o : Nat) (q : Frac) (xb ab : BitVec 64) (fv : Val),
    o + 56 < ptrDiffLimit →
    SegValid prog cfg ext (envPick2 bX bA bR) (pickStmt i fld) []
      (PickPre bX bA bR bS o off q (.int .u64 xb) (.int .u64 ab) fv)
      (fun xb' : BitVec 64 => PickPre bX bA bR bS o off q (.int .u64 xb') (.int .u64 ab) fv)
      SegExit.never

/-- **A function proved relative to its segments.** Nothing is assumed about the two
conditional reads except their triples; the function's own proof only cuts and frames. -/
theorem valid_pick2_of_segs (cfg : PointerConfig) (ext : ExtHandler) (n : Nat)
    (h0 : PickSeg cfg ext 0 0 "f0") (h1 : PickSeg cfg ext 1 8 "f1") :
    PCMFnValid prog cfg ext n "pick2" specReader := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  pcm_enter
  rcases _g with ⟨bS, o, q, vals⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  subst heq
  dsimp only [Fields] at _hSt hk hlim
  pcm_upto_branch
  pcm_cut (h0 _ _ _ bS o q _ _ _ hlim)
  pcm_upto_branch
  pcm_cut (h1 _ _ _ bS o q _ _ _ hlim)
  pcm_big

/-- The same function with the segments proved: no hypothesis is left. -/
theorem valid_pick2 (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid prog cfg ext n "pick2" specReader :=
  valid_pick2_of_segs cfg ext n
    (fun bX bA bR bS o q xb ab fv hlim => seg_pick0 cfg ext bX bA bR bS o q xb ab fv hlim)
    (fun bX bA bR bS o q xb ab fv hlim => seg_pick1 cfg ext bX bA bR bS o q xb ab fv hlim)

/-- Two adjacent segments are one segment. -/
theorem seg_pick0_twice (cfg : PointerConfig) (ext : ExtHandler) (bX bA bR bS : BlockId)
    (o : Nat) (q : Frac) (xb ab : BitVec 64) (fv : Val) (hlim : o + 56 < ptrDiffLimit) :
    SegValid prog cfg ext (envPick2 bX bA bR) (pickStmt 0 "f0") [pickStmt 0 "f0"]
      (PickPre bX bA bR bS o 0 q (.int .u64 xb) (.int .u64 ab) fv)
      (fun xs : BitVec 64 × BitVec 64 =>
        PickPre bX bA bR bS o 0 q (.int .u64 xs.2) (.int .u64 ab) fv)
      SegExit.never :=
  SegValid.append (fun _ _ h => h.elim)
    (seg_pick0 cfg ext bX bA bR bS o q xb ab fv hlim)
    (fun xb' => seg_pick0 cfg ext bX bA bR bS o q xb' ab fv hlim)

/-- A segment keeps what it is not given. -/
theorem seg_pick0_framed (cfg : PointerConfig) (ext : ExtHandler) (bX bA bR bS : BlockId)
    (o : Nat) (q : Frac) (xb ab : BitVec 64) (fv : Val) (hlim : o + 56 < ptrDiffLimit)
    (R : PProp) :
    SegValid prog cfg ext (envPick2 bX bA bR) (pickStmt 0 "f0") []
      (PickPre bX bA bR bS o 0 q (.int .u64 xb) (.int .u64 ab) fv ∗ R)
      (fun xb' : BitVec 64 => PickPre bX bA bR bS o 0 q (.int .u64 xb') (.int .u64 ab) fv ∗ R)
      (SegExit.frame SegExit.never R) :=
  (seg_pick0 cfg ext bX bA bR bS o q xb ab fv hlim).frame R

/-! ## 5. A segment with an abnormal exit -/

abbrev envGuard (bA bR : BlockId) : Env :=
  ("a", bA, .int .u64) :: ("r", bR, qPtr) :: (prog.fnStatics "guard" ++ prog.globalEnv)

/-- `if (a == 0) return 1;`: either falls through with nothing changed, or leaves by `return`
with some value computed. -/
theorem seg_guard0 (cfg : PointerConfig) (ext : ExtHandler) (bA bR : BlockId) (ab : BitVec 64) :
    SegValid prog cfg ext (envGuard bA bR)
      (.ifStmt (.binary .eq (.var "a") (.lit 0 .u64)) (.returnStmt (some (.lit 1 .u64))) none) []
      (StackSlot prog.tags bA (.int .u64) (.int .u64 ab))
      (fun _ : Unit => StackSlot prog.tags bA (.int .u64) (.int .u64 ab))
      (SegExit.retVal (.int .u64) fun _ => StackSlot prog.tags bA (.int .u64) (.int .u64 ab)) := by
  pcm_seg

/-- The same statement, with the returned value known. -/
theorem seg_guard0_val (cfg : PointerConfig) (ext : ExtHandler) (bA bR : BlockId)
    (ab : BitVec 64) :
    SegValid prog cfg ext (envGuard bA bR)
      (.ifStmt (.binary .eq (.var "a") (.lit 0 .u64)) (.returnStmt (some (.lit 1 .u64))) none) []
      (StackSlot prog.tags bA (.int .u64) (.int .u64 ab))
      (fun _ : Unit => StackSlot prog.tags bA (.int .u64) (.int .u64 ab))
      (SegExit.ret (.int .u64 (BitVec.ofInt IntKind.u64.bits 1)) (.int .u64)
        (StackSlot prog.tags bA (.int .u64) (.int .u64 ab))) := by
  pcm_seg

/-- `guard` again, its first statement taken from the segment: one goal for the code after it,
one for the `return` that leaves through it. -/
theorem valid_guard_cut (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid prog cfg ext n "guard" specReader := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  have hfl0 := @layoutQ_field_f0
  have hfl1 := @layoutQ_field_f1
  pcm_enter
  rcases _g with ⟨bS, o, q, vals⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  subst heq
  dsimp only [Fields] at _hSt hk hlim
  pcm_upto_branch
  pcm_cut (seg_guard0_val cfg ext _ _ _)
  · pcm_big
  · pcm_exit_cases
    pcm_big

/-! ## 6. Help where the stepper stops -/

/-- A bound the stepper does not look into. -/
def InBounds (o : Nat) : Prop := o + 56 < ptrDiffLimit

/-- `guard` with the bound hidden behind `InBounds`: the first field access is stuck, the
tactic after `with` supplies the bound, and the run goes on to the join and the end. -/
theorem valid_guard_assisted (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid prog cfg ext n "guard" specReader := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  have hfl0 := @layoutQ_field_f0
  have hfl1 := @layoutQ_field_f1
  pcm_enter
  rcases _g with ⟨bS, o, q, vals⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  subst heq
  dsimp only [Fields] at _hSt hk hlim
  have hpack : InBounds o := hlim
  clear hlim
  pcm_big with
    have hlim : o + 56 < ptrDiffLimit := hpack
    clear hpack

/-! ## 6b. A pointer that may be `NULL`

The specification has two cases, chosen by the ghost value. In each of them one side of
`if (!r)` is impossible; `pcm_run` closes it at the test instead of executing it up to the first
access through `r`, and it closes the side goal of the postcondition that keeps nothing. -/

/-- The argument: `NULL`, or a pointer at offset `o` of block `b`. -/
def optArg : Option (BlockId × Nat) → Val
  | none => .null
  | some (b, o) => .ptr b (Int64.ofInt (o : Int))

/-- What a non-`NULL` argument points at: the first field, readable. -/
def OptOwn (q : Frac) (v : Val) : Option (BlockId × Nat) → PProp
  | none => pemp
  | some (b, o) => PointsTo prog.tags b (o + 0) q (.int .u64) v

def specOpt : PCMFnSpec where
  paramTys := [qPtr, .int .u64]
  retTy := .int .u64
  ghost := Option (BlockId × Nat) × Frac × Val
  pre := fun g args =>
    ⌜args.head? = some (optArg g.1) ∧ ∀ b o, g.1 = some (b, o) → o + 8 < ptrDiffLimit⌝ ∗
    OptOwn g.2.1 g.2.2 g.1
  post := fun _ _ rv => ⌜PCMRetCanon (.int .u64) rv⌝ ∗ (fun _ => True)

theorem valid_opt (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid prog cfg ext n "opt" specOpt := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  have hfl0 := @layoutQ_field_f0
  pcm_enter
  rcases _g with ⟨r, q, v⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  rcases r with _ | ⟨b, o⟩
  · dsimp only [optArg] at heq
    subst heq
    dsimp only [OptOwn] at _hSt hk
    pcm_run
  · have hlim := hlim b o rfl
    dsimp only [optArg] at heq
    subst heq
    dsimp only [OptOwn] at _hSt hk
    pcm_run

/-! ## 6c. Arithmetic that is defined because of a guard

`7 / (a / 1000)` is defined because `a >= 1000`, and `a * 1000` does not overflow because
`1 <= a < 1000`: `pcm_run` proves both from the branch guards (`AutoArith.lean`). -/

def specScale : PCMFnSpec where
  paramTys := [qPtr, .int .i64]
  retTy := .int .i64
  ghost := BlockId × Nat × Frac × (Nat → Val)
  pre := fun g args =>
    ⌜args.head? = some (.ptr g.1 (Int64.ofInt (g.2.1 : Int))) ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    Fields g.1 g.2.1 g.2.2.1 g.2.2.2
  post := fun g _ rv => ⌜PCMRetCanon (.int .i64) rv⌝ ∗ Fields g.1 g.2.1 g.2.2.1 g.2.2.2

theorem valid_scale (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid prog cfg ext n "scale" specScale := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  pcm_enter
  rcases _g with ⟨bS, o, q, vals⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  subst heq
  dsimp only [Fields] at _hSt hk hlim
  pcm_run

/-! ## 6d. Calls

`use` calls `get0` and `min2`. The theorems about the callees are in the context; at each call
`pcm_run` fixes the callee's ghost from the arguments and from the current assertion, hands
over the cell the callee reads and keeps the rest as the frame (`AutoCall.lean`). -/

def specMin2 : PCMFnSpec where
  paramTys := [.int .u64, .int .u64]
  retTy := .int .u64
  ghost := BitVec 64 × BitVec 64
  pre := fun g args => ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon (.int .u64) rv⌝

def specGet0 : PCMFnSpec where
  paramTys := [qPtr]
  retTy := .int .u64
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo prog.tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u64) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon (.int .u64) rv⌝ ∗ PointsTo prog.tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u64) g.2.2.2

theorem valid_min2 (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid prog cfg ext n "min2" specMin2 := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  pcm_enter
  pcm_run

theorem valid_get0 (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid prog cfg ext n "get0" specGet0 := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  have hfl0 := @layoutQ_field_f0
  pcm_enter
  rcases _g with ⟨bS, o, q, v⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with hp _
  subst hp
  dsimp only at _hSt hk hlim
  pcm_run

/-- The caller holds two fields; their values are whatever is stored there. -/
def specUse : PCMFnSpec where
  paramTys := [qPtr, .int .u64]
  retTy := .int .u64
  ghost := BlockId × Nat × Frac × Val × Val
  pre := fun g args =>
    ⌜args.head? = some (.ptr g.1 (Int64.ofInt (g.2.1 : Int))) ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo prog.tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u64) g.2.2.2.1 ∗
    PointsTo prog.tags g.1 (g.2.1 + 8) g.2.2.1 (.int .u64) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon (.int .u64) rv⌝ ∗
    PointsTo prog.tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u64) g.2.2.2.1 ∗
    PointsTo prog.tags g.1 (g.2.1 + 8) g.2.2.1 (.int .u64) g.2.2.2.2

theorem valid_use (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid prog cfg ext n "use" specUse := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  have hGet := valid_get0 cfg ext i
  have hMin := valid_min2 cfg ext i
  have hfl1 := @layoutQ_field_f1
  pcm_enter
  rcases _g with ⟨bS, o, q, v0, v1⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  subst heq
  dsimp only at _hSt hk hlim
  pcm_run

/-! ## 6e. Cells handed over without their value

`set0` takes two cells it may write (`PointsToAny`) and hands them back the same way. On the
path that writes only one of them the other is still without a value, so the paths merge on
cells without values, and the postcondition forgets the values written. `init` has written one
of the cells when it calls `set0`: the call forgets that value. -/

def specWriter (ret : CTy) : PCMFnSpec where
  paramTys := [qPtr, .int .u64]
  retTy := ret
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args.head? = some (.ptr g.1 (Int64.ofInt (g.2 : Int))) ∧ g.2 + 16 < ptrDiffLimit⌝ ∗
    PointsToAny prog.tags g.1 (g.2 + 0) (.int .u64) ∗
    PointsToAny prog.tags g.1 (g.2 + 8) (.int .u64)
  post := fun g _ rv =>
    ⌜PCMRetCanon ret rv⌝ ∗
    PointsToAny prog.tags g.1 (g.2 + 0) (.int .u64) ∗
    PointsToAny prog.tags g.1 (g.2 + 8) (.int .u64)

theorem valid_set0 (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid prog cfg ext n "set0" (specWriter .void) := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  have hfl0 := @layoutQ_field_f0
  have hfl1 := @layoutQ_field_f1
  pcm_enter
  rcases _g with ⟨bS, o⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  subst heq
  dsimp only at _hSt hk hlim
  pcm_run

theorem valid_init (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid prog cfg ext n "init" (specWriter (.int .u64)) := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  have hSet := valid_set0 cfg ext i
  have hfl1 := @layoutQ_field_f1
  pcm_enter
  rcases _g with ⟨bS, o⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  subst heq
  dsimp only at _hSt hk hlim
  pcm_run

/-! ## 6f. Arithmetic that needs a precondition

`a * 1000` overflows for a large `a`, and the bound that excludes it is stated with a
predicate the arithmetic procedure does not look into. `pcm_explore` does not stop at the
product: it assumes the product defined, finishes that path, and leaves the path on which
the product is not defined, with the missing fact as `_hneed`. That path is closed from the
precondition by hand here; with `pcm.big.trace` the report line
`PCM_STUCK … need=¬a.toInt < 0 → … ≤ a.toInt * 1000 ∧ a.toInt * 1000 ≤ …` is what a
precondition has to provide. -/

/-- A bound `pcm_bound` does not see through. -/
def Small (a : BitVec 64) : Prop := a.toInt ≤ 1000000

def specKilo : PCMFnSpec where
  paramTys := [.int .i64]
  retTy := .int .i64
  ghost := BitVec 64
  pre := fun g args => ⌜args = [.int .i64 g] ∧ Small g⌝
  post := fun _ _ rv => ⌜PCMRetCanon (.int .i64) rv⌝

-- the run reports the open path (`PCM_STUCK … need=…`) whether or not it is closed afterwards
#guard_msgs (drop info) in
theorem valid_kilo (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid prog cfg ext n "kilo" specKilo := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  pcm_enter
  have ⟨heq, hsmall⟩ := _hSt.drop_left.elim_pure_only.1
  injection heq with heq _
  injection heq with _ heq
  subst heq
  pcm_explore
  -- the path on which the product is not defined
  unfold Small at hsmall
  exact absurd (by pcm_bound) _hneed

/-! ## 7. Nothing but the three standard axioms -/

/-- info: 'SepLogic.PCM.SegmentTests.valid_kilo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_kilo

/-- info: 'SepLogic.PCM.SegmentTests.valid_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_init

/-- info: 'SepLogic.PCM.SegmentTests.valid_use' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_use

/-- info: 'SepLogic.PCM.SegmentTests.valid_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_scale

/-- info: 'SepLogic.PCM.SegmentTests.valid_opt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_opt

/-- info: 'SepLogic.PCM.SegmentTests.valid_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_pick

/-- info: 'SepLogic.PCM.SegmentTests.valid_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_mask

/-- info: 'SepLogic.PCM.SegmentTests.valid_choose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_choose

/-- info: 'SepLogic.PCM.SegmentTests.valid_pick2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_pick2

/-- info: 'SepLogic.PCM.SegmentTests.valid_guard_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_guard_cut

end SepLogic.PCM.SegmentTests
