import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# Footprint Inference for Loop-Free Functions (`SepLogic.PCM.AutoInfer`)

`pcm_infer_fn f` (with `f` the `FnDef` of a function, `<tu>_fn_<name>` as the C DSL defines it)
infers the memory footprint of a loop-free function body and prints a specification and its
proof as Lean source.

The footprint is a tree of *nodes*, each a block the specification owns cells in:

- a pointer parameter `i`: ghosts `b<i>`, `o<i>`, the argument is `.ptr b<i> (Int64.ofInt o<i>)`;
- the pointee of a pointer cell `c` that the body dereferences (`p->q->x`, `p->buf[2]`): ghosts
  `b<d>`, `o<d>`, and the cell holds `.ptr b<d> (Int64.ofInt o<d>)` instead of an opaque value;
- a global or function-local static variable `x`: a block `b<d>` that is a variable of the
  theorem, with the hypothesis `(prog.fnStatics f ++ prog.globalEnv).lookup "x" = some (b<d>, ty)`
  (`ty` is the declared type, completed by its initialiser, as `initProg` allocates it); its
  cells are at fixed offsets.

On each node a list of cells `(offset, type, mode)`, with mode `read` (`PointsTo`, any fraction),
`rw` (`PointsToRW`) or `any` (`PointsToAny`, writable and possibly uninitialised). Every node with
an offset ghost `o` carries `o + (largest cell offset) < ptrDiffLimit`.

A node whose pointer the body indexes with a value (`a[i]`, `tab[c & 15]`, with `a` a pointer
parameter, a pointer held in a cell, or a global array) is an array owned as a whole from that
pointer on, as `AutoIndex.lean` reads it: `BlockInfo b bi ∗ BytesAt b o q bs` for byte elements,
`ArrayAt tags b o q ty vs` for wider scalars and pointers (`arrays=<n>` in the result line). The
contents `bs` / `vs` are a ghost; the length is theirs, and is the declared length for a global
array. An index the body's guards do not show to be within the array becomes a condition of the
precondition, like an arithmetic operation that is not shown defined (`needs=<n>`): `i < length`
over the index and the contents ghost, under the guards of its path. An array the body stores
into is owned with `Frac.full` in a writable block (`bi.perm = .rw`), and the postcondition then
does not hand the footprint back.

1. The specification is rendered as text from the current footprint, with the struct layout
   facts (`fieldLayout? prog.tags (.structTy "S") "f" = some (off, ty)`), the enumeration
   constants (`enumConst? prog.tags "X" = some i` and `… .lookup "X" = none`) and the global
   lookup facts the theorem assumes. The text is elaborated as written.
2. The proof runs `pcm_run`. Where a goal is stuck, the step is retried once with the frame
   solver watched: the atom it could not find in the current assertion is recorded. A missing
   cell of a node is added (or its mode widened); a member of a struct lvalue read as a value
   (`p->s.f`) adds the cell at the member's offset; a dereferenced value that is the ghost value
   of a pointer cell makes that cell's pointee a new node; a missing layout fact or enumeration
   constant is computed from the function's own translation unit (`<tu>.items`); a name that is
   a global or static variable of that unit becomes a global node; and the run starts again.
3. When no goal is left, the exact text is elaborated once more and printed. Anything else ends
   the inference with one line `PCM_INFER_FAILED fn=… at=… reason=…` and no source.

The printed specification is deliberately modest: every pointer the specification dereferences
(a pointer argument, or a pointer stored in a cell) is assumed non-NULL and pointing into a valid
block, and distinct pointer cells are assumed to point at disjoint cells (they are separate atoms
of a separating conjunction); it is not a hostile-input contract. The postcondition says that
the result is canonical and hands the footprint back, a cell that is only read as it was and any
other cell without its value (`PointsToAny`: it may have been written on some paths only), so
that a caller keeps the cells (`post=footprint` in the result line). When the body does not
prove that, the postcondition only says that the result is canonical (`⌜PCMRetCanon retTy rv⌝`,
which in this affine logic is the same as `⌜…⌝ ∗ (fun _ => True)`).

The new cell's mode follows the atom the step asked for: a read asks for `PointsTo` (then
`PointsToRW`), a store for `PointsToRW` (then `PointsToAny`). A new cell is `read` if a read was
asked for and `any` if only a store was; a `read` cell that is stored to, or an `any` cell that is
read before it is stored to, becomes `rw`.

A `_Bool` object (a field, or the target of a `_Bool *`) is a cell of type `.int .u8` whose
value, where it is read, is assumed to be 0 or 1 (`v.toNat ≤ 1`): the atoms hold scalars, and
`_Bool` is not a scalar kind (`AutoStepExt.lean`).

A bit-field member within one byte is that byte, a cell of type `.int .u8` (`AutoBitField.lean`);
the bit-fields of one byte are one cell.

A `_Bool` parameter is its byte too: the argument is `.int .u8 c`, and the body is entered with
`pcm_enter_ext` (`AutoBoolParam.lean`).

A call of a function for which the environment holds an inferred specification (a constant
`<callee>_inferred_spec`, from an earlier run of the command) is stepped under the hypothesis
that the callee meets it: the theorem takes `hcv<k> : ∀ i, PCMFnValid prog cfg ext i "<callee>"
(<callee>_inferred_spec …)` and the facts that make the name a function of the program, and the
cells the callee's precondition asks for become cells of the caller. After the call the caller
holds what the callee's postcondition hands back: a cell the callee may write comes back without
its value.

A callee without such a specification (it has a loop, is defined in another unit, is a library
function) is handed a precondition: the caller's specification and theorem take a parameter
`P<k> : G<k> → List Val → PProp`, the theorem assumes that the callee is safe under it and
returns a canonical result (`hcv<k>`, at the specification `PCMFnSpec.handed … P<k>`), and the
caller's precondition owns `P<k> g [arguments]` for each call the body makes on a path, next to
its own cells. The theorem so holds for every specification of the callee and says what the
body itself touches; where the callee's real precondition overlaps the cells the body reads
itself, the caller's precondition does not hold of any state. The arguments must be values of
the specification's ghosts (an argument of the body, the value of a cell, a constant), not
computed values or results of calls. Option `pcm.infer.handed` (default true) turns this off.

Not handled (the inference stops there): variadic callees without a specification, calls
through a pointer, loops, bit-field members that are not within one
byte, compound assignment to a bit-field, non-scalar cells (a whole struct or array), an index
that is not a literal into an array that does not start where a pointer of the footprint points
(an array member of a struct, a pointer moved first) or whose elements are not scalars, an index
before the pointer (`s[-1]`: the condition it needs holds for no value, and is not assumed), a
block used both as such an array and as cells of another type, a member of an unnamed struct or
union member (the semantics has no layout for it), a pointer that is computed or merged at
a join before it is dereferenced, and every side
condition the single-step engine cannot discharge by itself. Where the body reaches an arithmetic
operation that its guards do not show defined (a signed overflow, a shift out of range, a
division by zero), the body is not safe for every input. When the condition the operation needs
is over the ghosts of the specification (the values of the cells and of the integer arguments),
the precondition assumes it, under the guards of its path where they are over the ghosts too:
the specification then says under which condition the body is safe, its docstring and the
result line (`needs=<n>`) say so, and a caller has to establish the condition. Otherwise (the
operands are computed, or merged at a join) the failure line gives the condition (`need=…`).
-/

namespace SepLogic.PCM

namespace Infer

open Lean Meta Elab Tactic Command

/-! ## 1. Watching the frame solver -/

/-- A required atom the frame solver could not find, as the stepper asked for it. -/
structure Miss where
  head : Name
  /-- The user name of the block variable, if the block is a variable. -/
  block : Option Name
  off : Expr
  ty : Expr
  deriving Inhabited

initialize recording : IO.Ref Bool ← IO.mkRef false
initialize misses : IO.Ref (Array Miss) ← IO.mkRef #[]

/-- The block, offset and type arguments of a cell atom. -/
def cellArgs? (e : Expr) : Option (Name × Expr × Expr × Expr) :=
  let e := e.consumeMData
  let a := e.getAppArgs
  if e.isAppOfArity ``SepLogic.PCM.PointsTo 6 then some (``SepLogic.PCM.PointsTo, a[1]!, a[2]!, a[4]!)
  else if e.isAppOfArity ``SepLogic.PCM.PointsToRW 5 then
    some (``SepLogic.PCM.PointsToRW, a[1]!, a[2]!, a[3]!)
  else if e.isAppOfArity ``SepLogic.PCM.PointsToAny 4 then
    some (``SepLogic.PCM.PointsToAny, a[1]!, a[2]!, a[3]!)
  else none

/-- On `P ⊢ Q ∗ ?F`, find the first atom of `Q` that the frame solver cannot take from `P`. -/
def firstMissing (g : MVarId) : MetaM (Option Expr) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``SepLogic.PCM.Entails 2 do return none
  let lhs := t.appFn!.appArg!
  let rhs ← instantiateMVars t.appArg!
  unless rhs.isAppOfArity ``SepLogic.PCM.psep 2 do return none
  let r1 ← instantiateMVars rhs.appFn!.appArg!
  let r2 ← instantiateMVars rhs.appArg!
  let q ← if r2.isMVar then pure r1 else if r1.isMVar then pure r2 else return none
  let s ← saveState
  try
    let (ls, _) ← Solver.flatten lhs
    let (qs, _) ← Solver.flatten q
    let mut cur := ls
    for a in qs do
      match ← Solver.matchOneAtom cur a (keepDup := true) (allowUnify := true) with
      | some (after, _) => cur := after
      | none => return some (← instantiateMVars a)
    return none
  finally
    s.restore

/-- A second elaborator for `pcm_frame`: while `recording` is on it records the atom the frame
solver will not find, then hands the goal to the real `pcm_frame`. -/
@[tactic SepLogic.PCM.tacticPcm_frame] def watchFrame : Tactic := fun _ => do
  if !(← recording.get) then throwUnsupportedSyntax
  let g ← getMainGoal
  if let some a ← (try firstMissing g catch _ => pure none) then
    if let some (h, b, o, ty) := cellArgs? a then
      let b ← instantiateMVars b
      let block ← g.withContext do
        if b.consumeMData.isFVar then pure (some (← b.consumeMData.fvarId!.getUserName))
        else pure none
      misses.modify (·.push { head := h, block, off := ← instantiateMVars o, ty := ← instantiateMVars ty })
  throwUnsupportedSyntax

/-! ## 2. Evaluating closed terms -/

unsafe def evalCTyUnsafe (e : Expr) : MetaM C99.CTy := Meta.evalExpr C99.CTy (mkConst ``C99.CTy) e
@[implemented_by evalCTyUnsafe] opaque evalCTy (e : Expr) : MetaM C99.CTy

unsafe def evalFnDefUnsafe (e : Expr) : MetaM C99.FnDef := Meta.evalExpr C99.FnDef (mkConst ``C99.FnDef) e
@[implemented_by evalFnDefUnsafe] opaque evalFnDef (e : Expr) : MetaM C99.FnDef

unsafe def evalItemsUnsafe (e : Expr) : MetaM (List C99.TopItem) :=
  Meta.evalExpr (List C99.TopItem) (mkApp (mkConst ``List [Level.zero]) (mkConst ``C99.TopItem)) e
@[implemented_by evalItemsUnsafe] opaque evalItems (e : Expr) : MetaM (List C99.TopItem)

unsafe def evalIntUnsafe (e : Expr) : MetaM Int := Meta.evalExpr Int (mkConst ``Int) e
@[implemented_by evalIntUnsafe] opaque evalInt (e : Expr) : MetaM Int

/-! ## 3. Printing types -/

def intKindSrc : Machine.IntKind → String
  | .i8 => ".i8" | .u8 => ".u8" | .i16 => ".i16" | .u16 => ".u16"
  | .i32 => ".i32" | .u32 => ".u32" | .i64 => ".i64" | .u64 => ".u64"

def floatKindSrc : C99.FloatKind → String
  | .f32 => ".f32" | .f64 => ".f64" | .f80 => ".f80"

/-- A type as Lean source, in dot notation (the expected type is always `CTy`). -/
partial def ctySrc : C99.CTy → String
  | .void => ".void"
  | .int k => s!"(.int {intKindSrc k})"
  | .const_ t => s!"(.const_ {ctySrc t})"
  | .ptr t => s!"(.ptr {ctySrc t})"
  | .array e none => s!"(.array {ctySrc e} none)"
  | .array e (some n) => s!"(.array {ctySrc e} (some {n}))"
  | .structTy s => s!"(.structTy {s.quote})"
  | .unionTy s => s!"(.unionTy {s.quote})"
  | .anonStruct fs => s!"(.anonStruct {fieldsSrc fs})"
  | .anonUnion fs => s!"(.anonUnion {fieldsSrc fs})"
  | .enumTy s u => s!"(.enumTy {s.quote} {u})"
  | .fnPtr r ps v => s!"(.fnPtr {ctySrc r} [{", ".intercalate (ps.map ctySrc)}] {v})"
  | .vaList => ".vaList"
  | .typedef n t => s!"(.typedef {n.quote} {ctySrc t})"
  | .bitField b w s => s!"(.bitField {ctySrc b} {w} {s})"
  | .bool => ".bool"
  | .flt k => s!"(.flt {floatKindSrc k})"
  | .aligned n t => s!"(.aligned {n} {ctySrc t})"
  | .atomic t => s!"(.atomic {ctySrc t})"
  | .int128 s => s!"(.int128 {s})"
  | .vector e n => s!"(.vector {ctySrc e} {n})"
where
  fieldsSrc (fs : List (String × C99.CTy)) : String :=
    "[" ++ ", ".intercalate (fs.map fun (n, t) => s!"({n.quote}, {ctySrc t})") ++ "]"

/-- A `_Bool` or a bit-field: not of a scalar kind, owned as the byte that holds it
(`AutoStepExt.lean`, `AutoBitField.lean`). -/
def isByteOwned (ty : C99.CTy) : Bool :=
  match C99.CTy.unqual ty with
  | .bool | .bitField .. => true
  | _ => false

/-- The integer kind a value of this type is stored as, if it is an integer. -/
def intKindOf? (ty : C99.CTy) : Option Machine.IntKind :=
  match C99.Logic.scalarKind? ty with
  | some (.int k) => some k
  | _ => none

/-! ## 4. The footprint and its rendering -/

inductive Mode where
  | read | rw | any
  deriving BEq, Inhabited, Repr

/-- A node of the footprint tree: a block (and a base offset in it) whose cells the
specification owns. Node `d` has the block `b<d>`. -/
inductive Node where
  /-- Parameter `i` (node `i`). A pointer parameter has the offset ghost `o<i>`; a parameter
  that is not a pointer has no cells. -/
  | param (i : Nat)
  /-- The block the pointer stored in cell `c` points into; it has the offset ghost `o<d>`. -/
  | pointee (c : Nat)
  /-- The block of the global or static variable `x` of type `ty`; its cells are at fixed
  offsets, and the block is a variable of the theorem. -/
  | global (x : String) (ty : C99.CTy)
  deriving Inhabited

structure Cell where
  node : Nat
  off : Nat
  ty : C99.CTy
  mode : Mode
  /-- The node this pointer cell points into, if the body dereferences the pointer. -/
  pointee : Option Nat := none
  /-- A `_Bool` object: owned as its byte (`ty` is `.int .u8`), and a value it holds is at
  most 1 (`AutoStepExt.lean`). -/
  isBool : Bool := false
  /-- The cell is part of an array the specification owns as a whole (a `Slice`): it is not
  rendered. -/
  dead : Bool := false
  deriving Inhabited

/-- An array the body indexes with a value, owned as a whole from the start of its node's block
(offset `o<node>`, or 0 for a global): slice `j` has the contents ghost `bs<j>` (byte elements,
`BytesAt` with `BlockInfo b<node> bi<j>`) or `vs<j>` (wider scalars and pointers, `ArrayAt`). -/
structure Slice where
  node : Nat
  /-- The element type, unqualified. -/
  ty : C99.CTy
  /-- The length, where the declared type of a global gives it. Otherwise the length is that
  of the contents ghost, and the body's index conditions are over it. -/
  len? : Option Nat := none
  /-- The body stores into the array: owned whole (`Frac.full`) in a writable block. -/
  write : Bool := false
  deriving Inhabited

def Slice.byte (s : Slice) : Bool :=
  match s.ty with
  | .int .u8 | .int .i8 => true
  | _ => false

structure Layout where
  sty : C99.CTy
  field : String
  off : Nat
  fty : C99.CTy

/-- What a parameter is, for the specification. -/
inductive ParamKind where
  | ptr
  | int (k : Machine.IntKind)
  | other
  deriving Inhabited

/-- A function the body calls, with the specification inferred for it. -/
structure CallDep where
  /-- The C name. -/
  fn : String
  /-- The specification, a constant `<fn>_inferred_spec`. -/
  spec : Name
  /-- The number of its `BlockId` parameters (the globals it touches), after `tags`. -/
  blocks : Nat
  /-- The callee has no specification: its type `(result, parameters, variadic)`. The caller is
  handed a precondition `P<k>` of it (`PCMFnSpec.handed`), `k` the index of the call. -/
  handed? : Option C99.FnSig := none
  deriving Inhabited

structure Footprint where
  nodes : Array Node := #[]
  /-- The functions the body calls. -/
  calls : Array CallDep := #[]
  /-- The cells; a cell's index is its identity (its value ghost is `v<index>`). -/
  cells : Array Cell := #[]
  /-- The arrays owned as a whole. -/
  slices : Array Slice := #[]
  layouts : Array Layout := #[]
  /-- Enumeration constants the body uses, with their values. -/
  enums : Array (String × Int) := #[]
  /-- The weak postcondition leaves `… ⊢ fun _ => True` goals after `pcm_run`. -/
  closeTrue : Bool := false
  /-- Offsets a node's pointer must stay below the limit with even where no cell is owned
  (`&p->f`, or a field whose cell is not read yet): `(node, offset)`. -/
  reach : Array (Nat × Nat) := #[]
  /-- The conditions under which the arithmetic of the body is defined, assumed by the
  precondition: `(condition, the same without the guards of its path)`, as source over the
  ghost components (`v<cell>`, `x<node>`, `o<node>`). -/
  needs : Array (String × String) := #[]
  /-- The proof replaces the value of an integer argument by its ghost, so that a condition
  on it is stated over the ghost. -/
  substInts : Bool := false
  /-- The preconditions handed to callees without a specification, one for each call the body
  makes on a path: `(index of the callee, the list of the arguments as source over the ghost
  components)`. The ghost of entry `j` is the component `gc<j>`. -/
  handed : Array (Nat × String) := #[]

structure FnInfo where
  /-- The `FnDef` constant. -/
  fnConst : Name
  /-- The C name. -/
  cName : String
  params : Array ParamKind
  /-- Some parameter is a `_Bool`: the body is entered with `pcm_enter_ext`. -/
  boolParam : Bool := false
  isVoid : Bool
  specName : Name
  thmName : Name

/-- The projection of component `j` of a right-nested tuple of `n` components. -/
def projSrc (n j : Nat) : String :=
  if n == 1 then "g"
  else if j + 1 == n then "g" ++ String.join (List.replicate j ".2")
  else "g" ++ String.join (List.replicate j ".2") ++ ".1"

def Footprint.isGlobal (fp : Footprint) (d : Nat) : Bool :=
  match fp.nodes[d]? with
  | some (.global ..) => true
  | _ => false

/-- Does node `d` have the ghosts `b<d>`, `o<d>` (a pointer parameter or a pointee)? -/
def hasOffset (fi : FnInfo) (fp : Footprint) (d : Nat) : Bool :=
  match fp.nodes[d]? with
  | some (.param i) => (fi.params[i]? matches some .ptr)
  | some (.pointee _) => true
  | _ => false

/-- Is node `d` a pointee or a parameter (the nodes with an offset ghost, if a pointer)? -/
def hasOffsetNode (fp : Footprint) (d : Nat) : Bool :=
  match fp.nodes[d]? with
  | some (.global ..) | none => false
  | _ => true

/-- The cells with their indices, by node and offset. -/
def sortedCells (fp : Footprint) : Array (Nat × Cell) :=
  ((fp.cells.mapIdx fun i c => (i, c)).filter (!·.2.dead)).qsort fun (_, a) (_, b) =>
    a.node < b.node || (a.node == b.node && a.off < b.off)

/-- The global nodes: `(node, name, type)`. -/
def globalsOf (fp : Footprint) : Array (Nat × String × C99.CTy) := Id.run do
  let mut out := #[]
  for d in [0:fp.nodes.size] do
    if let .global x ty := fp.nodes[d]! then out := out.push (d, x, ty)
  return out

/-- `s` with the identifiers `f` maps replaced. An identifier is a maximal run of letters,
digits and `_` that does not follow a `.` (a field name is kept). -/
def mapIdents (s : String) (f : String → Option String) : String := Id.run do
  let isId (c : Char) : Bool := c.isAlphanum || c == '_'
  let mut out := ""
  let mut cur := ""
  let mut afterDot := false
  for c in s.toList do
    if isId c then cur := cur.push c
    else
      if !cur.isEmpty then
        out := out ++ (if afterDot then cur else (f cur).getD cur)
        cur := ""
      afterDot := c == '.'
      out := out.push c
  if !cur.isEmpty then out := out ++ (if afterDot then cur else (f cur).getD cur)
  return out

/-- Does the source `s` use the identifier `x`? -/
def usesIdent (s x : String) : Bool := Id.run do
  let mut cur := ""
  let mut found := false
  for c in s.toList do
    if c.isAlphanum || c == '_' then cur := cur.push c
    else
      if cur == x then found := true
      cur := ""
  return found || cur == x

/-- The ghost components: `(name, type)`. -/
def ghostComps (fi : FnInfo) (fp : Footprint) : Array (String × String) := Id.run do
  let mut cs : Array (String × String) := #[]
  for d in [0:fp.nodes.size] do
    match fp.nodes[d]! with
    | .param i =>
      match fi.params[i]! with
      | .ptr => cs := cs.push (s!"b{d}", "BlockId") |>.push (s!"o{d}", "Nat")
      | .int k => cs := cs.push (s!"x{d}", s!"BitVec {k.bits}")
      | .other => cs := cs.push (s!"x{d}", "Val")
    | .pointee _ => cs := cs.push (s!"b{d}", "BlockId") |>.push (s!"o{d}", "Nat")
    | .global .. => pure ()
  let cells := sortedCells fp
  if cells.any (·.2.mode == .read) || fp.slices.any (!·.write) then cs := cs.push ("q", "Frac")
  for (ci, c) in cells do
    if c.mode != .any && c.pointee.isNone then
      let ty := match intKindOf? c.ty with
        | some k => s!"BitVec {k.bits}"
        | none => "Val"
      cs := cs.push (s!"v{ci}", ty)
  for j in [0:fp.slices.size] do
    let s := fp.slices[j]!
    if s.byte || s.write then cs := cs.push (s!"bi{j}", "BlockMeta")
    cs := cs.push (if s.byte then (s!"bs{j}", "List UInt8") else (s!"vs{j}", "List Val"))
  for j in [0:fp.handed.size] do
    cs := cs.push (s!"gc{j}", s!"G{fp.handed[j]!.1}")
  return cs

/-- The source of the specification and of the theorem, and its tactic proof lines. -/
def render (fi : FnInfo) (fp : Footprint) (probe : Bool) (back : Bool := false) : String := Id.run do
  let comps := ghostComps fi fp
  let n := comps.size
  let idx (nm : String) : String :=
    match comps.findIdx? (·.1 == nm) with
    | some j => projSrc n j
    | none => nm
  let cells := sortedCells fp
  let globals := globalsOf fp
  -- the pure part
  let mut args : Array String := #[]
  for i in [0:fi.params.size] do
    match fi.params[i]! with
    | .ptr => args := args.push s!".ptr {idx s!"b{i}"} (Int64.ofInt ({idx s!"o{i}"} : Int))"
    | .int k => args := args.push s!".int {intKindSrc k} {idx s!"x{i}"}"
    | .other => args := args.push (idx s!"x{i}")
  let mut lims : Array String := #[]
  for d in [0:fp.nodes.size] do
    if hasOffset fi fp d then
      -- every pointer the body dereferences points into its block (`p->f` needs
      -- `o < ptrDiffLimit` even before a cell is owned there)
      let mx := ((cells.filter (·.2.node == d)).map (·.2.off)).foldl max 0
      let mx := ((fp.reach.filter (·.1 == d)).map (·.2)).foldl max mx
      lims := lims.push <|
        if mx == 0 then s!"{idx s!"o{d}"} < ptrDiffLimit"
        else s!"{idx s!"o{d}"} + {mx} < ptrDiffLimit"
  for (ci, c) in cells do
    if c.isBool && c.mode != .any then lims := lims.push s!"{idx s!"v{ci}"}.toNat ≤ 1"
  for j in [0:fp.slices.size] do
    let s := fp.slices[j]!
    if let some len := s.len? then
      lims := lims.push s!"{idx (if s.byte then s!"bs{j}" else s!"vs{j}")}.length = {len}"
    if s.write then lims := lims.push s!"{idx s!"bi{j}"}.perm = .rw"
  -- the conditions the arithmetic needs, over the ghost
  let reqs := fp.needs.map fun (c, _) =>
    "(" ++ mapIdents c (fun t => if comps.any (·.1 == t) then some (idx t) else none) ++ ")"
  let pure := "⌜" ++ " ∧ ".intercalate
    (#[s!"args = [{", ".intercalate args.toList}]"] ++ lims ++ reqs).toList ++ "⌝"
  -- the atoms
  let mut atoms : Array String := #[]
  -- what the postcondition hands back: a cell that is only read as it was, any other cell
  -- without its value (it may have been written on some paths only)
  let mut backAtoms : Array String := #[]
  -- does one of them mention the ghost (a fraction, or a block that is not a global's)?
  let mut backGhost := false
  for (ci, c) in cells do
    if c.mode == .read || !fp.isGlobal c.node then backGhost := true
    let b := idx s!"b{c.node}"
    let o := if fp.isGlobal c.node then s!"{c.off}" else s!"({idx s!"o{c.node}"} + {c.off})"
    let val : String := match c.pointee with
      | some d => s!"(.ptr {idx s!"b{d}"} (Int64.ofInt ({idx s!"o{d}"} : Int)))"
      | none => match intKindOf? c.ty with
        | some k => s!"(.int {intKindSrc k} {idx s!"v{ci}"})"
        | none => idx s!"v{ci}"
    match c.mode with
    | .read =>
      atoms := atoms.push s!"PointsTo tags {b} {o} {idx "q"} {ctySrc c.ty} {val}"
      backAtoms := backAtoms.push s!"PointsTo tags {b} {o} {idx "q"} {ctySrc c.ty} {val}"
    | .rw =>
      atoms := atoms.push s!"PointsToRW tags {b} {o} {ctySrc c.ty} {val}"
      backAtoms := backAtoms.push s!"PointsToAny tags {b} {o} {ctySrc c.ty}"
    | .any =>
      atoms := atoms.push s!"PointsToAny tags {b} {o} {ctySrc c.ty}"
      backAtoms := backAtoms.push s!"PointsToAny tags {b} {o} {ctySrc c.ty}"
  for j in [0:fp.slices.size] do
    let s := fp.slices[j]!
    let b := idx s!"b{s.node}"
    let o := if fp.isGlobal s.node then "0" else idx s!"o{s.node}"
    let fr := if s.write then "Frac.full" else idx "q"
    let own := if s.byte then s!"BytesAt {b} {o} {fr} {idx s!"bs{j}"}"
      else s!"ArrayAt tags {b} {o} {fr} {ctySrc s.ty} {idx s!"vs{j}"}"
    let a := if s.byte || s.write then s!"BlockInfo {b} {idx s!"bi{j}"} ∗\n    {own}" else own
    atoms := atoms.push a
    backAtoms := backAtoms.push a
    backGhost := true
  -- the precondition handed to a callee without a specification, at the arguments of a call
  for j in [0:fp.handed.size] do
    let (k, a) := fp.handed[j]!
    let a := mapIdents a (fun t => if comps.any (·.1 == t) then some (idx t) else none)
    atoms := atoms.push s!"P{k} {idx s!"gc{j}"} {a}"
  let usesTags := !cells.isEmpty || fp.slices.any (!·.byte) ||
    fp.handed.any (fun (_, a) => usesIdent a "tags")
  let fnS := fi.fnConst.toString
  let ghostLine := if n == 0 then "" else
    s!"  ghost := {" × ".intercalate (comps.map (·.2)).toList}\n"
  let gVar := if n == 0 then "_" else "g"
  -- with a pointer parameter or an atom the proof destructures the pure part, which needs
  -- `⌜…⌝ ∗ R`
  let hasPtr := fi.params.any fun | .ptr => true | _ => false
  let hasHeap := hasPtr || !atoms.isEmpty || fp.substInts || !fp.needs.isEmpty
  let heap := if atoms.isEmpty then #["pemp"] else atoms
  let preBody := if !hasHeap then pure
    else pure ++ " ∗\n    " ++ " ∗\n    ".intercalate heap.toList
  -- pure only: the logic is affine, so this is `⌜…⌝ ∗ (fun _ => True)`, and the stepper
  -- closes it where the function returns (`PCMSt.intro_pure_only`)
  -- an array the body stores into does not come back with the contents it had
  let back := back && !backAtoms.isEmpty && !fp.slices.any (·.write)
  let post := if back then
      s!"fun {if backGhost then gVar else "_"} _ rv =>\n    ⌜PCMRetCanon {fnS}.retTy rv⌝ ∗\n    " ++
        " ∗\n    ".intercalate backAtoms.toList
    else s!"fun _ _ rv => ⌜PCMRetCanon {fnS}.retTy rv⌝"
  let tagsVar := if usesTags then "tags" else "_tags"
  let globalBinders := String.join (globals.toList.map fun (d, _, _) =>
    if cells.any (·.2.node == d) || fp.slices.any (·.node == d) ||
        fp.handed.any (fun (_, a) => usesIdent a s!"b{d}") then s!" (b{d} : BlockId)"
    else s!" (_b{d} : BlockId)")
  -- the callees without a specification: `(index of the call, its type)`
  let handedCalls := (fp.calls.mapIdx fun k c => (k, c)).filter (·.2.handed?.isSome)
  let handedSpecBinders := String.join (handedCalls.toList.map fun (k, _) =>
    s!" \{G{k} : Type} (P{k} : G{k} → List Val → PProp)")
  let specCalls := fp.calls.filter (·.handed?.isNone)
  let handedNames := ", ".intercalate (handedCalls.toList.map fun (_, c) => s!"`{c.fn}`")
  let doc := s!"/-- `{fi.cName}`: footprint inferred by `pcm_infer_fn`.\n\n" ++
    "Precondition: every pointer the specification dereferences (an argument, or a pointer stored in\n" ++
    "a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is\n" ++
    "not a hostile-input contract), and the cells below are owned there, disjoint from each other:\n" ++
    "`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly\n" ++
    "uninitialised.\n" ++
    (if fp.slices.isEmpty then "" else
      "An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`\n" ++
      "(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is\n" ++
      "the length of its contents.\n") ++
    (if fp.needs.isEmpty then "" else
      "The pure part ends with the " ++
      (if fp.needs.size == 1 then "condition" else s!"{fp.needs.size} conditions") ++
      " under which the arithmetic and the indexing of the body are defined\n" ++
      "(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe\n" ++
      "without " ++ (if fp.needs.size == 1 then "it" else "them") ++
      ", and a caller has to establish " ++ (if fp.needs.size == 1 then "it" else "them") ++ ".\n") ++
    (if specCalls.isEmpty then "" else
      "The body calls " ++ ", ".intercalate (specCalls.toList.map fun c => s!"`{c.fn}`") ++
      ": the theorem assumes that " ++
      (if specCalls.size == 1 then "it meets its" else "each meets its own") ++
      " inferred\nspecification (`hcv…`), and the cells that specification asks for are owned here.\n") ++
    (if handedCalls.isEmpty then "" else
      s!"No specification is known here for {handedNames}: the theorem holds for every\n" ++
      "precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns\n" ++
      "a canonical result), and the precondition here owns `P…` at the arguments of each call the\n" ++
      "body makes, next to (disjoint from) the cells the body touches itself.\n") ++
    (if back then
      "The postcondition says that the result is canonical and hands the footprint back: a cell\n" ++
      "that is only read as it was, any other cell without its value. -/\n"
    else
      "The postcondition is weak: it says only that the result is canonical and does not hand the\n" ++
      "footprint back. -/\n")
  let spec := doc ++ s!"def {fi.specName} ({tagsVar} : TypeEnv){globalBinders}{handedSpecBinders} : PCMFnSpec where\n" ++
    s!"  paramTys := {fnS}.params.map (·.ty)\n" ++
    s!"  retTy := {fnS}.retTy\n" ++ ghostLine ++
    s!"  pre := fun {gVar} args =>\n    {preBody}\n" ++
    s!"  post := {post}\n"
  let intSrc (i : Int) : String := if i < 0 then s!"({i})" else s!"{i}"
  -- a callee: its specification at blocks of its own, and what the call steps need
  let calleeSpec (k : Nat) (c : CallDep) : String :=
    match c.handed? with
    | some (ret, ptys, variadic) =>
      let tys := if ptys.isEmpty then "([] : List CTy)"
        else "[" ++ ", ".intercalate (ptys.map ctySrc) ++ "]"
      s!"(PCMFnSpec.handed {tys} {variadic} {ctySrc ret} P{k})"
    | none =>
      s!"({c.spec} prog.tags" ++
        String.join ((List.range c.blocks).map fun j => s!" cb{k}_{j}") ++ ")"
  let callBinders := String.join (fp.calls.toList.mapIdx fun k c =>
    if c.handed?.isSome then s!" \{G{k} : Type} \{P{k} : G{k} → List Val → PProp}"
    else String.join ((List.range c.blocks).map fun j => s!" \{cb{k}_{j} : BlockId}"))
  let callHyps := fp.calls.mapIdx fun k c =>
    s!"\n    (hcl{k} : (prog.fnStatics {fi.cName.quote} ++ prog.globalEnv).lookup {c.fn.quote} = none)" ++
    s!"\n    (hce{k} : enumConst? prog.tags {c.fn.quote} = none)" ++
    s!"\n    (hcp{k} : prog.fnProtos {c.fn.quote} = some ({calleeSpec k c}.retTy, {calleeSpec k c}.paramTys, {calleeSpec k c}.variadic))" ++
    s!"\n    (hcv{k} : ∀ i, PCMFnValid prog cfg ext i {c.fn.quote} {calleeSpec k c})"
  let hyps := callHyps ++ fp.layouts.mapIdx (fun k l =>
    s!"\n    (hfl{k} : fieldLayout? prog.tags {ctySrc l.sty} {l.field.quote} = some ({l.off}, {ctySrc l.fty}))") ++
    fp.enums.mapIdx (fun k (x, i) =>
      s!"\n    (hen{k} : enumConst? prog.tags {x.quote} = some {intSrc i})" ++
      s!"\n    (hgl{k} : (prog.fnStatics {fi.cName.quote} ++ prog.globalEnv).lookup {x.quote} = none)") ++
    globals.map (fun (d, x, ty) =>
      s!"\n    (hgv{d} : (prog.fnStatics {fi.cName.quote} ++ prog.globalEnv).lookup {x.quote} = some (b{d}, {ctySrc ty}))")
  let blockBinders := String.join (globals.toList.map fun (d, _, _) => s!" \{b{d} : BlockId}")
  let specArgs := String.join (globals.toList.map fun (d, _, _) => s!" b{d}") ++
    String.join (handedCalls.toList.map fun (k, _) => s!" P{k}")
  let stmt := s!"theorem {fi.thmName} \{prog : Prog} \{cfg : PointerConfig} \{ext : ExtHandler} \{n : Nat}" ++
    blockBinders ++ callBinders ++ String.join hyps.toList ++ " :\n" ++
    s!"    PCMBodyValid prog cfg ext n {fi.cName.quote} {fnS} ({fi.specName} prog.tags{specArgs}) := by\n"
  -- the callees' theorems at the index of the body
  let mut tac : Array String := (fp.calls.mapIdx fun k _ => s!"have _hcv{k} := hcv{k} n")
  tac := tac.push (if fi.boolParam then "pcm_enter_ext" else "pcm_enter")
  if hasHeap then
    -- the ghosts of integer parameters are not needed by the proof; a single ghost is `_g`
    if n ≥ 2 then
      let pnames := comps.map fun (nm, _) => if nm.startsWith "x" then "_" ++ nm else nm
      tac := tac.push s!"rcases _g with ⟨{", ".intercalate pnames.toList}⟩"
    let np := fi.params.size
    let heq := if np == 0 then "_heq" else "heq"
    let limNames := (List.range lims.size).map (s!"_hlim{·}") ++
      (List.range reqs.size).map (s!"_hreq{·}")
    let pureP := if limNames.isEmpty then heq else s!"⟨{", ".intercalate (heq :: limNames)}⟩"
    tac := tac.push s!"have ⟨{pureP}, _hSt⟩ := _hSt.elim_pure_sep_right"
    -- with one ghost there is no projection to reduce
    if n ≥ 2 then
      let hs := if np == 0 then "_hSt" :: limNames else "heq" :: "_hSt" :: limNames
      tac := tac.push s!"dsimp only at {" ".intercalate hs}"
    -- one equation per argument; the pointer ones are substituted
    for i in [0:np] do
      let rest := if i + 1 == np then "_" else "heq"
      tac := tac.push s!"injection heq with _ha{i} {rest}"
    for i in [0:np] do
      if let .ptr := fi.params[i]! then tac := tac.push s!"subst _ha{i}"
    -- an integer argument becomes its ghost
    if fp.substInts then
      for i in [0:np] do
        if let .int _ := fi.params[i]! then
          tac := tac.push s!"injection _ha{i} with _ _hb{i}"
          tac := tac.push s!"replace _hb{i} := _hb{i}.symm"
          tac := tac.push s!"subst _hb{i}"
  tac := tac.push "pcm_run"
  if probe then tac := tac.push "pcm_infer_probe"
  else if fp.closeTrue && !back then tac := tac.push "all_goals exact fun _ _ => trivial"
  let proof := String.join (tac.toList.map (s!"  {·}\n"))
  return "section\n\nopen C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM\n\n" ++
    spec ++ "\n" ++ stmt ++ proof ++ "\nend\n"

/-! ## 5. The probe: what the first stuck goal needs -/

/-- The node of a block variable `b<d>`. -/
def nodeOfBlock? (nm : Name) : Option Nat :=
  let s := nm.toString
  if s.startsWith "b" then (s.drop 1).toString.toNat? else none

/-- The offset `k` of `o<d> + k` (or `o<d>`, `o<d> + i * sz`, or a closed offset of a global). -/
def offsetOf? (d : Nat) (off : Expr) : MetaM (Option Nat) := do
  let off ← instantiateMVars off
  if off.hasMVar then return none
  let oName := Name.mkSimple s!"o{d}"
  -- the offset variable is the only free variable allowed
  let mut bad := false
  let mut oFVar : Option Expr := none
  for f in (collectFVars {} off).fvarIds do
    match (← getLCtx).find? f with
    | some dcl => if dcl.userName == oName then oFVar := some (mkFVar f) else bad := true
    | none => bad := true
  if bad then return none
  let e := match oFVar with
    | some fv => off.replaceFVar fv (mkNatLit 0)
    | none => off
  if let some k ← (evalNat e).run then return some k
  let e' ← whnf e
  return e'.rawNatLit?


structure ProbeStuck where
  pos : String
  stepError : String := ""
  /-- At a binary operator: the operator and its two operands, printed. -/
  operands : String := ""
  /-- The missing cells: `(node, offset, type, atom head)`. -/
  cells : Array (Nat × Nat × C99.CTy × Name) := #[]
  /-- At `p->f` with `p` a pointer to a value of type `sty`: `(sty.unqual, f)`. -/
  arrow? : Option (C99.CTy × String) := none
  /-- At `p->f`, the node `p` points into and the offset `k` of `p` (`.ptr b<d> (o<d> + k)`),
  if it is a node's pointer. -/
  arrowNode? : Option (Nat × Nat) := none
  /-- At `s.f` read as a value, with the struct lvalue `s` at offset `k` of node `d`: `(d, k)`.
  The cell read is at `k` plus the member's offset. -/
  memberRead? : Option (Nat × Nat) := none
  /-- The pointer being dereferenced is not `.ptr b<d> _` of a node's block. -/
  foreignPtr : Bool := false
  /-- The cell `(node, offset)` that holds that pointer in the current assertion, if any. -/
  derefCell? : Option (Nat × Nat) := none
  /-- That pointer, printed. -/
  derefSrc : String := ""
  /-- The step evaluates the name `x` (a local, a global or an enumeration constant). -/
  var? : Option String := none
  /-- The step is an arithmetic operation that is not shown defined: the condition under which
  it is, with the guards of its path (`Arith.describeNeed`). -/
  need? : Option String := none
  /-- That condition as source, where it is over ghosts of the specification only: with the
  guards of its path (when they are over ghosts too), then without them. -/
  needSrcs : Array String := #[]
  /-- That condition holds for no value (it simplifies to `False`): assuming it would make the
  specification empty. -/
  needNever : Bool := false
  /-- At a call: the cells `(node, offset)` the callee asks for holding a pointer it
  dereferences (the value of its atom is `.ptr _ _`). -/
  callPtrCells : Array (Nat × Nat) := #[]
  /-- At a call of a callee without a specification, the precondition `P<k>` that the assertion
  does not hold: `k`, and the list of the arguments as source when it is over ghosts only. -/
  handed? : Option (Nat × Option String) := none
  /-- Those arguments, printed (for the failure line). -/
  handedShown : String := ""
  /-- At `a[i]` with `a` the pointer of node `d` itself (offset 0 of it): `(d, element type)`. -/
  index? : Option (Nat × C99.CTy) := none
  /-- At a store whose place is in the block of node `d`. -/
  store? : Option Nat := none
  /-- `need?` is a condition on an index into an array the assertion owns. -/
  indexNeed : Bool := false

inductive ProbeResult where
  | none
  | done (closeTrue : Bool)
  | stuck (s : ProbeStuck)

instance : Inhabited ProbeResult := ⟨.none⟩

initialize probeOut : IO.Ref ProbeResult ← IO.mkRef .none

/-- Close a goal `P ⊢ fun _ => True` left by the weak postcondition. -/
def closeTrue (g : MVarId) : TacticM Bool := do
  let s ← saveState
  try
    setGoals [g]
    Tactic.withoutRecover <| Term.withoutErrToSorry <|
      evalTactic (← `(tactic| exact fun _ _ => trivial))
    return (← getGoals).isEmpty
  catch _ =>
    s.restore
    return false

/-- Is the value a pointer `.ptr b _` with `b` a variable named `b<d>` (a node's block)? -/
def isNodePtr (v : Expr) : MetaM Bool := do
  let v := (← instantiateMVars v).consumeMData
  unless v.isAppOfArity ``Machine.Val.ptr 2 do return false
  let b := v.getAppArgs[0]!.consumeMData
  unless b.isFVar do return false
  let nm := (← b.fvarId!.getUserName).toString
  return nm.startsWith "b" && (nm.drop 1).all Char.isDigit && nm.length > 1

/-- The cell atoms in an assertion: `(block, offset, value)`. -/
partial def cellAtoms (e : Expr) (acc : Array (Expr × Expr × Expr) := #[]) :
    Array (Expr × Expr × Expr) :=
  let e := e.consumeMData
  let a := e.getAppArgs
  if e.isAppOfArity ``SepLogic.PCM.PointsTo 6 then acc.push (a[1]!, a[2]!, a[5]!)
  else if e.isAppOfArity ``SepLogic.PCM.PointsToRW 5 then acc.push (a[1]!, a[2]!, a[4]!)
  else if e.isApp then a.foldl (fun acc x => cellAtoms x acc) (cellAtoms e.getAppFn acc)
  else acc

/-- The offset `k` of a pointer offset `Int64.ofInt (o<d> + k)` of node `d`. -/
def ptrOffset? (d : Nat) (off : Expr) : MetaM (Option Nat) := do
  let off := (← instantiateMVars off).consumeMData
  unless off.isAppOfArity ``Int64.ofInt 1 do return none
  let e := off.appArg!
  if e.hasMVar then return none
  let oName := Name.mkSimple s!"o{d}"
  let mut e := e
  for f in (collectFVars {} e).fvarIds do
    match (← getLCtx).find? f with
    | some dcl => if dcl.userName == oName then e := e.replaceFVar (mkFVar f) (mkNatLit 0) else return none
    | none => return none
  let some k ← (try some <$> evalInt e catch _ => pure none) | return none
  return if k ≥ 0 then some k.toNat else none

/-- Record a dereferenced value that is not a node's pointer, and find the cell of a node that
holds it in an assertion of the context (the opaque ghost value of a pointer cell, or what a
`NULL` test split it into). -/
def foreign (res : ProbeStuck) (v : Expr) : MetaM ProbeStuck := do
  let v := (← instantiateMVars v).consumeMData
  let src := (toString (← ppExpr v)).replace "\n" " "
  let src := if src.length > 80 then (src.take 80).toString ++ "…" else src
  let mut cell? : Option (Nat × Nat) := none
  for dcl in ← getLCtx do
    if dcl.isImplementationDetail || cell?.isSome then continue
    let t ← instantiateMVars dcl.type
    unless t.isAppOf ``SepLogic.PCM.PCMSt do continue
    for (b, o, val) in cellAtoms t do
      if cell?.isSome then break
      unless val.consumeMData == v do continue
      let b := b.consumeMData
      unless b.isFVar do continue
      let some d := nodeOfBlock? (← b.fvarId!.getUserName) | continue
      if let some k ← offsetOf? d o then cell? := some (d, k)
  return { res with foreignPtr := true, derefCell? := cell?, derefSrc := src }

/-- Is every free variable of `e` a ghost of the specification, under the name the printed
proof gives it (`v<i>`, `_x<i>`, `o<i>`, or `_g` for a single ghost)? -/
def ghostOnly (e : Expr) : MetaM Bool := do
  for x in (collectFVars {} e).fvarIds do
    let nm ← x.getUserName
    if nm.hasMacroScopes then return false
    let t := nm.toString
    let numbered (pre : String) : Bool :=
      t.startsWith pre && t.length > pre.length && (t.drop pre.length).all Char.isDigit
    unless t == "_g" || numbered "v" || numbered "_x" || numbered "o" || numbered "bs" ||
        numbered "vs" do return false
  return true

/-- Is every free variable of the arguments of a call a ghost of the specification, under the
name the printed proof gives it (as `ghostOnly`, and the block `b<i>` of a node), or the
program (of which the specification has the tags: `sizeof` among the arguments)? -/
def argGhostOnly (e : Expr) : MetaM Bool := do
  for x in (collectFVars {} e).fvarIds do
    let nm ← x.getUserName
    if nm.hasMacroScopes then return false
    let t := nm.toString
    let numbered (pre : String) : Bool :=
      t.startsWith pre && t.length > pre.length && (t.drop pre.length).all Char.isDigit
    unless t == "_g" || t == "prog" || numbered "v" || numbered "_x" || numbered "o" ||
        numbered "b" do
      return false
  return true

/-- The condition `c` of an arithmetic step in the form `pcm_bound` gives to its hypotheses,
as source, when it is over ghosts only; with `guards`, under the arithmetic hypotheses of the
path that share a variable with it. -/
def needSource (g : MVarId) (c : Expr) (guards : Bool) : TacticM (Option String) := do
  let st ← saveState
  let out ← try
      g.withContext do
        let tmp ← mkFreshExprSyntheticOpaqueMVar c
        -- a value that was given a name (`index + 1`, `c & 15`) is put back, as `pcm_bound`
        -- does
        let tg ← Arith.substDefs tmp.mvarId!
        let tg ← Arith.literalWidths tg
        let hyps ← tg.withContext do
          let fvs := (collectFVars {} (← instantiateMVars (← tg.getType))).fvarIds
          if guards then (← Arith.arithHyps).filterM fun h => do
            let d ← h.getDecl
            let nm := d.userName.eraseMacroScopes.toString
            -- what the precondition already says
            if nm == "_hneed" || nm.startsWith "_hreq" || nm.startsWith "_hlim" then return false
            let ty ← instantiateMVars d.type
            return fvs.any fun x => ty.containsFVar x
          else pure #[]
        let (_, tg) ← tg.revert hyps (preserveOrder := true)
        let tg ← tg.change (← Arith.evalKinds (← instantiateMVars (← tg.getType)))
        setGoals [tg]
        evalTactic (← `(tactic| pcm_arith_simp))
        match (← getGoals).head? with
        | some r => r.withContext do
          let ty ← instantiateMVars (← r.getType)
          if ← ghostOnly ty then
            -- printed to be read back: a coercion with its type, no term left out
            let fmt ← withOptions (fun o => ((o.setBool `pp.coercions.types true).setBool
              `pp.deepTerms true).set `pp.maxSteps (1000000 : Nat)) (ppExpr ty)
            pure (some (((toString fmt).replace "\n" " ").replace "  " " "))
          else pure none
        | none => pure none
    catch _ => pure none
  st.restore
  return out

def analyse (g : MVarId) : TacticM ProbeStuck := g.withContext do
  let some v ← Seg.viewWP? (← g.getType) |
    let t ← instantiateMVars (← g.getType)
    return { pos := s!"side goal {t.getAppFn.constName?.getD `unknown}" }
  let pos := Seg.describeCtrl v.ctrl
  let mut res : ProbeStuck := { pos }
  -- the pending frame and the value it is applied to
  if v.ctrl.isAppOfArity ``C99.Sem.Control.expr 3 then
    let es := v.ctrl.getAppArgs[0]!.consumeMData
    if es.isAppOfArity ``C99.Sem.ExprState.eval 3 then
      let e := (← instantiateMVars es.getAppArgs[1]!).consumeMData
      if e.isAppOfArity ``C99.CExpr.var 1 then
        if let .lit (.strVal x) := e.appArg!.consumeMData then res := { res with var? := some x }
    if es.isAppOfArity ``C99.Sem.ExprState.ret 2 then
      let er := (← instantiateMVars es.getAppArgs[0]!).consumeMData
      let fs := (← instantiateMVars es.getAppArgs[1]!).consumeMData
      if fs.isAppOfArity ``List.cons 3 && er.isAppOfArity ``C99.Sem.ExprRes.rval 2 then
        let f := fs.getAppArgs[1]!.consumeMData
        let val := er.getAppArgs[0]!
        if f.isAppOfArity ``C99.Sem.ExprFrame.binRhsF 3 then
          let short (e : Expr) : MetaM String := do
            let t := (toString (← ppExpr (← instantiateMVars e))).replace "\n" " "
            return if t.length > 60 then (t.take 60).toString ++ "…" else t
          res := { res with operands :=
            s!" ({← short f.getAppArgs[1]!} {← short f.getAppArgs[0]!} {← short val})" }
        let isDerefLike := f.isAppOf ``C99.Sem.ExprFrame.arrowF || f.isAppOf ``C99.Sem.ExprFrame.derefF
        if isDerefLike && !(← isNodePtr val) then res ← foreign res val
        if ← isNodePtr val then
          let pa := (← instantiateMVars val).consumeMData.getAppArgs
          if let some d := nodeOfBlock? (← pa[0]!.consumeMData.fvarId!.getUserName) then
            if let some k ← ptrOffset? d pa[1]! then res := { res with arrowNode? := some (d, k) }
        if f.isAppOfArity ``C99.Sem.ExprFrame.arrowF 2 then
          if let some fld := (Seg.strArgs f)[0]? then
            let pty ← instantiateMVars er.getAppArgs[1]!
            if !pty.hasMVar && !pty.hasFVar then
              if let some ptyV ← (try some <$> evalCTy pty catch _ => pure none) then
                if let .ptr sty := C99.CTy.unqual ptyV then
                  res := { res with arrow? := some (C99.CTy.unqual sty, fld) }
      -- a member of a struct lvalue (`s.f`, `p->s.f`): its layout fact, and for a read its cell
      if fs.isAppOfArity ``List.cons 3 && er.isAppOfArity ``C99.Sem.ExprRes.lval 3 then
        let f := fs.getAppArgs[1]!.consumeMData
        if f.isAppOfArity ``C99.Sem.ExprFrame.memberF 2 then
          if let some fld := (Seg.strArgs f)[0]? then
            let sty ← instantiateMVars er.getAppArgs[2]!
            if !sty.hasMVar && !sty.hasFVar then
              if let some styV ← (try some <$> evalCTy sty catch _ => pure none) then
                res := { res with arrow? := some (C99.CTy.unqual styV, fld) }
            let b := (← instantiateMVars er.getAppArgs[0]!).consumeMData
            if b.isFVar then
              if let some d := nodeOfBlock? (← b.fvarId!.getUserName) then
                if let some k ← ptrOffset? d er.getAppArgs[1]! then
                  res := { res with arrowNode? := some (d, k) }
                  if f.getAppArgs[0]!.consumeMData.isConstOf ``C99.Sem.Want.rval then
                    res := { res with memberRead? := some (d, k) }
      if fs.isAppOfArity ``List.cons 3 then
        let f := fs.getAppArgs[1]!.consumeMData
        if f.isAppOf ``C99.Sem.ExprFrame.indexIdxF then
          let base := f.getAppArgs[1]!
          if !(← isNodePtr base) then res ← foreign res base
          else
            let pa := (← instantiateMVars base).consumeMData.getAppArgs
            if let some d := nodeOfBlock? (← pa[0]!.consumeMData.fvarId!.getUserName) then
              let off := (← instantiateMVars pa[1]!).consumeMData
              -- the address of a global is at the literal offset 0
              let k? ← if off.isAppOfArity ``OfNat.ofNat 3 then
                  pure (match off.getAppArgs[1]!.consumeMData with
                    | .lit (.natVal 0) => some 0
                    | _ => none)
                else ptrOffset? d off
              let pty ← instantiateMVars f.getAppArgs[2]!
              if k? == some 0 && !pty.hasMVar && !pty.hasFVar then
                if let some ptyV ← (try some <$> evalCTy pty catch _ => pure none) then
                  if let .ptr el := C99.CTy.unqual ptyV then
                    res := { res with index? := some (d, C99.CTy.unqual el) }
        if f.isAppOfArity ``C99.Sem.ExprFrame.assignRhsF 4 then
          let b := (← instantiateMVars f.getAppArgs[1]!).consumeMData
          if b.isFVar then
            if let some d := nodeOfBlock? (← b.fvarId!.getUserName) then
              res := { res with store? := some d }
  -- retry the step with the frame solver watched, once with each stepper: `none` when the
  -- step succeeds, else its error and the cells it asked for
  let watched (tac : TSyntax `tactic) :
      TacticM (Option (String × Array (Nat × Nat × C99.CTy × Name))) := do
    misses.set #[]
    let s ← saveState
    let err ← try
        recording.set true
        let g' ← Seg.promoteFieldFacts g
        setGoals [g']
        let before := (← Core.getMessageLog).toList.length
        Tactic.withoutRecover <| Term.withoutErrToSorry <| evalTactic tac
        -- a step can succeed while a nested side proof logs its error
        let logged := (← Core.getMessageLog).toList.drop before |>.filter (·.severity == .error)
        match logged with
        | m :: _ => pure (some s!"the step logs: {← m.data.toString}")
        | [] => pure none
      catch e => pure (some (← e.toMessageData.toString))
      finally recording.set false
    s.restore
    let some err := err | return none
    let mut cells : Array (Nat × Nat × C99.CTy × Name) := #[]
    for m in ← misses.get do
      let some b := m.block | continue
      let some d := nodeOfBlock? b | continue
      let some k ← offsetOf? d m.off | continue
      let ty ← instantiateMVars m.ty
      if ty.hasMVar || ty.hasFVar then continue
      let some cty ← (try some <$> evalCTy ty catch _ => pure none) | continue
      cells := cells.push (d, k, cty, m.head)
    return some (err, cells)
  -- at a call whose arguments are evaluated: the atoms of the callee's precondition that the
  -- assertion does not hold
  let atCall := (pos.splitOn "under callArgF").length > 1 || (pos.splitOn "under callFnF").length > 1
  if atCall && res.var?.isNone then
    Call.missed.set #[]
    -- an atom without unknowns is left to the frame solver, which is watched
    let some (err, frameCells) ← watched (← `(tactic| pcm_call_step))
      | return { res with stepError := "the step succeeded when retried" }
    let mut cells : Array (Nat × Nat × C99.CTy × Name) := frameCells
    let mut ptrCells : Array (Nat × Nat) := #[]
    let mut handed? : Option (Nat × Option String) := none
    let mut handedShown := ""
    for a in ← Call.missed.get do
      -- the precondition `P<k> ?g [arguments]` of a callee without a specification
      let a' := a.consumeMData
      if handed?.isNone && a'.getAppNumArgs == 2 && a'.getAppFn.isFVar then
        let nm := (← a'.getAppFn.fvarId!.getUserName).toString
        if nm.startsWith "P" then
          if let some k := (nm.drop 1).toString.toNat? then
            let args ← instantiateMVars a'.appArg!
            let src? ← if !args.hasMVar && (← argGhostOnly args) then
                let fmt ← withOptions (fun o => ((o.setBool `pp.coercions.types true).setBool
                  `pp.deepTerms true).set `pp.maxSteps (1000000 : Nat)) (ppExpr args)
                -- the specification is a function of the program's tags only
                let src := (((toString fmt).replace "\n" " ").replace "  " " ").replace "prog.tags" "tags"
                pure (if usesIdent src "prog" then none else some src)
              else pure none
            handed? := some (k, src?)
            let shown := (toString (← ppExpr args)).replace "\n" " "
            handedShown := if shown.length > 240 then (shown.take 240).toString ++ "…" else shown
            continue
      let some (h, b, o, ty) := cellArgs? a | continue
      let b := b.consumeMData
      unless b.isFVar do continue
      let some d := nodeOfBlock? (← b.fvarId!.getUserName) | continue
      let some k ← offsetOf? d o | continue
      if ty.hasMVar || ty.hasFVar then continue
      let some cty ← (try some <$> evalCTy ty catch _ => pure none) | continue
      cells := cells.push (d, k, cty, h)
      if a.appArg!.consumeMData.isAppOfArity ``Machine.Val.ptr 2 then ptrCells := ptrCells.push (d, k)
    return { res with stepError := err, cells, callPtrCells := ptrCells, handed?, handedShown }
  -- at an element of an array the assertion owns: the condition on the index the step could
  -- not prove
  if (pos.splitOn "under indexIdxF").length > 1 then
    Index.bounds.set #[]
    let s ← saveState
    let mut stepErr := ""
    let mut need? : Option String := none
    let mut needSrcs : Array String := #[]
    let mut needNever := false
    try
      Index.recordBounds.set true
      setGoals [g]
      Tactic.withoutRecover <| Term.withoutErrToSorry <| evalTactic (← `(tactic| pcm_step_index))
    catch e => stepErr ← e.toMessageData.toString
    finally Index.recordBounds.set false
    if let some c := (← Index.bounds.get)[0]? then
      need? := some ((toString (← ppExpr c)).replace "\n" " ")
      let bare? ← needSource g c false
      if bare? == some "False" then needNever := true
      else
        if let some guarded ← needSource g c true then
          if bare?.isSome && bare? != some guarded then needSrcs := needSrcs.push guarded
        if let some bare := bare? then needSrcs := needSrcs.push bare
    s.restore
    if need?.isSome then
      return { res with stepError := stepErr, need?, needSrcs, needNever, indexNeed := true }
  let some (_, extCells) ← watched (← `(tactic| first | pcm_step_ext | pcm_step_bits))
    | return { res with stepError := "the step succeeded when retried" }
  let some (err, stepCells) ← watched (← `(tactic| pcm_step))
    | return { res with stepError := "the step succeeded when retried" }
  -- `pcm_step` asks for a cell with the declared type of the object, so its requests are the
  -- ones to follow. An alternative of an extension that does not apply may have asked for a
  -- byte before it failed: the extensions' requests count where `pcm_step` asks for a `_Bool`
  -- or a bit-field (which only they read and write), and where `pcm_step` asks for nothing.
  let mut cells : Array (Nat × Nat × C99.CTy × Name) := #[]
  if stepCells.isEmpty then cells := extCells
  else
    for c in stepCells do
      if isByteOwned c.2.2.1 then
        cells := cells ++ extCells.filter fun e =>
          e.1 == c.1 && e.2.1 == c.2.1 && !isByteOwned e.2.2.1
      cells := cells.push c
  -- an arithmetic operation that the guards do not show defined: say what it needs
  let mut need? : Option String := none
  let mut needSrcs : Array String := #[]
  let mut needNever := false
  if cells.isEmpty then
    let s ← saveState
    try
      setGoals [g]
      -- at an increment of a cell the operator is under the rule for the cell
      let atIncDec := (pos.splitOn "under incDecF").length > 1
      if atIncDec then
        evalTactic (← `(tactic| (
          refine SepLogic.PCM.WP.incDec_pointsToRW rfl rfl rfl
            (by first | pcm_nomods | pcm_ext_mods) (by pcm_get_st) ?_
          intro _hcan
          try (obtain ⟨_rbv, _hveq⟩ := SepLogic.PCM.canon_int_eq _hcan; subst _hveq))))
      else
        evalTactic (← `(tactic| try pcm_open_canon))
      let g' ← getMainGoal
      let openStep ← if atIncDec then some <$> `(tactic| refine ⟨?_, ?_, ?h, ?_, ?_⟩) else pure none
      if let some c ← Arith.needOf g' openStep then
        need? := some ((← Arith.describeNeed g' c).replace "\n" " ")
        let bare? ← needSource g' c false
        if bare? == some "False" then needNever := true
        else
          if let some guarded ← needSource g' c true then
            if bare?.isSome && bare? != some guarded then needSrcs := needSrcs.push guarded
          if let some bare := bare? then needSrcs := needSrcs.push bare
    catch _ => pure ()
    s.restore
  return { res with stepError := err, cells, need?, needSrcs, needNever }

/-- Run after `pcm_run` by the inference: closes the goals the weak postcondition leaves and
reports the first goal that is still open. -/
elab "pcm_infer_probe" : tactic => do
  let gs ← getGoals
  let mut rest : List MVarId := []
  let mut closed := false
  for g in gs do
    if ← g.isAssigned then continue
    if ← closeTrue g then closed := true else rest := rest ++ [g]
  match rest with
  | [] =>
    probeOut.set (.done closed)
    setGoals []
  | g :: _ =>
    let st ← analyse g
    probeOut.set (.stuck st)
    throwError "pcm_infer_probe: stuck"

/-! ## 6. The command -/

/-- Elaborate a text of commands in the current scope; the state is restored afterwards.
Returns the error and warning messages. -/
def elabText (text : String) : CommandElabM (Array String) := do
  let saved ← get
  modify fun s => { s with messages := {} }
  let ictx := Parser.mkInputContext text "<pcm_infer_fn>"
  let parseMsgs ← try
      withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) do
        let mut mps : Parser.ModuleParserState := {}
        let mut parseMsgs : MessageLog := {}
        repeat
          let scope ← getScope
          let pmctx : Parser.ParserModuleContext :=
            { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace,
              openDecls := scope.openDecls }
          let (cmd, mps', msgs') := Parser.parseCommand ictx pmctx mps parseMsgs
          mps := mps'
          parseMsgs := msgs'
          if Parser.isTerminalCommand cmd then break
          elabCommand cmd
        pure parseMsgs
    catch e =>
      logError e.toMessageData
      pure {}
  let msgs := (← get).messages.toList ++ parseMsgs.toList
  let mut out : Array String := #[]
  for m in msgs do
    if m.severity == .error || m.severity == .warning then
      out := out.push (← m.data.toString)
  set saved
  return out

/-- Whether `fld` is a member of an unnamed struct or union member of `ty`, at any depth. The
semantics has no layout for such a member (`C99.fieldLayout?` looks at the named members of
`ty` only), so an access to it does not step. -/
partial def inUnnamedMember (tags : C99.TypeEnv) (ty : C99.CTy) (fld : String) : Bool :=
  let flds : List (String × C99.CTy) := match ty.unqual with
    | .anonStruct f | .anonUnion f => f
    | .structTy tag | .unionTy tag =>
      match tags.lookup tag with
      | some (.structDef f _) | some (.unionDef f _) => f
      | _ => []
    | _ => []
  flds.any fun (n, t) =>
    n == "" && ((C99.fieldLayout? tags t fld).isSome || inUnnamedMember tags t fld)

/-- The first lines of a message, on one line (for reports). -/
def firstLine (s : String) : String :=
  let ls := (s.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  -- metavariable numbers change with every run: leave them out
  let ls := (ls.take 3).map fun l =>
    " ".intercalate ((l.splitOn " ").filter (!·.startsWith "?m."))
  let l := " ".intercalate ls
  if l.length > 200 then (l.take 200).toString else l

/-- What the translation unit says about names. -/
structure UnitInfo where
  tags? : Option C99.TypeEnv := none
  /-- Global variables of the unit with their allocated types, then the extern declarations. -/
  globals : List (String × C99.CTy) := []
  /-- Functions defined or declared in the unit. -/
  fns : List String := []
  /-- Their types, as the program's table of prototypes has them (`C99.Sem.progOfTUs`). -/
  protos : List (String × C99.FnSig) := []

/-- Short reason for a step that cannot be repaired by a cell or a layout fact. -/
def classify (st : ProbeStuck) : String :=
  let has (s : String) := (st.pos.splitOn s).length > 1
  if st.foreignPtr then
    s!"dereferenced pointer is not in the footprint (computed, or merged at a join): {st.derefSrc}"
  else if has "callFnF" || has "callArgF" then "call: " ++ firstLine st.stepError
  else if has "under indexIdxF" && st.cells.isEmpty then
    "index is not a literal, and the array does not start where a pointer of the footprint points: " ++
      firstLine st.stepError
  else if has "whileStmt" || has "forStmt" || has "doWhileStmt" || has "forCond" ||
      has "whileCond" then "loop: " ++ firstLine st.stepError
  else if let some need := st.need? then
    s!"an arithmetic operation is not shown defined; need={need.take 400}"
  else s!"step failed{st.operands}: " ++ firstLine st.stepError

/-- At an arithmetic operation that is not shown defined: assume its condition. The condition
is first assumed under the guards of its path; if the step still fails, without them; if it
still fails, the inference gives up. Where the condition is not over the ghosts and the body
has integer parameters, the proof is first made to replace their values by their ghosts. -/
def needUpdate (fi : FnInfo) (fp : Footprint) (st : ProbeStuck) : Option Footprint := do
  guard (st.need?.isSome && !st.foreignPtr && !st.needNever)
  let comps := ghostComps fi fp
  -- the names of the proof (`_x<i>`; `_g` for a single ghost) as ghost components
  let canon (c : String) : String := mapIdents c fun t =>
    if t == "_g" then comps[0]?.map (·.1)
    else if t.startsWith "_x" then some (t.drop 1).toString
    else none
  let cands := st.needSrcs.map canon
  match cands.back? with
  | none =>
    guard (!fp.substInts && fi.params.any fun | .int _ => true | _ => false)
    return { fp with substInts := true }
  | some bare =>
    match fp.needs.findIdx? (·.2 == bare) with
    | some j =>
      guard (fp.needs[j]!.1 != bare)
      return { fp with needs := fp.needs.set! j (bare, bare) }
    | none => return { fp with needs := fp.needs.push (cands[0]!, bare) }

/-- The constants `<fn>_inferred_spec` of the environment. -/
def findSpecs (fn : String) : CoreM (Array Name) := do
  let target := s!"{fn}_inferred_spec"
  return (← getEnv).constants.fold (init := #[]) fun acc n _ =>
    match n with
    | .str _ last => if last == target then acc.push n else acc
    | _ => acc

/-- Callees without an inferred specification are handed a precondition (`PCMFnSpec.handed`);
without this option the inference stops at their call. -/
register_option pcm.infer.handed : Bool :=
  { defValue := true, descr := "pcm_infer_fn: hand a precondition to a callee without a specification" }

/-- Is the specification one a call is stepped with: a function of `tags` and blocks? One that
is handed a precondition itself has more parameters. -/
def plainSpec (n : Name) : CoreM Bool := do
  let rec go (t : Expr) : Bool := match t with
    | .forallE _ d b bi => bi == .default && !d.isSort && !d.isForall && go b
    | _ => true
  return go (← getConstInfo n).type

/-- At the name of a function the body calls: assume that the callee meets the specification
inferred for it (a constant `<fn>_inferred_spec` of the environment, the one of the caller's
unit when there are several). A callee without one is handed a precondition, a parameter of
the caller's specification. `none` when this is not the case to handle; an error when there is
no specification and the callee is variadic or not declared in the unit. -/
def callUpdate (fi : FnInfo) (ui : UnitInfo) (fp : Footprint) (st : ProbeStuck) :
    CoreM (Option (Except String Footprint)) := do
  let some x := st.var? | return none
  unless (st.pos.splitOn "callFnF").length > 1 &&
    (ui.fns.contains x || (ui.protos.lookup x).isSome) do return none
  if fp.calls.any (·.fn == x) then return none
  let specs ← (← findSpecs x).filterM plainSpec
  let pre := fi.fnConst.getPrefix
  let spec? := match specs.filter (fun n => pre.isPrefixOf n || n.getPrefix.isPrefixOf pre) with
    | #[n] => some n
    | _ => if specs.size == 1 then some specs[0]! else none
  let some spec := spec?
    | unless specs.isEmpty do
        return some (.error s!"call: {specs.size} inferred specifications for {x}")
      unless pcm.infer.handed.get (← getOptions) do
        return some (.error s!"call: no inferred specification for {x}")
      match ui.protos.lookup x with
      | some (ret, ptys, false) =>
        return some (.ok { fp with
          calls := fp.calls.push { fn := x, spec := .anonymous, blocks := 0, handed? := some (ret, ptys, false) } })
      | some _ => return some (.error s!"call: {x} is variadic and has no specification")
      | none => return some (.error s!"call: no inferred specification for {x}, and no prototype in the unit")
  -- `TypeEnv → BlockId → … → PCMFnSpec`
  let ty := (← getConstInfo spec).type
  let rec arity (t : Expr) (n : Nat) : Nat := match t with
    | .forallE _ _ b _ => arity b (n + 1)
    | _ => n
  let blocks := arity ty 0 - 1
  return some (.ok { fp with calls := fp.calls.push { fn := x, spec, blocks } })

/-- At a call of a callee without a specification: own its precondition at the arguments of the
call. The arguments must be over the ghosts of the specification (where an integer argument of
the body is passed on, the proof is first made to replace its value by its ghost). -/
def handedUpdate (fi : FnInfo) (fp : Footprint) (st : ProbeStuck) :
    Option (Except String Footprint) := do
  let (k, src?) ← st.handed?
  let fn := (fp.calls[k]?.map (·.fn)).getD "?"
  match src? with
  | none =>
    if !fp.substInts && fi.params.any (fun | .int _ => true | _ => false) then
      return .ok { fp with substInts := true }
    return .error s!"call: an argument of {fn}, which has no specification, is not over the ghosts of the specification (it is computed, the address of a local, or the result of a call): {st.handedShown}"
  | some src =>
    let comps := ghostComps fi fp
    -- the names of the proof (`_x<i>`; `_g` for a single ghost) as ghost components
    let src := mapIdents src fun t =>
      if t == "_g" then comps[0]?.map (·.1)
      else if t.startsWith "_x" then some (t.drop 1).toString
      else none
    if (fp.handed.filter (· == (k, src))).size ≥ 3 then
      return .error s!"call: the precondition handed to {fn} is owned but the call still fails: {firstLine st.stepError}"
    return .ok { fp with handed := fp.handed.push (k, src) }

/-- Turn a probe result into an update of the footprint, or a failure reason. -/
def update (ui : UnitInfo) (fp : Footprint) (st : ProbeStuck) :
    Except String Footprint := Id.run do
  -- a dereferenced pointer that is the ghost value `v<c>` of a pointer cell: a new node
  if st.foreignPtr then
    if let some (nd, k) := st.derefCell? then
      if let some ci := fp.cells.findIdx? (fun c => c.node == nd && c.off == k) then
        let c := fp.cells[ci]!
        if C99.Logic.scalarKind? c.ty matches some .ptr then
          if c.pointee.isNone && c.mode != .any then
            let d := fp.nodes.size
            return .ok { fp with
              nodes := fp.nodes.push (.pointee ci)
              cells := fp.cells.set! ci { c with pointee := some d } }
    return .error (classify st)
  -- a store into an array owned for reading: it is owned for writing
  if let some d := st.store? then
    if let some j := fp.slices.findIdx? (fun s => s.node == d && !s.write) then
      return .ok { fp with slices := fp.slices.set! j { fp.slices[j]! with write := true } }
  if st.indexNeed then
    return .error s!"an index is not shown to be within its array, and the condition is not over the ghosts of the specification; need={((st.need?.getD "").take 400).toString}"
  if let some (i, k, _, _) := st.cells[0]? then
    if fp.slices.any (·.node == i) then
      return .error s!"cell at offset {k} of node {i}, whose block is owned as an array: {firstLine st.stepError}"
  -- `a[i]` with `i` a value and `a` the pointer of a node: the node's block is an array, owned
  -- as a whole
  if st.cells.isEmpty && (st.pos.splitOn "under indexIdxF").length > 1 then
    if let some (d, el) := st.index? then
      if fp.slices.any (·.node == d) then
        return .error s!"the array of node {d} is owned but the step still fails: {firstLine st.stepError}"
      if C99.Logic.scalarKind? el matches none then
        return .error s!"array of non-scalar elements {ctySrc el} (node {d})"
      -- the cells of the block the body reads at a literal index are elements of the array
      let mut cells := fp.cells
      for ci in [0:cells.size] do
        let c := cells[ci]!
        if c.node == d && !c.dead then
          if c.pointee.isSome || c.isBool || !(C99.CTy.unqual c.ty == el) then
            return .error s!"the block of node {d} is indexed with a value and also owned as cells of another type"
          cells := cells.set! ci { c with dead := true }
      let len? : Option Nat := match fp.nodes[d]? with
        | some (.global _ ty) =>
          match C99.CTy.unqual ty with
          | .array _ n => n
          | _ => none
        | _ => none
      return .ok { fp with cells, slices := fp.slices.push { node := d, ty := el, len? } }
  -- A `_Bool` object and a bit-field within one byte are owned as that byte. Their rules ask
  -- for the byte, the general rules for a cell of the declared type that no atom can be: such
  -- a miss says what the object is, and counts as a request only when it is the only one.
  let isBoolTy (t : C99.CTy) : Bool := C99.CTy.unqual t matches .bool
  let boolAt (i k : Nat) : Bool := st.cells.any fun (i', k', t, _) => i' == i && k' == k && isBoolTy t
  let bytes := st.cells.filter fun (_, _, t, _) => !isByteOwned t
  let found := if bytes.isEmpty then st.cells else bytes
  if let some (i, k, cty, _) := found[0]? then
    if let .bitField _ w sh := C99.CTy.unqual cty then
      if sh + w > 8 then
        return .error s!"bit-field member (offset {k} of node {i}): not within one byte"
    let isBool := boolAt i k
    -- the byte of a bit-field is read by every store into it: never a cell without value
    let isBits := C99.CTy.unqual cty matches .bitField ..
    let cty := if isByteOwned cty then C99.CTy.int .u8 else cty
    if C99.Logic.scalarKind? cty matches none then
      return .error s!"cell of non-scalar type {ctySrc cty} (offset {k} of node {i})"
    let heads := (found.filter fun (i', k', _, _) => i' == i && k' == k).map (·.2.2.2)
    match fp.cells.findIdx? (fun c => c.node == i && c.off == k) with
    | some ci =>
      let c := fp.cells[ci]!
      if isBool && !c.isBool then
        return .ok { fp with cells := fp.cells.set! ci { c with isBool := true } }
      if !(c.ty == cty) && !(C99.CTy.unqual c.ty == C99.CTy.unqual cty) then
        return .error s!"cell at offset {k} of node {i} needed with two types"
      let widen := match c.mode with
        | .read => heads.contains ``SepLogic.PCM.PointsToRW || heads.contains ``SepLogic.PCM.PointsToAny
        | .any => heads.contains ``SepLogic.PCM.PointsTo || heads.contains ``SepLogic.PCM.PointsToRW
        | .rw => false
      if widen then
        if c.pointee.isSome then
          return .error s!"pointer cell at offset {k} of node {i} is dereferenced and stored to"
        return .ok { fp with cells := fp.cells.set! ci { c with mode := .rw } }
      -- a callee dereferences the pointer the cell holds: its pointee is a node
      if st.callPtrCells.contains (i, k) && c.pointee.isNone && c.mode == .read &&
          C99.Logic.scalarKind? c.ty matches some .ptr then
        let d := fp.nodes.size
        return .ok { fp with
          nodes := fp.nodes.push (.pointee ci)
          cells := fp.cells.set! ci { c with pointee := some d } }
      return .error s!"cell at offset {k} of node {i} is owned but the step still fails: {firstLine st.stepError}"
    | none =>
      let mode :=
        if heads.contains ``SepLogic.PCM.PointsTo then Mode.read
        else if heads.contains ``SepLogic.PCM.PointsToAny && !isBits then Mode.any
        else Mode.rw
      return .ok { fp with cells := fp.cells.push { node := i, off := k, ty := cty, mode, isBool } }
  -- a layout fact
  if let some (sty, fld) := st.arrow? then
    if let some l := fp.layouts.find? (fun l => l.sty == sty && l.field == fld) then
      -- a member read as a value: its cell, unless the member is an array (which decays)
      if let some (d, k) := st.memberRead? then
        if !(C99.CTy.unqual l.fty matches .array ..) then
          if let .bitField _ w sh := C99.CTy.unqual l.fty then
            if sh + w > 8 then
              return .error s!"bit-field member (offset {k + l.off} of node {d}): not within one byte"
          let isBool := C99.CTy.unqual l.fty matches .bool
          let fty := if isByteOwned l.fty then C99.CTy.int .u8 else l.fty
          if C99.Logic.scalarKind? fty matches none then
            return .error s!"cell of non-scalar type {ctySrc l.fty} (offset {k + l.off} of node {d})"
          match fp.cells.findIdx? (fun c => c.node == d && c.off == k + l.off) with
          | none =>
            return .ok { fp with
              cells := fp.cells.push
                { node := d, off := k + l.off, ty := fty, mode := .read, isBool } }
          | some ci =>
            let c := fp.cells[ci]!
            if c.mode == .any then
              return .ok { fp with cells := fp.cells.set! ci { c with mode := .rw } }
      -- the field's offset must be in reach of the node's pointer
      if let some (d, k) := st.arrowNode? then
        if hasOffsetNode fp d && !fp.reach.contains (d, k + l.off) &&
            !fp.cells.any (fun c => c.node == d && c.off ≥ k + l.off) &&
            !fp.reach.any (fun (d', r) => d' == d && r ≥ k + l.off) then
          return .ok { fp with reach := fp.reach.push (d, k + l.off) }
      return .error s!"layout of {fld} is assumed but the step still fails: {firstLine st.stepError}"
    let some tags := ui.tags? | return .error "no translation unit to compute a layout from"
    match C99.fieldLayout? tags sty fld with
    | some (off, fty) =>
      return .ok { fp with layouts := fp.layouts.push { sty, field := fld, off, fty } }
    | none =>
      if inUnnamedMember tags sty fld then
        return .error s!"field {fld} is a member of an unnamed struct or union member, for which the semantics has no layout"
      return .error s!"no layout for field {fld}"
  -- an enumeration constant or a global (a function name under a call frame is a call)
  let isCall := (st.pos.splitOn "callFnF").length > 1 || (st.pos.splitOn "callArgF").length > 1
  if let some x := st.var? then
    -- an enumeration constant or a global among the arguments of a call is not the callee
    if isCall && (ui.fns.contains x || (ui.protos.lookup x).isSome) then
      return .error (classify st)
    if let some tags := ui.tags? then
      if let some i := C99.Sem.enumConst? tags x then
        if fp.enums.any (·.1 == x) then
          return .error s!"enumeration constant {x} is assumed but the step still fails: {firstLine st.stepError}"
        return .ok { fp with enums := fp.enums.push (x, i) }
    if let some ty := ui.globals.lookup x then
      if fp.nodes.any (fun | .global y _ => y == x | _ => false) then
        return .error s!"global {x} is assumed but the step still fails: {firstLine st.stepError}"
      return .ok { fp with nodes := fp.nodes.push (.global x ty) }
    if ui.fns.contains x then
      return .error s!"function designator {x} (not under a call): {firstLine st.stepError}"
    return .error s!"reading name {x} (not an enumeration constant or a variable of the unit): {firstLine st.stepError}"
  return .error (classify st)

/-- On a failed inference, also print the last candidate (with `pcm_infer_probe` in its proof). -/
register_option pcm.infer.debug : Bool := { defValue := false, descr := "print the last candidate of a failed pcm_infer_fn" }

syntax (name := pcmInferFn) "pcm_infer_fn " ident (" as " ident)? : command

/-- Run the elaboration of one candidate text and read the probe. -/
def runOnce (text : String) : CommandElabM (ProbeResult × Array String) := do
  probeOut.set .none
  let errs ← elabText text
  return (← probeOut.get, errs)

/-- The variables a name can denote in the body of `fn`: its statics first (they come first in
the environment the body starts with), then the unit's own globals with the type `initProg`
allocates them with, then the extern declarations. -/
def unitGlobals (items : List C99.TopItem) (fn : C99.FnDef) : List (String × C99.CTy) :=
  let statics := (C99.Sem.collectFnStatics fn.body).map fun d =>
    (d.name, C99.Sem.resolveDeclTy d.ty d.init?)
  let own := (C99.Sem.tuOwnGlobals items).map fun (_, d) => (d.name, C99.Sem.resolveDeclTy d.ty d.init?)
  let ext := items.filterMap fun
    | .globalDecl _ d => some (d.name, C99.Sem.resolveDeclTy d.ty d.init?)
    | _ => none
  statics ++ own ++ ext

/-- `pcm_infer_fn f [as thm]`: infer the footprint of the loop-free function `f` (a `FnDef`) and
print a specification and its proof. -/
@[command_elab pcmInferFn] def elabInferFn : CommandElab := fun stx => do
  let fnId := stx[1]
  let fnConst ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo fnId
  let fnDef ← liftTermElabM <| evalFnDef (mkConst fnConst)
  let cName := fnDef.name
  let thmName : Name :=
    if stx[2].getNumArgs > 0 then stx[2][1].getId else Name.mkSimple s!"{cName}_inferred"
  let specName := thmName.appendAfter "_spec"
  -- a `_Bool` argument arrives as its byte, `.int .u8 c` with `c ≤ 1` (`AutoBoolParam.lean`)
  let isBool := fun (p : C99.Param) => C99.CTy.unqual p.ty matches .bool
  let params := fnDef.params.toArray.map fun p =>
    if isBool p then ParamKind.int .u8 else
    match C99.Logic.scalarKind? p.ty with
    | some (.int k) => ParamKind.int k
    | some .ptr => ParamKind.ptr
    | _ => ParamKind.other
  let isVoid := C99.CTy.unqual fnDef.retTy == .void
  let fi : FnInfo :=
    { fnConst, cName, params, boolParam := fnDef.params.any isBool, isVoid, specName, thmName }
  -- the translation unit: `<prefix>.<tu>_fn_<name>` was defined next to `<prefix>.<tu>`
  let last := fnConst.getString!
  let items? ← liftTermElabM do
    match last.splitOn "_fn_" with
    | tu :: _ :: _ =>
      let tuConst := fnConst.getPrefix ++ Name.mkSimple tu
      if (← getEnv).contains tuConst then
        try some <$> evalItems (mkApp (mkConst ``C99.TU.items) (mkConst tuConst))
        catch _ => pure none
      else pure none
    | _ => pure none
  let ui : UnitInfo := match items? with
    | some items =>
      { tags? := some (C99.collectTagEnv items), globals := unitGlobals items fnDef
        fns := items.filterMap fun
          | .fnDef f => some f.name
          | .fnProto _ _ nm _ _ => some nm
          | _ => none
        protos := items.filterMap (fun
          | .fnDef f => some (f.name, (f.retTy, f.params.map (·.ty), f.variadic))
          | .fnProto _ r nm ps v => some (nm, (r, ps.map (·.ty), v))
          | _ => none) ++ C99.Sem.stdLibcProtos }
    | none => {}
  let mut fp : Footprint := { nodes := (Array.range params.size).map Node.param }
  let mut runs := 0
  let mut result : Except String Footprint := .error "run limit (40) reached"
  let mut stuckAt := "-"
  while runs < 40 do
    runs := runs + 1
    let text := render fi fp true
    let (pr, errs) ← runOnce text
    match pr with
    | .done ct =>
      result := .ok { fp with closeTrue := ct }
      break
    | .none =>
      stuckAt := "elaboration"
      result := .error s!"the candidate did not elaborate: {firstLine (errs[0]?.getD "")}"
      break
    | .stuck st =>
      stuckAt := st.pos
      if st.needNever then
        result := .error s!"the body needs a condition that holds for no value (an index before the pointer its array is owned from, or an operation that is never defined); need={((st.need?.getD "").take 300).toString}"
        break
      if let some fp' := needUpdate fi fp st then
        fp := fp'
        continue
      match ← liftCoreM (callUpdate fi ui fp st) with
      | some (.ok fp') =>
        fp := fp'
        continue
      | some (.error e) =>
        result := .error e
        break
      | none => pure ()
      match handedUpdate fi fp st with
      | some (.ok fp') =>
        fp := fp'
        continue
      | some (.error e) =>
        result := .error e
        break
      | none => pure ()
      match update ui fp st with
      | .ok fp' => fp := fp'
      | .error e =>
        result := .error e
        break
  match result with
  | .error reason =>
    logInfo m!"PCM_INFER_FAILED fn={cName} at={stuckAt} reason={reason}"
    if pcm.infer.debug.get (← getOptions) then
      logInfo m!"PCM_INFER_LAST_CANDIDATE\n{render fi fp true}"
  | .ok fpDone =>
    let atoms := (sortedCells fpDone).size + fpDone.slices.size
    let needsNote := (if fpDone.slices.isEmpty then "" else s!" arrays={fpDone.slices.size}") ++
      (if fpDone.needs.isEmpty then "" else s!" needs={fpDone.needs.size}") ++
      (if fpDone.calls.isEmpty then "" else s!" calls={fpDone.calls.size}") ++
      (if fpDone.handed.isEmpty then "" else s!" handed={fpDone.handed.size}")
    -- with the footprint handed back, when the body proves that too
    let backText := render fi fpDone false true
    let backErrs ← if atoms > 0 && !fpDone.slices.any (·.write) then elabText backText
      else pure #["no cell, or an array that is stored into"]
    if backErrs.isEmpty then
      logInfo m!"PCM_INFERRED fn={cName} atoms={atoms} runs={runs}{needsNote} post=footprint\n{backText}"
    else
      if atoms > 0 && pcm.infer.debug.get (← getOptions) then
        logInfo m!"PCM_INFER_NO_FOOTPRINT_POST fn={cName}: {backErrs[0]!}"
      let text := render fi fpDone false
      let errs ← elabText text
      if errs.isEmpty then
        logInfo m!"PCM_INFERRED fn={cName} atoms={atoms} runs={runs}{needsNote}\n{text}"
      else
        logInfo m!"PCM_INFER_FAILED fn={cName} at=final-check reason={firstLine errs[0]!}"

end Infer

end SepLogic.PCM
