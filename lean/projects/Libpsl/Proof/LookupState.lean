import Libpsl.Proof.Spec

/-!
# `LookupStringInFixedSet` (`Libpsl.Proof.Lookup`)

The DAFSA walk. Its locals `pos`, `offset`, `multibyte_start`, `return_value` and its parameter
`key` have their address taken, so they live on the stack (`stkVars`, and `key` spilled by
`VCGen.ParamSpill`); every other variable is a register.

- The loop invariant (`outerInv`, `innerInv`) keeps `pos` and `offset` inside `[graph, end]`, `key`
  inside `[key, key_end]`, `multibyte_start` null or a byte of the key (`LkState`), and changes only
  the stack cells (`Frame`).
- Termination: an iteration of the outer loop either keeps `offset` and advances `pos` (`continue`)
  or advances `offset` and sets `pos` to it (diving into a child); the measure is
  `(L - offset) * (L + 1) + (L - pos)` (`outerMeas`). The inner loop advances `offset` (`innerMeas`).
- The statements after the first `if` (`tailAnn`) are proved once (`tail_vc`) for both ways of
  reaching them.
-/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

/-! ## 1. The Annotated Body -/

/-- `size_t`. -/
abbrev sizeT : CTy := .typedef "size_t" (.int .u64)

/-- Offset of a pointer value (0 for anything else). -/
def ptrOffOf : Option Val → Int
  | some (.ptr _ o) => o.toInt
  | _ => 0

/-- Offset of the pointer held by the stack variable `x`. -/
def cellOff (s : SymState) (x : String) : Int :=
  match s.stack.lookup x with
  | some (b, ty) => ptrOffOf (Sem.readVal [] s.mem b 0 ty)
  | none => 0

/-- Offset of the pointer held by the register `x`. -/
def regOff (s : SymState) (x : String) : Int :=
  match s.regs.lookup x with
  | some (v, _) => ptrOffOf (some v)
  | none => 0

/-- Measure of the outer loop: `(L - offset) * (L + 1) + (L - pos)`. -/
def outerMeas (s : SymState) : Nat :=
  ((regOff s "end" - cellOff s "offset") * (regOff s "end" - regOff s "graph" + 1) +
    (regOff s "end" - cellOff s "pos")).toNat

/-- Measure of the inner loop: `L - offset`. -/
def innerMeas (s : SymState) : Nat := (regOff s "end" - cellOff s "offset").toNat

/-- The ghost values of a call: the graph `[gb + g0, + L)`, the key `[kb + k0, + KL)` and the
blocks of the stack variables `pos`, `offset`, `key`, `multibyte_start`. -/
structure LkVars where
  gb : BlockId
  g0 : Int64
  NL : BitVec IntKind.u64.bits
  kb : BlockId
  k0 : Int64
  NK : BitVec IntKind.u64.bits
  pB : BlockId
  oB : BlockId
  kB : BlockId
  mB : BlockId

namespace LkVars

variable (V : LkVars)

abbrev L : Nat := V.NL.toNat
abbrev KL : Nat := V.NK.toNat

/-- The stack variables, innermost first. -/
def stk : Env :=
  [("multibyte_start", V.mB, i8p), ("offset", V.oB, u8p), ("pos", V.pB, u8p), ("key", V.kB, i8p)]

/-- The registers of the function body. -/
def regs : RegEnv :=
  [("key_end", bp V.kb V.k0 V.KL, i8p), ("end", bp V.gb V.g0 V.L, u8p),
    ("key_length", .int .u64 V.NK, sizeT), ("length", .int .u64 V.NL, sizeT),
    ("graph", .ptr V.gb V.g0, u8p)]

/-- The registers of the loop body: `did_consume` and the function's. -/
def bregs (dc : BitVec IntKind.i32.bits) : RegEnv :=
  ("did_consume", .int .i32 dc, .int .i32) :: V.regs

/-- The blocks the function writes: its stack cells. -/
def cells : List BlockId := [V.pB, V.oB, V.kB, V.mB]

/-- The stack cells are distinct from each other and from the graph, the key and the table. -/
def Distinct (bt : BlockId) : Prop :=
  V.pB ≠ V.oB ∧ V.pB ≠ V.kB ∧ V.pB ≠ V.mB ∧ V.oB ≠ V.kB ∧ V.oB ≠ V.mB ∧ V.kB ≠ V.mB ∧
  ∀ c ∈ V.cells, c ≠ V.gb ∧ c ≠ V.kb ∧ c ≠ bt

/-- The memory at a point of the walk: `pos` = byte `p`, `offset` = byte `o` of the graph, `key` =
byte `j` of the key, `multibyte_start` = `mbv`. -/
def State (bt : BlockId) (m : Mem) (p o j : Nat) (mbv : Val) : Prop :=
  Region m V.gb V.g0 V.L ∧ Region m V.kb V.k0 V.KL ∧ TableReady m bt ∧
  Cell m V.pB u8p (bp V.gb V.g0 p) ∧ Cell m V.oB u8p (bp V.gb V.g0 o) ∧
  Cell m V.kB i8p (bp V.kb V.k0 j) ∧ Cell m V.mB i8p mbv ∧ MbOk V.kb V.k0 V.KL mbv ∧
  p ≤ V.L ∧ o ≤ V.L ∧ j ≤ V.KL

/-- The stack cells are stack blocks of `m`. -/
def Stacked (m : Mem) : Prop :=
  ∀ c ∈ V.cells, ∃ blk, m.blocks c = some blk ∧ blk.kind = .stack

end LkVars

/-- Invariant of the outer loop, at its test (`s0`: the state on entry to the loop). -/
def outerInv (bt : BlockId) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  s1.regs = s0.regs ∧ s1.stack = s0.stack ∧ s1.os = s0.os ∧ n = outerMeas s1 ∧
  ∃ (V : LkVars) (p o j : Nat) (mbv : Val), s0.regs = V.regs ∧ s0.stack = V.stk ∧
    V.Distinct bt ∧ V.Stacked s1.mem ∧ Frame s0.mem s1.mem V.cells ∧ V.State bt s1.mem p o j mbv

/-- Invariant of the inner loop (`did_consume == 1`): `offset` has not moved back since the loop
was entered. -/
def innerInv (bt : BlockId) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  s1.regs = s0.regs ∧ s1.stack = s0.stack ∧ s1.os = s0.os ∧ n = innerMeas s1 ∧
  ∃ (V : LkVars) (p o0 o j : Nat) (mbv : Val), s0.regs = V.bregs 1 ∧ s0.stack = V.stk ∧
    V.Distinct bt ∧ V.Stacked s1.mem ∧ Frame s0.mem s1.mem V.cells ∧
    Cell s0.mem V.pB u8p (bp V.gb V.g0 p) ∧ Cell s0.mem V.oB u8p (bp V.gb V.g0 o0) ∧
    o0 ≤ o ∧ V.State bt s1.mem p o j mbv

/-! ### Expressions and statements -/

def negOne : CExpr := .unary .neg (.lit 1)

def gnoCall : CExpr :=
  (CExpr.var "GetNextOffset").call [(CExpr.var "pos").addrOf, .var "end", (CExpr.var "offset").addrOf]

def isMatchCall : CExpr :=
  (CExpr.var "IsMatch").call [.var "offset", .var "end", .var "key", .var "multibyte_start"]

def iecmCall : CExpr :=
  (CExpr.var "IsEndCharMatch").call [.var "offset", .var "end", .var "key", .var "multibyte_start"]

def grvCall : CExpr :=
  (CExpr.var "GetReturnValue").call
    [.var "offset", .var "end", .var "multibyte_start", (CExpr.var "return_value").addrOf]

def npCall : CExpr :=
  (CExpr.var "NextPos").call
    [(CExpr.var "offset").addrOf, (CExpr.var "key").addrOf, (CExpr.var "multibyte_start").addrOf]

def eolCall : CExpr := (CExpr.var "IsEOL").call [.var "offset", .var "end"]

/-- `while (!IsEOL(offset, end) && key != key_end) { ... }` -/
def innerLoopAnn (bt : BlockId) : AnnStmt :=
  .whileLoop ((CExpr.unary .logNot eolCall).logAnd (.binary .ne (.var "key") (.var "key_end")))
    (.block [.ifStmt (.unary .logNot isMatchCall) (.returnStmt (some negOne)) none, .expr npCall])
    (innerInv bt) innerMeas

/-- `if (key != key_end && !IsEOL(offset, end)) { ... }` -/
def if0Ann (bt : BlockId) : AnnStmt :=
  .ifStmt ((CExpr.binary .ne (.var "key") (.var "key_end")).logAnd (.unary .logNot eolCall))
    (.block [.ifStmt (.unary .logNot isMatchCall) .continueStmt none,
      .expr (.assign .eq (.var "did_consume") (.lit 1)), .expr npCall, innerLoopAnn bt]) none

/-- `if (key == key_end) { int return_value; ... }` -/
def if3Ann : AnnStmt :=
  .ifStmt (.binary .eq (.var "key") (.var "key_end"))
    (.block [.stackDecl { name := "return_value", ty := .int .i32 },
      .ifStmt grvCall (.returnStmt (some (.var "return_value"))) none,
      .ifStmt (.var "did_consume") (.returnStmt (some negOne)) none, .continueStmt]) none

/-- `if (!IsEndCharMatch(offset, end, key, multibyte_start)) { ... }` -/
def if6Ann : AnnStmt :=
  .ifStmt (.unary .logNot iecmCall)
    (.block [.ifStmt (.var "did_consume") (.returnStmt (some negOne)) none, .continueStmt]) none

/-- The statements after the first `if` of the loop body. -/
def tailAnn : List AnnStmt :=
  [if3Ann, if6Ann, .expr npCall, .expr (.assign .eq (.var "pos") (.var "offset"))]

/-- The loop body. -/
def bodyAnn (bt : BlockId) : AnnStmt :=
  .block (.decl { name := "did_consume", ty := .int .i32, init? := some (.expr (.lit 0)) } ::
    if0Ann bt :: tailAnn)

/-- `while (GetNextOffset(&pos, end, &offset)) { ... }` -/
def outerLoopAnn (bt : BlockId) : AnnStmt :=
  .whileLoop gnoCall (bodyAnn bt) (outerInv bt) outerMeas

def keyEndDecl : VarDecl := { name := "key_end", ty := i8p }
def endDecl : VarDecl := { name := "end", ty := u8p }

/-- The annotated function body. -/
def lookupAnn (bt : BlockId) : AnnStmt :=
  .block [.stackDecl { name := "pos", ty := u8p, init? := some (.expr (.var "graph")) },
    .decl endDecl,
    .stackDecl { name := "offset", ty := u8p, init? := some (.expr (.var "pos")) },
    .decl keyEndDecl,
    .stackDecl { name := "multibyte_start", ty := i8p, init? := some (.expr (.lit 0)) },
    .ifStmt (.logOr (.unary .logNot (.var "graph")) (.unary .logNot (.var "key")))
      (.returnStmt (some negOne)) none,
    .expr (.assign .eq (.var "end") (.binary .add (.var "graph") (.var "length"))),
    .expr (.assign .eq (.var "key_end") (.binary .add (.var "key") (.var "key_length"))),
    outerLoopAnn bt, .returnStmt (some negOne)]

theorem lookupAnn_erase (bt : BlockId) :
    (lookupAnn bt).erase = lookupTU_fn_LookupStringInFixedSet.body := rfl

/-! ## 2. Stack Cells -/

private theorem cell_of_writeBytes {m m' : Mem} {cb : BlockId} {blk : Block} {ty el : CTy} {v : Val}
    {bs : List MemByte} (hb : m.blocks cb = some blk) (hp : blk.perm = .rw)
    (hin : Mem.inBounds blk 0 8 = true) (hal : Mem.isAligned blk 0 8 = true)
    (hty : ty.unqual = .ptr el) (hwb : m.writeBytes cb 0 bs = some m') (hlen : bs.length = 8)
    {d : Mem.DecodedPtr} (hdec : Mem.decodePtr bs = some d)
    (hv : (d = .null ∧ v = .null) ∨ ∃ pb po, d = .ptr pb po ∧ v = .ptr pb po) :
    Cell m' cb ty v ∧ m'.nextBlock = m.nextBlock ∧ (∀ b, b ≠ cb → m'.blocks b = m.blocks b) ∧
      ∃ blk', m'.blocks cb = some blk' ∧ BlockMetaEq blk blk' := by
  have hblk' := writeBytes_blocks_eq hb hwb
  have hrd := readBytes_writeBytes_same hb hwb
  rw [hlen] at hrd
  refine ⟨⟨_, hblk', hp, ?_, ?_, fun tags => ?_⟩, writeBytes_nextBlock hwb,
    fun b hne => writeBytes_blocks_ne hwb hne, _, hblk', rfl, rfl, rfl, rfl, rfl⟩
  · simpa [Mem.inBounds] using hin
  · simpa [Mem.isAligned] using hal
  · unfold Sem.readVal
    rw [hty]
    have hal' : Mem.isAligned { blk with bytes := (fun i =>
        if (0 : Int64).toInt.toNat ≤ i ∧ i < (0 : Int64).toInt.toNat + bs.length then
          bs[i - (0 : Int64).toInt.toNat]?.getD .undef
        else blk.bytes i) } 0 8 = true := by
      simpa [Mem.isAligned] using hal
    rcases hv with ⟨rfl, rfl⟩ | ⟨pb, po, rfl, rfl⟩ <;>
      simp only [hblk', bind, Option.bind, hrd, hdec, pure, hal', guard_true]

/-- Storing a pointer (or null) into an 8-byte, aligned, writable variable, whatever it held. -/
theorem cell_store {m : Mem} {cb : BlockId} {blk : Block} {ty el : CTy} {v : Val}
    (hb : m.blocks cb = some blk) (hp : blk.perm = .rw) (hin : Mem.inBounds blk 0 8 = true)
    (hal : Mem.isAligned blk 0 8 = true) (hty : ty.unqual = .ptr el) (hnc : ty.isConst = false)
    (hv : v = .null ∨ ∃ pb po, v = .ptr pb po) :
    ∃ m', Sem.writeVal m cb 0 ty v = some m' ∧ Cell m' cb ty v ∧
      m'.nextBlock = m.nextBlock ∧ (∀ b, b ≠ cb → m'.blocks b = m.blocks b) ∧
      ∃ blk', m'.blocks cb = some blk' ∧ BlockMetaEq blk blk' := by
  obtain ⟨m', hw⟩ := writeVal_ptr_some hnc hty hb hp hal hin hv
  refine ⟨m', hw, ?_⟩
  rcases hv with rfl | ⟨pb, po, rfl⟩
  · have hwb : m.writeBytes cb 0 Mem.encodeNull = some m' := by
      unfold Sem.writeVal at hw
      simpa [hnc, hb, hty, hal, bind, Option.bind] using hw
    exact cell_of_writeBytes hb hp hin hal hty hwb (by simp) decodePtr_encodeNull (Or.inl ⟨rfl, rfl⟩)
  · have hwb : m.writeBytes cb 0 (Mem.encodePtr pb po) = some m' := by
      unfold Sem.writeVal at hw
      simpa [hnc, hb, hty, hal, bind, Option.bind] using hw
    exact cell_of_writeBytes hb hp hin hal hty hwb rfl (decodePtr_encodePtr ..)
      (Or.inr ⟨_, _, rfl, rfl⟩)

/-- A pointer variable declared with an initialiser: a fresh 8-byte stack block holding `v`. -/
theorem alloc_store {tags : TypeEnv} {m : Mem} {bid : BlockId} (hle : m.nextBlock ≤ bid)
    {ty el : CTy} (hty : ty.unqual = .ptr el) (hnc : ty.isConst = false)
    (hsz : sizeofTy tags ty = 8) (hal8 : alignofTy tags ty = 8) {base : UInt64}
    {h1 : max 1 (sizeofTy tags ty) < ptrDiffLimit} {h2 : 0 < max 1 (alignofTy tags ty)}
    (hba : base.toNat % max 1 (alignofTy tags ty) = 0) {v : Val}
    (hv : v = .null ∨ ∃ pb po, v = .ptr pb po) :
    ∃ m2, Sem.writeVal (allocAt m bid hle (max 1 (sizeofTy tags ty)) (max 1 (alignofTy tags ty))
        .rw .stack base (fun _ => .undef) h1 h2 hba) bid 0 ty v = some m2 ∧
      Cell m2 bid ty v ∧ m2.nextBlock = bid + 1 ∧ (∀ b, b ≠ bid → m2.blocks b = m.blocks b) ∧
      m.blocks bid = none ∧ ∃ blk, m2.blocks bid = some blk ∧ blk.kind = .stack := by
  have hb := allocAt_blocks_eq m bid hle (max 1 (sizeofTy tags ty)) (max 1 (alignofTy tags ty))
    .rw .stack base (fun _ => .undef) h1 h2 hba
  have hin : Mem.inBounds ⟨max 1 (sizeofTy tags ty), max 1 (alignofTy tags ty), .rw, .stack, base,
      fun _ => .undef, h1, h2, hba⟩ 0 8 = true := by
    rw [inBounds_iff]; simp [hsz]
  have hal : Mem.isAligned ⟨max 1 (sizeofTy tags ty), max 1 (alignofTy tags ty), .rw, .stack, base,
      fun _ => .undef, h1, h2, hba⟩ 0 8 = true := by
    rw [isAligned_iff]; simp only [hal8] at hba; simpa using hba
  obtain ⟨m2, hw, hc, hnb, hne, blk', hblk', hmeta⟩ := cell_store hb rfl hin hal hty hnc hv
  refine ⟨m2, hw, hc, by rw [hnb]; rfl, fun b hb' => by rw [hne b hb', allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hb'],
    m.fresh bid hle, blk', hblk', ?_⟩
  exact hmeta.2.2.2.1

/-- A region survives changes to other blocks when the changed block did not exist before. -/
theorem Region.of_fresh {m m' : Mem} {b c : BlockId} {o0 : Int64} {len : Nat}
    (h : Region m b o0 len) (hc : m.blocks c = none) (hne : ∀ x, x ≠ c → m'.blocks x = m.blocks x) :
    Region m' b o0 len := by
  have hbc : b ≠ c := by
    intro hbc; subst hbc; obtain ⟨blk, hb, _⟩ := h; rw [hb] at hc; cases hc
  exact h.of_blocks_eq (hne b hbc)

theorem Cell.read {m : Mem} {cb : BlockId} {ty : CTy} {v : Val} (h : Cell m cb ty v) (tags : TypeEnv) :
    Sem.readVal tags m cb 0 ty = some v := by
  obtain ⟨_, _, _, _, _, hrd⟩ := h
  exact hrd tags

/-- A pointer read does not depend on the tag environment. -/
theorem readVal_ptr_tags {m : Mem} {b : BlockId} {off : Int64} {el : CTy} (tags tags' : TypeEnv) :
    Sem.readVal tags m b off (.ptr el) = Sem.readVal tags' m b off (.ptr el) := rfl

/-! ## 4. The Loop -/

/-- The table and the global `errno`: what the body sees besides its own variables. -/
abbrev lkBase (bt eb : BlockId) : Env := [("multibyte_length_table", bt, tblTy), ("errno", eb, .int .i32)]

/-- The memory at a `return`, after the stack is freed: the blocks of `m` (the memory where the
loop was entered) outside the cells are unchanged, the cells and every block `m` did not have are
gone. -/
def LkVars.RetOK (V : LkVars) (m m' : Mem) : Prop :=
  m.nextBlock ≤ m'.nextBlock ∧
  (∀ b, b ∉ V.cells → (m.blocks b).isSome → m'.blocks b = m.blocks b) ∧
  ∀ b, b ∈ V.cells ∨ m.blocks b = none → m'.blocks b = none

/-- Freeing the stack at a `return`: the cells and the extra stack blocks `extra` (blocks the loop
entry memory `m3` did not have, e.g. `return_value`) go, everything else stays. -/
theorem retOK_of_free {V : LkVars} {m3 m : Mem} {extra ids : List BlockId}
    (hids : ∀ c, c ∈ ids ↔ c ∈ extra ∨ c ∈ V.cells) (hfr : Frame m3 m (extra ++ V.cells))
    (hstk : ∀ c ∈ ids, ∃ blk, m.blocks c = some blk ∧ blk.kind = .stack)
    (hext : ∀ c ∈ extra, m3.blocks c = none) : V.RetOK m3 (m.freeStack ids) := by
  refine ⟨?_, fun b hb hsome => ?_, fun b hb => ?_⟩
  · simpa [Mem.freeStack] using hfr.1
  · have hbe : b ∉ extra := fun h => by rw [hext b h] at hsome; cases hsome
    have hnot : b ∉ ids := fun h => by rcases (hids b).1 h with h | h <;> contradiction
    rw [freeStack_blocks_not_mem _ _ hnot]
    exact hfr.2.1 b (by simp [hbe, hb])
  · by_cases hmem : b ∈ ids
    · obtain ⟨blk, hblk, hk⟩ := hstk b hmem
      exact freeStack_blocks_mem_stack _ _ hmem hblk hk
    · have hnot : b ∉ extra ++ V.cells := by
        intro h; exact hmem ((hids b).2 (List.mem_append.1 h))
      rw [freeStack_blocks_not_mem _ _ hmem, hfr.2.1 b hnot]
      rcases hb with hb | hb
      · exact absurd (List.mem_append_right _ hb) hnot
      · exact hb

theorem bp_zero (b : BlockId) (o : Int64) : bp b o 0 = .ptr b o := by
  simp [bp]

/-- At a `continue` or at the end of the loop body (registers `regs`): the walk goes on, with the
measure below `n`. -/
def LkVars.Next (V : LkVars) (bt : BlockId) (m3 : Mem) (os : OSState) (regs : RegEnv) (n : Nat)
    (s : SymState) : Prop :=
  s.regs = regs ∧ s.stack = V.stk ∧ s.os = os ∧ V.Stacked s.mem ∧ Frame m3 s.mem V.cells ∧
  ∃ p o j mbv, V.State bt s.mem p o j mbv ∧ (V.L - o) * (V.L + 1) + (V.L - p) < n

/-- After the first `if` of the body: `did_consume` is `dc`; `offset` is still `o1` if nothing was
consumed and past it otherwise; `pos` is still `p1`. -/
def LkVars.Mid (V : LkVars) (bt : BlockId) (m3 : Mem) (os : OSState) (dc : BitVec IntKind.i32.bits)
    (p1 o1 : Nat) (s : SymState) : Prop :=
  s.regs = V.bregs dc ∧ s.stack = V.stk ∧ s.os = os ∧ V.Stacked s.mem ∧ Frame m3 s.mem V.cells ∧
  ∃ o j mbv, V.State bt s.mem p1 o j mbv ∧ ((dc = 0 ∧ o = o1) ∨ (dc = 1 ∧ o1 < o))

namespace LkVars

theorem Stacked.of_frame {V : LkVars} {m m' : Mem} (hs : V.Stacked m) (hf : Frame m m' V.cells) :
    V.Stacked m' := by
  intro c hc
  obtain ⟨blk, hb, hkind⟩ := hs c hc
  obtain ⟨blk', hb', hm⟩ := hf.2.2 c hc blk hb
  exact ⟨blk', hb', hm.2.2.2.1.trans hkind⟩

theorem State.of_blocks {V : LkVars} {bt : BlockId} {m m' : Mem} {p o j : Nat} {mb : Val}
    (h : V.State bt m p o j mb) (heq : ∀ b, (m.blocks b).isSome → m'.blocks b = m.blocks b) :
    V.State bt m' p o j mb := by
  obtain ⟨hg, hk, ht, hP, hO, hK, hM, rest⟩ := h
  exact ⟨hg.of_blocks_eq (heq _ hg.isSome), hk.of_blocks_eq (heq _ hk.isSome),
    ht.of_blocks_eq (heq _ ht.isSome), Cell.of_blocks_eq (heq _ hP.isSome) hP,
    Cell.of_blocks_eq (heq _ hO.isSome) hO, Cell.of_blocks_eq (heq _ hK.isSome) hK,
    Cell.of_blocks_eq (heq _ hM.isSome) hM, rest⟩

private theorem keep_regions {V : LkVars} {bt : BlockId} {m m' : Mem} {p o j : Nat} {mb : Val}
    (h : V.State bt m p o j mb) (hd : V.Distinct bt) (hf : Frame m m' V.cells) :
    Region m' V.gb V.g0 V.L ∧ Region m' V.kb V.k0 V.KL ∧ TableReady m' bt := by
  obtain ⟨-, -, -, -, -, -, hdis⟩ := hd
  exact ⟨h.1.of_blocks_eq (hf.2.1 _ (fun hc => (hdis _ hc).1 rfl)),
    h.2.1.of_blocks_eq (hf.2.1 _ (fun hc => (hdis _ hc).2.1 rfl)),
    h.2.2.1.of_blocks_eq (hf.2.1 _ (fun hc => (hdis _ hc).2.2 rfl))⟩

theorem State.gnoShape {V : LkVars} {bt : BlockId} {m : Mem} {p o j : Nat} {mb : Val}
    (h : V.State bt m p o j mb) (hd : V.Distinct bt) :
    GNOShape m V.pB V.oB V.gb V.g0 V.L p o := by
  obtain ⟨hg, -, -, hP, hO, -, -, -, hp, ho, -⟩ := h
  obtain ⟨hpo, -, -, -, -, -, hdis⟩ := hd
  exact ⟨hpo, (hdis V.pB (by simp [cells])).1, (hdis V.oB (by simp [cells])).1, hg, hp, ho, hP, hO⟩

theorem State.after_gno {V : LkVars} {bt : BlockId} {m m' : Mem} {p o j : Nat} {mb rv : Val}
    (h : V.State bt m p o j mb) (hd : V.Distinct bt)
    (hq : gnoPost m [.ptr V.pB 0, bp V.gb V.g0 V.L, .ptr V.oB 0] rv m') :
    Frame m m' V.cells ∧ ∃ r p' o', rv = .int .i32 r ∧ o ≤ o' ∧
      (r ≠ 0 → p < p') ∧ V.State bt m' p' o' j mb := by
  obtain ⟨r, rfl, hq⟩ := hq
  obtain ⟨hf, hup⟩ := hq V.pB V.oB _ rfl
  obtain ⟨p', o', hp', hlo, ho', hpos, hP', hO'⟩ := hup _ _ _ _ _ rfl (h.gnoShape hd)
  have hf' : Frame m m' V.cells := hf.mono (by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [cells])
  obtain ⟨hg, hk, ht⟩ := keep_regions h hd hf'
  obtain ⟨-, -, -, -, -, hK, hM, hmb, -, -, hj⟩ := h
  obtain ⟨-, hpk, hpm, hok, hom, -, -⟩ := hd
  exact ⟨hf', r, p', o', rfl, hlo, hpos, hg, hk, ht, hP', hO',
    Cell.of_blocks_eq (hf.2.1 _ (by simp [Ne.symm hpk, Ne.symm hok])) hK,
    Cell.of_blocks_eq (hf.2.1 _ (by simp [Ne.symm hpm, Ne.symm hom])) hM, hmb, hp', ho', hj⟩

theorem State.npShape {V : LkVars} {bt : BlockId} {m : Mem} {p o j : Nat} {mb : Val}
    (h : V.State bt m p o j mb) (hd : V.Distinct bt) (ho : o < V.L) (hj : j < V.KL) :
    NPShape m bt V.oB V.kB V.mB V.gb V.g0 V.L o V.kb V.k0 V.KL j mb := by
  obtain ⟨hg, hk, -, -, hO, hK, hM, hmb, -⟩ := h
  obtain ⟨-, -, -, hok, hom, hkm, hdis⟩ := hd
  exact ⟨hg, ho, hk, hj, hO, hK, hM, hmb, hok, hom, hkm, fun c hc => hdis c (List.mem_cons_of_mem _ hc)⟩

theorem State.after_np {V : LkVars} {bt : BlockId} {m m' : Mem} {p o j : Nat} {mb rv : Val}
    (h : V.State bt m p o j mb) (hd : V.Distinct bt) (ho : o < V.L) (hj : j < V.KL)
    (hq : nextPosPost bt m [.ptr V.oB 0, .ptr V.kB 0, .ptr V.mB 0] rv m') :
    Frame m m' V.cells ∧ ∃ j' mb', V.State bt m' p (o + 1) j' mb' := by
  obtain ⟨hf, hup⟩ := hq.2 V.oB V.kB V.mB rfl
  obtain ⟨j', mb', hj', hO', hK', hM', hmb'⟩ := hup _ _ _ _ _ _ _ _ _ (h.npShape hd ho hj)
  have hf' := hf.mono (cs' := V.cells) (fun _ hc => List.mem_cons_of_mem _ hc)
  obtain ⟨hg, hk, ht⟩ := keep_regions h hd hf'
  obtain ⟨-, -, -, hP, -, -, -, -, hp, -⟩ := h
  obtain ⟨hpo, hpk, hpm, -⟩ := hd
  exact ⟨hf', j', mb', hg, hk, ht, Cell.of_blocks_eq (hf.2.1 _ (by simp [hpo, hpk, hpm])) hP,
    hO', hK', hM', hmb', hp, ho, hj'⟩

theorem outer_measure {V : LkVars} {bt : BlockId} {m : Mem} {os : OSState} {p o j : Nat} {mb : Val}
    (h : V.State bt m p o j mb) :
    outerMeas {regs := V.regs, stack := V.stk, mem := m, os := os} =
      (V.L - o) * (V.L + 1) + (V.L - p) := by
  obtain ⟨hg, -, -, hcP, hcO, -, -, -, hp, ho, -⟩ := h
  change (((Int64.ofInt (V.g0.toInt + V.L)).toInt - ptrOffOf (readVal [] m V.oB 0 u8p)) *
    ((Int64.ofInt (V.g0.toInt + V.L)).toInt - V.g0.toInt + 1) +
    ((Int64.ofInt (V.g0.toInt + V.L)).toInt - ptrOffOf (readVal [] m V.pB 0 u8p))).toNat = _
  rw [hcO.read [], hcP.read []]
  simp only [ptrOffOf, bp, hg.toInt (Nat.le_refl _), hg.toInt ho, hg.toInt hp]
  have sub (i : Nat) (hi : i ≤ V.L) :
      V.g0.toInt + V.L - (V.g0.toInt + i) = ((V.L - i : Nat) : Int) := by omega
  rw [sub o ho, sub p hp, show V.g0.toInt + V.L - V.g0.toInt = (V.L : Int) by omega]
  rfl

theorem inner_measure {V : LkVars} {bt : BlockId} {m : Mem} {os : OSState} {p o j : Nat} {mb : Val}
    (dc : BitVec IntKind.i32.bits) (h : V.State bt m p o j mb) :
    innerMeas {regs := V.bregs dc, stack := V.stk, mem := m, os := os} = V.L - o := by
  obtain ⟨hg, -, -, -, hcO, -, -, -, -, ho, -⟩ := h
  change ((Int64.ofInt (V.g0.toInt + V.L)).toInt - ptrOffOf (readVal [] m V.oB 0 u8p)).toNat = _
  rw [hcO.read []]
  simp only [ptrOffOf, bp, hg.toInt (Nat.le_refl _), hg.toInt ho]
  omega

/-- The live registers and stack bindings identify the layout at both levels of the walk. -/
theorem eq_of_layout {V W : LkVars} {m m' : Mem}
    (hr : V.regs = W.regs) (hs : V.stk = W.stk)
    (hk : Region m V.kb V.k0 V.KL) (hk' : Region m' W.kb W.k0 W.KL) : V = W := by
  have hend : bp V.kb V.k0 V.KL = bp W.kb W.k0 W.KL :=
    congrArg (fun regs : RegEnv => (regs[0]!).2.1) hr
  have hn : V.NK = W.NK := by
    have he : Val.int .u64 V.NK = Val.int .u64 W.NK := congrArg (fun rs : RegEnv => (rs[2]!).2.1) hr
    exact eq_of_heq (Val.int.inj he).2
  have hl : V.NL = W.NL := by
    have he : Val.int .u64 V.NL = Val.int .u64 W.NL := congrArg (fun rs : RegEnv => (rs[3]!).2.1) hr
    exact eq_of_heq (Val.int.inj he).2
  have hg : Val.ptr V.gb V.g0 = Val.ptr W.gb W.g0 := congrArg (fun rs : RegEnv => (rs[4]!).2.1) hr
  simp only [bp, Val.ptr.injEq] at hend hg
  have hko := congrArg Int64.toInt hend.2
  rw [hk.toInt (Nat.le_refl _), hk'.toInt (Nat.le_refl _)] at hko
  have heKL : V.KL = W.KL := congrArg BitVec.toNat hn
  have hk0 : V.k0 = W.k0 := by
    have h : V.k0.toInt = W.k0.toInt := by omega
    exact Int64.toInt_inj.mp h
  have hm : V.mB = W.mB := congrArg (fun st : Env => (st[0]!).2.1) hs
  have ho : V.oB = W.oB := congrArg (fun st : Env => (st[1]!).2.1) hs
  have hp : V.pB = W.pB := congrArg (fun st : Env => (st[2]!).2.1) hs
  have hkb : V.kB = W.kB := congrArg (fun st : Env => (st[3]!).2.1) hs
  cases V; cases W; simp_all

end LkVars

end Libpsl.Proof
