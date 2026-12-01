import Libpsl.External.Runtime
import Libpsl.Proof.External.Stdio
import C99.Proof

/-!
# Binary DAFSA loader bounds

The statements below are tied to the actual `psl_load_fp` AST in `Code/src/psl.c.lean`.
The graph path initializes `size = 65536`, `len = 0`, reads one-byte items from
`size - len`, doubles only after a full read, and finally calls `realloc(ptr, len)`.
The proof separates Nat bounds from the ABI call relation so every unsigned
arithmetic conversion has a stated no-wrap premise.
-/

namespace Libpsl.Proof.Loader

open C99 Machine C99.Sem Libpsl.Psl Libpsl.External

def dafsaInitialCapacity : Nat := 65536
def sizeTMax : Nat := 2 ^ 64 - 1
def sizeTHalfMax : Nat := sizeTMax / 2

/-- Values at the `fread` loop head: a nonempty representable allocation with
the cursor strictly inside it. The actual C loop only calls `fread` at such a
state. -/
structure DafsaCursor where
  capacity : Nat
  length : Nat
  initialCapacity : dafsaInitialCapacity ≤ capacity
  allocatorBound : capacity < ptrDiffLimit
  room : length < capacity
  deriving Repr

/-- The successful initial `malloc(65536)` establishes the loop's first
capacity and zero offset. The corresponding live-allocation fact is supplied
by the external malloc transition. -/
def initialDafsaCursor : DafsaCursor where
  capacity := dafsaInitialCapacity
  length := 0
  initialCapacity := Nat.le_refl _
  allocatorBound := by decide
  room := by decide

def DafsaCursor.readCount (s : DafsaCursor) : Nat := s.capacity - s.length

theorem DafsaCursor.readCount_pos (s : DafsaCursor) : 0 < s.readCount := by
  unfold DafsaCursor.readCount
  have hroom := s.room
  omega

/-- The returned `fread` count cannot extend beyond the remaining allocation. -/
theorem DafsaCursor.readBound (s : DafsaCursor) {n : Nat}
    (hn : n ≤ s.readCount) : s.length + n ≤ s.capacity := by
  unfold DafsaCursor.readCount at hn
  have hroom := s.room
  omega

/-- A positive short read leaves room and repeats at the same allocation size. -/
def DafsaCursor.afterShortRead (s : DafsaCursor) (n : Nat) (_hn : 0 < n)
    (_hbound : n ≤ s.readCount) (hshort : s.length + n < s.capacity) : DafsaCursor where
  capacity := s.capacity
  length := s.length + n
  initialCapacity := s.initialCapacity
  allocatorBound := s.allocatorBound
  room := hshort

/-- A full read can only occur exactly at the old capacity; the source then
checks the `size_t` doubling guard and calls `realloc(old, 2 * capacity)`. -/
theorem DafsaCursor.fullRead (s : DafsaCursor) {n : Nat}
    (_hn : 0 < n) (hbound : n ≤ s.readCount) (hfull : s.length + n ≥ s.capacity) :
    s.length + n = s.capacity := by
  have := s.readBound hbound
  omega

/-- A successful realloc-based grow is representable both as `size_t` and in
the byte-block allocator. If this cannot hold, the actual C branch takes the
failure exit rather than continuing with a wrapped capacity. -/
def DafsaCursor.afterGrow (s : DafsaCursor) (n : Nat)
    (_hfull : s.length + n = s.capacity)
    (_hsizeGuard : s.capacity ≤ sizeTHalfMax)
    (halloc : 2 * s.capacity < ptrDiffLimit) : DafsaCursor where
  capacity := 2 * s.capacity
  length := s.capacity
  initialCapacity := by
    have hi := s.initialCapacity
    omega
  allocatorBound := halloc
  room := by
    have hinit : 0 < dafsaInitialCapacity := by decide
    have hi := s.initialCapacity
    have hpos : 0 < s.capacity := by omega
    omega

theorem double_no_u64_wrap (capacity : Nat) (hguard : capacity ≤ sizeTHalfMax) :
    2 * capacity < 2 ^ 64 := by
  have hguard' : capacity ≤ 2 ^ 63 - 1 := by
    simpa [sizeTHalfMax, sizeTMax] using hguard
  omega

theorem doubled_capacity_grows (capacity : Nat) (hpos : 0 < capacity) :
    capacity < 2 * capacity := by omega

/-- Inductive progress of the concrete loop. `shortRead` corresponds to a
positive `fread` result smaller than the remaining capacity; `fullReadGrow`
corresponds to `len += n`, the full-buffer test, the source overflow guard,
and a successful nonzero `realloc`. EOF/error returns zero and exits the loop.
-/
inductive DafsaLoopStep : DafsaCursor → DafsaCursor → Prop where
  | shortRead (s : DafsaCursor) (n : Nat) (hn : 0 < n)
      (hbound : n ≤ s.readCount) (hshort : s.length + n < s.capacity) :
      DafsaLoopStep s (s.afterShortRead n hn hbound hshort)
  | fullReadGrow (s : DafsaCursor) (n : Nat) (hn : 0 < n)
      (hbound : n ≤ s.readCount) (hfull : s.length + n = s.capacity)
      (hguard : s.capacity ≤ sizeTHalfMax) (halloc : 2 * s.capacity < ptrDiffLimit) :
      DafsaLoopStep s (s.afterGrow n hfull hguard halloc)

theorem DafsaLoopStep.length_bounded {s s' : DafsaCursor} (_h : DafsaLoopStep s s') :
    s'.length < s'.capacity := s'.room

/-- Every continuing loop step consumes at least one byte. This is a local
progress fact; it does not claim EOF or termination for an unbounded external
stream. -/
theorem afterShortRead_progress (s : DafsaCursor) (n : Nat) (hn : 0 < n)
    (hb : n ≤ s.readCount) (hs : s.length + n < s.capacity) :
    s.length < (s.afterShortRead n hn hb hs).length := by
  simp [DafsaCursor.afterShortRead]
  omega

theorem afterGrow_progress (s : DafsaCursor) (n : Nat) (hf : s.length + n = s.capacity)
    (hg : s.capacity ≤ sizeTHalfMax) (ha : 2 * s.capacity < ptrDiffLimit) :
    s.length < (s.afterGrow n hf hg ha).length := s.room

/-- The source calls `fread(buffer, 1, size - len, fp)`. Its fixed external
contract bounds the returned item count by `count`, and in this one-byte case
the item count is the number of newly initialized bytes. This arithmetic bridge
is stated at the loop boundary so the caller can instantiate it from the
handler's `StdioContracts` result. -/
theorem dafsa_read_transition (s : DafsaCursor) {count items : Nat}
    (hcount : count = s.readCount) (hitems : items ≤ count) :
    s.length + items ≤ s.capacity := by
  have hbound := s.readBound (n := items) (by omega)
  omega

/-- Any successful non-null resize of the current DAFSA block obeys the
allocator's signed pointer-difference bound. The source's doubled request can
therefore use this result as `halloc` in `afterGrow`; a null result exits via
the source's failure path. -/
theorem realloc_nonnull_size_bound {ext : ExtHandler} (hc : ReallocContracts ext)
    {old new : BlockId} {size : BitVec 64} {m m' : Mem} {os os' : OSState}
    (hok : ext "realloc" [.ptr old 0, .int .u64 size] m os
      (.ok (.ptr new 0) m' os')) : size.toNat < ptrDiffLimit := by
  have hmodel := (hc.realloc _ _ _ _).mp hok
  change ReallocCallOk [.ptr old 0, .int .u64 size] m os (.ptr new 0) m' os' at hmodel
  rcases hmodel with ⟨_, hresult⟩
  rcases hresult with ⟨_, hnull⟩ | ⟨b, off, hptr, hmodel⟩
  · cases hnull
  · cases hptr
    cases hmodel <;> assumption

/-- Any `psl_load_fp` DAFSA-branch fread call that meets the external C ABI
validity conditions cannot take the C undefined-behavior transition. The fixed
contract still permits EOF, errors, and short reads, so this adds no positive
read or termination assumption. -/
theorem dafsa_fread_no_ub {ext : ExtHandler}
    {streamValid : Libpsl.External.Stdio.OpenStream}
    (hc : Libpsl.External.Stdio.StdioContracts ext streamValid)
    {args : List Val} {m : Mem} {os : OSState}
    (hvalid : Libpsl.External.Stdio.ValidCall streamValid "fread" args m) :
    ¬ ext "fread" args m os .ub :=
  Libpsl.External.Stdio.fread_noUB hc hvalid

/-- The call handler is constrained to the fixed initialized-output fread
relation. Destructing this relation at a concrete successful one-byte call
exposes the byte-write and count bounds in `External.Stdio.Step.fread`. -/
theorem dafsa_fread_outcome {ext : ExtHandler}
    {streamValid : Libpsl.External.Stdio.OpenStream}
    (hc : Libpsl.External.Stdio.StdioContracts ext streamValid)
    {args : List Val} {m : Mem} {os : OSState} {out : ExtOutcome}
    (hok : ext "fread" args m os out) :
    Libpsl.External.Stdio.Outcome streamValid "fread" args m os out :=
  (hc.fread args m os out).mp hok

/-- Lift any checked external fread transition to the actual C small-step
external-call rule. In particular, EOF/error/short-read and initialized
successful-read cases all share this lift; their outcomes are governed by the
fixed relation rather than an unconstrained handler assumption. -/
theorem dafsa_fread_ast_step {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {streamValid : Libpsl.External.Stdio.OpenStream}
    (hc : Libpsl.External.Stdio.StdioContracts ext streamValid)
    {s : RunState} {fnTy retTy : CTy} {paramTys : List CTy} {variadic : Bool}
    {argVals : List (Val × CTy)} {args : List Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hd : Sem.stepDet prog cfg s =
      some (.callFn "fread" fnTy argVals fs ctx env blks m os k))
    (hnfn : prog.fns "fread" = none)
    (hsig : fnTy.unqual = .fnPtr retTy paramTys variadic)
    (hcoerce : Sem.coerceCallArgs m paramTys variadic argVals = some args)
    {rv : Val} {m' : Mem} {os' : OSState}
    (hread : Libpsl.External.Stdio.Step streamValid "fread" args m os rv m' os') :
    Sem.Step prog cfg ext s
      (.running (.expr (.ret (.rval rv retTy) fs) ctx []) env blks m' os' k) := by
  have hout := (hc.fread args m os (.ok rv m' os')).mpr hread
  exact Sem.Step.call_ext hd hnfn hsig hcoerce hout

/-- The actual source's final shrink may request zero bytes. With the corrected
u64-indexed allocator relation, that exact request cannot be mistaken for a
positive wrapped size or take the ordinary-failure/errno path. Therefore a
null result consumes the old DAFSA allocation as glibc specifies. -/
theorem realloc_zero_frees {ext : ExtHandler} (hc : ReallocContracts ext)
    {b : BlockId} {m m' : Mem} {os : OSState}
    (hok : ext "realloc" [.ptr b 0, .int .u64 0] m os (.ok .null m' os)) :
    m.free b = some m' := by
  have hmodel := (hc.realloc _ _ _ _).mp hok
  change ReallocCallOk [.ptr b 0, .int .u64 0] m os .null m' os at hmodel
  rcases hmodel with ⟨_, hresult⟩
  rcases hresult with ⟨hzero, _⟩ | ⟨b', off, hptr, _⟩
  · have hnotErrno : ¬ ReallocErrnoAllowed [.ptr b 0, .int .u64 0] := by
      simp only [ReallocErrnoAllowed]
      rintro (⟨n, hargs⟩ | ⟨b', n, hn, hargs⟩)
      · cases hargs
      · simp at hargs
        rcases hargs with ⟨_, hsize⟩
        have hbits : (0 : BitVec 64) = n := by
          injection hsize
        rw [← hbits] at hn
        have hfalse : ¬ 0 < (0 : BitVec 64).toNat := by decide
        exact hfalse hn
    rcases hzero with hbase | ⟨hallowed, _, hbase, _⟩
    · change ReallocOk [.ptr b 0, .int .u64 0] m .null m' at hbase
      cases hbase <;> simp_all [BitVec.toNat] <;> omega
    · exact (hnotErrno hallowed).elim
  · cases hptr

/-- The graph loop is selected from statement 15 of the real translated
`psl_load_fp` body, then its `while` is statement 8 in that branch. -/
def loadFpStmts : List CStmt :=
  match pslTU_fn_psl_load_fp.body with
  | .block ss => ss
  | _ => []

def dafsaBranchStmts : List CStmt :=
  match loadFpStmts[15]? with
  | some (CStmt.ifStmt _ (CStmt.block ss) _) => ss
  | _ => []

def dafsaLoopStmt? : Option CStmt := dafsaBranchStmts[8]?

/-- AST-shape witness: the extracted branch really has the source while loop,
not the fallback used for a failed statement index. -/
theorem actual_dafsa_loop_is_while :
    ∃ cond body, dafsaLoopStmt? = some (CStmt.whileStmt cond body) := by
  simp [dafsaLoopStmt?, dafsaBranchStmts, loadFpStmts, pslTU_fn_psl_load_fp]

end Libpsl.Proof.Loader
