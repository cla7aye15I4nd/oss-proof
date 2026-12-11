import Logic.Interface.WPRules

/-!
# Abstract POSIX / libc Function Summaries (`Logic.Interface.LibcAxioms`)

Part of the public `Logic/Interface/` layer (NEVER imports `Semantics/` or `Logic/Soundness/`).
Defines reusable, semantics-independent `FnSummary` specifications for standard libc and POSIX
functions (`fcntl`, `open`, `signal`, ...). Their soundness against the executable model `Libc.call`
is proven locally in `Logic.Soundness.LibcSound`.
-/

namespace Logic.Interface.Libc

open Core Logic.Interface

/-- Summary for POSIX `fcntl(fd, F_GETFD)` where `F_GETFD == 1`.
Returns either `-1` (error, e.g. `EBADF`) or any non-negative flags bitmask (e.g. `0`, `FD_CLOEXEC`). -/
def fcntlGetfdSummary (L : CProgramLogic) : FnSummary L.Heap where
  paramTys := [.int .i32, .int .i32]
  retTy := .int .i32
  variadic := true
  pre args := @IProp.pure L.Heap L.sepAlg (∃ fd : Int, args = [.int .i32 fd, .int .i32 1])
  post _args rv := @IProp.pure L.Heap L.sepAlg
    (∃ r : Int, rv = .int .i32 r ∧ (r = -1 ∨ (0 ≤ r ∧ r ≤ IntKind.i32.maxVal)))

/-- Summary for 2-argument POSIX `open(path, flags)` on a static `.rodata` NUL-terminated C string literal.
Requires `O_CREAT` (`0x40`) and `O_TMPFILE` (`0x410000`) to be clear so no 3rd `mode_t` argument is needed.
Preserves `L.IsRoCStr` untouched and returns an in-range 32-bit `int` file descriptor. -/
def openRoCStrSummary (L : CProgramLogic) : FnSummary L.Heap where
  paramTys := [.ptr (.const_ (.int .i8)), .int .i32]
  retTy := .int .i32
  variadic := true
  pre args h :=
    ∃ p flags bs, args = [p, .int .i32 flags] ∧
      ((BitVec.ofInt 32 flags).toNat &&& 0x40) = 0 ∧
      ((BitVec.ofInt 32 flags).toNat &&& 0x410000) ≠ 0x410000 ∧
      L.IsRoCStr p bs h
  post args rv h :=
    (∃ fd : Int, rv = .int .i32 fd ∧ IntKind.i32.minVal ≤ fd ∧ fd ≤ IntKind.i32.maxVal) ∧
    (∃ p flags bs, args = [p, .int .i32 flags] ∧ L.IsRoCStr p bs h)

/-- Summary for POSIX `signal(signum, SIG_IGN)`.
Returns `SIG_DFL` (`NULL`), `SIG_IGN`, `SIG_ERR`, or any previous `void (*)(int)` handler. -/
def signalIgnSummary (L : CProgramLogic) : FnSummary L.Heap where
  paramTys := [.int .i32, .fnPtr .void [.int .i32] false]
  retTy := .fnPtr .void [.int .i32] false
  variadic := false
  pre args := @IProp.pure L.Heap L.sepAlg
    (∃ signum sig, args = [.int .i32 signum, .fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sig] ∧
      sig.unqual = .fnPtr .void [.int .i32] false)
  post _args rv := @IProp.pure L.Heap L.sepAlg
    (rv = .null ∨ ∃ s sig, rv = .fnPtr s sig ∧
      sig.unqual = .fnPtr .void [.int .i32] false)

/-! ## C11 Heap Allocator Summaries (`malloc`, `calloc`, `free`, `realloc`) -/

/-- Summary for C11 `void *malloc(size_t n)` (`n < 2^63`).
Returns either `NULL` (preserving `emp`) or a fresh exclusively-owned heap block
`BlockOwned b .libcHeap n ∗ ByteSlice b 0 (replicate n none)`. -/
def mallocSummary (L : CProgramLogic) : FnSummary L.Heap where
  paramTys := [.int .u64]
  retTy := .ptr .void
  variadic := false
  pre args := @IProp.pure L.Heap L.sepAlg
    (∃ n : Nat, args = [.int .u64 n] ∧ n < 2 ^ 63)
  post args rv h :=
    letI : SepAlg L.Heap := L.sepAlg
    match args with
    | [.int .u64 n] =>
      (rv = .null ∧ h = L.sepAlg.emp) ∨
      ∃ b : Nat, rv = .ptr b 0 0 n.toNat ∧
        (L.BlockOwned b .libcHeap n.toNat ∗ L.ByteSlice b 0 (List.replicate n.toNat none)) h
    | _ => False

/-- Summary for C11 `void *calloc(size_t k, size_t n)` (`k * n < 2^63`).
Returns either `NULL` or a zero-initialized heap block. -/
def callocSummary (L : CProgramLogic) : FnSummary L.Heap where
  paramTys := [.int .u64, .int .u64]
  retTy := .ptr .void
  variadic := false
  pre args := @IProp.pure L.Heap L.sepAlg
    (∃ k n : Nat, args = [.int .u64 k, .int .u64 n] ∧ k * n < 2 ^ 63)
  post args rv h :=
    letI : SepAlg L.Heap := L.sepAlg
    match args with
    | [.int .u64 k, .int .u64 n] =>
      let tot := k.toNat * n.toNat
      (rv = .null ∧ h = L.sepAlg.emp) ∨
      ∃ b : Nat, rv = .ptr b 0 0 tot ∧
        (L.BlockOwned b .libcHeap tot ∗ L.ByteSlice b 0 (List.replicate tot (some 0))) h
    | _ => False

/-- Summary for C11 `void free(void *p)`.
Accepts either `NULL` (under `emp`) or the base pointer `.ptr b 0 lo hi` of an exclusively-owned
`.libcHeap` block of size `sz` with full byte slice `bs` (`bs.length = sz`). -/
def freeSummary (L : CProgramLogic) (sz : Nat) (bs : List (Option UInt8)) : FnSummary L.Heap where
  paramTys := [.ptr .void]
  retTy := .void
  variadic := false
  pre args h :=
    letI : SepAlg L.Heap := L.sepAlg
    (args = [.null] ∧ h = L.sepAlg.emp) ∨
    (∃ b lo hi, args = [.ptr b 0 lo hi] ∧ bs.length = sz ∧
      (L.BlockOwned b .libcHeap sz ∗ L.ByteSlice b 0 bs) h)
  post _args rv := @IProp.pure L.Heap L.sepAlg (rv = .void)

/-- Summary for C11/C23 `void *realloc(void *p, size_t n)`.
Enforces C23 §7.24.3.5p3 (`n > 0` for non-null `p`) and `n < 2^63`:
- For `p = NULL`: behaves like `malloc(n)`.
- For `p = .ptr b 0 lo hi` with `BlockOwned b .libcHeap oldSz ∗ ByteSlice b 0 oldBs`:
  returns either `NULL` (preserving the old block & contents untouched) or a fresh block
  `b'` of size `n` preserving `oldBs.take n` followed by `n - oldSz` uninitialized bytes. -/
def reallocSummary (L : CProgramLogic) (oldSz : Nat) (oldBs : List (Option UInt8)) : FnSummary L.Heap where
  paramTys := [.ptr .void, .int .u64]
  retTy := .ptr .void
  variadic := false
  pre args h :=
    letI : SepAlg L.Heap := L.sepAlg
    (∃ n : Nat, args = [.null, .int .u64 n] ∧ n < 2 ^ 63 ∧ h = L.sepAlg.emp) ∨
    (∃ (b lo hi n : Nat), args = [.ptr b 0 lo hi, .int .u64 n] ∧
      0 < n ∧ n < 2 ^ 63 ∧ oldBs.length = oldSz ∧
      (L.BlockOwned b .libcHeap oldSz ∗ L.ByteSlice b 0 oldBs) h)
  post args rv h :=
    letI : SepAlg L.Heap := L.sepAlg
    match args with
    | [.null, .int .u64 n] =>
      (rv = .null ∧ h = L.sepAlg.emp) ∨
      ∃ b' : Nat, rv = .ptr b' 0 0 n.toNat ∧
        (L.BlockOwned b' .libcHeap n.toNat ∗ L.ByteSlice b' 0 (List.replicate n.toNat none)) h
    | [.ptr b 0 _ _, .int .u64 n] =>
      (rv = .null ∧ (L.BlockOwned b .libcHeap oldSz ∗ L.ByteSlice b 0 oldBs) h) ∨
      ∃ b' : Nat, rv = .ptr b' 0 0 n.toNat ∧
        (L.BlockOwned b' .libcHeap n.toNat ∗
          L.ByteSlice b' 0 (oldBs.take n.toNat ++ List.replicate (n.toNat - oldSz) none)) h
    | _ => False

/-! ## C11 Memory & String Summaries (`memcpy`, `memmove`, `memset`, `strlen`, `strcmp`) -/

/-- Pure byte-list splice: replace `src.length` elements starting at `off` in `dst` with `src`. -/
def spliceOptBytes (dst : List (Option UInt8)) (off : Nat) (src : List (Option UInt8)) :
    List (Option UInt8) :=
  dst.take off ++ src ++ dst.drop (off + src.length)

/-- Reading back the byte just written by `spliceOptBytes` at index `i`. -/
theorem splice_getElem?_same {bs : List (Option UInt8)} {i : Nat} {v : UInt8}
    (hi : i < bs.length) :
    (spliceOptBytes bs i [some v])[i]? = some (some v) := by
  unfold spliceOptBytes
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
  have h0 : i - (bs.take i).length = 0 := by simp; omega
  rw [h0]; rfl

/-- Writing a concrete byte at `k` extends initialized-prefix coverage from `< k` to `≤ k`. -/
theorem splice_all_init {bs : List (Option UInt8)} {k : Nat} {v : UInt8}
    (hk : k < bs.length) (hprev : ∀ j < k, ∃ b : UInt8, bs[j]? = some (some b)) :
    ∀ j ≤ k, ∃ b : UInt8, (spliceOptBytes bs k [some v])[j]? = some (some b) := by
  intro j hj
  by_cases hjeq : j = k
  · subst hjeq; exact ⟨v, splice_getElem?_same hk⟩
  · have hjlt : j < k := by omega
    obtain ⟨b, hb⟩ := hprev j hjlt
    refine ⟨b, ?_⟩
    unfold spliceOptBytes
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_take_of_lt hjlt, hb]

/-- A byte slice in which every byte is initialized equals `us.map some` for a concrete `List UInt8`. -/
theorem all_init_eq_map_some {bs : List (Option UInt8)}
    (hall : ∀ j < bs.length, ∃ b : UInt8, bs[j]? = some (some b)) :
    ∃ us : List UInt8, us.length = bs.length ∧ bs = us.map some := by
  refine ⟨bs.map (·.getD 0), by simp, ?_⟩
  refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
  obtain ⟨b, hb⟩ := hall j hj1
  have h1 : bs[j]'hj1 = some b := by rwa [List.getElem?_eq_getElem hj1, Option.some.injEq] at hb
  simp [h1]

/-- Splicing a concrete byte into `bs.map some` preserves concrete `map some` shape and length. -/
theorem splice_map_some {bs : List UInt8} {i : Nat} {v : UInt8} (hi : i < bs.length) :
    ∃ bs' : List UInt8, bs'.length = bs.length ∧
      spliceOptBytes (bs.map some) i [some v] = bs'.map some := by
  refine ⟨bs.take i ++ [v] ++ bs.drop (i + 1), by simp; omega, ?_⟩
  unfold spliceOptBytes
  simp [List.map_append, List.map_take, List.map_drop]

/-- Pure lexicographic unsigned-byte comparison returning `-1`, `0`, or `1`. -/
def cmpBytesPure : List UInt8 → List UInt8 → Int
  | [], [] => 0
  | x :: xs, y :: ys =>
    if x == y then cmpBytesPure xs ys else if x < y then -1 else 1
  | [], _ :: _ => -1
  | _ :: _, [] => 1

/-- General summary for C11 `void *memcpy(void *dst, const void *src, size_t n)`.
Separating conjunction `ByteSlice bd doff dstOld ∗ ByteSlice bs soff srcBs` automatically
enforces C11 §7.24.2.1 non-overlap; arbitrary metadata resource `M` (e.g. `BlockOwned` and/or
`SharedBlock`) is preserved verbatim. -/
def memcpySummary (L : CProgramLogic)
    (bd bs dsz ssz : Nat) (doff soff : Int)
    (dstOld srcBs : List (Option UInt8)) (M : IProp L.Heap) : FnSummary L.Heap where
  paramTys := [.ptr .void, .ptr (.const_ .void), .int .u64]
  retTy := .ptr .void
  variadic := false
  pre args :=
    letI : SepAlg L.Heap := L.sepAlg
    @IProp.pure L.Heap L.sepAlg
      (∃ dlo dhi slo shi,
        args = [.ptr bd doff dlo dhi, .ptr bs soff slo shi, .int .u64 srcBs.length] ∧
        dstOld.length = srcBs.length ∧ srcBs.length < 2 ^ 63 ∧
        0 ≤ doff ∧ dlo ≤ doff.toNat ∧ doff.toNat + srcBs.length ≤ dhi ∧ dhi ≤ dsz ∧
        0 ≤ soff ∧ slo ≤ soff.toNat ∧ soff.toNat + srcBs.length ≤ shi ∧ shi ≤ ssz) ∗
    (M ∗ (L.ByteSlice bd doff dstOld ∗ L.ByteSlice bs soff srcBs))
  post args rv :=
    letI : SepAlg L.Heap := L.sepAlg
    @IProp.pure L.Heap L.sepAlg (args.head? = some rv) ∗
    (M ∗ (L.ByteSlice bd doff srcBs ∗ L.ByteSlice bs soff srcBs))

/-- General summary for C11 `void *memmove(void *dst, const void *src, size_t n)`
allowing arbitrary intra-block overlap within a single owned `ByteSlice b baseOff fullBs`. -/
def memmoveSummary (L : CProgramLogic)
    (b sz : Nat) (baseOff : Int) (fullBs : List (Option UInt8)) (M : IProp L.Heap)
    (dstOff srcOff : Int) (n : Nat) : FnSummary L.Heap where
  paramTys := [.ptr .void, .ptr (.const_ .void), .int .u64]
  retTy := .ptr .void
  variadic := false
  pre args :=
    letI : SepAlg L.Heap := L.sepAlg
    @IProp.pure L.Heap L.sepAlg
      (∃ dlo dhi slo shi,
        args = [.ptr b dstOff dlo dhi, .ptr b srcOff slo shi, .int .u64 n] ∧
        n < 2 ^ 63 ∧ 0 ≤ baseOff ∧ baseOff ≤ dstOff ∧ baseOff ≤ srcOff ∧
        dlo ≤ dstOff.toNat ∧ dstOff.toNat + n ≤ dhi ∧ dhi ≤ sz ∧
        slo ≤ srcOff.toNat ∧ srcOff.toNat + n ≤ shi ∧ shi ≤ sz ∧
        (dstOff - baseOff).toNat + n ≤ fullBs.length ∧
        (srcOff - baseOff).toNat + n ≤ fullBs.length) ∗
    (M ∗ L.ByteSlice b baseOff fullBs)
  post args rv :=
    letI : SepAlg L.Heap := L.sepAlg
    @IProp.pure L.Heap L.sepAlg (args.head? = some rv) ∗
    (M ∗ L.ByteSlice b baseOff
      (spliceOptBytes fullBs (dstOff - baseOff).toNat ((fullBs.drop (srcOff - baseOff).toNat).take n)))

/-- General summary for C11 `void *memset(void *dst, int c, size_t n)`. -/
def memsetSummary (L : CProgramLogic)
    (bd dsz : Nat) (doff : Int) (dstOld : List (Option UInt8)) (M : IProp L.Heap) : FnSummary L.Heap where
  paramTys := [.ptr .void, .int .i32, .int .u64]
  retTy := .ptr .void
  variadic := false
  pre args :=
    letI : SepAlg L.Heap := L.sepAlg
    @IProp.pure L.Heap L.sepAlg
      (∃ (dlo dhi : Nat) (c : Int),
        args = [.ptr bd doff dlo dhi, .int .i32 c, .int .u64 dstOld.length] ∧
        dstOld.length < 2 ^ 63 ∧
        0 ≤ doff ∧ dlo ≤ doff.toNat ∧ doff.toNat + dstOld.length ≤ dhi ∧ dhi ≤ dsz) ∗
    (M ∗ L.ByteSlice bd doff dstOld)
  post args rv :=
    letI : SepAlg L.Heap := L.sepAlg
    match args with
    | [dst, .int .i32 c, _] =>
      @IProp.pure L.Heap L.sepAlg (rv = dst) ∗
      (M ∗ L.ByteSlice bd doff (List.replicate dstOld.length (some (UInt8.ofNat ((BitVec.ofInt 32 c).toNat % 256)))))
    | _ => fun _ => False

/-- General read-only summary for C11 `size_t strlen(const char *s)`.
Preserves any read-only footprint `P` witnessing `ReadableBlock b sz` and the NUL-terminated
byte slice `str.map some ++ [some 0]`. -/
def strlenSummary (L : CProgramLogic)
    (b sz : Nat) (off : Int) (str : List UInt8) (P : IProp L.Heap) : FnSummary L.Heap where
  paramTys := [.ptr (.const_ (.int .i8))]
  retTy := .int .u64
  variadic := false
  pre args :=
    letI : SepAlg L.Heap := L.sepAlg
    @IProp.pure L.Heap L.sepAlg
      (∃ lo hi,
        args = [.ptr b off lo hi] ∧
        str.all (· != 0) = true ∧ str.length < 2 ^ 63 ∧
        0 ≤ off ∧ lo ≤ off.toNat ∧ off.toNat + str.length + 1 ≤ hi ∧ hi ≤ sz) ∗
    P
  post _args rv :=
    letI : SepAlg L.Heap := L.sepAlg
    @IProp.pure L.Heap L.sepAlg (rv = .int .u64 str.length) ∗ P

/-- General read-only summary for C11 `int strcmp(const char *s1, const char *s2)`.
Works for both disjoint and aliased strings and preserves `P` verbatim. -/
def strcmpSummary (L : CProgramLogic)
    (b1 b2 sz1 sz2 : Nat) (off1 off2 : Int) (s1 s2 : List UInt8) (P : IProp L.Heap) : FnSummary L.Heap where
  paramTys := [.ptr (.const_ (.int .i8)), .ptr (.const_ (.int .i8))]
  retTy := .int .i32
  variadic := false
  pre args :=
    letI : SepAlg L.Heap := L.sepAlg
    @IProp.pure L.Heap L.sepAlg
      (∃ lo1 hi1 lo2 hi2,
        args = [.ptr b1 off1 lo1 hi1, .ptr b2 off2 lo2 hi2] ∧
        s1.all (· != 0) = true ∧ s2.all (· != 0) = true ∧
        s1.length < 2 ^ 63 ∧ s2.length < 2 ^ 63 ∧
        0 ≤ off1 ∧ lo1 ≤ off1.toNat ∧ off1.toNat + s1.length + 1 ≤ hi1 ∧ hi1 ≤ sz1 ∧
        0 ≤ off2 ∧ lo2 ≤ off2.toNat ∧ off2.toNat + s2.length + 1 ≤ hi2 ∧ hi2 ≤ sz2) ∗
    P
  post _args rv :=
    letI : SepAlg L.Heap := L.sepAlg
    @IProp.pure L.Heap L.sepAlg
      (∃ r : Int, rv = .int .i32 r ∧
        IntKind.i32.minVal ≤ r ∧ r ≤ IntKind.i32.maxVal ∧
        (cmpBytesPure (s1 ++ [0]) (s2 ++ [0]) = 0 ↔ r = 0) ∧
        (cmpBytesPure (s1 ++ [0]) (s2 ++ [0]) < 0 ↔ r < 0)) ∗
    P

/-- Bundled soundness witnesses for C11 heap allocator symbols (`malloc`, `calloc`, `free`, `realloc`). -/
structure AllocAxioms (L : CProgramLogic) where
  hMalloc : L.ExtValid "malloc" (mallocSummary L)
  hCalloc : L.ExtValid "calloc" (callocSummary L)
  hFree : ∀ sz bs, L.ExtValid "free" (freeSummary L sz bs)
  hRealloc : ∀ oldSz oldBs, L.ExtValid "realloc" (reallocSummary L oldSz oldBs)

/-- Bundled soundness witnesses for C11 memory & string symbols (`memcpy`, `memmove`, `memset`, `strlen`, `strcmp`). -/
structure MemStrAxioms (L : CProgramLogic) where
  hMemcpy : ∀ bd bs dsz ssz doff soff dstOld srcBs (M : IProp L.Heap),
    (∀ h, M h → L.WritableBlock bd dsz h ∧ L.ReadableBlock bs ssz h) →
    L.ExtValid "memcpy" (memcpySummary L bd bs dsz ssz doff soff dstOld srcBs M)
  hMemmove : ∀ b sz baseOff fullBs (M : IProp L.Heap) dstOff srcOff n,
    (∀ h, M h → L.WritableBlock b sz h) →
    L.ExtValid "memmove" (memmoveSummary L b sz baseOff fullBs M dstOff srcOff n)
  hMemmoveDisjoint : ∀ bd bs dsz ssz doff soff dstOld srcBs (M : IProp L.Heap),
    (∀ h, M h → L.WritableBlock bd dsz h ∧ L.ReadableBlock bs ssz h) →
    L.ExtValid "memmove" (memcpySummary L bd bs dsz ssz doff soff dstOld srcBs M)
  hMemset : ∀ bd dsz doff dstOld (M : IProp L.Heap),
    (∀ h, M h → L.WritableBlock bd dsz h) →
    L.ExtValid "memset" (memsetSummary L bd dsz doff dstOld M)
  hStrlen : ∀ b sz off str (P : IProp L.Heap),
    (∀ h, P h → L.ReadableBlock b sz h ∧
      (@IProp.sep L.Heap L.sepAlg (L.ByteSlice b off (str.map some ++ [some 0])) (fun _ => True)) h) →
    L.ExtValid "strlen" (strlenSummary L b sz off str P)
  hStrcmp : ∀ b1 b2 sz1 sz2 off1 off2 s1 s2 (P : IProp L.Heap),
    (∀ h, P h → L.ReadableBlock b1 sz1 h ∧ L.ReadableBlock b2 sz2 h ∧
      (@IProp.sep L.Heap L.sepAlg (L.ByteSlice b1 off1 (s1.map some ++ [some 0])) (fun _ => True)) h ∧
      (@IProp.sep L.Heap L.sepAlg (L.ByteSlice b2 off2 (s2.map some ++ [some 0])) (fun _ => True)) h) →
    L.ExtValid "strcmp" (strcmpSummary L b1 b2 sz1 sz2 off1 off2 s1 s2 P)

/-- Preconditions for noreturn process termination calls (`exit`/`_exit`/`_Exit` and `abort`). -/
def exitPre (L : CProgramLogic) (args : List AbsVal) : IProp L.Heap :=
  @IProp.pure L.Heap L.sepAlg (∃ c : Int, args = [.int .i32 c])

def abortPre (L : CProgramLogic) (args : List AbsVal) : IProp L.Heap :=
  @IProp.pure L.Heap L.sepAlg (args = [])

/-- Bundled soundness witnesses for noreturn termination calls (`abort`, `exit`, `_exit`, `_Exit`). -/
structure ExitAxioms (L : CProgramLogic) where
  hAbort : L.ExtValidExit "abort" [] .void false (abortPre L)
  hExit : L.ExtValidExit "exit" [.int .i32] .void false (exitPre L)
  h_exit : L.ExtValidExit "_exit" [.int .i32] .void false (exitPre L)
  h_Exit : L.ExtValidExit "_Exit" [.int .i32] .void false (exitPre L)

end Logic.Interface.Libc
