import SepLogic.SpecAudit
import SepLogic.PCM.ApiTemplate

/-!
# Compiled Test Suite for Wide Precondition Templates & SpecAudit M1–M8 Linter
(`SepLogic.SpecAuditTests`)

Zero-`sorry`, zero-warning (`--wfail`), `leanchecker --fresh`-verified test suite covering:
1. Soundness & same-allocation composition proofs over `SepLogic.PCM.ApiTemplate`
   (`ReadBuf`, `WriteBuf`, `InOutBuf`, `OptCStrSlice`, `OutCell`, `EmbeddedHandle` at offset 120).
2. Clean Tier 0 (🟢) specifications (`PureScalar`, `ReadBuf ∗ WriteBuf`, `OptCStrSlice`,
   `EmbeddedHandle` at offset `120`, `OptOutCell`, pointer-returning specs with strong
   postconditions) → **0 findings, `tier0_TemplatePure`**.
3. Real `Zlib`-style complex specification (BOTH direct AND hidden inside a wrapper `def`!)
   catching `M1` (`"state"`, `"status"`, `"gzindex"`), `M2` (`69`, `73`, `91`, `103`, `65536`),
   `M3` (`PtrDisjoint`, `ZeroPtr`, `PtrBlock`), and `M5` (`boolOps ≥ 5`, `implications ≥ 1`) →
   **`tier2_Flagged`**.
4. Real `gen_specs.py`-style narrowings catching `M3` (`Val.ptr _ 0`), `M4` (missing `= 0` /
   `Val.null` disjunct), `M6` (scalar domain restriction), `M7` (unrecognized custom predicate),
   and `M8` (pointer-returning `FnSpec` / `PCMFnSpec` with `RetCanon`-only postcondition) →
   **`tier2_Flagged`**.
5. Tier 1 (🟡) audited waiver on a `deflatePrime`-style spec citing `"zlib.h:825-829"` →
   **`tier1_AuditedExtra`** with zero unwaived flags (and **`tier2_Flagged`** without waiver).
6. Compile-time `MetaM` regression checks verifying `metrics.unfoldedDefs`, `metrics.magicConsts`,
   `runAuditDecl`, `formatReport`, and `formatReportJson` — failing the Lean build if any
   assertion does not hold.
-/

namespace SepLogic.SpecAuditTests

open Machine C99 C99.Sem C99.Spec C99.Logic SepLogic.PCM SepLogic.PCM.ApiTemplate SepLogic.SpecAudit

/-! ## 1. `ApiTemplate` Soundness & Same-Allocation Composition Proofs (Zero-`sorry`) -/

/-- Zero-length `NULL` tolerance across every nullable/zero-length wide template. -/
theorem test_zero_len_null_templates (tags : TypeEnv) (q : Frac) (ty : CTy)
    (inv : BlockId → Int64 → PProp) :
    (pemp ⊢ ReadBuf .null 0 q []) ∧
    (pemp ⊢ WriteBuf .null 0) ∧
    (pemp ⊢ InOutBuf .null 0 []) ∧
    (pemp ⊢ OptCStrSlice .null q none) ∧
    (pemp ⊢ OptOutCell tags .null ty) ∧
    (pemp ⊢ OptHandleAt .null inv) :=
  ⟨ReadBuf_zero_null q, WriteBuf_zero_null, InOutBuf_zero_null,
   OptCStrSlice_null q, OptOutCell_null tags ty, OptHandleAt_null inv⟩

/-- Fractional read-only sharing: one `ReadBuf` splits cleanly into two equal halves
for aliased/concurrent readers and recombines losslessly. -/
theorem test_readbuf_fractional_sharing (p : Val) (n : Nat) (q : Frac) (bs : List MemByte) :
    ReadBuf p n q bs ⊣⊢
      ReadBuf p n (Frac.split q).1 bs ∗ ReadBuf p n (Frac.split q).2 bs :=
  ReadBuf_split_frac p n q bs

/-- Same-allocation disjoint sub-slices: ONE concrete writable block `b` simultaneously
hosts a fractional `ReadBuf` at `[0, 16)` and an exclusive `WriteBuf` at `[16, 48)`,
bridging directly to `C99.Spec.Readable` / `C99.Spec.Writable` and supporting `writeBytes`
into the `WriteBuf` while automatically framing the sibling `ReadBuf` untouched! -/
theorem test_same_alloc_read_write_and_mutate
    {m : Mem} {b : BlockId} {blk : Block} {q : Frac} {bs' : List MemByte}
    (hblk : m.blocks b = some blk)
    (hrw : blk.perm = .rw)
    (hsz : 48 ≤ blk.size)
    (hinit : ∀ i < 16, ∃ u : UInt8, blk.bytes i = .byte u)
    (hlen' : bs'.length = 32) :
    let bs1 := (List.range 16).map fun i => blk.bytes i
    C99.Spec.Readable m (.ptr b 0) 16 ∧
    C99.Spec.Writable m (.ptr b (Int64.ofInt 16)) 32 ∧
    ∃ m', m.writeBytes b (Int64.ofInt 16) bs' = some m' ∧
      PCMSt m' (ReadBuf (.ptr b 0) 16 q bs1 ∗ InOutBuf (.ptr b (Int64.ofInt 16)) 32 bs') Heaplet.empty := by
  have h0_toInt : (0 : Int64).toInt = 0 := by decide
  have h16_toInt : (Int64.ofInt 16).toInt = 16 := by decide
  have hin1 : Mem.inBounds blk (0 : Int64) 16 = true :=
    C99.Proof.inBounds_iff.mpr ⟨by omega, by simp [h0_toInt]; omega⟩
  have hin2 : Mem.inBounds blk (Int64.ofInt 16) 32 = true :=
    C99.Proof.inBounds_iff.mpr ⟨by omega, by simp; omega⟩
  have hdisj : (0 : Int64).toInt.toNat + 16 ≤ (Int64.ofInt 16).toInt.toNat ∨
               (Int64.ofInt 16).toInt.toNat + 32 ≤ (0 : Int64).toInt.toNat := by
    left; simp [h0_toInt]
  have hs := ReadBuf_WriteBuf_same_alloc (q := q) hblk hrw hin1 hin2 hdisj
  have hbs1Eq : ((List.range 16).map fun i => blk.bytes ((0 : Int64).toInt.toNat + i)) =
      ((List.range 16).map fun i => blk.bytes i) := by
    simp [h0_toInt]
  rw [hbs1Eq] at hs
  have hcb : ConcreteBytes ((List.range 16).map fun i => blk.bytes i) := by
    intro mb hmem
    rcases List.mem_map.mp hmem with ⟨i, hi, rfl⟩
    exact hinit i (List.mem_range.mp hi)
  have hread : C99.Spec.Readable m (.ptr b 0) 16 :=
    ReadBuf_to_Readable hs (by decide) hcb
  have hsComm : PCMSt m (WriteBuf (.ptr b (Int64.ofInt 16)) 32 ∗
      ReadBuf (.ptr b 0) 16 q ((List.range 16).map fun i => blk.bytes i)) Heaplet.empty :=
    hs.conseq (psep_comm _ _).mp
  have hwriteSpec : C99.Spec.Writable m (.ptr b (Int64.ofInt 16)) 32 :=
    WriteBuf_to_Writable hsComm (by decide)
  obtain ⟨b', off', m', _, hpEq, hwb, hs'⟩ := WriteBuf_writeBytes hsComm (by decide) hlen'
  injection hpEq with hb' hoff'
  subst hb'; subst hoff'
  exact ⟨hread, hwriteSpec, m', hwb, hs'.conseq (psep_comm _ _).mp⟩

/-- The byte at offset four belongs to this one-byte member. The byte at offset five does not. -/
theorem memberByteScope (b : BlockId) (q : Frac) :
    (PointsToRaw b 4 q [.byte 7] ⊢ ReadBuf (.ptr b 4 (some ⟨4, 5, []⟩)) 1 q [.byte 7]) ∧
    (∀ h, ¬ WriteBuf (.ptr b 5 (some ⟨4, 5, []⟩)) 1 h) := by
  constructor
  · exact ReadBuf_of_ptr_origin (off := 4) (by decide) (by decide)
  · rintro h (⟨hz, _⟩ | ⟨_, _, _, _, _, heq, hcover, _⟩)
    · omega
    · cases heq
      contradiction

/-- Clean PCM-atom handle invariant for a struct embedded at arbitrary non-zero offset `off`
(e.g. offset `120` inside a larger caller struct). -/
def cleanStreamHandleInv (tags : TypeEnv) (bm : BlockMeta) (v : BitVec 32)
    (b : BlockId) (off : Int64) : PProp :=
  BlockInfo b bm ∗ PointsTo tags b off.toInt.toNat Frac.full (.int .u32) (.int .u32 v)

/-- Embedded handle at offset `120` composing with a sibling `ReadBuf` at offset `0` inside
the SAME `BlockId b`. -/
theorem test_embedded_handle_offset_120_same_alloc
    (tags : TypeEnv) (b : BlockId) (bm : BlockMeta) (v : BitVec 32)
    (q : Frac) (hdr : List MemByte) :
    PointsToRaw b 0 q hdr ∗ cleanStreamHandleInv tags bm v b (Int64.ofInt 120) ⊢
      ReadBuf (.ptr b 0) hdr.length q hdr ∗
      EmbeddedHandle b (Int64.ofInt 120) (cleanStreamHandleInv tags bm v) := by
  have h0 : (0 : Int64).toInt = 0 := by decide
  have h120 : 0 ≤ (Int64.ofInt 120).toInt := by decide
  simpa [h0] using EmbeddedHandle_frame_sibling (offBuf := (0 : Int64)) (offH := Int64.ofInt 120)
    (q := q) (bs := hdr) (inv := cleanStreamHandleInv tags bm v) (by decide) h120

/-! ## 2. Clean Tier 0 (🟢) Specifications — Must Grade `tier0_TemplatePure` with 0 Findings -/

/-- Tier 0 Example A: `PureScalar` only (hostile-input integers, zero range restrictions). -/
def cleanPureScalarSpec : PCMFnSpec where
  paramTys := [.int .u32, .int .u64]
  retTy := .int .u32
  pre := fun _ args =>
    match args with
    | [x, y] => PureScalar (.int .u32) x ∗ PureScalar (.int .u64) y
    | _ => ⌜False⌝
  post := fun _ _ rv => ⌜RetCanon (.int .u32) rv⌝

/-- Tier 0 Example B: `ReadBuf` + `WriteBuf` (same allocation supported, `len = 0 → NULL` allowed). -/
def cleanSameAllocBufSpec : PCMFnSpec where
  paramTys := [.ptr (.const_ (.int .u8)), .ptr (.int .u8), .int .u64]
  retTy := .int .i32
  ghost := Frac × List MemByte
  pre := fun g args =>
    match args with
    | [src, dst, .int .u64 n] =>
      PureScalar (.int .u64) (.int .u64 n) ∗
      ReadBuf src n.toNat g.1 g.2 ∗
      WriteBuf dst n.toNat
    | _ => ⌜False⌝
  post := fun g args rv =>
    match args with
    | [src, dst, .int .u64 n] =>
      ⌜RetCanon (.int .i32) rv⌝ ∗
      ReadBuf src n.toNat g.1 g.2 ∗
      InOutBuf dst n.toNat g.2
    | _ => ⌜False⌝

/-- Tier 0 Example C: `OptCStrSlice` (nullable C-string query returning a valid optional C string). -/
def cleanOptCStrSpec : PCMFnSpec where
  paramTys := [.ptr (.const_ (.int .i8))]
  retTy := .ptr (.const_ (.int .i8))
  ghost := Frac × Option (List UInt8)
  pre := fun g args =>
    match args with
    | [s] => OptCStrSlice s g.1 g.2
    | _ => ⌜False⌝
  post := fun g args rv =>
    match args with
    | [s] => OptCStrSlice s g.1 g.2 ∗ OptCStrSlice rv Frac.half g.2
    | _ => ⌜False⌝

/-- Tier 0 Example D: `EmbeddedHandle` at byte offset `120` inside a larger caller struct. -/
def cleanEmbeddedHandle120Spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr .void, .int .u32]
  retTy := .int .i32
  ghost := BlockId × BlockMeta × BitVec 32
  pre := fun g args =>
    match args with
    | [p, v] =>
      ⌜p = .ptr g.1 (Int64.ofInt 120)⌝ ∗
      PureScalar (.int .u32) v ∗
      EmbeddedHandle g.1 (Int64.ofInt 120) (cleanStreamHandleInv tags g.2.1 g.2.2)
    | _ => ⌜False⌝
  post := fun g _ rv =>
    ⌜RetCanon (.int .i32) rv⌝ ∗
    EmbeddedHandle g.1 (Int64.ofInt 120) (cleanStreamHandleInv tags g.2.1 g.2.2)

/-- Tier 0 Example E: `OptOutCell` + `InOutBuf` (in-place transform with optional output count). -/
def cleanOutCellSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr (.int .u8), .int .u64, .ptr (.int .u64)]
  retTy := .int .i32
  ghost := List MemByte
  pre := fun g args =>
    match args with
    | [buf, .int .u64 n, outLen] =>
      PureScalar (.int .u64) (.int .u64 n) ∗
      InOutBuf buf n.toNat g ∗
      OptOutCell tags outLen (.int .u64)
    | _ => ⌜False⌝
  post := fun g args rv =>
    match args with
    | [buf, .int .u64 n, outLen] =>
      ⌜RetCanon (.int .i32) rv⌝ ∗
      InOutBuf buf n.toNat g ∗
      OptOutCell tags outLen (.int .u64)
    | _ => ⌜False⌝

/-- Tier 0 Example F: `memcpy`-style pointer return aliased to valid `InOutBuf dst` (must pass M8!). -/
def cleanMemcpyPtrRetSpec : PCMFnSpec where
  paramTys := [.ptr .void, .ptr (.const_ .void), .int .u64]
  retTy := .ptr .void
  ghost := Frac × List MemByte
  pre := fun g args =>
    match args with
    | [dst, src, .int .u64 n] =>
      PureScalar (.int .u64) (.int .u64 n) ∗
      ReadBuf src n.toNat g.1 g.2 ∗
      WriteBuf dst n.toNat
    | _ => ⌜False⌝
  post := fun g args rv =>
    match args with
    | [dst, src, .int .u64 n] =>
      ⌜rv = dst⌝ ∗
      ReadBuf src n.toNat g.1 g.2 ∗
      InOutBuf dst n.toNat g.2
    | _ => ⌜False⌝

#audit_spec_expect cleanPureScalarSpec .tier0_TemplatePure exact []
#audit_spec_expect cleanSameAllocBufSpec .tier0_TemplatePure exact []
#audit_spec_expect cleanOptCStrSpec .tier0_TemplatePure exact []
#audit_spec_expect cleanEmbeddedHandle120Spec .tier0_TemplatePure exact []
#audit_spec_expect cleanOutCellSpec .tier0_TemplatePure exact []
#audit_spec_expect cleanMemcpyPtrRetSpec .tier0_TemplatePure exact []

/-- Tier 0 Example G: explicit `n = 0 ∨ (0 < n ∧ Readable m p n)` must NOT trigger M4 or M6! -/
def cleanExplicitZeroGuardPre (m : Mem) (p : Val) (n : Nat) : Prop :=
  n = 0 ∨ (0 < n ∧ C99.Spec.Readable m p n)

/-- Tier 0 Example H: pointer-returning `C99.FnContract` with strong `OptCString` postcondition
must pass M8 with 0 findings. -/
def cleanPtrRetContract : C99.FnContract Unit where
  fnName := "strerror_safe"
  paramTys := [.int .i32]
  variadic := false
  retTy := .ptr (.const_ (.int .i8))
  pre := fun _ _ _ _ args =>
    match args with
    | [err] => ValHasCTy (.int .i32) err
    | _ => False
  modSet := fun _ _ _ _ _ _ => False
  post := fun _ _ _ _ _ rv m' _ => C99.Spec.OptCString m' rv

#audit_spec_expect cleanExplicitZeroGuardPre .tier0_TemplatePure exact []
#audit_spec_expect cleanPtrRetContract .tier0_TemplatePure exact []

/-! ## 3. Real `Zlib`-Style Complex Specs (Direct AND Hidden Inside a Wrapper `def`) -/

/-- Direct `Zlib` `deflateParams`-style `FnContract` exhibiting M1 (`"state"`, `"status"`,
`"gzindex"`), M2 (`69`, `73`, `91`, `103`, `65536`), M3 (`ZeroPtr`, `PtrDisjoint`, `PtrBlock`),
and M5 (`boolOps ≥ 5`, `implications ≥ 1`, `quantifiers ≥ 3`). -/
def zlibDeflateParamsDirectSpec : C99.FnContract Unit where
  fnName := "deflateParams"
  paramTys := [.ptr (.structTy "z_stream_s"), .int .i32, .int .i32]
  variadic := false
  retTy := .int .i32
  pre := fun tags owned _ m args =>
    match args with
    | [strm, _, _] =>
      strm = .null ∨
      (ZeroPtr strm ∧ TypedCell tags m strm (.structTy "z_stream_s") ∧ DisjointFrom strm owned ∧
        ∃ st h status gzIdx extraPtr extraLen namePtr,
          readField? tags m strm "z_stream_s" "state" = some st ∧
          readField? tags m st "internal_state" "gzhead" = some h ∧
          readNatField? tags m st "internal_state" "status" = some status ∧
          readNatField? tags m st "internal_state" "gzindex" = some gzIdx ∧
          readField? tags m h "gz_header_s" "extra" = some extraPtr ∧
          readNatField? tags m h "gz_header_s" "extra_len" = some extraLen ∧
          readField? tags m h "gz_header_s" "name" = some namePtr ∧
          PtrDisjoint h strm ∧
          PtrBlock extraPtr ≠ PtrBlock strm ∧
          (status = 69 → (extraPtr = .null → gzIdx = 0) ∧ (extraPtr ≠ .null → gzIdx ≤ extraLen % 65536)) ∧
          (status = 73 → (namePtr = .null → gzIdx = 0)) ∧
          (status = 91 ∨ status = 103 → gzIdx = 0))
    | _ => False
  modSet := fun _ _ _ _ _ _ => False
  post := fun _ _ _ _ _ _ _ _ => True

/-- Helper `def` attempting to disguise the exact same `Zlib`-style smells behind a 1-line
wrapper call — bounded delta-unfolding MUST pierce this wrapper and expose M1, M2, M3, M5, M7! -/
def zlibHiddenWrapperPre (tags : TypeEnv) (owned : BlockSet) (m : Mem) (strm : Val) : Prop :=
  strm = .null ∨
  (ZeroPtr strm ∧ DisjointFrom strm owned ∧
    ∃ st h status gzIdx extraPtr extraLen,
      readField? tags m strm "z_stream_s" "state" = some st ∧
      readField? tags m st "internal_state" "gzhead" = some h ∧
      readNatField? tags m st "internal_state" "status" = some status ∧
      readNatField? tags m st "internal_state" "gzindex" = some gzIdx ∧
      readField? tags m h "gz_header_s" "extra" = some extraPtr ∧
      readNatField? tags m h "gz_header_s" "extra_len" = some extraLen ∧
      PtrDisjoint h strm ∧
      (status = 69 → gzIdx ≤ extraLen % 65536) ∧
      (status = 73 ∨ status = 91 ∨ status = 103 → gzIdx = 0))

def zlibDeflateParamsWrappedSpec : C99.FnContract Unit where
  fnName := "deflateParams_wrapped"
  paramTys := [.ptr (.structTy "z_stream_s"), .int .i32, .int .i32]
  variadic := false
  retTy := .int .i32
  pre := fun tags owned _ m args =>
    match args with
    | [strm, _, _] => zlibHiddenWrapperPre tags owned m strm
    | _ => False
  modSet := fun _ _ _ _ _ _ => False
  post := fun _ _ _ _ _ _ _ _ => True

#audit_spec_expect zlibDeflateParamsDirectSpec .tier2_Flagged
  requiring [.M1_InternalStateLeak, .M2_MagicConstInPre, .M3_WholeBlockOrZeroOffset, .M5_HighPrecondComplexity]

#audit_spec_expect zlibDeflateParamsWrappedSpec .tier2_Flagged
  requiring [.M1_InternalStateLeak, .M2_MagicConstInPre, .M3_WholeBlockOrZeroOffset, .M5_HighPrecondComplexity, .M7_UnauditedExtraPrecond]

/-! ## 4. Real `gen_specs.py`-Style Narrowings (M3, M4, M6, M7, M8) -/

/-- `gen_specs.py`-style narrowing: hardcoded `Val.ptr b 0` (M3) + raw `FArr` without
a `len = 0` or `Val.null` disjunct (M4). -/
def genSpecsNarrowPtr0Buf : C99.Logic.FnSpec where
  paramTys := [.ptr (.const_ (.int .u8)), .int .u64]
  retTy := .int .i32
  ghost := BlockId × BitVec 64
  pre := fun g args => hpure (args = [.ptr g.1 0, .int .u64 g.2])
  ro := fun g _ F => FArr [] F g.1 (.int .u8) g.2.toNat
  post := fun _ _ rv => hpure (RetCanon (.int .i32) rv)

/-- `gen_specs.py`-style weak pointer postcondition on `C99.Logic.FnSpec`:
returns `const char *` with `RetCanon`-only postcondition (M8). -/
def genSpecsWeakPtrRetFnSpec : C99.Logic.FnSpec where
  paramTys := [.int .u32]
  retTy := .ptr (.const_ (.int .i8))
  pre := fun _ _ => emp
  post := fun _ _ rv => hpure (RetCanon (.ptr (.const_ (.int .i8))) rv)

/-- Weak pointer postcondition on `PCMFnSpec`: returns `void *` with `RetCanon`-only post (M8). -/
def genSpecsWeakPtrRetPCMSpec : PCMFnSpec where
  paramTys := [.int .u64]
  retTy := .ptr .void
  pre := fun _ args =>
    match args with
    | [n] => PureScalar (.int .u64) n
    | _ => ⌜False⌝
  post := fun _ _ rv => ⌜RetCanon (.ptr .void) rv⌝

/-- Standalone `Prop` precondition using raw `C99.Spec.Readable` without `len = 0`/`null` (M4). -/
def narrowReadableNoZeroPre (m : Mem) (p : Val) (n : Nat) : Prop :=
  C99.Spec.Readable m p n

/-- Scalar domain restriction on a plain integer argument without waiver (M6). -/
def scalarDomainRestrictedSpec : PCMFnSpec where
  paramTys := [.int .i32]
  retTy := .int .i32
  pre := fun _ args =>
    match args with
    | [.int .i32 bits] =>
      PureScalar (.int .i32) (.int .i32 bits) ∗ ⌜bits.toInt ≤ 16⌝
    | _ => ⌜False⌝
  post := fun _ _ rv => ⌜RetCanon (.int .i32) rv⌝

/-- Unrecognized custom predicate outside the Wide Template allowlist (M7). -/
def customParityPre (v : Val) : Prop :=
  ∃ k : Nat, v = .int .u32 (BitVec.ofNat 32 (2 * k))

def customUnrecognizedPredSpec : PCMFnSpec where
  paramTys := [.int .u32]
  retTy := .int .i32
  pre := fun _ args =>
    match args with
    | [v] => PureScalar (.int .u32) v ∗ ⌜customParityPre v⌝
    | _ => ⌜False⌝
  post := fun _ _ rv => ⌜RetCanon (.int .i32) rv⌝

#audit_spec_expect genSpecsNarrowPtr0Buf .tier2_Flagged
  exact [.M3_WholeBlockOrZeroOffset, .M4_MissingNullWhenZeroLen]

def narrowMemberPtr0Buf : C99.Logic.FnSpec := { genSpecsNarrowPtr0Buf with
  pre := fun g args => hpure (args = [.ptr g.1 0 (some ⟨0, 4, []⟩), .int .u64 g.2]) }

#audit_spec_expect narrowMemberPtr0Buf .tier2_Flagged
  exact [.M3_WholeBlockOrZeroOffset, .M4_MissingNullWhenZeroLen]

#audit_spec_expect genSpecsWeakPtrRetFnSpec .tier2_Flagged
  exact [.M8_WeakPtrPostcond]

#audit_spec_expect genSpecsWeakPtrRetPCMSpec .tier2_Flagged
  exact [.M8_WeakPtrPostcond]

#audit_spec_expect narrowReadableNoZeroPre .tier2_Flagged
  exact [.M4_MissingNullWhenZeroLen]

#audit_spec_expect scalarDomainRestrictedSpec .tier2_Flagged
  exact [.M6_ScalarDomainRestriction]

#audit_spec_expect customUnrecognizedPredSpec .tier2_Flagged
  exact [.M7_UnauditedExtraPrecond]

/-- Pattern-matched `Val.ptr b 0` inside `match args with | [.ptr b 0, ...]` catches M3 + M4! -/
def pcmMatchPtrZeroBufSpec : PCMFnSpec where
  paramTys := [.ptr (.const_ (.int .u8)), .int .u64]
  retTy := .int .i32
  ghost := List MemByte
  pre := fun g args =>
    match args with
    | [.ptr b 0, .int .u64 n] => ⌜g.length = n.toNat⌝ ∗ PointsToRaw b 0 Frac.full g
    | _ => ⌜False⌝
  post := fun _ _ rv => ⌜RetCanon (.int .i32) rv⌝

/-- Pointer-returning `C99.FnContract` whose `post` is only `True` triggers M8! -/
def weakPtrRetContract : C99.FnContract Unit where
  fnName := "weak_ptr_ret"
  paramTys := [.int .u64]
  variadic := false
  retTy := .ptr .void
  pre := fun _ _ _ _ args =>
    match args with
    | [n] => ValHasCTy (.int .u64) n
    | _ => False
  modSet := fun _ _ _ _ _ _ => False
  post := fun _ _ _ _ _ _ _ _ => True

/-- Smuggling M1 (`"status"`) + M2 (`69`) inside an `EmbeddedHandle` invariant at offset `120`:
must catch M1 and M2 (for `69`), while NOT flagging offset `120`! -/
def smuggledHandleInv (tags : TypeEnv) (m : Mem) (b : BlockId) (off : Int64) : PProp :=
  ⌜readNatField? tags m (.ptr b off) "internal_state" "status" = some 69⌝

def smuggledEmbeddedHandleSpec (tags : TypeEnv) (m : Mem) : PCMFnSpec where
  paramTys := [.ptr .void]
  retTy := .int .i32
  ghost := BlockId
  pre := fun b args =>
    match args with
    | [p] => ⌜p = .ptr b (Int64.ofInt 120)⌝ ∗ EmbeddedHandle b (Int64.ofInt 120) (smuggledHandleInv tags m)
    | _ => ⌜False⌝
  post := fun _ _ rv => ⌜RetCanon (.int .i32) rv⌝

/-- 3-layer nested wrapper chain verifying multi-level bounded delta-unfolding catches hidden M2! -/
def deepWrap3 (n : Nat) : Prop := n = 999
def deepWrap2 (n : Nat) : Prop := deepWrap3 n
def deepWrap1 (n : Nat) : Prop := deepWrap2 n

#audit_spec_expect pcmMatchPtrZeroBufSpec .tier2_Flagged
  exact [.M3_WholeBlockOrZeroOffset, .M4_MissingNullWhenZeroLen]

#audit_spec_expect weakPtrRetContract .tier2_Flagged
  exact [.M8_WeakPtrPostcond]

#audit_spec_expect smuggledEmbeddedHandleSpec .tier2_Flagged
  exact [.M1_InternalStateLeak, .M2_MagicConstInPre]

#audit_spec_expect deepWrap1 .tier2_Flagged
  requiring [.M2_MagicConstInPre, .M7_UnauditedExtraPrecond]

/-! ## 5. Tier 1 (🟡) Audited Waiver (`deflatePrime`-Style, `zlib.h:825-829`) -/

/-- `deflatePrime`-style public contract: clean nullable handle plus the documented
`zlib.h:825-829` precondition `strm->state->sym_next == 0` (M1) and `bits ≤ 16` (M6). -/
def deflatePrimeStyleSpec : C99.FnContract Unit where
  fnName := "deflatePrime"
  paramTys := [.ptr (.structTy "z_stream_s"), .int .i32, .int .i32]
  variadic := false
  retTy := .int .i32
  pre := fun tags _ _ m args =>
    match args with
    | [strm, .int .i32 bits, _] =>
      (strm = .null ∨
        ∃ st, readField? tags m strm "z_stream_s" "state" = some st ∧
              readNatField? tags m st "internal_state" "sym_next" = some 0) ∧
      bits.toInt ≤ 16
    | _ => False
  modSet := fun _ _ _ _ _ _ => False
  post := fun _ _ _ _ _ _ _ _ => True

def deflatePrimeWaivers : List SpecWaiver :=
  [ { fnName := "deflatePrime"
      code := .M1_InternalStateLeak
      headerCitation := "zlib.h:825-829"
      reason := "deflatePrime may only be called with no buffered symbols (sym_next == 0) per zlib.h" },
    { fnName := "deflatePrime"
      code := .M6_ScalarDomainRestriction
      headerCitation := "zlib.h:825-829"
      reason := "bits parameter bounded by 16 per zlib.h documentation" } ]

-- Without waivers, `deflatePrimeStyleSpec` MUST be flagged Tier 2!
#audit_spec_expect deflatePrimeStyleSpec .tier2_Flagged
  exact [.M1_InternalStateLeak, .M6_ScalarDomainRestriction]

-- With audited waivers citing `zlib.h:825-829`, it grades Tier 1 (🟡) with 0 unwaived flags!
#audit_spec_expect deflatePrimeStyleSpec with deflatePrimeWaivers tier .tier1_AuditedExtra
  exact [.M1_InternalStateLeak, .M6_ScalarDomainRestriction]

-- An un-cited waiver (empty `headerCitation`) MUST NOT bypass audit flags!
def uncitedWaivers : List SpecWaiver :=
  [ { fnName := "deflatePrime"
      code := .M1_InternalStateLeak
      headerCitation := ""
      reason := "no citation" },
    { fnName := "deflatePrime"
      code := .M6_ScalarDomainRestriction
      headerCitation := ""
      reason := "no citation" } ]

#audit_spec_expect deflatePrimeStyleSpec with uncitedWaivers tier .tier2_Flagged
  exact [.M1_InternalStateLeak, .M6_ScalarDomainRestriction]

/-! ## 6. Compile-Time `MetaM` Metrics, Unfolding & Report Formatting Assertions -/

section MetaAssertions
open Lean Meta Elab Command

-- Check remaining negative test cases + deep metrics invariants (unfoldedDefs, magicConsts, JSON)
run_cmd do
  let rNarrow ← liftTermElabM (runAuditDecl ``narrowReadableNoZeroPre [])
  unless rNarrow.tier == .tier2_Flagged && rNarrow.allCodes == [.M4_MissingNullWhenZeroLen] do
    throwError "Expected M4-only Tier 2 for narrowReadableNoZeroPre, got:\n{formatReport rNarrow}"

  let rScalar ← liftTermElabM (runAuditDecl ``scalarDomainRestrictedSpec [])
  unless rScalar.tier == .tier2_Flagged && rScalar.allCodes == [.M6_ScalarDomainRestriction] do
    throwError "Expected M6-only Tier 2 for scalarDomainRestrictedSpec, got:\n{formatReport rScalar}"

  let rCustom ← liftTermElabM (runAuditDecl ``customUnrecognizedPredSpec [])
  unless rCustom.tier == .tier2_Flagged && rCustom.allCodes == [.M7_UnauditedExtraPrecond] do
    throwError "Expected M7-only Tier 2 for customUnrecognizedPredSpec, got:\n{formatReport rCustom}"

  -- Verify Zlib direct spec exact magic constants & complexity thresholds
  let rZDirect ← liftTermElabM (runAuditDecl ``zlibDeflateParamsDirectSpec [])
  for mc in [69, 73, 91, 103, 65536] do
    unless rZDirect.metrics.magicConsts.contains mc do
      throwError "Expected magic constant {mc} in zlibDeflateParamsDirectSpec, got {rZDirect.metrics.magicConsts}"
  unless rZDirect.metrics.boolOps ≥ 5 && rZDirect.metrics.implications ≥ 1 do
    throwError "Expected boolOps ≥ 5 & implications ≥ 1 for zlibDeflateParamsDirectSpec, got {repr rZDirect.metrics}"

  -- Verify Zlib wrapped spec actually unfolded `zlibHiddenWrapperPre` and caught all hidden smells
  let rZWrap ← liftTermElabM (runAuditDecl ``zlibDeflateParamsWrappedSpec [])
  unless rZWrap.metrics.unfoldedDefs.contains ``zlibHiddenWrapperPre do
    throwError "Expected `zlibHiddenWrapperPre` in unfoldedDefs, got {rZWrap.metrics.unfoldedDefs}"
  for mc in [69, 73, 91, 103, 65536] do
    unless rZWrap.metrics.magicConsts.contains mc do
      throwError "Expected hidden magic constant {mc} after unfolding wrapper, got {rZWrap.metrics.magicConsts}"

  -- Verify Tier 1 waiver report has 0 unwaived findings and clean JSON + text output
  let rPrimeWaived ← liftTermElabM (runAuditDecl ``deflatePrimeStyleSpec deflatePrimeWaivers)
  unless rPrimeWaived.tier == .tier1_AuditedExtra && rPrimeWaived.unwaivedFindings.isEmpty do
    throwError "Expected Tier 1 with 0 unwaived findings, got:\n{formatReport rPrimeWaived}"
  let hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1
  let txt := formatReport rPrimeWaived
  let js := formatReportJson rPrimeWaived
  unless hasSub txt "Tier 1" && hasSub txt "zlib.h:825-829" do
    throwError "Unexpected formatReport output:\n{txt}"
  unless hasSub js "tier1_AuditedExtra" && hasSub js "\"unwaivedCount\": 0" do
    throwError "Unexpected formatReportJson output:\n{js}"

  -- Verify smuggled EmbeddedHandle catches `69` but NOT offset `120`!
  let rSmug ← liftTermElabM (runAuditDecl ``smuggledEmbeddedHandleSpec [])
  unless rSmug.metrics.magicConsts == [69] do
    throwError "Expected magicConsts=[69] (excluding offset 120), got {rSmug.metrics.magicConsts}"

  -- Verify clean Tier 0 JSON output has 0 findings
  let rClean ← liftTermElabM (runAuditDecl ``cleanEmbeddedHandle120Spec [])
  unless rClean.tier == .tier0_TemplatePure && rClean.findings.isEmpty do
    throwError "Expected Tier 0 for cleanEmbeddedHandle120Spec, got:\n{formatReport rClean}"
  let jsClean := formatReportJson rClean
  unless hasSub jsClean "tier0_TemplatePure" && hasSub jsClean "\"findings\": []" do
    throwError "Unexpected clean JSON output:\n{jsClean}"

end MetaAssertions

/-- Regression test from 146-contract corpus run: `c_fn` wraps `ensures` in `have ret := retVal; ...`,
so `letE` return-value alias tracking must recognize `C99.Spec.CString m' ret` as Tier 0 (no M8). -/
def cFnHaveRetCStringContract : C99.FnContract Unit where
  fnName := "demo_version"
  paramTys := []
  variadic := false
  retTy := .ptr (.const_ (.int .i8))
  pre := fun _ _ _ _ args => match args with | [] => True | _ => False
  modSet := fun _ _ _ _ _ _ => False
  post := fun _ _ view _ args retVal m' view' =>
    match args with
    | [] =>
      have ret := retVal
      C99.Spec.CString m' ret ∧ view' = view
    | _ => False

#audit_spec_expect cFnHaveRetCStringContract .tier0_TemplatePure

end SepLogic.SpecAuditTests
