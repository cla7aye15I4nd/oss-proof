import Libpsl.Proof.Psl.LibcFnValid
import Libpsl.Proof.Psl.Sep.Specs
import Libpsl.External.Runtime
import SepLogic.Alloc
import SepLogic.ArrOff
import SepLogic.Struct
import SepLogic.Tactic

/-!
# Verified Separation-Logic Specs for Loader & `psl_latest` Externals (`Libpsl.Proof.Psl.Sep.LoaderExterns`)

Proves `C99.Logic.FnValid` against `Libpsl.External.RuntimeContracts` for all remaining
external C functions used by the libpsl loader (`psl_load_fp`, `psl_load_file`,
`vector_alloc`, `vector_add`, `suffix_merge_duplicates`) and `psl_latest` (`insert_file`):
- `calloc` (`callocZeroSpec`: fresh zero-filled 16-byte-aligned heap block `mblockZero`)
- `malloc` (`mallocASpecOpt`: fresh 16-byte-aligned heap block `mblock`)
- `realloc` (`reallocRawSpec`: exact-block resize, zero-size free, or failure preserving old block)
- `memcpy` (`memcpyRawSpec`: raw-byte copy preserving arbitrary `MemByte`s including struct padding)
- `strstr` (`strstrSpec`: read-only substring search on two frame strings)
- `atoi` (`atoiShortSpec`: read-only integer parse on strings of length ≤ 18, no overflow/errno)
- `fopen` (`fopenSpec`: allocates fresh `.heap` stream token `streamTok`)
- `fclose` (`fcloseSpec`: consumes `.heap` stream token `streamTok`)
- `feof` (`feofSpec`: read-only EOF query on `FStream`)
- `fgets` (`fgetsSpec`: line read into owned `char` array, returning NUL-terminated string on non-null)
- `fread` (`freadSpec`: raw byte read into owned block at offset, preserving prior bytes)
- `stat` (`statSpecOpt`: writes `st_mtim.tv_sec` at offset 88 on success)

All specs use `NoGlobalAt (some eBlk) F` on errno-writing externals so they compose seamlessly
with `Libpsl.PslSafety`'s `c_nonglob` and `QueryApi.restrictExtErrnoGlobal`.
-/

namespace Libpsl.PslSafety

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic Libpsl.External

set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000

/-! ## 1. Core Heaplet Atoms & Shared Helpers -/

abbrev fileP : CTy := .ptr (.typedef "FILE" (.structTy "_IO_FILE"))
abbrev statP : CTy := .ptr (.structTy "stat")
abbrev tvSecTy : CTy := .typedef "__time_t" (.int .i64)

/-- A live global block at `b` in memory `m` (definitionally equal to `QueryApi.GlobalAt`). -/
abbrev IsGlobalAt (b : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ blk.kind = .global

/-- A fresh zero-initialized, 16-byte-aligned heap block of `sz` bytes (as `calloc` returns). -/
def mblockZero (b : BlockId) (sz : Nat) : HProp := fun h =>
  ∃ blk, h = PMem.single b blk ∧ blk.kind = .heap ∧ blk.perm = .rw ∧ blk.size = sz ∧
    blk.baseAddr.toNat % 16 = 0 ∧ ∀ i, blk.bytes i = .byte 0

theorem mblockZero.mblock {b : BlockId} {sz : Nat} {h : PMem} (hs : mblockZero b sz h) :
    mblock b sz h := by
  obtain ⟨blk, rfl, hk, hp, hsz, hba, _⟩ := hs
  unfold C99.Logic.mblock
  exact ⟨blk, rfl, hk, hp, hsz, hba⟩

theorem mblockZero.heapBlock {b : BlockId} {sz : Nat} {h : PMem} (hs : mblockZero b sz h) :
    heapBlock b sz h := hs.mblock.heapBlock

theorem mblockZero_nonGlobal {b : BlockId} {sz : Nat} : NonGlobalAtom (mblockZero b sz) := by
  intro h hs b' blk hb
  obtain ⟨blk0, rfl, hk, _⟩ := hs
  by_cases hEq : b' = b
  · subst hEq; rw [PMem.single_self] at hb; cases hb; rw [hk]; decide
  · simp [PMem.single, hEq] at hb

theorem mblock_nonGlobal {b : BlockId} {sz : Nat} : NonGlobalAtom (mblock b sz) := by
  intro h hs b' blk hb
  unfold mblock at hs
  obtain ⟨blk0, rfl, hk, _⟩ := hs
  by_cases hEq : b' = b
  · subst hEq; rw [PMem.single_self] at hb; cases hb; rw [hk]; decide
  · simp [PMem.single, hEq] at hb

/-- Zero value read from all-zero bytes for a scalar C type. -/
def zeroScalarVal? (ty : CTy) : Option Val :=
  match ty.unqual with
  | .int k => some (.int k 0)
  | .enumTy _ isU => some (.int (if isU then .u32 else .i32) 0)
  | .ptr _ => some .null
  | .fnPtr _ _ _ => some .null
  | _ => none

theorem readVal_all_zero {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {o : Nat} {ty : CTy} {sk : ScalarKind} {v : Val}
    (hb : m.blocks b = some blk)
    (hzero : ∀ i, blk.bytes i = .byte 0)
    (hsk : scalarKind? ty = some sk)
    (hv : zeroScalarVal? ty = some v)
    (hfit : o + sk.bytes ≤ blk.size)
    (hal : (blk.baseAddr.toNat + o) % sk.bytes = 0) :
    readVal tags m b (Int64.ofInt (o : Int)) ty = some v := by
  have hto : (Int64.ofInt (o : Int)).toInt = (o : Int) :=
    ofInt_off_toInt (n := blk.size) (Int.natCast_nonneg o) (by omega) blk.sizeLt
  have hin : Mem.inBounds blk (Int64.ofInt (o : Int)) sk.bytes = true := by
    rw [inBounds_iff]; rw [hto]; exact ⟨Int.natCast_nonneg o, by omega⟩
  have hrb : m.readBytes b (Int64.ofInt (o : Int)) sk.bytes =
      some (List.replicate sk.bytes (.byte 0)) := by
    rw [readBytes_of_bounds hb hin]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      exact hzero _
  have hisAl : Mem.isAligned blk (Int64.ofInt (o : Int)) sk.bytes = true := by
    rw [isAligned_iff]
    refine ⟨by rw [hto]; exact Int.natCast_nonneg o, ?_, ?_⟩
    · cases sk with
      | ptr => decide
      | fn => decide
      | «int» k => cases k <;> decide
    · rw [hto, Int.toNat_natCast]; exact hal
  unfold readVal
  unfold scalarKind? at hsk
  unfold zeroScalarVal? at hv
  cases hu : ty.unqual with
  | «int» k =>
    rw [hu] at hsk hv
    cases hsk; cases hv
    simp only [ScalarKind.bytes] at hisAl hrb
    have hk_al : k.align = k.bytes := by cases k <;> rfl
    have hdec : Mem.decodeInt k (List.replicate k.bytes (.byte 0)) = some 0 := by
      cases k <;> decide
    simp only [CTy.intKind?, CTy.unqual, hb, hk_al, hisAl, guard, pure, Pure.pure, ↓reduceIte,
      hrb, hdec, bind, Option.bind]
  | enumTy nm isU =>
    rw [hu] at hsk hv
    cases hsk; cases hv
    simp only [ScalarKind.bytes] at hisAl hrb
    cases isU with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hisAl hrb ⊢
      have hdec4 : Mem.decodeInt .i32 (List.replicate IntKind.i32.bytes (.byte 0)) = some 0 := by decide
      simp only [CTy.intKind?, CTy.unqual, hb, show IntKind.i32.align = IntKind.i32.bytes from rfl,
        Bool.false_eq_true, ↓reduceIte, hisAl, guard, pure, Pure.pure, hrb, hdec4, bind, Option.bind]
      rfl
    | true =>
      simp only [↓reduceIte] at hisAl hrb ⊢
      have hdec4 : Mem.decodeInt .u32 (List.replicate IntKind.u32.bytes (.byte 0)) = some 0 := by decide
      simp only [CTy.intKind?, CTy.unqual, hb, show IntKind.u32.align = IntKind.u32.bytes from rfl,
        ↓reduceIte, hisAl, guard, pure, Pure.pure, hrb, hdec4, bind, Option.bind]
      rfl
  | ptr inner =>
    rw [hu] at hsk hv
    cases hsk; cases hv
    simp only [ScalarKind.bytes] at hisAl hrb
    have hdec : Mem.decodePtr (List.replicate 8 (.byte 0)) = some .null := by decide
    simp only [hb, hisAl, guard, pure, Pure.pure, ↓reduceIte, hrb, hdec, bind, Option.bind]
  | fnPtr r ps var =>
    rw [hu] at hsk hv
    cases hsk; cases hv
    simp only [ScalarKind.bytes] at hisAl hrb
    have hdec : Mem.decodePtr (List.replicate 8 (.byte 0)) = some .null := by decide
    simp only [hb, hisAl, guard, pure, Pure.pure, ↓reduceIte, hrb, hdec, bind, Option.bind]
  | _ => rw [hu] at hsk; cases hsk

/-- Convert a fresh `mblockZero` directly into a zero-initialized `sobj` for any layout `L`
whose cells all have `zeroScalarVal?`. -/
theorem mblockZero.sobj_zero {tags : TypeEnv} {b : BlockId} {sz : Nat} {L : SLayout}
    {vals : String → Option Val} {h : PMem}
    (hs : mblockZero b sz h) (hsize : L.size ≤ sz) (hal : 16 % L.align = 0) (hok : L.OK = true)
    (hvals : ∀ o f ty v, L.cellAt o = some (f, ty) → vals f = some v → zeroScalarVal? ty = some v) :
    sobj tags .heap b L vals h := by
  obtain ⟨blk, rfl, hk, hp, hsz, hba, hzero⟩ := hs
  unfold sobj
  have hbaL : blk.baseAddr.toNat % L.align = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hal) (Nat.dvd_of_mod_eq_zero hba))
  refine ⟨blk, rfl, hp, hk, ⟨by omega, hbaL, hok, ?_⟩⟩
  intro o f ty v hc hv m hm
  have hok' := (Bool.and_eq_true _ _).mp hok
  obtain ⟨sk, hsk, _, hoal, hal_sk, hfit⟩ := cellsOK_cell hok'.2 hc
  have hdv_base : sk.bytes ∣ blk.baseAddr.toNat :=
    Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hal_sk) (Nat.dvd_of_mod_eq_zero hbaL)
  have hdv_o : sk.bytes ∣ o := Nat.dvd_of_mod_eq_zero hoal
  have hsum_al : (blk.baseAddr.toNat + o) % sk.bytes = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_add hdv_base hdv_o)
  exact readVal_all_zero hm hzero hsk (hvals o f ty v hc hv) (by omega) hsum_al

/-- Exact owned writable block atom (used for `realloc`, raw `memcpy`, and `fread`). -/
def rawBlk (kd : AllocKind) (b : BlockId) (blk : Block) : HProp := fun h =>
  h = PMem.single b blk ∧ blk.kind = kd ∧ blk.perm = .rw

theorem rawBlk_nonGlobal {kd : AllocKind} {b : BlockId} {blk : Block} (hk : kd ≠ .global) :
    NonGlobalAtom (rawBlk kd b blk) := by
  intro h hs b' blk' hb
  obtain ⟨rfl, hkd, _⟩ := hs
  by_cases hEq : b' = b
  · subst hEq; rw [PMem.single_self] at hb; cases hb; exact hkd ▸ hk
  · simp [PMem.single, hEq] at hb

theorem rawBlk.heapBlock {b : BlockId} {blk : Block} {h : PMem} (hs : rawBlk .heap b blk h) :
    heapBlock b blk.size h := ⟨blk, hs.1, hs.2.1, hs.2.2, rfl⟩

theorem mblock.toRawBlk {b : BlockId} {sz : Nat} {h : PMem} (hs : mblock b sz h) :
    ∃ blk, rawBlk .heap b blk h ∧ blk.size = sz ∧ blk.baseAddr.toNat % 16 = 0 := by
  unfold mblock at hs
  obtain ⟨blk, rfl, hk, hp, hsz, hba⟩ := hs
  exact ⟨blk, ⟨rfl, hk, hp⟩, hsz, hba⟩

theorem sobj.toRawBlk {tags : TypeEnv} {kd : AllocKind} {b : BlockId} {L : SLayout}
    {vals : String → Option Val} {h : PMem} (hs : sobj tags kd b L vals h) :
    ∃ blk, rawBlk kd b blk h ∧ ObjBlk tags b L vals blk := by
  unfold sobj at hs
  obtain ⟨blk, rfl, hp, hk, hin⟩ := hs
  exact ⟨blk, ⟨rfl, hk, hp⟩, hin⟩

/-- Owned stream token for `FILE *`: holds the exact block `b` satisfying `isOpen`. -/
def streamTok (isOpen : Stdio.OpenStream) (kd : AllocKind) (b : BlockId) : HProp := fun h =>
  ∃ blk, h = PMem.single b blk ∧ blk.kind = kd ∧ isOpen (memOfBlock b blk) b

theorem streamTok_nonGlobal {isOpen : Stdio.OpenStream} {kd : AllocKind} {b : BlockId}
    (hk : kd ≠ .global) : NonGlobalAtom (streamTok isOpen kd b) := by
  intro h hs b' blk hb
  obtain ⟨blk0, rfl, hkd, _⟩ := hs
  by_cases hEq : b' = b
  · subst hEq; rw [PMem.single_self] at hb; cases hb; exact hkd ▸ hk
  · simp [PMem.single, hEq] at hb

/-- Read-only open stream handle in the caller's frame `F`. -/
def FStream (isOpen : Stdio.OpenStream) (F : PMem) (b : BlockId) : Prop :=
  ∃ blk, F b = some blk ∧ isOpen (memOfBlock b blk) b

theorem FStream.mono {isOpen : Stdio.OpenStream} {F F' : PMem} {b : BlockId}
    (hs : FStream isOpen F b) (hsub : PMem.Sub F F') : FStream isOpen F' b := by
  obtain ⟨blk, hF, hop⟩ := hs
  exact ⟨blk, hsub b blk hF, hop⟩

theorem streamTok_fStream {isOpen : Stdio.OpenStream} {atoms : List HProp} {i : Nat}
    {kd : AllocKind} {b : BlockId} {h F' : PMem}
    (hl : sepList atoms h) (hi : nth? atoms i = some (streamTok isOpen kd b))
    (hsub : ∀ b' blk, h b' = some blk → F' b' = some blk) :
    FStream isOpen F' b := by
  obtain ⟨h1, h2, _, rfl, ⟨blk, rfl, _, hop⟩, _⟩ := (sepList_nth hi).mp hl
  exact ⟨blk, hsub b blk (PMem.union_some.mpr (.inl (PMem.single_self b blk))), hop⟩

/-- Any `FStream` lifts to `isOpen m b` via `Stdio.TokenFrame`. -/
theorem isOpen_of_fStream {isOpen : Stdio.OpenStream} {m : Mem} {h F : PMem} {b : BlockId}
    (htf : Stdio.TokenFrame isOpen) (hH : Holds m h F) (hfs : FStream isOpen F b) :
    isOpen m b := by
  obtain ⟨blk, hF, hop⟩ := hfs
  have hm : m.blocks b = some blk := hH.2 b blk (.inr hF)
  exact (htf (by rw [memOfBlock_blocks, hm])).mp hop

/-- Writing `errno` preserves `Holds m h F` whenever `eBlk` is `.global` in `m` and neither
`h` nor `F` contains a `.global` block at `eBlk`. -/
theorem holds_after_writeErrno_nonglob {m m' : Mem} {h F : PMem} {eBlk : BlockId}
    {os : OSState} {e : Int32}
    (hos : os.errnoBlk = eBlk) (hgl : IsGlobalAt eBlk m)
    (hh : ∀ blk, h eBlk = some blk → blk.kind ≠ .global)
    (hF : NoGlobalAt (some eBlk) F)
    (hH : Holds m h F) (hwr : Libc.writeErrno m os e = some m') :
    Holds m' h F := by
  obtain ⟨eblk, hm_e, hk_e⟩ := hgl
  have hhe : h eBlk = none := by
    cases h1 : h eBlk with
    | none => rfl
    | some blk =>
      have hEq := hH.2 eBlk blk (.inl h1)
      rw [hm_e] at hEq; cases hEq; exact absurd hk_e (hh eblk h1)
  have hFe : F eBlk = none := by
    cases h1 : F eBlk with
    | none => rfl
    | some blk =>
      have hEq := hH.2 eBlk blk (.inr h1)
      rw [hm_e] at hEq; cases hEq; exact absurd hk_e (hF eblk h1)
  unfold Libc.writeErrno at hwr
  rw [hos] at hwr
  refine ⟨hH.1, ?_⟩
  intro x bx hmem
  have hne : x ≠ eBlk := by
    intro hEq; subst hEq
    rcases hmem with hl | hr
    · rw [hhe] at hl; cases hl
    · rw [hFe] at hr; cases hr
  exact (writeBytes_blocks_ne hwr hne).trans (hH.2 x bx hmem)

private theorem holds_after_writeBytes_single' {m m' : Mem} {b : BlockId} {blk blk' : Block}
    {off : Int64} {bytes : List MemByte} {F : PMem}
    (hH : Holds m (PMem.single b blk) F)
    (hwr : m.writeBytes b off bytes = some m')
    (hb' : m'.blocks b = some blk') :
    Holds m' (PMem.single b blk') F := by
  refine ⟨?_, ?_⟩
  · intro x
    rcases hH.1 x with hl | hr
    · by_cases hx : x = b
      · subst hx; simp [PMem.single] at hl
      · exact .inl (by simp [PMem.single, hx])
    · exact .inr hr
  · intro x bx hmem
    rcases hmem with hl | hr
    · simp only [PMem.single] at hl
      split at hl
      · rename_i hEq; cases hl; subst hEq; exact hb'
      · cases hl
    · have hne : x ≠ b := by
        intro hEq; subst hEq
        rcases hH.1 x with h1 | h2
        · simp [PMem.single] at h1
        · rw [h2] at hr; cases hr
      exact (writeBytes_blocks_ne hwr hne).trans (hH.2 x bx (.inr hr))

private theorem free_blocks_ne' {m m' : Mem} {b x : BlockId}
    (hfree : m.free b = some m') (hne : x ≠ b) : m'.blocks x = m.blocks x := by
  unfold Mem.free at hfree
  cases hb : m.blocks b with
  | none => rw [hb] at hfree; cases hfree
  | some blk =>
    rw [hb] at hfree
    by_cases hk : blk.kind = .heap
    · simp only [hk, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hfree
      rw [← hfree]; simp [hne]
    · have hkf : (blk.kind == .heap) = false := beq_false_of_ne hk
      simp [hkf] at hfree

private theorem holds_after_free_single {m m' : Mem} {b : BlockId} {blk : Block} {F : PMem}
    (hH : Holds m (PMem.single b blk) F)
    (hfree : m.free b = some m') :
    Holds m' PMem.empty F := by
  refine ⟨fun _ => .inl rfl, ?_⟩
  intro x bx hmem
  rcases hmem with hl | hr
  · cases hl
  · have hne : x ≠ b := by
      intro hEq; subst hEq
      rcases hH.1 x with h1 | h2
      · simp [PMem.single] at h1
      · rw [h2] at hr; cases hr
    exact (free_blocks_ne' hfree hne).trans (hH.2 x bx (.inr hr))

private theorem writeBytes_exists_of_bounds {m : Mem} {b : BlockId} {blk : Block}
    {off : Int64} {bytes : List MemByte}
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw)
    (hin : Mem.inBounds blk off bytes.length = true) :
    ∃ m', m.writeBytes b off bytes = some m' := by
  unfold Mem.writeBytes
  split
  · next h => rw [h] at hb; cases hb
  · next blk' h =>
    rw [hb] at h; cases h
    simp [hp, hin]

/-- Owned stack `struct stat` buffer (144 bytes, 8-byte aligned). When `sec? = some sec`,
offset 88 holds `st_mtim.tv_sec = sec`. -/
def statBufL (b : BlockId) (sec? : Option (BitVec 64)) : HProp := fun h =>
  ∃ blk, h = PMem.single b blk ∧ blk.kind = .stack ∧ blk.perm = .rw ∧
    blk.size = 144 ∧ blk.align = 8 ∧
    ∀ sec, sec? = some sec →
      ∀ (tags : TypeEnv) (m : Mem), m.blocks b = some blk →
        readVal tags m b (Int64.ofInt 88) tvSecTy = some (.int .i64 sec)

theorem statBufL_nonGlobal {b : BlockId} {sec? : Option (BitVec 64)} :
    NonGlobalAtom (statBufL b sec?) := by
  intro h hs b' blk hb
  obtain ⟨blk0, rfl, hk, _⟩ := hs
  by_cases hEq : b' = b
  · subst hEq; rw [PMem.single_self] at hb; cases hb; rw [hk]; decide
  · simp [PMem.single, hEq] at hb

private theorem allConcreteBytes_of_bytes' (xs : List MemByte)
    (h : ∀ mb ∈ xs, ∃ u : UInt8, mb = .byte u) :
    ∃ bs : List UInt8, Libc.allConcreteBytes xs = some bs ∧
      bs.length = xs.length ∧ bs.map MemByte.byte = xs := by
  induction xs with
  | nil => exact ⟨[], rfl, rfl, rfl⟩
  | cons hd tl ih =>
    obtain ⟨u, rfl⟩ := h hd (.head _)
    obtain ⟨bs, hbs, hlen, hmap⟩ := ih (fun mb hm => h mb (.tail _ hm))
    exact ⟨u :: bs, by simp [Libc.allConcreteBytes, hbs], by simp [hlen], by simp [hmap]⟩

private theorem cStringBytes_of_fstr {m : Mem} {h F : PMem} {b : BlockId} {o : Int} {n : Nat}
    (hH : Holds m h F) (hf : FStr F b o n) :
    ∃ (bytes : List UInt8), bytes.length = n ∧
      Strings.CStringBytes m b (Int64.ofInt o) = some bytes ∧
      C99.Spec.CString m (.ptr b (Int64.ofInt o)) := by
  obtain ⟨h0, blk, hF, hsb⟩ := hf
  have hb : m.blocks b = some blk := hH.2 b blk (.inr hF)
  have hlen := strlenAt_of_block hb h0 hsb
  have hto : (Int64.ofInt o).toInt = o :=
    ofInt_off_toInt (n := blk.size) h0 (by have := hsb.1; omega) blk.sizeLt
  have hin : Mem.inBounds blk (Int64.ofInt o) (n + 1) = true := by
    rw [inBounds_iff]; refine ⟨by rw [hto]; exact h0, ?_⟩
    rw [hto]; have := hsb.1; omega
  have hrb := readBytes_of_bounds hb hin
  let raw := (List.range (n + 1)).map (fun i => blk.bytes ((Int64.ofInt o).toInt.toNat + i))
  have hall : ∀ mb ∈ raw, ∃ u : UInt8, mb = .byte u := by
    intro mb hm
    simp only [raw, List.mem_map, List.mem_range] at hm
    obtain ⟨i, hi, rfl⟩ := hm
    rw [hto]
    obtain ⟨u, hu, _⟩ := hsb.byte_at (q := o.toNat + i) (by omega) (by omega)
    exact ⟨u, hu⟩
  obtain ⟨bs0, hbs0, hbs0Len, hbs0Map⟩ := allConcreteBytes_of_bytes' raw hall
  have hlenEq : bs0.length = n + 1 := by simpa [raw] using hbs0Len
  have hget : ∀ i (hi : i < n + 1), blk.bytes (o.toNat + i) = .byte bs0[i] := by
    intro i hi
    have hidx : (bs0.map MemByte.byte)[i]'(by simp [hlenEq, hi]) = raw[i]'(by simp [raw, hi]) := by
      simp [hbs0Map]
    simp only [List.getElem_map, raw, List.getElem_range, hto] at hidx
    exact hidx.symm
  have hlast : bs0.getLast? = some 0 := by
    rw [List.getLast?_eq_getElem?]
    have hlt : bs0.length - 1 < bs0.length := by omega
    rw [List.getElem?_eq_getElem hlt]
    have hlastIdx : bs0.length - 1 = n := by omega
    have hbyte := hget n (Nat.lt_succ_self n)
    rw [hsb.2.2] at hbyte
    have h0eq : bs0[bs0.length - 1]'hlt = 0 := by
      have : bs0[n]'(by omega) = 0 := (MemByte.byte.inj hbyte).symm
      simpa [hlastIdx] using this
    exact congrArg some h0eq
  refine ⟨bs0.take n, by simp [List.length_take, hlenEq], ?_, ⟨b, Int64.ofInt o, n, rfl, hlen⟩⟩
  unfold Strings.CStringBytes
  have hrb' : m.readBytes b (Int64.ofInt o) (n + 1) = some raw := hrb
  simp only [hlen, hrb', hbs0, hlenEq, hlast, guard_true, bind, Option.bind, pure, Pure.pure]

/-! ## 2. `calloc` (`callocZeroSpec`) -/

def callocZeroSpec (eBlk? : Option BlockId) : FnSpec where
  paramTys := [sizeT, sizeT]
  retTy := .ptr .void
  pre := fun _ args h =>
    (∃ a b : BitVec 64, args = [.int .u64 a, .int .u64 b] ∧ 0 < a.toNat ∧ 0 < b.toNat) ∧
    h = PMem.empty
  ro := fun _ _ F => NoGlobalAt eBlk? F
  post := fun _ args rv h =>
    (rv = .null ∧ h = PMem.empty) ∨
    ∃ bid a b, args = [.int .u64 a, .int .u64 b] ∧ rv = .ptr bid 0 ∧
      mblockZero bid (a.toNat * b.toNat) h

private theorem extOk_calloc_zero_inv {a b : BitVec 64} {fn : String} {args : List Val}
    {mA mB : Mem} {osA osB : OSState} {retA : Val}
    (ha : 0 < a.toNat) (hb : 0 < b.toNat)
    (hext : Libc.ExtOk fn args mA osA retA mB osB) (hfn : fn = "calloc")
    (hargs : args = [.int .u64 a, .int .u64 b]) :
    osB = osA ∧
      ((retA = .null ∧ mB = mA) ∨
       (retA = .ptr mA.nextBlock 0 ∧ mA.blocks mA.nextBlock = none ∧
         ∃ blk, mB.blocks mA.nextBlock = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw ∧
           blk.size = a.toNat * b.toNat ∧ blk.baseAddr.toNat % 16 = 0 ∧
           (∀ i, blk.bytes i = .byte 0) ∧
           ∀ x, x ≠ mA.nextBlock → mB.blocks x = mA.blocks x)) := by
  cases hext
  case calloc_null => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  case calloc_ok k n hsz base hba bid halloc =>
    injection hargs with h1 hrest
    injection h1 with _ hk
    injection hrest with h2
    injection h2 with _ hn
    have hka : k % 2 ^ 64 = a.toNat := by
      simpa [BitVec.toNat_ofNat] using congrArg BitVec.toNat hk
    have hnb : n % 2 ^ 64 = b.toNat := by
      simpa [BitVec.toNat_ofNat] using congrArg BitVec.toNat hn
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp at hka; omega
      · exact hpos
    have hn_pos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp at hnb; omega
      · exact hpos
    have hlt63 : k * n < 2 ^ 63 := by simpa [ptrDiffLimit_val] using hsz
    have hk_lt : k < 2 ^ 64 := by
      have : k ≤ k * n := Nat.le_mul_of_pos_right k hn_pos
      omega
    have hn_lt : n < 2 ^ 64 := by
      have : n ≤ k * n := Nat.le_mul_of_pos_left n hk_pos
      omega
    have hkeq : k = a.toNat := by rw [← hka, Nat.mod_eq_of_lt hk_lt]
    have hneq : n = b.toNat := by rw [← hnb, Nat.mod_eq_of_lt hn_lt]
    subst hkeq hneq
    have hbid : bid = mA.nextBlock := (congrArg Prod.fst halloc).symm
    have hmB : mB = (mA.alloc (a.toNat * b.toNat) 16 .rw .heap base (fun _ => .byte 0)
        hsz (by decide) hba).2 := (congrArg Prod.snd halloc).symm
    subst hbid hmB
    exact ⟨rfl, .inr ⟨rfl, mA.fresh _ (Nat.le_refl _), _,
      alloc_blocks_eq _ _ _ _ _ _ _ _ _ _, rfl, rfl, rfl, hba, fun _ => rfl,
      fun x hne => alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne⟩⟩
  case lseek_ok =>
    subst hfn; exact absurd (by assumption : "calloc" = "lseek" ∨ "calloc" = "lseek64") (by decide)
  case printf_zero =>
    subst hfn; exact absurd (by assumption : "calloc" = "snprintf" ∨ "calloc" = "vsnprintf") (by decide)
  case printf_ok =>
    subst hfn; exact absurd (by assumption : "calloc" = "snprintf" ∨ "calloc" = "vsnprintf") (by decide)
  all_goals exact absurd hfn (by decide)

theorem calloc_zero_errno_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    {eBlk : BlockId} (hnfn : prog.fns "calloc" = none)
    (hok : ∀ args m os ret m' os', ext "calloc" args m os (.ok ret m' os') →
      os.errnoBlk = eBlk ∧ IsGlobalAt eBlk m ∧ CallocOk args m os ret m' os')
    (hub : ∀ args m os, ext "calloc" args m os .ub →
      ¬ ∃ ret m' os', CallocOk args m os ret m' os') (n : Nat) :
    FnValid prog cfg ext G n "calloc" (callocZeroSpec (some eBlk)) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨⟨a, b, rfl, ha, hb⟩, rfl⟩ := hpre
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact hub _ m os hbad ⟨.null, m, os, rfl, .inl ⟨rfl, .inl rfl⟩⟩
  · intro ret m' os' hext
    obtain ⟨hos, hgl, rfl, hcase⟩ := hok _ _ _ _ _ _ hext
    rcases hcase with ⟨rfl, herr⟩ | ⟨bid, off, rfl, hlib⟩
    · rcases herr with rfl | ⟨hwr, _⟩
      · exact hk _ _ _ PMem.empty (.inl ⟨rfl, rfl⟩) hH
      · have hH' := holds_after_writeErrno_nonglob hos hgl (fun _ h0 => by cases h0) hro hH hwr
        exact hk _ _ _ PMem.empty (.inl ⟨rfl, rfl⟩) hH'
    · obtain ⟨_, hcase2⟩ := extOk_calloc_zero_inv ha hb hlib rfl rfl
      rcases hcase2 with ⟨hnull, _⟩ | ⟨hptr, hfresh, blk, hblk, hkind, hperm, hsize, hba, hzero, hother⟩
      · cases hnull
      · cases hptr
        obtain ⟨hH', _⟩ := hH.add_fresh hfresh hother hblk
        rw [PMem.union_empty_right] at hH'
        exact hk _ _ _ _ (.inr ⟨_, a, b, rfl, rfl, blk, rfl, hkind, hperm, hsize, hba, hzero⟩) hH'

/-! ## 3. Aligned `malloc` (`mallocASpecOpt`) -/

def mallocASpecOpt (eBlk? : Option BlockId) : FnSpec where
  paramTys := [sizeT]
  retTy := .ptr .void
  pre := mallocASpec.pre
  ro := fun _ _ F => NoGlobalAt eBlk? F
  post := mallocASpec.post

private theorem extOk_mallocA_inv {n : BitVec 64} {fn : String} {args : List Val}
    {mA mB : Mem} {osA osB : OSState} {retA : Val}
    (hext : Libc.ExtOk fn args mA osA retA mB osB) (hfn : fn = "malloc")
    (hargs : args = [.int .u64 n]) :
    osB = osA ∧
      ((retA = .null ∧ mB = mA) ∨
       (retA = .ptr mA.nextBlock 0 ∧ mA.blocks mA.nextBlock = none ∧
         ∃ blk, mB.blocks mA.nextBlock = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw ∧
           blk.size = n.toNat ∧ blk.baseAddr.toNat % 16 = 0 ∧
           ∀ x, x ≠ mA.nextBlock → mB.blocks x = mA.blocks x)) := by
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
      alloc_blocks_eq _ _ _ _ _ _ _ _ _ _, rfl, rfl, rfl, hba,
      fun x hne => alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne⟩⟩
  case lseek_ok =>
    subst hfn; exact absurd (by assumption : "malloc" = "lseek" ∨ "malloc" = "lseek64") (by decide)
  case printf_zero =>
    subst hfn; exact absurd (by assumption : "malloc" = "snprintf" ∨ "malloc" = "vsnprintf") (by decide)
  case printf_ok =>
    subst hfn; exact absurd (by assumption : "malloc" = "snprintf" ∨ "malloc" = "vsnprintf") (by decide)
  all_goals exact absurd hfn (by decide)

theorem mallocA_opt_errno_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    {eBlk : BlockId} (hnfn : prog.fns "malloc" = none)
    (hok : ∀ args m os ret m' os', ext "malloc" args m os (.ok ret m' os') →
      os.errnoBlk = eBlk ∧ IsGlobalAt eBlk m ∧ MallocOk args m os ret m' os')
    (hub : ∀ args m os, ext "malloc" args m os .ub →
      ¬ ∃ ret m' os', MallocOk args m os ret m' os') (n : Nat) :
    FnValid prog cfg ext G n "malloc" (mallocASpecOpt (some eBlk)) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨⟨bv, rfl⟩, rfl⟩ := hpre
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact hub _ m os hbad ⟨.null, m, os, rfl, .inl ⟨rfl, .inl rfl⟩⟩
  · intro ret m' os' hext
    obtain ⟨hos, hgl, rfl, hcase⟩ := hok _ _ _ _ _ _ hext
    rcases hcase with ⟨rfl, herr⟩ | ⟨b, off, rfl, hlib⟩
    · rcases herr with rfl | ⟨hwr, _⟩
      · exact hk _ _ _ PMem.empty (.inl ⟨rfl, rfl⟩) hH
      · have hH' := holds_after_writeErrno_nonglob hos hgl (fun _ h0 => by cases h0) hro hH hwr
        exact hk _ _ _ PMem.empty (.inl ⟨rfl, rfl⟩) hH'
    · obtain ⟨_, hcase2⟩ := extOk_mallocA_inv (n := bv) hlib rfl rfl
      rcases hcase2 with ⟨hnull, _⟩ | ⟨hptr, hfresh, blk, hblk, hkind, hperm, hsize, hba, hother⟩
      · cases hnull
      · cases hptr
        obtain ⟨hH', _⟩ := hH.add_fresh hfresh hother hblk
        rw [PMem.union_empty_right] at hH'
        have hmb : mblock m.nextBlock bv.toNat (PMem.single m.nextBlock blk) := by
          unfold mblock; exact ⟨blk, rfl, hkind, hperm, hsize, hba⟩
        exact hk _ _ _ _ (.inr ⟨_, bv, rfl, rfl, hmb⟩) hH'

/-! ## 4. `realloc` (`reallocRawSpec`) -/

structure ReallocG where
  b : BlockId
  blk : Block
  n : BitVec 64

def reallocRawSpec (eBlk? : Option BlockId) : FnSpec where
  paramTys := [.ptr .void, sizeT]
  retTy := .ptr .void
  ghost := ReallocG
  pre := fun g args h =>
    args = [.ptr g.b 0, .int .u64 g.n] ∧ sepList [rawBlk .heap g.b g.blk] h
  ro := fun _ _ F => NoGlobalAt eBlk? F
  post := fun g _ rv h =>
    (g.n.toNat = 0 ∧ rv = .null ∧ sepList [] h) ∨
    (0 < g.n.toNat ∧ rv = .null ∧ sepList [rawBlk .heap g.b g.blk] h) ∨
    (0 < g.n.toNat ∧ ∃ b' blk', rv = .ptr b' 0 ∧
      blk'.size = g.n.toNat ∧ blk'.baseAddr.toNat % 16 = 0 ∧
      (∀ i, i < min g.blk.size g.n.toNat → blk'.bytes i = g.blk.bytes i) ∧
      sepList [rawBlk .heap b' blk'] h)

theorem realloc_raw_errno_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    {eBlk : BlockId} (hnfn : prog.fns "realloc" = none)
    (hok : ∀ args m os ret m' os', ext "realloc" args m os (.ok ret m' os') →
      os.errnoBlk = eBlk ∧ IsGlobalAt eBlk m ∧ ReallocCallOk args m os ret m' os')
    (hub : ∀ args m os, ext "realloc" args m os .ub →
      ¬ ∃ ret m' os', ReallocCallOk args m os ret m' os') (n : Nat) :
    FnValid prog cfg ext G n "realloc" (reallocRawSpec (some eBlk)) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨rfl, hl⟩ := hpre
  have hraw : rawBlk .heap g.b g.blk h := by simpa [sepList, sep_emp_right] using hl
  obtain ⟨rfl, hkind, hperm⟩ := hraw
  have hmb : m.blocks g.b = some g.blk := hH.2 g.b g.blk (.inl (PMem.single_self g.b g.blk))
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    by_cases h0 : g.n.toNat = 0
    · have hneq : g.n = 0 := BitVec.eq_of_toNat_eq h0
      have hfree : ∃ m1, m.free g.b = some m1 := by
        unfold Mem.free; simp [hmb, hkind]
      obtain ⟨m1, hm1⟩ := hfree
      exact hub _ m os hbad ⟨.null, m1, os, rfl, .inl ⟨.inl (by
        rw [hneq]; exact .zeroSize g.b g.blk m m1 hmb hkind hm1), rfl⟩⟩
    · exact hub _ m os hbad ⟨.null, m, os, rfl,
        .inl ⟨.inl (.failure g.b g.n (by omega) g.blk m hmb hkind), rfl⟩⟩
  · intro ret m' os' hext
    obtain ⟨hos, hgl, rfl, hcase⟩ := hok _ _ _ _ _ _ hext
    rcases hcase with ⟨hwith, rfl⟩ | ⟨b', off', rfl, hokR⟩
    · rcases hwith with hokR | ⟨hall, mBase, hokR, hwr, _⟩
      · generalize ha : [Val.ptr g.b 0, Val.int .u64 g.n] = args' at hokR
        generalize hr : Val.null = rv' at hokR
        cases hokR with
        | nullFailure => cases ha
        | nullSuccess => cases ha
        | resize => cases hr
        | failure b0 n0 hpos _ _ _ _ =>
          injection ha with h1 h2; injection h1 with hb; injection h2 with h3
          injection h3 with _ hn; subst b0 n0
          exact hk _ _ _ (PMem.single g.b g.blk)
            (.inr (.inl ⟨hpos, rfl, by simp only [sepList, sep_emp_right]; exact ⟨rfl, hkind, hperm⟩⟩)) hH
        | zeroSize b0 _ _ _ _ _ hfree =>
          injection ha with h1 h2; injection h1 with hb; injection h2 with h3
          injection h3 with _ hn; subst b0
          have hn0 : g.n.toNat = 0 := by rw [hn]; rfl
          have hH' := holds_after_free_single hH hfree
          exact hk _ _ _ PMem.empty (.inl ⟨hn0, rfl, rfl⟩) hH'
      · generalize ha : [Val.ptr g.b 0, Val.int .u64 g.n] = args' at hokR
        generalize hr : Val.null = rv' at hokR
        cases hokR with
        | nullFailure => cases ha
        | nullSuccess => cases ha
        | resize => cases hr
        | failure b0 n0 hpos _ _ _ _ =>
          injection ha with h1 h2; injection h1 with hb; injection h2 with h3
          injection h3 with _ hn; subst b0 n0
          have hhng : ∀ bx, PMem.single g.b g.blk eBlk = some bx → bx.kind ≠ .global := by
            intro bx h1; simp only [PMem.single] at h1
            split at h1
            · cases h1; rw [hkind]; decide
            · cases h1
          have hH' := holds_after_writeErrno_nonglob hos hgl hhng hro hH hwr
          exact hk _ _ _ (PMem.single g.b g.blk)
            (.inr (.inl ⟨hpos, rfl, by simp only [sepList, sep_emp_right]; exact ⟨rfl, hkind, hperm⟩⟩)) hH'
        | zeroSize b0 _ _ _ _ _ _ =>
          injection ha with h1 h2; injection h2 with h3; injection h3 with _ hn
          rcases hall with ⟨_, h0⟩ | ⟨_, _, hpos, h0⟩
          · cases h0
          · injection h0 with _ h4; injection h4 with h5; injection h5 with _ h6
            rw [hn] at h6
            have h0lt : 0 < (0 : BitVec 64).toNat := h6 ▸ hpos
            simp at h0lt
    · generalize ha : [Val.ptr g.b 0, Val.int .u64 g.n] = args' at hokR
      generalize hr : Val.ptr b' off' = rv' at hokR
      cases hokR with
      | nullFailure => cases hr
      | failure => cases hr
      | zeroSize => cases hr
      | nullSuccess => cases ha
      | resize b0 n0 hpos old hsize base hba _ mfree _ newBlock hmb0 _ hfree halloc =>
        injection ha with h1 h2; injection h1 with hb; injection h2 with h3
        injection h3 with _ hn; injection hr with hnb hoff
        subst b0 n0 newBlock off'
        rw [hmb] at hmb0; cases hmb0
        have hH1 := holds_after_free_single hH hfree
        have hbid : b' = mfree.nextBlock := (congrArg Prod.fst halloc).symm
        have hm' : m' = (mfree.alloc g.n.toNat 16 .rw .heap base
            (fun i => if i < min g.blk.size g.n.toNat then g.blk.bytes i else .undef)
            hsize (by decide) hba).2 := (congrArg Prod.snd halloc).symm
        subst hbid hm'
        let newBlk : Block :=
          { size := g.n.toNat, align := 16, perm := .rw, kind := .heap, baseAddr := base,
            bytes := fun i => if i < min g.blk.size g.n.toNat then g.blk.bytes i else .undef,
            sizeLt := hsize, alignPos := by decide, baseAligned := hba }
        have hblk' : (mfree.alloc g.n.toNat 16 .rw .heap base
            (fun i => if i < min g.blk.size g.n.toNat then g.blk.bytes i else .undef)
            hsize (by decide) hba).2.blocks mfree.nextBlock = some newBlk :=
          alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
        obtain ⟨hH2, _⟩ := hH1.add_fresh (mfree.fresh _ (Nat.le_refl _))
          (fun x hne => alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne) hblk'
        rw [PMem.union_empty_right] at hH2
        refine hk _ _ _ (PMem.single mfree.nextBlock newBlk)
          (.inr (.inr ⟨hpos, mfree.nextBlock, newBlk, rfl, rfl, hba, ?_, ?_⟩)) hH2
        · intro i hi; simp [newBlk, hi]
        · simp only [sepList, sep_emp_right]; exact ⟨rfl, rfl, rfl⟩

/-! ## 5. Raw `memcpy` (`memcpyRawSpec`) -/

structure MemcpyRawG where
  bd : BlockId
  kd : AllocKind
  bdst : Block
  od : Int
  bs : BlockId
  bsrc : Block
  os : Int
  n : BitVec 64

/-- Raw-byte `memcpy` copying arbitrary `MemByte`s (including `.undef` padding or pointer
fragments) from a frame block `bs` into an owned writable block `bd`. -/
def memcpyRawSpec : FnSpec where
  paramTys := [.ptr .void, .ptr (.const_ .void), sizeT]
  retTy := .ptr .void
  ghost := MemcpyRawG
  pre := fun g args h =>
    args = [.ptr g.bd (Int64.ofInt g.od), .ptr g.bs (Int64.ofInt g.os), .int .u64 g.n] ∧
    0 ≤ g.od ∧ g.od + g.n.toNat ≤ g.bdst.size ∧
    0 ≤ g.os ∧ g.os + g.n.toNat ≤ g.bsrc.size ∧
    sepList [rawBlk g.kd g.bd g.bdst] h
  ro := fun g _ F => F g.bs = some g.bsrc
  post := fun g _ rv h =>
    rv = .ptr g.bd (Int64.ofInt g.od) ∧
    ∃ bdst' : Block,
      bdst'.size = g.bdst.size ∧ bdst'.align = g.bdst.align ∧
      bdst'.baseAddr = g.bdst.baseAddr ∧
      (∀ i, i < g.n.toNat → bdst'.bytes (g.od.toNat + i) = g.bsrc.bytes (g.os.toNat + i)) ∧
      (∀ i, (i < g.od.toNat ∨ g.od.toNat + g.n.toNat ≤ i) → bdst'.bytes i = g.bdst.bytes i) ∧
      sepList [rawBlk g.kd g.bd bdst'] h

private theorem extOk_memcpy_inv_raw {bd bs : BlockId} {od os_ : Int64} {n : BitVec 64}
    {fn : String} {args : List Val} {mA mB : Mem} {osA osB : OSState} {retA : Val}
    (hext : Libc.ExtOk fn args mA osA retA mB osB) (hfn : fn = "memcpy")
    (hargs : args = [.ptr bd od, .ptr bs os_, .int .u64 n]) :
    retA = .ptr bd od ∧ osB = osA ∧
      ∃ bytes, mA.readBytes bs os_ n.toNat = some bytes ∧ mA.writeBytes bd od bytes = some mB := by
  cases hext
  case memcpy_ok bd' bs' od' os' k bytes _ hrd hwr =>
    injection hargs with h1 hrest; injection h1 with hbd hod; subst bd' od'
    injection hrest with h2 hrest2; injection h2 with hbs hos; subst bs' os'
    injection hrest2 with h3; injection h3 with _ hbv
    have hkn : k = n.toNat := by
      have hkLt : k < 2 ^ 64 := by
        unfold Mem.readBytes at hrd
        cases hm : mA.blocks bs with
        | none => rw [hm] at hrd; cases hrd
        | some blk =>
          rw [hm] at hrd; simp only [bind, Option.bind] at hrd
          cases hin : Mem.inBounds blk os_ k with
          | false => rw [hin] at hrd; simp [guard] at hrd
          | true =>
            have hle := (inBounds_iff.mp hin).2
            have hlt := blk.sizeLt; rw [ptrDiffLimit_val] at hlt; omega
      have hto := congrArg BitVec.toNat hbv
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt] using hto
    subst hkn
    exact ⟨rfl, rfl, bytes, hrd, hwr⟩
  case lseek_ok =>
    subst hfn; exact absurd (by assumption : "memcpy" = "lseek" ∨ "memcpy" = "lseek64") (by decide)
  case printf_zero =>
    subst hfn; exact absurd (by assumption : "memcpy" = "snprintf" ∨ "memcpy" = "vsnprintf") (by decide)
  case printf_ok =>
    subst hfn; exact absurd (by assumption : "memcpy" = "snprintf" ∨ "memcpy" = "vsnprintf") (by decide)
  all_goals exact absurd hfn (by decide)

theorem memcpy_raw_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    (hnfn : prog.fns "memcpy" = none)
    (hok : ∀ args m os ret m' os', ext "memcpy" args m os (.ok ret m' os') →
      Libc.ExtOk "memcpy" args m os ret m' os')
    (hub : ∀ args m os, ext "memcpy" args m os .ub →
      ¬ ∃ ret m' os', Libc.ExtOk "memcpy" args m os ret m' os') (n : Nat) :
    FnValid prog cfg ext G n "memcpy" memcpyRawSpec := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨rfl, hod0, hodFit, hos0, hosFit, hl⟩ := hpre
  have hraw : rawBlk g.kd g.bd g.bdst h := by simpa [sepList, sep_emp_right] using hl
  obtain ⟨rfl, hkind, hperm⟩ := hraw
  have hbd : m.blocks g.bd = some g.bdst := hH.2 g.bd g.bdst (.inl (PMem.single_self g.bd g.bdst))
  have hbs : m.blocks g.bs = some g.bsrc := hH.2 g.bs g.bsrc (.inr hro)
  have hro' : F g.bs = some g.bsrc := hro
  have hne : g.bd ≠ g.bs := by
    intro hEq
    rcases hH.1 g.bd with h1 | h2
    · simp [PMem.single] at h1
    · rw [hEq] at h2; rw [h2] at hro'; cases hro'
  have htoS : (Int64.ofInt g.os).toInt = g.os :=
    ofInt_off_toInt (n := g.bsrc.size) hos0 (by omega) g.bsrc.sizeLt
  have htoD : (Int64.ofInt g.od).toInt = g.od :=
    ofInt_off_toInt (n := g.bdst.size) hod0 (by omega) g.bdst.sizeLt
  have hinS : Mem.inBounds g.bsrc (Int64.ofInt g.os) g.n.toNat = true := by
    rw [inBounds_iff]; rw [htoS]; exact ⟨hos0, by omega⟩
  have hrbS := readBytes_of_bounds hbs hinS
  let rawS := (List.range g.n.toNat).map (fun i => g.bsrc.bytes ((Int64.ofInt g.os).toInt.toNat + i))
  have hinD : Mem.inBounds g.bdst (Int64.ofInt g.od) rawS.length = true := by
    rw [inBounds_iff]; simp only [rawS, List.length_map, List.length_range, htoD]
    exact ⟨hod0, by omega⟩
  obtain ⟨m0', hwr0⟩ := writeBytes_exists_of_bounds hbd hperm hinD
  have hdis : Libc.ptrDisjointOrEq g.bd (Int64.ofInt g.od) g.bs (Int64.ofInt g.os) g.n.toNat = true := by
    simp [Libc.ptrDisjointOrEq, hne]
  have hbvN : BitVec.ofNat 64 g.n.toNat = g.n := by apply BitVec.eq_of_toNat_eq; simp
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact hub _ m os hbad ⟨_, m0', os, by
      simpa [hbvN] using Libc.ExtOk.memcpy_ok g.bd g.bs (Int64.ofInt g.od) (Int64.ofInt g.os)
        g.n.toNat rawS m m0' os hdis hrbS hwr0⟩
  · intro ret m' os' hext
    obtain ⟨rfl, rfl, bytes', hrb', hwr'⟩ := extOk_memcpy_inv_raw (hok _ _ _ _ _ _ hext) rfl rfl
    rw [hrbS] at hrb'; cases hrb'
    let bdst0 : Block := g.bdst
    let bdst' : Block := { bdst0 with bytes := (fun i =>
      if (Int64.ofInt g.od).toInt.toNat ≤ i ∧ i < (Int64.ofInt g.od).toInt.toNat + rawS.length
      then rawS[i - (Int64.ofInt g.od).toInt.toNat]?.getD .undef
      else g.bdst.bytes i) }
    have hb' : m'.blocks g.bd = some bdst' := writeBytes_blocks_eq hbd hwr'
    have hH' := holds_after_writeBytes_single' hH hwr' hb'
    refine hk _ _ _ (PMem.single g.bd bdst') ⟨rfl, bdst', rfl, rfl, rfl, ?_, ?_,
      by simp only [sepList, sep_emp_right]; exact ⟨rfl, hkind, hperm⟩⟩ hH'
    · intro i hi
      dsimp only [bdst']
      rw [htoD]
      have hcond : g.od.toNat ≤ g.od.toNat + i ∧ g.od.toNat + i < g.od.toNat + rawS.length := by
        simp only [rawS, List.length_map, List.length_range]; omega
      simp only [hcond, and_self, ↓reduceIte]
      have hlt : g.od.toNat + i - g.od.toNat < rawS.length := by
        simp only [rawS, List.length_map, List.length_range]; omega
      rw [List.getElem?_eq_getElem hlt]
      simp [rawS, htoS]
    · intro i hout
      dsimp only [bdst', bdst0]
      rw [htoD]
      have hcond : ¬ (g.od.toNat ≤ i ∧ i < g.od.toNat + rawS.length) := by
        simp only [rawS, List.length_map, List.length_range]; omega
      simp only [hcond, ↓reduceIte]

/-! ## 6. `strstr` (`strstrSpec`) and short `atoi` (`atoiShortSpec`) -/

def strstrSpec : FnSpec where
  paramTys := [strP, strP]
  retTy := .ptr (.int .i8)
  ghost := StrCmpG
  pre := fun g args h =>
    args = [.ptr g.b1 (Int64.ofInt g.o1), .ptr g.b2 (Int64.ofInt g.o2)] ∧ sepList [] h
  ro := fun g _ F => FStr F g.b1 g.o1 g.n1 ∧ FStr F g.b2 g.o2 g.n2
  post := fun g _ rv h =>
    (rv = .null ∨ ∃ j : Nat, j ≤ g.n1 ∧ rv = .ptr g.b1 (Int64.ofInt (g.o1 + j))) ∧ sepList [] h

private theorem findSubsequence_le (hay needle : List UInt8) :
    ∀ j, Strings.findSubsequence hay needle = some j → j ≤ hay.length := by
  induction hay with
  | nil =>
    intro j hj
    unfold Strings.findSubsequence at hj
    split at hj
    · cases hj; omega
    · cases hj
  | cons x xs ih =>
    intro j hj
    unfold Strings.findSubsequence at hj
    split at hj
    · cases hj; omega
    · simp only [Option.map_eq_some_iff] at hj
      obtain ⟨j', hj', rfl⟩ := hj
      have := ih j' hj'
      simp; omega

theorem strstr_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    (hnfn : prog.fns "strstr" = none)
    (hok : ∀ args m os ret m' os', ext "strstr" args m os (.ok ret m' os') →
      Strings.StringStep "strstr" args m os ret m' os')
    (hub : ∀ args m os, ext "strstr" args m os .ub →
      ¬ ∃ ret m' os', Strings.StringStep "strstr" args m os ret m' os') (n : Nat) :
    FnValid prog cfg ext G n "strstr" strstrSpec := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨rfl, hl⟩ := hpre
  obtain ⟨bs1, hlen1, hcs1, _⟩ := cStringBytes_of_fstr hH hro.1
  obtain ⟨bs2, _, hcs2, _⟩ := cStringBytes_of_fstr hH hro.2
  have hto1 : (Int64.ofInt g.o1).toInt = g.o1 := by
    obtain ⟨h0, blk, _, hsb⟩ := hro.1
    exact ofInt_off_toInt (n := blk.size) h0 (by have := hsb.1; omega) blk.sizeLt
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact hub _ m os hbad ⟨_, m, os,
      Strings.StringStep.strstr g.b1 g.b2 _ _ bs1 bs2 m os hcs1 hcs2⟩
  · intro ret m' os' hext
    have hstep := hok _ _ _ _ _ _ hext
    generalize hfn : "strstr" = fn at hstep
    cases hstep
    case strstr hay needle h1 h2 =>
      rw [hcs1] at h1; cases h1
      rw [hcs2] at h2; cases h2
      refine hk _ _ _ h ⟨?_, hl⟩ hH
      unfold Strings.strstrResult
      cases hfind : Strings.findSubsequence bs1 bs2 with
      | none => exact .inl rfl
      | some idx =>
        have hle := findSubsequence_le bs1 bs2 idx hfind
        exact .inr ⟨idx, hlen1 ▸ hle, by rw [hto1]⟩
    all_goals exact absurd hfn (by decide)

private theorem dropCWhitespace_len (bs : List UInt8) :
    (Strings.dropCWhitespace bs).length ≤ bs.length := by
  induction bs with
  | nil => simp [Strings.dropCWhitespace]
  | cons b rest ih =>
    unfold Strings.dropCWhitespace
    split <;> simp <;> omega

private theorem decimalDigits_bound (bs : List UInt8) :
    (Strings.decimalDigits bs).2 ≤ bs.length ∧
    (Strings.decimalDigits bs).1 < 10 ^ (Strings.decimalDigits bs).2 := by
  induction bs with
  | nil => simp [Strings.decimalDigits]
  | cons b rest ih =>
    unfold Strings.decimalDigits
    split
    · rename_i hdig
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdig
      rcases htail : Strings.decimalDigits rest with ⟨tv, tc⟩
      rw [htail] at ih
      simp only [List.length_cons]
      refine ⟨by omega, ?_⟩
      have h1 : (b.toNat - 48) ≤ 9 := by omega
      have h2 : (b.toNat - 48) * 10 ^ tc + tv < 10 * 10 ^ tc := by
        calc (b.toNat - 48) * 10 ^ tc + tv
            < (b.toNat - 48) * 10 ^ tc + 10 ^ tc := Nat.add_lt_add_left ih.2 _
          _ = (b.toNat - 48 + 1) * 10 ^ tc := by rw [Nat.succ_mul]
          _ ≤ 10 * 10 ^ tc := Nat.mul_le_mul_right _ (by omega)
      simpa [Nat.pow_succ, Nat.mul_comm] using h2
    · simp

private theorem parseDecimal_bound_of_short (bs : List UInt8) (hlen : bs.length ≤ 18) :
    ∀ value, Strings.parseDecimal bs = some value →
      Strings.longMin ≤ value ∧ value ≤ Strings.longMax := by
  have hmax : Strings.longMax = 9223372036854775807 := by decide
  have hmin : Strings.longMin = -9223372036854775808 := by decide
  have h18 : (10 : Nat) ^ 18 = 1000000000000000000 := by decide
  have hdw := dropCWhitespace_len bs
  unfold Strings.parseDecimal
  dsimp only [Id.run, pure, Pure.pure]
  have hlenD : ∀ l : List UInt8, l.length ≤ 18 →
      (match l with
       | 43 :: rest => (false, rest)
       | 45 :: rest => (true, rest)
       | _ => (false, l)).2.length ≤ 18 := by
    intro l hl
    cases l with
    | nil => simp
    | cons c rest =>
      by_cases h43 : c = 43
      · subst h43; simp at hl ⊢; omega
      · by_cases h45 : c = 45
        · subst h45; simp at hl ⊢; omega
        · simp [h43, h45] at hl ⊢; omega
  have hmain : ∀ (p : Bool × List UInt8), p.2.length ≤ 18 →
      ∀ value, (if ((Strings.decimalDigits p.2).2 == 0) = true then none
        else some (if p.1 = true then -((Strings.decimalDigits p.2).1 : Int)
                   else ((Strings.decimalDigits p.2).1 : Int))) = some value →
      Strings.longMin ≤ value ∧ value ≤ Strings.longMax := by
    rintro ⟨neg, digs⟩ hdl value hv
    dsimp only at hdl hv
    split at hv
    · cases hv
    · cases hv
      have hbd := decimalDigits_bound digs
      have hpow : 10 ^ (Strings.decimalDigits digs).2 ≤ 10 ^ 18 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hlt : (Strings.decimalDigits digs).1 < 1000000000000000000 :=
        h18 ▸ Nat.lt_of_lt_of_le hbd.2 hpow
      rw [hmax, hmin]
      cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  exact hmain _ (hlenD (Strings.dropCWhitespace bs) (by omega))

private theorem strtolOverflow_false_of_short (bs : List UInt8) (hlen : bs.length ≤ 18) :
    Strings.strtolOverflow bs = false := by
  unfold Strings.strtolOverflow
  cases hp : Strings.parseDecimal bs with
  | none => rfl
  | some value =>
    have ⟨hlo, hhi⟩ := parseDecimal_bound_of_short bs hlen value hp
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt]
    omega

/-- `atoi` on a string of length ≤ 18 (e.g. the 5-byte DAFSA version suffix): cannot overflow
64-bit `long`, so it never writes `errno` and is purely read-only. -/
def atoiShortSpec : FnSpec where
  paramTys := [strP]
  retTy := .int .i32
  ghost := StrG
  pre := fun g args h =>
    args = [.ptr g.b (Int64.ofInt g.o)] ∧ g.n ≤ 18 ∧ sepList [] h
  ro := fun g _ F => FStr F g.b g.o g.n
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

theorem atoi_short_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    (hnfn : prog.fns "atoi" = none)
    (hok : ∀ args m os ret m' os', ext "atoi" args m os (.ok ret m' os') →
      Strings.StringStep "atoi" args m os ret m' os')
    (hub : ∀ args m os, ext "atoi" args m os .ub →
      ¬ ∃ ret m' os', Strings.StringStep "atoi" args m os ret m' os') (n : Nat) :
    FnValid prog cfg ext G n "atoi" atoiShortSpec := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨rfl, hshort, hl⟩ := hpre
  obtain ⟨bs, hlen, hcs, _⟩ := cStringBytes_of_fstr hH hro
  have hnoOv : Strings.strtolOverflow bs = false := strtolOverflow_false_of_short bs (hlen ▸ hshort)
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact hub _ m os hbad ⟨_, m, os, Strings.StringStep.atoi g.b _ bs m os hcs hnoOv⟩
  · intro ret m' os' hext
    have hstep := hok _ _ _ _ _ _ hext
    generalize hfn : "atoi" = fn at hstep
    generalize ha : [Val.ptr g.b (Int64.ofInt g.o)] = args' at hstep
    cases hstep
    case atoi =>
      exact hk _ _ _ h ⟨⟨_, rfl⟩, hl⟩ hH
    case atoi_range b0 o0 bytes' hov hcs' _ _ =>
      injection ha with h1; injection h1 with hb ho; subst b0
      rw [← ho, hcs] at hcs'; cases hcs'
      rw [hnoOv] at hov; cases hov
    all_goals exact absurd hfn (by decide)

/-! ## 7. `fopen`, `fclose`, `feof` -/

def fopenSpec (isOpen : Stdio.OpenStream) (eBlk? : Option BlockId) : FnSpec where
  paramTys := [strP, strP]
  retTy := fileP
  ghost := StrCmpG
  pre := fun g args h =>
    args = [.ptr g.b1 (Int64.ofInt g.o1), .ptr g.b2 (Int64.ofInt g.o2)] ∧ sepList [] h
  ro := fun g _ F => FStr F g.b1 g.o1 g.n1 ∧ FStr F g.b2 g.o2 g.n2 ∧ NoGlobalAt eBlk? F
  post := fun _ _ rv h =>
    (rv = .null ∧ sepList [] h) ∨
    (∃ b, rv = .ptr b 0 ∧ sepList [streamTok isOpen .heap b] h)

theorem fopen_errno_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    {isOpen : Stdio.OpenStream} {eBlk : BlockId}
    (htf : Stdio.TokenFrame isOpen)
    (hnfn : prog.fns "fopen" = none)
    (hok : ∀ args m os ret m' os', ext "fopen" args m os (.ok ret m' os') →
      os.errnoBlk = eBlk ∧ IsGlobalAt eBlk m ∧ Stdio.Step isOpen "fopen" args m os ret m' os')
    (hub : ∀ args m os, ext "fopen" args m os .ub →
      ¬ Stdio.ValidCall isOpen "fopen" args m) (n : Nat) :
    FnValid prog cfg ext G n "fopen" (fopenSpec isOpen (some eBlk)) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨rfl, hl⟩ := hpre
  have hhe : h = PMem.empty := hl
  subst hhe
  obtain ⟨_, _, _, hcs1⟩ := cStringBytes_of_fstr hH hro.1
  obtain ⟨_, _, _, hcs2⟩ := cStringBytes_of_fstr hH hro.2.1
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact hub _ m os hbad ⟨hcs1, hcs2⟩
  · intro ret m' os' hext
    obtain ⟨hos, hgl, hstep⟩ := hok _ _ _ _ _ _ hext
    generalize hfn : "fopen" = fn at hstep
    generalize ha : [Val.ptr g.b1 (Int64.ofInt g.o1), Val.ptr g.b2 (Int64.ofInt g.o2)] = args' at hstep
    cases hstep with
    | fopen_fail _ _ _ _ _ _ _ herr =>
      rcases herr with rfl | ⟨e, _, _, hwr⟩
      · exact hk _ _ _ PMem.empty (.inl ⟨rfl, rfl⟩) hH
      · have hH' := holds_after_writeErrno_nonglob hos hgl (fun _ h0 => by cases h0) hro.2.2 hH hwr
        exact hk _ _ _ PMem.empty (.inl ⟨rfl, rfl⟩) hH'
    | fopen_ok _ _ _ _ _ _ _ b halloc hh =>
      have hbid : b = m.nextBlock := (congrArg Prod.fst halloc).symm
      have hm' : m' = (m.alloc 1 1 .rw .heap 0 (fun _ => .undef) (by decide) (by decide) (by decide)).2 :=
        (congrArg Prod.snd halloc).symm
      subst hbid hm'
      have hblk := alloc_blocks_eq m 1 1 .rw .heap 0 (fun _ => .undef) (by decide) (by decide) (by decide)
      obtain ⟨hH', _⟩ := hH.add_fresh (m.fresh _ (Nat.le_refl _))
        (fun x hne => alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne) hblk
      rw [PMem.union_empty_right] at hH'
      have hop : isOpen (memOfBlock m.nextBlock _) m.nextBlock :=
        (htf (by rw [hblk, memOfBlock_blocks])).mp hh
      exact hk _ _ _ _ (.inr ⟨m.nextBlock, rfl,
        by simp only [sepList, sep_emp_right]; exact ⟨_, rfl, rfl, hop⟩⟩) hH'
    | _ => exact absurd hfn (by decide)

def fcloseSpec (isOpen : Stdio.OpenStream) (eBlk? : Option BlockId) : FnSpec where
  paramTys := [fileP]
  retTy := .int .i32
  ghost := BlockId
  pre := fun b args h => args = [.ptr b 0] ∧ sepList [streamTok isOpen .heap b] h
  ro := fun _ _ F => NoGlobalAt eBlk? F
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

theorem fclose_errno_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    {isOpen : Stdio.OpenStream} {eBlk : BlockId}
    (htf : Stdio.TokenFrame isOpen)
    (hnfn : prog.fns "fclose" = none)
    (hok : ∀ args m os ret m' os', ext "fclose" args m os (.ok ret m' os') →
      os.errnoBlk = eBlk ∧ IsGlobalAt eBlk m ∧ Stdio.Step isOpen "fclose" args m os ret m' os')
    (hub : ∀ args m os, ext "fclose" args m os .ub →
      ¬ Stdio.ValidCall isOpen "fclose" args m) (n : Nat) :
    FnValid prog cfg ext G n "fclose" (fcloseSpec isOpen (some eBlk)) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args b h F hd hsig hco hpre hro hH _ hk
  obtain ⟨rfl, hl⟩ := hpre
  have htok : streamTok isOpen .heap b h := by simpa [sepList, sep_emp_right] using hl
  obtain ⟨blk, rfl, hkind, hop⟩ := htok
  have hmb : m.blocks b = some blk := hH.2 b blk (.inl (PMem.single_self b blk))
  have hopen : isOpen m b := (htf (by rw [memOfBlock_blocks b blk, hmb])).mp hop
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact hub _ m os hbad ⟨b, rfl, hopen⟩
  · intro ret m' os' hext
    obtain ⟨hos, hgl, hstep⟩ := hok _ _ _ _ _ _ hext
    generalize hfn : "fclose" = fn at hstep
    generalize ha : [Val.ptr b 0] = args' at hstep
    cases hstep with
    | fclose_ok b0 _ _ _ _ hfree _ =>
      injection ha with h1; injection h1 with hb; subst b0
      have hH' := holds_after_free_single hH hfree
      exact hk _ _ _ PMem.empty ⟨⟨_, rfl⟩, rfl⟩ hH'
    | fclose_error b0 _ m1 _ _ _ _ _ hfree _ herr =>
      injection ha with h1; injection h1 with hb; subst b0
      have hH1 := holds_after_free_single hH hfree
      obtain ⟨eblk, hm_e, hk_e⟩ := hgl
      have hne : eBlk ≠ b := by
        intro hEq; subst hEq; rw [hmb] at hm_e; cases hm_e; simp [hkind] at hk_e
      have hgl1 : IsGlobalAt eBlk m1 := ⟨eblk, (free_blocks_ne' hfree hne).trans hm_e, hk_e⟩
      have hH2 := holds_after_writeErrno_nonglob hos hgl1 (fun _ h0 => by cases h0) hro hH1 herr
      exact hk _ _ _ PMem.empty ⟨⟨_, rfl⟩, rfl⟩ hH2
    | _ => exact absurd hfn (by decide)

def feofSpec (isOpen : Stdio.OpenStream) : FnSpec where
  paramTys := [fileP]
  retTy := .int .i32
  ghost := BlockId
  pre := fun b args h => args = [.ptr b 0] ∧ sepList [] h
  ro := fun b _ F => FStream isOpen F b
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

theorem feof_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    {isOpen : Stdio.OpenStream} (htf : Stdio.TokenFrame isOpen)
    (hnfn : prog.fns "feof" = none)
    (hok : ∀ args m os ret m' os', ext "feof" args m os (.ok ret m' os') →
      Stdio.Step isOpen "feof" args m os ret m' os')
    (hub : ∀ args m os, ext "feof" args m os .ub →
      ¬ Stdio.ValidCall isOpen "feof" args m) (n : Nat) :
    FnValid prog cfg ext G n "feof" (feofSpec isOpen) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args b h F hd hsig hco hpre hro hH _ hk
  obtain ⟨rfl, hl⟩ := hpre
  have hopen := isOpen_of_fStream htf hH hro
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact hub _ m os hbad ⟨b, rfl, hopen⟩
  · intro ret m' os' hext
    have hstep := hok _ _ _ _ _ _ hext
    generalize hfn : "feof" = fn at hstep
    generalize ha : [Val.ptr b 0] = args' at hstep
    cases hstep
    case feof_ok =>
      exact hk _ _ _ h ⟨⟨_, rfl⟩, hl⟩ hH
    all_goals exact absurd hfn (by decide)

/-! ## 8. `fgets` (`fgetsSpec`) -/

structure FgetsG where
  fb : BlockId
  kd : AllocKind
  cap : Nat
  vals : Nat → Option Val
  n : BitVec 32
  sb : BlockId

def fgetsSpec (isOpen : Stdio.OpenStream) (eBlk? : Option BlockId) (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.int .i8), .int .i32, fileP]
  retTy := .ptr (.int .i8)
  ghost := FgetsG
  pre := fun g args h =>
    args = [.ptr g.fb 0, .int .i32 g.n, .ptr g.sb 0] ∧
    0 < g.n.toInt ∧ g.n.toInt.toNat ≤ g.cap ∧ g.kd ≠ .global ∧
    sepList [arr tags g.kd g.fb (.int .i8) g.cap g.vals] h
  ro := fun g _ F => FStream isOpen F g.sb ∧ NoGlobalAt eBlk? F
  post := fun g _ rv h =>
    (rv = .null ∧ ∃ vals', sepList [arr tags g.kd g.fb (.int .i8) g.cap vals'] h) ∨
    (rv = .ptr g.fb 0 ∧ ∃ (vals' : Nat → Option Val) (sn : Nat),
      sn < g.n.toInt.toNat ∧ IsStr vals' sn ∧
      sepList [arr tags g.kd g.fb (.int .i8) g.cap vals'] h)

private theorem writeBytes_arr_char0 {tags : TypeEnv} {m m' : Mem} {kd : AllocKind}
    {bd : BlockId} {bdst : Block} {cap : Nat} {vals : Nat → Option Val} {bs : List UInt8}
    (hbd : m.blocks bd = some bdst)
    (harr : arr tags kd bd (.int .i8) cap vals (PMem.single bd bdst))
    (_hfit : bs.length ≤ cap)
    (hwr : m.writeBytes bd 0 (bs.map MemByte.byte) = some m') :
    ∃ (bdst' : Block) (vals' : Nat → Option Val),
      m'.blocks bd = some bdst' ∧
      arr tags kd bd (.int .i8) cap vals' (PMem.single bd bdst') ∧
      (∀ i (hi : i < bs.length), vals' i = some (.int .i8 bs[i].toBitVec)) := by
  unfold arr at harr
  obtain ⟨blk0, hblkEq, hsz, hperm, hkind, hba, hread⟩ := harr
  have hbe : blk0 = bdst := by
    have := congrArg (· bd) hblkEq; simpa [PMem.single] using this.symm
  subst blk0
  have hsz1 : sizeofTy tags (.int .i8) = 1 := sizeofTy_int tags .i8
  have hcapSz : cap ≤ bdst.size := by simpa [hsz1] using hsz
  have hblk' := writeBytes_blocks_eq hbd hwr
  let bdst' : Block := { bdst with bytes := (fun i =>
    if (Int64.toInt 0).toNat ≤ i ∧ i < (Int64.toInt 0).toNat + (bs.map MemByte.byte).length
    then (bs.map MemByte.byte)[i - (Int64.toInt 0).toNat]?.getD .undef
    else bdst.bytes i) }
  let vals' : Nat → Option Val := fun i =>
    if hi : i < bs.length then some (.int .i8 (bs[i]'hi).toBitVec) else none
  refine ⟨bdst', vals', hblk', ?_, ?_⟩
  · unfold arr
    refine ⟨bdst', rfl, hsz, hperm, hkind, hba, ?_⟩
    intro i x hi hvi m1 hm1
    rw [hsz1]; simp only [Int.ofNat_one, Int.mul_one]
    by_cases hrange : i < bs.length
    · simp only [vals', hrange, ↓reduceDIte, Option.some.injEq] at hvi
      subst x
      have hbyte : bdst'.bytes i = .byte (bs[i]'hrange) := by
        simp only [bdst', Int64.toInt_zero, Int.toNat_zero, Nat.zero_le, Nat.zero_add,
          Nat.sub_zero, List.length_map, hrange, and_self, ↓reduceIte]
        have hlt : i < (bs.map MemByte.byte).length := by simp; exact hrange
        rw [List.getElem?_eq_getElem hlt]; simp
      have hito : (Int64.ofInt (i : Int)).toInt = (i : Int) :=
        ofInt_off_toInt (n := bdst'.size) (by omega) (by dsimp [bdst']; omega) bdst'.sizeLt
      have hal : Mem.isAligned bdst' (Int64.ofInt (i : Int)) 1 = true := by
        rw [isAligned_iff]; refine ⟨by rw [hito]; omega, by decide, Nat.mod_one _⟩
      have hin : Mem.inBounds bdst' (Int64.ofInt (i : Int)) 1 = true := by
        rw [inBounds_iff]; refine ⟨by rw [hito]; omega, by rw [hito]; dsimp [bdst']; omega⟩
      have hrb : m1.readBytes bd (Int64.ofInt (i : Int)) 1 = some [.byte (bs[i]'hrange)] := by
        simpa [hito, hbyte] using readBytes_of_bounds (len := 1) hm1 hin
      unfold Sem.readVal
      simp only [CTy.unqual, CTy.intKind?, hm1, show IntKind.i8.bytes = 1 from rfl,
        show IntKind.i8.align = 1 from rfl, hal, guard_true, hrb, bind, Option.bind]
      unfold Mem.decodeInt
      simp only [List.length_singleton, show IntKind.i8.bytes = 1 from rfl, beq_self_eq_true,
        guard_true, Mem.decodeInt.go, Nat.shiftLeft_zero, Nat.zero_or, bind, Option.bind,
        pure, Pure.pure, Option.some.injEq]
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (bs[i]'hrange).toBitVec.isLt
    · simp [vals', hrange] at hvi
  · intro i hi; simp [vals', hi]

theorem fgets_errno_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    {isOpen : Stdio.OpenStream} {eBlk : BlockId}
    (htf : Stdio.TokenFrame isOpen)
    (hnfn : prog.fns "fgets" = none)
    (hok : ∀ args m os ret m' os', ext "fgets" args m os (.ok ret m' os') →
      os.errnoBlk = eBlk ∧ IsGlobalAt eBlk m ∧ Stdio.Step isOpen "fgets" args m os ret m' os')
    (hub : ∀ args m os, ext "fgets" args m os .ub →
      ¬ Stdio.ValidCall isOpen "fgets" args m) (n : Nat) :
    FnValid prog cfg ext G n "fgets" (fgetsSpec isOpen (some eBlk) prog.tags) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨rfl, hnPos, hnFit, hkdNg, hl⟩ := hpre
  have harr0 : arr prog.tags g.kd g.fb (.int .i8) g.cap g.vals h := by
    simpa [sepList, sep_emp_right] using hl
  unfold arr at harr0
  obtain ⟨fblk, rfl, hsz, hperm, hkind, hba, hread⟩ := harr0
  have hmb : m.blocks g.fb = some fblk := hH.2 g.fb fblk (.inl (PMem.single_self g.fb fblk))
  have hsz1 : sizeofTy prog.tags (.int .i8) = 1 := sizeofTy_int prog.tags .i8
  have hcapSz : g.cap ≤ fblk.size := by simpa [hsz1] using hsz
  have hwrable : C99.Spec.Writable m (.ptr g.fb 0) g.n.toInt.toNat := by
    refine ⟨g.fb, 0, fblk, rfl, hmb, hperm, ?_⟩
    rw [inBounds_iff]; simp only [Int64.toInt_zero, Int.toNat_zero, Nat.zero_add]
    exact ⟨Int.le_refl 0, by omega⟩
  have hopen := isOpen_of_fStream htf hH hro.1
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact hub _ m os hbad ⟨hnPos, ⟨g.fb, 0, rfl, hwrable⟩, ⟨g.sb, rfl, hopen⟩⟩
  · intro ret m' os' hext
    obtain ⟨hos, hgl, hstep⟩ := hok _ _ _ _ _ _ hext
    generalize hfn : "fgets" = fn at hstep
    generalize ha : [Val.ptr g.fb 0, Val.int .i32 g.n, Val.ptr g.sb 0] = args' at hstep
    cases hstep with
    | fgets_eof =>
      have harrOld : arr prog.tags g.kd g.fb (.int .i8) g.cap g.vals (PMem.single g.fb fblk) := by
        unfold arr; exact ⟨fblk, rfl, hsz, hperm, hkind, hba, hread⟩
      exact hk _ _ _ (PMem.single g.fb fblk)
        (.inl ⟨rfl, g.vals, by simpa [sepList, sep_emp_right] using harrOld⟩) hH
    | fgets_error b0 _ n0 fb0 fo0 _ m1 _ _ _ _ _ _ _ _ frag _ _ _ hwr herr _ _ =>
      injection ha with h1 h2; injection h1 with hfb hfo
      injection h2 with h3 h4; injection h3 with _ hn; injection h4 with h5; injection h5 with hsb
      subst fb0 b0
      have hwr' : m.writeBytes g.fb 0 frag = some m1 := hfo ▸ hwr
      let fblk1 : Block := { fblk with bytes := (fun i =>
        if (Int64.toInt 0).toNat ≤ i ∧ i < (Int64.toInt 0).toNat + frag.length
        then frag[i - (Int64.toInt 0).toNat]?.getD .undef
        else fblk.bytes i) }
      have hb1 : m1.blocks g.fb = some fblk1 := writeBytes_blocks_eq hmb hwr'
      have hH1 := holds_after_writeBytes_single' hH hwr' hb1
      obtain ⟨eblk, hm_e, hk_e⟩ := hgl
      have hgl1 : IsGlobalAt eBlk m1 := by
        by_cases hEq : eBlk = g.fb
        · rw [hEq, hmb] at hm_e; cases hm_e; exact absurd hk_e (hkind ▸ hkdNg)
        · exact ⟨eblk, (writeBytes_blocks_ne hwr' hEq).trans hm_e, hk_e⟩
      have hhng : ∀ bx, PMem.single g.fb fblk1 eBlk = some bx → bx.kind ≠ .global := by
        intro bx h1; simp only [PMem.single] at h1
        split at h1
        · cases h1; exact hkind ▸ hkdNg
        · cases h1
      have hH2 := holds_after_writeErrno_nonglob hos hgl1 hhng hro.2 hH1 herr
      have harrNone : arr prog.tags g.kd g.fb (.int .i8) g.cap (fun _ => none) (PMem.single g.fb fblk1) := by
        unfold arr; exact ⟨fblk1, rfl, hsz, hperm, hkind, hba, fun _ _ _ hnone => by cases hnone⟩
      exact hk _ _ _ _ (.inl ⟨rfl, fun _ => none, by simpa [sepList, sep_emp_right] using harrNone⟩) hH2
    | fgets_ok b0 n0 fb0 fo0 _ _ _ _ bytes _ _ _ hbytes hwr _ _ =>
      injection ha with h1 h2; injection h1 with hfb hfo
      injection h2 with h3 h4; injection h3 with _ hn; injection h4 with h5; injection h5 with hsb
      subst fb0 b0
      have hwr' : m.writeBytes g.fb 0 (bytes.map MemByte.byte) = some m' := hfo ▸ hwr
      have hbytes' : Stdio.FgetsBytes g.n.toInt.toNat bytes := hn ▸ hbytes
      have harr1 : arr prog.tags g.kd g.fb (.int .i8) g.cap g.vals (PMem.single g.fb fblk) := by
        unfold arr; exact ⟨fblk, rfl, hsz, hperm, hkind, hba, hread⟩
      obtain ⟨fblk', vals', hfb', harr', hset⟩ :=
        writeBytes_arr_char0 hmb harr1 (by have := hbytes'.2.1; omega) hwr'
      have hH' := holds_after_writeBytes_single' hH hwr' hfb'
      have hlastIdx : bytes.length - 1 < bytes.length := by have := hbytes'.1; omega
      have hlast0 : bytes[bytes.length - 1]'hlastIdx = 0 := by
        have hg := hbytes'.2.2.1
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlastIdx, Option.some.injEq] at hg
        exact hg
      obtain ⟨sn, hsnLe, hzero, hnz⟩ := first_zero (k := .i8) (vals := vals') (bytes.length - 1)
        (fun i hi => ⟨(bytes[i]'(by omega)).toBitVec, hset i (by omega)⟩)
        ⟨(bytes[bytes.length - 1]'hlastIdx).toBitVec, hset (bytes.length - 1) hlastIdx,
          by rw [hlast0]; rfl⟩
      rw [← hfo]
      refine hk _ _ _ (PMem.single g.fb fblk')
        (.inr ⟨rfl, vals', sn, by have := hbytes'.2.1; omega, ⟨hzero, hnz⟩,
          by simpa [sepList, sep_emp_right] using harr'⟩) hH'
    | _ => exact absurd hfn (by decide)

/-! ## 9. `fread` (`freadSpec`) -/

structure FreadG where
  bd : BlockId
  kd : AllocKind
  blk : Block
  od : Int
  size : BitVec 64
  count : BitVec 64
  sb : BlockId

def freadSpec (isOpen : Stdio.OpenStream) (eBlk? : Option BlockId) : FnSpec where
  paramTys := [.ptr .void, sizeT, sizeT, fileP]
  retTy := .int .u64
  ghost := FreadG
  pre := fun g args h =>
    args = [.ptr g.bd (Int64.ofInt g.od), .int .u64 g.size, .int .u64 g.count, .ptr g.sb 0] ∧
    0 ≤ g.od ∧ g.size.toNat * g.count.toNat < 2 ^ 64 ∧
    g.od + (g.size.toNat * g.count.toNat : Nat) ≤ g.blk.size ∧
    g.kd ≠ .global ∧
    sepList [rawBlk g.kd g.bd g.blk] h
  ro := fun g _ F => FStream isOpen F g.sb ∧ NoGlobalAt eBlk? F
  post := fun g _ rv h =>
    ∃ (items : BitVec 64) (blk' : Block),
      rv = .int .u64 items ∧ items.toNat ≤ g.count.toNat ∧
      blk'.size = g.blk.size ∧ blk'.align = g.blk.align ∧ blk'.baseAddr = g.blk.baseAddr ∧
      (∀ i, i < g.od.toNat → blk'.bytes i = g.blk.bytes i) ∧
      (∀ i, i < items.toNat * g.size.toNat → ∃ u : UInt8, blk'.bytes (g.od.toNat + i) = .byte u) ∧
      sepList [rawBlk g.kd g.bd blk'] h

theorem fread_errno_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    {isOpen : Stdio.OpenStream} {eBlk : BlockId}
    (htf : Stdio.TokenFrame isOpen)
    (hnfn : prog.fns "fread" = none)
    (hok : ∀ args m os ret m' os', ext "fread" args m os (.ok ret m' os') →
      os.errnoBlk = eBlk ∧ IsGlobalAt eBlk m ∧ Stdio.Step isOpen "fread" args m os ret m' os')
    (hub : ∀ args m os, ext "fread" args m os .ub →
      ¬ Stdio.ValidCall isOpen "fread" args m) (n : Nat) :
    FnValid prog cfg ext G n "fread" (freadSpec isOpen (some eBlk)) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨rfl, hod0, hmulLt, hfit, hkdNg, hl⟩ := hpre
  have hraw : rawBlk g.kd g.bd g.blk h := by simpa [sepList, sep_emp_right] using hl
  obtain ⟨rfl, hkind, hperm⟩ := hraw
  have hmb : m.blocks g.bd = some g.blk := hH.2 g.bd g.blk (.inl (PMem.single_self g.bd g.blk))
  have hto : (Int64.ofInt g.od).toInt = g.od :=
    ofInt_off_toInt (n := g.blk.size) hod0 (by omega) g.blk.sizeLt
  have hwrable : C99.Spec.OptWritable m (.ptr g.bd (Int64.ofInt g.od)) (g.size.toNat * g.count.toNat) := by
    refine .inr ⟨g.bd, Int64.ofInt g.od, g.blk, rfl, hmb, hperm, ?_⟩
    rw [inBounds_iff]; rw [hto]; exact ⟨hod0, by omega⟩
  have hopen := isOpen_of_fStream htf hH hro.1
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact hub _ m os hbad ⟨hmulLt, hwrable, ⟨g.sb, rfl, hopen⟩⟩
  · intro ret m' os' hext
    obtain ⟨hos, hgl, hstep⟩ := hok _ _ _ _ _ _ hext
    generalize hfn : "fread" = fn at hstep
    generalize ha : [Val.ptr g.bd (Int64.ofInt g.od), Val.int .u64 g.size,
      Val.int .u64 g.count, Val.ptr g.sb 0] = args' at hstep
    cases hstep with
    | fread b0 sz0 cnt0 items buf0 _ _ _ _ bytes consumed _ _ hitems _ hcomp _ hblen hwb _ _ =>
      injection ha with h1 h2; injection h2 with h3 h4; injection h3 with _ hsz
      injection h4 with h5 h6; injection h5 with _ hcnt; injection h6 with h7; injection h7 with hsb
      subst buf0 b0
      have hcomp' : items.toNat * g.size.toNat ≤ consumed := hsz ▸ hcomp
      have hitems' : items.toNat ≤ g.count.toNat := hcnt ▸ hitems
      rcases hwb with ⟨hnull, _, _⟩ | ⟨bd', od', hptr, hwr⟩
      · cases hnull
      · injection hptr with hbd hod; subst bd'
        have hwr' : m.writeBytes g.bd (Int64.ofInt g.od) (bytes.map MemByte.byte) = some m' := hod ▸ hwr
        let blk0 : Block := g.blk
        let blk' : Block := { blk0 with bytes := (fun i =>
          if (Int64.ofInt g.od).toInt.toNat ≤ i ∧ i < (Int64.ofInt g.od).toInt.toNat + (bytes.map MemByte.byte).length
          then (bytes.map MemByte.byte)[i - (Int64.ofInt g.od).toInt.toNat]?.getD .undef
          else g.blk.bytes i) }
        have hb' : m'.blocks g.bd = some blk' := writeBytes_blocks_eq hmb hwr'
        have hH' := holds_after_writeBytes_single' hH hwr' hb'
        refine hk _ _ _ (PMem.single g.bd blk') ⟨items, blk', rfl, hitems', rfl, rfl, rfl, ?_, ?_,
          by simp only [sepList, sep_emp_right]; exact ⟨rfl, hkind, hperm⟩⟩ hH'
        · intro i hi
          dsimp only [blk', blk0]
          rw [hto]
          have hcond : ¬ (g.od.toNat ≤ i ∧ i < g.od.toNat + (bytes.map MemByte.byte).length) := by
            omega
          simp only [hcond, ↓reduceIte]
        · intro i hi
          dsimp only [blk']
          have hiLen : i < bytes.length := by omega
          have hcond : g.od.toNat ≤ g.od.toNat + i ∧
              g.od.toNat + i < g.od.toNat + (bytes.map MemByte.byte).length := by simp; omega
          simp only [hto, hcond, and_self, ↓reduceIte]
          have hlt : g.od.toNat + i - g.od.toNat < (bytes.map MemByte.byte).length := by simp; omega
          rw [List.getElem?_eq_getElem hlt]
          exact ⟨bytes[i]'hiLen, by simp⟩
    | fread_eof =>
      refine hk _ _ _ (PMem.single g.bd g.blk)
        ⟨0, g.blk, rfl, Nat.zero_le _, rfl, rfl, rfl, fun _ _ => rfl, fun _ h0 => by simp at h0,
          by simp only [sepList, sep_emp_right]; exact ⟨rfl, hkind, hperm⟩⟩ hH
    | fread_error _ _ _ _ _ _ _ _ _ _ _ herr _ =>
      have hhng : ∀ bx, PMem.single g.bd g.blk eBlk = some bx → bx.kind ≠ .global := by
        intro bx h1; simp only [PMem.single] at h1
        split at h1
        · cases h1; exact hkind ▸ hkdNg
        · cases h1
      have hH' := holds_after_writeErrno_nonglob hos hgl hhng hro.2 hH herr
      refine hk _ _ _ (PMem.single g.bd g.blk)
        ⟨0, g.blk, rfl, Nat.zero_le _, rfl, rfl, rfl, fun _ _ => rfl, fun _ h0 => by simp at h0,
          by simp only [sepList, sep_emp_right]; exact ⟨rfl, hkind, hperm⟩⟩ hH'
    | _ => exact absurd hfn (by decide)

/-! ## 10. `stat` (`statSpecOpt`) -/

structure StatOptG where
  fb : BlockId
  fo : Int
  fn : Nat
  sb : BlockId

def statSpecOpt (eBlk? : Option BlockId) : FnSpec where
  paramTys := [strP, statP]
  retTy := .int .i32
  ghost := StatOptG
  pre := fun g args h =>
    args = [.ptr g.fb (Int64.ofInt g.fo), .ptr g.sb 0] ∧ sepList [statBufL g.sb none] h
  ro := fun g _ F => FStr F g.fb g.fo g.fn ∧ NoGlobalAt eBlk? F
  post := fun g _ rv h =>
    (rv = .int .i32 0 ∧ ∃ sec, sepList [statBufL g.sb (some sec)] h) ∨
    (∃ r : BitVec 32, rv = .int .i32 r ∧ r ≠ 0 ∧ sepList [statBufL g.sb none] h)

private theorem readVal_stat_mtime' {tags : TypeEnv} {m m' : Mem} {b : BlockId} {blk blk' : Block}
    {bytes : List MemByte} {sec : BitVec IntKind.i64.bits} {preBytes postBytes : List MemByte}
    (hb : m.blocks b = some blk)
    (hsize : blk.size = 144) (halign : blk.align = 8)
    (hbytes : bytes = preBytes ++ Mem.encodeInt .i64 sec ++ postBytes)
    (hpre : preBytes.length = 88) (hpost : postBytes.length = 48)
    (hwr : m.writeBytes b 0 bytes = some m')
    (hb' : m'.blocks b = some blk') :
    ∀ m1, m1.blocks b = some blk' →
      readVal tags m1 b (Int64.ofInt 88) tvSecTy = some (.int .i64 sec) := by
  have hencLen : (Mem.encodeInt .i64 sec).length = 8 := by rw [C99.Proof.encodeInt_length]; rfl
  have hlen : bytes.length = 144 := by
    rw [hbytes, List.length_append, List.length_append, hpre, hencLen, hpost]
  have hblkEq := writeBytes_blocks_eq hb hwr
  rw [hb', Option.some.injEq] at hblkEq; subst blk'
  intro m1 hm1
  have h88 : (Int64.ofInt 88).toInt = 88 := by decide
  have h88nat : (Int64.ofInt 88).toInt.toNat = 88 := by decide
  have hal : Mem.isAligned { blk with bytes := (fun i =>
      if (Int64.toInt 0).toNat ≤ i ∧ i < (Int64.toInt 0).toNat + bytes.length then
        bytes[i - (Int64.toInt 0).toNat]?.getD .undef
      else blk.bytes i) } (Int64.ofInt 88) IntKind.i64.align = true := by
    rw [isAligned_iff]
    refine ⟨by rw [h88]; omega, by decide, ?_⟩
    have hbase : blk.baseAddr.toNat % 8 = 0 := halign ▸ blk.baseAligned
    rw [h88nat]; change (blk.baseAddr.toNat + 88) % 8 = 0; omega
  have hin : Mem.inBounds { blk with bytes := (fun i =>
      if (Int64.toInt 0).toNat ≤ i ∧ i < (Int64.toInt 0).toNat + bytes.length then
        bytes[i - (Int64.toInt 0).toNat]?.getD .undef
      else blk.bytes i) } (Int64.ofInt 88) IntKind.i64.bytes = true := by
    rw [inBounds_iff]; refine ⟨by rw [h88]; omega, ?_⟩; rw [h88nat, hsize]; decide
  have hrb : m1.readBytes b (Int64.ofInt 88) IntKind.i64.bytes = some (Mem.encodeInt .i64 sec) := by
    rw [readBytes_of_bounds hm1 hin]
    congr 1; apply List.ext_getElem
    · simp only [List.length_map, List.length_range, hencLen]; rfl
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, Int64.toInt_zero, Int.toNat_zero,
        Nat.zero_add, Nat.sub_zero, Nat.zero_le, true_and, h88nat]
      have hi8 : i < 8 := by simpa [hencLen] using hi2
      have hlt144 : 88 + i < bytes.length := by omega
      simp only [hlt144, ↓reduceIte]
      have hget : bytes[88 + i]? = some (Mem.encodeInt .i64 sec)[i] := by
        rw [List.getElem?_eq_getElem hlt144]; congr 1
        have h1 : preBytes.length ≤ 88 + i := by omega
        have h2 : 88 + i - preBytes.length < (Mem.encodeInt .i64 sec).length := by omega
        simp only [hbytes, List.append_assoc]
        rw [List.getElem_append_right h1, List.getElem_append_left h2]
        congr 1; omega
      rw [hget]; rfl
  unfold readVal
  simp only [CTy.unqual, CTy.intKind?, hm1, hal, hrb, guard_true, bind, Option.bind,
    pure, Pure.pure, C99.Proof.decodeInt_encodeInt]

theorem stat_opt_errno_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    {isOpen : Stdio.OpenStream} {eBlk : BlockId}
    (hnfn : prog.fns "stat" = none)
    (hok : ∀ args m os ret m' os', ext "stat" args m os (.ok ret m' os') →
      os.errnoBlk = eBlk ∧ IsGlobalAt eBlk m ∧ Stdio.Step isOpen "stat" args m os ret m' os')
    (hub : ∀ args m os, ext "stat" args m os .ub →
      ¬ Stdio.ValidCall isOpen "stat" args m) (n : Nat) :
    FnValid prog cfg ext G n "stat" (statSpecOpt (some eBlk)) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨rfl, hl⟩ := hpre
  have hsb : statBufL g.sb none h := by simpa [sepList, sep_emp_right] using hl
  obtain ⟨sblk, rfl, hkind, hperm, hsize, halign, _⟩ := hsb
  have hmb : m.blocks g.sb = some sblk := hH.2 g.sb sblk (.inl (PMem.single_self g.sb sblk))
  obtain ⟨_, _, _, hcs⟩ := cStringBytes_of_fstr hH hro.1
  have hwrable : C99.Spec.Writable m (.ptr g.sb 0) 144 := by
    refine ⟨g.sb, 0, sblk, rfl, hmb, hperm, ?_⟩
    rw [inBounds_iff]; simp only [Int64.toInt_zero, Int.toNat_zero, Nat.zero_add, hsize]
    exact ⟨Int.le_refl 0, Nat.le_refl 144⟩
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact hub _ m os hbad ⟨hcs, ⟨g.sb, 0, rfl, hwrable⟩⟩
  · intro ret m' os' hext
    obtain ⟨hos, hgl, hstep⟩ := hok _ _ _ _ _ _ hext
    generalize hfn : "stat" = fn at hstep
    generalize ha : [Val.ptr g.fb (Int64.ofInt g.fo), Val.ptr g.sb 0] = args' at hstep
    cases hstep with
    | stat_ok _ sb0 so0 _ _ _ bytes _ _ _ htime hwr =>
      injection ha with _ h2; injection h2 with h3; injection h3 with hsb hso
      subst sb0
      have hwr' : m.writeBytes g.sb 0 bytes = some m' := hso ▸ hwr
      obtain ⟨preB, postB, sec, hbytes, hpreB, hpostB⟩ := htime
      have hb' := writeBytes_blocks_eq hmb hwr'
      have hH' := holds_after_writeBytes_single' hH hwr' hb'
      refine hk _ _ _ _ (.inl ⟨rfl, sec, ?_⟩) hH'
      simp only [sepList, sep_emp_right]
      exact ⟨_, rfl, hkind, hperm, hsize, halign, fun sec' hEq tags' m1 hm1 => by
        cases hEq
        exact readVal_stat_mtime' hmb hsize halign hbytes hpreB hpostB hwr' hb' m1 hm1⟩
    | stat_error _ sb0 so0 _ m1 _ _ _ _ _ _ bytes _ hwr herr =>
      injection ha with _ h2; injection h2 with h3; injection h3 with hsb hso
      subst sb0
      have hwr' : m.writeBytes g.sb 0 bytes = some m1 := hso ▸ hwr
      let sblk1 : Block := { sblk with bytes := (fun i =>
        if (Int64.toInt 0).toNat ≤ i ∧ i < (Int64.toInt 0).toNat + bytes.length
        then bytes[i - (Int64.toInt 0).toNat]?.getD .undef
        else sblk.bytes i) }
      have hb1 : m1.blocks g.sb = some sblk1 := writeBytes_blocks_eq hmb hwr'
      have hH1 := holds_after_writeBytes_single' hH hwr' hb1
      obtain ⟨eblk, hm_e, hk_e⟩ := hgl
      have hgl1 : IsGlobalAt eBlk m1 := by
        by_cases hEq : eBlk = g.sb
        · rw [hEq, hmb] at hm_e; cases hm_e; simp [hkind] at hk_e
        · exact ⟨eblk, (writeBytes_blocks_ne hwr' hEq).trans hm_e, hk_e⟩
      have hhng : ∀ bx, PMem.single g.sb sblk1 eBlk = some bx → bx.kind ≠ .global := by
        intro bx h1; simp only [PMem.single] at h1
        split at h1
        · cases h1; rw [hkind]; decide
        · cases h1
      have hH2 := holds_after_writeErrno_nonglob hos hgl1 hhng hro.2 hH1 herr
      refine hk _ _ _ (PMem.single g.sb sblk1) (.inr ⟨BitVec.ofInt 32 (-1), rfl, by decide, ?_⟩) hH2
      simp only [sepList, sep_emp_right]
      exact ⟨sblk1, rfl, hkind, hperm, hsize, halign, fun _ h => by cases h⟩
    | stat_error_unchanged _ _ _ _ _ _ _ _ herr =>
      rcases herr with rfl | ⟨e, _, _, hwr⟩
      · exact hk _ _ _ (PMem.single g.sb sblk)
          (.inr ⟨BitVec.ofInt 32 (-1), rfl, by decide,
            by simp only [sepList, sep_emp_right]; exact ⟨sblk, rfl, hkind, hperm, hsize, halign,
              fun _ h => by cases h⟩⟩) hH
      · have hhng : ∀ bx, PMem.single g.sb sblk eBlk = some bx → bx.kind ≠ .global := by
          intro bx h1; simp only [PMem.single] at h1
          split at h1
          · cases h1; rw [hkind]; decide
          · cases h1
        have hH' := holds_after_writeErrno_nonglob hos hgl hhng hro.2 hH hwr
        exact hk _ _ _ (PMem.single g.sb sblk)
          (.inr ⟨BitVec.ofInt 32 (-1), rfl, by decide,
            by simp only [sepList, sep_emp_right]; exact ⟨sblk, rfl, hkind, hperm, hsize, halign,
              fun _ h => by cases h⟩⟩) hH'
    | _ => exact absurd hfn (by decide)

end Libpsl.PslSafety
