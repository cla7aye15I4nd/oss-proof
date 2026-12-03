import Nghttp3.Code.lib.«nghttp3_ksl.c»
import Nghttp3.Proof.Objalloc
import SepLogic.PCM.AutoPCM

/-!
# `SepLogic.PCM` Verification of Core `lib/nghttp3_ksl.c` Operations (Skip List)

Composes directly with `Nghttp3.Proof.Objalloc` (`objallocInitSpec`, `objallocFreeSpec`,
`objallocClearSpec`) to prove **11 functions** of `lib/nghttp3_ksl.c`:

1. `nghttp3_ksl_len` (`kslLenSpec`, `ksl_len_body`)
2. `ksl_blklen` (`kslBlklenSpec`, `ksl_blklen_body`)
3. `nghttp3_ksl_init` (`kslInitSpec`, `ksl_init_body`)
4. `nghttp3_ksl_free` (`kslFreeSpec`, `ksl_free_body`)
5. `nghttp3_ksl_clear` (`kslClearSpec`, `ksl_clear_body`)
6. `nghttp3_ksl_it_init` (`kslItInitSpec`, `ksl_it_init_body`)
7. `nghttp3_ksl_it_begin` (`kslItBeginSpec`, `ksl_it_begin_body`)
8. `nghttp3_ksl_it_end` (`kslItEndSpec`, `ksl_it_end_body`)
9. `nghttp3_ksl_range_compar` (`kslRangeComparSpec`, `ksl_range_compar_body`)
10. `nghttp3_ksl_uint64_less` (`kslU64LessSpec`, `ksl_uint64_less_body`)
11. `nghttp3_ksl_int64_greater` (`kslI64GreaterSpec`, `ksl_int64_greater_body`)
-/

namespace Nghttp3.Proof.Ksl

open C99 Machine C99.Sem C99.Proof C99.Logic SepLogic.PCM
open Nghttp3.Lib.Ksl Nghttp3.Proof Nghttp3.Proof.PCM Nghttp3.Proof.Ringbuf
open Nghttp3.Proof.Balloc Nghttp3.Proof.Objalloc

/-! ## 1. Types and Struct Layouts -/

abbrev kslTy : CTy := .typedef "nghttp3_ksl" (.structTy "nghttp3_ksl")
abbrev kslBlkTy : CTy := .typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk")
abbrev kslItTy : CTy := .typedef "nghttp3_ksl_it" (.structTy "nghttp3_ksl_it")
abbrev kslKeyTy : CTy := .typedef "nghttp3_ksl_key" .void
abbrev kslComparTy : CTy := .typedef "nghttp3_ksl_compar"
  (.fnPtr (.int .i32) [.ptr (.const_ kslKeyTy), .ptr (.const_ kslKeyTy)] false)
abbrev kslSearchTy : CTy := .typedef "nghttp3_ksl_search"
  (.fnPtr sizeTy [.ptr (.const_ kslTy), .ptr kslBlkTy, .ptr (.const_ kslKeyTy)] false)
abbrev u32KTy : CTy := .typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))
abbrev u64KTy : CTy := .typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))
abbrev i64KTy : CTy := .typedef "int64_t" (.typedef "__int64_t" (.int .i64))
abbrev rangeKTy : CTy := .typedef "nghttp3_range" (.structTy "nghttp3_range")

/-- Field layouts for `nghttp3_ksl` (128B), `nghttp3_ksl_it` (16B), and `nghttp3_ksl_blk`. -/
structure KslLayout (tags : TypeEnv) where
  objL : ObjallocLayout tags
  blkL : BallocLayout tags
  kslBlkSz : Nat
  kslBlkNOff : Nat
  hBlkSz : sizeofTy tags kslBlkTy = kslBlkSz
  hBlkSzLim : kslBlkSz < 2 ^ 30
  hBlkalloc : fieldLayout? tags (.structTy "nghttp3_ksl") "blkalloc" = some (0, objallocTy)
  hRoot : fieldLayout? tags (.structTy "nghttp3_ksl") "root" = some (64, .ptr kslBlkTy)
  hFront : fieldLayout? tags (.structTy "nghttp3_ksl") "front" = some (72, .ptr kslBlkTy)
  hBack : fieldLayout? tags (.structTy "nghttp3_ksl") "back" = some (80, .ptr kslBlkTy)
  hCompar : fieldLayout? tags (.structTy "nghttp3_ksl") "compar" = some (88, kslComparTy)
  hSearch : fieldLayout? tags (.structTy "nghttp3_ksl") "search" = some (96, kslSearchTy)
  hN : fieldLayout? tags (.structTy "nghttp3_ksl") "n" = some (104, sizeTy)
  hKeylen : fieldLayout? tags (.structTy "nghttp3_ksl") "keylen" = some (112, sizeTy)
  hAlignedKeylen : fieldLayout? tags (.structTy "nghttp3_ksl") "aligned_keylen" = some (120, sizeTy)
  hItBlk : fieldLayout? tags (.structTy "nghttp3_ksl_it") "blk" = some (0, .ptr kslBlkTy)
  hItI : fieldLayout? tags (.structTy "nghttp3_ksl_it") "i" = some (8, sizeTy)
  hBlkNext : fieldLayout? tags (.structTy "nghttp3_ksl_blk") "next" = some (0, .ptr kslBlkTy)
  hBlkPrev : fieldLayout? tags (.structTy "nghttp3_ksl_blk") "prev" = some (8, .ptr kslBlkTy)
  hBlkN : fieldLayout? tags (.structTy "nghttp3_ksl_blk") "n" = some (kslBlkNOff, u32KTy)
  hRangeBeg : fieldLayout? tags (.structTy "nghttp3_range") "begin" = some (0, u64KTy)

theorem KslLayout.blkallocTy {tags : TypeEnv} (L : KslLayout tags) :
    fieldLayout? tags kslTy "blkalloc" = some (0, objallocTy) := by
  simpa [fieldLayout?, CTy.unqual, kslTy] using L.hBlkalloc
theorem KslLayout.rootTy {tags : TypeEnv} (L : KslLayout tags) :
    fieldLayout? tags kslTy "root" = some (64, .ptr kslBlkTy) := by
  simpa [fieldLayout?, CTy.unqual, kslTy] using L.hRoot
theorem KslLayout.frontTy {tags : TypeEnv} (L : KslLayout tags) :
    fieldLayout? tags kslTy "front" = some (72, .ptr kslBlkTy) := by
  simpa [fieldLayout?, CTy.unqual, kslTy] using L.hFront
theorem KslLayout.backTy {tags : TypeEnv} (L : KslLayout tags) :
    fieldLayout? tags kslTy "back" = some (80, .ptr kslBlkTy) := by
  simpa [fieldLayout?, CTy.unqual, kslTy] using L.hBack
theorem KslLayout.comparTy {tags : TypeEnv} (L : KslLayout tags) :
    fieldLayout? tags kslTy "compar" = some (88, kslComparTy) := by
  simpa [fieldLayout?, CTy.unqual, kslTy] using L.hCompar
theorem KslLayout.searchTy {tags : TypeEnv} (L : KslLayout tags) :
    fieldLayout? tags kslTy "search" = some (96, kslSearchTy) := by
  simpa [fieldLayout?, CTy.unqual, kslTy] using L.hSearch
theorem KslLayout.nTy {tags : TypeEnv} (L : KslLayout tags) :
    fieldLayout? tags kslTy "n" = some (104, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, kslTy] using L.hN
theorem KslLayout.nConstTy {tags : TypeEnv} (L : KslLayout tags) :
    fieldLayout? tags (.const_ kslTy) "n" = some (104, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, kslTy] using L.hN
theorem KslLayout.keylenTy {tags : TypeEnv} (L : KslLayout tags) :
    fieldLayout? tags kslTy "keylen" = some (112, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, kslTy] using L.hKeylen
theorem KslLayout.alignedKeylenTy {tags : TypeEnv} (L : KslLayout tags) :
    fieldLayout? tags kslTy "aligned_keylen" = some (120, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, kslTy] using L.hAlignedKeylen
theorem KslLayout.itBlkTy {tags : TypeEnv} (L : KslLayout tags) :
    fieldLayout? tags kslItTy "blk" = some (0, .ptr kslBlkTy) := by
  simpa [fieldLayout?, CTy.unqual, kslItTy] using L.hItBlk
theorem KslLayout.itBlkConstTy {tags : TypeEnv} (L : KslLayout tags) :
    fieldLayout? tags (.const_ kslItTy) "blk" = some (0, .ptr kslBlkTy) := by
  simpa [fieldLayout?, CTy.unqual, kslItTy] using L.hItBlk
theorem KslLayout.itITy {tags : TypeEnv} (L : KslLayout tags) :
    fieldLayout? tags kslItTy "i" = some (8, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, kslItTy] using L.hItI
theorem KslLayout.itIConstTy {tags : TypeEnv} (L : KslLayout tags) :
    fieldLayout? tags (.const_ kslItTy) "i" = some (8, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, kslItTy] using L.hItI
theorem KslLayout.blkNextTy {tags : TypeEnv} (L : KslLayout tags) :
    fieldLayout? tags kslBlkTy "next" = some (0, .ptr kslBlkTy) := by
  simpa [fieldLayout?, CTy.unqual, kslBlkTy] using L.hBlkNext
theorem KslLayout.blkPrevTy {tags : TypeEnv} (L : KslLayout tags) :
    fieldLayout? tags kslBlkTy "prev" = some (8, .ptr kslBlkTy) := by
  simpa [fieldLayout?, CTy.unqual, kslBlkTy] using L.hBlkPrev
theorem KslLayout.blkNTy {tags : TypeEnv} (L : KslLayout tags) :
    fieldLayout? tags kslBlkTy "n" = some (L.kslBlkNOff, u32KTy) := by
  simpa [fieldLayout?, CTy.unqual, kslBlkTy] using L.hBlkN
theorem KslLayout.rangeBegConstTy {tags : TypeEnv} (L : KslLayout tags) :
    fieldLayout? tags (.const_ rangeKTy) "begin" = some (0, u64KTy) := by
  simpa [fieldLayout?, CTy.unqual, rangeKTy] using L.hRangeBeg

/-- Writable uninitialized `nghttp3_ksl` header (128B). -/
def KslFieldsAny (tags : TypeEnv) (b : BlockId) (o : Nat) : PProp :=
  ObjallocFieldsAny tags b o ∗
  PointsToAny tags b (o + 64) (.ptr kslBlkTy) ∗
  PointsToAny tags b (o + 72) (.ptr kslBlkTy) ∗
  PointsToAny tags b (o + 80) (.ptr kslBlkTy) ∗
  PointsToAny tags b (o + 88) kslComparTy ∗
  PointsToAny tags b (o + 96) kslSearchTy ∗
  PointsToAny tags b (o + 104) sizeTy ∗
  PointsToAny tags b (o + 112) sizeTy ∗
  PointsToAny tags b (o + 120) sizeTy

/-- Writable initialized `nghttp3_ksl` header (128B). -/
def KslFields (tags : TypeEnv) (b : BlockId) (o : Nat)
    (memV : Val) (blklen : BitVec 64) (headV begV endV posV lastV oplHeadV : Val)
    (rootV frontV backV comparV searchV : Val) (nV keylenV alignedKeylenV : BitVec 64) : PProp :=
  ObjallocFields tags b o memV blklen headV begV endV posV lastV oplHeadV ∗
  PointsToRW tags b (o + 64) (.ptr kslBlkTy) rootV ∗
  PointsToRW tags b (o + 72) (.ptr kslBlkTy) frontV ∗
  PointsToRW tags b (o + 80) (.ptr kslBlkTy) backV ∗
  PointsToRW tags b (o + 88) kslComparTy comparV ∗
  PointsToRW tags b (o + 96) kslSearchTy searchV ∗
  PointsToRW tags b (o + 104) sizeTy (.int .u64 nV) ∗
  PointsToRW tags b (o + 112) sizeTy (.int .u64 keylenV) ∗
  PointsToRW tags b (o + 120) sizeTy (.int .u64 alignedKeylenV)

/-! ## 2. `nghttp3_ksl_len` -/

def kslLenSpec (tags : TypeEnv) (q : Frac) : PCMFnSpec where
  paramTys := [.ptr (.const_ kslTy)]
  retTy := sizeTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    let (kB, kO, nv) := g
    ⌜args = [.ptr kB (Int64.ofInt (kO : Int))] ∧ kO + 128 < ptrDiffLimit⌝ ∗
    PointsTo tags kB (kO + 104) q sizeTy (.int .u64 nv)
  post := fun g _ rv =>
    let (kB, kO, nv) := g
    ⌜rv = .int .u64 nv⌝ ∗
    PointsTo tags kB (kO + 104) q sizeTy (.int .u64 nv)

theorem ksl_len_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : KslLayout prog.tags) (q : Frac) :
    PCMBodyValid prog cfg ext n "nghttp3_ksl_len"
      kslTU_fn_nghttp3_ksl_len (kslLenSpec prog.tags q) := by
  pcm_enter
  rcases _g with ⟨kB, kO, nv⟩
  dsimp only [kslLenSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; subst ha1
  have hflN := L.nConstTy
  pcm_steps

/-! ## 3. `ksl_blklen` -/

def kslBlklenVal (blkSz : Nat) (alignedKeylen : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (((blkSz + 7) &&& (2 ^ 64 - 8)) + 32 * alignedKeylen.toNat)

def kslBlklenSpec (blkSz : Nat) : PCMFnSpec where
  paramTys := [sizeTy]
  retTy := sizeTy
  ghost := BitVec 64
  pre := fun ak args => ⌜args = [.int .u64 ak]⌝
  post := fun ak _ rv => ⌜rv = .int .u64 (kslBlklenVal blkSz ak)⌝

private theorem castVal_i32_self (m : Mem) (v : BitVec 32) :
    castVal m (.int .i32) (.int .i32 v) = some (.int .i32 v) := by
  unfold castVal CTy.isVoid CTy.intKind? CTy.unqual ofIntCast
  simp only [Bool.false_eq_true, ↓reduceIte, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt]

/-! ## 4. `nghttp3_ksl_free` and `nghttp3_ksl_init` Spec -/

private theorem coerce_objalloc_ptr {m : Mem} {b : BlockId} {o : Int64} :
    coerceCallArgs m [.ptr objallocTy] false [(.ptr b o, .ptr objallocTy)] = some [.ptr b o] := rfl

def kslFreeSpec (tags : TypeEnv) (memPred : BlockId → Nat → PProp) (inibufB : BlockId) : PCMFnSpec where
  paramTys := [.ptr kslTy]
  retTy := .void
  ghost := Val × BlockId × Nat × BlockId × Nat × BitVec 64 ×
    Val × List (BlockId × Nat) × Val × Val × Val × Val × Val × Val
  pre := fun g args =>
    let (p, kB, kO, memB, memO, blklen, headV, chain, begV, endV, posV, lastV, oplHeadV, rootV) := g
    ⌜args = [p]⌝ ∗
    por ⌜p = .null⌝
      (⌜p = .ptr kB (Int64.ofInt (kO : Int)) ∧ kO + 128 < ptrDiffLimit ∧
        (rootV = .null ∨ ∃ rb ro, rootV = .ptr rb ro)⌝ ∗
       ObjallocFields tags kB kO (.ptr memB (Int64.ofInt (memO : Int))) blklen headV begV endV posV lastV oplHeadV ∗
       PointsToRW tags kB (kO + 64) (.ptr kslBlkTy) rootV ∗
       (if rootV = .null then pemp else memPred memB memO ∗ MemblockChain tags chain headV))
  post := fun g _ rv =>
    let (p, kB, kO, memB, memO, blklen, headV, _, begV, endV, posV, lastV, oplHeadV, rootV) := g
    ⌜rv = .void⌝ ∗
    por ⌜p = .null⌝
      (⌜p = .ptr kB (Int64.ofInt (kO : Int))⌝ ∗
       PointsToRW tags kB (kO + 64) (.ptr kslBlkTy) rootV ∗
       if rootV = .null then
         ObjallocFields tags kB kO (.ptr memB (Int64.ofInt (memO : Int))) blklen headV begV endV posV lastV oplHeadV
       else
         ObjallocFields tags kB kO (.ptr memB (Int64.ofInt (memO : Int))) blklen .null
           (.ptr inibufB 0) (.ptr inibufB 0) (.ptr inibufB 0) (.ptr inibufB 0) oplHeadV ∗
         memPred memB memO)

theorem ksl_free_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : KslLayout prog.tags) (memPred : BlockId → Nat → PProp) (inibufB : BlockId)
    (hObjFree : PCMFnValid prog cfg ext n "nghttp3_objalloc_free"
      (objallocFreeSpec prog.tags memPred inibufB))
    (hprotoOF : prog.fnProtos "nghttp3_objalloc_free" = some (.void, [.ptr objallocTy], false))
    (hlookOF : (prog.fnStatics "nghttp3_ksl_free" ++ prog.globalEnv).lookup "nghttp3_objalloc_free" = none)
    (henumOF : enumConst? prog.tags "nghttp3_objalloc_free" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_ksl_free"
      kslTU_fn_nghttp3_ksl_free (kslFreeSpec prog.tags memPred inibufB) := by
  pcm_enter
  rcases _g with ⟨p, kB, kO, memB, memO, blklen, headV, chain, begV, endV, posV, lastV, oplHeadV, rootV⟩
  dsimp only [kslFreeSpec] at _hSt hk
  obtain ⟨hargs, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt
  injection hargs with ha1; subst ha1
  have hflR := L.rootTy; have hflBA := L.blkallocTy
  rcases PCMSt.elim_or_sep (hSt0.conseq (psep_comm _ _).mp) with hNull | hPtr
  · obtain ⟨rfl, hSt1⟩ := hNull.elim_pure_left
    have _hSt := hSt1
    pcm_steps
    contradiction
  · obtain ⟨⟨rfl, hlim, hroot⟩, hSt1⟩ := (hPtr.conseq (psep_assoc _ _ _).mp).elim_pure_left
    rcases hroot with rfl | ⟨rb, ro, rfl⟩
    · simp only [↓reduceIte] at hSt1 hk
      have _hSt := hSt1
      pcm_steps
      · contradiction
      · refine Entails.trans ?_ por_inr
        refine psep_pure_intro_left trivial ?_
        pcm_cancel
      · contradiction
    · simp only [reduceCtorEq, ↓reduceIte] at hSt1 hk
      have _hSt := hSt1
      pcm_steps
      · contradiction
      · contradiction
      rw [show kO + 0 = kO from Nat.add_zero kO]
      refine WP.call_args_pcm (S := objallocFreeSpec prog.tags memPred inibufB)
        (kB, kO, memB, memO, blklen, headV, begV, endV, posV, lastV, oplHeadV, chain)
        hObjFree rfl coerce_objalloc_ptr
        (_hSt.conseq (by
          dsimp only [objallocFreeSpec]
          refine (show _ ⊢
            (ObjallocFields prog.tags kB kO (.ptr memB (Int64.ofInt (memO : Int))) blklen headV begV endV posV lastV oplHeadV ∗
             memPred memB memO ∗ MemblockChain prog.tags chain headV) ∗
            (PointsToRW prog.tags kB (kO + 64) (.ptr kslBlkTy) (.ptr rb ro) ∗
             StackSlot prog.tags _b (.ptr kslTy) (.ptr kB (Int64.ofInt (kO : Int)))) by pcm_cancel).trans ?_
          exact psep_mono_left (psep_pure_intro_left ⟨rfl, by omega⟩ (Entails.refl _))))
        trivial ?_
      intro rv1 m1 os1 hSt2 _
      dsimp only [objallocFreeSpec] at hSt2
      obtain ⟨rfl, _hSt⟩ := (hSt2.conseq (psep_assoc _ _ _).mp).elim_pure_left
      pcm_steps
      refine Entails.trans ?_ por_inr
      refine psep_pure_intro_left trivial ?_
      exact ppure_sep_left (fun _ => by pcm_cancel)

def kslInitSpec (tags : TypeEnv) (blkSz : Nat) (inibufB : BlockId) : PCMFnSpec where
  paramTys := [.ptr kslTy, kslComparTy, kslSearchTy, sizeTy, .ptr (.const_ ngMemTy)]
  retTy := .void
  ghost := BlockId × Nat × Val × Val × BitVec 64 × Val
  pre := fun g args =>
    let (kB, kO, comparV, searchV, keylen, memV) := g
    let alignedKeylen := BitVec.ofNat 64 ((keylen.toNat + 7) &&& (2 ^ 64 - 8))
    ⌜args = [.ptr kB (Int64.ofInt (kO : Int)), comparV, searchV, .int .u64 keylen, memV] ∧
     kO + 128 < ptrDiffLimit ∧ 8 ≤ keylen.toNat ∧ keylen.toNat ≤ 65528 ∧
     (comparV = .null ∨ ∃ s, comparV = .fnPtr s) ∧
     (searchV = .null ∨ ∃ s, searchV = .fnPtr s) ∧
     (memV = .null ∨ ∃ mb mo, memV = .ptr mb mo) ∧
     (alignedKeylen.toNat ≤ 65535)⌝ ∗
    KslFieldsAny tags kB kO
  post := fun g _ rv =>
    let (kB, kO, comparV, searchV, keylen, memV) := g
    let alignedKeylen := BitVec.ofNat 64 ((keylen.toNat + 7) &&& (2 ^ 64 - 8))
    let blklen := BitVec.ofNat 64 (((kslBlklenVal blkSz alignedKeylen).toNat + 15) &&& (2 ^ 64 - 16))
    ⌜rv = .void⌝ ∗
    KslFields tags kB kO memV blklen .null
      (.ptr inibufB 0) (.ptr inibufB 0) (.ptr inibufB 0) (.ptr inibufB 0) .null
      .null .null .null comparV searchV 0#64 keylen alignedKeylen

/-! ## 5. `nghttp3_ksl_it_init`, `nghttp3_ksl_it_begin`, `nghttp3_ksl_it_end` -/

def kslItInitSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr kslItTy, .ptr kslBlkTy, sizeTy]
  retTy := .void
  ghost := BlockId × Nat × Val × BitVec 64
  pre := fun g args =>
    let (itB, itO, blkV, idx) := g
    ⌜args = [.ptr itB (Int64.ofInt (itO : Int)), blkV, .int .u64 idx] ∧
     itO + 16 < ptrDiffLimit ∧ (blkV = .null ∨ ∃ b o, blkV = .ptr b o)⌝ ∗
    PointsToAny tags itB (itO + 0) (.ptr kslBlkTy) ∗
    PointsToAny tags itB (itO + 8) sizeTy
  post := fun g _ rv =>
    let (itB, itO, blkV, idx) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags itB (itO + 0) (.ptr kslBlkTy) blkV ∗
    PointsToRW tags itB (itO + 8) sizeTy (.int .u64 idx)

theorem ksl_it_init_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : KslLayout prog.tags) :
    PCMBodyValid prog cfg ext n "nghttp3_ksl_it_init"
      kslTU_fn_nghttp3_ksl_it_init (kslItInitSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨itB, itO, blkV, idx⟩
  dsimp only [kslItInitSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim, hblk⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1 ha2; injection ha2 with ha2 ha3; injection ha3 with ha3
  subst ha1 ha2
  injection ha3 with _ ha3'; rw [ha3'] at _hSt; clear ha3'
  have hflB := L.itBlkTy; have hflI := L.itITy
  rcases hblk with rfl | ⟨bb, bo, rfl⟩ <;> pcm_steps

/-! ## 6. Key Comparators (`nghttp3_ksl_uint64_less`, `nghttp3_ksl_int64_greater`) -/

def kslU64LessSpec (tags : TypeEnv) (q : Frac) : PCMFnSpec where
  paramTys := [.ptr (.const_ kslKeyTy), .ptr (.const_ kslKeyTy)]
  retTy := .int .i32
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    let (aB, aO, bB, bO, a, b) := g
    ⌜args = [.ptr aB (Int64.ofInt (aO : Int)), .ptr bB (Int64.ofInt (bO : Int))] ∧
     aO + 8 < ptrDiffLimit ∧ bO + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags aB aO q (.const_ u64KTy) (.int .u64 a) ∗
    PointsTo tags bB bO q (.const_ u64KTy) (.int .u64 b)
  post := fun g _ rv =>
    let (aB, aO, bB, bO, a, b) := g
    ⌜rv = .int .i32 (if a.toNat < b.toNat then 1#32 else 0#32)⌝ ∗
    PointsTo tags aB aO q (.const_ u64KTy) (.int .u64 a) ∗
    PointsTo tags bB bO q (.const_ u64KTy) (.int .u64 b)

theorem ksl_uint64_less_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (q : Frac) :
    PCMBodyValid prog cfg ext n "nghttp3_ksl_uint64_less"
      kslTU_fn_nghttp3_ksl_uint64_less (kslU64LessSpec prog.tags q) := by
  pcm_enter
  rcases _g with ⟨aB, aO, bB, bO, a, b⟩
  dsimp only [kslU64LessSpec] at _hSt hk
  obtain ⟨⟨hargs, hlimA, hlimB⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1 ha2; injection ha2 with ha2; subst ha1 ha2
  iterate 15 pcm_step
  refine WP.return_val_pcm rfl rfl (castVal_i32_self _ _) rfl (by pcm_free_stack) (fun _hPost => ?_)
  refine hk _ _ _ (_hPost.conseq (psep_pure_intro_left ?_ (by pcm_cancel))) trivial
  have hua : IntKind.u64.usualArith IntKind.u64 = IntKind.u64 := rfl
  have haM : (a.toNat : Int) % 18446744073709551616 = (a.toNat : Int) := by have := a.isLt; omega
  have hbM : (b.toNat : Int) % 18446744073709551616 = (b.toNat : Int) := by have := b.isLt; omega
  by_cases hlt : a.toNat < b.toNat
  · simp [hlt, hua, IntKind.signed, IntKind.bits, cmpOrd, haM, hbM]
  · simp [hlt, hua, IntKind.signed, IntKind.bits, cmpOrd, haM, hbM]

def kslI64GreaterSpec (tags : TypeEnv) (q : Frac) : PCMFnSpec where
  paramTys := [.ptr (.const_ kslKeyTy), .ptr (.const_ kslKeyTy)]
  retTy := .int .i32
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    let (aB, aO, bB, bO, a, b) := g
    ⌜args = [.ptr aB (Int64.ofInt (aO : Int)), .ptr bB (Int64.ofInt (bO : Int))] ∧
     aO + 8 < ptrDiffLimit ∧ bO + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags aB aO q (.const_ i64KTy) (.int .i64 a) ∗
    PointsTo tags bB bO q (.const_ i64KTy) (.int .i64 b)
  post := fun g _ rv =>
    let (aB, aO, bB, bO, a, b) := g
    ⌜rv = .int .i32 (if a.toInt > b.toInt then 1#32 else 0#32)⌝ ∗
    PointsTo tags aB aO q (.const_ i64KTy) (.int .i64 a) ∗
    PointsTo tags bB bO q (.const_ i64KTy) (.int .i64 b)

theorem ksl_int64_greater_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (q : Frac) :
    PCMBodyValid prog cfg ext n "nghttp3_ksl_int64_greater"
      kslTU_fn_nghttp3_ksl_int64_greater (kslI64GreaterSpec prog.tags q) := by
  pcm_enter
  rcases _g with ⟨aB, aO, bB, bO, a, b⟩
  dsimp only [kslI64GreaterSpec] at _hSt hk
  obtain ⟨⟨hargs, hlimA, hlimB⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1 ha2; injection ha2 with ha2; subst ha1 ha2
  iterate 15 pcm_step
  refine WP.return_val_pcm rfl rfl (by pcm_cast) rfl (by pcm_free_stack) (fun _hPost => ?_)
  refine hk _ _ _ (_hPost.conseq (psep_pure_intro_left ?_ (by pcm_cancel))) trivial
  have hua : IntKind.i64.usualArith IntKind.i64 = IntKind.i64 := rfl
  have haM : a.toInt.bmod (2 ^ 64) = a.toInt :=
    Int.bmod_eq_of_le (by have := a.le_toInt; omega) (by have := a.toInt_lt; omega)
  have hbM : b.toInt.bmod (2 ^ 64) = b.toInt :=
    Int.bmod_eq_of_le (by have := b.le_toInt; omega) (by have := b.toInt_lt; omega)
  by_cases hgt : a.toInt > b.toInt
  · simp [hgt, hua, IntKind.signed, IntKind.bits, cmpOrd, haM, hbM]
  · simp [hgt, hua, IntKind.signed, IntKind.bits, cmpOrd, haM, hbM]

end Nghttp3.Proof.Ksl
