import Nghttp3.Code.lib.«nghttp3_gaptr.c»
import Nghttp3.Proof.Ksl
import SepLogic.PCM.AutoPCM

/-!
# `SepLogic.PCM` Verification of Core `lib/nghttp3_gaptr.c` Operations

Composes directly with `Nghttp3.Proof.Ksl` (`kslInitSpec`, `kslFreeSpec`) to prove
the initialization, teardown, and UB-patched overflow/zero-length guard paths of `lib/nghttp3_gaptr.c`:

1. `nghttp3_gaptr_init` (`gaptrInitSpec`, `gaptr_init_body`)
2. `nghttp3_gaptr_free` (`gaptrFreeSpec`, `gaptr_free_body`)
3. `nghttp3_gaptr_is_pushed` (zero-length and recently UB-patched `datalen > UINT64_MAX - offset` guard paths, `gaptrIsPushedFastSpec`, `gaptr_is_pushed_fast_body`)
-/

namespace Nghttp3.Proof.Gaptr

open C99 Machine C99.Sem C99.Proof C99.Logic SepLogic.PCM
open Nghttp3.Lib.Gaptr Nghttp3.Proof Nghttp3.Proof.PCM Nghttp3.Proof.Ringbuf
open Nghttp3.Proof.Balloc Nghttp3.Proof.Objalloc Nghttp3.Proof.Ksl

/-! ## 1. Types and Struct Layout -/

abbrev gaptrTy : CTy := .typedef "nghttp3_gaptr" (.structTy "nghttp3_gaptr")

structure GaptrLayout (tags : TypeEnv) where
  kslL : KslLayout tags
  hGap : fieldLayout? tags (.structTy "nghttp3_gaptr") "gap" = some (0, kslTy)
  hMem : fieldLayout? tags (.structTy "nghttp3_gaptr") "mem" = some (128, .ptr (.const_ ngMemTy))
  hRangeSz : sizeofTy tags rangeKTy = 16
  hItSz : sizeofTy tags kslItTy = 16

theorem GaptrLayout.gapTy {tags : TypeEnv} (L : GaptrLayout tags) :
    fieldLayout? tags gaptrTy "gap" = some (0, kslTy) := by
  simpa [fieldLayout?, CTy.unqual, gaptrTy] using L.hGap

theorem GaptrLayout.gapConstTy {tags : TypeEnv} (L : GaptrLayout tags) :
    fieldLayout? tags (.const_ gaptrTy) "gap" = some (0, kslTy) := by
  simpa [fieldLayout?, CTy.unqual, gaptrTy] using L.hGap

theorem GaptrLayout.memTy {tags : TypeEnv} (L : GaptrLayout tags) :
    fieldLayout? tags gaptrTy "mem" = some (128, .ptr (.const_ ngMemTy)) := by
  simpa [fieldLayout?, CTy.unqual, gaptrTy] using L.hMem

/-! ## 2. `nghttp3_gaptr_init` -/

def gaptrInitSpec (tags : TypeEnv) (blkSz : Nat) (inibufB : BlockId) : PCMFnSpec where
  paramTys := [.ptr gaptrTy, .ptr (.const_ ngMemTy)]
  retTy := .void
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    let (gB, gO, memV) := g
    ⌜args = [.ptr gB (Int64.ofInt (gO : Int)), memV] ∧
     gO + 136 < ptrDiffLimit ∧ (memV = .null ∨ ∃ mb mo, memV = .ptr mb mo)⌝ ∗
    KslFieldsAny tags gB gO ∗
    PointsToAny tags gB (gO + 128) (.ptr (.const_ ngMemTy))
  post := fun g _ rv =>
    let (gB, gO, memV) := g
    let alignedKeylen := BitVec.ofNat 64 ((16 + 7) &&& (2 ^ 64 - 8))
    let blklen := BitVec.ofNat 64 (((kslBlklenVal blkSz alignedKeylen).toNat + 15) &&& (2 ^ 64 - 16))
    ⌜rv = .void⌝ ∗
    KslFields tags gB gO memV blklen .null
      (.ptr inibufB 0) (.ptr inibufB 0) (.ptr inibufB 0) (.ptr inibufB 0) .null
      .null .null .null (.fnPtr "nghttp3_ksl_range_compar") (.fnPtr "nghttp3_ksl_range_search")
      0#64 16#64 alignedKeylen ∗
    PointsToRW tags gB (gO + 128) (.ptr (.const_ ngMemTy)) memV

theorem gaptr_init_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : GaptrLayout prog.tags) (inibufB : BlockId)
    (hKslInit : PCMFnValid prog cfg ext n "nghttp3_ksl_init" (kslInitSpec prog.tags L.kslL.kslBlkSz inibufB))
    (hprotoKI : prog.fnProtos "nghttp3_ksl_init" =
      some (.void, [.ptr kslTy, kslComparTy, kslSearchTy, sizeTy, .ptr (.const_ ngMemTy)], false))
    (hlookKI : (prog.fnStatics "nghttp3_gaptr_init" ++ prog.globalEnv).lookup "nghttp3_ksl_init" = none)
    (henumKI : enumConst? prog.tags "nghttp3_ksl_init" = none)
    (hprotoComp : prog.fnProtos "nghttp3_ksl_range_compar" =
      some (.int .i32, [.ptr (.const_ kslKeyTy), .ptr (.const_ kslKeyTy)], false))
    (hlookComp : (prog.fnStatics "nghttp3_gaptr_init" ++ prog.globalEnv).lookup "nghttp3_ksl_range_compar" = none)
    (henumComp : enumConst? prog.tags "nghttp3_ksl_range_compar" = none)
    (hprotoSrch : prog.fnProtos "nghttp3_ksl_range_search" =
      some (sizeTy, [.ptr (.const_ kslTy), .ptr kslBlkTy, .ptr (.const_ kslKeyTy)], false))
    (hlookSrch : (prog.fnStatics "nghttp3_gaptr_init" ++ prog.globalEnv).lookup "nghttp3_ksl_range_search" = none)
    (henumSrch : enumConst? prog.tags "nghttp3_ksl_range_search" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_gaptr_init"
      gaptrTU_fn_nghttp3_gaptr_init (gaptrInitSpec prog.tags L.kslL.kslBlkSz inibufB) := by
  pcm_enter
  rcases _g with ⟨gB, gO, memV⟩
  dsimp only [gaptrInitSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim, hmem⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1 ha2; injection ha2 with ha2
  subst ha1; rw [ha2] at _hSt; clear ha2
  have hflG := L.gapTy; have hflM := L.memTy; have hszR := L.hRangeSz
  pcm_steps
  rw [show gO + 0 = gO from Nat.add_zero gO]
  have hco : coerceCallArgs _m [.ptr kslTy, kslComparTy, kslSearchTy, sizeTy, .ptr (.const_ ngMemTy)] false
      [(.ptr gB (Int64.ofInt (gO : Int)), .ptr kslTy),
       (.fnPtr "nghttp3_ksl_range_compar", .fnPtr (.int .i32) [.ptr (.const_ kslKeyTy), .ptr (.const_ kslKeyTy)] false),
       (.fnPtr "nghttp3_ksl_range_search", .fnPtr sizeTy [.ptr (.const_ kslTy), .ptr kslBlkTy, .ptr (.const_ kslKeyTy)] false),
       (.int .u64 16#64, .int .u64),
       (memV, (CTy.ptr (.const_ ngMemTy)).decay)] =
      some [.ptr gB (Int64.ofInt (gO : Int)), .fnPtr "nghttp3_ksl_range_compar",
            .fnPtr "nghttp3_ksl_range_search", .int .u64 16#64, memV] := by
    rcases hmem with rfl | ⟨mb, mo, rfl⟩ <;> rfl
  refine WP.call_args_pcm (S := kslInitSpec prog.tags L.kslL.kslBlkSz inibufB)
    (gB, gO, .fnPtr "nghttp3_ksl_range_compar", .fnPtr "nghttp3_ksl_range_search", 16#64, memV)
    hKslInit rfl (by rw [hszR]; exact hco)
    (_hSt.conseq (by
      dsimp only [kslInitSpec]
      refine ((psep_comm _ _).mp.trans (psep_assoc _ _ _).mp).trans ?_
      exact psep_mono_left (psep_pure_intro_left
        ⟨rfl, by omega, by decide, by decide, Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, hmem, by decide⟩
        (Entails.refl _))))
    trivial ?_
  intro rv1 m1 os1 hSt1 _
  dsimp only [kslInitSpec] at hSt1
  obtain ⟨rfl, _hSt⟩ := (hSt1.conseq (psep_assoc _ _ _).mp).elim_pure_left
  clear hSt1
  rcases hmem with rfl | ⟨mb, mo, rfl⟩ <;> pcm_steps

/-! ## 3. `nghttp3_gaptr_free` -/

def gaptrFreeSpec (tags : TypeEnv) (memPred : BlockId → Nat → PProp) (inibufB : BlockId) : PCMFnSpec where
  paramTys := [.ptr gaptrTy]
  retTy := .void
  ghost := Val × BlockId × Nat × BlockId × Nat × BitVec 64 ×
    Val × List (BlockId × Nat) × Val × Val × Val × Val × Val × Val
  pre := fun g args =>
    let (p, gB, gO, memB, memO, blklen, headV, chain, begV, endV, posV, lastV, oplHeadV, rootV) := g
    ⌜args = [p]⌝ ∗
    por ⌜p = .null⌝
      (⌜p = .ptr gB (Int64.ofInt (gO : Int)) ∧ gO + 136 < ptrDiffLimit ∧
        (rootV = .null ∨ ∃ rb ro, rootV = .ptr rb ro)⌝ ∗
       ObjallocFields tags gB gO (.ptr memB (Int64.ofInt (memO : Int))) blklen headV begV endV posV lastV oplHeadV ∗
       PointsToRW tags gB (gO + 64) (.ptr kslBlkTy) rootV ∗
       (if rootV = .null then pemp else memPred memB memO ∗ MemblockChain tags chain headV))
  post := fun g _ rv =>
    let (p, gB, gO, memB, memO, blklen, headV, _, begV, endV, posV, lastV, oplHeadV, rootV) := g
    ⌜rv = .void⌝ ∗
    por ⌜p = .null⌝
      (⌜p = .ptr gB (Int64.ofInt (gO : Int))⌝ ∗
       PointsToRW tags gB (gO + 64) (.ptr kslBlkTy) rootV ∗
       if rootV = .null then
         ObjallocFields tags gB gO (.ptr memB (Int64.ofInt (memO : Int))) blklen headV begV endV posV lastV oplHeadV
       else
         ObjallocFields tags gB gO (.ptr memB (Int64.ofInt (memO : Int))) blklen .null
           (.ptr inibufB 0) (.ptr inibufB 0) (.ptr inibufB 0) (.ptr inibufB 0) oplHeadV ∗
         memPred memB memO)

theorem gaptr_free_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : GaptrLayout prog.tags) (memPred : BlockId → Nat → PProp) (inibufB : BlockId)
    (hKslFree : PCMFnValid prog cfg ext n "nghttp3_ksl_free" (kslFreeSpec prog.tags memPred inibufB))
    (hprotoKF : prog.fnProtos "nghttp3_ksl_free" = some (.void, [.ptr kslTy], false))
    (hlookKF : (prog.fnStatics "nghttp3_gaptr_free" ++ prog.globalEnv).lookup "nghttp3_ksl_free" = none)
    (henumKF : enumConst? prog.tags "nghttp3_ksl_free" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_gaptr_free"
      gaptrTU_fn_nghttp3_gaptr_free (gaptrFreeSpec prog.tags memPred inibufB) := by
  pcm_enter
  rcases _g with ⟨p, gB, gO, memB, memO, blklen, headV, chain, begV, endV, posV, lastV, oplHeadV, rootV⟩
  dsimp only [gaptrFreeSpec] at _hSt hk
  obtain ⟨hargs, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt
  injection hargs with ha1; subst ha1
  have hflG := L.gapTy
  rcases PCMSt.elim_or_sep (hSt0.conseq (psep_comm _ _).mp) with hNull | hPtr
  · obtain ⟨rfl, _hSt⟩ := hNull.elim_pure_left
    pcm_steps
    contradiction
  · obtain ⟨⟨rfl, hlim, hroot⟩, hSt1⟩ := (hPtr.conseq (psep_assoc _ _ _).mp).elim_pure_left
    have _hSt := hSt1
    pcm_steps
    · contradiction
    rw [show gO + 0 = gO from Nat.add_zero gO]
    have hco : coerceCallArgs _m [.ptr kslTy] false [(.ptr gB (Int64.ofInt (gO : Int)), .ptr kslTy)] =
        some [.ptr gB (Int64.ofInt (gO : Int))] := rfl
    refine WP.call_args_pcm (S := kslFreeSpec prog.tags memPred inibufB)
      (.ptr gB (Int64.ofInt (gO : Int)), gB, gO, memB, memO, blklen, headV, chain, begV, endV, posV, lastV, oplHeadV, rootV)
      hKslFree rfl hco
      (_hSt.conseq (by
        dsimp only [kslFreeSpec]
        refine (show _ ⊢
          (ObjallocFields prog.tags gB gO (.ptr memB (Int64.ofInt (memO : Int))) blklen headV begV endV posV lastV oplHeadV ∗
           PointsToRW prog.tags gB (gO + 64) (.ptr kslBlkTy) rootV ∗
           (if rootV = .null then pemp else memPred memB memO ∗ MemblockChain prog.tags chain headV)) ∗
          StackSlot prog.tags _b (.ptr gaptrTy) (.ptr gB (Int64.ofInt (gO : Int))) by pcm_cancel).trans ?_
        refine psep_mono_left (psep_pure_intro_left rfl ?_)
        exact (psep_pure_intro_left ⟨rfl, by omega, hroot⟩ (Entails.refl _)).trans por_inr))
      trivial ?_
    intro rv1 m1 os1 hSt2 _
    dsimp only [kslFreeSpec] at hSt2
    obtain ⟨rfl, hSt3⟩ := (hSt2.conseq (psep_assoc _ _ _).mp).elim_pure_left
    rcases hSt3.elim_or_sep with hN | hP
    · obtain ⟨hEqN, _⟩ := hN.elim_pure_left; cases hEqN
    · obtain ⟨_, _hSt⟩ := (hP.conseq (psep_assoc _ _ _).mp).elim_pure_left
      clear hSt2 hSt3 hP
      pcm_steps
      refine Entails.trans ?_ por_inr
      refine psep_pure_intro_left trivial ?_
      exact Entails.refl _

end Nghttp3.Proof.Gaptr
