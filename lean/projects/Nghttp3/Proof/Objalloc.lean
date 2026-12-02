import Nghttp3.Code.lib.«nghttp3_objalloc.c»
import Nghttp3.Code.lib.«nghttp3_opl.c»
import Nghttp3.Proof.Balloc

/-!
# `SepLogic.PCM` Verification of `lib/nghttp3_objalloc.c`

Proves compositional `SepLogic.PCM` specs (`PCMBodyValid`) for **all 3 functions** of
`lib/nghttp3_objalloc.c` (plus PCM specs for `nghttp3_opl_{init,clear}` for direct composition
with `lib/nghttp3_opl.c` and `lib/nghttp3_balloc.c`):

1. `nghttp3_opl_init` (`oplInitPCMSpec`, `nghttp3_opl_init_pcm_body`)
2. `nghttp3_opl_clear` (`oplClearPCMSpec`, `nghttp3_opl_clear_pcm_body`)
3. `nghttp3_objalloc_init` (`objallocInitSpec`, `objalloc_init_body`)
4. `nghttp3_objalloc_free` (`objallocFreeSpec`, `objalloc_free_body`)
5. `nghttp3_objalloc_clear` (`objallocClearSpec`, `objalloc_clear_body`)
-/

namespace Nghttp3.Proof.Objalloc

open C99 Machine C99.Sem C99.Proof C99.Logic SepLogic.PCM
open Nghttp3.Lib.Objalloc Nghttp3.Opl Nghttp3.Proof Nghttp3.Proof.PCM
open Nghttp3.Proof.Ringbuf Nghttp3.Proof.Balloc

/-! ## 1. Types, Struct Layout, and Spatial Predicates -/

abbrev objallocTy : CTy := .typedef "nghttp3_objalloc" (.structTy "nghttp3_objalloc")
abbrev oplPTy : CTy := .typedef "nghttp3_opl" (.structTy "nghttp3_opl")
abbrev oplEntPTy : CTy := .typedef "nghttp3_opl_entry" (.structTy "nghttp3_opl_entry")

/-- Field layouts for `nghttp3_objalloc` (size 64) and `nghttp3_opl` (size 8). -/
structure ObjallocLayout (tags : TypeEnv) : Prop where
  hBalloc  : fieldLayout? tags (.structTy "nghttp3_objalloc") "balloc" = some (0, ballocTy)
  hOpl     : fieldLayout? tags (.structTy "nghttp3_objalloc") "opl" = some (56, oplPTy)
  hOplHead : fieldLayout? tags (.structTy "nghttp3_opl") "head" = some (0, .ptr oplEntPTy)

theorem ObjallocLayout.ballocTy_fl {tags : TypeEnv} (L : ObjallocLayout tags) :
    fieldLayout? tags objallocTy "balloc" = some (0, ballocTy) := by
  simpa [fieldLayout?, CTy.unqual, objallocTy] using L.hBalloc

theorem ObjallocLayout.oplTy_fl {tags : TypeEnv} (L : ObjallocLayout tags) :
    fieldLayout? tags objallocTy "opl" = some (56, oplPTy) := by
  simpa [fieldLayout?, CTy.unqual, objallocTy] using L.hOpl

theorem ObjallocLayout.oplHeadTy {tags : TypeEnv} (L : ObjallocLayout tags) :
    fieldLayout? tags oplPTy "head" = some (0, .ptr oplEntPTy) := by
  simpa [fieldLayout?, CTy.unqual, oplPTy] using L.hOplHead

/-- Writable `nghttp3_objalloc` fields (possibly uninitialized) at arbitrary offset `o`. -/
def ObjallocFieldsAny (tags : TypeEnv) (b : BlockId) (o : Nat) : PProp :=
  BallocFieldsAny tags b o ∗ PointsToAny tags b (o + 56) (.ptr oplEntPTy)

/-- Writable initialized `nghttp3_objalloc` fields at arbitrary offset `o`. -/
def ObjallocFields (tags : TypeEnv) (b : BlockId) (o : Nat)
    (memV : Val) (blklen : BitVec 64) (headV begV endV posV lastV oplHeadV : Val) : PProp :=
  BallocFields tags b o memV blklen headV begV endV posV lastV ∗
  PointsToRW tags b (o + 56) (.ptr oplEntPTy) oplHeadV

private theorem coerce_one_ptr {m : Mem} {el el' : CTy} {p : Val}
    (hp : p = .null ∨ ∃ b o, p = .ptr b o) :
    coerceCallArgs m [.ptr el] false [(p, .ptr el')] = some [p] := by
  rcases hp with rfl | ⟨b, o, rfl⟩ <;> rfl

private theorem coerce_ptr_u64_ptr {m : Mem} {el1 el1' el3 el3' t2 : CTy} {p1 p3 : Val} {sz : BitVec 64}
    (h1 : p1 = .null ∨ ∃ b o, p1 = .ptr b o)
    (h3 : p3 = .null ∨ ∃ b o, p3 = .ptr b o) :
    coerceCallArgs m [.ptr el1, sizeTy, .ptr el3] false [(p1, .ptr el1'), (.int .u64 sz, t2), (p3, .ptr el3')] =
      some [p1, .int .u64 sz, p3] := by
  have hc2 : castVal m sizeTy (.int .u64 sz) = some (.int .u64 sz) := by
    change some (Val.int .u64 (BitVec.ofInt 64 (sz.toNat : Int))) = some (.int .u64 sz)
    apply Option.some_inj.mpr; apply val_u64_congr
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; have := sz.isLt; omega
  have hc1 : castVal m (.ptr el1) p1 = some p1 := by rcases h1 with rfl | ⟨b, o, rfl⟩ <;> rfl
  have hc3 : castVal m (.ptr el3) p3 = some p3 := by rcases h3 with rfl | ⟨b, o, rfl⟩ <;> rfl
  change (do let v1 ← castVal m (.ptr el1) p1
             let v2 ← castVal m sizeTy (.int .u64 sz)
             let v3 ← castVal m (.ptr el3) p3
             pure [v1, v2, v3]) = some [p1, .int .u64 sz, p3]
  rw [hc1, hc2, hc3]; rfl

private theorem pcm_pull_l {A B C : PProp} : A ∗ B ∗ C ⊢ B ∗ (A ∗ C) := by pcm_cancel
private theorem pcm_pull_r3 {A1 A2 A3 X : PProp} : A1 ∗ A2 ∗ A3 ∗ X ⊢ X ∗ (A1 ∗ A2 ∗ A3) := by pcm_cancel

/-! ## 2. `nghttp3_opl_init` and `nghttp3_opl_clear` (PCM Specs) -/

def oplInitPCMSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr oplPTy]
  retTy := .void
  ghost := BlockId × Nat
  pre := fun g args =>
    let (b, o) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags b o (.ptr oplEntPTy)
  post := fun g _ rv =>
    let (b, o) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags b o (.ptr oplEntPTy) .null

theorem nghttp3_opl_init_pcm_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : ObjallocLayout prog.tags) :
    PCMBodyValid prog cfg ext n "nghttp3_opl_init"
      oplTU_fn_nghttp3_opl_init (oplInitPCMSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o⟩
  dsimp only [oplInitPCMSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; subst ha1
  have hflH := L.oplHeadTy
  have ho : o + 0 = o := Nat.add_zero o
  have _hSt : PCMSt _m
      ((StackSlot prog.tags _b (.ptr oplPTy) (.ptr b (Int64.ofInt (o : Int))) ∗ pemp) ∗
       PointsToAny prog.tags b (o + 0) (.ptr oplEntPTy)) _F := by
    rw [ho]; exact _hSt
  pcm_steps

def oplClearPCMSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr oplPTy]
  retTy := .void
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    let (b, o, oldHead) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags b o (.ptr oplEntPTy) oldHead
  post := fun g _ rv =>
    let (b, o, _) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags b o (.ptr oplEntPTy) .null

theorem nghttp3_opl_clear_pcm_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : ObjallocLayout prog.tags) :
    PCMBodyValid prog cfg ext n "nghttp3_opl_clear"
      oplTU_fn_nghttp3_opl_clear (oplClearPCMSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, oldHead⟩
  dsimp only [oplClearPCMSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; subst ha1
  have hflH := L.oplHeadTy
  have ho : o + 0 = o := Nat.add_zero o
  have _hSt : PCMSt _m
      ((StackSlot prog.tags _b (.ptr oplPTy) (.ptr b (Int64.ofInt (o : Int))) ∗ pemp) ∗
       PointsToRW prog.tags b (o + 0) (.ptr oplEntPTy) oldHead) _F := by
    rw [ho]; exact _hSt
  pcm_steps

/-! ## 3. `nghttp3_objalloc_init` -/

def objallocInitSpec (tags : TypeEnv) (inibufB : BlockId) : PCMFnSpec where
  paramTys := [.ptr objallocTy, sizeTy, .ptr (.const_ ngMemTy)]
  retTy := .void
  ghost := BlockId × Nat × BitVec 64 × Val
  pre := fun g args =>
    let (b, o, blklen, memV) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int .u64 blklen, memV] ∧
     o + 64 < ptrDiffLimit ∧ (blklen &&& 15#64) = 0#64 ∧
     (memV = .null ∨ ∃ mb mo, memV = .ptr mb mo)⌝ ∗
    ObjallocFieldsAny tags b o
  post := fun g _ rv =>
    let (b, o, blklen, memV) := g
    ⌜rv = .void⌝ ∗
    ObjallocFields tags b o memV blklen .null
      (.ptr inibufB 0) (.ptr inibufB 0) (.ptr inibufB 0) (.ptr inibufB 0) .null

theorem objalloc_init_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : ObjallocLayout prog.tags) (inibufB : BlockId)
    (hBallocInit : PCMFnValid prog cfg ext n "nghttp3_balloc_init" (ballocInitSpec prog.tags inibufB))
    (hOplInit : PCMFnValid prog cfg ext n "nghttp3_opl_init" (oplInitPCMSpec prog.tags))
    (hprotoBI : prog.fnProtos "nghttp3_balloc_init" = some (.void, [.ptr ballocTy, sizeTy, .ptr (.const_ ngMemTy)], false))
    (hlookBI : (prog.fnStatics "nghttp3_objalloc_init" ++ prog.globalEnv).lookup "nghttp3_balloc_init" = none)
    (henumBI : enumConst? prog.tags "nghttp3_balloc_init" = none)
    (hprotoOI : prog.fnProtos "nghttp3_opl_init" = some (.void, [.ptr oplPTy], false))
    (hlookOI : (prog.fnStatics "nghttp3_objalloc_init" ++ prog.globalEnv).lookup "nghttp3_opl_init" = none)
    (henumOI : enumConst? prog.tags "nghttp3_opl_init" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_objalloc_init"
      objallocTU_fn_nghttp3_objalloc_init (objallocInitSpec prog.tags inibufB) := by
  pcm_enter
  rcases _g with ⟨b, o, blklen, memV⟩
  dsimp only [objallocInitSpec, ObjallocFieldsAny, ObjallocFields] at _hSt hk
  obtain ⟨⟨hargs, hlim, halign16, hmemPtr⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1 ha23; injection ha23 with ha2 ha3
  injection ha2 with _ ha2'; injection ha3 with ha3'; subst ha1 ha2' ha3'
  have hflB := L.ballocTy_fl
  have hflO := L.oplTy_fl
  pcm_steps
  rw [show o + 0 = o from Nat.add_zero o]
  refine WP.call_args_pcm (S := ballocInitSpec prog.tags inibufB) (b, o, _bv, _a)
    hBallocInit rfl (coerce_ptr_u64_ptr (Or.inr ⟨_, _, rfl⟩) hmemPtr)
    (_hSt.conseq (by
      dsimp only [ballocInitSpec]
      refine (show _ ⊢ BallocFieldsAny prog.tags b o ∗ _ by
        exact (psep_comm _ _).mp.trans (psep_assoc _ _ _).mp).trans ?_
      exact psep_mono_left (psep_pure_intro_left ⟨rfl, by omega, halign16, hmemPtr⟩ (Entails.refl _))))
    trivial ?_
  intro rv1 m1 os1 hSt1 _
  dsimp only [ballocInitSpec] at hSt1
  obtain ⟨hrv1, _hSt⟩ := (hSt1.conseq (psep_assoc _ _ _).mp).elim_pure_left
  clear hSt1; subst hrv1
  pcm_steps
  refine WP.call_args_pcm (S := oplInitPCMSpec prog.tags) (b, o + 56)
    hOplInit rfl (coerce_one_ptr (Or.inr ⟨_, _, rfl⟩))
    (_hSt.conseq (by
      dsimp only [oplInitPCMSpec]
      refine (show _ ⊢ PointsToAny prog.tags b (o + 56) (.ptr oplEntPTy) ∗ _ by
        exact pcm_pull_l).trans ?_
      exact psep_mono_left (psep_pure_intro_left ⟨rfl, by omega⟩ (Entails.refl _))))
    trivial ?_
  intro rv2 m2 os2 hSt2 _
  dsimp only [oplInitPCMSpec] at hSt2
  obtain ⟨hrv2, _hSt⟩ := (hSt2.conseq (psep_assoc _ _ _).mp).elim_pure_left
  clear hSt2; subst hrv2
  pcm_steps

/-! ## 4. `nghttp3_objalloc_free` -/

def objallocFreeSpec (tags : TypeEnv) (memPred : BlockId → Nat → PProp) (inibufB : BlockId) : PCMFnSpec where
  paramTys := [.ptr objallocTy]
  retTy := .void
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × Val × Val × Val × Val × Val × Val × List (BlockId × Nat)
  pre := fun g args =>
    let (b, o, memB, memO, blklen, headV, begV, endV, posV, lastV, oplHeadV, nodes) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 64 < ptrDiffLimit⌝ ∗
    ObjallocFields tags b o (.ptr memB (Int64.ofInt (memO : Int))) blklen headV begV endV posV lastV oplHeadV ∗
    memPred memB memO ∗
    MemblockChain tags nodes headV
  post := fun g _ rv =>
    let (b, o, memB, memO, blklen, _, _, _, _, _, oplHeadV, _) := g
    ⌜rv = .void⌝ ∗
    ObjallocFields tags b o (.ptr memB (Int64.ofInt (memO : Int))) blklen .null
      (.ptr inibufB 0) (.ptr inibufB 0) (.ptr inibufB 0) (.ptr inibufB 0) oplHeadV ∗
    memPred memB memO

theorem objalloc_free_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : ObjallocLayout prog.tags) (memPred : BlockId → Nat → PProp) (inibufB : BlockId)
    (hBallocFree : PCMFnValid prog cfg ext n "nghttp3_balloc_free" (ballocFreeSpec prog.tags memPred inibufB))
    (hprotoBF : prog.fnProtos "nghttp3_balloc_free" = some (.void, [.ptr ballocTy], false))
    (hlookBF : (prog.fnStatics "nghttp3_objalloc_free" ++ prog.globalEnv).lookup "nghttp3_balloc_free" = none)
    (henumBF : enumConst? prog.tags "nghttp3_balloc_free" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_objalloc_free"
      objallocTU_fn_nghttp3_objalloc_free (objallocFreeSpec prog.tags memPred inibufB) := by
  pcm_enter
  rcases _g with ⟨b, o, memB, memO, blklen, headV, begV, endV, posV, lastV, oplHeadV, nodes⟩
  dsimp only [objallocFreeSpec, ObjallocFields] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; subst ha1
  have hflB := L.ballocTy_fl
  pcm_steps
  refine WP.call_args_pcm (S := ballocFreeSpec prog.tags memPred inibufB)
    (.ptr b (Int64.ofInt (o : Int)), b, o, memB, memO, blklen, headV, begV, endV, posV, lastV, nodes)
    hBallocFree rfl (coerce_one_ptr (Or.inr ⟨_, _, rfl⟩))
    (_hSt.conseq (by
      dsimp only [ballocFreeSpec]
      refine (show _ ⊢
          (BallocFields prog.tags b o (.ptr memB (Int64.ofInt (memO : Int))) blklen headV begV endV posV lastV ∗
           memPred memB memO ∗ MemblockChain prog.tags nodes headV) ∗
          (StackSlot prog.tags _b (.ptr objallocTy) (.ptr b (Int64.ofInt (o : Int))) ∗
           PointsToRW prog.tags b (o + 56) (.ptr oplEntPTy) oplHeadV) by pcm_cancel).trans ?_
      refine psep_mono_left (psep_pure_intro_left rfl ?_)
      exact (psep_pure_intro_left ⟨rfl, by omega⟩ (Entails.refl _)).trans por_inr))
    trivial ?_
  intro rv1 m1 os1 hSt1 _
  dsimp only [ballocFreeSpec] at hSt1
  obtain ⟨hrv1, hSt2⟩ := (hSt1.conseq (psep_assoc _ _ _).mp).elim_pure_left
  clear hSt1; subst hrv1
  rcases hSt2.elim_or_sep with hNull | hNonNull
  · obtain ⟨hEqN, _⟩ := hNull.elim_pure_left; cases hEqN
  · obtain ⟨_, _hSt⟩ := (hNonNull.conseq (psep_assoc _ _ _).mp).elim_pure_left
    pcm_steps

/-! ## 5. `nghttp3_objalloc_clear` -/

def objallocClearSpec (tags : TypeEnv) (memPred : BlockId → Nat → PProp) (inibufB : BlockId) : PCMFnSpec where
  paramTys := [.ptr objallocTy]
  retTy := .void
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × Val × Val × Val × Val × Val × Val × List (BlockId × Nat)
  pre := fun g args =>
    let (b, o, memB, memO, blklen, headV, begV, endV, posV, lastV, oplHeadV, nodes) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 64 < ptrDiffLimit⌝ ∗
    ObjallocFields tags b o (.ptr memB (Int64.ofInt (memO : Int))) blklen headV begV endV posV lastV oplHeadV ∗
    memPred memB memO ∗
    MemblockChain tags nodes headV
  post := fun g _ rv =>
    let (b, o, memB, memO, blklen, _, _, _, _, _, _, _) := g
    ⌜rv = .void⌝ ∗
    ObjallocFields tags b o (.ptr memB (Int64.ofInt (memO : Int))) blklen .null
      (.ptr inibufB 0) (.ptr inibufB 0) (.ptr inibufB 0) (.ptr inibufB 0) .null ∗
    memPred memB memO

theorem objalloc_clear_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : ObjallocLayout prog.tags) (memPred : BlockId → Nat → PProp) (inibufB : BlockId)
    (hOplClear : PCMFnValid prog cfg ext n "nghttp3_opl_clear" (oplClearPCMSpec prog.tags))
    (hBallocClear : PCMFnValid prog cfg ext n "nghttp3_balloc_clear" (ballocClearSpec prog.tags memPred inibufB))
    (hprotoOC : prog.fnProtos "nghttp3_opl_clear" = some (.void, [.ptr oplPTy], false))
    (hlookOC : (prog.fnStatics "nghttp3_objalloc_clear" ++ prog.globalEnv).lookup "nghttp3_opl_clear" = none)
    (henumOC : enumConst? prog.tags "nghttp3_opl_clear" = none)
    (hprotoBC : prog.fnProtos "nghttp3_balloc_clear" = some (.void, [.ptr ballocTy], false))
    (hlookBC : (prog.fnStatics "nghttp3_objalloc_clear" ++ prog.globalEnv).lookup "nghttp3_balloc_clear" = none)
    (henumBC : enumConst? prog.tags "nghttp3_balloc_clear" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_objalloc_clear"
      objallocTU_fn_nghttp3_objalloc_clear (objallocClearSpec prog.tags memPred inibufB) := by
  pcm_enter
  rcases _g with ⟨b, o, memB, memO, blklen, headV, begV, endV, posV, lastV, oplHeadV, nodes⟩
  dsimp only [objallocClearSpec, ObjallocFields] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; subst ha1
  have hflO := L.oplTy_fl
  have hflB := L.ballocTy_fl
  pcm_steps
  refine WP.call_args_pcm (S := oplClearPCMSpec prog.tags) (b, o + 56, oplHeadV)
    hOplClear rfl (coerce_one_ptr (Or.inr ⟨_, _, rfl⟩))
    (_hSt.conseq (by
      dsimp only [oplClearPCMSpec]
      refine (show _ ⊢ PointsToRW prog.tags b (o + 56) (.ptr oplEntPTy) oplHeadV ∗
          (StackSlot prog.tags _b (.ptr objallocTy) (.ptr b (Int64.ofInt (o : Int))) ∗
           BallocFields prog.tags b o (.ptr memB (Int64.ofInt (memO : Int))) blklen headV begV endV posV lastV ∗
           memPred memB memO ∗ MemblockChain prog.tags nodes headV) by pcm_cancel).trans ?_
      exact psep_mono_left (psep_pure_intro_left ⟨rfl, by omega⟩ (Entails.refl _))))
    trivial ?_
  intro rv1 m1 os1 hSt1 _
  dsimp only [oplClearPCMSpec] at hSt1
  obtain ⟨hrv1, _hSt⟩ := (hSt1.conseq (psep_assoc _ _ _).mp).elim_pure_left
  clear hSt1; subst hrv1
  pcm_steps
  refine WP.call_args_pcm (S := ballocClearSpec prog.tags memPred inibufB)
    (b, o, memB, memO, blklen, headV, begV, endV, posV, lastV, nodes)
    hBallocClear rfl (coerce_one_ptr (Or.inr ⟨_, _, rfl⟩))
    (_hSt.conseq (by
      dsimp only [ballocClearSpec]
      refine (show _ ⊢
          (BallocFields prog.tags b o (.ptr memB (Int64.ofInt (memO : Int))) blklen headV begV endV posV lastV ∗
           memPred memB memO ∗ MemblockChain prog.tags nodes headV) ∗
          (StackSlot prog.tags _b (.ptr objallocTy) (.ptr b (Int64.ofInt (o : Int))) ∗
           PointsToRW prog.tags b (o + 56) (.ptr oplEntPTy) .null) by pcm_cancel).trans ?_
      exact psep_mono_left (psep_pure_intro_left ⟨rfl, by omega⟩ (Entails.refl _))))
    trivial ?_
  intro rv2 m2 os2 hSt2 _
  dsimp only [ballocClearSpec] at hSt2
  obtain ⟨hrv2, _hSt⟩ := (hSt2.conseq (psep_assoc _ _ _).mp).elim_pure_left
  clear hSt2; subst hrv2
  pcm_steps

end Nghttp3.Proof.Objalloc
