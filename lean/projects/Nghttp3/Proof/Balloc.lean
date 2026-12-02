import Nghttp3.Code.lib.«nghttp3_balloc.c»
import Nghttp3.Code.lib.«nghttp3_buf.c»
import Nghttp3.Proof.RingbufAlloc
import SepLogic.PCM.AutoPCM

/-!
# `SepLogic.PCM` Verification of `lib/nghttp3_balloc.c`

Proves compositional `SepLogic.PCM` specs (`PCMBodyValid`) for the allocator lifecycle
operations of `lib/nghttp3_balloc.c` (plus a PCM spec for `nghttp3_buf_init` for direct
composition with `lib/nghttp3_buf.c`):

1. `nghttp3_buf_init` (`bufInitSpec`, `nghttp3_buf_init_body`)
2. `nghttp3_balloc_init` (`ballocInitSpec`, `balloc_init_body`)
3. `nghttp3_balloc_clear` (`ballocClearSpec`, `balloc_clear_loop`, `balloc_clear_body`)
4. `nghttp3_balloc_free` (`ballocFreeSpec`, `balloc_free_body`)
-/

namespace Nghttp3.Proof.Balloc

open C99 Machine C99.Sem C99.Proof C99.Logic SepLogic.PCM
open Nghttp3.Lib.Balloc Nghttp3.Buf Nghttp3.Proof Nghttp3.Proof.PCM Nghttp3.Proof.Ringbuf

/-! ## 1. Types, Struct Layouts, and Spatial Predicates -/

abbrev ballocTy : CTy := .typedef "nghttp3_balloc" (.structTy "nghttp3_balloc")
abbrev memblockHdTy : CTy := .typedef "nghttp3_memblock_hd" (.structTy "nghttp3_memblock_hd")
abbrev bufBTy : CTy := .typedef "nghttp3_buf" (.structTy "nghttp3_buf")

/-- Field layouts for `nghttp3_buf`, `nghttp3_memblock_hd`, and `nghttp3_balloc`. -/
structure BallocLayout (tags : TypeEnv) : Prop where
  hMem     : fieldLayout? tags (.structTy "nghttp3_balloc") "mem" = some (0, .ptr (.const_ ngMemTy))
  hBlklen  : fieldLayout? tags (.structTy "nghttp3_balloc") "blklen" = some (8, sizeTy)
  hHead    : fieldLayout? tags (.structTy "nghttp3_balloc") "head" = some (16, .ptr memblockHdTy)
  hBuf     : fieldLayout? tags (.structTy "nghttp3_balloc") "buf" = some (24, bufBTy)
  hNext    : fieldLayout? tags (.structTy "nghttp3_memblock_hd") "next" = some (0, .ptr memblockHdTy)
  hBufBeg  : fieldLayout? tags (.structTy "nghttp3_buf") "begin" = some (0, .ptr u8rTy)
  hBufEnd  : fieldLayout? tags (.structTy "nghttp3_buf") "end" = some (8, .ptr u8rTy)
  hBufPos  : fieldLayout? tags (.structTy "nghttp3_buf") "pos" = some (16, .ptr u8rTy)
  hBufLast : fieldLayout? tags (.structTy "nghttp3_buf") "last" = some (24, .ptr u8rTy)

theorem BallocLayout.memTy {tags : TypeEnv} (L : BallocLayout tags) :
    fieldLayout? tags ballocTy "mem" = some (0, .ptr (.const_ ngMemTy)) := by
  simpa [fieldLayout?, CTy.unqual, ballocTy] using L.hMem

theorem BallocLayout.blklenTy {tags : TypeEnv} (L : BallocLayout tags) :
    fieldLayout? tags ballocTy "blklen" = some (8, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, ballocTy] using L.hBlklen

theorem BallocLayout.headTy {tags : TypeEnv} (L : BallocLayout tags) :
    fieldLayout? tags ballocTy "head" = some (16, .ptr memblockHdTy) := by
  simpa [fieldLayout?, CTy.unqual, ballocTy] using L.hHead

theorem BallocLayout.bufTy {tags : TypeEnv} (L : BallocLayout tags) :
    fieldLayout? tags ballocTy "buf" = some (24, bufBTy) := by
  simpa [fieldLayout?, CTy.unqual, ballocTy] using L.hBuf

theorem BallocLayout.nextTy {tags : TypeEnv} (L : BallocLayout tags) :
    fieldLayout? tags memblockHdTy "next" = some (0, .ptr memblockHdTy) := by
  simpa [fieldLayout?, CTy.unqual, memblockHdTy] using L.hNext

theorem BallocLayout.bufBegTy {tags : TypeEnv} (L : BallocLayout tags) :
    fieldLayout? tags bufBTy "begin" = some (0, .ptr u8rTy) := by
  simpa [fieldLayout?, CTy.unqual, bufBTy] using L.hBufBeg

theorem BallocLayout.bufEndTy {tags : TypeEnv} (L : BallocLayout tags) :
    fieldLayout? tags bufBTy "end" = some (8, .ptr u8rTy) := by
  simpa [fieldLayout?, CTy.unqual, bufBTy] using L.hBufEnd

theorem BallocLayout.bufPosTy {tags : TypeEnv} (L : BallocLayout tags) :
    fieldLayout? tags bufBTy "pos" = some (16, .ptr u8rTy) := by
  simpa [fieldLayout?, CTy.unqual, bufBTy] using L.hBufPos

theorem BallocLayout.bufLastTy {tags : TypeEnv} (L : BallocLayout tags) :
    fieldLayout? tags bufBTy "last" = some (24, .ptr u8rTy) := by
  simpa [fieldLayout?, CTy.unqual, bufBTy] using L.hBufLast

/-- Writable 4-field `nghttp3_buf` at arbitrary offset `o` (possibly uninitialized). -/
def BufFieldsAny (tags : TypeEnv) (b : BlockId) (o : Nat) : PProp :=
  PointsToAny tags b (o + 0) (.ptr u8rTy) ∗
  PointsToAny tags b (o + 8) (.ptr u8rTy) ∗
  PointsToAny tags b (o + 16) (.ptr u8rTy) ∗
  PointsToAny tags b (o + 24) (.ptr u8rTy)

/-- Writable initialized 4-field `nghttp3_buf` at arbitrary offset `o`. -/
def BufFields (tags : TypeEnv) (b : BlockId) (o : Nat)
    (begV endV posV lastV : Val) : PProp :=
  PointsToRW tags b (o + 0) (.ptr u8rTy) begV ∗
  PointsToRW tags b (o + 8) (.ptr u8rTy) endV ∗
  PointsToRW tags b (o + 16) (.ptr u8rTy) posV ∗
  PointsToRW tags b (o + 24) (.ptr u8rTy) lastV

theorem BufFields.to_any {tags : TypeEnv} {b : BlockId} {o : Nat} {v1 v2 v3 v4 : Val} :
    BufFields tags b o v1 v2 v3 v4 ⊢ BufFieldsAny tags b o := by
  unfold BufFields BufFieldsAny
  exact psep_mono PointsToRW.to_pointsToAny
    (psep_mono PointsToRW.to_pointsToAny
      (psep_mono PointsToRW.to_pointsToAny PointsToRW.to_pointsToAny))

/-- Writable `nghttp3_balloc` fields (possibly uninitialized) at arbitrary offset `o`. -/
def BallocFieldsAny (tags : TypeEnv) (b : BlockId) (o : Nat) : PProp :=
  PointsToAny tags b (o + 0) (.ptr (.const_ ngMemTy)) ∗
  PointsToAny tags b (o + 8) sizeTy ∗
  PointsToAny tags b (o + 16) (.ptr memblockHdTy) ∗
  BufFieldsAny tags b (o + 24)

/-- Writable initialized `nghttp3_balloc` fields at arbitrary offset `o`. -/
def BallocFields (tags : TypeEnv) (b : BlockId) (o : Nat)
    (memV : Val) (blklen : BitVec 64) (headV begV endV posV lastV : Val) : PProp :=
  PointsToRW tags b (o + 0) (.ptr (.const_ ngMemTy)) memV ∗
  PointsToRW tags b (o + 8) sizeTy (.int .u64 blklen) ∗
  PointsToRW tags b (o + 16) (.ptr memblockHdTy) headV ∗
  BufFields tags b (o + 24) begV endV posV lastV

/-- Spatial ownership of an acyclic singly-linked chain of heap-allocated `nghttp3_memblock_hd`
blocks starting at `headV`. Separating conjunction (`∗`) enforces disjointness automatically. -/
def MemblockChain (tags : TypeEnv) : List (BlockId × Nat) → Val → PProp
  | [], p => ⌜p = .null⌝
  | (hb, hsz) :: rest, p =>
      ⌜p = .ptr hb 0 ∧ 8 ≤ hsz ∧ hsz < ptrDiffLimit⌝ ∗
      Dealloc hb hsz .heap ∗
      pexists fun nextV =>
        PointsToRW tags hb 0 (.ptr memblockHdTy) nextV ∗
        Uninit hb 8 (hsz - 8) ∗
        MemblockChain tags rest nextV

/-! ## 2. Small Helpers -/

private theorem elim_pure_right {m : Mem} {R : PProp} {P : Prop} {F : Heaplet}
    (hs : PCMSt m (R ∗ ⌜P⌝) F) : P ∧ PCMSt m R F :=
  (hs.conseq (psep_comm _ _).mp).elim_pure_left

private theorem elim_or_right {m : Mem} {R P Q : PProp} {F : Heaplet}
    (hs : PCMSt m (R ∗ por P Q) F) : PCMSt m (R ∗ P) F ∨ PCMSt m (R ∗ Q) F := by
  obtain ⟨h, ⟨h1, h2, hc, rfl, hR, hPQ⟩, hcF, hv⟩ := hs
  rcases hPQ with hP | hQ
  · exact Or.inl ⟨_, ⟨h1, h2, hc, rfl, hR, hP⟩, hcF, hv⟩
  · exact Or.inr ⟨_, ⟨h1, h2, hc, rfl, hR, hQ⟩, hcF, hv⟩

private theorem elim_exists_right {α : Type} {m : Mem} {R : PProp} {P : α → PProp} {F : Heaplet}
    (hs : PCMSt m (R ∗ pexists P) F) : ∃ x, PCMSt m (R ∗ P x) F := by
  obtain ⟨h, ⟨h1, h2, hc, rfl, hR, x, hPx⟩, hcF, hv⟩ := hs
  exact ⟨x, _, ⟨h1, h2, hc, rfl, hR, hPx⟩, hcF, hv⟩

private theorem pointsToRW_ptr_to_uninit {tags : TypeEnv} {b o : Nat} {el : CTy} {v : Val} :
    PointsToRW tags b o (.ptr el) v ⊢ pexists fun bm => BlockInfo b bm ∗ Uninit b o 8 := by
  have hsz : sizeofTy tags (.ptr el) = 8 := by unfold sizeofTy sizeofAux; rfl
  refine PointsToRW.to_pointsToAny.trans ?_
  unfold PointsToAny
  refine pexists_elim fun bm => ppure_sep_left fun _ => ?_
  refine pexists_intro bm ?_
  rw [hsz]; exact Entails.refl _

private theorem memblock_hd_to_uninit {tags : TypeEnv} {hb hsz : Nat} {v : Val} (h8 : 8 ≤ hsz) :
    PointsToRW tags hb 0 (.ptr memblockHdTy) v ∗ Uninit hb 8 (hsz - 8) ⊢
      pexists fun bm => BlockInfo hb bm ∗ Uninit hb 0 hsz := by
  calc PointsToRW tags hb 0 (.ptr memblockHdTy) v ∗ Uninit hb 8 (hsz - 8)
      ⊢ (pexists fun bm => BlockInfo hb bm ∗ Uninit hb 0 8) ∗ Uninit hb (0 + 8) (hsz - 8) :=
        psep_mono_left pointsToRW_ptr_to_uninit
    _ ⊢ pexists fun bm => (BlockInfo hb bm ∗ Uninit hb 0 8) ∗ Uninit hb (0 + 8) (hsz - 8) :=
        (psep_exists_left _ _).mp
    _ ⊢ pexists fun bm => BlockInfo hb bm ∗ Uninit hb 0 hsz := by
        refine pexists_elim fun bm => pexists_intro bm ?_
        refine (psep_assoc _ _ _).mp.trans (psep_mono_right ?_)
        refine (Uninit_add hb 0 8 (hsz - 8)).mpr.trans ?_
        rw [Nat.add_sub_of_le h8]; exact Entails.refl _

private theorem coerce_one_ptr {m : Mem} {el el' : CTy} {p : Val}
    (hp : p = .null ∨ ∃ b o, p = .ptr b o) :
    coerceCallArgs m [.ptr el] false [(p, .ptr el')] = some [p] := by
  rcases hp with rfl | ⟨b, o, rfl⟩ <;> rfl

private theorem coerce_two_ptrs {m : Mem} {el1 el1' el2 el2' : CTy} {p1 p2 : Val}
    (h1 : p1 = .null ∨ ∃ b o, p1 = .ptr b o)
    (h2 : p2 = .null ∨ ∃ b o, p2 = .ptr b o) :
    coerceCallArgs m [.ptr el1, .ptr el2] false [(p1, .ptr el1'), (p2, .ptr el2')] = some [p1, p2] := by
  rcases h1 with rfl | ⟨b1, o1, rfl⟩ <;> rcases h2 with rfl | ⟨b2, o2, rfl⟩ <;> rfl

private theorem pcm_pull_r6 {A1 A2 A3 A4 A5 A6 X : PProp} :
    A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ X ⊢ X ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6) := by pcm_cancel

private theorem pcm_pull_r7 {A1 A2 A3 A4 A5 A6 A7 X : PProp} :
    A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ X ⊢ X ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7) := by pcm_cancel

private theorem bv64_and15_eq0_contra {a : BitVec 64} (h : a &&& 15#64 = 0#64) :
    (if cmpOrd .eq
      (if ((IntKind.u64.usualArith IntKind.u32).usualArith IntKind.i32).signed = true then
        (BitVec.ofInt ((IntKind.u64.usualArith IntKind.u32).usualArith IntKind.i32).bits
          (if (IntKind.u64.usualArith IntKind.u32).signed = true then
            (BitVec.ofInt (IntKind.u64.usualArith IntKind.u32).bits
              (if IntKind.u64.signed = true then a.toInt else ↑a.toNat) &&&
             BitVec.ofInt (IntKind.u64.usualArith IntKind.u32).bits
              (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 15).toInt
               else ↑(BitVec.ofInt IntKind.u32.bits 15).toNat)).toInt
           else
            ↑(BitVec.ofInt (IntKind.u64.usualArith IntKind.u32).bits
              (if IntKind.u64.signed = true then a.toInt else ↑a.toNat) &&&
             BitVec.ofInt (IntKind.u64.usualArith IntKind.u32).bits
              (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 15).toInt
               else ↑(BitVec.ofInt IntKind.u32.bits 15).toNat)).toNat)).toInt
       else
        ↑(BitVec.ofInt ((IntKind.u64.usualArith IntKind.u32).usualArith IntKind.i32).bits
          (if (IntKind.u64.usualArith IntKind.u32).signed = true then
            (BitVec.ofInt (IntKind.u64.usualArith IntKind.u32).bits
              (if IntKind.u64.signed = true then a.toInt else ↑a.toNat) &&&
             BitVec.ofInt (IntKind.u64.usualArith IntKind.u32).bits
              (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 15).toInt
               else ↑(BitVec.ofInt IntKind.u32.bits 15).toNat)).toInt
           else
            ↑(BitVec.ofInt (IntKind.u64.usualArith IntKind.u32).bits
              (if IntKind.u64.signed = true then a.toInt else ↑a.toNat) &&&
             BitVec.ofInt (IntKind.u64.usualArith IntKind.u32).bits
              (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 15).toInt
               else ↑(BitVec.ofInt IntKind.u32.bits 15).toNat)).toNat)).toNat)
      (if ((IntKind.u64.usualArith IntKind.u32).usualArith IntKind.i32).signed = true then
        (BitVec.ofInt ((IntKind.u64.usualArith IntKind.u32).usualArith IntKind.i32).bits
          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt
           else ↑(BitVec.ofInt IntKind.i32.bits 0).toNat)).toInt
       else
        ↑(BitVec.ofInt ((IntKind.u64.usualArith IntKind.u32).usualArith IntKind.i32).bits
          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt
           else ↑(BitVec.ofInt IntKind.i32.bits 0).toNat)).toNat) = true
     then (1 : BitVec 32) else 0) ≠ 0 := by
  have ha : BitVec.ofInt 64 (a.toNat : Int) = a := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; have := a.isLt; omega
  have h15 : BitVec.ofInt 64 ((BitVec.ofInt 32 15).toNat : Int) = 15#64 := rfl
  have h0 : BitVec.ofInt 64 (BitVec.ofInt 32 0).toInt = 0#64 := rfl
  change (if (((BitVec.ofInt 64 ((BitVec.ofInt 64 (a.toNat : Int) &&&
      BitVec.ofInt 64 ((BitVec.ofInt 32 15).toNat : Int)).toNat : Int)).toNat : Int) ==
      ((BitVec.ofInt 64 (BitVec.ofInt 32 0).toInt).toNat : Int)) = true then (1 : BitVec 32) else 0) ≠ 0
  rw [ha, h15, h, h0]
  decide

/-! ## 3. `nghttp3_buf_init` (PCM Spec for Direct Composition) -/

def bufInitSpec (tags : TypeEnv) (inibufB : BlockId) : PCMFnSpec where
  paramTys := [.ptr bufBTy]
  retTy := .void
  ghost := BlockId × Nat
  pre := fun g args =>
    let (b, o) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 32 < ptrDiffLimit⌝ ∗
    BufFieldsAny tags b o
  post := fun g _ rv =>
    let (b, o) := g
    ⌜rv = .void⌝ ∗
    BufFields tags b o (.ptr inibufB 0) (.ptr inibufB 0) (.ptr inibufB 0) (.ptr inibufB 0)

theorem nghttp3_buf_init_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : BallocLayout prog.tags) (inibufB : BlockId)
    (hlookInibuf : (prog.fnStatics "nghttp3_buf_init" ++ prog.globalEnv).lookup "inibuf" =
      some (inibufB, .const_ u8rTy)) :
    PCMBodyValid prog cfg ext n "nghttp3_buf_init"
      bufTU_fn_nghttp3_buf_init (bufInitSpec prog.tags inibufB) := by
  pcm_enter
  rcases _g with ⟨b, o⟩
  dsimp only [bufInitSpec, BufFieldsAny, BufFields] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1; subst ha1
  have hflBeg := L.bufBegTy
  have hflEnd := L.bufEndTy
  have hflPos := L.bufPosTy
  have hflLast := L.bufLastTy
  pcm_steps

/-! ## 4. `nghttp3_balloc_init` -/

def ballocInitSpec (tags : TypeEnv) (inibufB : BlockId) : PCMFnSpec where
  paramTys := [.ptr ballocTy, sizeTy, .ptr (.const_ ngMemTy)]
  retTy := .void
  ghost := BlockId × Nat × BitVec 64 × Val
  pre := fun g args =>
    let (b, o, blklen, memV) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int .u64 blklen, memV] ∧
     o + 56 < ptrDiffLimit ∧ (blklen &&& 15#64) = 0#64 ∧
     (memV = .null ∨ ∃ mb mo, memV = .ptr mb mo)⌝ ∗
    BallocFieldsAny tags b o
  post := fun g _ rv =>
    let (b, o, blklen, memV) := g
    ⌜rv = .void⌝ ∗
    BallocFields tags b o memV blklen .null
      (.ptr inibufB 0) (.ptr inibufB 0) (.ptr inibufB 0) (.ptr inibufB 0)

theorem balloc_init_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : BallocLayout prog.tags) (inibufB : BlockId)
    (hBufInit : PCMFnValid prog cfg ext n "nghttp3_buf_init" (bufInitSpec prog.tags inibufB))
    (hprotoBufInit : prog.fnProtos "nghttp3_buf_init" = some (.void, [.ptr bufBTy], false))
    (hlookBufInit : (prog.fnStatics "nghttp3_balloc_init" ++ prog.globalEnv).lookup "nghttp3_buf_init" = none)
    (henumBufInit : enumConst? prog.tags "nghttp3_buf_init" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_balloc_init"
      ballocTU_fn_nghttp3_balloc_init (ballocInitSpec prog.tags inibufB) := by
  pcm_enter
  rcases _g with ⟨b, o, blklen, memV⟩
  dsimp only [ballocInitSpec, BallocFieldsAny, BallocFields] at _hSt hk
  obtain ⟨⟨hargs, hlim, halign16, hmemPtr⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt
  have _hSt := hSt0
  injection hargs with ha1 ha23; injection ha23 with ha2 ha3
  injection ha2 with _ ha2'; injection ha3 with ha3'; subst ha1 ha2' ha3'
  have hflMem := L.memTy
  have hflBlklen := L.blklenTy
  have hflHead := L.headTy
  have hflBuf := L.bufTy
  pcm_steps
  · refine WP.call_args_pcm (S := bufInitSpec prog.tags inibufB) (b, o + 24)
      hBufInit rfl (coerce_one_ptr (Or.inr ⟨_, _, rfl⟩))
      (_hSt.conseq (by
        dsimp only [bufInitSpec]
        exact pcm_pull_r6.trans (psep_mono_left (psep_pure_intro_left ⟨rfl, by omega⟩ (Entails.refl _)))))
      trivial ?_
    intro rvB m1 os1 hSt1 _
    dsimp only [bufInitSpec] at hSt1
    obtain ⟨hrvB, _hSt⟩ := (hSt1.conseq (psep_assoc _ _ _).mp).elim_pure_left
    clear hSt1; subst hrvB
    pcm_steps
  · exact absurd (by assumption) (bv64_and15_eq0_contra halign16)

/-! ## 5. `nghttp3_balloc_clear` -/

private def ballocClearBody : CStmt :=
  .block [
    .expr (.assign .eq (.var "next") (.arrow (.var "p") "next")),
    .expr (.call (.var "nghttp3_mem_free") [.arrow (.var "balloc") "mem", .var "p"])
  ]

private theorem wp_forCond_ptr {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {bX : BlockId} {el : CTy} {v : Val} {stp? : Option CExpr} {body : CStmt}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hlook : env.lookup x = some (bX, .ptr el))
    (hs : PCMSt m (StackSlot prog.tags bX (.ptr el) v ∗ R) F)
    (hv : v = .null ∨ ∃ bp op, v = .ptr bp op)
    (hNull : v = .null → WP prog cfg ext n (.running (.stmt .nop) env blks m os k) Φ)
    (hPtr : ∀ bp op, v = .ptr bp op →
      WP prog cfg ext n (.running (.stmt body) env blks m os (.loop (some (.var x)) stp? body false k)) Φ) :
    WP prog cfg ext n
      (.running (.expr (.eval .rval (.var x) []) (.forCond (.var x) stp? body) []) env blks m os k) Φ := by
  have hread : readPlace prog.tags m [] .rval bX 0 (.ptr el) = some (.rval v (.ptr el)) := by
    have hr := PCMSt.read_stackSlot rfl hs
    unfold readPlace
    simp only [CTy.unqual, CTy.decay, hr, Option.map_some, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind]
  refine WP.of_exprPure (by dsimp only [stepExprPure]; rw [hlook]; dsimp only; rw [hread]; rfl) ?_
  rcases hv with rfl | ⟨bp, op, rfl⟩
  · refine WP.of_det (by dsimp only [stepDet, isTruthy]; rfl) (hNull rfl)
  · refine WP.of_det (by dsimp only [stepDet, isTruthy]; rfl) (hPtr bp op rfl)

private theorem balloc_clear_loop {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : BallocLayout prog.tags) (memPred : BlockId → Nat → PProp)
    (hFreeValid : PCMFnValid prog cfg ext n "nghttp3_mem_free" (ngMemFreeSpec memPred))
    (hprotoFree : prog.fnProtos "nghttp3_mem_free" = some (.void, [.ptr (.const_ ngMemTy), .ptr .void], false))
    (henumFree : enumConst? prog.tags "nghttp3_mem_free" = none)
    {bB bP bN ballocB memB : BlockId} {ballocO memO : Nat}
    {envRest : Env} {blks : List BlockId} {k : Cont} {R : PProp} {F : Heaplet}
    {Φ : Val → Mem → OSState → Prop}
    (hlim : ballocO + 56 < ptrDiffLimit)
    (hFreeRest : ∀ (s : String), s = "nghttp3_mem_free" →
      envRest.lookup s = none) :
    ∀ (nodes : List (BlockId × Nat)) (pV : Val) (nextSlot : PProp) (m : Mem) (os : OSState),
      (nextSlot = StackSlotUninit prog.tags bN (.ptr memblockHdTy) ∨
        ∃ nv, nextSlot = StackSlot prog.tags bN (.ptr memblockHdTy) nv) →
      PCMSt m
        (StackSlot prog.tags bB (.ptr ballocTy) (.ptr ballocB (Int64.ofInt (ballocO : Int))) ∗
         StackSlot prog.tags bP (.ptr memblockHdTy) pV ∗
         nextSlot ∗
         PointsToRW prog.tags ballocB (ballocO + 0) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
         memPred memB memO ∗
         MemblockChain prog.tags nodes pV ∗ R) F →
      (∀ m' os' nextSlot',
        (nextSlot' = StackSlotUninit prog.tags bN (.ptr memblockHdTy) ∨
          ∃ nv, nextSlot' = StackSlot prog.tags bN (.ptr memblockHdTy) nv) →
        PCMSt m'
          (StackSlot prog.tags bB (.ptr ballocTy) (.ptr ballocB (Int64.ofInt (ballocO : Int))) ∗
           StackSlot prog.tags bP (.ptr memblockHdTy) .null ∗
           nextSlot' ∗
           PointsToRW prog.tags ballocB (ballocO + 0) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
           memPred memB memO ∗ R) F →
        WP prog cfg ext n
          (.running (.stmt .nop)
            (("next", bN, .ptr memblockHdTy) :: ("p", bP, .ptr memblockHdTy) :: ("balloc", bB, .ptr ballocTy) :: envRest)
            blks m' os' k) Φ) →
      WP prog cfg ext n
        (.running (.expr (.eval .rval (.var "p") [])
            (.forCond (.var "p") (some (.assign .eq (.var "p") (.var "next"))) ballocClearBody) [])
          (("next", bN, .ptr memblockHdTy) :: ("p", bP, .ptr memblockHdTy) :: ("balloc", bB, .ptr ballocTy) :: envRest)
          blks m os k) Φ := by
  intro nodes
  induction nodes with
  | nil =>
    intro pV nextSlot m os hns _hSt hDone
    unfold MemblockChain at _hSt
    obtain ⟨hpNull, _hSt⟩ := (_hSt.conseq (by
      show _ ⊢ ⌜pV = .null⌝ ∗
        (StackSlot prog.tags bB (.ptr ballocTy) (.ptr ballocB (Int64.ofInt (ballocO : Int))) ∗
         StackSlot prog.tags bP (.ptr memblockHdTy) pV ∗
         nextSlot ∗
         PointsToRW prog.tags ballocB (ballocO + 0) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
         memPred memB memO ∗ R)
      pcm_cancel)).elim_pure_left
    subst hpNull
    refine wp_forCond_ptr (x := "p") (bX := bP) (el := memblockHdTy) (v := .null) rfl
      (_hSt.conseq (show _ ⊢ StackSlot prog.tags bP (.ptr memblockHdTy) .null ∗
        (StackSlot prog.tags bB (.ptr ballocTy) (.ptr ballocB (Int64.ofInt (ballocO : Int))) ∗
         nextSlot ∗
         PointsToRW prog.tags ballocB (ballocO + 0) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
         memPred memB memO ∗ R) by pcm_cancel)) (Or.inl rfl)
      (fun _ => hDone m os nextSlot hns _hSt)
      (fun _ _ h => by cases h)
  | cons hd rest ih =>
    rcases hd with ⟨hb, hsz⟩
    intro pV nextSlot m os hns _hSt hDone
    unfold MemblockChain at _hSt
    obtain ⟨⟨hpPtr, h8, hszLim⟩, _hSt⟩ := (_hSt.conseq (by
      show _ ⊢ ⌜pV = .ptr hb 0 ∧ 8 ≤ hsz ∧ hsz < ptrDiffLimit⌝ ∗
        (Dealloc hb hsz .heap ∗
         (pexists fun nextV => PointsToRW prog.tags hb 0 (.ptr memblockHdTy) nextV ∗
            Uninit hb 8 (hsz - 8) ∗ MemblockChain prog.tags rest nextV) ∗
         StackSlot prog.tags bB (.ptr ballocTy) (.ptr ballocB (Int64.ofInt (ballocO : Int))) ∗
         StackSlot prog.tags bP (.ptr memblockHdTy) pV ∗
         nextSlot ∗
         PointsToRW prog.tags ballocB (ballocO + 0) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
         memPred memB memO ∗ R)
      pcm_cancel)).elim_pure_left
    subst hpPtr
    obtain ⟨nextV, _hSt⟩ := elim_exists_right (_hSt.conseq (by
      show _ ⊢
        (Dealloc hb hsz .heap ∗
         StackSlot prog.tags bB (.ptr ballocTy) (.ptr ballocB (Int64.ofInt (ballocO : Int))) ∗
         StackSlot prog.tags bP (.ptr memblockHdTy) (.ptr hb 0) ∗
         nextSlot ∗
         PointsToRW prog.tags ballocB (ballocO + 0) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
         memPred memB memO ∗ R) ∗
        (pexists fun nextV => PointsToRW prog.tags hb 0 (.ptr memblockHdTy) nextV ∗
            Uninit hb 8 (hsz - 8) ∗ MemblockChain prog.tags rest nextV)
      pcm_cancel))
    refine wp_forCond_ptr (x := "p") (bX := bP) (el := memblockHdTy) (v := .ptr hb 0) rfl
      (_hSt.conseq (show _ ⊢ StackSlot prog.tags bP (.ptr memblockHdTy) (.ptr hb 0) ∗
        (Dealloc hb hsz .heap ∗
         StackSlot prog.tags bB (.ptr ballocTy) (.ptr ballocB (Int64.ofInt (ballocO : Int))) ∗
         nextSlot ∗
         PointsToRW prog.tags ballocB (ballocO + 0) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
         memPred memB memO ∗ R ∗
         PointsToRW prog.tags hb 0 (.ptr memblockHdTy) nextV ∗
         Uninit hb 8 (hsz - 8) ∗ MemblockChain prog.tags rest nextV) by pcm_cancel)) (Or.inr ⟨hb, 0, rfl⟩)
      (fun h => by cases h) fun _ _ _ => ?_
    have hflNext := L.nextTy
    have hflMem := L.memTy
    have h0lim : (0 : Nat) < ptrDiffLimit := by rw [ptrDiffLimit_val]; decide
    have hlookF : envRest.lookup "nghttp3_mem_free" = none := hFreeRest "nghttp3_mem_free" rfl
    have stepBody : ∀ (m0 : Mem) (os0 : OSState),
        Canon .ptr nextV →
        PCMSt m0
          (StackSlot prog.tags bB (.ptr ballocTy) (.ptr ballocB (Int64.ofInt (ballocO : Int))) ∗
           StackSlot prog.tags bP (.ptr memblockHdTy) (.ptr hb 0) ∗
           StackSlot prog.tags bN (.ptr memblockHdTy) nextV ∗
           PointsToRW prog.tags ballocB (ballocO + 0) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
           memPred memB memO ∗
           Dealloc hb hsz .heap ∗
           PointsToRW prog.tags hb 0 (.ptr memblockHdTy) nextV ∗
           Uninit hb 8 (hsz - 8) ∗
           MemblockChain prog.tags rest nextV ∗ R) F →
        WP prog cfg ext n
          (.running (.expr (.ret (.rval (.ptr hb 0) (.ptr memblockHdTy))
              [.callArgF "nghttp3_mem_free" (.fnPtr .void [.ptr (.const_ ngMemTy), .ptr .void] false)
                [(.ptr memB (Int64.ofInt (memO : Int)), .ptr (.const_ ngMemTy))] []]) .discard [])
            (("next", bN, .ptr memblockHdTy) :: ("p", bP, .ptr memblockHdTy) :: ("balloc", bB, .ptr ballocTy) :: envRest)
            [] m0 os0
            (.stmts []
              (.blockEnd
                (("next", bN, .ptr memblockHdTy) :: ("p", bP, .ptr memblockHdTy) :: ("balloc", bB, .ptr ballocTy) :: envRest)
                blks
                (.loop (some (.var "p")) (some (.assign .eq (.var "p") (.var "next"))) ballocClearBody false k)))) Φ := by
      intro m0 os0 _hcanNext hStB
      obtain ⟨bmHb, hStB1⟩ := elim_exists_right (hStB.conseq (by
        refine (show _ ⊢
            (StackSlot prog.tags bB (.ptr ballocTy) (.ptr ballocB (Int64.ofInt (ballocO : Int))) ∗
             StackSlot prog.tags bP (.ptr memblockHdTy) (.ptr hb 0) ∗
             StackSlot prog.tags bN (.ptr memblockHdTy) nextV ∗
             PointsToRW prog.tags ballocB (ballocO + 0) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
             memPred memB memO ∗ Dealloc hb hsz .heap ∗ MemblockChain prog.tags rest nextV ∗ R) ∗
            (PointsToRW prog.tags hb 0 (.ptr memblockHdTy) nextV ∗ Uninit hb 8 (hsz - 8)) by pcm_cancel).trans ?_
        exact psep_mono_right (memblock_hd_to_uninit h8)))
      refine WP.call_args_pcm (S := ngMemFreeSpec memPred) (memB, memO, .ptr hb 0, hb, hsz)
        hFreeValid rfl (coerce_two_ptrs (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩))
        (hStB1.conseq (by
          dsimp only [ngMemFreeSpec]
          refine (show _ ⊢ (memPred memB memO ∗ (Dealloc hb hsz .heap ∗ Uninit hb 0 hsz)) ∗
              (StackSlot prog.tags bB (.ptr ballocTy) (.ptr ballocB (Int64.ofInt (ballocO : Int))) ∗
               StackSlot prog.tags bP (.ptr memblockHdTy) (.ptr hb 0) ∗
               StackSlot prog.tags bN (.ptr memblockHdTy) nextV ∗
               PointsToRW prog.tags ballocB (ballocO + 0) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
               MemblockChain prog.tags rest nextV ∗ R ∗ BlockInfo hb bmHb) by pcm_cancel).trans ?_
          refine psep_mono_left (psep_pure_intro_left rfl (psep_mono_right ?_))
          exact (psep_pure_intro_left rfl (Entails.refl _)).trans por_inr))
        trivial ?_
      intro rvF m1 os1 hSt1 _
      dsimp only [ngMemFreeSpec] at hSt1
      obtain ⟨hrvF, hSt2⟩ := (hSt1.conseq (psep_assoc _ _ _).mp).elim_pure_left
      clear hSt1; subst hrvF
      have _hSt := (hSt2.conseq (by
        show _ ⊢
          (memPred memB memO ∗
           StackSlot prog.tags bB (.ptr ballocTy) (.ptr ballocB (Int64.ofInt (ballocO : Int))) ∗
           StackSlot prog.tags bP (.ptr memblockHdTy) (.ptr hb 0) ∗
           StackSlot prog.tags bN (.ptr memblockHdTy) nextV ∗
           PointsToRW prog.tags ballocB (ballocO + 0) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
           MemblockChain prog.tags rest nextV ∗ R) ∗ BlockInfo hb bmHb
        pcm_cancel)).drop_right
      pcm_steps
      dsimp only [loopNext]
      pcm_steps
      exact ih nextV (StackSlot prog.tags bN (.ptr memblockHdTy) nextV) _ os1
        (Or.inr ⟨nextV, rfl⟩) (_hSt.conseq (by pcm_cancel)) hDone
    rcases hns with rfl | ⟨nv0, rfl⟩
    · pcm_steps
      exact stepBody _ os (by assumption) (_hSt.conseq (by pcm_cancel))
    · pcm_steps
      exact stepBody _ os (by assumption) (_hSt.conseq (by pcm_cancel))

def ballocClearSpec (tags : TypeEnv) (memPred : BlockId → Nat → PProp) (inibufB : BlockId) : PCMFnSpec where
  paramTys := [.ptr ballocTy]
  retTy := .void
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × Val × Val × Val × Val × Val × List (BlockId × Nat)
  pre := fun g args =>
    let (b, o, memB, memO, blklen, headV, begV, endV, posV, lastV, nodes) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 56 < ptrDiffLimit⌝ ∗
    BallocFields tags b o (.ptr memB (Int64.ofInt (memO : Int))) blklen headV begV endV posV lastV ∗
    memPred memB memO ∗
    MemblockChain tags nodes headV
  post := fun g _ rv =>
    let (b, o, memB, memO, blklen, _, _, _, _, _, _) := g
    ⌜rv = .void⌝ ∗
    BallocFields tags b o (.ptr memB (Int64.ofInt (memO : Int))) blklen .null
      (.ptr inibufB 0) (.ptr inibufB 0) (.ptr inibufB 0) (.ptr inibufB 0) ∗
    memPred memB memO

theorem balloc_clear_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : BallocLayout prog.tags) (memPred : BlockId → Nat → PProp) (inibufB : BlockId)
    (hFreeValid : PCMFnValid prog cfg ext n "nghttp3_mem_free" (ngMemFreeSpec memPred))
    (hBufInit : PCMFnValid prog cfg ext n "nghttp3_buf_init" (bufInitSpec prog.tags inibufB))
    (hprotoFree : prog.fnProtos "nghttp3_mem_free" = some (.void, [.ptr (.const_ ngMemTy), .ptr .void], false))
    (hlookFree : (prog.fnStatics "nghttp3_balloc_clear" ++ prog.globalEnv).lookup "nghttp3_mem_free" = none)
    (henumFree : enumConst? prog.tags "nghttp3_mem_free" = none)
    (hprotoBufInit : prog.fnProtos "nghttp3_buf_init" = some (.void, [.ptr bufBTy], false))
    (hlookBufInit : (prog.fnStatics "nghttp3_balloc_clear" ++ prog.globalEnv).lookup "nghttp3_buf_init" = none)
    (henumBufInit : enumConst? prog.tags "nghttp3_buf_init" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_balloc_clear"
      ballocTU_fn_nghttp3_balloc_clear (ballocClearSpec prog.tags memPred inibufB) := by
  pcm_enter
  rcases _g with ⟨b, o, memB, memO, blklen, headV, begV, endV, posV, lastV, nodes⟩
  dsimp only [ballocClearSpec, BallocFields] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1; subst ha1
  have hflHead := L.headTy
  have hflBuf := L.bufTy
  pcm_steps
  refine balloc_clear_loop
    (ballocB := b) (ballocO := o) (memB := memB) (memO := memO)
    (R := PointsToRW prog.tags b (o + 8) sizeTy (.int .u64 blklen) ∗
      PointsToRW prog.tags b (o + 16) (.ptr memblockHdTy) headV ∗
      BufFields prog.tags b (o + 24) begV endV posV lastV)
    L memPred hFreeValid hprotoFree henumFree hlim
    (fun s hs => by subst hs; exact hlookFree)
    nodes headV (StackSlotUninit prog.tags _ (.ptr memblockHdTy)) _ _os
    (Or.inl rfl) (_hSt.conseq (by pcm_cancel)) ?_
  intro m1 os1 nextSlot' hns' hSt1
  rcases hns' with rfl | ⟨nv', rfl⟩
  · have _hSt := hSt1
    pcm_steps
    refine WP.call_args_pcm (S := bufInitSpec prog.tags inibufB) (b, o + 24)
      hBufInit rfl (coerce_one_ptr (Or.inr ⟨_, _, rfl⟩))
      (_hSt.conseq (by
        dsimp only [bufInitSpec]
        exact pcm_pull_r7.trans (psep_mono_left (psep_pure_intro_left ⟨rfl, by omega⟩ BufFields.to_any))))
      trivial ?_
    intro rvB m2 os2 hSt2 _
    dsimp only [bufInitSpec] at hSt2
    obtain ⟨hrvB, _hSt⟩ := (hSt2.conseq (psep_assoc _ _ _).mp).elim_pure_left
    clear hSt2; subst hrvB
    pcm_steps
  · have _hSt := hSt1
    pcm_steps
    refine WP.call_args_pcm (S := bufInitSpec prog.tags inibufB) (b, o + 24)
      hBufInit rfl (coerce_one_ptr (Or.inr ⟨_, _, rfl⟩))
      (_hSt.conseq (by
        dsimp only [bufInitSpec]
        exact pcm_pull_r7.trans (psep_mono_left (psep_pure_intro_left ⟨rfl, by omega⟩ BufFields.to_any))))
      trivial ?_
    intro rvB m2 os2 hSt2 _
    dsimp only [bufInitSpec] at hSt2
    obtain ⟨hrvB, _hSt⟩ := (hSt2.conseq (psep_assoc _ _ _).mp).elim_pure_left
    clear hSt2; subst hrvB
    pcm_steps

/-! ## 6. `nghttp3_balloc_free` -/

def ballocFreeSpec (tags : TypeEnv) (memPred : BlockId → Nat → PProp) (inibufB : BlockId) : PCMFnSpec where
  paramTys := [.ptr ballocTy]
  retTy := .void
  ghost := Val × BlockId × Nat × BlockId × Nat × BitVec 64 × Val × Val × Val × Val × Val × List (BlockId × Nat)
  pre := fun g args =>
    let (ballocV, b, o, memB, memO, blklen, headV, begV, endV, posV, lastV, nodes) := g
    ⌜args = [ballocV]⌝ ∗
    por ⌜ballocV = .null⌝
      (⌜ballocV = .ptr b (Int64.ofInt (o : Int)) ∧ o + 56 < ptrDiffLimit⌝ ∗
       BallocFields tags b o (.ptr memB (Int64.ofInt (memO : Int))) blklen headV begV endV posV lastV ∗
       memPred memB memO ∗
       MemblockChain tags nodes headV)
  post := fun g _ rv =>
    let (ballocV, b, o, memB, memO, blklen, _, _, _, _, _, _) := g
    ⌜rv = .void⌝ ∗
    por ⌜ballocV = .null⌝
      (⌜ballocV = .ptr b (Int64.ofInt (o : Int))⌝ ∗
       BallocFields tags b o (.ptr memB (Int64.ofInt (memO : Int))) blklen .null
         (.ptr inibufB 0) (.ptr inibufB 0) (.ptr inibufB 0) (.ptr inibufB 0) ∗
       memPred memB memO)

theorem balloc_free_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (memPred : BlockId → Nat → PProp) (inibufB : BlockId)
    (hClearValid : PCMFnValid prog cfg ext n "nghttp3_balloc_clear" (ballocClearSpec prog.tags memPred inibufB))
    (hprotoClear : prog.fnProtos "nghttp3_balloc_clear" = some (.void, [.ptr ballocTy], false))
    (hlookClear : (prog.fnStatics "nghttp3_balloc_free" ++ prog.globalEnv).lookup "nghttp3_balloc_clear" = none)
    (henumClear : enumConst? prog.tags "nghttp3_balloc_clear" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_balloc_free"
      ballocTU_fn_nghttp3_balloc_free (ballocFreeSpec prog.tags memPred inibufB) := by
  pcm_enter
  rcases _g with ⟨ballocV, b, o, memB, memO, blklen, headV, begV, endV, posV, lastV, nodes⟩
  dsimp only [ballocFreeSpec] at _hSt hk
  obtain ⟨hargs, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1; subst ha1
  rcases elim_or_right _hSt with hNull | hNonNull
  · obtain ⟨hEqN, hSt0⟩ := elim_pure_right hNull
    clear _hSt hNull; subst hEqN
    have _hSt := hSt0
    pcm_steps
    contradiction
  · obtain ⟨⟨hEqP, hlim⟩, hSt0⟩ := hNonNull.elim_pure_sep_right
    clear _hSt hNonNull; subst hEqP
    have _hSt := hSt0
    pcm_steps
    · contradiction
    refine WP.call_args_pcm (S := ballocClearSpec prog.tags memPred inibufB)
      (b, o, memB, memO, blklen, headV, begV, endV, posV, lastV, nodes)
      hClearValid rfl (coerce_one_ptr (Or.inr ⟨_, _, rfl⟩))
      (_hSt.conseq (by
        dsimp only [ballocClearSpec]
        refine (show _ ⊢
            (BallocFields prog.tags b o (.ptr memB (Int64.ofInt (memO : Int))) blklen headV begV endV posV lastV ∗
             memPred memB memO ∗ MemblockChain prog.tags nodes headV) ∗
            StackSlot prog.tags _b (.ptr ballocTy) (.ptr b (Int64.ofInt (o : Int))) by pcm_cancel).trans ?_
        exact psep_mono_left (psep_pure_intro_left ⟨rfl, hlim⟩ (Entails.refl _))))
      trivial ?_
    intro rvC m1 os1 hSt1 _
    dsimp only [ballocClearSpec] at hSt1
    obtain ⟨hrvC, _hSt⟩ := (hSt1.conseq (psep_assoc _ _ _).mp).elim_pure_left
    clear hSt1; subst hrvC
    pcm_steps
    refine Entails.trans ?_ por_inr
    refine psep_pure_intro_left trivial ?_
    pcm_cancel

end Nghttp3.Proof.Balloc
