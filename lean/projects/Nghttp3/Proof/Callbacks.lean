import Nghttp3.Proof.PCMHelpers
import Nghttp3.Proof.LoopFreeTerm
import SepLogic.PCM.AutoPCM

/-!
# Full `SepLogic.PCM` Verification of `lib/nghttp3_callbacks.c`

Proves **all 4 functions** of `lib/nghttp3_callbacks.c` against arbitrary-offset, byte-granular
`SepLogic.PCM` specifications:

1. `nghttp3_callbackslen_version` (exact ABI byte lengths `120` / `144` / `152` / `160` for V1..V4)
2. `callbacks_copy` (static helper: V1..V3 `memcpy`)
3. `nghttp3_callbacks_convert_to_old` (V1..V3 downgrade copy)
4. `nghttp3_callbacks_convert_to_latest` (V4 passthrough + V1..V3 zero-fill & copy upgrade)
-/

namespace Nghttp3.Proof.Callbacks

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM
open Nghttp3.Spec Nghttp3.Lib.Callbacks Nghttp3.Proof Nghttp3.Proof.PCM Nghttp3.Proof.LoopFreeTerm

private abbrev sizeTy := CTy.typedef "size_t" (.int .u64)

private theorem int32_eq_of_toInt {x : BitVec 32} {k : Int} (h : x.toInt = k) :
    x = BitVec.ofInt 32 k := by
  rw [← h]; exact BitVec.ofInt_toInt.symm

/-- Effective byte length of `struct nghttp3_callbacks` for ABI versions 1..4. -/
def callbacksLen : Int → Nat | 1 => 120 | 2 => 144 | 3 => 152 | 4 => 160 | _ => 0

private theorem wp_switch_drop {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {bv : BitVec IntKind.i32.bits} {ss : List CStmt} (idx : Nat) {mods : ModSet} {env : Env}
    {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (ht : findSwitchTarget bv.toInt (.block ss) = some (.block (.nop :: ss.drop idx)))
    (hk : WP prog cfg ext n (.running (.stmt (.block (.nop :: ss.drop idx))) env blks m os (.switchCont k)) Φ) :
    WP prog cfg ext n (.running (.expr (.ret (.rval (.int .i32 bv) (.int .i32)) []) (.switchScrut (.block ss)) mods) env blks m os k) Φ :=
  WP.of_det (by unfold stepDet valAsInt?; simp only [Option.bind, Option.map, IntKind.signed, ↓reduceIte, ht]) hk

private theorem castVal_u64_id (m : Mem) (ty : CTy) (hu : ty.unqual = .int .u64) (v : BitVec 64) :
    castVal m ty (.int .u64 v) = some (.int .u64 v) := by
  unfold castVal; rw [hu]
  simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, IntKind.signed, ofIntCast, Bool.false_eq_true,
    ↓reduceIte, Option.some.injEq]
  congr 1; apply BitVec.eq_of_toNat_eq
  simp [IntKind.bits]

private theorem freeStack_one_dealloc {m : Mem} {b : BlockId} {sz : Nat} {bm : BlockMeta}
    {P : PProp} {F : Heaplet}
    (hs : PCMSt m (Dealloc b sz .stack ∗ BlockInfo b bm ∗
      PointsToRaw b 0 Frac.full ((List.range sz).map fun _ => .undef) ∗ P) F) :
    PCMSt (m.freeStack [b]) P F := by
  have h1 : PCMSt m (Dealloc b sz .stack ∗ PointsToRaw b 0 Frac.full ((List.range sz).map fun _ => .undef) ∗ P) F :=
    (hs.conseq (by
      show Dealloc b sz .stack ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full ((List.range sz).map fun _ => .undef) ∗ P ⊢
        (Dealloc b sz .stack ∗ PointsToRaw b 0 Frac.full ((List.range sz).map fun _ => .undef) ∗ P) ∗ BlockInfo b bm
      pcm_cancel)).drop_right
  exact PCMSt.freeStack h1 (by simp)

private theorem pcmConseqRight {m : Mem} {A B C : PProp} {F : Heaplet}
    (hs : PCMSt m (A ∗ B) F) (h : B ⊢ C) : PCMSt m (C ∗ A) F :=
  hs.conseq ((psep_comm A B).mp.trans (psep_mono_left h))

private theorem pcmConseqRightSplit {m : Mem} {A B C1 C2 : PProp} {F : Heaplet}
    (hs : PCMSt m (A ∗ B) F) (h : B ⊢ C1 ∗ C2) : PCMSt m (C1 ∗ C2 ∗ A) F :=
  hs.conseq ((psep_comm A B).mp.trans ((psep_mono_left h).trans (psep_assoc _ _ _).mp))

private theorem pointsToRaw_split_prefix {b o : Nat} {q : Frac} (bs : List MemByte) (k : Nat) (hk : k ≤ bs.length) :
    PointsToRaw b o q bs ⊣⊢ PointsToRaw b o q (bs.take k) ∗ PointsToRaw b (o + k) q (bs.drop k) := by
  have h1 : bs = bs.take k ++ bs.drop k := (List.take_append_drop k bs).symm
  have hlen : (bs.take k).length = k := List.length_take_of_le hk
  conv => lhs; rw [h1]
  have h := PointsToRaw_append b o q (bs.take k) (bs.drop k)
  rwa [hlen] at h

/-! ## 1. `nghttp3_callbackslen_version` (V1..V4) -/

def callbackslenVersionSpec : PCMFnSpec where
  paramTys := [.int .i32]
  retTy := sizeTy
  ghost := BitVec 32
  pre := fun ver args =>
    ⌜args = [.int .i32 ver] ∧ ver.toInt ∈ ([1, 2, 3, 4] : List Int)⌝
  post := fun ver _ rv =>
    ⌜rv = .int .u64 (BitVec.ofNat 64 (callbacksLen ver.toInt))⌝

theorem callbackslen_version_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {tyRS tyRand tyRS2 : CTy}
    (hszC : sizeofTy prog.tags (.structTy "nghttp3_callbacks") = 160)
    (halC : alignofTy prog.tags (.structTy "nghttp3_callbacks") = 8)
    (hflRS : fieldLayout? prog.tags (.structTy "nghttp3_callbacks") "recv_settings" = some (112, tyRS))
    (hflRand : fieldLayout? prog.tags (.structTy "nghttp3_callbacks") "rand" = some (136, tyRand))
    (hflRS2 : fieldLayout? prog.tags (.structTy "nghttp3_callbacks") "recv_settings2" = some (144, tyRS2))
    (hszRS : sizeofTy prog.tags tyRS = 8)
    (hszRand : sizeofTy prog.tags tyRand = 8)
    (hszRS2 : sizeofTy prog.tags tyRS2 = 8) :
    PCMBodyValid prog cfg ext n "nghttp3_callbackslen_version"
      callbacksTU_fn_nghttp3_callbackslen_version callbackslenVersionSpec := by
  pcm_enter
  have ⟨⟨hargs, hver⟩, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  injection hargs with ha1; injection ha1 with _ ha1'
  rw [ha1'] at _hSt
  have hszT : sizeofTy prog.tags callbacksTy = 160 := by simpa [sizeofTy, sizeofAux, callbacksTy] using hszC
  have halT : alignofTy prog.tags callbacksTy = 8 := by simpa [alignofTy, alignofAux, callbacksTy] using halC
  have objectTy : ((bindingFn? prog.fnProtos callbacksTy).map Prod.snd).getD callbacksTy = callbacksTy := rfl
  have hflRST : fieldLayout? prog.tags callbacksTy "recv_settings" = some (112, tyRS) := by
    simpa [fieldLayout?, CTy.unqual, callbacksTy] using hflRS
  have hflRandT : fieldLayout? prog.tags callbacksTy "rand" = some (136, tyRand) := by
    simpa [fieldLayout?, CTy.unqual, callbacksTy] using hflRand
  have hflRS2T : fieldLayout? prog.tags callbacksTy "recv_settings2" = some (144, tyRS2) := by
    simpa [fieldLayout?, CTy.unqual, callbacksTy] using hflRS2
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have hszLt : max 1 (sizeofTy prog.tags callbacksTy) < ptrDiffLimit := by
    rw [hszT, ptrDiffLimit_val]; decide
  have halPos : 0 < max 1 (alignofTy prog.tags callbacksTy) := by rw [halT]; decide
  refine WP.of_localDecl_none rfl hszLt halPos ?_
  intro base bid m1 hba halloc
  have hSt1 := PCMSt.alloc _hSt (max 1 (sizeofTy prog.tags callbacksTy))
    (max 1 (alignofTy prog.tags callbacksTy)) .rw .stack base (fun _ => .undef) hszLt halPos hba
  rw [halloc] at hSt1; dsimp only at hSt1
  refine WP.of_det rfl ?_; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_
  pcm_step
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hver
  rcases hver with hv1 | hv2 | hv3 | hv4
  · -- V1 → 120 (case 1 at index 6 → drop 7)
    have hveq : _g = BitVec.ofInt 32 1 := int32_eq_of_toInt hv1
    subst hveq
    refine wp_switch_drop 7 rfl ?_; dsimp only [List.drop]
    refine WP.of_det rfl ?_; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_
    refine WP.of_exprPure rfl ?_
    refine WP.of_exprPure (by unfold stepExprPure; dsimp only; unfold memberPath?; rw [hflRST]; rfl) ?_
    refine WP.of_exprPure rfl ?_; refine WP.of_exprPure rfl ?_
    have htyF : exprType? prog.tags
        ((({ name := "callbacks", ty := callbacksTy } : VarDecl).name, bid, callbacksTy) ::
         ("callbacks_version", _b, .int .i32) :: (prog.fnStatics "nghttp3_callbackslen_version" ++ prog.globalEnv))
        prog.fnProtos ((CExpr.var "callbacks").member "recv_settings").paren.paren = some tyRS := by
      simp only [exprType?, List.lookup, beq_self_eq_true, objectTy, Option.bind_some, hflRST]; rfl
    refine WP.of_exprPure
      (es' := .ret (.rval (.int .u64 8#64) (.int .u64))
        [.binRhsF .add (.int .u64 (BitVec.ofNat 64 (112 + 0))) (.int .u64)])
      (by unfold stepExprPure; dsimp only; rw [htyF]; dsimp only [Option.map]; rw [hszRS]) ?_
    refine WP.of_exprPure (by
      unfold stepExprPure applyBinary evalIntBinary valAsInt?
      simp [CTy.isPtr, CTy.unqual, IntKind.promote, IntKind.rank, IntKind.usualArith, ofIntExact,
        IntKind.signed, IntKind.bits]; exact ⟨rfl, rfl, rfl⟩) ?_
    have hStParam := PCMSt.free_stackSlot (freeStack_one_dealloc hSt1)
    refine WP.of_det (by
      unfold stepDet
      simp [unwindReturn, Cont.topRetTy, CTy.isVoid, CTy.unqual, castVal_u64_id _ sizeTy rfl]; rfl) ?_
    exact hk (.int .u64 120#64) _ _ (hStParam.intro_pure_only rfl) trivial
  · -- V2 → 144 (case 2 at index 4 → drop 5)
    have hveq : _g = BitVec.ofInt 32 2 := int32_eq_of_toInt hv2
    subst hveq
    refine wp_switch_drop 5 rfl ?_; dsimp only [List.drop]
    refine WP.of_det rfl ?_; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_
    refine WP.of_exprPure rfl ?_
    refine WP.of_exprPure (by unfold stepExprPure; dsimp only; unfold memberPath?; rw [hflRandT]; rfl) ?_
    refine WP.of_exprPure rfl ?_; refine WP.of_exprPure rfl ?_
    have htyF : exprType? prog.tags
        ((({ name := "callbacks", ty := callbacksTy } : VarDecl).name, bid, callbacksTy) ::
         ("callbacks_version", _b, .int .i32) :: (prog.fnStatics "nghttp3_callbackslen_version" ++ prog.globalEnv))
        prog.fnProtos ((CExpr.var "callbacks").member "rand").paren.paren = some tyRand := by
      simp only [exprType?, List.lookup, beq_self_eq_true, objectTy, Option.bind_some, hflRandT]; rfl
    refine WP.of_exprPure
      (es' := .ret (.rval (.int .u64 8#64) (.int .u64))
        [.binRhsF .add (.int .u64 (BitVec.ofNat 64 (136 + 0))) (.int .u64)])
      (by unfold stepExprPure; dsimp only; rw [htyF]; dsimp only [Option.map]; rw [hszRand]) ?_
    refine WP.of_exprPure (by
      unfold stepExprPure applyBinary evalIntBinary valAsInt?
      simp [CTy.isPtr, CTy.unqual, IntKind.promote, IntKind.rank, IntKind.usualArith, ofIntExact,
        IntKind.signed, IntKind.bits]; exact ⟨rfl, rfl, rfl⟩) ?_
    have hStParam := PCMSt.free_stackSlot (freeStack_one_dealloc hSt1)
    refine WP.of_det (by
      unfold stepDet
      simp [unwindReturn, Cont.topRetTy, CTy.isVoid, CTy.unqual, castVal_u64_id _ sizeTy rfl]; rfl) ?_
    exact hk (.int .u64 144#64) _ _ (hStParam.intro_pure_only rfl) trivial
  · -- V3 → 152 (case 3 at index 2 → drop 3)
    have hveq : _g = BitVec.ofInt 32 3 := int32_eq_of_toInt hv3
    subst hveq
    refine wp_switch_drop 3 rfl ?_; dsimp only [List.drop]
    refine WP.of_det rfl ?_; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_
    refine WP.of_exprPure rfl ?_
    refine WP.of_exprPure (by unfold stepExprPure; dsimp only; unfold memberPath?; rw [hflRS2T]; rfl) ?_
    refine WP.of_exprPure rfl ?_; refine WP.of_exprPure rfl ?_
    have htyF : exprType? prog.tags
        ((({ name := "callbacks", ty := callbacksTy } : VarDecl).name, bid, callbacksTy) ::
         ("callbacks_version", _b, .int .i32) :: (prog.fnStatics "nghttp3_callbackslen_version" ++ prog.globalEnv))
        prog.fnProtos ((CExpr.var "callbacks").member "recv_settings2").paren.paren = some tyRS2 := by
      simp only [exprType?, List.lookup, beq_self_eq_true, objectTy, Option.bind_some, hflRS2T]; rfl
    refine WP.of_exprPure
      (es' := .ret (.rval (.int .u64 8#64) (.int .u64))
        [.binRhsF .add (.int .u64 (BitVec.ofNat 64 (144 + 0))) (.int .u64)])
      (by unfold stepExprPure; dsimp only; rw [htyF]; dsimp only [Option.map]; rw [hszRS2]) ?_
    refine WP.of_exprPure (by
      unfold stepExprPure applyBinary evalIntBinary valAsInt?
      simp [CTy.isPtr, CTy.unqual, IntKind.promote, IntKind.rank, IntKind.usualArith, ofIntExact,
        IntKind.signed, IntKind.bits]; exact ⟨rfl, rfl, rfl⟩) ?_
    have hStParam := PCMSt.free_stackSlot (freeStack_one_dealloc hSt1)
    refine WP.of_det (by
      unfold stepDet
      simp [unwindReturn, Cont.topRetTy, CTy.isVoid, CTy.unqual, castVal_u64_id _ sizeTy rfl]; rfl) ?_
    exact hk (.int .u64 152#64) _ _ (hStParam.intro_pure_only rfl) trivial
  · -- V4 → 160 (case 4 at index 0 → drop 1)
    have hveq : _g = BitVec.ofInt 32 4 := int32_eq_of_toInt hv4
    subst hveq
    refine wp_switch_drop 1 rfl ?_; dsimp only [List.drop]
    refine WP.of_det rfl ?_; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_
    refine WP.of_exprPure rfl ?_
    have htyS : exprType? prog.tags
        ((({ name := "callbacks", ty := callbacksTy } : VarDecl).name, bid, callbacksTy) ::
         ("callbacks_version", _b, .int .i32) :: (prog.fnStatics "nghttp3_callbackslen_version" ++ prog.globalEnv))
        prog.fnProtos (CExpr.var "callbacks").paren.paren = some callbacksTy := by
      simp only [exprType?, List.lookup, beq_self_eq_true, objectTy]
    refine WP.of_exprPure
      (es' := .ret (.rval (.int .u64 160#64) (.int .u64)) [])
      (by unfold stepExprPure; dsimp only; rw [htyS]; dsimp only [Option.map]; rw [hszT]) ?_
    have hStParam := PCMSt.free_stackSlot (freeStack_one_dealloc hSt1)
    refine WP.of_det (by
      unfold stepDet
      simp [unwindReturn, Cont.topRetTy, CTy.isVoid, CTy.unqual, castVal_u64_id _ sizeTy rfl]; rfl) ?_
    exact hk (.int .u64 160#64) _ _ (hStParam.intro_pure_only rfl) trivial

/-! ## 2. `callbacks_copy` (Static Helper, V1..V3) -/

def callbacksCopySpec : PCMFnSpec where
  paramTys := [.ptr callbacksTy, .ptr (.const_ callbacksTy), .int .i32]
  retTy := .void
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × List MemByte
  pre := fun g args =>
    let (bd, oD, bs, oS, q, ver, srcBytes) := g
    ⌜args = [.ptr bd (Int64.ofInt (oD : Int)), .ptr bs (Int64.ofInt (oS : Int)), .int .i32 ver] ∧
      ver.toInt ∈ ([1, 2, 3] : List Int) ∧
      srcBytes.length = callbacksLen ver.toInt ∧
      oD + callbacksLen ver.toInt < ptrDiffLimit ∧ oS + callbacksLen ver.toInt < ptrDiffLimit⌝ ∗
    (pexists fun bmD => ⌜bmD.perm = .rw ∧ oD + callbacksLen ver.toInt ≤ bmD.size⌝ ∗ BlockInfo bd bmD) ∗
    (pexists fun bmS => ⌜oS + callbacksLen ver.toInt ≤ bmS.size⌝ ∗ BlockInfo bs bmS) ∗
    Uninit bd oD (callbacksLen ver.toInt) ∗
    PointsToRaw bs oS q srcBytes
  post := fun g _ rv =>
    let (bd, oD, bs, oS, q, ver, srcBytes) := g
    ⌜rv = .void⌝ ∗
    (pexists fun bmD => ⌜bmD.perm = .rw ∧ oD + callbacksLen ver.toInt ≤ bmD.size⌝ ∗ BlockInfo bd bmD) ∗
    (pexists fun bmS => ⌜oS + callbacksLen ver.toInt ≤ bmS.size⌝ ∗ BlockInfo bs bmS) ∗
    PointsToRaw bd oD Frac.full srcBytes ∗
    PointsToRaw bs oS q srcBytes

theorem callbacks_copy_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hCLValid : PCMFnValid prog cfg ext n "nghttp3_callbackslen_version" callbackslenVersionSpec)
    (hprotoCL : prog.fnProtos "nghttp3_callbackslen_version" = some (sizeTy, [.int .i32], false))
    (hfnMemcpy : prog.fns "memcpy" = none)
    (hprotoMemcpy : prog.fnProtos "memcpy" = some (.ptr .void, [.ptr .void, .ptr (.const_ .void), sizeTy], false))
    (hlookCL : (prog.fnStatics "callbacks_copy" ++ prog.globalEnv).lookup "nghttp3_callbackslen_version" = none)
    (hlookMemcpy : (prog.fnStatics "callbacks_copy" ++ prog.globalEnv).lookup "memcpy" = none)
    (henumCL : enumConst? prog.tags "nghttp3_callbackslen_version" = none)
    (henumMemcpy : enumConst? prog.tags "memcpy" = none)
    (hextMemcpy : ∀ args m os out, ext "memcpy" args m os out ↔ Libc.ExtStep "memcpy" args m os out) :
    PCMBodyValid prog cfg ext n "callbacks_copy" callbacksTU_fn_callbacks_copy callbacksCopySpec := by
  pcm_enter
  rcases _g with ⟨bd, oD, bs, oS, q, ver, srcBytes⟩
  have ⟨⟨hargs, hver, hlen, hlimD, hlimS⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2 ha34; injection ha34 with ha3; injection ha3 with _ ha3'
  rw [ha3'] at _hSt; subst ha1 ha2
  have hne4 : ver.toInt ≠ 4 := by intro h; rw [h] at hver; simp at hver
  have hver4 : ver.toInt ∈ ([1, 2, 3, 4] : List Int) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hver ⊢
    rcases hver with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  have hpos : 0 < srcBytes.length := by
    rw [hlen]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hver
    rcases hver with h | h | h <;> rw [h] <;> decide
  have hne4_bv : ver ≠ BitVec.ofInt 32 4 := fun h => hne4 (by rw [h]; decide)
  pcm_steps
  · have hcoCL : coerceCallArgs _m callbackslenVersionSpec.paramTys callbackslenVersionSpec.variadic
        [(.int .i32 ver, (CTy.int .i32).decay)] = some [.int .i32 ver] := by
      simp [callbackslenVersionSpec, coerceCallArgs, castVal, CTy.decay, CTy.unqual, CTy.isVoid, CTy.intKind?,
        IntKind.signed, ofIntCast]
      congr 1; exact BitVec.ofInt_toInt
    refine WP.call_args_pcm (S := callbackslenVersionSpec) ver hCLValid rfl hcoCL
      (_hSt.conseq (psep_pure_intro_left ⟨rfl, hver4⟩ (Entails.refl _))) trivial ?_
    intro rvCL m1 os1 hSt1Raw _
    dsimp only [callbackslenVersionSpec] at hSt1Raw
    obtain ⟨hrvCL, hSt1⟩ := hSt1Raw.elim_pure_left
    clear hSt1Raw; subst hrvCL
    have hlen_lt : srcBytes.length < 2 ^ 64 := by have := ptrDiffLimit_val; omega
    have hcoMC : coerceCallArgs m1 (ngMemcpySpec sizeTy).paramTys (ngMemcpySpec sizeTy).variadic
        (([] ++ [(.ptr bd (Int64.ofInt (oD : Int)), (CTy.ptr callbacksTy).decay)] ++
          [(.ptr bs (Int64.ofInt (oS : Int)), (CTy.ptr (.const_ callbacksTy)).decay)]) ++
          [(.int .u64 (BitVec.ofNat 64 (callbacksLen ver.toInt)), callbackslenVersionSpec.retTy)]) =
        some [.ptr bd (Int64.ofInt (oD : Int)), .ptr bs (Int64.ofInt (oS : Int)),
              .int .u64 (BitVec.ofNat 64 srcBytes.length)] := by
      rw [hlen]
      simp [ngMemcpySpec, coerceCallArgs, castVal, CTy.decay, CTy.unqual, CTy.isVoid, CTy.intKind?,
        IntKind.signed, ofIntCast]
      congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (hlen ▸ hlen_lt)]
    have hStPreMC := pcmConseqRight hSt1
      (C := (ngMemcpySpec sizeTy).pre (bd, oD, bs, oS, q, srcBytes)
        [.ptr bd (Int64.ofInt (oD : Int)), .ptr bs (Int64.ofInt (oS : Int)),
         .int .u64 (BitVec.ofNat 64 srcBytes.length)]) (by
      dsimp only [ngMemcpySpec]
      rw [← hlen] at hlimD hlimS ⊢
      exact psep_pure_intro_left ⟨rfl, hpos, hlimD, hlimS⟩ (Entails.refl _))
    refine WP.call_args_pcm (S := ngMemcpySpec sizeTy) (bd, oD, bs, oS, q, srcBytes)
      (ngMemcpy_valid hfnMemcpy hextMemcpy n) rfl hcoMC hStPreMC trivial ?_
    intro rvMC m2 os2 hSt2Raw _
    dsimp only [ngMemcpySpec] at hSt2Raw
    obtain ⟨hrvMC, _hSt⟩ := (hSt2Raw.conseq (psep_assoc _ _ _).mp).elim_pure_left
    clear hSt2Raw; subst hrvMC
    pcm_steps
    rw [← hlen]
    exact Entails.refl _
  · simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits] at _hbr
    exact absurd (int32_eq_of_toInt (by omega)) hne4_bv

/-! ## 3. `nghttp3_callbacks_convert_to_old` (V1..V3 Downgrade Copy) -/

def callbacksConvertToOldSpec : PCMFnSpec where
  paramTys := [.int .i32, .ptr callbacksTy, .ptr (.const_ callbacksTy)]
  retTy := .void
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × List MemByte
  pre := fun g args =>
    let (bd, oD, bs, oS, q, ver, srcBytes) := g
    ⌜args = [.int .i32 ver, .ptr bd (Int64.ofInt (oD : Int)), .ptr bs (Int64.ofInt (oS : Int))] ∧
      ver.toInt ∈ ([1, 2, 3] : List Int) ∧
      srcBytes.length = callbacksLen ver.toInt ∧
      oD + callbacksLen ver.toInt < ptrDiffLimit ∧ oS + callbacksLen ver.toInt < ptrDiffLimit⌝ ∗
    (pexists fun bmD => ⌜bmD.perm = .rw ∧ oD + callbacksLen ver.toInt ≤ bmD.size⌝ ∗ BlockInfo bd bmD) ∗
    (pexists fun bmS => ⌜oS + callbacksLen ver.toInt ≤ bmS.size⌝ ∗ BlockInfo bs bmS) ∗
    Uninit bd oD (callbacksLen ver.toInt) ∗
    PointsToRaw bs oS q srcBytes
  post := fun g _ rv =>
    let (bd, oD, bs, oS, q, ver, srcBytes) := g
    ⌜rv = .void⌝ ∗
    (pexists fun bmD => ⌜bmD.perm = .rw ∧ oD + callbacksLen ver.toInt ≤ bmD.size⌝ ∗ BlockInfo bd bmD) ∗
    (pexists fun bmS => ⌜oS + callbacksLen ver.toInt ≤ bmS.size⌝ ∗ BlockInfo bs bmS) ∗
    PointsToRaw bd oD Frac.full srcBytes ∗
    PointsToRaw bs oS q srcBytes

theorem callbacks_convert_to_old_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hCopyValid : PCMFnValid prog cfg ext n "callbacks_copy" callbacksCopySpec)
    (hprotoCopy : prog.fnProtos "callbacks_copy" = some (.void, [.ptr callbacksTy, .ptr (.const_ callbacksTy), .int .i32], false))
    (hlookCopy : (prog.fnStatics "nghttp3_callbacks_convert_to_old" ++ prog.globalEnv).lookup "callbacks_copy" = none)
    (henumCopy : enumConst? prog.tags "callbacks_copy" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_callbacks_convert_to_old"
      callbacksTU_fn_nghttp3_callbacks_convert_to_old callbacksConvertToOldSpec := by
  pcm_enter
  rcases _g with ⟨bd, oD, bs, oS, q, ver, srcBytes⟩
  have ⟨⟨hargs, hver, hlen, hlimD, hlimS⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha1 with _ ha1'; injection ha23 with ha2 ha34; injection ha34 with ha3
  rw [ha1'] at _hSt; subst ha2 ha3
  have hne4 : ver ≠ BitVec.ofInt 32 4 := by intro h; subst h; simp at hver
  pcm_steps
  · have hco : coerceCallArgs _m callbacksCopySpec.paramTys callbacksCopySpec.variadic
        (([] ++ [(.ptr bd (Int64.ofInt (oD : Int)), (CTy.ptr callbacksTy).decay)] ++
          [(.ptr bs (Int64.ofInt (oS : Int)), (CTy.ptr (.const_ callbacksTy)).decay)]) ++
          [(.int .i32 ver, (CTy.int .i32).decay)]) =
        some [.ptr bd (Int64.ofInt (oD : Int)), .ptr bs (Int64.ofInt (oS : Int)), .int .i32 ver] := by
      simp [callbacksCopySpec, coerceCallArgs, castVal, CTy.decay, CTy.unqual, CTy.isVoid, CTy.intKind?,
        IntKind.signed, ofIntCast]
      congr 1; exact BitVec.ofInt_toInt
    have hStPreCopy := pcmConseqRight _hSt (C := callbacksCopySpec.pre (bd, oD, bs, oS, q, ver, srcBytes)
        [.ptr bd (Int64.ofInt (oD : Int)), .ptr bs (Int64.ofInt (oS : Int)), .int .i32 ver]) (by
      dsimp only [callbacksCopySpec]
      exact psep_pure_intro_left ⟨rfl, hver, hlen, hlimD, hlimS⟩ (Entails.refl _))
    refine WP.call_args_pcm (S := callbacksCopySpec) (bd, oD, bs, oS, q, ver, srcBytes)
      hCopyValid rfl hco hStPreCopy trivial ?_
    intro rv m1 os1 hStC _
    dsimp only [callbacksCopySpec] at hStC
    obtain ⟨hrv, _hSt⟩ := (hStC.conseq (psep_assoc _ _ _).mp).elim_pure_left
    clear hStC; subst hrv
    pcm_steps
  · simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits] at _hbr
    exact absurd (int32_eq_of_toInt (by omega)) hne4

/-! ## 4. `nghttp3_callbacks_convert_to_latest` (V4 Passthrough + V1..V3 Zero-Fill & Copy Upgrade) -/

def callbacksConvertToLatestSpec : PCMFnSpec where
  paramTys := [.ptr callbacksTy, .int .i32, .ptr (.const_ callbacksTy)]
  retTy := .ptr (.const_ callbacksTy)
  ghost := BlockId × Nat × BlockMeta × BlockId × Nat × BlockMeta × Frac × BitVec 32 × List MemByte
  pre := fun g args =>
    let (bd, oD, bmD, bs, oS, bmS, q, ver, srcBytes) := g
    ⌜args = [.ptr bd (Int64.ofInt (oD : Int)), .int .i32 ver, .ptr bs (Int64.ofInt (oS : Int))] ∧
      ver.toInt ∈ ([1, 2, 3, 4] : List Int) ∧
      srcBytes.length = callbacksLen ver.toInt ∧
      bmD.perm = .rw ∧
      oD + 160 ≤ bmD.size ∧ oD + 160 < ptrDiffLimit ∧
      oS + callbacksLen ver.toInt ≤ bmS.size ∧ oS + callbacksLen ver.toInt < ptrDiffLimit⌝ ∗
    BlockInfo bd bmD ∗ BlockInfo bs bmS ∗
    Uninit bd oD 160 ∗ PointsToRaw bs oS q srcBytes
  post := fun g _ rv =>
    let (bd, oD, bmD, bs, oS, bmS, q, ver, srcBytes) := g
    if ver.toInt = 4 then
      ⌜rv = .ptr bs (Int64.ofInt (oS : Int))⌝ ∗
      BlockInfo bd bmD ∗ BlockInfo bs bmS ∗
      Uninit bd oD 160 ∗ PointsToRaw bs oS q srcBytes
    else
      ⌜rv = .ptr bd (Int64.ofInt (oD : Int))⌝ ∗
      BlockInfo bd bmD ∗ BlockInfo bs bmS ∗
      PointsToRaw bd oD Frac.full (srcBytes ++ List.replicate (160 - callbacksLen ver.toInt) (.byte 0)) ∗
      PointsToRaw bs oS q srcBytes

theorem callbacks_convert_to_latest_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hszC : sizeofTy prog.tags (.structTy "nghttp3_callbacks") = 160)
    (hfnMemset : prog.fns "memset" = none)
    (hprotoMemset : prog.fnProtos "memset" = some (.ptr .void, [.ptr .void, .int .i32, sizeTy], false))
    (hCopyValid : PCMFnValid prog cfg ext n "callbacks_copy" callbacksCopySpec)
    (hprotoCopy : prog.fnProtos "callbacks_copy" = some (.void, [.ptr callbacksTy, .ptr (.const_ callbacksTy), .int .i32], false))
    (hlookMemset : (prog.fnStatics "nghttp3_callbacks_convert_to_latest" ++ prog.globalEnv).lookup "memset" = none)
    (hlookCopy : (prog.fnStatics "nghttp3_callbacks_convert_to_latest" ++ prog.globalEnv).lookup "callbacks_copy" = none)
    (henumMemset : enumConst? prog.tags "memset" = none)
    (henumCopy : enumConst? prog.tags "callbacks_copy" = none)
    (hextMemset : ∀ args m os out, ext "memset" args m os out ↔ Libc.ExtStep "memset" args m os out) :
    PCMBodyValid prog cfg ext n "nghttp3_callbacks_convert_to_latest"
      callbacksTU_fn_nghttp3_callbacks_convert_to_latest callbacksConvertToLatestSpec := by
  pcm_enter
  rcases _g with ⟨bd, oD, bmD, bs, oS, bmS, q, ver, srcBytes⟩
  have ⟨⟨hargs, hver, hlen, hrwD, hszD, hlimD, hszS, hlimS⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2 ha34; injection ha2 with _ ha2'; injection ha34 with ha3
  rw [ha2'] at _hSt; subst ha1 ha3
  have hszT : sizeofTy prog.tags callbacksTy = 160 := by simpa [sizeofTy, sizeofAux, callbacksTy] using hszC
  by_cases hv4 : ver.toInt = 4
  · -- V4 passthrough: returns `src` directly
    have hveq : ver = BitVec.ofInt 32 4 := int32_eq_of_toInt hv4
    subst hveq
    pcm_steps
  · -- V1..V3 upgrade: `memset(dest, 0, sizeof(*dest)); callbacks_copy(dest, src, ver); return dest;`
    have hver3 : ver.toInt ∈ ([1, 2, 3] : List Int) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hver ⊢
      rcases hver with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact False.elim (hv4 h)
    have hlenLe160 : callbacksLen ver.toInt ≤ 160 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hver3
      rcases hver3 with h | h | h <;> rw [h] <;> decide
    pcm_steps
    · simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits, hv4] at _hbr
    -- Rewrite `sizeof(nghttp3_callbacks)` → `160`
    rw [hszT]
    -- Call `memset(dest, 0, 160)`
    have hcoMS : coerceCallArgs _m (ngMemsetSpec sizeTy).paramTys (ngMemsetSpec sizeTy).variadic
        (([] ++ [(.ptr bd (Int64.ofInt (oD : Int)), (CTy.ptr callbacksTy).decay)] ++
          [(.int .i32 0#32, .int .i32)]) ++ [(.int .u64 160#64, .int .u64)]) =
        some [.ptr bd (Int64.ofInt (oD : Int)), .int .i32 0#32, .int .u64 160#64] := by
      simp [ngMemsetSpec, coerceCallArgs, castVal, CTy.decay, CTy.unqual, CTy.isVoid, CTy.intKind?,
        IntKind.signed, ofIntCast]
      exact ⟨rfl, rfl⟩
    have hStPreMS := pcmConseqRightSplit _hSt
      (C1 := (ngMemsetSpec sizeTy).pre (bd, oD, 0#32, 160)
        [.ptr bd (Int64.ofInt (oD : Int)), .int .i32 0#32, .int .u64 160#64])
      (C2 := BlockInfo bd bmD ∗ BlockInfo bs bmS ∗ PointsToRaw bs oS q srcBytes) (by
      dsimp only [ngMemsetSpec]
      have hBD : BlockInfo bd bmD ⊢ pexists fun bm => ⌜bm.perm = .rw ∧ oD + 160 ≤ bm.size⌝ ∗ BlockInfo bd bm :=
        pexists_intro bmD (psep_pure_intro_left ⟨hrwD, hszD⟩ (Entails.refl _))
      have hdD := duplicable_dup (BlockInfo bd bmD)
      have h1 : BlockInfo bd bmD ∗ BlockInfo bs bmS ∗ Uninit bd oD 160 ∗ PointsToRaw bs oS q srcBytes ⊢
          ((pexists fun bm => ⌜bm.perm = .rw ∧ oD + 160 ≤ bm.size⌝ ∗ BlockInfo bd bm) ∗ Uninit bd oD 160) ∗
          (BlockInfo bd bmD ∗ BlockInfo bs bmS ∗ PointsToRaw bs oS q srcBytes) := by
        refine (psep_mono_left (hdD.trans (psep_mono_left hBD))).trans ?_
        pcm_cancel
      exact h1.trans (psep_mono_left (psep_pure_intro_left ⟨rfl, by decide, hlimD⟩ (Entails.refl _))))
    refine WP.call_args_pcm (S := ngMemsetSpec sizeTy) (bd, oD, 0#32, 160)
      (ngMemset_valid hfnMemset hextMemset n) rfl hcoMS hStPreMS trivial ?_
    intro rvMS m1 os1 hStMSRaw _
    dsimp only [ngMemsetSpec] at hStMSRaw
    obtain ⟨hrvMS, _hSt⟩ := (hStMSRaw.conseq (psep_assoc _ _ _).mp).elim_pure_left
    clear hStMSRaw; subst hrvMS
    -- Drop existential `BlockInfo` from memset post, step to `callbacks_copy(dest, src, callbacks_version)`
    have _hSt := (_hSt.conseq (psep_assoc _ _ _).mp).drop_left
    pcm_steps
    have hcoCopy : coerceCallArgs m1 callbacksCopySpec.paramTys callbacksCopySpec.variadic
        (([] ++ [(.ptr bd (Int64.ofInt (oD : Int)), (CTy.ptr callbacksTy).decay)] ++
          [(.ptr bs (Int64.ofInt (oS : Int)), (CTy.ptr (.const_ callbacksTy)).decay)]) ++
          [(.int .i32 ver, (CTy.int .i32).decay)]) =
        some [.ptr bd (Int64.ofInt (oD : Int)), .ptr bs (Int64.ofInt (oS : Int)), .int .i32 ver] := by
      simp [callbacksCopySpec, coerceCallArgs, castVal, CTy.decay, CTy.unqual, CTy.isVoid, CTy.intKind?,
        IntKind.signed, ofIntCast]
      congr 1; exact BitVec.ofInt_toInt
    have hSplitZ : PointsToRaw bd oD Frac.full (List.replicate 160 (.byte (UInt8.ofNat (0#32 : BitVec 32).toNat))) ⊢
        Uninit bd oD (callbacksLen ver.toInt) ∗
        PointsToRaw bd (oD + callbacksLen ver.toInt) Frac.full (List.replicate (160 - callbacksLen ver.toInt) (.byte 0)) := by
      have h0 : UInt8.ofNat (0#32 : BitVec 32).toNat = (0 : UInt8) := rfl
      rw [h0]
      have hsp := (pointsToRaw_split_prefix (b := bd) (o := oD) (q := Frac.full)
        (List.replicate 160 (.byte 0)) (callbacksLen ver.toInt) (by rw [List.length_replicate]; exact hlenLe160)).mp
      have hdrop : (List.replicate 160 (MemByte.byte 0)).drop (callbacksLen ver.toInt) =
          List.replicate (160 - callbacksLen ver.toInt) (.byte 0) := List.drop_replicate
      rw [hdrop] at hsp
      have hU : PointsToRaw bd oD Frac.full ((List.replicate 160 (.byte 0)).take (callbacksLen ver.toInt)) ⊢
          Uninit bd oD (callbacksLen ver.toInt) :=
        pexists_intro _ (psep_pure_intro_left (List.length_take_of_le (by rw [List.length_replicate]; exact hlenLe160)) (Entails.refl _))
      exact hsp.trans (psep_mono_left hU)
    have hRot : ∀ {S : PProp},
        PointsToRaw bd oD Frac.full (List.replicate 160 (.byte (UInt8.ofNat (0#32 : BitVec 32).toNat))) ∗
          (BlockInfo bd bmD ∗ BlockInfo bs bmS ∗ PointsToRaw bs oS q srcBytes) ∗ S ⊢
        S ∗ (BlockInfo bd bmD ∗ BlockInfo bs bmS ∗
          PointsToRaw bd oD Frac.full (List.replicate 160 (.byte (UInt8.ofNat (0#32 : BitVec 32).toNat))) ∗
          PointsToRaw bs oS q srcBytes) := fun {_} => by pcm_cancel
    have hStPreCopy := pcmConseqRightSplit (_hSt.conseq hRot)
      (C1 := callbacksCopySpec.pre (bd, oD, bs, oS, q, ver, srcBytes)
        [.ptr bd (Int64.ofInt (oD : Int)), .ptr bs (Int64.ofInt (oS : Int)), .int .i32 ver])
      (C2 := BlockInfo bd bmD ∗ BlockInfo bs bmS ∗
        PointsToRaw bd (oD + callbacksLen ver.toInt) Frac.full (List.replicate (160 - callbacksLen ver.toInt) (.byte 0))) (by
      dsimp only [callbacksCopySpec]
      have hBD : BlockInfo bd bmD ⊢ pexists fun bm => ⌜bm.perm = .rw ∧ oD + callbacksLen ver.toInt ≤ bm.size⌝ ∗ BlockInfo bd bm :=
        pexists_intro bmD (psep_pure_intro_left ⟨hrwD, by omega⟩ (Entails.refl _))
      have hBS : BlockInfo bs bmS ⊢ pexists fun bm => ⌜oS + callbacksLen ver.toInt ≤ bm.size⌝ ∗ BlockInfo bs bm :=
        pexists_intro bmS (psep_pure_intro_left hszS (Entails.refl _))
      have hdD := duplicable_dup (BlockInfo bd bmD)
      have hdS := duplicable_dup (BlockInfo bs bmS)
      have h1 : BlockInfo bd bmD ∗ BlockInfo bs bmS ∗
          PointsToRaw bd oD Frac.full (List.replicate 160 (.byte (UInt8.ofNat (0#32 : BitVec 32).toNat))) ∗
          PointsToRaw bs oS q srcBytes ⊢
          ((pexists fun bm => ⌜bm.perm = .rw ∧ oD + callbacksLen ver.toInt ≤ bm.size⌝ ∗ BlockInfo bd bm) ∗
           (pexists fun bm => ⌜oS + callbacksLen ver.toInt ≤ bm.size⌝ ∗ BlockInfo bs bm) ∗
           Uninit bd oD (callbacksLen ver.toInt) ∗ PointsToRaw bs oS q srcBytes) ∗
          (BlockInfo bd bmD ∗ BlockInfo bs bmS ∗
           PointsToRaw bd (oD + callbacksLen ver.toInt) Frac.full (List.replicate (160 - callbacksLen ver.toInt) (.byte 0))) := by
        refine (psep_mono (hdD.trans (psep_mono_left hBD))
          (psep_mono (hdS.trans (psep_mono_left hBS)) (psep_mono_left hSplitZ))).trans ?_
        pcm_cancel
      exact h1.trans (psep_mono_left (psep_pure_intro_left ⟨rfl, hver3, hlen, by omega, hlimS⟩ (Entails.refl _))))
    refine WP.call_args_pcm (S := callbacksCopySpec) (bd, oD, bs, oS, q, ver, srcBytes)
      hCopyValid rfl hcoCopy hStPreCopy trivial ?_
    intro rvC m2 os2 hStCRaw _
    dsimp only [callbacksCopySpec] at hStCRaw
    obtain ⟨hrvC, hStC1⟩ := (hStCRaw.conseq (psep_assoc _ _ _).mp).elim_pure_left
    clear hStCRaw; subst hrvC
    have _hSt := ((hStC1.conseq (psep_assoc _ _ _).mp).drop_left.conseq (psep_assoc _ _ _).mp).drop_left
    pcm_steps
    -- Rejoin `srcBytes` + trailing zero bytes into `PointsToRaw bd oD full (srcBytes ++ replicate ...)`
    have hjoin : PointsToRaw bd oD Frac.full srcBytes ∗
        PointsToRaw bd (oD + callbacksLen ver.toInt) Frac.full (List.replicate (160 - callbacksLen ver.toInt) (.byte 0)) ⊢
        PointsToRaw bd oD Frac.full (srcBytes ++ List.replicate (160 - callbacksLen ver.toInt) (.byte 0)) := by
      have h := (PointsToRaw_append bd oD Frac.full srcBytes (List.replicate (160 - callbacksLen ver.toInt) (.byte 0))).mpr
      rwa [hlen] at h
    simp only [hv4, ↓reduceIte]
    refine (show _ ⊢ (PointsToRaw bd oD Frac.full srcBytes ∗
        PointsToRaw bd (oD + callbacksLen ver.toInt) Frac.full (List.replicate (160 - callbacksLen ver.toInt) (.byte 0))) ∗
        (BlockInfo bd bmD ∗ BlockInfo bs bmS ∗ PointsToRaw bs oS q srcBytes) by pcm_cancel).trans ?_
    refine (psep_mono_left hjoin).trans ?_
    pcm_cancel
    exact fun _ h => ⟨trivial, h⟩

/-! ## 5. `Goal.safety` Bridge (`callbacks_calls`) -/

private theorem int32_ver_mem_1_4 {v : BitVec 32}
    (hlo : (1 : Int32) ≤ Int32.ofBitVec v) (hhi : Int32.ofBitVec v ≤ (4 : Int32)) :
    v.toInt ∈ ([1, 2, 3, 4] : List Int) := by
  have h1 := Int32.le_iff_toInt_le.mp hlo
  have h2 := Int32.le_iff_toInt_le.mp hhi
  have hv : (Int32.ofBitVec v).toInt = v.toInt := Int32.toInt_ofBitVec v
  have hc1 : (1 : Int32).toInt = 1 := by decide
  have hc4 : (4 : Int32).toInt = 4 := by decide
  rw [hv, hc1] at h1; rw [hv, hc4] at h2
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private theorem int32_ver_mem_1_3 {v : BitVec 32}
    (hlo : (1 : Int32) ≤ Int32.ofBitVec v) (hhi : Int32.ofBitVec v ≤ (3 : Int32)) :
    v.toInt ∈ ([1, 2, 3] : List Int) := by
  have h1 := Int32.le_iff_toInt_le.mp hlo
  have h2 := Int32.le_iff_toInt_le.mp hhi
  have hv : (Int32.ofBitVec v).toInt = v.toInt := Int32.toInt_ofBitVec v
  have hc1 : (1 : Int32).toInt = 1 := by decide
  have hc3 : (3 : Int32).toInt = 3 := by decide
  rw [hv, hc1] at h1; rw [hv, hc3] at h2
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private theorem callbacksLen_pos {v : Int} (hv : v ∈ ([1, 2, 3, 4] : List Int)) :
    0 < Nghttp3.Spec.callbacksLen v := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> decide

theorem callbacks_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {c} (hc : c ∈ Lib.Callbacks.callbacksTUContracts)
    {m} (kept : GlobalsKept os0.errnoBlk m0 m) {os args}
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy ty v)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧ TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (c.fnName = "nghttp3_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧
          rv = .ptr b 0) ∧ ValHasCTy c.retTy rv ∧
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨⟨hfCL, hpCL, hfCopy, hpCopy, hfLat, hfOld⟩,
    ⟨hfMemset, hpMemset, hfMemcpy, hpMemcpy, hfUnreach, hfAssert, hstat, hgenv, henum⟩,
    ⟨hszC, halC, hflRS, hflRand, hflRS2⟩⟩ := callbacks_link hi
  obtain ⟨_, ⟨_, _, _, _, _, _, _, hpLat, hpOld, _, _⟩, _⟩ := wave6_protos hi
  have hextMemcpy : ∀ a m1 o1 out, ngExtNoAlloc "memcpy" a m1 o1 out ↔ Libc.ExtStep "memcpy" a m1 o1 out := by
    intro a m1 o1 out
    have h := restrictExt_mem Libc.ExtStep ["memcpy", "memset", "free"] (f := "memcpy") (by decide)
    change restrictExt Libc.ExtStep ["memcpy", "memset", "free"] "memcpy" a m1 o1 out ↔ _; rw [h]
  have hextMemset : ∀ a m1 o1 out, ngExtNoAlloc "memset" a m1 o1 out ↔ Libc.ExtStep "memset" a m1 o1 out := by
    intro a m1 o1 out
    have h := restrictExt_mem Libc.ExtStep ["memcpy", "memset", "free"] (f := "memset") (by decide)
    change restrictExt Libc.ExtStep ["memcpy", "memset", "free"] "memset" a m1 o1 out ↔ _; rw [h]
  have hCLValid : ∀ i, PCMFnValid prog strict ngExtNoAlloc i "nghttp3_callbackslen_version" callbackslenVersionSpec :=
    fun i => PCMBodyValid.to_fnValid hfCL ⟨rfl, rfl, rfl⟩
      (fun j => callbackslen_version_body (n := j) hszC halC hflRS hflRand hflRS2
        (by simp [sizeofTy]) (by simp [sizeofTy]) (by simp [sizeofTy])) i
  have hCopyValid : ∀ i, PCMFnValid prog strict ngExtNoAlloc i "callbacks_copy" callbacksCopySpec :=
    fun i => PCMBodyValid.to_fnValid hfCopy ⟨rfl, rfl, rfl⟩
      (fun j => callbacks_copy_body (n := j) (hCLValid j) hpCL hfMemcpy hpMemcpy
        (by rw [hstat, hgenv]; rfl) (by rw [hstat, hgenv]; rfl)
        (henum _ (by decide)) (henum _ (by decide)) hextMemcpy) i
  have hctUnreach : CalleeTerminates prog strict Libc.ExtStep "nghttp3_unreachable_fail" :=
    calleeTerminates_ext hfUnreach (libcExtStep_total "nghttp3_unreachable_fail")
  have hctAssert : CalleeTerminates prog strict Libc.ExtStep "__assert_fail" :=
    calleeTerminates_ext hfAssert (libcExtStep_total "__assert_fail")
  have hctMemcpy : CalleeTerminates prog strict Libc.ExtStep "memcpy" :=
    calleeTerminates_ext hfMemcpy (libcExtStep_total "memcpy")
  have hctMemset : CalleeTerminates prog strict Libc.ExtStep "memset" :=
    calleeTerminates_ext hfMemset (libcExtStep_total "memset")
  have hctCL : CalleeTerminates prog strict Libc.ExtStep "nghttp3_callbackslen_version" :=
    calleeTerminates_internal (fun s => s == "nghttp3_unreachable_fail") hfCL (by decide)
      (by intro p hp; simp [callbacksTU_fn_nghttp3_callbackslen_version] at hp; subst hp; rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; subst hsym; rfl)
      (fun g hg => henum g (by simp at hg; subst hg; rfl))
      (fun g hg => by simp at hg; subst hg; exact hctUnreach)
  have hctCopy : CalleeTerminates prog strict Libc.ExtStep "callbacks_copy" :=
    calleeTerminates_internal (fun s => s == "__assert_fail" || s == "memcpy" || s == "nghttp3_callbackslen_version")
      hfCopy (by decide)
      (by intro p hp; simp [callbacksTU_fn_callbacks_copy] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; rcases hsym with (rfl | rfl) | rfl <;> rfl)
      (fun g hg => henum g (by simp at hg; rcases hg with (rfl | rfl) | rfl <;> rfl))
      (fun g hg => by simp at hg; rcases hg with (rfl | rfl) | rfl; exact hctAssert; exact hctMemcpy; exact hctCL)
  change c ∈ [nghttp3_callbacks_convert_to_latest_contract, nghttp3_callbacks_convert_to_old_contract,
    nghttp3_callbackslen_version_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · -- 1. `nghttp3_callbacks_convert_to_latest`
    rcases args with _ | ⟨destArg, _ | ⟨verArg, _ | ⟨srcArg, _ | _⟩⟩⟩ <;> try cases hlen
    obtain ⟨(verBV : BitVec 32), rfl⟩ := hty (.int .i32) verArg (List.Mem.tail _ (List.Mem.head _))
    have hvInt : (Int32.ofBitVec verBV).toInt = verBV.toInt := Int32.toInt_ofBitVec verBV
    obtain ⟨⟨hloV, hhiV⟩, ⟨⟨bd, od, blkD, rfl, hbD, hrwD, hinD⟩, hdisj⟩, ⟨bs, os_, srcBs, rfl, hrdS⟩, hsep⟩ := hpre
    rw [hvInt] at hrdS hsep
    have hver := int32_ver_mem_1_4 hloV hhiV
    have hcall : ∃ s, callState prog env m os "nghttp3_callbacks_convert_to_latest"
        [.ptr bd od, .int .i32 verBV, .ptr bs os_] = some s := by
      unfold callState; rw [hpLat]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    obtain ⟨hloD, hhiD⟩ := inBounds_iff.mp hinD
    have hlimD : od.toInt.toNat + 160 < ptrDiffLimit := Nat.lt_of_le_of_lt hhiD blkD.sizeLt
    have hodEq : Int64.ofInt (od.toInt.toNat : Int) = od := int64_ofInt_toInt_toNat hloD
    have hallow : writes [.ptr bd od] bd := ⟨.ptr bd od, List.Mem.head _, rfl⟩
    obtain ⟨blkS, hbS, hloS, hhiS, hlenS, hsPair⟩ :=
      of_frameHalf_sep_full_and_half (allowed := writes [.ptr bd od]) hsep hallow hbD hloD hhiD hrdS
    have hlimS : os_.toInt.toNat + Nghttp3.Spec.callbacksLen verBV.toInt < ptrDiffLimit :=
      Nat.lt_of_le_of_lt hhiS blkS.sizeLt
    have hosEq : Int64.ofInt (os_.toInt.toNat : Int) = os_ := int64_ofInt_toInt_toNat hloS
    have hd : stepDet prog strict s = some (.callFn "nghttp3_callbacks_convert_to_latest"
        (.fnPtr (.ptr (.const_ callbacksTy)) [.ptr callbacksTy, .int .i32, .ptr (.const_ callbacksTy)] false)
        [(.ptr bd od, .void), (.int .i32 verBV, .void), (.ptr bs os_, .void)]
        [] .returnVal env [] m os (.stop (.ptr (.const_ callbacksTy)))) := by
      unfold callState at hcall; rw [hpLat] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr callbacksTy, .int .i32, .ptr (.const_ callbacksTy)] false
        [(.ptr bd od, .void), (.int .i32 verBV, .void), (.ptr bs os_, .void)] =
        some [.ptr bd (Int64.ofInt (od.toInt.toNat : Int)), .int .i32 verBV,
              .ptr bs (Int64.ofInt (os_.toInt.toNat : Int))] := by
      rw [hodEq, hosEq]
      simp [coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, ofIntCast]
      exact congrArg (Val.int .i32) BitVec.ofInt_toInt
    have hwp_all : ∀ n, WP prog strict ngExtNoAlloc n s
        (fun rv m' _ =>
          PCMSt m'
            (if verBV.toInt = 4 then
               BlockInfo bd (BlockMeta.ofBlock blkD) ∗ BlockInfo bs (BlockMeta.ofBlock blkS) ∗
               Uninit bd od.toInt.toNat 160 ∗ PointsToRaw bs os_.toInt.toNat Frac.half srcBs
             else
               BlockInfo bd (BlockMeta.ofBlock blkD) ∗ BlockInfo bs (BlockMeta.ofBlock blkS) ∗
               PointsToRaw bd od.toInt.toNat Frac.full
                 (srcBs ++ List.replicate (160 - Nghttp3.Spec.callbacksLen verBV.toInt) (.byte 0)) ∗
               PointsToRaw bs os_.toInt.toNat Frac.half srcBs)
            (frameHalfPCM m (writes [.ptr bd od])) ∧
          rv = (if verBV.toInt = 4 then .ptr bs os_ else .ptr bd od)) := by
      intro n
      have hLatValid := PCMBodyValid.to_fnValid hfLat ⟨rfl, rfl, rfl⟩
        (fun i => callbacks_convert_to_latest_body (n := i) hszC hfMemset hpMemset (hCopyValid i) hpCopy
          (by rw [hstat, hgenv]; rfl) (by rw [hstat, hgenv]; rfl)
          (henum _ (by decide)) (henum _ (by decide)) hextMemset) n
      have hsInit : PCMSt m (callbacksConvertToLatestSpec.pre
          (bd, od.toInt.toNat, BlockMeta.ofBlock blkD, bs, os_.toInt.toNat, BlockMeta.ofBlock blkS,
           Frac.half, verBV, srcBs)
          [.ptr bd (Int64.ofInt (od.toInt.toNat : Int)), .int .i32 verBV,
           .ptr bs (Int64.ofInt (os_.toInt.toNat : Int))])
          (frameHalfPCM m (writes [.ptr bd od])) :=
        (hsPair.conseq (by pcm_cancel)).intro_pure_left
          ⟨rfl, hver, hlenS, hrwD, hhiD, hlimD, hhiS, hlimS⟩
      refine wp_of_callState_ret hd hLatValid rfl hco hsInit trivial rfl ?_
      intro rv m' os' hsPost _
      dsimp only [callbacksConvertToLatestSpec] at hsPost
      by_cases hv4 : verBV.toInt = 4
      · simp only [hv4, ↓reduceIte] at hsPost
        obtain ⟨rfl, hs'⟩ := hsPost.elim_pure_left
        rw [hosEq]
        exact ⟨.ptr bs os_, rfl, by simp only [hv4, ↓reduceIte]; exact hs', by simp only [hv4, ↓reduceIte]⟩
      · simp only [hv4, ↓reduceIte] at hsPost
        obtain ⟨rfl, hs'⟩ := hsPost.elim_pure_left
        rw [hodEq]
        exact ⟨.ptr bd od, rfl, by simp only [hv4, ↓reduceIte]; exact hs', by simp only [hv4, ↓reduceIte]⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ngExtNoAlloc_oob (ngExtNoAlloc_newBlocksOk _) hwp_all
    have hsafe := PCM.safe_of_safe_restrict hsafeR
    have hterm := terminatesSafely_of_safe_call (fun s => s == "memset" || s == "callbacks_copy")
      hd hfLat (by decide)
      (by intro p hp; simp [callbacksTU_fn_nghttp3_callbacks_convert_to_latest] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; rcases hsym with rfl | rfl <;> rfl)
      (fun g hg => henum g (by simp at hg; rcases hg with rfl | rfl <;> rfl))
      (fun g hg => by simp at hg; rcases hg with rfl | rfl; exact hctMemset; exact hctCopy) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hsPCM, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hkept' : GlobalsKept os0.errnoBlk m0 m' := fun bx blkx hb0 hne hgk => by
      have hnot : ¬ writes [.ptr bd od] bx := by
        rintro ⟨q, hq, hqb⟩; rw [List.mem_singleton] at hq; subst hq
        exact hdisj bx hqb ⟨blkx, hb0, hne, hgk⟩
      have hpres := kept bx blkx hb0 hne hgk
      exact (hfr.1 bx (by simp [hpres]) hnot).trans hpres
    have htyRet : ValHasCTy nghttp3_callbacks_convert_to_latest_contract.retTy
        (if verBV.toInt = 4 then .ptr bs os_ else .ptr bd od) := by
      split <;> exact Or.inr ⟨_, _, rfl⟩
    refine ⟨fun h => absurd h (by decide), htyRet, ?_, hfr, hkept'⟩
    dsimp only [nghttp3_callbacks_convert_to_latest_contract]
    refine ⟨fun h4 => ?_, fun hne4 => ?_⟩
    · have hv4 : verBV.toInt = 4 := by
        have h := congrArg Int32.toInt h4
        rw [hvInt] at h; exact h
      simp only [hv4, ↓reduceIte]
    · have hvne4 : verBV.toInt ≠ 4 := fun h => hne4 (by
        have : verBV = BitVec.ofInt 32 4 := int32_eq_of_toInt h
        subst this; decide)
      simp only [hvne4, ↓reduceIte] at hsPCM ⊢
      refine ⟨trivial, ?_⟩
      intro b1 o1 b2 o2 bs0 heq1 heq2 hrd0
      rw [hvInt] at hrd0 ⊢
      injection heq1 with h1 h2; subst h1 h2
      injection heq2 with h3 h4; subst h3 h4
      rw [hrdS] at hrd0; injection hrd0 with hbsEq; subst hbsEq
      have hlenFull : (srcBs ++ List.replicate (160 - Nghttp3.Spec.callbacksLen verBV.toInt) (MemByte.byte 0)).length = 160 := by
        rw [List.length_append, List.length_replicate, hlenS]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hver
        rcases hver with h | h | h | h <;> rw [h] <;> decide
      have hrdOut := PCMSt.readBytes
        (hs := hsPCM.conseq (show _ ⊢ PointsToRaw bd od.toInt.toNat Frac.full
          (srcBs ++ List.replicate (160 - Nghttp3.Spec.callbacksLen verBV.toInt) (.byte 0)) ∗
          (BlockInfo bd (BlockMeta.ofBlock blkD) ∗ BlockInfo bs (BlockMeta.ofBlock blkS) ∗
           PointsToRaw bs os_.toInt.toNat Frac.half srcBs) by pcm_cancel))
        (by rw [hlenFull]; decide)
      rwa [hodEq, hlenFull] at hrdOut
  · -- 2. `nghttp3_callbacks_convert_to_old`
    rcases args with _ | ⟨verArg, _ | ⟨destArg, _ | ⟨srcArg, _ | _⟩⟩⟩ <;> try cases hlen
    obtain ⟨verBV, rfl⟩ := hty (.int .i32) verArg (List.Mem.head _)
    have hvInt : (Int32.ofBitVec verBV).toInt = verBV.toInt := Int32.toInt_ofBitVec verBV
    obtain ⟨⟨hloV, hhiV⟩, ⟨⟨bd, od, blkD, rfl, hbD, hrwD, hinD⟩, hdisj⟩, ⟨bs, os_, srcBs, rfl, hrdS⟩, hsep⟩ := hpre
    rw [hvInt] at hinD hrdS hsep
    have hver := int32_ver_mem_1_3 hloV hhiV
    have hver4 : verBV.toInt ∈ ([1, 2, 3, 4] : List Int) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hver ⊢
      rcases hver with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))
    have hcall : ∃ s, callState prog env m os "nghttp3_callbacks_convert_to_old"
        [.int .i32 verBV, .ptr bd od, .ptr bs os_] = some s := by
      unfold callState; rw [hpOld]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    obtain ⟨hloD, hhiD⟩ := inBounds_iff.mp hinD
    have hlimD : od.toInt.toNat + Nghttp3.Spec.callbacksLen verBV.toInt < ptrDiffLimit :=
      Nat.lt_of_le_of_lt hhiD blkD.sizeLt
    have hodEq : Int64.ofInt (od.toInt.toNat : Int) = od := int64_ofInt_toInt_toNat hloD
    have hallow : writes [.ptr bd od] bd := ⟨.ptr bd od, List.Mem.head _, rfl⟩
    obtain ⟨blkS, hbS, hloS, hhiS, hlenS, hsPair⟩ :=
      of_frameHalf_sep_full_and_half (allowed := writes [.ptr bd od]) hsep hallow hbD hloD hhiD hrdS
    have hlimS : os_.toInt.toNat + Nghttp3.Spec.callbacksLen verBV.toInt < ptrDiffLimit :=
      Nat.lt_of_le_of_lt hhiS blkS.sizeLt
    have hosEq : Int64.ofInt (os_.toInt.toNat : Int) = os_ := int64_ofInt_toInt_toNat hloS
    have hd : stepDet prog strict s = some (.callFn "nghttp3_callbacks_convert_to_old"
        (.fnPtr .void [.int .i32, .ptr callbacksTy, .ptr (.const_ callbacksTy)] false)
        [(.int .i32 verBV, .void), (.ptr bd od, .void), (.ptr bs os_, .void)]
        [] .returnVal env [] m os (.stop .void)) := by
      unfold callState at hcall; rw [hpOld] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.int .i32, .ptr callbacksTy, .ptr (.const_ callbacksTy)] false
        [(.int .i32 verBV, .void), (.ptr bd od, .void), (.ptr bs os_, .void)] =
        some [.int .i32 verBV, .ptr bd (Int64.ofInt (od.toInt.toNat : Int)),
              .ptr bs (Int64.ofInt (os_.toInt.toNat : Int))] := by
      rw [hodEq, hosEq]
      simp [coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, ofIntCast]
    have hwp_all : ∀ n, WP prog strict ngExtNoAlloc n s
        (fun rv m' _ =>
          PCMSt m' (PointsToRaw bd od.toInt.toNat Frac.full srcBs)
            (frameHalfPCM m (writes [.ptr bd od])) ∧
          rv = .void) := by
      intro n
      have hOldValid := PCMBodyValid.to_fnValid hfOld ⟨rfl, rfl, rfl⟩
        (fun i => callbacks_convert_to_old_body (n := i) (hCopyValid i) hpCopy
          (by rw [hstat, hgenv]; rfl) (henum _ (by decide))) n
      have hBD : BlockInfo bd (BlockMeta.ofBlock blkD) ⊢
          pexists fun bm => ⌜bm.perm = .rw ∧ od.toInt.toNat + callbacksLen verBV.toInt ≤ bm.size⌝ ∗ BlockInfo bd bm :=
        pexists_intro (BlockMeta.ofBlock blkD) (psep_pure_intro_left ⟨hrwD, hhiD⟩ (Entails.refl _))
      have hBS : BlockInfo bs (BlockMeta.ofBlock blkS) ⊢
          pexists fun bm => ⌜os_.toInt.toNat + callbacksLen verBV.toInt ≤ bm.size⌝ ∗ BlockInfo bs bm :=
        pexists_intro (BlockMeta.ofBlock blkS) (psep_pure_intro_left hhiS (Entails.refl _))
      have hsInit : PCMSt m (callbacksConvertToOldSpec.pre
          (bd, od.toInt.toNat, bs, os_.toInt.toNat, Frac.half, verBV, srcBs)
          [.int .i32 verBV, .ptr bd (Int64.ofInt (od.toInt.toNat : Int)),
           .ptr bs (Int64.ofInt (os_.toInt.toNat : Int))])
          (frameHalfPCM m (writes [.ptr bd od])) := by
        refine (hsPair.conseq ?_).intro_pure_left ⟨rfl, hver, hlenS, hlimD, hlimS⟩
        refine (show _ ⊢ BlockInfo bd (BlockMeta.ofBlock blkD) ∗
          (BlockInfo bs (BlockMeta.ofBlock blkS) ∗
           (Uninit bd od.toInt.toNat (callbacksLen verBV.toInt) ∗ PointsToRaw bs os_.toInt.toNat Frac.half srcBs))
          by pcm_cancel).trans ?_
        exact psep_mono hBD (psep_mono_left hBS)
      refine wp_of_callState_void hd hOldValid rfl hco hsInit trivial ?_
      intro rv m' os' hsPost _
      obtain ⟨rfl, hs'⟩ := hsPost.elim_pure_left
      exact ⟨hs'.drop_left.drop_left.drop_right, rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ngExtNoAlloc_oob (ngExtNoAlloc_newBlocksOk _) hwp_all
    have hsafe := PCM.safe_of_safe_restrict hsafeR
    have hterm := terminatesSafely_of_safe_call (fun s => s == "__assert_fail" || s == "callbacks_copy")
      hd hfOld (by decide)
      (by intro p hp; simp [callbacksTU_fn_nghttp3_callbacks_convert_to_old] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; rcases hsym with rfl | rfl <;> rfl)
      (fun g hg => henum g (by simp at hg; rcases hg with rfl | rfl <;> rfl))
      (fun g hg => by simp at hg; rcases hg with rfl | rfl; exact hctAssert; exact hctCopy) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hsPCM, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hkept' : GlobalsKept os0.errnoBlk m0 m' := fun bx blkx hb0 hne hgk => by
      have hnot : ¬ writes [.ptr bd od] bx := by
        rintro ⟨q, hq, hqb⟩; rw [List.mem_singleton] at hq; subst hq
        exact hdisj bx hqb ⟨blkx, hb0, hne, hgk⟩
      have hpres := kept bx blkx hb0 hne hgk
      exact (hfr.1 bx (by simp [hpres]) hnot).trans hpres
    refine ⟨fun h => absurd h (by decide), rfl, ?_, hfr, hkept'⟩
    intro b1 o1 b2 o2 bs0 heq1 heq2 hrd0
    rw [hvInt] at hrd0 ⊢
    injection heq1 with h1 h2; subst h1 h2
    injection heq2 with h3 h4; subst h3 h4
    rw [hrdS] at hrd0; injection hrd0 with hbsEq; subst hbsEq
    have hrdOut := PCMSt.readBytes (hs := hsPCM.conseq (psep_emp_right _).mpr)
      (by rw [hlenS]; exact callbacksLen_pos hver4)
    rwa [hodEq, hlenS] at hrdOut
  · -- 3. `nghttp3_callbackslen_version`
    obtain ⟨verArg, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    obtain ⟨verBV, rfl⟩ := hty (.int .i32) verArg (List.Mem.head _)
    have hverMem := int32_ver_mem_1_4 hpre.1 hpre.2
    have hcall : ∃ s, callState prog env m os "nghttp3_callbackslen_version" [.int .i32 verBV] = some s := by
      unfold callState; rw [hpCL]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hd : stepDet prog strict s = some (.callFn "nghttp3_callbackslen_version"
        (.fnPtr sizeTy [.int .i32] false) [(.int .i32 verBV, .void)]
        [] .returnVal env [] m os (.stop sizeTy)) := by
      unfold callState at hcall; rw [hpCL] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.int .i32] false [(.int .i32 verBV, .void)] = some [.int .i32 verBV] := by
      simp [coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, ofIntCast]
    have hwp_all : ∀ n, WP prog strict ngExtNoAlloc n s
        (fun rv m' _ => PCMSt m' pemp (frameHalfPCM m (writes [])) ∧
          rv = .int .u64 (BitVec.ofNat 64 (callbacksLen verBV.toInt))) := by
      intro n
      refine wp_of_callState_ret hd (hCLValid n) rfl hco
        (g := verBV) ((of_frameHalf_emp m (writes [])).intro_pure_only ⟨rfl, hverMem⟩) trivial rfl ?_
      intro rv m' os' hsPost _
      obtain ⟨hrv, hsPost'⟩ := hsPost.elim_pure_only; subst hrv
      exact ⟨_, castVal_u64_id m' sizeTy rfl _, hsPost', rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ngExtNoAlloc_oob (ngExtNoAlloc_newBlocksOk _) hwp_all
    have hsafe := PCM.safe_of_safe_restrict hsafeR
    have hterm := terminatesSafely_of_safe_call (fun s => s == "nghttp3_unreachable_fail") hd hfCL (by decide)
      (by intro p hp; simp [callbacksTU_fn_nghttp3_callbackslen_version] at hp; subst hp; rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; subst hsym; rfl)
      (fun g hg => henum g (by simp at hg; subst hg; rfl))
      (fun g hg => by simp at hg; subst hg; exact hctUnreach) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨_, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hfr0 : FramePreserved m m' (nghttp3_callbackslen_version_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [.int .i32 verBV]) :=
      ⟨fun b hb _ => hfr.1 b hb (by simp [writes]), fun b blk h1 h2 _ => hfr.2 b blk h1 h2 (by simp [writes])⟩
    have hkept' : GlobalsKept os0.errnoBlk m0 m' := fun b blk hb0 hne hgk =>
      (hfr.1 b (by simp [kept b blk hb0 hne hgk]) (by simp [writes])).trans (kept b blk hb0 hne hgk)
    refine ⟨fun h => absurd h (by decide), ⟨_, rfl⟩, ?_, hfr0, hkept'⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hverMem
    rcases hverMem with h | h | h | h <;>
      · have hbv : verBV = BitVec.ofInt 32 _ := int32_eq_of_toInt h
        subst hbv; dsimp only [nghttp3_callbackslen_version_contract]; decide

end Nghttp3.Proof.Callbacks
