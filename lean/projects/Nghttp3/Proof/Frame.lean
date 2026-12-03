import Nghttp3.Code.lib.«nghttp3_frame.c»
import Nghttp3.Proof.PCMHelpers
import SepLogic.PCM.AutoPCM

/-!
# `SepLogic.PCM` Verification of `lib/nghttp3_frame.c` (5 Functions)

Proves compositional `SepLogic.PCM` specs (`PCMBodyValid`) for 5 HTTP/3 frame
wire-length computation and teardown functions in `lib/nghttp3_frame.c`:

1. `nghttp3_frame_write_hd_len`
2. `nghttp3_frame_write_goaway_len`
3. `nghttp3_nva_del`
4. `nghttp3_frame_headers_free`
5. `nghttp3_frame_priority_update_free`
-/

namespace Nghttp3.Proof.Frame

open C99 Machine C99.Sem C99.Proof C99.Logic SepLogic.PCM
open Nghttp3.Spec Nghttp3.Lib.Frame Nghttp3.Proof Nghttp3.Proof.PCM

/-! ## 1. Types and Symbolic Struct Layout -/

private abbrev sizeFTy : CTy := .typedef "size_t" (.int .u64)
private abbrev u8FTy : CTy := .typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))
private abbrev i64FTy : CTy := .typedef "int64_t" (.typedef "__int64_t" (.int .i64))
private abbrev u64FTy : CTy := .typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))
private abbrev nvFTy : CTy := .typedef "nghttp3_nv" (.structTy "nghttp3_nv")
private abbrev frHdrTy : CTy := .typedef "nghttp3_frame_headers" (.structTy "nghttp3_frame_headers")
private abbrev frGoawayTy : CTy := .typedef "nghttp3_frame_goaway" (.structTy "nghttp3_frame_goaway")
private abbrev frPriUpdTy : CTy := .typedef "nghttp3_frame_priority_update" (.structTy "nghttp3_frame_priority_update")

/-- Symbolic field layout for HTTP/3 frame structs in `lib/nghttp3_frame.c`. -/
structure FrameLayout (tags : TypeEnv) where
  hdrNvaOff : Nat
  hHdrNva : fieldLayout? tags (.structTy "nghttp3_frame_headers") "nva" = some (hdrNvaOff, .ptr nvFTy)
  goIdOff : Nat
  hGoId : fieldLayout? tags (.structTy "nghttp3_frame_goaway") "id" = some (goIdOff, i64FTy)
  puTypeOff : Nat
  puElemIdOff : Nat
  puDataOff : Nat
  puDatalenOff : Nat
  hPuType : fieldLayout? tags (.structTy "nghttp3_frame_priority_update") "type" = some (puTypeOff, u64FTy)
  hPuElemId : fieldLayout? tags (.structTy "nghttp3_frame_priority_update") "pri_elem_id" = some (puElemIdOff, i64FTy)
  hPuData : fieldLayout? tags (.structTy "nghttp3_frame_priority_update") "data" = some (puDataOff, .ptr u8FTy)
  hPuDatalen : fieldLayout? tags (.structTy "nghttp3_frame_priority_update") "datalen" = some (puDatalenOff, sizeFTy)

theorem FrameLayout.hdrNvaTy {tags : TypeEnv} (L : FrameLayout tags) :
    fieldLayout? tags frHdrTy "nva" = some (L.hdrNvaOff, .ptr nvFTy) := by
  simpa [fieldLayout?, CTy.unqual, frHdrTy] using L.hHdrNva
theorem FrameLayout.goIdConstTy {tags : TypeEnv} (L : FrameLayout tags) :
    fieldLayout? tags (.const_ frGoawayTy) "id" = some (L.goIdOff, i64FTy) := by
  simpa [fieldLayout?, CTy.unqual, frGoawayTy] using L.hGoId
theorem FrameLayout.puTypeConstTy {tags : TypeEnv} (L : FrameLayout tags) :
    fieldLayout? tags (.const_ frPriUpdTy) "type" = some (L.puTypeOff, u64FTy) := by
  simpa [fieldLayout?, CTy.unqual, frPriUpdTy] using L.hPuType
theorem FrameLayout.puElemIdConstTy {tags : TypeEnv} (L : FrameLayout tags) :
    fieldLayout? tags (.const_ frPriUpdTy) "pri_elem_id" = some (L.puElemIdOff, i64FTy) := by
  simpa [fieldLayout?, CTy.unqual, frPriUpdTy] using L.hPuElemId
theorem FrameLayout.puDataTy {tags : TypeEnv} (L : FrameLayout tags) :
    fieldLayout? tags frPriUpdTy "data" = some (L.puDataOff, .ptr u8FTy) := by
  simpa [fieldLayout?, CTy.unqual, frPriUpdTy] using L.hPuData
theorem FrameLayout.puDatalenConstTy {tags : TypeEnv} (L : FrameLayout tags) :
    fieldLayout? tags (.const_ frPriUpdTy) "datalen" = some (L.puDatalenOff, sizeFTy) := by
  simpa [fieldLayout?, CTy.unqual, frPriUpdTy] using L.hPuDatalen

/-! ## 2. Compositional Spec for `nghttp3_put_uvarintlen` & Helpers -/

/-- Pure byte-width of a QUIC uvarint (`1, 2, 4, 8`). -/
def uvarintWidth (n : BitVec 64) : Nat :=
  if n.toNat < 64 then 1 else if n.toNat < 16384 then 2 else if n.toNat < 1073741824 then 4 else 8

/-- Compositional PCM spec for `nghttp3_put_uvarintlen(n)`. -/
def putUvarintLenSpec : PCMFnSpec where
  paramTys := [u64FTy]
  retTy := sizeFTy
  ghost := BitVec 64
  pre := fun n args => ⌜args = [.int .u64 n] ∧ n.toNat < 2 ^ 62⌝
  post := fun n _ rv => ⌜rv = .int .u64 (BitVec.ofNat 64 (uvarintWidth n))⌝

private theorem uvarintWidth_le_8 (n : BitVec 64) : uvarintWidth n ≤ 8 := by
  unfold uvarintWidth
  split
  · omega
  · split
    · omega
    · split <;> omega

private theorem castVal_u64_id_f (m : Mem) (ty : CTy) (hu : ty.unqual = .int .u64) (v : BitVec 64) :
    castVal m ty (.int .u64 v) = some (.int .u64 v) := by
  unfold castVal; rw [hu]
  simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, IntKind.signed, ofIntCast, Bool.false_eq_true,
    ↓reduceIte, Option.some.injEq]
  congr 1; apply BitVec.eq_of_toNat_eq; simp [IntKind.bits]

private theorem bv64_ofInt_toInt_eq (v : BitVec 64) (hv : v.toNat < 2 ^ 63) :
    BitVec.ofInt 64 v.toInt = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toInt_eq_toNat_cond]
  have h2 : 2 * v.toNat < 2 ^ 64 := by omega
  simp [h2]

private theorem psep_pull_third (A B C : PProp) : A ∗ (B ∗ C) ⊢ C ∗ (A ∗ B) :=
  (psep_comm A (B ∗ C)).mp.trans
    ((psep_assoc B C A).mp.trans
      ((psep_comm B (C ∗ A)).mp.trans
        (psep_assoc C A B).mp))

private theorem psep_pair_mid (A B C D : PProp) : (A ∗ B) ∗ (C ∗ D) ⊢ (D ∗ B) ∗ (A ∗ C) :=
  (psep_assoc A B (C ∗ D)).mp.trans
    ((psep_mono_right ((psep_assoc B C D).mpr.trans ((psep_comm (B ∗ C) D).mp.trans
      ((psep_mono_right (psep_comm B C).mp).trans (psep_assoc D C B).mpr)))).trans
      ((psep_comm A ((D ∗ C) ∗ B)).mp.trans
        ((psep_assoc (D ∗ C) B A).mp.trans
          ((psep_mono_left (psep_comm D C).mp).trans
            ((psep_assoc C D (B ∗ A)).mp.trans
              ((psep_comm C (D ∗ (B ∗ A))).mp.trans
                ((psep_assoc D (B ∗ A) C).mp.trans
                  ((psep_mono_right ((psep_assoc B A C).mp.trans (psep_comm B (A ∗ C)).mp)).trans
                    ((psep_assoc D (A ∗ C) B).mpr.trans
                      ((psep_mono_left (psep_comm D (A ∗ C)).mp).trans
                        ((psep_assoc (A ∗ C) D B).mp.trans
                          (psep_comm (A ∗ C) (D ∗ B)).mp)))))))))))

/-! ## 3. `nghttp3_frame_write_hd_len` -/

def frameWriteHdLenSpec : PCMFnSpec where
  paramTys := [u64FTy, u64FTy]
  retTy := sizeFTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    let (ty, plen) := g
    ⌜args = [.int .u64 ty, .int .u64 plen] ∧ ty.toNat < 2 ^ 62 ∧ plen.toNat < 2 ^ 62⌝
  post := fun g _ rv =>
    let (ty, plen) := g
    ⌜rv = .int .u64 (BitVec.ofNat 64 (uvarintWidth ty + uvarintWidth plen))⌝

theorem frame_write_hd_len_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hPutLen : PCMFnValid prog cfg ext n "nghttp3_put_uvarintlen" putUvarintLenSpec)
    (hproto : prog.fnProtos "nghttp3_put_uvarintlen" = some (sizeFTy, [u64FTy], false))
    (hlook : (prog.fnStatics "nghttp3_frame_write_hd_len" ++ prog.globalEnv).lookup "nghttp3_put_uvarintlen" = none)
    (henum : enumConst? prog.tags "nghttp3_put_uvarintlen" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_frame_write_hd_len"
      frameTU_fn_nghttp3_frame_write_hd_len frameWriteHdLenSpec := by
  pcm_enter
  rcases _g with ⟨ty, plen⟩
  dsimp only [frameWriteHdLenSpec] at _hSt hk
  obtain ⟨⟨hargs, hty, hplen⟩, hSt0⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1 hrest; injection hrest with ha2
  injection ha1 with _ ha1'; injection ha2 with _ ha2'
  rw [ha1', ha2'] at _hSt; clear ha1' ha2'
  pcm_steps
  have hco1 : coerceCallArgs _m [u64FTy] false [(.int .u64 ty, u64FTy)] = some [.int .u64 ty] := by
    unfold coerceCallArgs; simp [castVal_u64_id_f _ u64FTy rfl]
  refine WP.call_args_pcm ty hPutLen rfl hco1
    (_hSt.conseq (by
      dsimp only [putUvarintLenSpec]
      exact (psep_emp_left _).mpr.trans (psep_mono_left (ppure_intro ⟨rfl, hty⟩))))
    trivial ?_
  intro rv1 m1 os1 hPost1 _
  dsimp only [putUvarintLenSpec] at hPost1
  obtain ⟨rfl, _hSt⟩ := hPost1.elim_pure_left
  clear hPost1
  pcm_steps
  have hco2 : coerceCallArgs m1 [u64FTy] false [(.int .u64 plen, u64FTy)] = some [.int .u64 plen] := by
    unfold coerceCallArgs; simp [castVal_u64_id_f _ u64FTy rfl]
  refine WP.call_args_pcm plen hPutLen rfl hco2
    (_hSt.conseq (by
      dsimp only [putUvarintLenSpec]
      exact (psep_emp_left _).mpr.trans (psep_mono_left (ppure_intro ⟨rfl, hplen⟩))))
    trivial ?_
  intro rv2 m2 os2 hPost2 _
  dsimp only [putUvarintLenSpec] at hPost2
  obtain ⟨rfl, _hSt⟩ := hPost2.elim_pure_left
  clear hPost2
  pcm_steps
  simp only [IntKind.usualArith, IntKind.signed, Bool.false_eq_true, ↓reduceIte]
  congr 1; apply BitVec.eq_of_toNat_eq
  have h1 := uvarintWidth_le_8 ty
  have h2 := uvarintWidth_le_8 plen
  simp [IntKind.bits]; omega

/-! ## 4. `nghttp3_frame_write_goaway_len` -/

def frameWriteGoawayLenSpec (tags : TypeEnv) (L : FrameLayout tags) (q : Frac) : PCMFnSpec where
  paramTys := [.ptr u64FTy, .ptr (.const_ frGoawayTy)]
  retTy := sizeFTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64
  pre := fun g args =>
    let (plB, plO, frB, frO, idv) := g
    ⌜args = [.ptr plB (Int64.ofInt (plO : Int)), .ptr frB (Int64.ofInt (frO : Int))] ∧
      frO + L.goIdOff + 8 < ptrDiffLimit ∧ idv.toNat < 2 ^ 62⌝ ∗
    PointsToAny tags plB plO u64FTy ∗
    PointsTo tags frB (frO + L.goIdOff) q i64FTy (.int .i64 idv)
  post := fun g _ rv =>
    let (plB, plO, frB, frO, idv) := g
    let plen := uvarintWidth idv
    (pexists fun (tot : BitVec 64) => ⌜rv = .int .u64 tot⌝) ∗
    PointsToRW tags plB plO u64FTy (.int .u64 (BitVec.ofNat 64 plen)) ∗
    PointsTo tags frB (frO + L.goIdOff) q i64FTy (.int .i64 idv)

theorem frame_write_goaway_len_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : FrameLayout prog.tags) (q : Frac)
    (hPutLen : PCMFnValid prog cfg ext n "nghttp3_put_uvarintlen" putUvarintLenSpec)
    (hproto : prog.fnProtos "nghttp3_put_uvarintlen" = some (sizeFTy, [u64FTy], false))
    (hlook : (prog.fnStatics "nghttp3_frame_write_goaway_len" ++ prog.globalEnv).lookup "nghttp3_put_uvarintlen" = none)
    (henum : enumConst? prog.tags "nghttp3_put_uvarintlen" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_frame_write_goaway_len"
      frameTU_fn_nghttp3_frame_write_goaway_len (frameWriteGoawayLenSpec prog.tags L q) := by
  pcm_enter
  rcases _g with ⟨plB, plO, frB, frO, idv⟩
  dsimp only [frameWriteGoawayLenSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim, hid⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1 hrest; injection hrest with ha2
  subst ha1 ha2
  have hflId := L.goIdConstTy
  pcm_steps
  have hidEq : BitVec.ofInt 64 idv.toInt = idv := bv64_ofInt_toInt_eq idv (by omega)
  have hco1 : coerceCallArgs _m [u64FTy] false [(.int .u64 (BitVec.ofInt 64 idv.toInt), u64FTy)] = some [.int .u64 idv] := by
    rw [hidEq]; unfold coerceCallArgs; simp [castVal_u64_id_f _ u64FTy rfl]
  refine WP.call_args_pcm idv hPutLen rfl hco1
    (_hSt.conseq (by
      dsimp only [putUvarintLenSpec]
      exact (psep_emp_left _).mpr.trans (psep_mono_left (ppure_intro ⟨rfl, hid⟩))))
    trivial ?_
  intro rv1 m1 os1 hPost1 _
  dsimp only [putUvarintLenSpec] at hPost1
  obtain ⟨rfl, _hSt⟩ := hPost1.elim_pure_left
  clear hPost1
  pcm_steps
  have hco2 : coerceCallArgs _m [u64FTy] false [(.int .u32 7#32, .int .u32)] = some [.int .u64 7#64] := by
    unfold coerceCallArgs castVal; simp [u64FTy, CTy.isVoid, CTy.intKind?, CTy.unqual, IntKind.signed, ofIntCast]
    decide
  refine WP.call_args_pcm 7#64 hPutLen rfl hco2
    (_hSt.conseq (by
      dsimp only [putUvarintLenSpec]
      exact (psep_emp_left _).mpr.trans (psep_mono_left (ppure_intro ⟨rfl, by decide⟩))))
    trivial ?_
  intro rv2 m2 os2 hPost2 _
  dsimp only [putUvarintLenSpec] at hPost2
  obtain ⟨rfl, _hSt⟩ := hPost2.elim_pure_left
  clear hPost2
  pcm_steps
  have hplenLt : (BitVec.ofNat 64 (uvarintWidth idv)).toNat < 2 ^ 62 := by
    have := uvarintWidth_le_8 idv
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : uvarintWidth idv < 2 ^ 64)]; omega
  have hco3 : coerceCallArgs m2 [u64FTy] false
      [(.int .u64 (BitVec.ofNat 64 (uvarintWidth idv)), sizeFTy)] =
      some [.int .u64 (BitVec.ofNat 64 (uvarintWidth idv))] := by
    unfold coerceCallArgs; simp [castVal_u64_id_f _ u64FTy rfl]
  refine WP.call_args_pcm (BitVec.ofNat 64 (uvarintWidth idv)) hPutLen rfl hco3
    (_hSt.conseq (by
      dsimp only [putUvarintLenSpec]
      exact (psep_emp_left _).mpr.trans (psep_mono_left (ppure_intro ⟨rfl, hplenLt⟩))))
    trivial ?_
  intro rv3 m3 os3 hPost3 _
  dsimp only [putUvarintLenSpec] at hPost3
  obtain ⟨rfl, _hSt⟩ := hPost3.elim_pure_left
  clear hPost3
  pcm_steps
  exact (psep_emp_left _).mpr.trans (psep_mono_left (pexists_intro _ (ppure_intro rfl)))

/-! ## 5. Frame & NVA Teardown (`nghttp3_nva_del`, `nghttp3_frame_headers_free`, `nghttp3_frame_priority_update_free`) -/

def nvaDelSpec (memPred : BlockId → Nat → PProp) : PCMFnSpec where
  paramTys := [.ptr nvFTy, .ptr (.const_ ngMemTy)]
  retTy := .void
  ghost := Val × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    let (nvaV, mb, mo, bufB, sz) := g
    ⌜args = [nvaV, .ptr mb (Int64.ofInt (mo : Int))]⌝ ∗ memPred mb mo ∗
    PCMOrNullHeap nvaV bufB sz
  post := fun g _ rv =>
    let (_, mb, mo, _, _) := g
    ⌜rv = .void⌝ ∗ memPred mb mo

theorem nva_del_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {memPred : BlockId → Nat → PProp}
    (hFree : PCMFnValid prog cfg ext n "nghttp3_mem_free" (ngMemFreeSpec memPred))
    (hproto : prog.fnProtos "nghttp3_mem_free" = some (.void, [.ptr (.const_ ngMemTy), .ptr .void], false))
    (hlook : (prog.fnStatics "nghttp3_nva_del" ++ prog.globalEnv).lookup "nghttp3_mem_free" = none)
    (henum : enumConst? prog.tags "nghttp3_mem_free" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_nva_del"
      frameTU_fn_nghttp3_nva_del (nvaDelSpec memPred) := by
  pcm_enter
  rcases _g with ⟨nvaV, mb, mo, bufB, sz⟩
  dsimp only [nvaDelSpec] at _hSt hk
  obtain ⟨hargs, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt
  injection hargs with ha1 hrest; injection hrest with ha2
  rw [ha1] at hSt0; subst ha2
  have hcanNva : C99.Logic.Canon .ptr nvaV :=
    PCMSt.orNullHeap_canon (hSt0.conseq (psep_pull_third _ _ _))
  have _hSt := hSt0; clear hSt0
  pcm_steps
  have hco : coerceCallArgs _m [.ptr (.const_ ngMemTy), .ptr .void] false
      [(.ptr mb (Int64.ofInt (mo : Int)), .ptr (.const_ ngMemTy)), (nvaV, .ptr nvFTy)] =
      some [.ptr mb (Int64.ofInt (mo : Int)), nvaV] :=
    coerceCallArgs_cons rfl (coerceCallArgs_cons (castVal_ptr_canon rfl hcanNva) coerceCallArgs_nil)
  refine WP.call_args_pcm (S := ngMemFreeSpec memPred) (mb, mo, nvaV, bufB, sz) hFree rfl hco
    (_hSt.conseq (by
      dsimp only [ngMemFreeSpec]
      exact (psep_comm _ _).mp.trans (psep_mono_left (psep_pure_intro_left rfl (Entails.refl _)))))
    trivial ?_
  intro rv m1 os1 hPost _
  dsimp only [ngMemFreeSpec] at hPost
  obtain ⟨rfl, _hSt⟩ := (hPost.conseq (psep_assoc _ _ _).mp).elim_pure_left
  clear hPost
  pcm_steps

def frameHeadersFreeSpec (tags : TypeEnv) (L : FrameLayout tags) (memPred : BlockId → Nat → PProp) (q : Frac) : PCMFnSpec where
  paramTys := [.ptr frHdrTy, .ptr (.const_ ngMemTy)]
  retTy := .void
  ghost := Val × BlockId × Nat × Val × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    let (frV, frB, frO, nvaV, mb, mo, bufB, sz) := g
    ⌜args = [frV, .ptr mb (Int64.ofInt (mo : Int))]⌝ ∗ memPred mb mo ∗
    (por ⌜frV = .null⌝
      (⌜frV = .ptr frB (Int64.ofInt (frO : Int)) ∧ frO + L.hdrNvaOff + 8 < ptrDiffLimit⌝ ∗
       PointsTo tags frB (frO + L.hdrNvaOff) q (.ptr nvFTy) nvaV ∗
       PCMOrNullHeap nvaV bufB sz))
  post := fun g _ rv =>
    let (frV, frB, frO, nvaV, mb, mo, _, _) := g
    ⌜rv = .void⌝ ∗ memPred mb mo ∗
    (por ⌜frV = .null⌝
      (⌜frV = .ptr frB (Int64.ofInt (frO : Int)) ∧ frO + L.hdrNvaOff + 8 < ptrDiffLimit⌝ ∗
       PointsTo tags frB (frO + L.hdrNvaOff) q (.ptr nvFTy) nvaV))

theorem frame_headers_free_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : FrameLayout prog.tags) {memPred : BlockId → Nat → PProp} (q : Frac)
    (hDel : PCMFnValid prog cfg ext n "nghttp3_nva_del" (nvaDelSpec memPred))
    (hproto : prog.fnProtos "nghttp3_nva_del" = some (.void, [.ptr nvFTy, .ptr (.const_ ngMemTy)], false))
    (hlook : (prog.fnStatics "nghttp3_frame_headers_free" ++ prog.globalEnv).lookup "nghttp3_nva_del" = none)
    (henum : enumConst? prog.tags "nghttp3_nva_del" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_frame_headers_free"
      frameTU_fn_nghttp3_frame_headers_free (frameHeadersFreeSpec prog.tags L memPred q) := by
  pcm_enter
  rcases _g with ⟨frV, frB, frO, nvaV, mb, mo, bufB, sz⟩
  dsimp only [frameHeadersFreeSpec] at _hSt hk
  obtain ⟨hargs, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt
  injection hargs with ha1 hrest; injection hrest with ha2
  rw [ha1] at hSt0; subst ha2
  rcases PCMSt.elim_or_sep (hSt0.conseq (psep_pull_third _ _ _)) with hNull | hNonNull
  · obtain ⟨rfl, _hSt⟩ := hNull.elim_pure_left
    pcm_steps
    · exact (psep_emp_right _).mpr.trans (psep_mono_right ((ppure_intro trivial).trans por_inl))
    · contradiction
  · obtain ⟨⟨rfl, hlim⟩, _hSt⟩ := (hNonNull.conseq (psep_assoc _ _ _).mp).elim_pure_left
    have hflNva := L.hdrNvaTy
    have hcanNva : C99.Logic.Canon .ptr nvaV :=
      PCMSt.orNullHeap_canon (_hSt.conseq ((psep_mono_left (psep_comm _ _).mp).trans (psep_assoc _ _ _).mp))
    pcm_steps
    · contradiction
    have hco : coerceCallArgs _m [.ptr nvFTy, .ptr (.const_ ngMemTy)] false
        [(nvaV, .ptr nvFTy), (.ptr mb (Int64.ofInt (mo : Int)), .ptr (.const_ ngMemTy))] =
        some [nvaV, .ptr mb (Int64.ofInt (mo : Int))] :=
      coerceCallArgs_cons (castVal_ptr_canon rfl hcanNva) (coerceCallArgs_cons rfl coerceCallArgs_nil)
    refine WP.call_args_pcm (S := nvaDelSpec memPred) (nvaV, mb, mo, bufB, sz) hDel rfl hco
      (_hSt.conseq (by
        dsimp only [nvaDelSpec]
        exact (psep_pair_mid _ _ _ _).trans (psep_mono_left (psep_pure_intro_left rfl (Entails.refl _)))))
      trivial ?_
    intro rv m1 os1 hPost _
    dsimp only [nvaDelSpec] at hPost
    obtain ⟨rfl, _hSt⟩ := (hPost.conseq (psep_assoc _ _ _).mp).elim_pure_left
    clear hPost
    pcm_steps
    exact (show _ ⊢ memPred mb mo ∗ PointsTo prog.tags frB (frO + L.hdrNvaOff) q (.ptr nvFTy) nvaV by pcm_cancel).trans
      (psep_mono_right ((psep_pure_intro_left ⟨trivial, hlim⟩ (Entails.refl _)).trans por_inr))

def framePriUpdFreeSpec (tags : TypeEnv) (L : FrameLayout tags) (memPred : BlockId → Nat → PProp) (q : Frac) : PCMFnSpec where
  paramTys := [.ptr frPriUpdTy, .ptr (.const_ ngMemTy)]
  retTy := .void
  ghost := Val × BlockId × Nat × Val × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    let (frV, frB, frO, dataV, mb, mo, bufB, sz) := g
    ⌜args = [frV, .ptr mb (Int64.ofInt (mo : Int))]⌝ ∗ memPred mb mo ∗
    (por ⌜frV = .null⌝
      (⌜frV = .ptr frB (Int64.ofInt (frO : Int)) ∧ frO + L.puDataOff + 8 < ptrDiffLimit⌝ ∗
       PointsTo tags frB (frO + L.puDataOff) q (.ptr u8FTy) dataV ∗
       PCMOrNullHeap dataV bufB sz))
  post := fun g _ rv =>
    let (frV, frB, frO, dataV, mb, mo, _, _) := g
    ⌜rv = .void⌝ ∗ memPred mb mo ∗
    (por ⌜frV = .null⌝
      (⌜frV = .ptr frB (Int64.ofInt (frO : Int)) ∧ frO + L.puDataOff + 8 < ptrDiffLimit⌝ ∗
       PointsTo tags frB (frO + L.puDataOff) q (.ptr u8FTy) dataV))

theorem frame_priority_update_free_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : FrameLayout prog.tags) {memPred : BlockId → Nat → PProp} (q : Frac)
    (hFree : PCMFnValid prog cfg ext n "nghttp3_mem_free" (ngMemFreeSpec memPred))
    (hproto : prog.fnProtos "nghttp3_mem_free" = some (.void, [.ptr (.const_ ngMemTy), .ptr .void], false))
    (hlook : (prog.fnStatics "nghttp3_frame_priority_update_free" ++ prog.globalEnv).lookup "nghttp3_mem_free" = none)
    (henum : enumConst? prog.tags "nghttp3_mem_free" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_frame_priority_update_free"
      frameTU_fn_nghttp3_frame_priority_update_free (framePriUpdFreeSpec prog.tags L memPred q) := by
  pcm_enter
  rcases _g with ⟨frV, frB, frO, dataV, mb, mo, bufB, sz⟩
  dsimp only [framePriUpdFreeSpec] at _hSt hk
  obtain ⟨hargs, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt
  injection hargs with ha1 hrest; injection hrest with ha2
  rw [ha1] at hSt0; subst ha2
  rcases PCMSt.elim_or_sep (hSt0.conseq (psep_pull_third _ _ _)) with hNull | hNonNull
  · obtain ⟨rfl, _hSt⟩ := hNull.elim_pure_left
    pcm_steps
    · exact (psep_emp_right _).mpr.trans (psep_mono_right ((ppure_intro trivial).trans por_inl))
    · contradiction
  · obtain ⟨⟨rfl, hlim⟩, _hSt⟩ := (hNonNull.conseq (psep_assoc _ _ _).mp).elim_pure_left
    have hflData := L.puDataTy
    have hcanData : C99.Logic.Canon .ptr dataV :=
      PCMSt.orNullHeap_canon (_hSt.conseq ((psep_mono_left (psep_comm _ _).mp).trans (psep_assoc _ _ _).mp))
    pcm_steps
    · contradiction
    have hco : coerceCallArgs _m [.ptr (.const_ ngMemTy), .ptr .void] false
        [(.ptr mb (Int64.ofInt (mo : Int)), .ptr (.const_ ngMemTy)), (dataV, .ptr u8FTy)] =
        some [.ptr mb (Int64.ofInt (mo : Int)), dataV] :=
      coerceCallArgs_cons rfl (coerceCallArgs_cons (castVal_ptr_canon rfl hcanData) coerceCallArgs_nil)
    refine WP.call_args_pcm (S := ngMemFreeSpec memPred) (mb, mo, dataV, bufB, sz) hFree rfl hco
      (_hSt.conseq (by
        dsimp only [ngMemFreeSpec]
        exact (psep_pair_mid _ _ _ _).trans (psep_mono_left (psep_pure_intro_left rfl (Entails.refl _)))))
      trivial ?_
    intro rv m1 os1 hPost _
    dsimp only [ngMemFreeSpec] at hPost
    obtain ⟨rfl, _hSt⟩ := (hPost.conseq (psep_assoc _ _ _).mp).elim_pure_left
    clear hPost
    pcm_steps
    exact (show _ ⊢ memPred mb mo ∗ PointsTo prog.tags frB (frO + L.puDataOff) q (.ptr u8FTy) dataV by pcm_cancel).trans
      (psep_mono_right ((psep_pure_intro_left ⟨trivial, hlim⟩ (Entails.refl _)).trans por_inr))

end Nghttp3.Proof.Frame
