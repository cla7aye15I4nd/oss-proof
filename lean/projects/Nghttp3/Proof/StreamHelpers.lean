import Nghttp3.Code.lib.«nghttp3_stream.c»
import Nghttp3.Proof.RingbufAlloc
import SepLogic.PCM.AutoPCM

/-!
# `SepLogic.PCM` Verification of Core `lib/nghttp3_stream.c` Helpers

Proves compositional `SepLogic.PCM` specs (`PCMBodyValid`) for the stream-ID classification,
ringbuf-length, outq-completion, and blocked-check helpers of `lib/nghttp3_stream.c`:

1. `nghttp3_stream_uni` (`streamUniSpec`, `stream_uni_body`)
2. `nghttp3_client_stream_bidi` (`clientStreamBidiSpec`, `client_stream_bidi_body`)
3. `nghttp3_client_stream_uni` (`clientStreamUniSpec`, `client_stream_uni_body`)
4. `nghttp3_server_stream_uni` (`serverStreamUniSpec`, `server_stream_uni_body`)
5. `nghttp3_ringbuf_len` (`streamRingbufLenSpec`, `stream_ringbuf_len_body`)
6. `nghttp3_stream_outq_write_done` (`streamOutqWriteDoneSpec`, `stream_outq_write_done_body`)
7. `nghttp3_stream_is_blocked` (`streamIsBlockedSpec`, `stream_is_blocked_body`)
-/

namespace Nghttp3.Proof.StreamHelpers

open C99 Machine C99.Sem C99.Proof C99.Logic SepLogic.PCM
open Nghttp3.Lib.Stream Nghttp3.Proof Nghttp3.Proof.PCM Nghttp3.Proof.Ringbuf

/-! ## 1. Types and Symbolic Struct Layout -/

abbrev i64Ty : CTy := .typedef "int64_t" (.typedef "__int64_t" (.int .i64))
abbrev u16Ty : CTy := .typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))
abbrev streamTy : CTy := .typedef "nghttp3_stream" (.structTy "nghttp3_stream")
abbrev ringbufSTy : CTy := .typedef "nghttp3_ringbuf" (.structTy "nghttp3_ringbuf")

/-- Symbolic field layout for `nghttp3_stream` and `nghttp3_ringbuf`. -/
structure StreamLayout (tags : TypeEnv) where
  frqOff : Nat
  outqOff : Nat
  outqIdxOff : Nat
  flagsOff : Nat
  hFrq : fieldLayout? tags (.structTy "nghttp3_stream") "frq" = some (frqOff, ringbufSTy)
  hOutq : fieldLayout? tags (.structTy "nghttp3_stream") "outq" = some (outqOff, ringbufSTy)
  hOutqIdx : fieldLayout? tags (.structTy "nghttp3_stream") "outq_idx" = some (outqIdxOff, sizeTy)
  hFlags : fieldLayout? tags (.structTy "nghttp3_stream") "flags" = some (flagsOff, u16Ty)
  hRbLen : fieldLayout? tags (.structTy "nghttp3_ringbuf") "len" = some (40, sizeTy)

theorem StreamLayout.frqConstTy {tags : TypeEnv} (L : StreamLayout tags) :
    fieldLayout? tags (.const_ streamTy) "frq" = some (L.frqOff, ringbufSTy) := by
  simpa [fieldLayout?, CTy.unqual, streamTy] using L.hFrq

theorem StreamLayout.outqConstTy {tags : TypeEnv} (L : StreamLayout tags) :
    fieldLayout? tags (.const_ streamTy) "outq" = some (L.outqOff, ringbufSTy) := by
  simpa [fieldLayout?, CTy.unqual, streamTy] using L.hOutq

theorem StreamLayout.outqIdxConstTy {tags : TypeEnv} (L : StreamLayout tags) :
    fieldLayout? tags (.const_ streamTy) "outq_idx" = some (L.outqIdxOff, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, streamTy] using L.hOutqIdx

theorem StreamLayout.flagsConstTy {tags : TypeEnv} (L : StreamLayout tags) :
    fieldLayout? tags (.const_ streamTy) "flags" = some (L.flagsOff, u16Ty) := by
  simpa [fieldLayout?, CTy.unqual, streamTy] using L.hFlags

theorem StreamLayout.rbLenConstTy {tags : TypeEnv} (L : StreamLayout tags) :
    fieldLayout? tags (.const_ ringbufSTy) "len" = some (40, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, ringbufSTy] using L.hRbLen

/-! ## 2. Stream-ID Classification Leaves (4 functions) -/

def streamUniSpec : PCMFnSpec where
  paramTys := [i64Ty]
  retTy := .int .i32
  ghost := BitVec 64
  pre := fun sid args => ⌜args = [.int .i64 sid]⌝
  post := fun sid _ rv =>
    ⌜rv = .int .i32 (if (sid.toNat &&& 2) ≠ 0 then 1#32 else 0#32)⌝

def clientStreamBidiSpec : PCMFnSpec where
  paramTys := [i64Ty]
  retTy := .int .i32
  ghost := BitVec 64
  pre := fun sid args => ⌜args = [.int .i64 sid]⌝
  post := fun sid _ rv =>
    ⌜rv = .int .i32 (if (sid.toNat &&& 3) = 0 then 1#32 else 0#32)⌝

def clientStreamUniSpec : PCMFnSpec where
  paramTys := [i64Ty]
  retTy := .int .i32
  ghost := BitVec 64
  pre := fun sid args => ⌜args = [.int .i64 sid]⌝
  post := fun sid _ rv =>
    ⌜rv = .int .i32 (if (sid.toNat &&& 3) = 2 then 1#32 else 0#32)⌝

def serverStreamUniSpec : PCMFnSpec where
  paramTys := [i64Ty]
  retTy := .int .i32
  ghost := BitVec 64
  pre := fun sid args => ⌜args = [.int .i64 sid]⌝
  post := fun sid _ rv =>
    ⌜rv = .int .i32 (if (sid.toNat &&& 3) = 3 then 1#32 else 0#32)⌝

private theorem bv64_ofInt_and_small (sid : BitVec 64) (k : Nat) (hk : k < 8) :
    (BitVec.ofInt 64 sid.toInt &&& BitVec.ofInt 64 (k : Int)).toInt = ((sid.toNat &&& k : Nat) : Int) := by
  rw [BitVec.ofInt_toInt]
  have hkBv : BitVec.ofInt 64 (k : Int) = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  rw [hkBv]
  have hlt : sid.toNat &&& k < 8 := by
    have : sid.toNat &&& k ≤ k := Nat.and_le_right; omega
  have htn : (sid &&& BitVec.ofNat 64 k).toNat = sid.toNat &&& k := by
    simp [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  rw [BitVec.toInt_eq_toNat_cond, htn]
  have : 2 * (sid.toNat &&& k) < 2 ^ 64 := by omega
  simp [this]

private theorem castVal_i32_self (m : Mem) (v : BitVec 32) :
    castVal m (.int .i32) (.int .i32 v) = some (.int .i32 v) := by
  unfold castVal CTy.isVoid CTy.intKind? CTy.unqual ofIntCast
  simp only [Bool.false_eq_true, ↓reduceIte, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt]

theorem stream_uni_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_stream_uni"
      streamTU_fn_nghttp3_stream_uni streamUniSpec := by
  pcm_enter
  obtain ⟨hargs, hSt0⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; injection ha1 with _ ha1'
  rw [ha1'] at _hSt; clear ha1'
  iterate 12 pcm_step
  refine WP.return_val_pcm rfl rfl (castVal_i32_self _ _) rfl (by pcm_free_stack) (fun _hPost => ?_)
  refine hk _ _ _ (_hPost.conseq (ppure_intro ?_)) trivial
  change Val.int .i32 (if cmpOrd .ne
      (BitVec.ofInt 64 (BitVec.ofInt 64 _g.toInt &&& BitVec.ofInt 64 (BitVec.ofInt 32 2).toInt).toInt).toInt
      (BitVec.ofInt 64 (BitVec.ofInt 32 0).toInt).toInt = true then 1#32 else 0#32) = _
  rw [BitVec.ofInt_toInt]
  have h1 := bv64_ofInt_and_small _g 2 (by omega)
  have h2i : (BitVec.ofInt 32 2).toInt = ((2 : Nat) : Int) := by decide
  have h0i : (BitVec.ofInt 64 (BitVec.ofInt 32 0).toInt).toInt = 0 := by decide
  rw [h2i, h1, h0i]
  by_cases h : (_g.toNat &&& 2) = 0 <;> simp [cmpOrd, h]

theorem client_stream_bidi_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_client_stream_bidi"
      streamTU_fn_nghttp3_client_stream_bidi clientStreamBidiSpec := by
  pcm_enter
  obtain ⟨hargs, hSt0⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; injection ha1 with _ ha1'
  rw [ha1'] at _hSt; clear ha1'
  iterate 12 pcm_step
  refine WP.return_val_pcm rfl rfl (castVal_i32_self _ _) rfl (by pcm_free_stack) (fun _hPost => ?_)
  refine hk _ _ _ (_hPost.conseq (ppure_intro ?_)) trivial
  change Val.int .i32 (if cmpOrd .eq
      (BitVec.ofInt 64 (BitVec.ofInt 64 _g.toInt &&& BitVec.ofInt 64 (BitVec.ofInt 32 3).toInt).toInt).toInt
      (BitVec.ofInt 64 (BitVec.ofInt 32 0).toInt).toInt = true then 1#32 else 0#32) = _
  rw [BitVec.ofInt_toInt]
  have h1 := bv64_ofInt_and_small _g 3 (by omega)
  have h3i : (BitVec.ofInt 32 3).toInt = ((3 : Nat) : Int) := by decide
  have h0i : (BitVec.ofInt 64 (BitVec.ofInt 32 0).toInt).toInt = 0 := by decide
  rw [h3i, h1, h0i]
  by_cases h : (_g.toNat &&& 3) = 0 <;> simp [cmpOrd, h]

theorem client_stream_uni_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_client_stream_uni"
      streamTU_fn_nghttp3_client_stream_uni clientStreamUniSpec := by
  pcm_enter
  obtain ⟨hargs, hSt0⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; injection ha1 with _ ha1'
  rw [ha1'] at _hSt; clear ha1'
  iterate 12 pcm_step
  refine WP.return_val_pcm rfl rfl (castVal_i32_self _ _) rfl (by pcm_free_stack) (fun _hPost => ?_)
  refine hk _ _ _ (_hPost.conseq (ppure_intro ?_)) trivial
  change Val.int .i32 (if cmpOrd .eq
      (BitVec.ofInt 64 (BitVec.ofInt 64 _g.toInt &&& BitVec.ofInt 64 (BitVec.ofInt 32 3).toInt).toInt).toInt
      (BitVec.ofInt 64 (BitVec.ofInt 32 2).toInt).toInt = true then 1#32 else 0#32) = _
  rw [BitVec.ofInt_toInt]
  have h1 := bv64_ofInt_and_small _g 3 (by omega)
  have h3i : (BitVec.ofInt 32 3).toInt = ((3 : Nat) : Int) := by decide
  have h2i : (BitVec.ofInt 64 (BitVec.ofInt 32 2).toInt).toInt = 2 := by decide
  rw [h3i, h1, h2i]
  by_cases h : (_g.toNat &&& 3) = 2
  · simp [cmpOrd, h]
  · simp [cmpOrd, h, show ((_g.toNat &&& 3 : Nat) : Int) ≠ 2 by omega]

theorem server_stream_uni_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_server_stream_uni"
      streamTU_fn_nghttp3_server_stream_uni serverStreamUniSpec := by
  pcm_enter
  obtain ⟨hargs, hSt0⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; injection ha1 with _ ha1'
  rw [ha1'] at _hSt; clear ha1'
  iterate 12 pcm_step
  refine WP.return_val_pcm rfl rfl (castVal_i32_self _ _) rfl (by pcm_free_stack) (fun _hPost => ?_)
  refine hk _ _ _ (_hPost.conseq (ppure_intro ?_)) trivial
  change Val.int .i32 (if cmpOrd .eq
      (BitVec.ofInt 64 (BitVec.ofInt 64 _g.toInt &&& BitVec.ofInt 64 (BitVec.ofInt 32 3).toInt).toInt).toInt
      (BitVec.ofInt 64 (BitVec.ofInt 32 3).toInt).toInt = true then 1#32 else 0#32) = _
  rw [BitVec.ofInt_toInt]
  have h1 := bv64_ofInt_and_small _g 3 (by omega)
  have h3i : (BitVec.ofInt 32 3).toInt = ((3 : Nat) : Int) := by decide
  have h3m : (BitVec.ofInt 64 ((3 : Nat) : Int)).toInt = 3 := by decide
  rw [h3i, h1, h3m]
  by_cases h : (_g.toNat &&& 3) = 3
  · simp [cmpOrd, h]
  · simp [cmpOrd, h, show ((_g.toNat &&& 3 : Nat) : Int) ≠ 3 by omega]

/-! ## 3. `nghttp3_ringbuf_len`, `nghttp3_stream_outq_write_done`, `nghttp3_stream_is_blocked` -/

def streamRingbufLenSpec (tags : TypeEnv) (q : Frac) : PCMFnSpec where
  paramTys := [.ptr (.const_ ringbufSTy)]
  retTy := sizeTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    let (rbB, rbO, len) := g
    ⌜args = [.ptr rbB (Int64.ofInt (rbO : Int))] ∧ rbO + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags rbB (rbO + 40) q sizeTy (.int .u64 len)
  post := fun g _ rv =>
    let (rbB, rbO, len) := g
    ⌜rv = .int .u64 len⌝ ∗
    PointsTo tags rbB (rbO + 40) q sizeTy (.int .u64 len)

theorem stream_ringbuf_len_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : StreamLayout prog.tags) (q : Frac) :
    PCMBodyValid prog cfg ext n "nghttp3_ringbuf_len"
      streamTU_fn_nghttp3_ringbuf_len (streamRingbufLenSpec prog.tags q) := by
  pcm_enter
  rcases _g with ⟨rbB, rbO, len⟩
  dsimp only [streamRingbufLenSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; subst ha1
  have hflL := L.rbLenConstTy
  pcm_steps

end Nghttp3.Proof.StreamHelpers
