import Nghttp3.Code.lib.«nghttp3_qpack.c»
import Nghttp3.Proof.Ksl
import SepLogic.PCM.AutoPCM

/-!
# `SepLogic.PCM` Verification of `lib/nghttp3_qpack.c` Public APIs (9 `NGHTTP3_EXTERN` APIs + 2 Helpers)

Proves compositional `SepLogic.PCM` specs (`PCMBodyValid`) for **9 public `NGHTTP3_EXTERN` APIs**
and their internal helpers in `lib/nghttp3_qpack.c`:

1. `nghttp3_qpack_encoder_set_max_blocked_streams`
2. `nghttp3_qpack_encoder_set_indexing_strat`
3. `nghttp3_qpack_encoder_set_max_concurrent_streams`
4. `nghttp3_qpack_encoder_get_num_blocked_streams2`
5. `nghttp3_qpack_encoder_get_num_blocked_streams`
6. `nghttp3_qpack_stream_context_get_ricnt2`
7. `nghttp3_qpack_stream_context_get_ricnt`
8. `nghttp3_qpack_decoder_get_icnt`
9. `nghttp3_qpack_decoder_set_max_concurrent_streams`
Plus helpers: `qpack_context_set_max_concurrent_streams`, `nghttp3_min_unsigned_long_int`.
-/

namespace Nghttp3.Proof.Qpack

open C99 Machine C99.Sem C99.Proof C99.Logic SepLogic.PCM
open Nghttp3.Lib.Qpack Nghttp3.Proof Nghttp3.Proof.PCM Nghttp3.Proof.Ringbuf
open Nghttp3.Proof.Balloc Nghttp3.Proof.Ksl

/-! ## 1. Types and Symbolic Struct Layout -/

abbrev qpackCtxTy : CTy := .typedef "nghttp3_qpack_context" (.structTy "nghttp3_qpack_context")
abbrev qpackEncTy : CTy := .typedef "nghttp3_qpack_encoder" (.structTy "nghttp3_qpack_encoder")
abbrev qpackDecTy : CTy := .typedef "nghttp3_qpack_decoder" (.structTy "nghttp3_qpack_decoder")
abbrev qpackSctxTy : CTy := .typedef "nghttp3_qpack_stream_context" (.structTy "nghttp3_qpack_stream_context")
abbrev qpackRstateTy : CTy := .typedef "nghttp3_qpack_read_state" (.structTy "nghttp3_qpack_read_state")
abbrev qpackStratQTy : CTy := .typedef "nghttp3_qpack_indexing_strat" (.enumTy "nghttp3_qpack_indexing_strat" true)
abbrev qpackRsStateTy : CTy := .typedef "nghttp3_qpack_request_stream_state" (.enumTy "nghttp3_qpack_request_stream_state" true)
abbrev qpackRsOpTy : CTy := .typedef "nghttp3_qpack_request_stream_opcode" (.enumTy "nghttp3_qpack_request_stream_opcode" true)
abbrev rcbufQTy : CTy := .typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf")
abbrev u8QTy : CTy := .typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))
abbrev u64QTy : CTy := .typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))
abbrev i64QTy : CTy := .typedef "int64_t" (.typedef "__int64_t" (.int .i64))

/-- Symbolic field layout for all QPACK structs. -/
structure QpackLayout (tags : TypeEnv) where
  -- nghttp3_qpack_context
  ctxHardMaxOff : Nat
  ctxMaxDtableOff : Nat
  ctxMaxBlockedOff : Nat
  ctxMaxConcOff : Nat
  ctxNextAbsidxOff : Nat
  hCtxHardMax : fieldLayout? tags (.structTy "nghttp3_qpack_context") "hard_max_dtable_capacity" = some (ctxHardMaxOff, sizeTy)
  hCtxMaxDtable : fieldLayout? tags (.structTy "nghttp3_qpack_context") "max_dtable_capacity" = some (ctxMaxDtableOff, sizeTy)
  hCtxMaxBlocked : fieldLayout? tags (.structTy "nghttp3_qpack_context") "max_blocked_streams" = some (ctxMaxBlockedOff, sizeTy)
  hCtxMaxConc : fieldLayout? tags (.structTy "nghttp3_qpack_context") "max_concurrent_streams" = some (ctxMaxConcOff, sizeTy)
  hCtxNextAbsidx : fieldLayout? tags (.structTy "nghttp3_qpack_context") "next_absidx" = some (ctxNextAbsidxOff, u64QTy)
  -- nghttp3_qpack_encoder
  encCtxOff : Nat
  encBlockedOff : Nat
  encMinUpdOff : Nat
  encLastUpdOff : Nat
  encDecMaxOff : Nat
  encStratOff : Nat
  encFlagsOff : Nat
  hEncCtx : fieldLayout? tags (.structTy "nghttp3_qpack_encoder") "ctx" = some (encCtxOff, qpackCtxTy)
  hEncBlocked : fieldLayout? tags (.structTy "nghttp3_qpack_encoder") "blocked_streams" = some (encBlockedOff, kslTy)
  hEncMinUpd : fieldLayout? tags (.structTy "nghttp3_qpack_encoder") "min_dtable_update" = some (encMinUpdOff, sizeTy)
  hEncLastUpd : fieldLayout? tags (.structTy "nghttp3_qpack_encoder") "last_max_dtable_update" = some (encLastUpdOff, sizeTy)
  hEncDecMax : fieldLayout? tags (.structTy "nghttp3_qpack_encoder") "decoder_max_dtable_capacity" = some (encDecMaxOff, sizeTy)
  hEncStrat : fieldLayout? tags (.structTy "nghttp3_qpack_encoder") "indexing_strat" = some (encStratOff, qpackStratQTy)
  hEncFlags : fieldLayout? tags (.structTy "nghttp3_qpack_encoder") "flags" = some (encFlagsOff, u8QTy)
  -- nghttp3_qpack_decoder
  decCtxOff : Nat
  decDbufOff : Nat
  decWrittenIcntOff : Nat
  hDecCtx : fieldLayout? tags (.structTy "nghttp3_qpack_decoder") "ctx" = some (decCtxOff, qpackCtxTy)
  hDecDbuf : fieldLayout? tags (.structTy "nghttp3_qpack_decoder") "dbuf" = some (decDbufOff, bufBTy)
  hDecWrittenIcnt : fieldLayout? tags (.structTy "nghttp3_qpack_decoder") "written_icnt" = some (decWrittenIcntOff, u64QTy)
  -- nghttp3_qpack_stream_context
  sctxSz : Nat
  sctxRstateOff : Nat
  sctxMemOff : Nat
  sctxSidOff : Nat
  sctxRicntOff : Nat
  sctxBaseOff : Nat
  sctxStateOff : Nat
  sctxOpcodeOff : Nat
  sctxDbaseSignOff : Nat
  hSctxSz : sizeofTy tags qpackSctxTy = sctxSz
  hSctxRstate : fieldLayout? tags (.structTy "nghttp3_qpack_stream_context") "rstate" = some (sctxRstateOff, qpackRstateTy)
  hSctxMem : fieldLayout? tags (.structTy "nghttp3_qpack_stream_context") "mem" = some (sctxMemOff, .ptr (.const_ ngMemTy))
  hSctxSid : fieldLayout? tags (.structTy "nghttp3_qpack_stream_context") "stream_id" = some (sctxSidOff, i64QTy)
  hSctxRicnt : fieldLayout? tags (.structTy "nghttp3_qpack_stream_context") "ricnt" = some (sctxRicntOff, u64QTy)
  hSctxBase : fieldLayout? tags (.structTy "nghttp3_qpack_stream_context") "base" = some (sctxBaseOff, u64QTy)
  hSctxState : fieldLayout? tags (.structTy "nghttp3_qpack_stream_context") "state" = some (sctxStateOff, qpackRsStateTy)
  hSctxOpcode : fieldLayout? tags (.structTy "nghttp3_qpack_stream_context") "opcode" = some (sctxOpcodeOff, qpackRsOpTy)
  hSctxDbaseSign : fieldLayout? tags (.structTy "nghttp3_qpack_stream_context") "dbase_sign" = some (sctxDbaseSignOff, .int .i32)
  -- nghttp3_qpack_read_state
  rsNamebufOff : Nat
  rsValuebufOff : Nat
  rsNameOff : Nat
  rsValueOff : Nat
  rsLeftOff : Nat
  rsPrefixOff : Nat
  rsShiftOff : Nat
  rsAbsidxOff : Nat
  rsNeverOff : Nat
  rsDynamicOff : Nat
  rsHuffmanOff : Nat
  hRsNamebuf : fieldLayout? tags (.structTy "nghttp3_qpack_read_state") "namebuf" = some (rsNamebufOff, bufBTy)
  hRsValuebuf : fieldLayout? tags (.structTy "nghttp3_qpack_read_state") "valuebuf" = some (rsValuebufOff, bufBTy)
  hRsName : fieldLayout? tags (.structTy "nghttp3_qpack_read_state") "name" = some (rsNameOff, .ptr rcbufQTy)
  hRsValue : fieldLayout? tags (.structTy "nghttp3_qpack_read_state") "value" = some (rsValueOff, .ptr rcbufQTy)
  hRsLeft : fieldLayout? tags (.structTy "nghttp3_qpack_read_state") "left" = some (rsLeftOff, u64QTy)
  hRsPrefix : fieldLayout? tags (.structTy "nghttp3_qpack_read_state") "prefix" = some (rsPrefixOff, sizeTy)
  hRsShift : fieldLayout? tags (.structTy "nghttp3_qpack_read_state") "shift" = some (rsShiftOff, sizeTy)
  hRsAbsidx : fieldLayout? tags (.structTy "nghttp3_qpack_read_state") "absidx" = some (rsAbsidxOff, u64QTy)
  hRsNever : fieldLayout? tags (.structTy "nghttp3_qpack_read_state") "never" = some (rsNeverOff, .int .i32)
  hRsDynamic : fieldLayout? tags (.structTy "nghttp3_qpack_read_state") "dynamic" = some (rsDynamicOff, .int .i32)
  hRsHuffman : fieldLayout? tags (.structTy "nghttp3_qpack_read_state") "huffman_encoded" = some (rsHuffmanOff, .int .i32)
  hEnumRicnt : enumConst? tags "NGHTTP3_QPACK_RS_STATE_RICNT" = some 0

/-! ### Unqualified fieldLayout? projection helpers -/
section Projections
variable {tags : TypeEnv} (L : QpackLayout tags)
theorem QpackLayout.ctxHardMaxTy : fieldLayout? tags qpackCtxTy "hard_max_dtable_capacity" = some (L.ctxHardMaxOff, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackCtxTy] using L.hCtxHardMax
theorem QpackLayout.ctxMaxDtableTy : fieldLayout? tags qpackCtxTy "max_dtable_capacity" = some (L.ctxMaxDtableOff, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackCtxTy] using L.hCtxMaxDtable
theorem QpackLayout.ctxMaxBlockedTy : fieldLayout? tags qpackCtxTy "max_blocked_streams" = some (L.ctxMaxBlockedOff, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackCtxTy] using L.hCtxMaxBlocked
theorem QpackLayout.ctxMaxConcTy : fieldLayout? tags qpackCtxTy "max_concurrent_streams" = some (L.ctxMaxConcOff, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackCtxTy] using L.hCtxMaxConc
theorem QpackLayout.ctxNextAbsidxConstTy : fieldLayout? tags (.const_ qpackCtxTy) "next_absidx" = some (L.ctxNextAbsidxOff, u64QTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackCtxTy] using L.hCtxNextAbsidx
theorem QpackLayout.ctxNextAbsidxTy : fieldLayout? tags qpackCtxTy "next_absidx" = some (L.ctxNextAbsidxOff, u64QTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackCtxTy] using L.hCtxNextAbsidx
theorem QpackLayout.encCtxTy : fieldLayout? tags qpackEncTy "ctx" = some (L.encCtxOff, qpackCtxTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackEncTy] using L.hEncCtx
theorem QpackLayout.encBlockedConstTy : fieldLayout? tags (.const_ qpackEncTy) "blocked_streams" = some (L.encBlockedOff, kslTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackEncTy] using L.hEncBlocked
theorem QpackLayout.encMinUpdTy : fieldLayout? tags qpackEncTy "min_dtable_update" = some (L.encMinUpdOff, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackEncTy] using L.hEncMinUpd
theorem QpackLayout.encLastUpdTy : fieldLayout? tags qpackEncTy "last_max_dtable_update" = some (L.encLastUpdOff, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackEncTy] using L.hEncLastUpd
theorem QpackLayout.encDecMaxTy : fieldLayout? tags qpackEncTy "decoder_max_dtable_capacity" = some (L.encDecMaxOff, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackEncTy] using L.hEncDecMax
theorem QpackLayout.encStratTy : fieldLayout? tags qpackEncTy "indexing_strat" = some (L.encStratOff, qpackStratQTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackEncTy] using L.hEncStrat
theorem QpackLayout.encFlagsTy : fieldLayout? tags qpackEncTy "flags" = some (L.encFlagsOff, u8QTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackEncTy] using L.hEncFlags
theorem QpackLayout.decCtxTy : fieldLayout? tags qpackDecTy "ctx" = some (L.decCtxOff, qpackCtxTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackDecTy] using L.hDecCtx
theorem QpackLayout.decCtxConstTy : fieldLayout? tags (.const_ qpackDecTy) "ctx" = some (L.decCtxOff, qpackCtxTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackDecTy] using L.hDecCtx
theorem QpackLayout.decDbufConstTy : fieldLayout? tags (.const_ qpackDecTy) "dbuf" = some (L.decDbufOff, bufBTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackDecTy] using L.hDecDbuf
theorem QpackLayout.decWrittenIcntConstTy : fieldLayout? tags (.const_ qpackDecTy) "written_icnt" = some (L.decWrittenIcntOff, u64QTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackDecTy] using L.hDecWrittenIcnt
theorem QpackLayout.sctxRicntConstTy : fieldLayout? tags (.const_ qpackSctxTy) "ricnt" = some (L.sctxRicntOff, u64QTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackSctxTy] using L.hSctxRicnt
theorem QpackLayout.sctxRstateTy : fieldLayout? tags qpackSctxTy "rstate" = some (L.sctxRstateOff, qpackRstateTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackSctxTy] using L.hSctxRstate
theorem QpackLayout.sctxMemTy : fieldLayout? tags qpackSctxTy "mem" = some (L.sctxMemOff, .ptr (.const_ ngMemTy)) := by
  simpa [fieldLayout?, CTy.unqual, qpackSctxTy] using L.hSctxMem
theorem QpackLayout.sctxSidTy : fieldLayout? tags qpackSctxTy "stream_id" = some (L.sctxSidOff, i64QTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackSctxTy] using L.hSctxSid
theorem QpackLayout.sctxRicntTy : fieldLayout? tags qpackSctxTy "ricnt" = some (L.sctxRicntOff, u64QTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackSctxTy] using L.hSctxRicnt
theorem QpackLayout.sctxBaseTy : fieldLayout? tags qpackSctxTy "base" = some (L.sctxBaseOff, u64QTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackSctxTy] using L.hSctxBase
theorem QpackLayout.sctxStateTy : fieldLayout? tags qpackSctxTy "state" = some (L.sctxStateOff, qpackRsStateTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackSctxTy] using L.hSctxState
theorem QpackLayout.sctxOpcodeTy : fieldLayout? tags qpackSctxTy "opcode" = some (L.sctxOpcodeOff, qpackRsOpTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackSctxTy] using L.hSctxOpcode
theorem QpackLayout.sctxDbaseSignTy : fieldLayout? tags qpackSctxTy "dbase_sign" = some (L.sctxDbaseSignOff, .int .i32) := by
  simpa [fieldLayout?, CTy.unqual, qpackSctxTy] using L.hSctxDbaseSign
theorem QpackLayout.rsNamebufTy : fieldLayout? tags qpackRstateTy "namebuf" = some (L.rsNamebufOff, bufBTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackRstateTy] using L.hRsNamebuf
theorem QpackLayout.rsValuebufTy : fieldLayout? tags qpackRstateTy "valuebuf" = some (L.rsValuebufOff, bufBTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackRstateTy] using L.hRsValuebuf
theorem QpackLayout.rsNameTy : fieldLayout? tags qpackRstateTy "name" = some (L.rsNameOff, .ptr rcbufQTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackRstateTy] using L.hRsName
theorem QpackLayout.rsValueTy : fieldLayout? tags qpackRstateTy "value" = some (L.rsValueOff, .ptr rcbufQTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackRstateTy] using L.hRsValue
theorem QpackLayout.rsLeftTy : fieldLayout? tags qpackRstateTy "left" = some (L.rsLeftOff, u64QTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackRstateTy] using L.hRsLeft
theorem QpackLayout.rsPrefixTy : fieldLayout? tags qpackRstateTy "prefix" = some (L.rsPrefixOff, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackRstateTy] using L.hRsPrefix
theorem QpackLayout.rsShiftTy : fieldLayout? tags qpackRstateTy "shift" = some (L.rsShiftOff, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackRstateTy] using L.hRsShift
theorem QpackLayout.rsAbsidxTy : fieldLayout? tags qpackRstateTy "absidx" = some (L.rsAbsidxOff, u64QTy) := by
  simpa [fieldLayout?, CTy.unqual, qpackRstateTy] using L.hRsAbsidx
theorem QpackLayout.rsNeverTy : fieldLayout? tags qpackRstateTy "never" = some (L.rsNeverOff, .int .i32) := by
  simpa [fieldLayout?, CTy.unqual, qpackRstateTy] using L.hRsNever
theorem QpackLayout.rsDynamicTy : fieldLayout? tags qpackRstateTy "dynamic" = some (L.rsDynamicOff, .int .i32) := by
  simpa [fieldLayout?, CTy.unqual, qpackRstateTy] using L.hRsDynamic
theorem QpackLayout.rsHuffmanTy : fieldLayout? tags qpackRstateTy "huffman_encoded" = some (L.rsHuffmanOff, .int .i32) := by
  simpa [fieldLayout?, CTy.unqual, qpackRstateTy] using L.hRsHuffman
end Projections

private theorem cast_u64_self (m : Mem) (v : BitVec 64) :
    castVal m sizeTy (.int .u64 v) = some (.int .u64 v) := by
  unfold sizeTy castVal CTy.isVoid CTy.intKind? ofIntCast
  simp only [CTy.unqual, Bool.false_eq_true, ↓reduceIte, IntKind.signed, IntKind.bits, Option.some.injEq]
  congr 1; apply BitVec.eq_of_toNat_eq; simp

private theorem cast_u64_prim_self (m : Mem) (v : BitVec 64) :
    castVal m (.int .u64) (.int .u64 v) = some (.int .u64 v) := by
  unfold castVal CTy.isVoid CTy.intKind? CTy.unqual ofIntCast
  simp only [Bool.false_eq_true, ↓reduceIte, IntKind.signed, IntKind.bits, Option.some.injEq]
  congr 1; apply BitVec.eq_of_toNat_eq; simp

/-! ## 2. Pure Helpers: `nghttp3_min_unsigned_long_int`, `qpack_context_set_max_concurrent_streams` -/

def minUlongSpec : PCMFnSpec where
  paramTys := [.int .u64, .int .u64]
  retTy := .int .u64
  ghost := BitVec 64 × BitVec 64
  pre := fun g args => ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun g _ rv => ⌜rv = .int .u64 (if g.1.toNat < g.2.toNat then g.1 else g.2)⌝

theorem min_ulong_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_min_unsigned_long_int"
      qpackTU_fn_nghttp3_min_unsigned_long_int minUlongSpec := by
  pcm_enter
  rcases _g with ⟨a, b⟩
  dsimp only [minUlongSpec] at _hSt hk
  obtain ⟨hargs, hSt0⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1 ha2; injection ha2 with ha2
  injection ha1 with _ ha1'; injection ha2 with _ ha2'
  rw [ha1', ha2'] at _hSt; clear ha1' ha2'
  have haM : (BitVec.ofInt 64 (a.toNat : Int)).toNat = a.toNat := by simp
  have hbM : (BitVec.ofInt 64 (b.toNat : Int)).toNat = b.toNat := by simp
  iterate 8 pcm_step
  by_cases hlt : a.toNat < b.toNat
  · simp only [hlt, ↓reduceIte] at hk
    refine WP.cond_int (fun _ => ?_) (fun h0 => ?_)
    · pcm_steps
    · exfalso
      change (if cmpOrd .lt ((BitVec.ofInt 64 (a.toNat : Int)).toNat : Int) ((BitVec.ofInt 64 (b.toNat : Int)).toNat : Int) = true then 1#32 else 0#32) = 0#32 at h0
      rw [haM, hbM] at h0
      simp [cmpOrd, hlt] at h0
  · simp only [hlt, ↓reduceIte] at hk
    refine WP.cond_int (fun hne => ?_) (fun _ => ?_)
    · exfalso
      change (if cmpOrd .lt ((BitVec.ofInt 64 (a.toNat : Int)).toNat : Int) ((BitVec.ofInt 64 (b.toNat : Int)).toNat : Int) = true then 1#32 else 0#32) ≠ 0#32 at hne
      rw [haM, hbM] at hne
      simp [cmpOrd, hlt] at hne
    · pcm_steps

def qpackCtxSetMaxConcSpec (tags : TypeEnv) (L : QpackLayout tags) : PCMFnSpec where
  paramTys := [.ptr qpackCtxTy, sizeTy]
  retTy := .void
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    let (cB, cO, mcs) := g
    ⌜args = [.ptr cB (Int64.ofInt (cO : Int)), .int .u64 mcs] ∧ cO + L.ctxMaxConcOff + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags cB (cO + L.ctxMaxConcOff) sizeTy
  post := fun g _ rv =>
    let (cB, cO, mcs) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags cB (cO + L.ctxMaxConcOff) sizeTy (.int .u64 mcs)

theorem qpack_ctx_set_max_conc_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : QpackLayout prog.tags) :
    PCMBodyValid prog cfg ext n "qpack_context_set_max_concurrent_streams"
      qpackTU_fn_qpack_context_set_max_concurrent_streams (qpackCtxSetMaxConcSpec prog.tags L) := by
  pcm_enter
  rcases _g with ⟨cB, cO, mcs⟩
  dsimp only [qpackCtxSetMaxConcSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1 ha2; injection ha2 with ha2
  subst ha1; injection ha2 with _ ha2'; rw [ha2'] at _hSt; clear ha2'
  have hfl := L.ctxMaxConcTy
  have hlim1 : cO + L.ctxMaxConcOff < ptrDiffLimit := by omega
  pcm_steps

/-! ## 3. Simple Public Accessors & Mutators (10 `NGHTTP3_EXTERN` APIs!) -/

/-- API 1: `nghttp3_qpack_encoder_set_max_blocked_streams` -/
def encSetMaxBlockedSpec (tags : TypeEnv) (L : QpackLayout tags) : PCMFnSpec where
  paramTys := [.ptr qpackEncTy, sizeTy]
  retTy := .void
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    let (eB, eO, mbs) := g
    ⌜args = [.ptr eB (Int64.ofInt (eO : Int)), .int .u64 mbs] ∧
     eO + L.encCtxOff + L.ctxMaxBlockedOff + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags eB (eO + L.encCtxOff + L.ctxMaxBlockedOff) sizeTy
  post := fun g _ rv =>
    let (eB, eO, mbs) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags eB (eO + L.encCtxOff + L.ctxMaxBlockedOff) sizeTy (.int .u64 mbs)

theorem enc_set_max_blocked_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : QpackLayout prog.tags) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_encoder_set_max_blocked_streams"
      qpackTU_fn_nghttp3_qpack_encoder_set_max_blocked_streams (encSetMaxBlockedSpec prog.tags L) := by
  pcm_enter
  rcases _g with ⟨eB, eO, mbs⟩
  dsimp only [encSetMaxBlockedSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1 ha2; injection ha2 with ha2
  subst ha1; injection ha2 with _ ha2'; rw [ha2'] at _hSt; clear ha2'
  have hflC := L.encCtxTy; have hflB := L.ctxMaxBlockedTy
  have hlim1 : eO + L.encCtxOff < ptrDiffLimit := by omega
  have hlim2 : eO + L.encCtxOff + L.ctxMaxBlockedOff < ptrDiffLimit := by omega
  pcm_steps
  refine WP.of_exprPure (by
    unfold stepExprPure
    simp only [hflB, bind, Option.bind, pure, Pure.pure]
    rw [SepLogic.PCM.ContractBridge.int64_ofNat_toInt hlim1,
        show ((eO + L.encCtxOff : Nat) : Int) + (L.ctxMaxBlockedOff : Nat) =
          ((eO + L.encCtxOff + L.ctxMaxBlockedOff : Nat) : Int) by push_cast; rfl]
    rfl) ?_
  pcm_steps

/-- API 2: `nghttp3_qpack_encoder_set_indexing_strat` -/
def encSetIndexingStratSpec (tags : TypeEnv) (L : QpackLayout tags) : PCMFnSpec where
  paramTys := [.ptr qpackEncTy, qpackStratQTy]
  retTy := .void
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    let (eB, eO, strat) := g
    ⌜args = [.ptr eB (Int64.ofInt (eO : Int)), .int .u32 strat] ∧
     eO + L.encStratOff + 4 < ptrDiffLimit⌝ ∗
    PointsToAny tags eB (eO + L.encStratOff) qpackStratQTy
  post := fun g _ rv =>
    let (eB, eO, strat) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags eB (eO + L.encStratOff) qpackStratQTy (.int .u32 strat)

theorem enc_set_indexing_strat_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : QpackLayout prog.tags) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_encoder_set_indexing_strat"
      qpackTU_fn_nghttp3_qpack_encoder_set_indexing_strat (encSetIndexingStratSpec prog.tags L) := by
  pcm_enter
  rcases _g with ⟨eB, eO, strat⟩
  dsimp only [encSetIndexingStratSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1 ha2; injection ha2 with ha2
  subst ha1; injection ha2 with _ ha2'; rw [ha2'] at _hSt; clear ha2'
  have hflS := L.encStratTy
  have hlim1 : eO + L.encStratOff < ptrDiffLimit := by omega
  pcm_steps

/-- API 3: `nghttp3_qpack_encoder_set_max_concurrent_streams` -/
def encSetMaxConcSpec (tags : TypeEnv) (L : QpackLayout tags) : PCMFnSpec where
  paramTys := [.ptr qpackEncTy, sizeTy]
  retTy := .void
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    let (eB, eO, mcs) := g
    ⌜args = [.ptr eB (Int64.ofInt (eO : Int)), .int .u64 mcs] ∧
     eO + L.encCtxOff + L.ctxMaxConcOff + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags eB (eO + L.encCtxOff + L.ctxMaxConcOff) sizeTy
  post := fun g _ rv =>
    let (eB, eO, mcs) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags eB (eO + L.encCtxOff + L.ctxMaxConcOff) sizeTy (.int .u64 mcs)

theorem enc_set_max_conc_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : QpackLayout prog.tags)
    (hCtxSet : PCMFnValid prog cfg ext n "qpack_context_set_max_concurrent_streams"
      (qpackCtxSetMaxConcSpec prog.tags L))
    (hproto : prog.fnProtos "qpack_context_set_max_concurrent_streams" = some (.void, [.ptr qpackCtxTy, sizeTy], false))
    (hlook : (prog.fnStatics "nghttp3_qpack_encoder_set_max_concurrent_streams" ++ prog.globalEnv).lookup "qpack_context_set_max_concurrent_streams" = none)
    (henum : enumConst? prog.tags "qpack_context_set_max_concurrent_streams" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_encoder_set_max_concurrent_streams"
      qpackTU_fn_nghttp3_qpack_encoder_set_max_concurrent_streams (encSetMaxConcSpec prog.tags L) := by
  pcm_enter
  rcases _g with ⟨eB, eO, mcs⟩
  dsimp only [encSetMaxConcSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1 ha2; injection ha2 with ha2
  subst ha1; injection ha2 with _ ha2'; rw [ha2'] at _hSt; clear ha2'
  have hflC := L.encCtxTy
  have hlim1 : eO + L.encCtxOff < ptrDiffLimit := by omega
  pcm_steps
  have hco : coerceCallArgs _m [.ptr qpackCtxTy, sizeTy] false
      [(.ptr eB (Int64.ofInt ((eO + L.encCtxOff : Nat) : Int)), .ptr qpackCtxTy), (.int .u64 mcs, sizeTy)] =
      some [.ptr eB (Int64.ofInt ((eO + L.encCtxOff : Nat) : Int)), .int .u64 mcs] :=
    coerceCallArgs_cons rfl (coerceCallArgs_cons (cast_u64_self _m mcs) coerceCallArgs_nil)
  refine WP.call_args_pcm (eB, eO + L.encCtxOff, mcs) hCtxSet rfl hco
    (_hSt.conseq (by
      dsimp only [qpackCtxSetMaxConcSpec]
      exact (psep_comm _ _).mp.trans (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim⟩ (Entails.refl _)))))
    trivial ?_
  intro rv m1 os1 hPost _
  dsimp only [qpackCtxSetMaxConcSpec] at hPost
  obtain ⟨rfl, _hSt⟩ := (hPost.conseq (psep_assoc _ _ _).mp).elim_pure_left
  clear hPost
  pcm_steps

/-- API 4: `nghttp3_qpack_decoder_set_max_concurrent_streams` -/
def decSetMaxConcSpec (tags : TypeEnv) (L : QpackLayout tags) : PCMFnSpec where
  paramTys := [.ptr qpackDecTy, sizeTy]
  retTy := .void
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    let (dB, dO, mcs) := g
    ⌜args = [.ptr dB (Int64.ofInt (dO : Int)), .int .u64 mcs] ∧
     dO + L.decCtxOff + L.ctxMaxConcOff + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags dB (dO + L.decCtxOff + L.ctxMaxConcOff) sizeTy
  post := fun g _ rv =>
    let (dB, dO, mcs) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags dB (dO + L.decCtxOff + L.ctxMaxConcOff) sizeTy (.int .u64 mcs)

theorem dec_set_max_conc_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : QpackLayout prog.tags)
    (hCtxSet : PCMFnValid prog cfg ext n "qpack_context_set_max_concurrent_streams"
      (qpackCtxSetMaxConcSpec prog.tags L))
    (hproto : prog.fnProtos "qpack_context_set_max_concurrent_streams" = some (.void, [.ptr qpackCtxTy, sizeTy], false))
    (hlook : (prog.fnStatics "nghttp3_qpack_decoder_set_max_concurrent_streams" ++ prog.globalEnv).lookup "qpack_context_set_max_concurrent_streams" = none)
    (henum : enumConst? prog.tags "qpack_context_set_max_concurrent_streams" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_decoder_set_max_concurrent_streams"
      qpackTU_fn_nghttp3_qpack_decoder_set_max_concurrent_streams (decSetMaxConcSpec prog.tags L) := by
  pcm_enter
  rcases _g with ⟨dB, dO, mcs⟩
  dsimp only [decSetMaxConcSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1 ha2; injection ha2 with ha2
  subst ha1; injection ha2 with _ ha2'; rw [ha2'] at _hSt; clear ha2'
  have hflC := L.decCtxTy
  have hlim1 : dO + L.decCtxOff < ptrDiffLimit := by omega
  pcm_steps
  have hco : coerceCallArgs _m [.ptr qpackCtxTy, sizeTy] false
      [(.ptr dB (Int64.ofInt ((dO + L.decCtxOff : Nat) : Int)), .ptr qpackCtxTy), (.int .u64 mcs, sizeTy)] =
      some [.ptr dB (Int64.ofInt ((dO + L.decCtxOff : Nat) : Int)), .int .u64 mcs] :=
    coerceCallArgs_cons rfl (coerceCallArgs_cons (cast_u64_self _m mcs) coerceCallArgs_nil)
  refine WP.call_args_pcm (dB, dO + L.decCtxOff, mcs) hCtxSet rfl hco
    (_hSt.conseq (by
      dsimp only [qpackCtxSetMaxConcSpec]
      exact (psep_comm _ _).mp.trans (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim⟩ (Entails.refl _)))))
    trivial ?_
  intro rv m1 os1 hPost _
  dsimp only [qpackCtxSetMaxConcSpec] at hPost
  obtain ⟨rfl, _hSt⟩ := (hPost.conseq (psep_assoc _ _ _).mp).elim_pure_left
  clear hPost
  pcm_steps

/-- API 5: `nghttp3_qpack_decoder_get_icnt` -/
def decGetIcntSpec (tags : TypeEnv) (L : QpackLayout tags) (q : Frac) : PCMFnSpec where
  paramTys := [.ptr (.const_ qpackDecTy)]
  retTy := u64QTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    let (dB, dO, icnt) := g
    ⌜args = [.ptr dB (Int64.ofInt (dO : Int))] ∧
     dO + L.decCtxOff + L.ctxNextAbsidxOff + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags dB (dO + L.decCtxOff + L.ctxNextAbsidxOff) q u64QTy (.int .u64 icnt)
  post := fun g _ rv =>
    let (dB, dO, icnt) := g
    ⌜rv = .int .u64 icnt⌝ ∗
    PointsTo tags dB (dO + L.decCtxOff + L.ctxNextAbsidxOff) q u64QTy (.int .u64 icnt)

theorem dec_get_icnt_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : QpackLayout prog.tags) (q : Frac) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_decoder_get_icnt"
      qpackTU_fn_nghttp3_qpack_decoder_get_icnt (decGetIcntSpec prog.tags L q) := by
  pcm_enter
  rcases _g with ⟨dB, dO, icnt⟩
  dsimp only [decGetIcntSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; subst ha1
  have hflC := L.decCtxConstTy; have hflN := L.ctxNextAbsidxTy
  have hlim1 : dO + L.decCtxOff < ptrDiffLimit := by omega
  have hlim2 : dO + L.decCtxOff + L.ctxNextAbsidxOff < ptrDiffLimit := by omega
  pcm_steps
  have hread : Sem.readVal prog.tags _m dB (Int64.ofInt ((dO + L.decCtxOff + L.ctxNextAbsidxOff : Nat) : Int)) u64QTy =
      some (.int .u64 icnt) :=
    PCMSt.readVal (_hSt.conseq (show _ ⊢
      PointsTo prog.tags dB (dO + L.decCtxOff + L.ctxNextAbsidxOff) q u64QTy (.int .u64 icnt) ∗
      StackSlot prog.tags _b (.ptr (.const_ qpackDecTy)) (.ptr dB (Int64.ofInt (dO : Int))) by pcm_cancel))
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hflN, bind, Option.bind, pure, Pure.pure]
    rw [SepLogic.PCM.ContractBridge.int64_ofNat_toInt hlim1,
        show ((dO + L.decCtxOff : Nat) : Int) + (L.ctxNextAbsidxOff : Nat) =
          ((dO + L.decCtxOff + L.ctxNextAbsidxOff : Nat) : Int) by push_cast; rfl]
    simp only [hread, u64QTy, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, Option.map]; rfl) ?_
  pcm_steps

/-- API 6: `nghttp3_qpack_stream_context_get_ricnt2` -/
def sctxGetRicnt2Spec (tags : TypeEnv) (L : QpackLayout tags) (q : Frac) : PCMFnSpec where
  paramTys := [.ptr (.const_ qpackSctxTy)]
  retTy := u64QTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    let (sB, sO, ricnt) := g
    ⌜args = [.ptr sB (Int64.ofInt (sO : Int))] ∧ sO + L.sctxRicntOff + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags sB (sO + L.sctxRicntOff) q u64QTy (.int .u64 ricnt)
  post := fun g _ rv =>
    let (sB, sO, ricnt) := g
    ⌜rv = .int .u64 ricnt⌝ ∗
    PointsTo tags sB (sO + L.sctxRicntOff) q u64QTy (.int .u64 ricnt)

theorem sctx_get_ricnt2_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : QpackLayout prog.tags) (q : Frac) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_stream_context_get_ricnt2"
      qpackTU_fn_nghttp3_qpack_stream_context_get_ricnt2 (sctxGetRicnt2Spec prog.tags L q) := by
  pcm_enter
  rcases _g with ⟨sB, sO, ricnt⟩
  dsimp only [sctxGetRicnt2Spec] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; subst ha1
  have hflR := L.sctxRicntConstTy
  have hlim1 : sO + L.sctxRicntOff < ptrDiffLimit := by omega
  pcm_steps

/-- API 7: `nghttp3_qpack_stream_context_get_ricnt` -/
def sctxGetRicntSpec (tags : TypeEnv) (L : QpackLayout tags) (q : Frac) : PCMFnSpec where
  paramTys := [.ptr qpackSctxTy]
  retTy := u64QTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    let (sB, sO, ricnt) := g
    ⌜args = [.ptr sB (Int64.ofInt (sO : Int))] ∧ sO + L.sctxRicntOff + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags sB (sO + L.sctxRicntOff) q u64QTy (.int .u64 ricnt)
  post := fun g _ rv =>
    let (sB, sO, ricnt) := g
    ⌜rv = .int .u64 ricnt⌝ ∗
    PointsTo tags sB (sO + L.sctxRicntOff) q u64QTy (.int .u64 ricnt)

theorem sctx_get_ricnt_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : QpackLayout prog.tags) (q : Frac)
    (h2 : PCMFnValid prog cfg ext n "nghttp3_qpack_stream_context_get_ricnt2"
      (sctxGetRicnt2Spec prog.tags L q))
    (hproto : prog.fnProtos "nghttp3_qpack_stream_context_get_ricnt2" =
      some (u64QTy, [.ptr (.const_ qpackSctxTy)], false))
    (hlook : (prog.fnStatics "nghttp3_qpack_stream_context_get_ricnt" ++ prog.globalEnv).lookup "nghttp3_qpack_stream_context_get_ricnt2" = none)
    (henum : enumConst? prog.tags "nghttp3_qpack_stream_context_get_ricnt2" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_stream_context_get_ricnt"
      qpackTU_fn_nghttp3_qpack_stream_context_get_ricnt (sctxGetRicntSpec prog.tags L q) := by
  pcm_enter
  rcases _g with ⟨sB, sO, ricnt⟩
  dsimp only [sctxGetRicntSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; subst ha1
  pcm_steps
  have hco : coerceCallArgs _m [.ptr (.const_ qpackSctxTy)] false
      [(.ptr sB (Int64.ofInt (sO : Int)), .ptr qpackSctxTy)] =
      some [.ptr sB (Int64.ofInt (sO : Int))] := rfl
  refine WP.call_args_pcm (sB, sO, ricnt) h2 rfl hco
    (_hSt.conseq (by
      dsimp only [sctxGetRicnt2Spec]
      exact (show _ ⊢ PointsTo prog.tags sB (sO + L.sctxRicntOff) q u64QTy (.int .u64 ricnt) ∗
        StackSlot prog.tags _b (.ptr qpackSctxTy) (.ptr sB (Int64.ofInt (sO : Int))) by pcm_cancel)
        |>.trans (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim⟩ (Entails.refl _)))))
    trivial ?_
  intro rv m1 os1 hPost _
  dsimp only [sctxGetRicnt2Spec] at hPost
  obtain ⟨rfl, _hSt⟩ := (hPost.conseq (psep_assoc _ _ _).mp).elim_pure_left
  clear hPost
  pcm_steps

/-- API 8: `nghttp3_qpack_encoder_get_num_blocked_streams2` -/
def encGetNumBlocked2Spec (tags : TypeEnv) (L : QpackLayout tags) (q : Frac) : PCMFnSpec where
  paramTys := [.ptr (.const_ qpackEncTy)]
  retTy := sizeTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    let (eB, eO, nb) := g
    ⌜args = [.ptr eB (Int64.ofInt (eO : Int))] ∧ eO + L.encBlockedOff + 128 < ptrDiffLimit⌝ ∗
    PointsTo tags eB (eO + L.encBlockedOff + 104) q sizeTy (.int .u64 nb)
  post := fun g _ rv =>
    let (eB, eO, nb) := g
    ⌜rv = .int .u64 nb⌝ ∗
    PointsTo tags eB (eO + L.encBlockedOff + 104) q sizeTy (.int .u64 nb)

theorem enc_get_num_blocked2_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : QpackLayout prog.tags) (q : Frac)
    (hKslLen : PCMFnValid prog cfg ext n "nghttp3_ksl_len" (kslLenSpec prog.tags q))
    (hproto : prog.fnProtos "nghttp3_ksl_len" = some (sizeTy, [.ptr (.const_ kslTy)], false))
    (hlook : (prog.fnStatics "nghttp3_qpack_encoder_get_num_blocked_streams2" ++ prog.globalEnv).lookup "nghttp3_ksl_len" = none)
    (henum : enumConst? prog.tags "nghttp3_ksl_len" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_encoder_get_num_blocked_streams2"
      qpackTU_fn_nghttp3_qpack_encoder_get_num_blocked_streams2 (encGetNumBlocked2Spec prog.tags L q) := by
  pcm_enter
  rcases _g with ⟨eB, eO, nb⟩
  dsimp only [encGetNumBlocked2Spec] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; subst ha1
  have hflB := L.encBlockedConstTy
  have hlim1 : eO + L.encBlockedOff < ptrDiffLimit := by omega
  pcm_steps
  have hco : coerceCallArgs _m [.ptr (.const_ kslTy)] false
      [(.ptr eB (Int64.ofInt ((eO + L.encBlockedOff : Nat) : Int)), .ptr (.const_ kslTy))] =
      some [.ptr eB (Int64.ofInt ((eO + L.encBlockedOff : Nat) : Int))] := rfl
  refine WP.call_args_pcm (eB, eO + L.encBlockedOff, nb) hKslLen rfl hco
    (_hSt.conseq (by
      dsimp only [kslLenSpec]
      exact (show _ ⊢ PointsTo prog.tags eB (eO + L.encBlockedOff + 104) q sizeTy (.int .u64 nb) ∗
        StackSlot prog.tags _b (.ptr (.const_ qpackEncTy)) (.ptr eB (Int64.ofInt (eO : Int))) by pcm_cancel)
        |>.trans (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim⟩ (Entails.refl _)))))
    trivial ?_
  intro rv m1 os1 hPost _
  dsimp only [kslLenSpec] at hPost
  obtain ⟨rfl, _hSt⟩ := (hPost.conseq (psep_assoc _ _ _).mp).elim_pure_left
  clear hPost
  pcm_steps

/-- API 9: `nghttp3_qpack_encoder_get_num_blocked_streams` -/
def encGetNumBlockedSpec (tags : TypeEnv) (L : QpackLayout tags) (q : Frac) : PCMFnSpec where
  paramTys := [.ptr qpackEncTy]
  retTy := sizeTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    let (eB, eO, nb) := g
    ⌜args = [.ptr eB (Int64.ofInt (eO : Int))] ∧ eO + L.encBlockedOff + 128 < ptrDiffLimit⌝ ∗
    PointsTo tags eB (eO + L.encBlockedOff + 104) q sizeTy (.int .u64 nb)
  post := fun g _ rv =>
    let (eB, eO, nb) := g
    ⌜rv = .int .u64 nb⌝ ∗
    PointsTo tags eB (eO + L.encBlockedOff + 104) q sizeTy (.int .u64 nb)

theorem enc_get_num_blocked_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : QpackLayout prog.tags) (q : Frac)
    (h2 : PCMFnValid prog cfg ext n "nghttp3_qpack_encoder_get_num_blocked_streams2"
      (encGetNumBlocked2Spec prog.tags L q))
    (hproto : prog.fnProtos "nghttp3_qpack_encoder_get_num_blocked_streams2" =
      some (sizeTy, [.ptr (.const_ qpackEncTy)], false))
    (hlook : (prog.fnStatics "nghttp3_qpack_encoder_get_num_blocked_streams" ++ prog.globalEnv).lookup "nghttp3_qpack_encoder_get_num_blocked_streams2" = none)
    (henum : enumConst? prog.tags "nghttp3_qpack_encoder_get_num_blocked_streams2" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_encoder_get_num_blocked_streams"
      qpackTU_fn_nghttp3_qpack_encoder_get_num_blocked_streams (encGetNumBlockedSpec prog.tags L q) := by
  pcm_enter
  rcases _g with ⟨eB, eO, nb⟩
  dsimp only [encGetNumBlockedSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; subst ha1
  pcm_steps
  have hco : coerceCallArgs _m [.ptr (.const_ qpackEncTy)] false
      [(.ptr eB (Int64.ofInt (eO : Int)), .ptr qpackEncTy)] =
      some [.ptr eB (Int64.ofInt (eO : Int))] := rfl
  refine WP.call_args_pcm (eB, eO, nb) h2 rfl hco
    (_hSt.conseq (by
      dsimp only [encGetNumBlocked2Spec]
      exact (show _ ⊢ PointsTo prog.tags eB (eO + L.encBlockedOff + 104) q sizeTy (.int .u64 nb) ∗
        StackSlot prog.tags _b (.ptr qpackEncTy) (.ptr eB (Int64.ofInt (eO : Int))) by pcm_cancel)
        |>.trans (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim⟩ (Entails.refl _)))))
    trivial ?_
  intro rv m1 os1 hPost _
  dsimp only [encGetNumBlocked2Spec] at hPost
  obtain ⟨rfl, _hSt⟩ := (hPost.conseq (psep_assoc _ _ _).mp).elim_pure_left
  clear hPost
  pcm_steps

end Nghttp3.Proof.Qpack
