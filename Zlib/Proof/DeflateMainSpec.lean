import Zlib.Proof.DeflateResetFlush
import Zlib.Proof.DeflateReset
import Zlib.Proof.TreesCore
import Zlib.Proof.DeflateStateInit
import Zlib.Proof.DeflateMainPostC
import Zlib.Proof.DeflateMainCrcProto

/-!
# `deflate()` — decomposition, spec environment and packaging (`Zlib.Proof.DeflateMainSpec`)

## Hand-off (newest state)

* Packaging is complete modulo named hypotheses:
  `deflateMainSpec h userExt B hframe hvc : FrozenCallSpec … deflateTU_fn_deflate DeflatePre FrozenDeflatePost`
  and `deflate_safe_of … hobl`.  The block functions are parameters `B : DeflateBlockFns`.
* Remaining named hypotheses: `DeflateMainFrame` (the four framing obligations of
  `FrozenCallSpec.of_vcFn_localEffect`), `DeflateMainVC` (the body VC; segments below),
  `DeflateSafeObl` (the `ZlibInv` pre/post bridge of `to_contractSafe_inv`).

## Decomposition of `deflate()` (`Zlib/Deflate.lean:713-992`, ≈ 160 C statements)

1. **Entry checks** (≈ 15 stmts): `deflateStateCheck(strm) || flush > Z_BLOCK || flush < 0`
   → `Z_STREAM_ERROR`; `s = strm->state`; `ERR_RETURN(Z_STREAM_ERROR)` on `next_out == NULL`,
   `avail_in != 0 && next_in == NULL`, `status == FINISH_STATE && flush != Z_FINISH`;
   `ERR_RETURN(Z_BUF_ERROR)` on `avail_out == 0`; `old_flush = last_flush; last_flush = flush`;
   leading `flush_pending` (return `Z_OK` with `last_flush = -1` if `avail_out == 0`) or the
   `RANK(flush) <= RANK(old_flush)` buffer error; the `FINISH_STATE && avail_in != 0` error.
   Callees: `deflateStateCheck`, `flush_pending`.  `ERR_RETURN` writes `strm->msg = z_errmsg[…]`.
2. **`INIT_STATE` zlib header** (≈ 20 stmts): `wrap == 0 → BUSY_STATE`; header word from
   `w_bits`, `strategy`, `level`, `strstart` (`PRESET_DICT`), `header += 31 - header % 31`;
   `putShortMSB` ×1 or ×3; `strm->adler = adler32(0, Z_NULL, 0)`; `status = BUSY_STATE`;
   `flush_pending` and "return `Z_OK` if `pending != 0`" (the *flush-and-return* pattern).
3. **gzip header states** (≈ 75 stmts):
   `GZIP_STATE` (`crc32(0,NULL,0)`, 10 `put_byte`s, two branches on `gzhead == NULL`;
   the `NULL` branch ends in flush-and-return, the other sets `gzindex = 0`, `EXTRA_STATE`,
   optionally `strm->adler = crc32_z(adler, pending_buf, pending)`);
   `EXTRA_STATE` (`while (pending + left > pending_buf_size)` loop of `zmemcpy` +
   `HCRC_UPDATE(beg)` (= `if (gzhead->hcrc && pending > beg) adler = crc32_z(...)`) +
   flush-and-return, then a final `zmemcpy`);
   `NAME_STATE` / `COMMENT_STATE` (`do { if pending == size { HCRC_UPDATE; flush-and-return }
   val = name[gzindex++]; put_byte } while (val != 0)` loops over the user's C strings);
   `HCRC_STATE` (two `put_byte`s guarded by a flush-and-return, `crc32(0,…)`, `BUSY_STATE`,
   flush-and-return).  Loop invariants: `gzindex ≤ strlen` / `extra_len % 65536` (from
   `DeflatePre`), `pending ≤ pending_buf_size`.
4. **Compression dispatch** (≈ 30 stmts): guard `avail_in != 0 || lookahead != 0 ||
   (flush != Z_NO_FLUSH && status != FINISH_STATE)`;
   `bstate = level == 0 ? deflate_stored : strategy == Z_HUFFMAN_ONLY ? deflate_huff :
   strategy == Z_RLE ? deflate_rle : (*(configuration_table[level].func))(s, flush)`;
   `finish_started/finish_done → FINISH_STATE`; `need_more/finish_started → return Z_OK`
   (with `last_flush = -1` when `avail_out == 0`); `block_done`: `_tr_align` (partial flush),
   `_tr_stored_block(s, NULL, 0, 0)` (not `Z_BLOCK`), on `Z_FULL_FLUSH` `CLEAR_HASH(s)`
   (`head[hash_size-1] = NIL; zmemzero(head, (hash_size-1)*2)`) and the `lookahead == 0` reset
   of `strstart/block_start/insert`; `flush_pending` and return if `avail_out == 0`.
5. **Trailer** (≈ 20 stmts): `flush != Z_FINISH → Z_OK`; `wrap <= 0 → Z_STREAM_END`;
   `wrap == 2`: 8 `put_byte`s of `adler` / `total_in`; else 2 `putShortMSB`;
   `flush_pending`; `wrap = -wrap`; return `pending != 0 ? Z_OK : Z_STREAM_END`.

## The function-pointer call `(*(configuration_table[s->level].func))(s, flush)`

`vcExprR_call_mk` evaluates the callee expression to a value `.fnPtr sym` of a `.fnPtr` type
and then looks the contract up by `sym` in the `ContractEnv`; there is no special indirect-call
rule.  Here the callee is a read of the `func` field (type `configFuncFieldTy`) of entry
`level` of the read-only global `configuration_table`; `InitLibzAllProps.configuration_table_prop`
gives, for every `i < 10`, `readVal … (16*i + 8) configFuncFieldTy = some (.fnPtr fnm)` with
`fnm = (configurationTableVals[i]!).2.2.2.2` (`deflate_stored` for 0, `deflate_fast` for 1–3,
`deflate_slow` for 4–9).  Hence the spec environment must map the three symbols
`"deflate_stored"`, `"deflate_fast"`, `"deflate_slow"` (plus the directly called
`"deflate_huff"`, `"deflate_rle"`) to the block-function contracts; the VC splits on
`level ∈ [0, 9]` (`DeflateAllocInv`) and the global block is unchanged since `m0`
(`LibGlobalsOk.roGlobals`).  `deflate_main_specs` below does exactly this.

## Block-function call sites vs. the corrected preconditions (M1–M7)

At the dispatch the caller holds `DeflateStateInv` (from `DeflatePre`, preserved by the header
states, which only touch `pending`, `status`, `gzindex`, `adler`) and `last_flush = flush`
(just written, `0 ≤ flush ≤ 5`):
* M2 (`last_flush ≠ -2`): established — `last_flush := flush ∈ [0,5]` at entry, and every
  path that sets `last_flush = -1` returns before the dispatch.
* M1 (`sym_next + 3 ≤ sym_end`): NOT established by `deflate()` itself; it holds only if the
  invariant excludes `sym_next = sym_end` between calls (each block function flushes the
  block when `sym_next == sym_end` before returning).  Needs the invariant strengthening.
* M3 (`diff + 86·(sym_end − sym_next) ≤ 2^30`): likewise an invariant property, not
  re-established by `deflate()`; `deflate()` only resets `block_start = strstart = 0` on
  `Z_FULL_FLUSH` with `lookahead == 0`, which preserves it.
* M6 / M7 concern the block functions' posts; `deflate()` only consumes `FrozenDeflateBlockPost`'s
  `DeflateStateInv` and footprint, and must use the state block to pin the witness (M6).

## Progress (`DeflatePostW`) — correction 8

The consumer clause "`availOut' < availOut → Tuple5Le t' t ∧ (availOut' = 0 → Tuple5Lt t' t)`"
(no `availOut ≥ 8` guard) is FALSE.  Counterexample: `avail_in = 0`, `lookahead = 0`,
`pending = 0`, `last_flush = Z_NO_FLUSH`, `flush = Z_SYNC_FLUSH`, `avail_out = 3`.  The pending
check passes (`RANK` increases), the block function returns `block_done` without tallying,
`_tr_stored_block(s, NULL, 0, 0)` appends an empty stored block (≥ 4 bytes) to `pending`,
`flush_pending` drains 3 bytes, `avail_out = 0`, `last_flush = -1`.  The tuple goes from
`(0, 0, 3, 0, 1)` to `(0, 0, 3, p, 1)` with `p ≥ 1`: neither `Le` nor `Lt`.  The next call
drains `pending`, and if `avail_out` stays positive it appends another empty block: with
`avail_out ≤ 6` and the same flush, `deflate` can emit flush markers forever (zlib.h: "make
sure that avail_out is greater than six to avoid repeated flush markers").  The `availOut ≥ 8`
guard of the frozen clause is therefore necessary.  Only `Z_PARTIAL_FLUSH`, `Z_SYNC_FLUSH`
and `Z_FULL_FLUSH` append bytes without consuming input or advancing the phase.  So the
strongest clause expected to hold (stated in `DeflateProgressW`; not yet proved) is
`availOut' < availOut → ((availOut ≥ 8 ∨ flush ∈ {0, 4, 5}) → Tuple5Le t' t) ∧
(availOut' = 0 → availOut ≥ 8 → Tuple5Lt t' t)`.
`gz_comp` meets the guard: it resets `avail_out = state->size` (`≥ 8` by `gzbuffer`) before
every call with `flush ∉ {Z_NO_FLUSH, Z_FINISH}`.  The `gzhead = NULL` restriction is needed
only for the gzip header states, whose `gzindex` progress `deflateEmitTuple` does not measure.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- Annotated body of `deflate`. -/
def deflateMainAnn : AnnStmt := annotateCStmt {} deflateTU_fn_deflate.body

theorem deflateMainAnn_erase : deflateMainAnn.erase = deflateTU_fn_deflate.body :=
  erase_annotateCStmt {} deflateTU_fn_deflate.body

/-- The five block functions, taken as parameters with their frozen field types. -/
structure DeflateBlockFns (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler) where
  stored : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_stored
    (DeflateStoredPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0)
  fast : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
    (DeflateFastPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0)
  slow : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
    (DeflateLevelPosPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0)
  rle : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
    (DeflateFastPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0)
  huff : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_huff
    (DeflateFastPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0)

/-- Callee environment of `deflate()`. -/
noncomputable def deflateMainSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  let w1 := wave1FrozenSpecs h.base userExt
  (Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
    (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    (deflateStateCheckSpec h userExt).spec)
    (flushPendingSpec h userExt).spec)
    (putShortMSBSpec h userExt).spec)
    (TreesCore.trAlignSpec' h userExt).spec)
    (TreesCore.trStoredBlockSpec' h userExt).spec)
    w1.adler32)
    (crc32ProtoCallSpec (ext := zlibExt userExt) h.base))
    (dmCrc32zProtoCallSpec (ext := zlibExt userExt) h.base))
    (memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)))
    (memsetSpec h.prog_fns_memset (zlibExt_memset_iff_dw userExt)))
    B.stored.spec)
    B.fast.spec)
    B.slow.spec)
    B.rle.spec)
    B.huff.spec)

/-- Locally corrected progress clause (correction 8; see the module doc). -/
def DeflateProgressW (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (m' : Mem) : Prop :=
  ∀ sb soff dw flush availIn availIn' availOut availOut',
    args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some availIn →
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some availIn' →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut →
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some availOut' →
    availOut' < availOut →
    ((8 ≤ availOut ∨ flush.toInt = 0 ∨ flush.toInt = 4 ∨ flush.toInt = 5) →
      Tuple5Le (deflateEmitTuple prog.tags m' dw availIn' flush.toInt)
        (deflateEmitTuple prog.tags m dw availIn flush.toInt)) ∧
    (availOut' = 0 → 8 ≤ availOut →
      Tuple5Lt (deflateEmitTuple prog.tags m' dw availIn' flush.toInt)
        (deflateEmitTuple prog.tags m dw availIn flush.toInt))

/-- Termination measure for callers looping on `deflate` (design question (c), stated, not proved):
the emit tuple's first three components, then `pending + 8·[last_flush ∉ {flush, -1}]`
(a flush marker of a new flush value is still owed), then `[last_flush = -1]`. -/
def deflateFlushMeasure (tags : TypeEnv) (m : Mem) (dw : DeflateWitness) (availIn : Nat) (flush : Int) :
    Nat × Nat × Nat × Nat × Nat :=
  let t := deflateEmitTuple tags m dw availIn flush
  let st := Val.ptr dw.stBid 0
  let lf := (readIntField? tags m st "internal_state" "last_flush").getD (-2)
  let pend := (readNatField? tags m st "internal_state" "pending").getD 0
  (t.1, t.2.1, t.2.2.1, pend + (if lf = flush ∨ lf = -1 then 0 else 8), if lf = -1 then 1 else 0)

/-- The pre-correction-34 form of `DeflateProgressGC` (guard only for `last_flush = -1`), as an internal fact
relative to the memory after the `last_flush = flush` store (where the correction-34 guard is not available). -/
def DeflateProgressG (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (m' : Mem) : Prop :=
  ∀ sb soff dw flush availIn availIn' availOut availOut',
    args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some availIn →
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some availIn' →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut →
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some availOut' →
    availOut' < availOut →
    (readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some (-1) → 8 ≤ availOut) →
    Tuple5Lt (deflateFlushMeasure prog.tags m' dw availIn' flush.toInt)
      (deflateFlushMeasure prog.tags m dw availIn flush.toInt)

/-- Proposed loop-termination clause: every output-producing call strictly decreases
`deflateFlushMeasure`, provided a call entered with `last_flush = -1` has at least 8 bytes of output
space (the marker of `_tr_stored_block` / `_tr_align` is at most 7 bytes); correction 34: the same for a call
entered with `last_flush = flush ∉ {Z_NO_FLUSH, Z_FINISH}` and bytes pending (zlib.h: "make sure that avail_out
is greater than six when the flush marker begins"). -/
def DeflateProgressGC (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (m' : Mem) : Prop :=
  ∀ sb soff dw flush availIn availIn' availOut availOut',
    args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some availIn →
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some availIn' →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut →
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some availOut' →
    availOut' < availOut →
    (readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some (-1) → 8 ≤ availOut) →
    (readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt →
      flush.toInt ≠ 0 → flush.toInt ≠ 4 → ∀ p,
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some p → p ≠ 0 → 8 ≤ availOut) →
    Tuple5Lt (deflateFlushMeasure prog.tags m' dw availIn' flush.toInt)
      (deflateFlushMeasure prog.tags m dw availIn flush.toInt)

/-- `deflateFlushMeasure` at `m` with the entry `last_flush` value `lf` in place of the stored one (correction 33:
after the `last_flush = flush` store the stored value no longer carries the `+8` credit). -/
def deflateFlushMeasureL (tags : TypeEnv) (m : Mem) (dw : DeflateWitness) (availIn : Nat) (flush lf : Int) :
    Nat × Nat × Nat × Nat × Nat :=
  let t := deflateEmitTuple tags m dw availIn flush
  let pend := (readNatField? tags m (.ptr dw.stBid 0) "internal_state" "pending").getD 0
  (t.1, t.2.1, t.2.2.1, pend + (if lf = flush ∨ lf = -1 then 0 else 8), if lf = -1 then 1 else 0)

/-- `DeflateProgressGC` relative to a memory after the `last_flush` store, with the entry value `lf`
(correction 33). -/
def DeflateProgressGL (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (m' : Mem) (lf : Int) : Prop :=
  ∀ sb soff dw flush availIn availIn' availOut availOut',
    args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some availIn →
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some availIn' →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut →
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some availOut' →
    availOut' < availOut →
    (lf = -1 → 8 ≤ availOut) →
    (lf = flush.toInt → flush.toInt ≠ 0 → flush.toInt ≠ 4 → ∀ p,
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some p → p ≠ 0 → 8 ≤ availOut) →
    Tuple5Lt (deflateFlushMeasure prog.tags m' dw availIn' flush.toInt)
      (deflateFlushMeasureL prog.tags m dw availIn flush.toInt lf)

/-- Consumer clause (gzwrite `gz_zero`/`gz_write`, stated, not yet proved): with `Z_NO_FLUSH`, a call that
does not return `Z_STREAM_ERROR` and leaves output space consumed all input. No `status ≠ FINISH_STATE`
premise is needed: `status == FINISH_STATE && flush != Z_FINISH` returns `Z_STREAM_ERROR` at entry. -/
def DeflateNoFlushDrains (prog : Prog) (_m : Mem) (args : List Val) (ret : Val) (m' : Mem) : Prop :=
  ∀ sb soff (flush r : BitVec IntKind.i32.bits) availIn' availOut',
    args = [.ptr sb soff, .int .i32 flush] → ret = .int .i32 r → flush.toInt = 0 → r.toInt ≠ -2 →
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some availIn' →
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some availOut' →
    availOut' ≠ 0 → availIn' = 0

/-- Repeated-flush idle clause (gzwrite residue case): a call entered with `last_flush = flush`
(a repeated flush value other than `Z_FINISH`), no input and nothing pending returns `Z_BUF_ERROR`
(or `Z_STREAM_ERROR`, e.g. after `Z_FINISH`) and produces no output. `pending = 0` is needed:
`deflatePrime` can leave pending bytes without touching `last_flush`. -/
def DeflateRepeatIdle (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (ret : Val) (m' : Mem) : Prop :=
  ∀ sb soff (flush : BitVec IntKind.i32.bits) dw availOut,
    args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    0 ≤ flush.toInt → flush.toInt ≤ 5 → flush.toInt ≠ 4 →
    readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some 0 →
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some 0 →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut → 0 < availOut →
    (∃ r : BitVec IntKind.i32.bits, ret = .int .i32 r ∧ (r.toInt = -5 ∨ r.toInt = -2)) ∧
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some availOut

/-- `DeflateRepeatIdle` as owed after the `last_flush` write, where the entry value `lf` of `last_flush`
is a parameter (`DeflateMainRebase` instantiates it). -/
def DeflateRepeatIdleL (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (ret : Val) (m' : Mem) (lf : Int) :
    Prop :=
  ∀ sb soff (flush : BitVec IntKind.i32.bits) dw availOut,
    args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    0 ≤ flush.toInt → flush.toInt ≤ 5 → flush.toInt ≠ 4 →
    lf = flush.toInt →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some 0 →
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some 0 →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut → 0 < availOut →
    (∃ r : BitVec IntKind.i32.bits, ret = .int .i32 r ∧ (r.toInt = -5 ∨ r.toInt = -2)) ∧
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some availOut

/-- `DeflateNoFlushDrains` as owed after the entry checks (`dmKBC`): with the extra premise
`status ≠ FINISH_STATE`, discharged by `DeflateXC.toF` from the entry check. -/
def DeflateNoFlushDrainsC (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (ret : Val) (m' : Mem) : Prop :=
  ∀ sb soff (flush r : BitVec IntKind.i32.bits) availIn' availOut',
    args = [.ptr sb soff, .int .i32 flush] → ret = .int .i32 r → flush.toInt = 0 → r.toInt ≠ -2 →
    (∀ dw, DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666) →
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some availIn' →
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some availOut' →
    availOut' ≠ 0 → availIn' = 0

namespace DeflateMain

/-- Consumer clause (4th, for callers establishing `DeflateRepeatIdle`'s `pending = 0` from the previous
call's post): a call that does not return `Z_STREAM_ERROR` and leaves output space has nothing pending. -/
def DeflatePendingDrained (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (ret : Val) (m' : Mem) : Prop :=
  ∀ sb soff (flush r : BitVec IntKind.i32.bits) dw aO' p',
    args = [.ptr sb soff, .int .i32 flush] → ret = .int .i32 r → r.toInt ≠ -2 →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' → aO' ≠ 0 →
    readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending" = some p' → p' = 0

end DeflateMain

/-- The consumer clauses of `DeflatePostW`. -/
def DeflateX (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (ret : Val) (m' : Mem) : Prop :=
  DeflateNoFlushDrains prog m args ret m' ∧ DeflateProgressGC prog gEnv m args m' ∧
    DeflateRepeatIdle prog gEnv m args ret m' ∧ DeflateMain.DeflatePendingDrained prog gEnv m args ret m'

/-- The consumer clauses as owed after the entry checks. -/
def DeflateXC (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (ret : Val) (m' : Mem) : Prop :=
  DeflateNoFlushDrainsC prog gEnv m args ret m' ∧ DeflateProgressGC prog gEnv m args m' ∧
    DeflateRepeatIdle prog gEnv m args ret m' ∧ DeflateMain.DeflatePendingDrained prog gEnv m args ret m'

/-- The consumer clauses as owed after the `last_flush` write. -/
def DeflateXCL (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (ret : Val) (m' : Mem) (lf : Int) : Prop :=
  DeflateNoFlushDrainsC prog gEnv m args ret m' ∧ DeflateProgressGL prog gEnv m args m' lf ∧
    DeflateRepeatIdleL prog gEnv m args ret m' lf ∧ DeflateMain.DeflatePendingDrained prog gEnv m args ret m'

theorem DeflateXC.toX {prog : Prog} {gEnv : Env} {m : Mem} {args : List Val} {ret : Val} {m' : Mem}
    (hfact : ∀ sb soff (flush : BitVec IntKind.i32.bits) dw, args = [.ptr sb soff, .int .i32 flush] →
      DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" = some 666 → flush.toInt = 4)
    (hx : DeflateXC prog gEnv m args ret m') : DeflateX prog gEnv m args ret m' :=
  ⟨fun sb soff flush r aI' aO' ha hr hf hr2 h1 h2 h3 =>
    hx.1 sb soff flush r aI' aO' ha hr hf hr2 (fun dw hi h6 => by have := hfact sb soff flush dw ha hi h6; rw [hf] at this; exact absurd this (by decide))
      h1 h2 h3, hx.2.1, hx.2.2.1, hx.2.2.2⟩

namespace DeflateMain

/-- 28 (gzwrite): a call that does not return `Z_STREAM_ERROR` and leaves output space has not left
`last_flush = -1`. -/
def DeflateLastFlushOut (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (ret : Val) (m' : Mem) : Prop :=
  ∀ sb soff (flush r : BitVec IntKind.i32.bits) dw aO',
    args = [.ptr sb soff, .int .i32 flush] → ret = .int .i32 r → r.toInt ≠ -2 →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' → aO' ≠ 0 →
    readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "last_flush" ≠ some (-1)

/-- 29 (gzwrite): a call with `flush ≠ Z_FINISH` that does not return `Z_STREAM_ERROR` does not leave
`FINISH_STATE`. -/
def DeflateNotFinishState (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (ret : Val) (m' : Mem) : Prop :=
  ∀ sb soff (flush r : BitVec IntKind.i32.bits) dw,
    args = [.ptr sb soff, .int .i32 flush] → ret = .int .i32 r → r.toInt ≠ -2 → flush.toInt ≠ 4 →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666

/-- The `sym_next` rest clause at a memory. -/
def DeflateSymRestAt (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (m' : Mem) : Prop :=
  ∀ sb soff (flush : BitVec IntKind.i32.bits) dw sn,
    args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn → sn ≠ 0 →
    ∃ bs ss, readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "block_start" = some bs ∧
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧ bs < ss

/-- 30 (`deflateParams` P2): at exit, tallied symbols imply `block_start < strstart`. -/
def DeflateSymNextRest (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (ret : Val) (m' : Mem) : Prop :=
  ∀ (r : BitVec IntKind.i32.bits), ret = .int .i32 r → r.toInt ≠ -2 → DeflateSymRestAt prog gEnv m args m'

/-- The extra consumer clauses (28–30). -/
def DeflateXExtra (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (ret : Val) (m' : Mem) : Prop :=
  DeflateLastFlushOut prog gEnv m args ret m' ∧ DeflateNotFinishState prog gEnv m args ret m' ∧
    DeflateSymNextRest prog gEnv m args ret m'

/-- The consumer clauses as the spec pass freezes them. -/
def DeflateXFull (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (ret : Val) (m' : Mem) : Prop :=
  DeflateX prog gEnv m args ret m' ∧ DeflateXExtra prog gEnv m args ret m'

/-- The entry check `status == FINISH_STATE && flush != Z_FINISH → Z_STREAM_ERROR`, as a fact at `m`. -/
def DeflateEntryFin (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) : Prop :=
  ∀ sb soff (flush : BitVec IntKind.i32.bits) dw, args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" = some 666 → flush.toInt = 4

/-- `DeflateXExtra` as owed inside the body: not-finish under the entry check, the `sym_next` clause under the
entry rest clause. -/
def DeflateXExtraC (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (ret : Val) (m' : Mem) : Prop :=
  DeflateLastFlushOut prog gEnv m args ret m' ∧
    (DeflateEntryFin prog gEnv m args → DeflateNotFinishState prog gEnv m args ret m') ∧
    (DeflateSymRestAt prog gEnv m args m → DeflateSymNextRest prog gEnv m args ret m')

/-- `DeflateXExtra` at the function level, the `sym_next` clause still under the entry rest clause. -/
def DeflateXExtraT (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (ret : Val) (m' : Mem) : Prop :=
  DeflateLastFlushOut prog gEnv m args ret m' ∧ DeflateNotFinishState prog gEnv m args ret m' ∧
    (DeflateSymRestAt prog gEnv m args m → DeflateSymNextRest prog gEnv m args ret m')

theorem DeflateXExtraC.toT {prog : Prog} {gEnv : Env} {m : Mem} {args : List Val} {ret : Val} {m' : Mem}
    (hf : DeflateEntryFin prog gEnv m args) (h : DeflateXExtraC prog gEnv m args ret m') :
    DeflateXExtraT prog gEnv m args ret m' := ⟨h.1, h.2.1 hf, h.2.2⟩

theorem DeflateXExtraT.toX {prog : Prog} {gEnv : Env} {m : Mem} {args : List Val} {ret : Val} {m' : Mem}
    (hs : DeflateSymRestAt prog gEnv m args m) (h : DeflateXExtraT prog gEnv m args ret m') :
    DeflateXExtra prog gEnv m args ret m' := ⟨h.1, h.2.1, h.2.2 hs⟩

end DeflateMain

/-- `DeflatePostW`: the frozen post plus the consumer clauses `DeflateNoFlushDrains` (gz_zero/gz_write
progress), `DeflateProgressGC` (`deflateFlushMeasure` termination under the guard "entered with
`last_flush = -1` ⇒ `avail_out ≥ 8`") and `DeflateRepeatIdle` (residue case). -/
def DeflatePostW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenDeflatePostC prog gEnv m0 os0 m os args ret m' os' ∧ DeflateX prog gEnv m args ret m'

/-- `DeflatePostW` as owed after the entry checks. -/
def DeflatePostWC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenDeflatePostC prog gEnv m0 os0 m os args ret m' os' ∧ DeflateXC prog gEnv m args ret m'

/-- `DeflatePostW` as owed after the `last_flush` write. -/
def DeflatePostWCL (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (lf : Int)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenDeflatePostC prog gEnv m0 os0 m os args ret m' os' ∧ DeflateXCL prog gEnv m args ret m' lf

/-- `DeflatePostW` with the extra consumer clauses (the post the spec pass freezes). -/
def DeflatePostWF (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  DeflatePostW prog gEnv m0 os0 m os args ret m' os' ∧ DeflateMain.DeflateXExtra prog gEnv m args ret m'

/-- `DeflatePostWF` as proved by the body (the `sym_next` clause under the entry rest clause). -/
def DeflatePostWFT (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  DeflatePostW prog gEnv m0 os0 m os args ret m' os' ∧ DeflateMain.DeflateXExtraT prog gEnv m args ret m'

/-- `DeflatePostWF` as owed after the entry checks. -/
def DeflatePostWFC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  DeflatePostWC prog gEnv m0 os0 m os args ret m' os' ∧ DeflateMain.DeflateXExtraC prog gEnv m args ret m'

/-- `DeflatePostWF` as owed after the `last_flush` write. -/
def DeflatePostWFCL (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (lf : Int)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  DeflatePostWCL prog gEnv m0 os0 lf m os args ret m' os' ∧ DeflateMain.DeflateXExtraC prog gEnv m args ret m'

/-- Named hypothesis: the body VC of `deflate()` (segments 1–5). -/
def DeflateMainVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  vcFn prog zlibPointerConfig (deflateMainSpecs h userExt B) deflateTU_fn_deflate deflateMainAnn
    (DeflatePre prog gEnv m0 os0) (FrozenDeflatePost prog gEnv m0 os0)

/-- Named hypothesis: the framing obligations of `FrozenCallSpec.of_vcFn_localEffect`. -/
structure DeflateMainFrame (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop where
  heff : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
    StackSlotExt bs m_clean m → DeflatePre prog gEnv m0 os0 m_clean os args →
    FrozenDeflatePost prog gEnv m0 os0 m os args rv m' os' →
    ∃ mr mb a f, LocalEffect m m' os os' mr mb a f ∧ (∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x)
  ext : ∀ {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val},
    m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
    FrozenDeflatePost prog gEnv m0 os0 m0' os0' args rv m1 os' →
    FrozenDeflatePost prog gEnv m0 os0 m0' os0' args rv m2 os'
  mono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
    StackSlotExt bs m_clean m → DeflatePre prog gEnv m0 os0 m_clean os args →
    DeflatePre prog gEnv m0 os0 m os args
  drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
    StackSlotExt bs m_clean m →
    (∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0) →
    DeflatePre prog gEnv m0 os0 m_clean os args → FrozenDeflatePost prog gEnv m0 os0 m os args rv m_after os' →
    FrozenDeflatePost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os'

/-- The `deflate` field of `FrozenDeflateExportSpecs`, from the named hypotheses. -/
noncomputable def deflateMainSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hframe : DeflateMainFrame prog gEnv m0 os0)
    (hvc : DeflateMainVC h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (FrozenDeflatePost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (deflateMainSpecs h userExt B)
    deflateTU_fn_deflate deflateMainAnn
    (DeflatePre prog gEnv m0 os0) (FrozenDeflatePost prog gEnv m0 os0)
    h.prog_fns_deflate deflateMainAnn_erase
    (fun p hp => by
      simp [deflateTU_fn_deflate] at hp
      rcases hp with rfl | rfl <;> rfl)
    (Or.inl rfl) hframe.heff hframe.ext hframe.mono hframe.drop hvc


/-- M11 (copy of `M11HeadClause`, `DeflateBlocksFastInv`): every hash-head entry is `0` or ends a full
`MIN_MATCH` before `strstart + lookahead`. -/
def dmM11HeadClause (tags : TypeEnv) (m : Mem) (dw : DeflateWitness) : Prop :=
  ∀ ss look hsize,
    readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss →
    readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look →
    readNatField? tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ hv.toNat + 3 ≤ ss + look)

theorem dmM11_congr {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    (hst : m2.blocks dw.stBid = m1.blocks dw.stBid) (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (h : dmM11HeadClause tags m1 dw) : dmM11HeadClause tags m2 dw := by
  intro ss look hsize h1 h2 h3 i hi
  rw [readNatField?_congr_block tags hst] at h1 h2 h3
  obtain ⟨hv, e, hb⟩ := h ss look hsize h1 h2 h3 i hi
  exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact e, hb⟩

/-- The extra entry facts of `DeflatePreW` (to be folded into the shared invariant by the consolidated
pass: M1, M3, S2, correction 10, correction 9). -/
structure DMExtra (prog : Prog) (gEnv : Env) (m0 m : Mem) (args : List Val) : Prop where
  zerr : ZErrmsgReady prog.tags gEnv m0
  st : ∀ sb soff flush dw, args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    ∀ sn se ss bs lvl bv,
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_end" = some se →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss →
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bs →
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl →
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv →
      sn + 3 ≤ se ∧ (ss : Int) - bs + 86 * ((se : Int) - sn) ≤ 2 ^ 30 + 1 ∧ (lvl = 0 → sn = 0) ∧ bv < 8
  /-- correction 11: `RANK(old_flush)` must not overflow; at rest `last_flush ∈ [-2, 5]`. -/
  lastFlushRange : ∀ sb soff flush dw, args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    ∀ lf, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf → -2 ≤ lf ∧ lf ≤ 5
  /-- correction 13: at rest, `pending == 0 → pending_out == pending_buf` (`flush_pending` resets
  `pending_out` when `pending` reaches 0; nothing else moves `pending_out`). Needed for `putShortMSB`. -/
  pendOut : ∀ sb soff flush dw, args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some 0 →
    readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0)
  /-- M11 (from the block-function proofs; destined for the invariant like M1/M3). -/
  m11 :
  ∀ sb soff (flush : BitVec IntKind.i32.bits) dw, args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    ∀ lvl mt, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt →
      (lvl ≠ 0 ∨ mt = 0) → dmM11HeadClause prog.tags m dw

/-- Locally strengthened precondition of `deflate()`. -/
def DeflatePreW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  DeflatePre prog gEnv m0 os0 m os args ∧ DMExtra prog gEnv m0 m args

section DMExtraProj

variable {prog : Prog} {gEnv : Env} {m0 m : Mem} {args : List Val}

theorem DMExtra.zErrmsg (hx : DMExtra prog gEnv m0 m args) : ZErrmsgReady prog.tags gEnv m0 := hx.zerr

theorem DMExtra.symSlack (hx : DMExtra prog gEnv m0 m args) {sb : BlockId} {soff : Int64}
    {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (ha : args = [.ptr sb soff, .int .i32 flush]) (hi : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    {sn se ss : Nat} {bs lvl bv : Int}
    (h1 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn)
    (h2 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_end" = some se)
    (h3 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (h4 : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bs)
    (h5 : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl)
    (h6 : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv) :
    sn + 3 ≤ se :=
  (hx.st sb soff flush dw ha hi sn se ss bs lvl bv h1 h2 h3 h4 h5 h6).1

theorem DMExtra.blockDist (hx : DMExtra prog gEnv m0 m args) {sb : BlockId} {soff : Int64}
    {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (ha : args = [.ptr sb soff, .int .i32 flush]) (hi : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    {sn se ss : Nat} {bs lvl bv : Int}
    (h1 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn)
    (h2 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_end" = some se)
    (h3 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (h4 : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bs)
    (h5 : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl)
    (h6 : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv) :
    (ss : Int) - bs + 86 * ((se : Int) - sn) ≤ 2 ^ 30 + 1 :=
  (hx.st sb soff flush dw ha hi sn se ss bs lvl bv h1 h2 h3 h4 h5 h6).2.1

theorem DMExtra.storedSym (hx : DMExtra prog gEnv m0 m args) {sb : BlockId} {soff : Int64}
    {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (ha : args = [.ptr sb soff, .int .i32 flush]) (hi : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    {sn se ss : Nat} {bs lvl bv : Int}
    (h1 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn)
    (h2 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_end" = some se)
    (h3 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (h4 : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bs)
    (h5 : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl)
    (h6 : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv) :
    lvl = 0 → sn = 0 :=
  (hx.st sb soff flush dw ha hi sn se ss bs lvl bv h1 h2 h3 h4 h5 h6).2.2.1

theorem DMExtra.biValid (hx : DMExtra prog gEnv m0 m args) {sb : BlockId} {soff : Int64}
    {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (ha : args = [.ptr sb soff, .int .i32 flush]) (hi : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    {sn se ss : Nat} {bs lvl bv : Int}
    (h1 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn)
    (h2 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_end" = some se)
    (h3 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (h4 : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bs)
    (h5 : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl)
    (h6 : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv) :
    bv < 8 :=
  (hx.st sb soff flush dw ha hi sn se ss bs lvl bv h1 h2 h3 h4 h5 h6).2.2.2

end DMExtraProj

/-- Named hypothesis: the body VC of `deflate()` against `DeflatePreW`. -/
def DeflateMainVCW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  vcFn prog zlibPointerConfig (deflateMainSpecs h userExt B) deflateTU_fn_deflate deflateMainAnn
    (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0)

/-- The framing obligations of `FrozenCallSpec.of_vcFn_localEffect` for `DeflatePostW`. -/
structure DeflateMainFrameW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop where
  heff : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
    StackSlotExt bs m_clean m → DeflatePre prog gEnv m0 os0 m_clean os args →
    DeflatePostWFT prog gEnv m0 os0 m os args rv m' os' →
    ∃ mr mb a f, LocalEffect m m' os os' mr mb a f ∧ (∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x)
  ext : ∀ {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val},
    m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
    DeflatePostWFT prog gEnv m0 os0 m0' os0' args rv m1 os' →
    DeflatePostWFT prog gEnv m0 os0 m0' os0' args rv m2 os'
  drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
    StackSlotExt bs m_clean m →
    (∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0) →
    DeflatePre prog gEnv m0 os0 m_clean os args → DeflatePostWFT prog gEnv m0 os0 m os args rv m_after os' →
    DeflatePostWFT prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os'

/-- `deflate` against `DeflatePreW` / `DeflatePostW`, from the frame obligations and `mono`s. -/
noncomputable def deflateMainSpecW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hframe : DeflateMainFrameW prog gEnv m0 os0)
    (hmono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → DeflatePre prog gEnv m0 os0 m_clean os args →
      DeflatePre prog gEnv m0 os0 m os args)
    (hxmono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → DeflatePre prog gEnv m0 os0 m_clean os args →
      DMExtra prog gEnv m0 m_clean args → DMExtra prog gEnv m0 m args)
    (hvc : DeflateMainVCW h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (deflateMainSpecs h userExt B)
    deflateTU_fn_deflate deflateMainAnn
    (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0)
    h.prog_fns_deflate deflateMainAnn_erase
    (fun p hp => by
      simp [deflateTU_fn_deflate] at hp
      rcases hp with rfl | rfl <;> rfl)
    (Or.inl rfl) (fun hs hp hpo => hframe.heff hs hp.1 hpo) hframe.ext
    (fun hs hp => ⟨hmono hs hp.1, hxmono hs hp.1 hp.2⟩)
    (fun hs hk hp hpo => hframe.drop hs hk hp.1 hpo) hvc

end Zlib.Proof
