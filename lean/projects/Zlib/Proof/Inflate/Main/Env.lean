import Zlib.Proof.Infback.Macros

/-!
# `Zlib.Proof.InflateMainEnv` — Context, Flat State, Invariants & Measure for `inflate()`

`inflate()` is `Zlib/Code/inflate.c.lean:285-883`. Raw AST layout (checked with `#eval` on
`inflateTU_fn_inflate.body`): 35 top-level statements

* `[0..14]`  declarations `state; next; put; have,left; hold; bits; in,out; copy; from;
  here (code); last (code); len; ret; hbuf[4]; static order[19]`
  (registers after the prefix, innermost first: `ret len from copy out in bits hold left have put
  next state flush strm`; stack cells `hbuf last here`, see `mkIfRegs` / `IfCtx.stkEnv`).
* `[15]` `if (inflateStateCheck(strm) || strm->next_out == 0 || (strm->next_in == 0 && strm->avail_in != 0)) return -2;`
* `[16]` `state = strm->state;`  `[17]` `if (mode == TYPE) mode = TYPEDO;`  `[18]` `LOAD()`
* `[19..21]` `in = have; out = left; ret = 0;`
* `[22]` `for (;;) switch (state->mode) { 192 items }`
* `[23]` `inf_leave: ;`  `[24]` `RESTORE()`  `[25]` `updatewindow` / `Z_MEM_ERROR`
* `[26..34]` totals, check, `data_type`, `Z_BUF_ERROR` adjustment, `return ret;`

Switch item index of each `case` label (the target list handed over by
`Sem.findSwitchTarget` is `.nop :: items.drop (i+1)`):
`HEAD 0, FLAGS 17, TIME 26, OS 32, EXLEN 38, EXTRA 41, NAME 45, COMMENT 49, HCRC 52,
DICTID 58, DICT 63, TYPE 67, TYPEDO 69, STORED 77, COPY_ 85, COPY 87, TABLE 92, LENLENS 103,
CODELENS 113, LEN_ 128, LEN 130, LENEXT 143, DIST 147, DISTEXT 156, MATCH 159, LIT 169,
CHECK 175, LENGTH 178, DONE 181, BAD 184, MEM 187, SYNC 189, default 190`.

## Decomposition (per `case`; "Ib" = the `inflateBack` lemma / pattern reused)

Mode numbers: HEAD 16180 … SYNC 16211 (consecutive).  Sizes are rough line estimates for the
case theorem (statement at the "ModeW" level: `∀ strict W, ModeW … → W Q (target list)`).

| case | covers | new | est. |
|---|---|---|---|
| HEAD | `vc_set_mode`, `vc_needbits`(16), `vcStmtList_bad_msg` (×3), `vc_dropbits_expr`, `vc_initbits` | `crc32(0,0,0)`, `CRC2` into `hbuf` (stack array write + crc32 call), `adler32(0,0,0)`, `strm->adler`, `wbits`/`dmax`/`flags` writes, `% 31` check, `head` null branch | 900 |
| FLAGS / TIME / OS | `vc_needbits`, bad_msg, `vc_initbits` | `flags = (int)hold`, `CRC2`/`CRC4` guarded by `flags & 0x200 && wrap & 4`, head null | 600 |
| EXLEN | as above | `length = (unsigned)hold` | 200 |
| EXTRA | Ib STORED copy arithmetic | `copy = min(length, have)`, `crc32(check, next, copy)`, `next += copy` on the input buffer, `goto inf_leave` | 400 |
| NAME / COMMENT | — | `do { len = next[copy++]; } while (len && copy < have)` loop (measure `have - copy`), crc32 | 500 |
| HCRC | needbits, bad_msg | `crc32(0,0,0)`, `strm->adler` | 200 |
| DICTID / DICT | needbits, initbits | `ZSWAP32`, early `return Z_NEED_DICT` (RESTORE + `total_in +=`; needs its own post proof, no updatewindow) | 500 |
| TYPE / TYPEDO | Ib `vc_type_case_full` almost verbatim | `flush == Z_BLOCK/Z_TREES` leave, `Z_TREES` `DROPBITS(2); goto` in fixed arm | 700 |
| STORED / COPY_ / COPY | Ib STORED header (`vc_stored_head`), length check | copy is a single `zmemcpy(put, next, copy)` + `break` (no inner loop): `IfInBuf`/`IfOutBuf` advance, `copy == 0` leave | 900 |
| TABLE / LENLENS / CODELENS | Ib TABLE files (`InfbackModesTable*`): same code shape | `ret = inflate_table(...)` stores into `ret` (leave-post ret facts), resumable entry at LENLENS / CODELENS (mode-16197/16198 clauses of `InflateStateInv`), `lencode` may be `lenfix` at 16198 (gap G3) | 2500 |
| LEN_ / LEN | Ib LEN files (`InfbackModesLen*`) | fast path `RESTORE; inflate_fast(strm, out); LOAD` against `FrozenInflateFastPost` (progress `8*have+bits` strict unless BAD), `back` updates, `LIT` / `TYPE` / `BAD` breaks | 2500 |
| LENEXT / DIST / DISTEXT | Ib LEN extra / dist decode | resumable entries (mode 16201-16203 clauses), `back +=` | 1200 |
| MATCH | Ib copy | window read `window + (wsize - copy)` / `window + (wnext - copy)` (whave/wnext/wsize clause), `put - offset` read of this call's output prefix (`IfOutBuf.wrote`), `left == 0` leave | 900 |
| LIT | Ib literal write | `left == 0` leave, `*put++` | 250 |
| CHECK / LENGTH | needbits, bad_msg | `out -= left; total_out += out; total += out; UPDATE_CHECK(check, put - out, out); out = left` (resets `out`, ghost `IfGhost.outReset`) | 700 |
| DONE / BAD | generic `ret = c; goto inf_leave` | — | 100 |
| MEM / SYNC / default | `return -4` / `return -2` from inside the loop: post with no state change | 250 |
| epilogue `inf_leave:` | — | `InflateMainLeave` | 1500 |

Total ≈ 15 000 lines (≈ 5 000 reusable as near-copies of `Infback*`).

## Loop invariant and measure

* `IfCore ctx rv sf sv s` (flat): registers (`mkIfRegs`), stack cells (`IfStkAt`), all scalar
  `inflate_state` fields as one table (`IfStateAt`, generic write lemma `IfStateAt.of_mut`),
  `IfBase` (static structure: state block meta, strm↔state links, window block),
  input buffer (`IfInBuf`: `next = next_in₀ + (in₀ - have)`, `have` readable), output buffer
  (`IfOutBuf`: `put = next_out₀ + (out₀ - left)`, whole buffer writable, written prefix readable),
  `bits ≤ 39`, `hold < 2^64`, `left ≤ out ≤ avail_out₀`, `in = avail_in₀`, frame `IfFrame`.
* `IfLoopInv` = `IfCore` + `InflateStateInv` itself at the current memory (it does hold at every
  `break` / `goto inf_leave`: inflate never writes `state->hold/bits` inside the loop except in the
  fast path, which leaves `bits < 8`) + `IfGhost` (the facts the post needs about this call) +
  `n = ifMeas ctx s`.
* Measure `ifMeas`: `0` in terminal modes (`mode ≥ DONE`), otherwise
  `1 + 4 * (left * 2^36 + (8 * have + bits)) + rank`, `rank`: CHECK/LENGTH 0, TYPE/TYPEDO 1,
  COPY_/COPY 2, all other modes 3.  Every non-leaving iteration decreases it: `PULLBYTE` keeps
  `8*have+bits`, every `DROPBITS(n≥1)`/`INITBITS` after a `NEEDBITS(n≥1)`, `COPY`, `MATCH`, `LIT`,
  `inflate_fast` (strict progress unless BAD) decrease `(left, 8*have+bits)`, and the
  input-free transitions go down in `rank` (HEAD→TYPEDO, EXLEN…HCRC→TYPE, DICT→TYPE→CHECK,
  TYPEDO→CHECK, COPY→TYPE) or into a terminal mode (any → BAD).  No `TableBitsPrefix` is needed:
  every decode-loop `PULLBYTE` consumes input or leaves.

## Gaps found in the frozen predicates (see `InflatePreL`, `FrozenInflatePostL`, `IfGhost`)

* G1 (`InflateStateInv`, real): no `mode = HEAD → last = 0`.  With `wrap = 0, last = 1, bits = 0`
  at HEAD, `inflate` goes HEAD→TYPEDO→CHECK→LENGTH→DONE and returns `Z_STREAM_END` without input,
  violating `InflatePost`'s clause `mode = 16180 → bits = 0 → r = 1 → availIn' < availIn`.
  Reachable states satisfy it (`inflateResetKeep` sets `last = 0` with `mode = HEAD`; nothing else
  sets HEAD).  Local fix: `InflatePreL` adds `HeadLastZero` (or add it to `InflateStateInv`).
* G2 (`InflateStateInv`, precision only): no `hold < 2 ^ bits`; handled by tracking `hold < 2^64`
  (all `hold` arithmetic is `unsigned long`, wrap-around is defined).
* G3 (`InflateStateInv`, precision only): mode 16198 (CODELENS) states `CodeTableValid` for
  `codes` but `lencode` itself may still be `lenfix` by the generic clause; the case proof must
  split (`lenfix` with root 9 has 512 ≥ 2^7 entries, so `lencode[BITS(lenbits)]` stays in bounds).
* G4 (`FrozenInflateFastPost`, precision only): in the BAD outcome there is no
  `8*have'+bits' ≤ 8*have+bits`; harmless because `ifMeas` is `0` in terminal modes.
* G5 (`InflatePre`): `head = NULL` is required, so every `state->head != Z_NULL` branch is dead;
  the gz_header part of `inflate_contract` (`inflate_header_ready`, `extra_len` bound) is not
  reflected in the frozen pre — fine for the `inflate` field, but `inflate_safe` (ContractSafe)
  must then exclude callers with a non-null `head` or the frozen pre must be widened.
* G6 (not a gap, noted): `InflatePre` allows `next_out` inside the errno block (rw global);
  `IfFrame.step_memMutRange` handles it (errno metadata is preserved by byte writes).
* G7 (`FrozenInflatePost`, required by the gz side for `GzStrmMsgSafe`): `msg'` is only said to be
  null or a read-only C string.  Needed: `msg' = msg` or `msg'` points at a block with
  `(m.blocks b).isNone` (`InflateMsgFresh`; corrected post `FrozenInflatePostL`).  Provable:
  `vc_bad_msg` exports the literal's freshness, loop-carried as `IfMsgOk`.  The same clause is
  wanted from `inflateInit2_`, `inflateReset` and the deflate-side entry points gz calls.
* G8 (`FrozenInflateFastPost`, real for G7): on BAD it gives `msg = .ptr mb 0` global ro but not
  `(m.blocks mb).isNone`; G7 through the `LEN` fast path needs that freshness added to
  `FrozenInflateFastPost` (`inflate_fast` also only assigns string literals).
* Checked adequate: `bits ≤ 39` (max after a pull is 31 + 8), mode-16197..16204 clauses
  (`ncode`/`have`/`lens` bounds, table validity, `length`/`offset`/`extra`/`back` bounds),
  `sane = 1` (window-too-far check always taken), window clause (`whave < wsize → wnext = whave`,
  initialized `[0, whave)`), `wbits ≥ 8` for `updatewindow` (only called after output, i.e. in
  modes 16181..16208, or with an existing window), `next_out ≠ NULL → availOut = 0 → wsize = 0 ∨ Readable next_out 0`.

## Status (slice 1) and next slice
Compiled, 0 sorry: this file (context `IfCtx`, `IfRegs`/`mkIfRegs`, `IfFields`/`ifFieldTable`/
`IfStateAt` with generic `IfStateAt.of_mut`, `IfBase`, `IfInBuf`/`IfOutBuf`, `IfFrame`
(+ `step_memMutRange`, `step_roExt`), `IfCore` (+ `with_regs`, `step_st_mut`, `step_sb_mut`,
`step_roExt`, `regs_unique` in Macros), `IfGhost`, `IfMsgOk`, `ifMeas`, `IfLoopInv`, `IfLeavePost`,
measure lemmas, gap-corrected `InflatePreL` / `FrozenInflatePostL`);
`InflateMainMacros` (`vc_initbits`, `vc_bytebits`, `vc_dropbits_expr`, `vc_pullbyte`,
`vc_needbits`, `vc_set_mode`, `vc_bad_msg` (exports literal freshness), `vc_strm_set`
(+ `_u32`, `_ptr`), `vc_st_set`, `vc_restore`, `vc_reg_load_field`, `vc_load`, `vc_ret_goto`);
`InflateMainLeave` (AST bridges, `ifLeaveAnn`, open obligation `IfLeaveObligation`).
Next: (1) prove `IfLeaveObligation` (plan in `InflateMainLeave`); (2) `BITS(n)` VC
(`vc_bits_expr` port), DONE/BAD cases via `vc_ret_goto` (+ re-establish `InflateStateInv` /
`IfRetOk` at the goto); (3) TYPE/TYPEDO (copy of Ib TYPE);
(4) header modes; (5) the bridge `ModeW` proofs → `CallSpec` for the `inflate` field.
-/

namespace Zlib.Proof.InflateMain

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (CodeVal CodeCellAt u8ConstPtrTy strmParamTy infStatePtrTy
  readVal_eq_of_memMutRange_disjoint_ib)

set_option maxRecDepth 200000

/-! ## 1. Mode constants -/

abbrev M_HEAD     : Nat := 16180
abbrev M_DICT     : Nat := 16190
abbrev M_TYPE     : Nat := 16191
abbrev M_TYPEDO   : Nat := 16192
abbrev M_STORED   : Nat := 16193
abbrev M_COPY_    : Nat := 16194
abbrev M_COPY     : Nat := 16195
abbrev M_LEN_     : Nat := 16199
abbrev M_LEN      : Nat := 16200
abbrev M_MATCH    : Nat := 16204
abbrev M_LIT      : Nat := 16205
abbrev M_CHECK    : Nat := 16206
abbrev M_LENGTH   : Nat := 16207
abbrev M_DONE     : Nat := 16208
abbrev M_BAD      : Nat := 16209
abbrev M_MEM      : Nat := 16210

/-! ## 2. Gap-corrected entry predicate (G1) -/

/-- G1: `mode = HEAD → last = 0` (true for every reachable state, absent from `InflateStateInv`). -/
abbrev HeadLastZero (tags : TypeEnv) (m : Mem) (stBid : BlockId) : Prop :=
  Zlib.Proof.HeadLastZero tags m stBid

/-- `InflatePre` strengthened with the missing `HeadLastZero` fact (gap G1). -/
def InflatePreL (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  InflatePre prog gEnv m0 os0 m os args ∧
  ∀ sb soff iw, args.head? = some (.ptr sb soff) →
    InflateStateInv prog.tags gEnv m (.ptr sb soff) iw → HeadLastZero prog.tags m iw.stBid

/-- G7 (requested by the gz side for `GzStrmMsgSafe`): after the call, `strm->msg` is either the
old value or points at a block that did not exist before the call (every `strm->msg = "..."` in
`inflate()` stores a freshly allocated string literal). -/
abbrev InflateMsgFresh (prog : Prog) (m : Mem) (args : List Val) (m' : Mem) : Prop :=
  Zlib.Proof.InflateMsgFresh prog m args m'

/-- `FrozenInflatePost` strengthened with the msg-freshness clause (gap G7). -/
def FrozenInflatePostL (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenInflatePost prog gEnv m0 os0 m os args ret m' os' ∧ InflateMsgFresh prog m args m'

/-! ## 2b. G5: the optional `gz_header` (`state->head`) -/

/-- Blocks reachable from a `gz_header` that `inflate` may write: the header cell itself and the
non-null `extra` / `name` / `comment` buffers (read in memory `m`). -/
abbrev IfHeadBlk (tags : TypeEnv) (m : Mem) (head : Val) (b : BlockId) : Prop :=
  Zlib.Proof.IfHeadBlk tags m head b

/-- The public contract's facts about `head` (`inflate_contract`): null, or
`inflate_header_ready(h)`, `header_disjoint(h, strm)`, `header_disjoint(h, next_in)` when
`avail_in > 0`, `header_disjoint(h, next_out)` when `avail_out > 0`, and the EXTRA-mode clause
`(mode == 16185 && (flags & 0x0400)) ==> length <= extra_len <= 65535`. -/
abbrev IfHeadContract (tags : TypeEnv) (iw : InflateWitness) (strmPtr nextIn nextOut : Val)
    (availIn availOut : Nat) (m : Mem) (head : Val) : Prop :=
  Zlib.Proof.IfHeadContract tags iw strmPtr nextIn nextOut availIn availOut m head

/-- G5-corrected entry predicate: `InflatePre` without `head = NULL`, with the contract's
`IfHeadContract` instead, plus G1 (`HeadLastZero`). -/
abbrev InflatePreG (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  Zlib.Proof.InflatePre prog gEnv m0 os0 m os args

/-! ## 3. Context -/

/-- Static context of one `inflate(strm, flush)` call with `strm = .ptr sb soff`, after the
declaration prefix (`hereBid`, `lastBid`, `hbufBid` are the fresh stack cells). `mIn`/`osIn` are
the call-entry memory/OS state that `InflatePre` / `FrozenInflatePost` talk about. -/
structure IfCtx where
  prog : Prog
  gEnv : Env
  m0 : Mem
  os0 : OSState
  h : InitLibzAllProps prog gEnv m0 os0
  userExt : ExtHandler
  mIn : Mem
  osIn : OSState
  sb : BlockId
  soff : Int64
  iw : InflateWitness
  flush : BitVec 32
  nextIn0 : Val
  nextOut0 : Val
  availIn0 : Nat
  availOut0 : Nat
  mode0 : Nat
  bits0 : Nat
  hlib0 : LibGlobalsOk prog gEnv m0 os0 mIn osIn
  htc0 : TypedCell prog.tags mIn (.ptr sb soff) (.structTy "z_stream_s")
  hinv0 : InflateStateInv prog.tags gEnv mIn (.ptr sb soff) iw
  hsb_not_own : sb ∉ iw.ownedList
  hfresh : HeapBlocksFreshFromLib m0 os0 iw.ownedList
  hsb_m0 : (m0.blocks sb).isNone = true
  hsb_err : sb ≠ os0.errnoBlk
  hnin : readField? prog.tags mIn (.ptr sb soff) "z_stream_s" "next_in" = some nextIn0
  hain : readNatField? prog.tags mIn (.ptr sb soff) "z_stream_s" "avail_in" = some availIn0
  hnout : readField? prog.tags mIn (.ptr sb soff) "z_stream_s" "next_out" = some nextOut0
  haout : readNatField? prog.tags mIn (.ptr sb soff) "z_stream_s" "avail_out" = some availOut0
  hin_buf : availIn0 = 0 ∨ (Readable mIn nextIn0 availIn0 ∧
    DisjointFrom nextIn0 (fun b => b ∈ iw.ownedList ∨ b = sb))
  hout_buf : availOut0 = 0 ∨ (Writable mIn nextOut0 availOut0 ∧
    DisjointFrom nextOut0 (fun b => b ∈ iw.ownedList ∨ b = sb))
  hio_disj : availIn0 = 0 ∨ availOut0 = 0 ∨ PtrBlock nextIn0 ≠ PtrBlock nextOut0
  hout0 : availOut0 = 0 → ∀ ws,
    readNatField? prog.tags mIn (.ptr iw.stBid 0) "inflate_state" "wsize" = some ws →
    ws = 0 ∨ Readable mIn nextOut0 0
  /-- G5: `state->head` at entry (may be non-null) with the contract's facts. -/
  head0 : Val
  hhead0 : readField? prog.tags mIn (.ptr iw.stBid 0) "inflate_state" "head" = some head0
  hheadC : IfHeadContract prog.tags iw (.ptr sb soff) nextIn0 nextOut0 availIn0 availOut0 mIn head0
  /-- Derived (from `hheadC`) block facts of the header blocks. -/
  hheadBlks : ∀ b, IfHeadBlk prog.tags mIn head0 b →
    (∃ blk, mIn.blocks b = some blk ∧ blk.perm = .rw) ∧ b ≠ sb ∧ b ∉ iw.ownedList ∧
    (0 < availOut0 → PtrBlock nextOut0 ≠ some b) ∧ (0 < availIn0 → PtrBlock nextIn0 ≠ some b)
  hmode0 : readNatField? prog.tags mIn (.ptr iw.stBid 0) "inflate_state" "mode" = some mode0
  hbits0 : readNatField? prog.tags mIn (.ptr iw.stBid 0) "inflate_state" "bits" = some bits0
  /-- Gap G1 (see `InflatePreL`). -/
  hheadLast : HeadLastZero prog.tags mIn iw.stBid
  /-- `static const unsigned short order[19]`. -/
  b_ord : BlockId
  hord_lu : prog.fnStatics "inflate" = [("order", b_ord, .array (.const_ (.int .u16)) (some 19))]
  /-- Callee specifications (internal `inflate.c` helpers, `inftrees.c`, `inffast.c`). -/
  inflateStateCheck : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
    inflateTU_fn_inflateStateCheck
    (InflateStateCheckPre prog gEnv m0 os0) (InflateStateCheckPost prog gEnv m0 os0)
  updatewindow : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
    inflateTU_fn_updatewindow
    (UpdatewindowPre prog gEnv m0 os0) (FrozenUpdatewindowPost prog gEnv m0 os0)
  inflateFixed : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
    Zlib.Inftrees.inftreesTU_fn_inflate_fixed
    (InflateFixedPre prog gEnv m0 os0) (FrozenInflateFixedPost prog gEnv m0 os0)
  inflateTable : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
    Zlib.Inftrees.inftreesTU_fn_inflate_table
    (InflateTablePre prog gEnv m0 os0) (FrozenInflateTablePost prog gEnv m0 os0)
  inflateFast : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
    Zlib.Inffast.inffastTU_fn_inflate_fast
    (InflateFastPre prog gEnv m0 os0) (FrozenInflateFastPost prog gEnv m0 os0)
  hereBid : BlockId
  lastBid : BlockId
  hbufBid : BlockId
  hstk_abs : mIn.blocks hereBid = none ∧ mIn.blocks lastBid = none ∧ mIn.blocks hbufBid = none
  hstk_nd : hereBid ≠ lastBid ∧ hereBid ≠ hbufBid ∧ lastBid ≠ hbufBid
  /-- G25: the prologue's `strm->next_out == Z_NULL` test has passed. -/
  hnout_nn : nextOut0 ≠ .null
  /-- G23: the stream accumulators are readable at entry (`InflatePre`). -/
  htin : ∃ ti, readNatField? prog.tags mIn (.ptr sb soff) "z_stream_s" "total_in" = some ti
  htout : ∃ to_, readNatField? prog.tags mIn (.ptr sb soff) "z_stream_s" "total_out" = some to_
  /-- G24: `state->wsize` at entry. -/
  wsize0 : Nat
  hwsize0 : readNatField? prog.tags mIn (.ptr iw.stBid 0) "inflate_state" "wsize" = some wsize0
  /-- Pointer shapes of `next_in` / `next_out` at entry (header agent's G31; from the
  precondition's pointer-typed fields and the prologue's `Z_NULL` tests). -/
  hnin_shape : nextIn0 = .null ∨ ∃ b o, nextIn0 = .ptr b o
  hnin_nn : 0 < availIn0 → nextIn0 ≠ .null
  hnout_shape : ∃ b o, nextOut0 = .ptr b o

namespace IfCtx

def strm (ctx : IfCtx) : Val := .ptr ctx.sb ctx.soff

def st (ctx : IfCtx) : Val := .ptr ctx.iw.stBid 0

def baseEnv (ctx : IfCtx) : Env :=
  [("order", ctx.b_ord, .array (.const_ (.int .u16)) (some 19))] ++ ctx.gEnv

def stkBlks (ctx : IfCtx) : List BlockId := [ctx.hbufBid, ctx.lastBid, ctx.hereBid]

def stkEnv (ctx : IfCtx) : List (String × BlockId × CTy) :=
  [("hbuf", ctx.hbufBid, .array (.int .u8) (some 4)),
   ("last", ctx.lastBid, codeCTy),
   ("here", ctx.hereBid, codeCTy)]

/-- Output block (meaningful when `availOut0 > 0`). -/
def outBlk? (ctx : IfCtx) : Option BlockId := PtrBlock ctx.nextOut0

/-- Blocks this call may write: the stream cell, owned blocks, the output block (when
`availOut0 > 0`), and the stack cells. -/
def MayWrite (ctx : IfCtx) (b : BlockId) : Prop :=
  b = ctx.sb ∨ b ∈ ctx.iw.ownedList ∨ (0 < ctx.availOut0 ∧ ctx.outBlk? = some b) ∨
  b ∈ ctx.stkBlks ∨ IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 b

end IfCtx

/-! ## 4. Flat registers, stack cells, and `inflate_state` fields -/

/-- Register values of `inflate` (`flush`, `strm`, `state` are fixed by the context). -/
structure IfRegs where
  ret   : Val
  len   : Val
  from_ : Val
  copy  : Val
  out   : Nat
  in_   : Nat
  bits  : Nat
  hold  : Nat
  left  : Nat
  have_ : Nat
  put   : Val
  next  : Val

def mkIfRegs (ctx : IfCtx) (rv : IfRegs) : RegEnv :=
  [ ("ret", rv.ret, .int .i32),
    ("len", rv.len, .int .u32),
    ("from", rv.from_, .ptr (.int .u8)),
    ("copy", rv.copy, .int .u32),
    ("out", .int .u32 (BitVec.ofNat 32 rv.out), .int .u32),
    ("in", .int .u32 (BitVec.ofNat 32 rv.in_), .int .u32),
    ("bits", .int .u32 (BitVec.ofNat 32 rv.bits), .int .u32),
    ("hold", .int .u64 (BitVec.ofNat 64 rv.hold), .int .u64),
    ("left", .int .u32 (BitVec.ofNat 32 rv.left), .int .u32),
    ("have", .int .u32 (BitVec.ofNat 32 rv.have_), .int .u32),
    ("put", rv.put, .ptr (.int .u8)),
    ("next", rv.next, u8ConstPtrTy),
    ("state", .ptr ctx.iw.stBid 0, infStatePtrTy),
    ("flush", .int .i32 ctx.flush, .int .i32),
    ("strm", ctx.strm, strmParamTy) ]

@[simp] theorem mkIfRegs_length (ctx : IfCtx) (rv : IfRegs) :
    (mkIfRegs ctx rv).length = 15 := rfl

@[simp] theorem ifStkEnv_length (ctx : IfCtx) : ctx.stkEnv.length = 3 := rfl

/-- Stack-cell contents: `here` / `last` (`code`), `hbuf[4]`. -/
structure IfStkVals where
  here : Option CodeVal
  last : Option CodeVal

def IfStkAt (ctx : IfCtx) (m : Mem) (sv : IfStkVals) : Prop :=
  (∃ hblk, m.blocks ctx.hbufBid = some hblk ∧ hblk.size = 4 ∧
    hblk.perm = .rw ∧ hblk.kind = .stack) ∧
  CodeCellAt ctx.prog.tags m ctx.hereBid sv.here ∧
  CodeCellAt ctx.prog.tags m ctx.lastBid sv.last

/-- Every scalar `inflate_state` field (`lens`, `work`, `codes` arrays excluded). -/
structure IfFields where
  strm     : Val
  mode     : BitVec 32
  last     : BitVec 32
  wrap     : BitVec 32
  reqwrap  : BitVec 32
  havedict : BitVec 32
  flags    : BitVec 32
  dmax     : BitVec 32
  check    : BitVec 64
  total    : BitVec 64
  head     : Val
  reqbits  : BitVec 32
  wbits    : BitVec 32
  wsize    : BitVec 32
  whave    : BitVec 32
  wnext    : BitVec 32
  window   : Val
  shold    : BitVec 64
  sbits    : BitVec 32
  length   : BitVec 32
  offset   : BitVec 32
  extra    : BitVec 32
  lencode  : Val
  distcode : Val
  lenbits  : BitVec 32
  distbits : BitVec 32
  ncode    : BitVec 32
  nlen     : BitVec 32
  ndist    : BitVec 32
  shave    : BitVec 32
  snext    : Val
  sane     : BitVec 32
  back     : BitVec 32
  was      : BitVec 32

/-- Field table: `(offset, size, read type, value)` for every scalar field (layout from
`inflateStateSchema`). -/
def ifFieldTable : List (Nat × Nat × CTy × (IfFields → Val)) :=
  [ (0,    8, strmParamTy,                         fun sf => sf.strm),
    (8,    4, .int .u32,                           fun sf => .int .u32 sf.mode),
    (12,   4, .int .i32,                           fun sf => .int .i32 sf.last),
    (16,   4, .int .i32,                           fun sf => .int .i32 sf.wrap),
    (20,   4, .int .i32,                           fun sf => .int .i32 sf.reqwrap),
    (24,   4, .int .i32,                           fun sf => .int .i32 sf.havedict),
    (28,   4, .int .i32,                           fun sf => .int .i32 sf.flags),
    (32,   4, .int .u32,                           fun sf => .int .u32 sf.dmax),
    (40,   8, .int .u64,                           fun sf => .int .u64 sf.check),
    (48,   8, .int .u64,                           fun sf => .int .u64 sf.total),
    (56,   8, .ptr (.typedef "gz_header" (.structTy "gz_header_s")), fun sf => sf.head),
    (64,   4, .int .u32,                           fun sf => .int .u32 sf.reqbits),
    (68,   4, .int .u32,                           fun sf => .int .u32 sf.wbits),
    (72,   4, .int .u32,                           fun sf => .int .u32 sf.wsize),
    (76,   4, .int .u32,                           fun sf => .int .u32 sf.whave),
    (80,   4, .int .u32,                           fun sf => .int .u32 sf.wnext),
    (88,   8, .ptr (.int .u8),                     fun sf => sf.window),
    (96,   8, .int .u64,                           fun sf => .int .u64 sf.shold),
    (104,  4, .int .u32,                           fun sf => .int .u32 sf.sbits),
    (108,  4, .int .u32,                           fun sf => .int .u32 sf.length),
    (112,  4, .int .u32,                           fun sf => .int .u32 sf.offset),
    (116,  4, .int .u32,                           fun sf => .int .u32 sf.extra),
    (120,  8, .ptr codeConstTy,                    fun sf => sf.lencode),
    (128,  8, .ptr codeConstTy,                    fun sf => sf.distcode),
    (136,  4, .int .u32,                           fun sf => .int .u32 sf.lenbits),
    (140,  4, .int .u32,                           fun sf => .int .u32 sf.distbits),
    (144,  4, .int .u32,                           fun sf => .int .u32 sf.ncode),
    (148,  4, .int .u32,                           fun sf => .int .u32 sf.nlen),
    (152,  4, .int .u32,                           fun sf => .int .u32 sf.ndist),
    (156,  4, .int .u32,                           fun sf => .int .u32 sf.shave),
    (160,  8, .ptr codeCTy,                        fun sf => sf.snext),
    (8312, 4, .int .i32,                           fun sf => .int .i32 sf.sane),
    (8316, 4, .int .i32,                           fun sf => .int .i32 sf.back),
    (8320, 4, .int .u32,                           fun sf => .int .u32 sf.was) ]

/-- All scalar fields of `state` read back the flat values `sf`. -/
def IfStateAt (ctx : IfCtx) (m : Mem) (sf : IfFields) : Prop :=
  ∀ e ∈ ifFieldTable,
    Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat e.1) e.2.2.1 = some (e.2.2.2 sf)

/-- The state block's metadata (heap, rw, ≥ 8328 bytes, 8-aligned base). -/
def StBlockMeta (m : Mem) (stBid : BlockId) : Prop :=
  ∃ stblk, m.blocks stBid = some stblk ∧ stblk.kind = .heap ∧ stblk.perm = .rw ∧
    8328 ≤ stblk.size ∧ 8 ≤ stblk.align ∧ stblk.baseAddr.toNat % 8 = 0

/-- Static structure that the loop never changes (writes only touch scalar fields, `lens`,
`work`, `codes`, the output buffer, and `strm->msg/adler/total_out`). -/
structure IfBase (ctx : IfCtx) (m : Mem) : Prop where
  st_meta : StBlockMeta m ctx.iw.stBid
  win_ne  : ∀ wb, ctx.iw.win? = some wb → wb ≠ ctx.iw.stBid
  s_state : readField? ctx.prog.tags m ctx.strm "z_stream_s" "state" = some (.ptr ctx.iw.stBid 0)
  s_zalloc : readField? ctx.prog.tags m ctx.strm "z_stream_s" "zalloc" = some (.fnPtr "zcalloc")
  s_zfree : readField? ctx.prog.tags m ctx.strm "z_stream_s" "zfree" = some (.fnPtr "zcfree")
  s_opaque : ∃ op, readField? ctx.prog.tags m ctx.strm "z_stream_s" "opaque" = some op ∧
    (op = .null ∨ ∃ ob ooff, op = .ptr ob ooff)
  /-- Window block (exists at entry, unchanged during the loop). -/
  win_blk : ∀ wb, ctx.iw.win? = some wb →
    (ctx.mIn.blocks wb).isSome = true ∧ m.blocks wb = ctx.mIn.blocks wb

/-- Input buffer: `next = next_in₀ + (in₀ - have)`, `have` bytes readable. -/
def IfInBuf (ctx : IfCtx) (m : Mem) (have_ : Nat) (next : Val) : Prop :=
  have_ ≤ ctx.availIn0 ∧
  (have_ = 0 ∨ Readable m next have_) ∧
  ((have_ = ctx.availIn0 ∧ next = ctx.nextIn0) ∨
   ∃ ib io, ctx.nextIn0 = .ptr ib io ∧ 0 ≤ io.toInt ∧ io.toInt + ctx.availIn0 < 2 ^ 63 ∧
     next = .ptr ib (Int64.ofInt (io.toInt + ((ctx.availIn0 - have_ : Nat) : Int))))

/-- Output buffer: `put = next_out₀ + (out₀ - left)`; whole buffer writable; the prefix written
by this call is readable (needed by `MATCH`'s `put - offset`, `inflate_fast`'s `beg`,
`updatewindow`, and `UPDATE_CHECK`). -/
def IfOutBuf (ctx : IfCtx) (m : Mem) (left : Nat) (put : Val) : Prop :=
  left ≤ ctx.availOut0 ∧
  ((left = ctx.availOut0 ∧ put = ctx.nextOut0) ∨
   ∃ ob oo, ctx.nextOut0 = .ptr ob oo ∧
     put = .ptr ob (Int64.ofInt (oo.toInt + ((ctx.availOut0 - left : Nat) : Int)))) ∧
  (ctx.availOut0 = 0 ∨ Writable m ctx.nextOut0 ctx.availOut0) ∧
  (ctx.availOut0 - left = 0 ∨ Readable m ctx.nextOut0 (ctx.availOut0 - left))

/-- Frame relative to the call entry `ctx.mIn`. -/
structure IfFrame (ctx : IfCtx) (m : Mem) (os : OSState) : Prop where
  libOk : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os
  next_le : ctx.mIn.nextBlock ≤ m.nextBlock
  os_eq : os = ctx.osIn
  pres_other : ∀ b, (ctx.mIn.blocks b).isSome = true → ¬ ctx.MayWrite b →
    m.blocks b = ctx.mIn.blocks b
  sb_range : PreservesOutsideRange ctx.mIn m ctx.sb ctx.soff 112
  st_meta : PreservesBlockMeta ctx.mIn m ctx.iw.stBid
  out_range : ∀ ob oo, 0 < ctx.availOut0 → ctx.nextOut0 = .ptr ob oo →
    PreservesOutsideRange ctx.mIn m ob oo ctx.availOut0
  new_ok : ∀ b blk, ctx.mIn.blocks b = none → m.blocks b = some blk →
    b ∈ ctx.stkBlks ∨ (blk.kind = .global ∧ blk.perm = .ro)
  stk_kind : ∀ b ∈ ctx.stkBlks, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack
  /-- G28: the caller's `gz_header` blocks (cell, `extra` / `name` / `comment` buffers, as read at
  entry) keep their metadata (only byte writes reach them). -/
  head_meta : ∀ b, IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 b → PreservesBlockMeta ctx.mIn m b
  /-- Blocks new since entry were allocated at or above `mIn.nextBlock` (needed by the post's
  `LocalEffect`). -/
  new_ge : ∀ b, ctx.mIn.blocks b = none → (m.blocks b).isSome = true → ctx.mIn.nextBlock ≤ b
  /-- A concrete errno word at entry stays concrete (every write reaching the errno block, as an
  output or `gz_header` buffer, stores concrete bytes). -/
  errno_rd : ErrnoReadable ctx.mIn os → ErrnoReadable m os

/-- Flat core invariant at every program point of the main loop. -/
structure IfCore (ctx : IfCtx) (rv : IfRegs) (sf : IfFields) (sv : IfStkVals) (s : SymState) :
    Prop where
  regs_eq  : s.regs = mkIfRegs ctx rv
  stack_eq : s.stack = ctx.stkEnv
  frame    : IfFrame ctx s.mem s.os
  sb_tc    : TypedCell ctx.prog.tags s.mem ctx.strm (.structTy "z_stream_s")
  base     : IfBase ctx s.mem
  ret_ty   : ValScalarTyped (.int .i32) rv.ret ∨ rv.ret = .undef
  len_ty   : ValScalarTyped (.int .u32) rv.len ∨ rv.len = .undef
  from_ty  : ValScalarTyped (.ptr (.int .u8)) rv.from_ ∨ rv.from_ = .undef
  copy_ty  : ValScalarTyped (.int .u32) rv.copy ∨ rv.copy = .undef
  bits_le  : rv.bits ≤ 39
  hold_lt  : rv.hold < 2 ^ 64
  in_eq    : rv.in_ = ctx.availIn0
  left_le  : rv.left ≤ rv.out
  out_le   : rv.out ≤ ctx.availOut0
  out_lt   : ctx.availOut0 < 2 ^ 32
  in_lt    : ctx.availIn0 < 2 ^ 32
  state_at : IfStateAt ctx s.mem sf
  stk_at   : IfStkAt ctx s.mem sv
  in_buf   : IfInBuf ctx s.mem rv.have_ rv.next
  out_buf  : IfOutBuf ctx s.mem rv.left rv.put

/-! ## 5. Ghost facts, measure, loop invariant, leave post -/

/-- Call-local facts that the epilogue needs for `FrozenInflatePost`'s return-code clauses.
* `noInput`: while no byte has been consumed from a HEAD/`bits = 0` start, we are still at HEAD
  or at TYPEDO with `last = 0` (needs gap G1 at entry).
* `outReset`: `out` is only lowered by CHECK (`out = left`), after which only CHECK/LENGTH/DONE/BAD
  are reachable. -/
structure IfGhost (ctx : IfCtx) (rv : IfRegs) (sf : IfFields) : Prop where
  noInput : ctx.mode0 = M_HEAD → ctx.bits0 = 0 → rv.have_ = ctx.availIn0 →
    rv.bits = 0 ∧ sf.last = 0 ∧ (sf.mode.toNat = M_HEAD ∨ sf.mode.toNat = M_TYPEDO)
  outReset : rv.out < ctx.availOut0 →
    sf.mode.toNat = M_CHECK ∨ sf.mode.toNat = M_LENGTH ∨ sf.mode.toNat = M_DONE ∨
      sf.mode.toNat = M_BAD

/-- `terminal` modes leave (DONE/BAD) or return (MEM/SYNC/default) on the next iteration. -/
def ifTerminal (mode : Nat) : Bool := decide (M_DONE ≤ mode) || decide (mode < M_HEAD)

/-- Rank of input-free transitions (see module doc). -/
def ifRank (mode : Nat) : Nat :=
  if mode = M_CHECK ∨ mode = M_LENGTH then 0
  else if mode = M_TYPE ∨ mode = M_TYPEDO then 1
  else if mode = M_COPY_ ∨ mode = M_COPY then 2
  else 3

/-- Progress quantity `left * 2^36 + (8 * have + bits)`. -/
def ifProg (left have_ bits : Nat) : Nat := left * 68719476736 + (8 * have_ + bits)

def ifMeasOf (mode left have_ bits : Nat) : Nat :=
  if ifTerminal mode then 0 else 1 + 4 * ifProg left have_ bits + ifRank mode

private def regU32 (s : SymState) (x : String) : Nat :=
  match s.regs.lookup x with
  | some (.int .u32 bv, _) => bv.toNat
  | _ => 0

/-- Outer loop measure (mode read from memory, `left`/`have`/`bits` from registers). -/
noncomputable def ifMeas (ctx : IfCtx) (s : SymState) : Nat :=
  ifMeasOf ((readNatField? ctx.prog.tags s.mem ctx.st "inflate_state" "mode").getD 0)
    (regU32 s "left") (regU32 s "have") (regU32 s "bits")

/-- Loop-carried form of G7: `strm->msg` is the entry value or a block fresh since call entry
(read-only global, i.e. a string literal). -/
def IfMsgOk (ctx : IfCtx) (m : Mem) : Prop :=
  ∀ msg0, readField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" "msg" = some msg0 →
    ∃ msg', readField? ctx.prog.tags m ctx.strm "z_stream_s" "msg" = some msg' ∧
      (msg' = msg0 ∨ ∃ b blk, msg' = .ptr b 0 ∧ ctx.mIn.blocks b = none ∧
        m.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro)

/-- Loop invariant of `for (;;) switch (state->mode)` (`strict`-independent: both modes use
the same measure since termination of `inflate` is unconditional). -/
def IfLoopInv (ctx : IfCtx) (n : Nat) (s : SymState) : Prop :=
  ∃ rv sf sv,
    IfCore ctx rv sf sv s ∧
    InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw ∧
    IfGhost ctx rv sf ∧ IfMsgOk ctx s.mem ∧
    n = ifMeas ctx s

/-- `ret` facts at `goto inf_leave` that drive the `Z_BUF_ERROR` adjustment. -/
def IfRetOk (ctx : IfCtx) (rv : IfRegs) : Prop :=
  ∃ r : BitVec 32, rv.ret = .int .i32 r ∧
    (r.toInt = 0 → rv.have_ = 0 ∨ (rv.left = 0 ∧ rv.out = ctx.availOut0) ∨
      ctx.flush.toInt = 5 ∨ ctx.flush.toInt = 6) ∧
    (r.toInt = 0 ∨ r.toInt = 1 ∨ r.toInt = -3)

/-- Post of `goto inf_leave` (consumed by the epilogue proof in `InflateMainLeave`). -/
def IfLeavePost (ctx : IfCtx) (s : SymState) : Prop :=
  ∃ rv sf sv,
    IfCore ctx rv sf sv s ∧
    InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw ∧
    IfGhost ctx rv sf ∧ IfMsgOk ctx s.mem ∧ IfRetOk ctx rv ∧
    (∀ r : BitVec 32, rv.ret = .int .i32 r → r.toInt = 1 → ctx.mode0 = M_HEAD →
      ctx.bits0 = 0 → rv.have_ < ctx.availIn0)

/-! ## 6. Basic lemmas -/

/-- After `strm->msg = "..."` (`vc_bad_msg` exports exactly these facts) `IfMsgOk` holds. -/
theorem IfMsgOk.of_fresh {ctx : IfCtx} {m : Mem} {bid : BlockId}
    (hrd : readField? ctx.prog.tags m ctx.strm "z_stream_s" "msg" = some (.ptr bid 0))
    (hin : ctx.mIn.blocks bid = none)
    (hblk : ∃ blk, m.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) :
    IfMsgOk ctx m := by
  intro _ _
  obtain ⟨blk, hb, hk, hp⟩ := hblk
  exact ⟨_, hrd, Or.inr ⟨bid, blk, rfl, hin, hb, hk, hp⟩⟩

theorem ifProg_pull (left have_ bits : Nat) :
    ifProg left (have_ + 1) bits = ifProg left have_ (bits + 8) := by
  unfold ifProg; omega

theorem ifProg_lt_left {l1 l2 h1 h2 b1 b2 : Nat} (hl : l1 < l2)
    (hh1 : h1 < 2 ^ 32) (hb1 : b1 ≤ 39) :
    ifProg l1 h1 b1 < ifProg l2 h2 b2 := by
  have h1' : h1 < 4294967296 := by simpa using hh1
  unfold ifProg
  omega

theorem ifRank_le (mode : Nat) : ifRank mode ≤ 3 := by
  unfold ifRank
  repeat' split
  all_goals omega

/-- A non-terminal step that strictly lowers `ifProg` lowers the measure, whatever the ranks. -/
theorem ifMeasOf_lt_of_prog {mo mo' l h b l' h' b' : Nat}
    (hnt : ifTerminal mo = false) (hp : ifProg l' h' b' < ifProg l h b) :
    ifMeasOf mo' l' h' b' < ifMeasOf mo l h b := by
  have r1 := ifRank_le mo'
  simp only [ifMeasOf, hnt, Bool.false_eq_true, ↓reduceIte]
  split <;> omega

/-- An input-free step into a lower-ranked, non-terminal mode lowers the measure. -/
theorem ifMeasOf_lt_of_rank {mo mo' l h b l' h' b' : Nat}
    (hnt : ifTerminal mo = false) (hp : ifProg l' h' b' ≤ ifProg l h b)
    (hr : ifRank mo' < ifRank mo) :
    ifMeasOf mo' l' h' b' < ifMeasOf mo l h b := by
  simp only [ifMeasOf, hnt, Bool.false_eq_true, ↓reduceIte]
  split <;> omega

/-- Any step from a non-terminal mode into a terminal mode lowers the measure. -/
theorem ifMeasOf_lt_of_terminal {mo mo' l h b l' h' b' : Nat}
    (hnt : ifTerminal mo = false) (ht : ifTerminal mo' = true) :
    ifMeasOf mo' l' h' b' < ifMeasOf mo l h b := by
  simp only [ifMeasOf, hnt, ht, Bool.false_eq_true, ↓reduceIte]
  omega

theorem IfCore.with_regs {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} (hc : IfCore ctx rv sf sv s) (rv' : IfRegs)
    (hret : ValScalarTyped (.int .i32) rv'.ret ∨ rv'.ret = .undef)
    (hlen : ValScalarTyped (.int .u32) rv'.len ∨ rv'.len = .undef)
    (hfrom : ValScalarTyped (.ptr (.int .u8)) rv'.from_ ∨ rv'.from_ = .undef)
    (hcopy : ValScalarTyped (.int .u32) rv'.copy ∨ rv'.copy = .undef)
    (hbits : rv'.bits ≤ 39) (hhold : rv'.hold < 2 ^ 64) (hin : rv'.in_ = ctx.availIn0)
    (hleft : rv'.left ≤ rv'.out) (hout : rv'.out ≤ ctx.availOut0)
    (hib : IfInBuf ctx s.mem rv'.have_ rv'.next)
    (hob : IfOutBuf ctx s.mem rv'.left rv'.put) :
    IfCore ctx rv' sf sv { s with regs := mkIfRegs ctx rv' } :=
  ⟨rfl, hc.stack_eq, hc.frame, hc.sb_tc, hc.base, hret, hlen, hfrom, hcopy, hbits, hhold, hin,
   hleft, hout, hc.out_lt, hc.in_lt, hc.state_at, hc.stk_at, hib, hob⟩

/-- `PULLBYTE` / `next++` step of the input buffer. -/
theorem IfInBuf.advance1 {ctx : IfCtx} {m : Mem} {h : Nat} {nx : Val}
    (hib : IfInBuf ctx m h nx) (hpos : 0 < h) :
    ∃ ib io, nx = .ptr ib io ∧ BufSlice m ib io h ∧
      IfInBuf ctx m (h - 1) (.ptr ib (Int64.ofInt (io.toInt + 1))) := by
  obtain ⟨hle, hrd, hrel⟩ := hib
  rcases hrd with h0 | ⟨ib, io, blk, rfl, hblk, hin, hcon⟩
  · omega
  have hbs : BufSlice m ib io h := ⟨blk, hblk, hin, hcon⟩
  have hsz := blk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  obtain ⟨hio0, hioh⟩ := inBounds_iff.mp hin
  refine ⟨ib, io, rfl, hbs, by omega, ?_, ?_⟩
  · by_cases hz : h - 1 = 0
    · exact Or.inl hz
    · right
      have hadv := (BufSlice.advance (cfg := zlibPointerConfig) (tags := ([] : TypeEnv))
        hbs (k := 1) hpos (el := .int .u8) rfl).2
      rcases hadv with ⟨blk', hb', hin', hcon'⟩
      exact ⟨ib, _, blk', rfl, hb', hin', hcon'⟩
  · rcases hrel with ⟨heq, hnx⟩ | ⟨ib', io', hn0, hio0', hioA, hnx⟩
    · right
      refine ⟨ib, io, hnx.symm, hio0, by omega, ?_⟩
      have h1 : ((ctx.availIn0 - (h - 1) : Nat) : Int) = 1 := by omega
      rw [h1]
    · right
      injection hnx with hb_eq hio_eq
      subst hb_eq
      refine ⟨ib, io', hn0, hio0', hioA, ?_⟩
      have hio_t : io.toInt = io'.toInt + ((ctx.availIn0 - h : Nat) : Int) := by
        rw [hio_eq]; exact int64_ofInt_toInt (by omega) (by omega)
      have h2 : io.toInt + 1 = io'.toInt + ((ctx.availIn0 - (h - 1) : Nat) : Int) := by
        rw [hio_t]; omega
      rw [h2]

theorem IfInBuf.have_lt {ctx : IfCtx} {m : Mem} {h : Nat} {nx : Val}
    (hib : IfInBuf ctx m h nx) (hlt : ctx.availIn0 < 2 ^ 32) : h < 2 ^ 32 :=
  Nat.lt_of_le_of_lt hib.1 hlt

theorem IfCore.have_lt {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} (hc : IfCore ctx rv sf sv s) : rv.have_ < 2 ^ 32 :=
  hc.in_buf.have_lt hc.in_lt

theorem IfCore.left_lt {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} (hc : IfCore ctx rv sf sv s) : rv.left < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.le_trans hc.left_le hc.out_le) hc.out_lt

/-- Register lookups of the measure. -/
theorem ifMeas_eq {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hc : IfCore ctx rv sf sv s)
    (hmode : readNatField? ctx.prog.tags s.mem ctx.st "inflate_state" "mode" = some sf.mode.toNat) :
    ifMeas ctx s = ifMeasOf sf.mode.toNat rv.left rv.have_ rv.bits := by
  unfold ifMeas regU32
  rw [hmode, Option.getD_some, hc.regs_eq]
  have hh : (BitVec.ofNat 32 rv.have_).toNat = rv.have_ := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc.have_lt]
  have hb : (BitVec.ofNat 32 rv.bits).toNat = rv.bits := by
    have := hc.bits_le
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hl : (BitVec.ofNat 32 rv.left).toNat = rv.left := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc.left_lt]
  have hlu_h : (mkIfRegs ctx rv).lookup "have" =
      some (.int .u32 (BitVec.ofNat 32 rv.have_), .int .u32) := rfl
  have hlu_b : (mkIfRegs ctx rv).lookup "bits" =
      some (.int .u32 (BitVec.ofNat 32 rv.bits), .int .u32) := rfl
  have hlu_l : (mkIfRegs ctx rv).lookup "left" =
      some (.int .u32 (BitVec.ofNat 32 rv.left), .int .u32) := rfl
  rw [hlu_h, hlu_b, hlu_l]
  dsimp only [IntKind.bits]
  rw [hh, hb, hl]

/-- `readField?` on the state block reduces to a fixed-offset `readVal`. -/
theorem readField?_state_eq {ctx : IfCtx} {m : Mem} {fld : String}
    {fd : FieldDesc} (hf : inflateStateSchema.field? fld = some fd := by zlib_schema_field_tac) :
    readField? ctx.prog.tags m ctx.st "inflate_state" fld =
      Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat fd.off) fd.ty := by
  have hok := inflateStateLayoutOK_of_init ctx.h
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (fd.off, fd.ty) := by
    rw [← hname]; exact hok.fieldLayoutSome fd hmem
  unfold readField? IfCtx.st
  simp only [hfl, bind, Option.bind]
  have h0 : Int64.ofInt ((0 : Int64).toInt + (fd.off : Int)) = Int64.ofNat fd.off := by
    have : (0 : Int64).toInt = 0 := rfl
    rw [this, Int.zero_add]; rfl
  rw [h0]

/-- `readField?` on the stream cell `.ptr sb soff` reduces to a `readVal` at `soff + off`. -/
theorem readField?_strm_eq {ctx : IfCtx} {m : Mem} {fld : String}
    {fd : FieldDesc} (hf : zStreamSchema.field? fld = some fd := by zlib_schema_field_tac) :
    readField? ctx.prog.tags m ctx.strm "z_stream_s" fld =
      Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + fd.off)) fd.ty := by
  have hok := zStreamLayoutOK_of_init ctx.h
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? ctx.prog.tags (.structTy "z_stream_s") fld = some (fd.off, fd.ty) := by
    rw [← hname]; exact hok.fieldLayoutSome fd hmem
  unfold readField? IfCtx.strm
  simp only [hfl, bind, Option.bind]

/-- Every table entry's size is its `sizeofTy`. -/
theorem ifFieldTable_size (tags : TypeEnv) :
    ∀ e ∈ ifFieldTable, sizeofTy tags e.2.2.1 = e.2.1 := by
  intro e he
  simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | exact sizeofTy_int _ _
  | exact sizeofTy_ptr _ _
  | (rw [← sizeofTy_unqual]; exact sizeofTy_ptr _ _)

/-- Generic transport of `IfStateAt` across a write of `[lo, hi)` in the state block: fields
disjoint from the range keep their value; overlapping fields must be re-supplied. -/
theorem IfStateAt.of_mut {ctx : IfCtx} {m m' : Mem} {sf sf' : IfFields} {lo hi : Nat}
    (h : IfStateAt ctx m sf) (hmeta : StBlockMeta m ctx.iw.stBid)
    (hmut : MemMutRange m m' ctx.iw.stBid lo hi)
    (hsame : ∀ e ∈ ifFieldTable, (e.1 + e.2.1 ≤ lo ∨ hi ≤ e.1) → e.2.2.2 sf' = e.2.2.2 sf)
    (hnew : ∀ e ∈ ifFieldTable, ¬ (e.1 + e.2.1 ≤ lo ∨ hi ≤ e.1) →
      Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat e.1) e.2.2.1 = some (e.2.2.2 sf')) :
    IfStateAt ctx m' sf' := by
  intro e he
  by_cases hd : e.1 + e.2.1 ≤ lo ∨ hi ≤ e.1
  · obtain ⟨stblk, hstb, _, _, hsz, _⟩ := hmeta
    have hsz_e := ifFieldTable_size ctx.prog.tags e he
    have hle : e.1 + e.2.1 ≤ 8328 := by
      simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hlim : 8328 < ptrDiffLimit := by rw [ptrDiffLimit_val]; decide
    have ho : (Int64.ofNat e.1).toInt = (e.1 : Int) := int64_ofNat_toInt (by omega)
    rw [hsame e he hd]
    rw [readVal_eq_of_memMutRange_disjoint_ib hmut hstb (by rw [ho]; omega)
      (by rw [ho, hsz_e]; omega) (by rw [ho, hsz_e]; omega)]
    exact h e he
  · exact hnew e he hd

/-! ## 7. Frame stepping -/

theorem PreservesBlockMeta.step_mut {mI m m' : Mem} {x b : BlockId} {lo hi : Nat}
    (h : PreservesBlockMeta mI m x) (hmut : MemMutRange m m' b lo hi) :
    PreservesBlockMeta mI m' x := by
  intro blk0 hb0
  obtain ⟨blk1, hb1, hs1, ha1, hp1, hk1, hba1⟩ := h blk0 hb0
  by_cases hxb : x = b
  · subst hxb
    obtain ⟨blk2, hb2, hmeta2, _⟩ := hmut.2.2 blk1 hb1
    exact ⟨blk2, hb2, hmeta2.1.trans hs1, hmeta2.2.1.trans ha1, hmeta2.2.2.1.trans hp1,
      hmeta2.2.2.2.1.trans hk1, hmeta2.2.2.2.2.trans hba1⟩
  · exact ⟨blk1, (hmut.2.1 x hxb).trans hb1, hs1, ha1, hp1, hk1, hba1⟩

theorem PreservesOutsideRange.step_mut {mI m m' : Mem} {bb b : BlockId} {off : Int64} {len lo hi : Nat}
    (h : PreservesOutsideRange mI m bb off len) (hmut : MemMutRange m m' b lo hi)
    (hrange : b = bb → off.toInt ≤ (lo : Int) ∧ (hi : Int) ≤ off.toInt + len) :
    PreservesOutsideRange mI m' bb off len := by
  refine ⟨PreservesBlockMeta.step_mut h.1 hmut, fun blk0 hb0 => ?_⟩
  obtain ⟨blk1, hb1, hbytes1⟩ := h.2 blk0 hb0
  by_cases hbb : bb = b
  · subst hbb
    obtain ⟨hlo, hhi⟩ := hrange rfl
    obtain ⟨blk2, hb2, _, hbytes2⟩ := hmut.2.2 blk1 hb1
    refine ⟨blk2, hb2, fun i hi_out => ?_⟩
    rw [hbytes2 i (by omega)]
    exact hbytes1 i hi_out
  · exact ⟨blk1, (hmut.2.1 bb hbb).trans hb1, hbytes1⟩

theorem IfCtx.st_mem_owned (ctx : IfCtx) : ctx.iw.stBid ∈ ctx.iw.ownedList := by
  simp [InflateWitness.ownedList]

theorem IfCtx.not_stk_of_mIn (ctx : IfCtx) {b : BlockId} (hs : (ctx.mIn.blocks b).isSome = true) :
    b ∉ ctx.stkBlks := by
  simp only [IfCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false]
  obtain ⟨h1, h2, h3⟩ := ctx.hstk_abs
  rintro (rfl | rfl | rfl)
  · rw [h3] at hs; cases hs
  · rw [h2] at hs; cases hs
  · rw [h1] at hs; cases hs

/-- The output buffer's block (when `availOut0 > 0`) is writable at entry. -/
theorem IfCtx.out_writable (ctx : IfCtx) (hpos : 0 < ctx.availOut0) :
    Writable ctx.mIn ctx.nextOut0 ctx.availOut0 ∧
      DisjointFrom ctx.nextOut0 (fun b => b ∈ ctx.iw.ownedList ∨ b = ctx.sb) :=
  ctx.hout_buf.resolve_left (by omega)

/-- Which blocks (and ranges) the main loop may write. -/
def IfCtx.WriteOk (ctx : IfCtx) (b : BlockId) (lo hi : Nat) : Prop :=
  (b = ctx.sb ∧ ctx.soff.toInt ≤ (lo : Int) ∧ (hi : Int) ≤ ctx.soff.toInt + 112) ∨
  b = ctx.iw.stBid ∨
  (0 < ctx.availOut0 ∧ ∃ oo, ctx.nextOut0 = .ptr b oo ∧
    oo.toInt ≤ (lo : Int) ∧ (hi : Int) ≤ oo.toInt + ctx.availOut0) ∨
  b ∈ ctx.stkBlks ∨ IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 b

theorem IfFrame.errno_eq {ctx : IfCtx} {m : Mem} {os : OSState} (hf : IfFrame ctx m os) :
    os.errnoBlk = ctx.os0.errnoBlk := hf.libOk.2.2.errnoBlkEq

theorem IfFrame.errno_some {ctx : IfCtx} {m : Mem} {os : OSState} (hf : IfFrame ctx m os) :
    (m.blocks os.errnoBlk).isSome = true := by
  obtain ⟨eblk, heb, _⟩ := hf.libOk.2.2.errnoValid; rw [heb]; rfl

theorem IfFrame.owned_ne_errno {ctx : IfCtx} {m : Mem} {os : OSState} (hf : IfFrame ctx m os)
    {b : BlockId} (hb : b ∈ ctx.iw.ownedList) : b ≠ os.errnoBlk := by
  rw [hf.errno_eq]; exact (ctx.hfresh b hb).2

theorem IfFrame.st_ne_errno {ctx : IfCtx} {m : Mem} {os : OSState} (hf : IfFrame ctx m os) :
    ctx.iw.stBid ≠ os.errnoBlk := hf.owned_ne_errno ctx.st_mem_owned

theorem IfFrame.sb_ne_errno {ctx : IfCtx} {m : Mem} {os : OSState} (hf : IfFrame ctx m os) :
    ctx.sb ≠ os.errnoBlk := by rw [hf.errno_eq]; exact ctx.hsb_err

theorem IfFrame.ne_errno_of_inBounds {ctx : IfCtx} {m : Mem} {os : OSState} (hf : IfFrame ctx m os)
    {b : BlockId} {blk : Block} {off : Int64} {n : Nat}
    (hb : m.blocks b = some blk) (hin : Mem.inBounds blk off n = true) (hn : 4 < n) : b ≠ os.errnoBlk := by
  intro he; subst he
  obtain ⟨eblk, heb, hesz, _⟩ := hf.libOk.2.2.errnoValid
  rw [hb] at heb; cases heb
  have := inBounds_iff.mp hin; omega

/-- An output window longer than 4 bytes is not in the 4-byte errno block. -/
theorem IfCtx.out_ne_errno_big (ctx : IfCtx) {ob : BlockId} {oo : Int64} (hA : 4 < ctx.availOut0)
    (hno : ctx.nextOut0 = .ptr ob oo) : ob ≠ ctx.os0.errnoBlk := by
  intro he
  obtain ⟨⟨_, _, wblk, hptr, hwb, _, hin⟩, _⟩ := ctx.out_writable (by omega)
  rw [hno] at hptr; injection hptr with e1 e2; subst e1 e2
  have h1 := inBounds_iff.mp hin
  obtain ⟨eblk, heb, hesz, _⟩ := ctx.hlib0.2.2.errnoValid
  rw [ctx.hlib0.2.2.errnoBlkEq, ← he, hwb] at heb; cases heb
  omega

theorem IfFrame.stk_ne_errno {ctx : IfCtx} {m : Mem} {os : OSState} (hf : IfFrame ctx m os)
    {b : BlockId} (hb : b ∈ ctx.stkBlks) : b ≠ os.errnoBlk := by
  intro he; subst he
  obtain ⟨sblk, hsb, hsk⟩ := hf.stk_kind _ hb
  obtain ⟨eblk, heb, _, _, _, hek⟩ := hf.libOk.2.2.errnoValid
  rw [hsb] at heb; cases heb; rw [hek] at hsk; cases hsk

theorem IfFrame.step_memMutRange {ctx : IfCtx} {m m' : Mem} {os : OSState}
    {b : BlockId} {lo hi : Nat}
    (hf : IfFrame ctx m os) (hmut : MemMutRange m m' b lo hi)
    (hb_some : (m.blocks b).isSome = true)
    (hb_ok : ctx.WriteOk b lo hi)
    (herr : b = os.errnoBlk → BytesConcAt m' b lo hi) :
    IfFrame ctx m' os := by
  have hm0_ne : ∀ x, (ctx.m0.blocks x).isSome = true → x ≠ ctx.os0.errnoBlk → x ≠ b := by
    intro x hm0x hne heq
    subst heq
    rcases Option.isSome_iff_exists.mp hm0x with ⟨gblk, hgblk⟩
    obtain ⟨hgperm, hgkind⟩ := hf.libOk.2.1.1 x gblk hgblk hne
    have hmx : m.blocks x = some gblk := (hf.libOk.2.2.roGlobals x hm0x hne).trans hgblk
    rcases hb_ok with ⟨rfl, _⟩ | rfl | ⟨hpos, oo, hno, _⟩ | hstk | hhd
    · have := ctx.hsb_m0; rw [hgblk] at this; cases this
    · have := (ctx.hfresh _ ctx.st_mem_owned).1; rw [hgblk] at this; cases this
    · obtain ⟨⟨_, _, wblk, hptr, hwb, hwperm, _⟩, _⟩ := ctx.out_writable hpos
      rw [hno] at hptr; cases hptr
      have hmIn : ctx.mIn.blocks x = some gblk := (ctx.hlib0.2.2.roGlobals x hm0x hne).trans hgblk
      rw [hmIn] at hwb; cases hwb; rw [hgperm] at hwperm; cases hwperm
    · obtain ⟨_, hsblk, hsk⟩ := hf.stk_kind _ hstk
      rw [hmx] at hsblk; cases hsblk; rw [hgkind] at hsk; cases hsk
    · obtain ⟨⟨hblk, hhb, hhp⟩, _⟩ := ctx.hheadBlks _ hhd
      have hmIn : ctx.mIn.blocks x = some gblk := (ctx.hlib0.2.2.roGlobals x hm0x hne).trans hgblk
      rw [hmIn] at hhb; cases hhb; rw [hgperm] at hhp; cases hhp
  have hfp_m : FramePreserved m m' (fun x => x = b) :=
    ⟨fun x _ hne => hmut.2.1 x hne, fun x _ hn hs hne => by rw [hmut.2.1 x hne, hn] at hs; cases hs⟩
  have herrOk : ∃ blk, m'.blocks os.errnoBlk = some blk ∧
      blk.size = 4 ∧ blk.align = 4 ∧ blk.perm = .rw ∧ blk.kind = .global := by
    obtain ⟨eblk, heb, hesz, heal, hep, hek⟩ := hf.libOk.2.2.errnoValid
    by_cases he : os.errnoBlk = b
    · rw [he] at heb ⊢
      obtain ⟨blk2, hb2, ⟨m1, m2, m3, m4, _⟩, _⟩ := hmut.2.2 eblk heb
      exact ⟨blk2, hb2, m1.trans hesz, m2.trans heal, m3.trans hep, m4.trans hek⟩
    · exact ⟨eblk, (hmut.2.1 _ he).trans heb, hesz, heal, hep, hek⟩
  have hlib' : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m' os :=
    hf.libOk.of_framePreserved hfp_m (fun x h1 h2 => hm0_ne x h1 h2) rfl herrOk
  have hmw : ctx.MayWrite b := by
    rcases hb_ok with ⟨rfl, _⟩ | rfl | ⟨hpos, oo, hno, _⟩ | hstk | hhd
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ctx.st_mem_owned)
    · exact Or.inr (Or.inr (Or.inl ⟨hpos, by simp [IfCtx.outBlk?, hno, PtrBlock]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hstk)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hhd)))
  refine ⟨hlib', Nat.le_trans hf.next_le hmut.1, hf.os_eq, ?_, ?_, PreservesBlockMeta.step_mut hf.st_meta hmut, ?_, ?_, ?_, ?_, ?_,
    fun h0 => (hf.errno_rd h0).step_range hmut.2.1
      (fun blk hb => let ⟨blk', h1, _, h2⟩ := hmut.2.2 blk hb; ⟨blk', h1, h2⟩) herr⟩
  · intro x hx hnw
    have hxb : x ≠ b := fun h => hnw (h ▸ hmw)
    exact (hmut.2.1 x hxb).trans (hf.pres_other x hx hnw)
  · refine PreservesOutsideRange.step_mut hf.sb_range hmut (fun hbs => ?_)
    rcases hb_ok with ⟨_, hlo, hhi⟩ | rfl | ⟨hpos, oo, hno, _⟩ | hstk | hhd
    · exact ⟨hlo, hhi⟩
    · exact absurd (hbs ▸ ctx.st_mem_owned) ctx.hsb_not_own
    · obtain ⟨_, hdisj⟩ := ctx.out_writable hpos
      exact absurd (Or.inr hbs) (hdisj b (by simp [hno, PtrBlock]))
    · rcases ctx.htc0 with ⟨_, _, sblk, hinj, hsb0, _⟩; cases hinj
      exact absurd hstk (hbs ▸ ctx.not_stk_of_mIn (by rw [hsb0]; rfl))
    · exact absurd hbs (ctx.hheadBlks _ hhd).2.1
  · intro ob oo hpos hno
    refine PreservesOutsideRange.step_mut (hf.out_range ob oo hpos hno) hmut (fun hbo => ?_)
    subst hbo
    obtain ⟨⟨_, _, wblk, hptr, hwb, _, _⟩, hdisj⟩ := ctx.out_writable hpos
    rcases hb_ok with ⟨rfl, _⟩ | rfl | ⟨_, oo', hno', hlo, hhi⟩ | hstk | hhd
    · exact absurd (Or.inr rfl) (hdisj _ (by simp [hno, PtrBlock]))
    · exact absurd (Or.inl ctx.st_mem_owned) (hdisj _ (by simp [hno, PtrBlock]))
    · rw [hno] at hno'; cases hno'; exact ⟨hlo, hhi⟩
    · rw [hno] at hptr; cases hptr
      exact absurd hstk (ctx.not_stk_of_mIn (by rw [hwb]; rfl))
    · exact absurd (by simp [hno, PtrBlock]) ((ctx.hheadBlks _ hhd).2.2.2.1 hpos)
  · intro x blk hnone hs
    by_cases hxb : x = b
    · subst hxb
      rcases Option.isSome_iff_exists.mp hb_some with ⟨blk1, hb1⟩
      obtain ⟨blk2, hb2, ⟨_, _, hp, hk, _⟩, _⟩ := hmut.2.2 blk1 hb1
      rw [hb2] at hs; cases hs
      rcases hf.new_ok x blk1 hnone hb1 with h | ⟨hk1, hp1⟩
      · exact Or.inl h
      · exact Or.inr ⟨hk.trans hk1, hp.trans hp1⟩
    · exact hf.new_ok x blk hnone ((hmut.2.1 x hxb).symm.trans hs)
  · intro x hx
    obtain ⟨sblk, hsblk, hsk⟩ := hf.stk_kind x hx
    by_cases hxb : x = b
    · subst hxb; obtain ⟨sblk', hsblk', hmeta', _⟩ := hmut.2.2 sblk hsblk
      exact ⟨sblk', hsblk', hmeta'.2.2.2.1.trans hsk⟩
    · exact ⟨sblk, (hmut.2.1 x hxb).trans hsblk, hsk⟩
  · exact fun x hx => PreservesBlockMeta.step_mut (hf.head_meta x hx) hmut
  · intro x hnone hs
    by_cases hxb : x = b
    · subst hxb; exact hf.new_ge x hnone hb_some
    · exact hf.new_ge x hnone (by rw [← hmut.2.1 x hxb]; exact hs)

/-! ## 8. Buffer congruence and `state` field writes -/

/-- Blocks that are neither owned, the stream cell, nor stack cells (the input/output buffers). -/
def IfCtx.Foreign (ctx : IfCtx) (b : BlockId) : Prop :=
  b ∉ ctx.iw.ownedList ∧ b ≠ ctx.sb ∧ b ∉ ctx.stkBlks

theorem IfInBuf.blk_foreign {ctx : IfCtx} {m : Mem} {h : Nat} {nx : Val}
    (hib : IfInBuf ctx m h nx) (hpos : 0 < h) :
    ∀ b, PtrBlock nx = some b → ctx.Foreign b := by
  intro b hpb
  have hA : 0 < ctx.availIn0 := Nat.lt_of_lt_of_le hpos hib.1
  obtain ⟨⟨ib0, io0, iblk0, hptr0, hib0, _⟩, hdisj⟩ := ctx.hin_buf.resolve_left (by omega)
  have hpb0 : PtrBlock ctx.nextIn0 = some b := by
    rcases hib.2.2 with ⟨_, hnx⟩ | ⟨ib, io, hn0, _, _, hnx⟩
    · rw [← hnx]; exact hpb
    · rw [hnx] at hpb; rw [hn0]; exact hpb
  have hb0 : ib0 = b := by rw [hptr0] at hpb0; simpa [PtrBlock] using hpb0
  subst hb0
  refine ⟨fun hm => hdisj ib0 hpb0 (Or.inl hm), fun he => hdisj ib0 hpb0 (Or.inr he), ?_⟩
  exact ctx.not_stk_of_mIn (by rw [hib0]; rfl)

theorem IfInBuf.congr {ctx : IfCtx} {m m' : Mem} {h : Nat} {nx : Val}
    (hib : IfInBuf ctx m h nx)
    (heq : ∀ b, ctx.Foreign b → (m.blocks b).isSome = true → m'.blocks b = m.blocks b) :
    IfInBuf ctx m' h nx := by
  refine ⟨hib.1, ?_, hib.2.2⟩
  rcases hib.2.1 with h0 | hrd
  · exact Or.inl h0
  · by_cases h0 : h = 0
    · exact Or.inl h0
    · rcases hrd with ⟨b, off, blk, rfl, hb, hin, hcon⟩
      have hf := hib.blk_foreign (by omega) b rfl
      exact Or.inr ⟨b, off, blk, rfl, (heq b hf (by rw [hb]; rfl)).trans hb, hin, hcon⟩

theorem IfCtx.out_foreign (ctx : IfCtx) (hpos : 0 < ctx.availOut0) :
    ∀ b, PtrBlock ctx.nextOut0 = some b → ctx.Foreign b := by
  intro b hpb
  obtain ⟨⟨ob, oo, oblk, hptr, hob, _⟩, hdisj⟩ := ctx.out_writable hpos
  have hb0 : ob = b := by rw [hptr] at hpb; simpa [PtrBlock] using hpb
  subst hb0
  refine ⟨fun hm => hdisj ob hpb (Or.inl hm), fun he => hdisj ob hpb (Or.inr he), ?_⟩
  exact ctx.not_stk_of_mIn (by rw [hob]; rfl)

theorem IfOutBuf.congr {ctx : IfCtx} {m m' : Mem} {left : Nat} {put : Val}
    (hob : IfOutBuf ctx m left put)
    (heq : ∀ b, ctx.Foreign b → (m.blocks b).isSome = true → m'.blocks b = m.blocks b) :
    IfOutBuf ctx m' left put := by
  obtain ⟨hle, hrel, hwr, hrd⟩ := hob
  refine ⟨hle, hrel, ?_, ?_⟩
  · rcases hwr with h0 | hw
    · exact Or.inl h0
    · by_cases h0 : ctx.availOut0 = 0
      · exact Or.inl h0
      · rcases hw with ⟨b, off, blk, hp, hb, hperm, hin⟩
        have hf := ctx.out_foreign (by omega) b (by rw [hp]; rfl)
        exact Or.inr ⟨b, off, blk, hp, (heq b hf (by rw [hb]; rfl)).trans hb, hperm, hin⟩
  · rcases hrd with h0 | hr
    · exact Or.inl h0
    · by_cases hz : ctx.availOut0 - left = 0
      · exact Or.inl hz
      have hpos : 0 < ctx.availOut0 := by omega
      rcases hr with ⟨b, off, blk, hp, hb, hin, hcon⟩
      have hf := ctx.out_foreign hpos b (by rw [hp]; rfl)
      exact Or.inr ⟨b, off, blk, hp, (heq b hf (by rw [hb]; rfl)).trans hb, hin, hcon⟩

theorem IfStkAt.congr {ctx : IfCtx} {m m' : Mem} {sv : IfStkVals}
    (hs : IfStkAt ctx m sv) (heq : ∀ b ∈ ctx.stkBlks, m'.blocks b = m.blocks b) :
    IfStkAt ctx m' sv := by
  rcases hs with ⟨⟨hblk, hb, r⟩, hh, hl⟩
  refine ⟨⟨hblk, (heq _ (by simp [IfCtx.stkBlks])).trans hb, r⟩,
    hh.congr_block (heq _ (by simp [IfCtx.stkBlks])),
    hl.congr_block (heq _ (by simp [IfCtx.stkBlks]))⟩

theorem IfCtx.sb_ne_st (ctx : IfCtx) : ctx.sb ≠ ctx.iw.stBid :=
  fun h => ctx.hsb_not_own (h ▸ ctx.st_mem_owned)

/-- A write of `[lo, hi)` inside the state block keeps `IfCore` with the new flat fields `sf'`. -/
theorem IfCore.step_st_mut {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} {m' : Mem} {lo hi : Nat} {sf' : IfFields}
    (hc : IfCore ctx rv sf sv s) (hmut : MemMutRange s.mem m' ctx.iw.stBid lo hi)
    (hsa : IfStateAt ctx m' sf') :
    IfCore ctx rv sf' sv { s with mem := m' } := by
  obtain ⟨stblk, hstb, hk, hp, hsz, hal, hba⟩ := hc.base.st_meta
  obtain ⟨_, hstb0, _⟩ := ctx.hinv0.1
  have hst_not_stk : ctx.iw.stBid ∉ ctx.stkBlks := ctx.not_stk_of_mIn (by rw [hstb0]; rfl)
  have hsb_eq : m'.blocks ctx.sb = s.mem.blocks ctx.sb := hmut.2.1 _ ctx.sb_ne_st
  have hforeign : ∀ b, ctx.Foreign b → (s.mem.blocks b).isSome = true →
      m'.blocks b = s.mem.blocks b :=
    fun b hf _ => hmut.2.1 b (fun h => hf.1 (h ▸ ctx.st_mem_owned))
  have hstk : ∀ b ∈ ctx.stkBlks, m'.blocks b = s.mem.blocks b :=
    fun b hb => hmut.2.1 b (fun h => hst_not_stk (h ▸ hb))
  obtain ⟨stblk', hstb', ⟨m1, m2, m3, m4, m5⟩, _⟩ := hmut.2.2 stblk hstb
  have hbase : IfBase ctx m' :=
    { st_meta := ⟨stblk', hstb', m4.trans hk, m3.trans hp, by rw [m1]; exact hsz,
        by rw [m2]; exact hal, by rw [m5]; exact hba⟩
      win_ne := hc.base.win_ne
      s_state := (readField?_congr_block _ hsb_eq).trans hc.base.s_state
      s_zalloc := (readField?_congr_block _ hsb_eq).trans hc.base.s_zalloc
      s_zfree := (readField?_congr_block _ hsb_eq).trans hc.base.s_zfree
      s_opaque := by
        obtain ⟨op, hop, hop'⟩ := hc.base.s_opaque
        exact ⟨op, (readField?_congr_block _ hsb_eq).trans hop, hop'⟩
      win_blk := fun wb hw => ⟨(hc.base.win_blk wb hw).1,
        (hmut.2.1 wb (hc.base.win_ne wb hw)).trans (hc.base.win_blk wb hw).2⟩ }
  exact
    { regs_eq := hc.regs_eq
      stack_eq := hc.stack_eq
      frame := hc.frame.step_memMutRange (herr := (fun he => absurd he hc.frame.st_ne_errno)) hmut (by rw [hstb]; rfl) (Or.inr (Or.inl rfl))
      sb_tc := Zlib.Proof.Infback.TypedCell.congr_block hsb_eq hc.sb_tc
      base := hbase
      ret_ty := hc.ret_ty
      len_ty := hc.len_ty
      from_ty := hc.from_ty
      copy_ty := hc.copy_ty
      bits_le := hc.bits_le
      hold_lt := hc.hold_lt
      in_eq := hc.in_eq
      left_le := hc.left_le
      out_le := hc.out_le
      out_lt := hc.out_lt
      in_lt := hc.in_lt
      state_at := hsa
      stk_at := hc.stk_at.congr hstk
      in_buf := hc.in_buf.congr hforeign
      out_buf := hc.out_buf.congr hforeign }

/-! ## 9. `ROExt` steps (string literals) and stream-cell writes -/

theorem PreservesBlockMeta.congr_some {mI m m' : Mem} {x : BlockId}
    (h : PreservesBlockMeta mI m x)
    (hpres : ∀ b, (m.blocks b).isSome = true → m'.blocks b = m.blocks b) :
    PreservesBlockMeta mI m' x := by
  intro blk0 hb0
  obtain ⟨blk1, hb1, r⟩ := h blk0 hb0
  exact ⟨blk1, (hpres x (by rw [hb1]; rfl)).trans hb1, r⟩

theorem PreservesOutsideRange.congr_some {mI m m' : Mem} {x : BlockId} {off : Int64} {len : Nat}
    (h : PreservesOutsideRange mI m x off len)
    (hpres : ∀ b, (m.blocks b).isSome = true → m'.blocks b = m.blocks b) :
    PreservesOutsideRange mI m' x off len := by
  refine ⟨PreservesBlockMeta.congr_some h.1 hpres, fun blk0 hb0 => ?_⟩
  obtain ⟨blk1, hb1, r⟩ := h.2 blk0 hb0
  exact ⟨blk1, (hpres x (by rw [hb1]; rfl)).trans hb1, r⟩

theorem IfFrame.step_roExt {ctx : IfCtx} {m m' : Mem} {os : OSState}
    (hf : IfFrame ctx m os) (hro : ROExt m m') : IfFrame ctx m' os := by
  have hpres : ∀ b, (m.blocks b).isSome = true → m'.blocks b = m.blocks b := by
    intro b hs; rcases Option.isSome_iff_exists.mp hs with ⟨_, hb⟩
    exact hro.2.1 b (mem_lt_nextBlock hb)
  refine ⟨hf.libOk.roExt hro, Nat.le_trans hf.next_le hro.1, hf.os_eq, ?_,
    PreservesOutsideRange.congr_some hf.sb_range hpres,
    PreservesBlockMeta.congr_some hf.st_meta hpres,
    fun ob oo hpos hno => PreservesOutsideRange.congr_some (hf.out_range ob oo hpos hno) hpres,
    ?_, ?_, fun x hx => PreservesBlockMeta.congr_some (hf.head_meta x hx) hpres, ?_,
    fun h0 => (hf.errno_rd h0).congr (hpres _ hf.errno_some)⟩
  · intro x hx hnw
    have hmx := hf.pres_other x hx hnw
    exact (hpres x (by rw [hmx]; exact hx)).trans hmx
  · intro x blk hnone hs
    by_cases hlt : x < m.nextBlock
    · exact hf.new_ok x blk hnone ((hro.2.1 x hlt).symm.trans hs)
    · exact Or.inr (hro.2.2 x blk (Nat.le_of_not_lt hlt) hs)
  · intro x hx
    obtain ⟨sblk, hsblk, hsk⟩ := hf.stk_kind x hx
    exact ⟨sblk, (hpres x (by rw [hsblk]; rfl)).trans hsblk, hsk⟩
  · intro x hnone hs
    by_cases hlt : x < m.nextBlock
    · exact hf.new_ge x hnone (by rw [← hro.2.1 x hlt]; exact hs)
    · exact Nat.le_trans hf.next_le (Nat.le_of_not_lt hlt)

theorem IfStateAt.congr_st {ctx : IfCtx} {m m' : Mem} {sf : IfFields}
    (h : IfStateAt ctx m sf) (heq : m'.blocks ctx.iw.stBid = m.blocks ctx.iw.stBid) :
    IfStateAt ctx m' sf :=
  fun e he => (readVal_eq_of_blocks_eq ctx.prog.tags heq _ _).trans (h e he)

theorem StBlockMeta.congr {m m' : Mem} {b : BlockId}
    (h : StBlockMeta m b) (heq : m'.blocks b = m.blocks b) : StBlockMeta m' b := by
  obtain ⟨blk, hb, r⟩ := h
  exact ⟨blk, heq.trans hb, r⟩

/-- Allocation of a read-only global (string literal) keeps `IfCore`. -/
theorem IfCore.step_roExt {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} {m' : Mem}
    (hc : IfCore ctx rv sf sv s) (hro : ROExt s.mem m') :
    IfCore ctx rv sf sv { s with mem := m' } := by
  have hpres : ∀ b, (s.mem.blocks b).isSome = true → m'.blocks b = s.mem.blocks b := by
    intro b hs; rcases Option.isSome_iff_exists.mp hs with ⟨_, hb⟩
    exact hro.2.1 b (mem_lt_nextBlock hb)
  rcases hc.sb_tc with ⟨_, _, sblk, hinj, hsb, _⟩
  have hsb_eq : m'.blocks ctx.sb = s.mem.blocks ctx.sb := by
    unfold IfCtx.strm at hinj; cases hinj; exact hpres _ (by rw [hsb]; rfl)
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  have hst_eq : m'.blocks ctx.iw.stBid = s.mem.blocks ctx.iw.stBid := hpres _ (by rw [hstb]; rfl)
  have hbase : IfBase ctx m' :=
    { st_meta := hc.base.st_meta.congr hst_eq
      win_ne := hc.base.win_ne
      s_state := (readField?_congr_block _ hsb_eq).trans hc.base.s_state
      s_zalloc := (readField?_congr_block _ hsb_eq).trans hc.base.s_zalloc
      s_zfree := (readField?_congr_block _ hsb_eq).trans hc.base.s_zfree
      s_opaque := by
        obtain ⟨op, hop, hop'⟩ := hc.base.s_opaque
        exact ⟨op, (readField?_congr_block _ hsb_eq).trans hop, hop'⟩
      win_blk := fun wb hw => by
        obtain ⟨h1, h2⟩ := hc.base.win_blk wb hw
        exact ⟨h1, (hpres wb (by rw [h2]; exact h1)).trans h2⟩ }
  have hstk : ∀ b ∈ ctx.stkBlks, m'.blocks b = s.mem.blocks b := fun b hb => by
    obtain ⟨blk, hblk, _⟩ := hc.frame.stk_kind b hb
    exact hpres b (by rw [hblk]; rfl)
  exact
    { regs_eq := hc.regs_eq
      stack_eq := hc.stack_eq
      frame := hc.frame.step_roExt hro
      sb_tc := Zlib.Proof.Infback.TypedCell.congr_block hsb_eq hc.sb_tc
      base := hbase
      ret_ty := hc.ret_ty
      len_ty := hc.len_ty
      from_ty := hc.from_ty
      copy_ty := hc.copy_ty
      bits_le := hc.bits_le
      hold_lt := hc.hold_lt
      in_eq := hc.in_eq
      left_le := hc.left_le
      out_le := hc.out_le
      out_lt := hc.out_lt
      in_lt := hc.in_lt
      state_at := hc.state_at.congr_st hst_eq
      stk_at := hc.stk_at.congr hstk
      in_buf := hc.in_buf.congr (fun b _ hs => hpres b hs)
      out_buf := hc.out_buf.congr (fun b _ hs => hpres b hs) }

/-- Byte-range facts of the stream cell. -/
theorem IfCore.strm_bounds {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} (hc : IfCore ctx rv sf sv s) :
    ∃ sblk, s.mem.blocks ctx.sb = some sblk ∧ sblk.perm = .rw ∧
      0 ≤ ctx.soff.toInt ∧ ctx.soff.toInt.toNat + 112 ≤ sblk.size ∧
      Mem.isAligned sblk ctx.soff 8 = true := by
  rcases hc.sb_tc with ⟨_, _, sblk, hinj, hsb, hperm, hin, hal⟩
  unfold IfCtx.strm at hinj; cases hinj
  have hsz : sizeofTy ctx.prog.tags (.structTy "z_stream_s") = 112 :=
    (zStreamLayoutOK_of_init ctx.h).sizeEq
  have hal8 : alignofTy ctx.prog.tags (.structTy "z_stream_s") = 8 :=
    (zStreamLayoutOK_of_init ctx.h).alignEq
  rw [hsz] at hin; rw [hal8] at hal
  obtain ⟨h0, h1⟩ := inBounds_iff.mp hin
  exact ⟨sblk, hsb, hperm, h0, h1, hal⟩

/-- A `strm` field keeps its value across a write of `[lo, hi)` in the stream cell that misses it. -/
theorem IfCtx.strm_field_pres (ctx : IfCtx) {m m' : Mem} {lo hi : Nat} {fld : String}
    {fd : FieldDesc} {sblk : Block}
    (hsb : m.blocks ctx.sb = some sblk) (h0 : 0 ≤ ctx.soff.toInt)
    (hsize : ctx.soff.toInt.toNat + 112 ≤ sblk.size)
    (hmut : MemMutRange m m' ctx.sb lo hi)
    (hfit : fd.off + sizeofTy ctx.prog.tags fd.ty ≤ 112)
    (hd : hi ≤ ctx.soff.toInt.toNat + fd.off ∨
      ctx.soff.toInt.toNat + fd.off + sizeofTy ctx.prog.tags fd.ty ≤ lo)
    (hf : zStreamSchema.field? fld = some fd := by zlib_schema_field_tac) :
    readField? ctx.prog.tags m' ctx.strm "z_stream_s" fld =
      readField? ctx.prog.tags m ctx.strm "z_stream_s" fld := by
  rw [readField?_strm_eq hf, readField?_strm_eq hf]
  have hsz := sblk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have ht : (Int64.ofInt (ctx.soff.toInt + (fd.off : Int))).toInt = ctx.soff.toInt + fd.off :=
    int64_ofInt_toInt (by omega) (by omega)
  exact readVal_eq_of_memMutRange_disjoint_ib hmut hsb (by rw [ht]; omega)
    (by rw [ht]; omega) (by rw [ht]; omega)

theorem sizeofTy_strm_ptr8 (tags : TypeEnv) :
    sizeofTy tags (.ptr (.structTy "internal_state")) = 8 := sizeofTy_ptr _ _

/-- A write of `[lo, hi)` inside the stream cell that avoids `state/zalloc/zfree/opaque`
(`[soff+56, soff+88)`) keeps `IfCore`. -/
theorem IfCore.step_sb_mut {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} {m' : Mem} {lo hi : Nat}
    (hc : IfCore ctx rv sf sv s) (hmut : MemMutRange s.mem m' ctx.sb lo hi)
    (hlo : ctx.soff.toInt.toNat ≤ lo) (hhi : hi ≤ ctx.soff.toInt.toNat + 112)
    (hd : hi ≤ ctx.soff.toInt.toNat + 56 ∨ ctx.soff.toInt.toNat + 88 ≤ lo) :
    IfCore ctx rv sf sv { s with mem := m' } := by
  obtain ⟨sblk, hsb, _, h0, hsize, _⟩ := hc.strm_bounds
  have hne_st : ctx.iw.stBid ≠ ctx.sb := fun h => ctx.sb_ne_st h.symm
  obtain ⟨_, hstb0, _⟩ := ctx.hinv0.1
  have hsb_not_stk : ctx.sb ∉ ctx.stkBlks := by
    rcases ctx.htc0 with ⟨_, _, sblk0, hinj, hsb0, _⟩
    cases hinj
    exact ctx.not_stk_of_mIn (by rw [hsb0]; rfl)
  have hst_eq : m'.blocks ctx.iw.stBid = s.mem.blocks ctx.iw.stBid := hmut.2.1 _ hne_st
  have hstk : ∀ b ∈ ctx.stkBlks, m'.blocks b = s.mem.blocks b :=
    fun b hb => hmut.2.1 b (fun h => hsb_not_stk (h ▸ hb))
  have hforeign : ∀ b, ctx.Foreign b → (s.mem.blocks b).isSome = true →
      m'.blocks b = s.mem.blocks b := fun b hf _ => hmut.2.1 b hf.2.1
  have hmeta : PreservesBlockMeta s.mem m' ctx.sb := by
    intro blk hb
    obtain ⟨blk', hb', ⟨a, b, c, d, e⟩, _⟩ := hmut.2.2 blk hb
    exact ⟨blk', hb', a, b, c, d, e⟩
  have h8p : ∀ t : CTy, sizeofTy ctx.prog.tags (.ptr t) = 8 := fun t => sizeofTy_ptr _ _
  have hza : sizeofTy ctx.prog.tags (.typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
      [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)]
      false)) = 8 := by rw [← sizeofTy_unqual]; unfold sizeofTy sizeofAux; rfl
  have hzf : sizeofTy ctx.prog.tags (.typedef "free_func" (.fnPtr .void
      [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false)) = 8 := by
    rw [← sizeofTy_unqual]; unfold sizeofTy sizeofAux; rfl
  have hop : sizeofTy ctx.prog.tags (.typedef "voidpf" (.ptr .void)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_ptr _ _
  have pres := fun {fld : String} {fd : FieldDesc}
      (hfit : fd.off + sizeofTy ctx.prog.tags fd.ty ≤ 112)
      (hd' : hi ≤ ctx.soff.toInt.toNat + fd.off ∨
        ctx.soff.toInt.toNat + fd.off + sizeofTy ctx.prog.tags fd.ty ≤ lo)
      (hf : zStreamSchema.field? fld = some fd) =>
    ctx.strm_field_pres hsb h0 hsize hmut hfit hd' hf
  have hbase : IfBase ctx m' :=
    { st_meta := hc.base.st_meta.congr hst_eq
      win_ne := hc.base.win_ne
      s_state := (pres (fd := ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩)
        (by rw [h8p]; decide) (by rw [h8p]; dsimp only; omega) (by zlib_schema_field_tac)).trans hc.base.s_state
      s_zalloc := (pres (fd := ⟨"zalloc", 64, .typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
        [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)]
        false), 8, 8⟩)
        (by rw [hza]; decide) (by rw [hza]; dsimp only; omega) (by zlib_schema_field_tac)).trans hc.base.s_zalloc
      s_zfree := (pres (fd := ⟨"zfree", 72, .typedef "free_func" (.fnPtr .void
        [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false), 8, 8⟩)
        (by rw [hzf]; decide) (by rw [hzf]; dsimp only; omega) (by zlib_schema_field_tac)).trans hc.base.s_zfree
      s_opaque := by
        obtain ⟨op, hop', hop''⟩ := hc.base.s_opaque
        exact ⟨op, (pres (fd := ⟨"opaque", 80, .typedef "voidpf" (.ptr .void), 8, 8⟩)
          (by rw [hop]; decide) (by rw [hop]; dsimp only; omega) (by zlib_schema_field_tac)).trans hop', hop''⟩
      win_blk := fun wb hw => by
        obtain ⟨h1, h2⟩ := hc.base.win_blk wb hw
        have hne : wb ≠ ctx.sb := fun h => ctx.hsb_not_own (h ▸ by
          simp [InflateWitness.ownedList, hw])
        exact ⟨h1, (hmut.2.1 wb hne).trans h2⟩ }
  exact
    { regs_eq := hc.regs_eq
      stack_eq := hc.stack_eq
      frame := hc.frame.step_memMutRange (herr := (fun he => absurd he hc.frame.sb_ne_errno)) hmut (by rw [hsb]; rfl)
        (Or.inl ⟨rfl, by omega, by omega⟩)
      sb_tc := PreservesBlockMeta.typedCell hmeta hc.sb_tc
      base := hbase
      ret_ty := hc.ret_ty
      len_ty := hc.len_ty
      from_ty := hc.from_ty
      copy_ty := hc.copy_ty
      bits_le := hc.bits_le
      hold_lt := hc.hold_lt
      in_eq := hc.in_eq
      left_le := hc.left_le
      out_le := hc.out_le
      out_lt := hc.out_lt
      in_lt := hc.in_lt
      state_at := hc.state_at.congr_st hst_eq
      stk_at := hc.stk_at.congr hstk
      in_buf := hc.in_buf.congr hforeign
      out_buf := hc.out_buf.congr hforeign }

end Zlib.Proof.InflateMain
