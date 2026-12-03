import Zlib.Proof.Deflate.Api.Copy.Copy19

/-!
# `deflateCopy`: the copy's `DeflateStateInvCore`, group by group (`Zlib.Proof.DeflateApiCopy20`)

`DeflateStateInvCore` is split into its 23 top-level conjuncts (`dapiCore*`, verbatim from
`Invariant.lean`; `dapiCore_intro` reassembles them). `dCopyFinalCore_of` proves the groups that only
read copied `internal_state` scalars or arrays (status, wrap, gzhead, the gzindex/method/level group,
the tree arrays, `bl_count`, `depth`), the witness `Nodup`, the state block and `dest->state`; the
remaining groups are the named hypotheses `DCopyCore*`.
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

set_option linter.unusedVariables false in
def dapiCoreNodup (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  dw.ownedList.Nodup

set_option linter.unusedVariables false in
def dapiCoreHeapRw (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  HeapRwBlock m dw.stBid 5968 8

set_option linter.unusedVariables false in
def dapiCoreState (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  readField? tags m strmPtr "z_stream_s" "state" = some (.ptr dw.stBid 0)

set_option linter.unusedVariables false in
def dapiCoreZalloc (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  readField? tags m strmPtr "z_stream_s" "zalloc" = some (.fnPtr "zcalloc")

set_option linter.unusedVariables false in
def dapiCoreZfree (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  readField? tags m strmPtr "z_stream_s" "zfree" = some (.fnPtr "zcfree")

set_option linter.unusedVariables false in
def dapiCoreOpaque (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  (∃ op, readField? tags m strmPtr "z_stream_s" "opaque" = some op ∧
    (op = .null ∨ ∃ ob ooff, op = .ptr ob ooff))

set_option linter.unusedVariables false in
def dapiCoreAdler (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  (∃ ad, readNatField? tags m strmPtr "z_stream_s" "adler" = some ad)

set_option linter.unusedVariables false in
def dapiCoreStrm (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  let s : Val := .ptr dw.stBid 0
  readField? tags m s "internal_state" "strm" = some strmPtr

set_option linter.unusedVariables false in
def dapiCoreStatus (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  let s : Val := .ptr dw.stBid 0
  (∃ status, readIntField? tags m s "internal_state" "status" = some status ∧
    status ∈ ([42, 57, 69, 73, 91, 103, 113, 666] : List Int))

set_option linter.unusedVariables false in
def dapiCoreWrap (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  let s : Val := .ptr dw.stBid 0
  (∃ wrap, readIntField? tags m s "internal_state" "wrap" = some wrap ∧ -2 ≤ wrap ∧ wrap ≤ 2 ∧
    (wrap < 0 → readIntField? tags m s "internal_state" "status" = some 666))

set_option linter.unusedVariables false in
def dapiCoreGzhead (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  let s : Val := .ptr dw.stBid 0
  (∃ gzhd, readField? tags m s "internal_state" "gzhead" = some gzhd ∧
    (gzhd = .null ∨ ∃ hb hoff, gzhd = .ptr hb hoff))

set_option linter.unusedVariables false in
def dapiCoreGzidx (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  let s : Val := .ptr dw.stBid 0
  (∃ gzidx method lastFlush level strategy,
    readNatField? tags m s "internal_state" "gzindex" = some gzidx ∧
    readNatField? tags m s "internal_state" "method" = some method ∧ method = 8 ∧
    readIntField? tags m s "internal_state" "last_flush" = some lastFlush ∧
    readIntField? tags m s "internal_state" "level" = some level ∧ 0 ≤ level ∧ level ≤ 9 ∧
    readIntField? tags m s "internal_state" "strategy" = some strategy ∧ 0 ≤ strategy ∧ strategy ≤ 4)

set_option linter.unusedVariables false in
def dapiCoreW (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  let s : Val := .ptr dw.stBid 0
  (∃ wbits wsize wmask winSize,
    readNatField? tags m s "internal_state" "w_bits" = some wbits ∧
    readNatField? tags m s "internal_state" "w_size" = some wsize ∧
    readNatField? tags m s "internal_state" "w_mask" = some wmask ∧
    readNatField? tags m s "internal_state" "window_size" = some winSize ∧
    9 ≤ wbits ∧ wbits ≤ 15 ∧ wsize = 2 ^ wbits ∧ wmask = wsize - 1 ∧ winSize = 2 * wsize ∧
    readField? tags m s "internal_state" "window" = some (.ptr dw.winBid 0) ∧
    HeapRwBlock m dw.winBid winSize 1 ∧
    readField? tags m s "internal_state" "prev" = some (.ptr dw.prevBid 0) ∧
    HeapRwBlock m dw.prevBid (2 * wsize) 2 ∧
    (∀ pblk, m.blocks dw.prevBid = some pblk → pblk.baseAddr.toNat % 2 = 0) ∧
    NonPtrBytes m dw.prevBid (2 * wsize) ∧
    (∃ insH hbits hsize hmask hshift hblk,
      readNatField? tags m s "internal_state" "ins_h" = some insH ∧
      readNatField? tags m s "internal_state" "hash_bits" = some hbits ∧
      readNatField? tags m s "internal_state" "hash_size" = some hsize ∧
      readNatField? tags m s "internal_state" "hash_mask" = some hmask ∧
      readNatField? tags m s "internal_state" "hash_shift" = some hshift ∧
      8 ≤ hbits ∧ hbits ≤ 16 ∧ hsize = 2 ^ hbits ∧ hmask = hsize - 1 ∧
      1 ≤ hshift ∧ hshift ≤ hbits ∧ insH < hsize ∧
      readField? tags m s "internal_state" "head" = some (.ptr dw.headBid 0) ∧
      m.blocks dw.headBid = some hblk ∧ hblk.kind = .heap ∧ hblk.perm = .rw ∧
      2 * hsize ≤ hblk.size ∧ 2 ≤ hblk.align ∧ hblk.baseAddr.toNat % 2 = 0 ∧
      (∀ i < hsize, ∃ hv : BitVec 16,
        Sem.readVal tags m dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
        hv.toNat < 2 * wsize)) ∧
    (∃ blockStart matchLen prevMatch matchAvail strstart matchStart lookahead prevLen
        maxChain maxLazy goodMatch niceMatch insert slid highWater wblk,
      readIntField? tags m s "internal_state" "block_start" = some blockStart ∧
      readNatField? tags m s "internal_state" "match_length" = some matchLen ∧
      readNatField? tags m s "internal_state" "prev_match" = some prevMatch ∧
      readIntField? tags m s "internal_state" "match_available" = some matchAvail ∧
      readNatField? tags m s "internal_state" "strstart" = some strstart ∧
      readNatField? tags m s "internal_state" "match_start" = some matchStart ∧
      readNatField? tags m s "internal_state" "lookahead" = some lookahead ∧
      readNatField? tags m s "internal_state" "prev_length" = some prevLen ∧
      readNatField? tags m s "internal_state" "max_chain_length" = some maxChain ∧
      readNatField? tags m s "internal_state" "max_lazy_match" = some maxLazy ∧
      readNatField? tags m s "internal_state" "good_match" = some goodMatch ∧
      readIntField? tags m s "internal_state" "nice_match" = some niceMatch ∧
      readNatField? tags m s "internal_state" "insert" = some insert ∧
      readIntField? tags m s "internal_state" "slid" = some slid ∧
      readNatField? tags m s "internal_state" "high_water" = some highWater ∧
      insert ≤ strstart ∧ strstart + lookahead ≤ winSize ∧ highWater ≤ winSize ∧
      strstart + lookahead ≤ highWater ∧
      0 ≤ (strstart : Int) - blockStart ∧ (strstart : Int) - blockStart ≤ 2 ^ 30 ∧
      (matchAvail = 0 ∨ matchAvail = 1) ∧ (matchAvail = 1 → 1 ≤ strstart) ∧
      prevLen ≤ 258 ∧ matchLen ≤ 258 ∧ (slid = 0 ∨ slid = 1) ∧
      (matchAvail = 1 ∧ 3 ≤ matchLen →
        let d := (BitVec.ofNat 32 strstart - 1#32 - BitVec.ofNat 32 matchStart).toNat
        1 ≤ d ∧ d ≤ wsize - 262) ∧
      m.blocks dw.winBid = some wblk ∧
      ∀ j < highWater, ∃ u : UInt8, wblk.bytes j = .byte u))

set_option linter.unusedVariables false in
def dapiCorePend (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  let s : Val := .ptr dw.stBid 0
  (∃ litBuf pbufSize pOutOff pending symNext symEnd optLen staticLen matches_ biBuf biValid biUsed pblk,
    readNatField? tags m s "internal_state" "lit_bufsize" = some litBuf ∧
    readNatField? tags m s "internal_state" "pending_buf_size" = some pbufSize ∧
    readField? tags m s "internal_state" "pending_buf" = some (.ptr dw.pbufBid 0) ∧
    readField? tags m s "internal_state" "pending_out" = some (.ptr dw.pbufBid (Int64.ofNat pOutOff)) ∧
    readNatField? tags m s "internal_state" "pending" = some pending ∧
    readField? tags m s "internal_state" "sym_buf" = some (.ptr dw.pbufBid (Int64.ofNat litBuf)) ∧
    readNatField? tags m s "internal_state" "sym_next" = some symNext ∧
    readNatField? tags m s "internal_state" "sym_end" = some symEnd ∧
    readNatField? tags m s "internal_state" "opt_len" = some optLen ∧
    readNatField? tags m s "internal_state" "static_len" = some staticLen ∧
    readNatField? tags m s "internal_state" "matches" = some matches_ ∧
    readNatField? tags m s "internal_state" "bi_buf" = some biBuf ∧
    readIntField? tags m s "internal_state" "bi_valid" = some biValid ∧
    readIntField? tags m s "internal_state" "bi_used" = some biUsed ∧
    128 ≤ litBuf ∧ litBuf ≤ 32768 ∧
    pbufSize = 4 * litBuf ∧ symEnd = (litBuf - 1) * 3 ∧ symNext ≤ symEnd ∧
    pOutOff + pending ≤ pbufSize ∧ 0 ≤ biValid ∧ biValid ≤ 16 ∧
    (pending = 0 → pOutOff = 0) ∧
    (8 ≤ biValid → pOutOff = 0) ∧
    (16 ≤ biValid → pending + 2 ≤ pbufSize) ∧
    (8 ≤ biValid → pending + 1 ≤ pbufSize) ∧
    m.blocks dw.pbufBid = some pblk ∧ pblk.kind = .heap ∧ pblk.perm = .rw ∧
    pbufSize ≤ pblk.size ∧ 1 ≤ pblk.align ∧
    (∀ j < pending, ∃ u : UInt8, pblk.bytes (pOutOff + j) = .byte u) ∧
    (∀ j < symNext, ∃ u : UInt8, pblk.bytes (litBuf + j) = .byte u))

set_option linter.unusedVariables false in
def dapiCoreDesc (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  let s : Val := .ptr dw.stBid 0
  (∃ b_sld b_sdd b_sbld,
    gEnv.lookup "static_l_desc" = some (b_sld, staticTreeDescConstTy) ∧
    gEnv.lookup "static_d_desc" = some (b_sdd, staticTreeDescConstTy) ∧
    gEnv.lookup "static_bl_desc" = some (b_sbld, staticTreeDescConstTy) ∧
    Sem.readVal tags m dw.stBid 2904 (.ptr ctDataCTy) = some (.ptr dw.stBid 212) ∧
    Sem.readVal tags m dw.stBid 2920 (.ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s")))) =
      some (.ptr b_sld 0) ∧
    Sem.readVal tags m dw.stBid 2928 (.ptr ctDataCTy) = some (.ptr dw.stBid 2504) ∧
    Sem.readVal tags m dw.stBid 2944 (.ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s")))) =
      some (.ptr b_sdd 0) ∧
    Sem.readVal tags m dw.stBid 2952 (.ptr ctDataCTy) = some (.ptr dw.stBid 2748) ∧
    Sem.readVal tags m dw.stBid 2968 (.ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s")))) =
      some (.ptr b_sbld 0))

set_option linter.unusedVariables false in
def dapiCoreHeap (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  let s : Val := .ptr dw.stBid 0
  (∃ lmc dmc blmc heapLen heapMax,
    Sem.readVal tags m dw.stBid 2912 (.int .i32) = some (.int .i32 lmc) ∧
    Sem.readVal tags m dw.stBid 2936 (.int .i32) = some (.int .i32 dmc) ∧
    Sem.readVal tags m dw.stBid 2960 (.int .i32) = some (.int .i32 blmc) ∧
    readIntField? tags m s "internal_state" "heap_len" = some heapLen ∧
    readIntField? tags m s "internal_state" "heap_max" = some heapMax ∧
    0 ≤ heapLen ∧ heapLen ≤ 572 ∧ 0 ≤ heapMax ∧ heapMax ≤ 573)

set_option linter.unusedVariables false in
def dapiCoreT573 (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  let s : Val := .ptr dw.stBid 0
  (∀ i < 573, ∃ fc dl : BitVec 16,
    Sem.readVal tags m dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
    Sem.readVal tags m dw.stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))

set_option linter.unusedVariables false in
def dapiCoreT61 (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  let s : Val := .ptr dw.stBid 0
  (∀ i < 61, ∃ fc dl : BitVec 16,
    Sem.readVal tags m dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
    Sem.readVal tags m dw.stBid (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))

set_option linter.unusedVariables false in
def dapiCoreT39 (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  let s : Val := .ptr dw.stBid 0
  (∀ i < 39, ∃ fc dl : BitVec 16,
    Sem.readVal tags m dw.stBid (Int64.ofNat (2748 + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
    Sem.readVal tags m dw.stBid (Int64.ofNat (2748 + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))

set_option linter.unusedVariables false in
def dapiCoreBL16 (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  let s : Val := .ptr dw.stBid 0
  (∀ i < 16, ∃ bv : BitVec 16,
    Sem.readVal tags m dw.stBid (Int64.ofNat (2976 + 2 * i)) (.int .u16) = some (.int .u16 bv))

set_option linter.unusedVariables false in
def dapiCoreDepth (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  let s : Val := .ptr dw.stBid 0
  (∀ i < 573, ∃ bv : BitVec 8,
    Sem.readVal tags m dw.stBid (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 bv))

set_option linter.unusedVariables false in
def dapiCoreChain (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  let s : Val := .ptr dw.stBid 0
  (∀ level matches_ wsize hsize strstart insert,
    readIntField? tags m s "internal_state" "level" = some level →
    readNatField? tags m s "internal_state" "matches" = some matches_ →
    readNatField? tags m s "internal_state" "w_size" = some wsize →
    readNatField? tags m s "internal_state" "hash_size" = some hsize →
    readNatField? tags m s "internal_state" "strstart" = some strstart →
    readNatField? tags m s "internal_state" "insert" = some insert →
    ((level ≠ 0 ∨ matches_ = 0) →
      ValidPrevChain tags m dw.headBid dw.prevBid hsize wsize strstart) ∧
    (level = 0 ∧ matches_ = 1 →
      SlidOnceValid tags m dw.headBid dw.prevBid hsize wsize strstart insert))

set_option linter.unusedVariables false in
def dapiCoreSym (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  let s : Val := .ptr dw.stBid 0
  DeflateSymTreeInv tags m dw

theorem dapiCore_intro {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (hNodup : dapiCoreNodup tags gEnv m strmPtr dw) (hHeapRw : dapiCoreHeapRw tags gEnv m strmPtr dw) (hState : dapiCoreState tags gEnv m strmPtr dw) (hZalloc : dapiCoreZalloc tags gEnv m strmPtr dw) (hZfree : dapiCoreZfree tags gEnv m strmPtr dw) (hOpaque : dapiCoreOpaque tags gEnv m strmPtr dw) (hAdler : dapiCoreAdler tags gEnv m strmPtr dw) (hStrm : dapiCoreStrm tags gEnv m strmPtr dw) (hStatus : dapiCoreStatus tags gEnv m strmPtr dw) (hWrap : dapiCoreWrap tags gEnv m strmPtr dw) (hGzhead : dapiCoreGzhead tags gEnv m strmPtr dw) (hGzidx : dapiCoreGzidx tags gEnv m strmPtr dw) (hW : dapiCoreW tags gEnv m strmPtr dw) (hPend : dapiCorePend tags gEnv m strmPtr dw) (hDesc : dapiCoreDesc tags gEnv m strmPtr dw) (hHeap : dapiCoreHeap tags gEnv m strmPtr dw) (hT573 : dapiCoreT573 tags gEnv m strmPtr dw) (hT61 : dapiCoreT61 tags gEnv m strmPtr dw) (hT39 : dapiCoreT39 tags gEnv m strmPtr dw) (hBL16 : dapiCoreBL16 tags gEnv m strmPtr dw) (hDepth : dapiCoreDepth tags gEnv m strmPtr dw) (hChain : dapiCoreChain tags gEnv m strmPtr dw) (hSym : dapiCoreSym tags gEnv m strmPtr dw) :
    DeflateStateInvCore tags gEnv m strmPtr dw :=
  ⟨hNodup, hHeapRw, hState, hZalloc, hZfree, hOpaque, hAdler, hStrm, hStatus, hWrap, hGzhead, hGzidx, hW, hPend, hDesc, hHeap, hT573, hT61, hT39, hBL16, hDepth, hChain, hSym⟩

def DCopyCb {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (_userExt : ExtHandler) : Prop :=
  ∀ (mc : Mem) (os : OSState) (db : BlockId) (doff : Int64) (sb : BlockId) (soff : Int64)
    (dw : DeflateWitness) (cBid : BlockId) (cblk : Block) (mcp : Mem) (wsize hsize lit : Nat)
    (rvW rvP rvH rvB : Val) (a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 : Mem) (bW bP bH bB : BlockId) (cnt pOutOff : Nat),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    TypedCell prog.tags mc (.ptr db doff) (.structTy "z_stream_s") →
    (m0.blocks db).isNone = true → db ≠ os0.errnoBlk →
    TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw →
    ((∃ dt, readIntField? prog.tags mc (.ptr sb soff) "z_stream_s" "data_type" = some dt) ∧
      DeflateRestSlack prog.tags mc dw) → sb ∉ dw.ownedList →
    HeapBlocksFreshFromLib m0 os0 dw.ownedList → Zlib.Spec.DisjointByteRanges db doff 112 sb soff 112 → db ∉ dw.ownedList →
    mc.blocks cBid = none → mc.nextBlock ≤ cBid → mc.nextBlock ≤ mcp.nextBlock →
    (∀ x, x ≠ cBid → mcp.blocks x = mc.blocks x) →
    mcp.blocks cBid = some cblk → cblk.kind = .heap → cblk.perm = .rw → 5968 ≤ cblk.size →
    cblk.align = 16 → cblk.baseAddr.toNat % 16 = 0 →
    (∀ stblk, mc.blocks dw.stBid = some stblk → ∀ i < 5968, cblk.bytes i = stblk.bytes i) →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some lit →
    ZcallocPost mcp (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvW a1 →
    MemMutRange a1 m1 cBid ((0 : Int64).toInt.toNat + (dcFd "window").off)
      ((0 : Int64).toInt.toNat + (dcFd "window").off + (dcFd "window").sz) →
    ZcallocPost m1 (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvP a2 →
    MemMutRange a2 m2 cBid ((0 : Int64).toInt.toNat + (dcFd "prev").off)
      ((0 : Int64).toInt.toNat + (dcFd "prev").off + (dcFd "prev").sz) →
    ZcallocPost m2 (BitVec.ofNat 32 hsize) (BitVec.ofNat 32 2) rvH a3 →
    MemMutRange a3 m3 cBid ((0 : Int64).toInt.toNat + (dcFd "head").off)
      ((0 : Int64).toInt.toNat + (dcFd "head").off + (dcFd "head").sz) →
    ZcallocPost m3 (BitVec.ofNat 32 lit) (BitVec.ofNat 32 4) rvB a4 →
    MemMutRange a4 m4 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off + (dcFd "pending_buf").sz) →
    StructAt prog.tags m4 cBid 0 internalStateSchema true (dcAllocVals wsize hsize lit rvW rvP rvH rvB) →
    rvW ≠ .null → rvP ≠ .null → rvH ≠ .null → rvB ≠ .null →
    m4.nextBlock ≤ m5.nextBlock → (∀ x, x ≠ db → m5.blocks x = m4.blocks x) →
    (∃ dblk dblk5 bytes, m4.blocks db = some dblk ∧ m4.readBytes sb soff 112 = some bytes ∧
      m5.blocks db = some dblk5 ∧ BlockWrittenAt dblk dblk5 doff bytes) →
    MemMutRange m5 m6 db (doff.toInt.toNat + 56) (doff.toInt.toNat + 56 + 8) →
    StructAt prog.tags m6 db doff zStreamSchema true (FieldVals.empty.set "state" (.ptr cBid 0)) →
    MemMutRange m6 m7 cBid ((0 : Int64).toInt.toNat + (dcFd "strm").off)
      ((0 : Int64).toInt.toNat + (dcFd "strm").off + (dcFd "strm").sz) →
    StructAt prog.tags m7 cBid 0 internalStateSchema true
      ((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)) →
    rvW = .ptr bW 0 → m7.nextBlock ≤ m8.nextBlock → (∀ x, x ≠ bW → m8.blocks x = m7.blocks x) →
    (∃ hw blkW blkW8 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "high_water" = some hw ∧
      m7.blocks bW = some blkW ∧ m7.readBytes dw.winBid 0 hw = some bytes ∧
      m8.blocks bW = some blkW8 ∧ BlockWrittenAt blkW blkW8 0 bytes) →
    rvP = .ptr bP 0 → m8.nextBlock ≤ m9.nextBlock → (∀ x, x ≠ bP → m9.blocks x = m8.blocks x) →
    (∃ ss ins, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
      (cnt = wsize ∨ (ss - ins ≤ wsize ∧ cnt = ss - ins))) →
    (∃ blkP blkP9 bytes, m8.blocks bP = some blkP ∧ m8.readBytes dw.prevBid 0 (2 * cnt) = some bytes ∧
      m9.blocks bP = some blkP9 ∧ BlockWrittenAt blkP blkP9 0 bytes) →
    rvH = .ptr bH 0 → m9.nextBlock ≤ m10.nextBlock → (∀ x, x ≠ bH → m10.blocks x = m9.blocks x) →
    (∃ blkH blkH10 bytes, m9.blocks bH = some blkH ∧ m9.readBytes dw.headBid 0 (2 * hsize) = some bytes ∧
      m10.blocks bH = some blkH10 ∧ BlockWrittenAt blkH blkH10 0 bytes) →
    rvB = .ptr bB 0 →
    readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending_out" =
      some (.ptr dw.pbufBid (Int64.ofNat pOutOff)) →
    MemMutRange m10 m11 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_out").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_out").off + (dcFd "pending_out").sz) →
    StructAt prog.tags m11 cBid 0 internalStateSchema true
      (((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))) →
    m11.nextBlock ≤ m12.nextBlock → (∀ x, x ≠ bB → m12.blocks x = m11.blocks x) →
    (∃ pend blkB blkB12 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending" = some pend ∧
      m11.blocks bB = some blkB ∧ m11.readBytes dw.pbufBid (Int64.ofNat pOutOff) pend = some bytes ∧
      m12.blocks bB = some blkB12 ∧ BlockWrittenAt blkB blkB12 (Int64.ofNat pOutOff) bytes) →
    MemMutRange m12 m13 cBid ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off + (dcFd "sym_buf").sz) →
    StructAt prog.tags m13 cBid 0 internalStateSchema true
      ((((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))).set "sym_buf" (.ptr bB (Int64.ofNat lit))) →
    m13.nextBlock ≤ m14.nextBlock → (∀ x, x ≠ bB → m14.blocks x = m13.blocks x) →
    (∃ sn blkB13 blkB14 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn ∧
      m13.blocks bB = some blkB13 ∧ m13.readBytes dw.pbufBid (Int64.ofNat lit) sn = some bytes ∧
      m14.blocks bB = some blkB14 ∧ BlockWrittenAt blkB13 blkB14 (Int64.ofNat lit) bytes) →
    Zlib.Proof.TreesBuild.BlkMut m14 m15 cBid (fun i => 2904 ≤ i ∧ i < 2904 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m15 cBid (Int64.ofNat 2904) tyr = some (.ptr cBid (Int64.ofNat 212))) →
    Zlib.Proof.TreesBuild.BlkMut m15 m16 cBid (fun i => 2928 ≤ i ∧ i < 2928 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m16 cBid (Int64.ofNat 2928) tyr = some (.ptr cBid (Int64.ofNat 2504))) →
    Zlib.Proof.TreesBuild.BlkMut m16 m17 cBid (fun i => 2952 ≤ i ∧ i < 2952 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m17 cBid (Int64.ofNat 2952) tyr = some (.ptr cBid (Int64.ofNat 2748))) →
    ∀ stblk, mc.blocks dw.stBid = some stblk → ∃ cb17, m17.blocks cBid = some cb17 ∧ BlockMetaEq cblk cb17 ∧
      ∀ i, i < 5968 → ¬ dapiCopyMod i → cb17.bytes i = stblk.bytes i

set_option maxHeartbeats 40000000 in
theorem dCopyCb_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : DCopyCb h userExt := by
  intro mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  intro stblk hstb
  subst hbW hbP hbH hbB
  have hok := internalStateLayoutOK_of_init h
  have hl4 : DCLive mc m4 cBid [.ptr bB 0, .ptr bH 0, .ptr bP 0, .ptr bW 0] :=
    ((((DCLive.init hc_none hoth hcb hck).alloc hca1 hmut1).alloc hca2 hmut2).alloc hca3 hmut3).alloc hca4 hmut4
  have hlv := hl4.2.2.2.1
  have hBc := (hlv _ (.head _) bB rfl).2.2
  have hHc := (hlv _ (.tail _ (.head _)) bH rfl).2.2
  have hPc := (hlv _ (.tail _ (.tail _ (.head _))) bP rfl).2.2
  have hWc := (hlv _ (.tail _ (.tail _ (.tail _ (.head _)))) bW rfl).2.2
  obtain ⟨_, _, dblk0, hdp, hdb0, _⟩ := id htc_d
  cases hdp
  have hdC : cBid ≠ db := fun e => by rw [e, hdb0] at hc_none; cases hc_none
  let P : Nat → Prop := fun i => i < 5968 ∧ ¬ dapiCopyMod i
  have b0 : dapiBS mcp cBid cblk P := ⟨cblk, hcb, BlockMetaEq.refl _, fun _ _ => rfl⟩
  have rng : ∀ lo hi : Nat, (∀ i, P i → i < lo ∨ hi ≤ i) → ∀ i, P i → i < lo ∨ hi ≤ i := fun _ _ h => h
  have b4 : dapiBS m4 cBid cblk P := by
    have r1 := dapiBS_mmr hmut1 (fun i hi => by
      obtain ⟨_, hm⟩ := hi; show i < 96 ∨ 96 + 8 ≤ i; simp only [dapiCopyMod] at hm; omega) (dapiBS_zc hca1 b0)
    have r2 := dapiBS_mmr hmut2 (fun i hi => by
      obtain ⟨_, hm⟩ := hi; show i < 112 ∨ 112 + 8 ≤ i; simp only [dapiCopyMod] at hm; omega) (dapiBS_zc hca2 r1)
    have r3 := dapiBS_mmr hmut3 (fun i hi => by
      obtain ⟨_, hm⟩ := hi; show i < 120 ∨ 120 + 8 ≤ i; simp only [dapiCopyMod] at hm; omega) (dapiBS_zc hca3 r2)
    exact dapiBS_mmr hmut4 (fun i hi => by
      obtain ⟨_, hm⟩ := hi; show i < 16 ∨ 16 + 8 ≤ i; simp only [dapiCopyMod] at hm; omega) (dapiBS_zc hca4 r3)
  have b17 : dapiBS m17 cBid cblk P := by
    have r6 := dapiBS_eq (hmut6.2.1 cBid hdC) (dapiBS_eq (hoth5 cBid hdC) b4)
    have r7 := dapiBS_mmr hmut7 (fun i hi => by
      obtain ⟨_, hm⟩ := hi; show i < 0 ∨ 0 + 8 ≤ i; simp only [dapiCopyMod] at hm; omega) r6
    have r10 := dapiBS_eq (hoth10 cBid (Ne.symm hHc)) (dapiBS_eq (hoth9 cBid (Ne.symm hPc))
      (dapiBS_eq (hoth8 cBid (Ne.symm hWc)) r7))
    have r11 := dapiBS_mmr hmut11 (fun i hi => by
      obtain ⟨_, hm⟩ := hi; show i < 32 ∨ 32 + 8 ≤ i; simp only [dapiCopyMod] at hm; omega) r10
    have r13 := dapiBS_mmr hmut13 (fun i hi => by
      obtain ⟨_, hm⟩ := hi; show i < 5888 ∨ 5888 + 8 ≤ i; simp only [dapiCopyMod] at hm; omega)
      (dapiBS_eq (hoth12 cBid (Ne.symm hBc)) r11)
    have r14 := dapiBS_eq (hoth14 cBid (Ne.symm hBc)) r13
    have r15 := dapiBS_blk hbm15 (fun i hi hq => by
      obtain ⟨_, hm⟩ := hi; simp only [dapiCopyMod] at hm; omega) r14
    have r16 := dapiBS_blk hbm16 (fun i hi hq => by
      obtain ⟨_, hm⟩ := hi; simp only [dapiCopyMod] at hm; omega) r15
    exact dapiBS_blk hbm17 (fun i hi hq => by
      obtain ⟨_, hm⟩ := hi; simp only [dapiCopyMod] at hm; omega) r16
  obtain ⟨cb17, hcb17, hm17, hby17⟩ := b17
  exact ⟨cb17, hcb17, hm17, fun i hi hn => (hby17 i ⟨hi, hn⟩).trans (hcby stblk hstb i hi)⟩

def DCopyCoreZ {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (_userExt : ExtHandler) : Prop :=
  ∀ (mc : Mem) (os : OSState) (db : BlockId) (doff : Int64) (sb : BlockId) (soff : Int64)
    (dw : DeflateWitness) (cBid : BlockId) (cblk : Block) (mcp : Mem) (wsize hsize lit : Nat)
    (rvW rvP rvH rvB : Val) (a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 : Mem) (bW bP bH bB : BlockId) (cnt pOutOff : Nat),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    TypedCell prog.tags mc (.ptr db doff) (.structTy "z_stream_s") →
    (m0.blocks db).isNone = true → db ≠ os0.errnoBlk →
    TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw →
    ((∃ dt, readIntField? prog.tags mc (.ptr sb soff) "z_stream_s" "data_type" = some dt) ∧
      DeflateRestSlack prog.tags mc dw) → sb ∉ dw.ownedList →
    HeapBlocksFreshFromLib m0 os0 dw.ownedList → Zlib.Spec.DisjointByteRanges db doff 112 sb soff 112 → db ∉ dw.ownedList →
    mc.blocks cBid = none → mc.nextBlock ≤ cBid → mc.nextBlock ≤ mcp.nextBlock →
    (∀ x, x ≠ cBid → mcp.blocks x = mc.blocks x) →
    mcp.blocks cBid = some cblk → cblk.kind = .heap → cblk.perm = .rw → 5968 ≤ cblk.size →
    cblk.align = 16 → cblk.baseAddr.toNat % 16 = 0 →
    (∀ stblk, mc.blocks dw.stBid = some stblk → ∀ i < 5968, cblk.bytes i = stblk.bytes i) →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some lit →
    ZcallocPost mcp (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvW a1 →
    MemMutRange a1 m1 cBid ((0 : Int64).toInt.toNat + (dcFd "window").off)
      ((0 : Int64).toInt.toNat + (dcFd "window").off + (dcFd "window").sz) →
    ZcallocPost m1 (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvP a2 →
    MemMutRange a2 m2 cBid ((0 : Int64).toInt.toNat + (dcFd "prev").off)
      ((0 : Int64).toInt.toNat + (dcFd "prev").off + (dcFd "prev").sz) →
    ZcallocPost m2 (BitVec.ofNat 32 hsize) (BitVec.ofNat 32 2) rvH a3 →
    MemMutRange a3 m3 cBid ((0 : Int64).toInt.toNat + (dcFd "head").off)
      ((0 : Int64).toInt.toNat + (dcFd "head").off + (dcFd "head").sz) →
    ZcallocPost m3 (BitVec.ofNat 32 lit) (BitVec.ofNat 32 4) rvB a4 →
    MemMutRange a4 m4 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off + (dcFd "pending_buf").sz) →
    StructAt prog.tags m4 cBid 0 internalStateSchema true (dcAllocVals wsize hsize lit rvW rvP rvH rvB) →
    rvW ≠ .null → rvP ≠ .null → rvH ≠ .null → rvB ≠ .null →
    m4.nextBlock ≤ m5.nextBlock → (∀ x, x ≠ db → m5.blocks x = m4.blocks x) →
    (∃ dblk dblk5 bytes, m4.blocks db = some dblk ∧ m4.readBytes sb soff 112 = some bytes ∧
      m5.blocks db = some dblk5 ∧ BlockWrittenAt dblk dblk5 doff bytes) →
    MemMutRange m5 m6 db (doff.toInt.toNat + 56) (doff.toInt.toNat + 56 + 8) →
    StructAt prog.tags m6 db doff zStreamSchema true (FieldVals.empty.set "state" (.ptr cBid 0)) →
    MemMutRange m6 m7 cBid ((0 : Int64).toInt.toNat + (dcFd "strm").off)
      ((0 : Int64).toInt.toNat + (dcFd "strm").off + (dcFd "strm").sz) →
    StructAt prog.tags m7 cBid 0 internalStateSchema true
      ((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)) →
    rvW = .ptr bW 0 → m7.nextBlock ≤ m8.nextBlock → (∀ x, x ≠ bW → m8.blocks x = m7.blocks x) →
    (∃ hw blkW blkW8 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "high_water" = some hw ∧
      m7.blocks bW = some blkW ∧ m7.readBytes dw.winBid 0 hw = some bytes ∧
      m8.blocks bW = some blkW8 ∧ BlockWrittenAt blkW blkW8 0 bytes) →
    rvP = .ptr bP 0 → m8.nextBlock ≤ m9.nextBlock → (∀ x, x ≠ bP → m9.blocks x = m8.blocks x) →
    (∃ ss ins, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
      (cnt = wsize ∨ (ss - ins ≤ wsize ∧ cnt = ss - ins))) →
    (∃ blkP blkP9 bytes, m8.blocks bP = some blkP ∧ m8.readBytes dw.prevBid 0 (2 * cnt) = some bytes ∧
      m9.blocks bP = some blkP9 ∧ BlockWrittenAt blkP blkP9 0 bytes) →
    rvH = .ptr bH 0 → m9.nextBlock ≤ m10.nextBlock → (∀ x, x ≠ bH → m10.blocks x = m9.blocks x) →
    (∃ blkH blkH10 bytes, m9.blocks bH = some blkH ∧ m9.readBytes dw.headBid 0 (2 * hsize) = some bytes ∧
      m10.blocks bH = some blkH10 ∧ BlockWrittenAt blkH blkH10 0 bytes) →
    rvB = .ptr bB 0 →
    readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending_out" =
      some (.ptr dw.pbufBid (Int64.ofNat pOutOff)) →
    MemMutRange m10 m11 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_out").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_out").off + (dcFd "pending_out").sz) →
    StructAt prog.tags m11 cBid 0 internalStateSchema true
      (((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))) →
    m11.nextBlock ≤ m12.nextBlock → (∀ x, x ≠ bB → m12.blocks x = m11.blocks x) →
    (∃ pend blkB blkB12 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending" = some pend ∧
      m11.blocks bB = some blkB ∧ m11.readBytes dw.pbufBid (Int64.ofNat pOutOff) pend = some bytes ∧
      m12.blocks bB = some blkB12 ∧ BlockWrittenAt blkB blkB12 (Int64.ofNat pOutOff) bytes) →
    MemMutRange m12 m13 cBid ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off + (dcFd "sym_buf").sz) →
    StructAt prog.tags m13 cBid 0 internalStateSchema true
      ((((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))).set "sym_buf" (.ptr bB (Int64.ofNat lit))) →
    m13.nextBlock ≤ m14.nextBlock → (∀ x, x ≠ bB → m14.blocks x = m13.blocks x) →
    (∃ sn blkB13 blkB14 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn ∧
      m13.blocks bB = some blkB13 ∧ m13.readBytes dw.pbufBid (Int64.ofNat lit) sn = some bytes ∧
      m14.blocks bB = some blkB14 ∧ BlockWrittenAt blkB13 blkB14 (Int64.ofNat lit) bytes) →
    Zlib.Proof.TreesBuild.BlkMut m14 m15 cBid (fun i => 2904 ≤ i ∧ i < 2904 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m15 cBid (Int64.ofNat 2904) tyr = some (.ptr cBid (Int64.ofNat 212))) →
    Zlib.Proof.TreesBuild.BlkMut m15 m16 cBid (fun i => 2928 ≤ i ∧ i < 2928 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m16 cBid (Int64.ofNat 2928) tyr = some (.ptr cBid (Int64.ofNat 2504))) →
    Zlib.Proof.TreesBuild.BlkMut m16 m17 cBid (fun i => 2952 ≤ i ∧ i < 2952 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m17 cBid (Int64.ofNat 2952) tyr = some (.ptr cBid (Int64.ofNat 2748))) →
    dapiCoreZalloc prog.tags gEnv m17 (.ptr db doff) ⟨cBid, bW, bP, bH, bB⟩ ∧
      dapiCoreZfree prog.tags gEnv m17 (.ptr db doff) ⟨cBid, bW, bP, bH, bB⟩ ∧
      dapiCoreOpaque prog.tags gEnv m17 (.ptr db doff) ⟨cBid, bW, bP, bH, bB⟩ ∧
      dapiCoreAdler prog.tags gEnv m17 (.ptr db doff) ⟨cBid, bW, bP, bH, bB⟩

def DCopyCoreStrm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (_userExt : ExtHandler) : Prop :=
  ∀ (mc : Mem) (os : OSState) (db : BlockId) (doff : Int64) (sb : BlockId) (soff : Int64)
    (dw : DeflateWitness) (cBid : BlockId) (cblk : Block) (mcp : Mem) (wsize hsize lit : Nat)
    (rvW rvP rvH rvB : Val) (a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 : Mem) (bW bP bH bB : BlockId) (cnt pOutOff : Nat),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    TypedCell prog.tags mc (.ptr db doff) (.structTy "z_stream_s") →
    (m0.blocks db).isNone = true → db ≠ os0.errnoBlk →
    TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw →
    ((∃ dt, readIntField? prog.tags mc (.ptr sb soff) "z_stream_s" "data_type" = some dt) ∧
      DeflateRestSlack prog.tags mc dw) → sb ∉ dw.ownedList →
    HeapBlocksFreshFromLib m0 os0 dw.ownedList → Zlib.Spec.DisjointByteRanges db doff 112 sb soff 112 → db ∉ dw.ownedList →
    mc.blocks cBid = none → mc.nextBlock ≤ cBid → mc.nextBlock ≤ mcp.nextBlock →
    (∀ x, x ≠ cBid → mcp.blocks x = mc.blocks x) →
    mcp.blocks cBid = some cblk → cblk.kind = .heap → cblk.perm = .rw → 5968 ≤ cblk.size →
    cblk.align = 16 → cblk.baseAddr.toNat % 16 = 0 →
    (∀ stblk, mc.blocks dw.stBid = some stblk → ∀ i < 5968, cblk.bytes i = stblk.bytes i) →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some lit →
    ZcallocPost mcp (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvW a1 →
    MemMutRange a1 m1 cBid ((0 : Int64).toInt.toNat + (dcFd "window").off)
      ((0 : Int64).toInt.toNat + (dcFd "window").off + (dcFd "window").sz) →
    ZcallocPost m1 (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvP a2 →
    MemMutRange a2 m2 cBid ((0 : Int64).toInt.toNat + (dcFd "prev").off)
      ((0 : Int64).toInt.toNat + (dcFd "prev").off + (dcFd "prev").sz) →
    ZcallocPost m2 (BitVec.ofNat 32 hsize) (BitVec.ofNat 32 2) rvH a3 →
    MemMutRange a3 m3 cBid ((0 : Int64).toInt.toNat + (dcFd "head").off)
      ((0 : Int64).toInt.toNat + (dcFd "head").off + (dcFd "head").sz) →
    ZcallocPost m3 (BitVec.ofNat 32 lit) (BitVec.ofNat 32 4) rvB a4 →
    MemMutRange a4 m4 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off + (dcFd "pending_buf").sz) →
    StructAt prog.tags m4 cBid 0 internalStateSchema true (dcAllocVals wsize hsize lit rvW rvP rvH rvB) →
    rvW ≠ .null → rvP ≠ .null → rvH ≠ .null → rvB ≠ .null →
    m4.nextBlock ≤ m5.nextBlock → (∀ x, x ≠ db → m5.blocks x = m4.blocks x) →
    (∃ dblk dblk5 bytes, m4.blocks db = some dblk ∧ m4.readBytes sb soff 112 = some bytes ∧
      m5.blocks db = some dblk5 ∧ BlockWrittenAt dblk dblk5 doff bytes) →
    MemMutRange m5 m6 db (doff.toInt.toNat + 56) (doff.toInt.toNat + 56 + 8) →
    StructAt prog.tags m6 db doff zStreamSchema true (FieldVals.empty.set "state" (.ptr cBid 0)) →
    MemMutRange m6 m7 cBid ((0 : Int64).toInt.toNat + (dcFd "strm").off)
      ((0 : Int64).toInt.toNat + (dcFd "strm").off + (dcFd "strm").sz) →
    StructAt prog.tags m7 cBid 0 internalStateSchema true
      ((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)) →
    rvW = .ptr bW 0 → m7.nextBlock ≤ m8.nextBlock → (∀ x, x ≠ bW → m8.blocks x = m7.blocks x) →
    (∃ hw blkW blkW8 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "high_water" = some hw ∧
      m7.blocks bW = some blkW ∧ m7.readBytes dw.winBid 0 hw = some bytes ∧
      m8.blocks bW = some blkW8 ∧ BlockWrittenAt blkW blkW8 0 bytes) →
    rvP = .ptr bP 0 → m8.nextBlock ≤ m9.nextBlock → (∀ x, x ≠ bP → m9.blocks x = m8.blocks x) →
    (∃ ss ins, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
      (cnt = wsize ∨ (ss - ins ≤ wsize ∧ cnt = ss - ins))) →
    (∃ blkP blkP9 bytes, m8.blocks bP = some blkP ∧ m8.readBytes dw.prevBid 0 (2 * cnt) = some bytes ∧
      m9.blocks bP = some blkP9 ∧ BlockWrittenAt blkP blkP9 0 bytes) →
    rvH = .ptr bH 0 → m9.nextBlock ≤ m10.nextBlock → (∀ x, x ≠ bH → m10.blocks x = m9.blocks x) →
    (∃ blkH blkH10 bytes, m9.blocks bH = some blkH ∧ m9.readBytes dw.headBid 0 (2 * hsize) = some bytes ∧
      m10.blocks bH = some blkH10 ∧ BlockWrittenAt blkH blkH10 0 bytes) →
    rvB = .ptr bB 0 →
    readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending_out" =
      some (.ptr dw.pbufBid (Int64.ofNat pOutOff)) →
    MemMutRange m10 m11 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_out").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_out").off + (dcFd "pending_out").sz) →
    StructAt prog.tags m11 cBid 0 internalStateSchema true
      (((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))) →
    m11.nextBlock ≤ m12.nextBlock → (∀ x, x ≠ bB → m12.blocks x = m11.blocks x) →
    (∃ pend blkB blkB12 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending" = some pend ∧
      m11.blocks bB = some blkB ∧ m11.readBytes dw.pbufBid (Int64.ofNat pOutOff) pend = some bytes ∧
      m12.blocks bB = some blkB12 ∧ BlockWrittenAt blkB blkB12 (Int64.ofNat pOutOff) bytes) →
    MemMutRange m12 m13 cBid ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off + (dcFd "sym_buf").sz) →
    StructAt prog.tags m13 cBid 0 internalStateSchema true
      ((((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))).set "sym_buf" (.ptr bB (Int64.ofNat lit))) →
    m13.nextBlock ≤ m14.nextBlock → (∀ x, x ≠ bB → m14.blocks x = m13.blocks x) →
    (∃ sn blkB13 blkB14 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn ∧
      m13.blocks bB = some blkB13 ∧ m13.readBytes dw.pbufBid (Int64.ofNat lit) sn = some bytes ∧
      m14.blocks bB = some blkB14 ∧ BlockWrittenAt blkB13 blkB14 (Int64.ofNat lit) bytes) →
    Zlib.Proof.TreesBuild.BlkMut m14 m15 cBid (fun i => 2904 ≤ i ∧ i < 2904 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m15 cBid (Int64.ofNat 2904) tyr = some (.ptr cBid (Int64.ofNat 212))) →
    Zlib.Proof.TreesBuild.BlkMut m15 m16 cBid (fun i => 2928 ≤ i ∧ i < 2928 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m16 cBid (Int64.ofNat 2928) tyr = some (.ptr cBid (Int64.ofNat 2504))) →
    Zlib.Proof.TreesBuild.BlkMut m16 m17 cBid (fun i => 2952 ≤ i ∧ i < 2952 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m17 cBid (Int64.ofNat 2952) tyr = some (.ptr cBid (Int64.ofNat 2748))) →
    dapiCoreStrm prog.tags gEnv m17 (.ptr db doff) ⟨cBid, bW, bP, bH, bB⟩

def DCopyCoreW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (_userExt : ExtHandler) : Prop :=
  ∀ (mc : Mem) (os : OSState) (db : BlockId) (doff : Int64) (sb : BlockId) (soff : Int64)
    (dw : DeflateWitness) (cBid : BlockId) (cblk : Block) (mcp : Mem) (wsize hsize lit : Nat)
    (rvW rvP rvH rvB : Val) (a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 : Mem) (bW bP bH bB : BlockId) (cnt pOutOff : Nat),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    TypedCell prog.tags mc (.ptr db doff) (.structTy "z_stream_s") →
    (m0.blocks db).isNone = true → db ≠ os0.errnoBlk →
    TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw →
    ((∃ dt, readIntField? prog.tags mc (.ptr sb soff) "z_stream_s" "data_type" = some dt) ∧
      DeflateRestSlack prog.tags mc dw) → sb ∉ dw.ownedList →
    HeapBlocksFreshFromLib m0 os0 dw.ownedList → Zlib.Spec.DisjointByteRanges db doff 112 sb soff 112 → db ∉ dw.ownedList →
    mc.blocks cBid = none → mc.nextBlock ≤ cBid → mc.nextBlock ≤ mcp.nextBlock →
    (∀ x, x ≠ cBid → mcp.blocks x = mc.blocks x) →
    mcp.blocks cBid = some cblk → cblk.kind = .heap → cblk.perm = .rw → 5968 ≤ cblk.size →
    cblk.align = 16 → cblk.baseAddr.toNat % 16 = 0 →
    (∀ stblk, mc.blocks dw.stBid = some stblk → ∀ i < 5968, cblk.bytes i = stblk.bytes i) →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some lit →
    ZcallocPost mcp (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvW a1 →
    MemMutRange a1 m1 cBid ((0 : Int64).toInt.toNat + (dcFd "window").off)
      ((0 : Int64).toInt.toNat + (dcFd "window").off + (dcFd "window").sz) →
    ZcallocPost m1 (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvP a2 →
    MemMutRange a2 m2 cBid ((0 : Int64).toInt.toNat + (dcFd "prev").off)
      ((0 : Int64).toInt.toNat + (dcFd "prev").off + (dcFd "prev").sz) →
    ZcallocPost m2 (BitVec.ofNat 32 hsize) (BitVec.ofNat 32 2) rvH a3 →
    MemMutRange a3 m3 cBid ((0 : Int64).toInt.toNat + (dcFd "head").off)
      ((0 : Int64).toInt.toNat + (dcFd "head").off + (dcFd "head").sz) →
    ZcallocPost m3 (BitVec.ofNat 32 lit) (BitVec.ofNat 32 4) rvB a4 →
    MemMutRange a4 m4 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off + (dcFd "pending_buf").sz) →
    StructAt prog.tags m4 cBid 0 internalStateSchema true (dcAllocVals wsize hsize lit rvW rvP rvH rvB) →
    rvW ≠ .null → rvP ≠ .null → rvH ≠ .null → rvB ≠ .null →
    m4.nextBlock ≤ m5.nextBlock → (∀ x, x ≠ db → m5.blocks x = m4.blocks x) →
    (∃ dblk dblk5 bytes, m4.blocks db = some dblk ∧ m4.readBytes sb soff 112 = some bytes ∧
      m5.blocks db = some dblk5 ∧ BlockWrittenAt dblk dblk5 doff bytes) →
    MemMutRange m5 m6 db (doff.toInt.toNat + 56) (doff.toInt.toNat + 56 + 8) →
    StructAt prog.tags m6 db doff zStreamSchema true (FieldVals.empty.set "state" (.ptr cBid 0)) →
    MemMutRange m6 m7 cBid ((0 : Int64).toInt.toNat + (dcFd "strm").off)
      ((0 : Int64).toInt.toNat + (dcFd "strm").off + (dcFd "strm").sz) →
    StructAt prog.tags m7 cBid 0 internalStateSchema true
      ((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)) →
    rvW = .ptr bW 0 → m7.nextBlock ≤ m8.nextBlock → (∀ x, x ≠ bW → m8.blocks x = m7.blocks x) →
    (∃ hw blkW blkW8 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "high_water" = some hw ∧
      m7.blocks bW = some blkW ∧ m7.readBytes dw.winBid 0 hw = some bytes ∧
      m8.blocks bW = some blkW8 ∧ BlockWrittenAt blkW blkW8 0 bytes) →
    rvP = .ptr bP 0 → m8.nextBlock ≤ m9.nextBlock → (∀ x, x ≠ bP → m9.blocks x = m8.blocks x) →
    (∃ ss ins, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
      (cnt = wsize ∨ (ss - ins ≤ wsize ∧ cnt = ss - ins))) →
    (∃ blkP blkP9 bytes, m8.blocks bP = some blkP ∧ m8.readBytes dw.prevBid 0 (2 * cnt) = some bytes ∧
      m9.blocks bP = some blkP9 ∧ BlockWrittenAt blkP blkP9 0 bytes) →
    rvH = .ptr bH 0 → m9.nextBlock ≤ m10.nextBlock → (∀ x, x ≠ bH → m10.blocks x = m9.blocks x) →
    (∃ blkH blkH10 bytes, m9.blocks bH = some blkH ∧ m9.readBytes dw.headBid 0 (2 * hsize) = some bytes ∧
      m10.blocks bH = some blkH10 ∧ BlockWrittenAt blkH blkH10 0 bytes) →
    rvB = .ptr bB 0 →
    readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending_out" =
      some (.ptr dw.pbufBid (Int64.ofNat pOutOff)) →
    MemMutRange m10 m11 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_out").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_out").off + (dcFd "pending_out").sz) →
    StructAt prog.tags m11 cBid 0 internalStateSchema true
      (((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))) →
    m11.nextBlock ≤ m12.nextBlock → (∀ x, x ≠ bB → m12.blocks x = m11.blocks x) →
    (∃ pend blkB blkB12 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending" = some pend ∧
      m11.blocks bB = some blkB ∧ m11.readBytes dw.pbufBid (Int64.ofNat pOutOff) pend = some bytes ∧
      m12.blocks bB = some blkB12 ∧ BlockWrittenAt blkB blkB12 (Int64.ofNat pOutOff) bytes) →
    MemMutRange m12 m13 cBid ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off + (dcFd "sym_buf").sz) →
    StructAt prog.tags m13 cBid 0 internalStateSchema true
      ((((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))).set "sym_buf" (.ptr bB (Int64.ofNat lit))) →
    m13.nextBlock ≤ m14.nextBlock → (∀ x, x ≠ bB → m14.blocks x = m13.blocks x) →
    (∃ sn blkB13 blkB14 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn ∧
      m13.blocks bB = some blkB13 ∧ m13.readBytes dw.pbufBid (Int64.ofNat lit) sn = some bytes ∧
      m14.blocks bB = some blkB14 ∧ BlockWrittenAt blkB13 blkB14 (Int64.ofNat lit) bytes) →
    Zlib.Proof.TreesBuild.BlkMut m14 m15 cBid (fun i => 2904 ≤ i ∧ i < 2904 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m15 cBid (Int64.ofNat 2904) tyr = some (.ptr cBid (Int64.ofNat 212))) →
    Zlib.Proof.TreesBuild.BlkMut m15 m16 cBid (fun i => 2928 ≤ i ∧ i < 2928 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m16 cBid (Int64.ofNat 2928) tyr = some (.ptr cBid (Int64.ofNat 2504))) →
    Zlib.Proof.TreesBuild.BlkMut m16 m17 cBid (fun i => 2952 ≤ i ∧ i < 2952 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m17 cBid (Int64.ofNat 2952) tyr = some (.ptr cBid (Int64.ofNat 2748))) →
    dapiCoreW prog.tags gEnv m17 (.ptr db doff) ⟨cBid, bW, bP, bH, bB⟩

def DCopyCorePend {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (_userExt : ExtHandler) : Prop :=
  ∀ (mc : Mem) (os : OSState) (db : BlockId) (doff : Int64) (sb : BlockId) (soff : Int64)
    (dw : DeflateWitness) (cBid : BlockId) (cblk : Block) (mcp : Mem) (wsize hsize lit : Nat)
    (rvW rvP rvH rvB : Val) (a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 : Mem) (bW bP bH bB : BlockId) (cnt pOutOff : Nat),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    TypedCell prog.tags mc (.ptr db doff) (.structTy "z_stream_s") →
    (m0.blocks db).isNone = true → db ≠ os0.errnoBlk →
    TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw →
    ((∃ dt, readIntField? prog.tags mc (.ptr sb soff) "z_stream_s" "data_type" = some dt) ∧
      DeflateRestSlack prog.tags mc dw) → sb ∉ dw.ownedList →
    HeapBlocksFreshFromLib m0 os0 dw.ownedList → Zlib.Spec.DisjointByteRanges db doff 112 sb soff 112 → db ∉ dw.ownedList →
    mc.blocks cBid = none → mc.nextBlock ≤ cBid → mc.nextBlock ≤ mcp.nextBlock →
    (∀ x, x ≠ cBid → mcp.blocks x = mc.blocks x) →
    mcp.blocks cBid = some cblk → cblk.kind = .heap → cblk.perm = .rw → 5968 ≤ cblk.size →
    cblk.align = 16 → cblk.baseAddr.toNat % 16 = 0 →
    (∀ stblk, mc.blocks dw.stBid = some stblk → ∀ i < 5968, cblk.bytes i = stblk.bytes i) →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some lit →
    ZcallocPost mcp (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvW a1 →
    MemMutRange a1 m1 cBid ((0 : Int64).toInt.toNat + (dcFd "window").off)
      ((0 : Int64).toInt.toNat + (dcFd "window").off + (dcFd "window").sz) →
    ZcallocPost m1 (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvP a2 →
    MemMutRange a2 m2 cBid ((0 : Int64).toInt.toNat + (dcFd "prev").off)
      ((0 : Int64).toInt.toNat + (dcFd "prev").off + (dcFd "prev").sz) →
    ZcallocPost m2 (BitVec.ofNat 32 hsize) (BitVec.ofNat 32 2) rvH a3 →
    MemMutRange a3 m3 cBid ((0 : Int64).toInt.toNat + (dcFd "head").off)
      ((0 : Int64).toInt.toNat + (dcFd "head").off + (dcFd "head").sz) →
    ZcallocPost m3 (BitVec.ofNat 32 lit) (BitVec.ofNat 32 4) rvB a4 →
    MemMutRange a4 m4 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off + (dcFd "pending_buf").sz) →
    StructAt prog.tags m4 cBid 0 internalStateSchema true (dcAllocVals wsize hsize lit rvW rvP rvH rvB) →
    rvW ≠ .null → rvP ≠ .null → rvH ≠ .null → rvB ≠ .null →
    m4.nextBlock ≤ m5.nextBlock → (∀ x, x ≠ db → m5.blocks x = m4.blocks x) →
    (∃ dblk dblk5 bytes, m4.blocks db = some dblk ∧ m4.readBytes sb soff 112 = some bytes ∧
      m5.blocks db = some dblk5 ∧ BlockWrittenAt dblk dblk5 doff bytes) →
    MemMutRange m5 m6 db (doff.toInt.toNat + 56) (doff.toInt.toNat + 56 + 8) →
    StructAt prog.tags m6 db doff zStreamSchema true (FieldVals.empty.set "state" (.ptr cBid 0)) →
    MemMutRange m6 m7 cBid ((0 : Int64).toInt.toNat + (dcFd "strm").off)
      ((0 : Int64).toInt.toNat + (dcFd "strm").off + (dcFd "strm").sz) →
    StructAt prog.tags m7 cBid 0 internalStateSchema true
      ((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)) →
    rvW = .ptr bW 0 → m7.nextBlock ≤ m8.nextBlock → (∀ x, x ≠ bW → m8.blocks x = m7.blocks x) →
    (∃ hw blkW blkW8 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "high_water" = some hw ∧
      m7.blocks bW = some blkW ∧ m7.readBytes dw.winBid 0 hw = some bytes ∧
      m8.blocks bW = some blkW8 ∧ BlockWrittenAt blkW blkW8 0 bytes) →
    rvP = .ptr bP 0 → m8.nextBlock ≤ m9.nextBlock → (∀ x, x ≠ bP → m9.blocks x = m8.blocks x) →
    (∃ ss ins, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
      (cnt = wsize ∨ (ss - ins ≤ wsize ∧ cnt = ss - ins))) →
    (∃ blkP blkP9 bytes, m8.blocks bP = some blkP ∧ m8.readBytes dw.prevBid 0 (2 * cnt) = some bytes ∧
      m9.blocks bP = some blkP9 ∧ BlockWrittenAt blkP blkP9 0 bytes) →
    rvH = .ptr bH 0 → m9.nextBlock ≤ m10.nextBlock → (∀ x, x ≠ bH → m10.blocks x = m9.blocks x) →
    (∃ blkH blkH10 bytes, m9.blocks bH = some blkH ∧ m9.readBytes dw.headBid 0 (2 * hsize) = some bytes ∧
      m10.blocks bH = some blkH10 ∧ BlockWrittenAt blkH blkH10 0 bytes) →
    rvB = .ptr bB 0 →
    readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending_out" =
      some (.ptr dw.pbufBid (Int64.ofNat pOutOff)) →
    MemMutRange m10 m11 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_out").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_out").off + (dcFd "pending_out").sz) →
    StructAt prog.tags m11 cBid 0 internalStateSchema true
      (((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))) →
    m11.nextBlock ≤ m12.nextBlock → (∀ x, x ≠ bB → m12.blocks x = m11.blocks x) →
    (∃ pend blkB blkB12 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending" = some pend ∧
      m11.blocks bB = some blkB ∧ m11.readBytes dw.pbufBid (Int64.ofNat pOutOff) pend = some bytes ∧
      m12.blocks bB = some blkB12 ∧ BlockWrittenAt blkB blkB12 (Int64.ofNat pOutOff) bytes) →
    MemMutRange m12 m13 cBid ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off + (dcFd "sym_buf").sz) →
    StructAt prog.tags m13 cBid 0 internalStateSchema true
      ((((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))).set "sym_buf" (.ptr bB (Int64.ofNat lit))) →
    m13.nextBlock ≤ m14.nextBlock → (∀ x, x ≠ bB → m14.blocks x = m13.blocks x) →
    (∃ sn blkB13 blkB14 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn ∧
      m13.blocks bB = some blkB13 ∧ m13.readBytes dw.pbufBid (Int64.ofNat lit) sn = some bytes ∧
      m14.blocks bB = some blkB14 ∧ BlockWrittenAt blkB13 blkB14 (Int64.ofNat lit) bytes) →
    Zlib.Proof.TreesBuild.BlkMut m14 m15 cBid (fun i => 2904 ≤ i ∧ i < 2904 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m15 cBid (Int64.ofNat 2904) tyr = some (.ptr cBid (Int64.ofNat 212))) →
    Zlib.Proof.TreesBuild.BlkMut m15 m16 cBid (fun i => 2928 ≤ i ∧ i < 2928 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m16 cBid (Int64.ofNat 2928) tyr = some (.ptr cBid (Int64.ofNat 2504))) →
    Zlib.Proof.TreesBuild.BlkMut m16 m17 cBid (fun i => 2952 ≤ i ∧ i < 2952 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m17 cBid (Int64.ofNat 2952) tyr = some (.ptr cBid (Int64.ofNat 2748))) →
    dapiCorePend prog.tags gEnv m17 (.ptr db doff) ⟨cBid, bW, bP, bH, bB⟩

def DCopyCoreDesc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (_userExt : ExtHandler) : Prop :=
  ∀ (mc : Mem) (os : OSState) (db : BlockId) (doff : Int64) (sb : BlockId) (soff : Int64)
    (dw : DeflateWitness) (cBid : BlockId) (cblk : Block) (mcp : Mem) (wsize hsize lit : Nat)
    (rvW rvP rvH rvB : Val) (a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 : Mem) (bW bP bH bB : BlockId) (cnt pOutOff : Nat),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    TypedCell prog.tags mc (.ptr db doff) (.structTy "z_stream_s") →
    (m0.blocks db).isNone = true → db ≠ os0.errnoBlk →
    TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw →
    ((∃ dt, readIntField? prog.tags mc (.ptr sb soff) "z_stream_s" "data_type" = some dt) ∧
      DeflateRestSlack prog.tags mc dw) → sb ∉ dw.ownedList →
    HeapBlocksFreshFromLib m0 os0 dw.ownedList → Zlib.Spec.DisjointByteRanges db doff 112 sb soff 112 → db ∉ dw.ownedList →
    mc.blocks cBid = none → mc.nextBlock ≤ cBid → mc.nextBlock ≤ mcp.nextBlock →
    (∀ x, x ≠ cBid → mcp.blocks x = mc.blocks x) →
    mcp.blocks cBid = some cblk → cblk.kind = .heap → cblk.perm = .rw → 5968 ≤ cblk.size →
    cblk.align = 16 → cblk.baseAddr.toNat % 16 = 0 →
    (∀ stblk, mc.blocks dw.stBid = some stblk → ∀ i < 5968, cblk.bytes i = stblk.bytes i) →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some lit →
    ZcallocPost mcp (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvW a1 →
    MemMutRange a1 m1 cBid ((0 : Int64).toInt.toNat + (dcFd "window").off)
      ((0 : Int64).toInt.toNat + (dcFd "window").off + (dcFd "window").sz) →
    ZcallocPost m1 (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvP a2 →
    MemMutRange a2 m2 cBid ((0 : Int64).toInt.toNat + (dcFd "prev").off)
      ((0 : Int64).toInt.toNat + (dcFd "prev").off + (dcFd "prev").sz) →
    ZcallocPost m2 (BitVec.ofNat 32 hsize) (BitVec.ofNat 32 2) rvH a3 →
    MemMutRange a3 m3 cBid ((0 : Int64).toInt.toNat + (dcFd "head").off)
      ((0 : Int64).toInt.toNat + (dcFd "head").off + (dcFd "head").sz) →
    ZcallocPost m3 (BitVec.ofNat 32 lit) (BitVec.ofNat 32 4) rvB a4 →
    MemMutRange a4 m4 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off + (dcFd "pending_buf").sz) →
    StructAt prog.tags m4 cBid 0 internalStateSchema true (dcAllocVals wsize hsize lit rvW rvP rvH rvB) →
    rvW ≠ .null → rvP ≠ .null → rvH ≠ .null → rvB ≠ .null →
    m4.nextBlock ≤ m5.nextBlock → (∀ x, x ≠ db → m5.blocks x = m4.blocks x) →
    (∃ dblk dblk5 bytes, m4.blocks db = some dblk ∧ m4.readBytes sb soff 112 = some bytes ∧
      m5.blocks db = some dblk5 ∧ BlockWrittenAt dblk dblk5 doff bytes) →
    MemMutRange m5 m6 db (doff.toInt.toNat + 56) (doff.toInt.toNat + 56 + 8) →
    StructAt prog.tags m6 db doff zStreamSchema true (FieldVals.empty.set "state" (.ptr cBid 0)) →
    MemMutRange m6 m7 cBid ((0 : Int64).toInt.toNat + (dcFd "strm").off)
      ((0 : Int64).toInt.toNat + (dcFd "strm").off + (dcFd "strm").sz) →
    StructAt prog.tags m7 cBid 0 internalStateSchema true
      ((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)) →
    rvW = .ptr bW 0 → m7.nextBlock ≤ m8.nextBlock → (∀ x, x ≠ bW → m8.blocks x = m7.blocks x) →
    (∃ hw blkW blkW8 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "high_water" = some hw ∧
      m7.blocks bW = some blkW ∧ m7.readBytes dw.winBid 0 hw = some bytes ∧
      m8.blocks bW = some blkW8 ∧ BlockWrittenAt blkW blkW8 0 bytes) →
    rvP = .ptr bP 0 → m8.nextBlock ≤ m9.nextBlock → (∀ x, x ≠ bP → m9.blocks x = m8.blocks x) →
    (∃ ss ins, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
      (cnt = wsize ∨ (ss - ins ≤ wsize ∧ cnt = ss - ins))) →
    (∃ blkP blkP9 bytes, m8.blocks bP = some blkP ∧ m8.readBytes dw.prevBid 0 (2 * cnt) = some bytes ∧
      m9.blocks bP = some blkP9 ∧ BlockWrittenAt blkP blkP9 0 bytes) →
    rvH = .ptr bH 0 → m9.nextBlock ≤ m10.nextBlock → (∀ x, x ≠ bH → m10.blocks x = m9.blocks x) →
    (∃ blkH blkH10 bytes, m9.blocks bH = some blkH ∧ m9.readBytes dw.headBid 0 (2 * hsize) = some bytes ∧
      m10.blocks bH = some blkH10 ∧ BlockWrittenAt blkH blkH10 0 bytes) →
    rvB = .ptr bB 0 →
    readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending_out" =
      some (.ptr dw.pbufBid (Int64.ofNat pOutOff)) →
    MemMutRange m10 m11 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_out").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_out").off + (dcFd "pending_out").sz) →
    StructAt prog.tags m11 cBid 0 internalStateSchema true
      (((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))) →
    m11.nextBlock ≤ m12.nextBlock → (∀ x, x ≠ bB → m12.blocks x = m11.blocks x) →
    (∃ pend blkB blkB12 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending" = some pend ∧
      m11.blocks bB = some blkB ∧ m11.readBytes dw.pbufBid (Int64.ofNat pOutOff) pend = some bytes ∧
      m12.blocks bB = some blkB12 ∧ BlockWrittenAt blkB blkB12 (Int64.ofNat pOutOff) bytes) →
    MemMutRange m12 m13 cBid ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off + (dcFd "sym_buf").sz) →
    StructAt prog.tags m13 cBid 0 internalStateSchema true
      ((((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))).set "sym_buf" (.ptr bB (Int64.ofNat lit))) →
    m13.nextBlock ≤ m14.nextBlock → (∀ x, x ≠ bB → m14.blocks x = m13.blocks x) →
    (∃ sn blkB13 blkB14 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn ∧
      m13.blocks bB = some blkB13 ∧ m13.readBytes dw.pbufBid (Int64.ofNat lit) sn = some bytes ∧
      m14.blocks bB = some blkB14 ∧ BlockWrittenAt blkB13 blkB14 (Int64.ofNat lit) bytes) →
    Zlib.Proof.TreesBuild.BlkMut m14 m15 cBid (fun i => 2904 ≤ i ∧ i < 2904 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m15 cBid (Int64.ofNat 2904) tyr = some (.ptr cBid (Int64.ofNat 212))) →
    Zlib.Proof.TreesBuild.BlkMut m15 m16 cBid (fun i => 2928 ≤ i ∧ i < 2928 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m16 cBid (Int64.ofNat 2928) tyr = some (.ptr cBid (Int64.ofNat 2504))) →
    Zlib.Proof.TreesBuild.BlkMut m16 m17 cBid (fun i => 2952 ≤ i ∧ i < 2952 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m17 cBid (Int64.ofNat 2952) tyr = some (.ptr cBid (Int64.ofNat 2748))) →
    dapiCoreDesc prog.tags gEnv m17 (.ptr db doff) ⟨cBid, bW, bP, bH, bB⟩

def DCopyCoreHeap {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (_userExt : ExtHandler) : Prop :=
  ∀ (mc : Mem) (os : OSState) (db : BlockId) (doff : Int64) (sb : BlockId) (soff : Int64)
    (dw : DeflateWitness) (cBid : BlockId) (cblk : Block) (mcp : Mem) (wsize hsize lit : Nat)
    (rvW rvP rvH rvB : Val) (a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 : Mem) (bW bP bH bB : BlockId) (cnt pOutOff : Nat),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    TypedCell prog.tags mc (.ptr db doff) (.structTy "z_stream_s") →
    (m0.blocks db).isNone = true → db ≠ os0.errnoBlk →
    TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw →
    ((∃ dt, readIntField? prog.tags mc (.ptr sb soff) "z_stream_s" "data_type" = some dt) ∧
      DeflateRestSlack prog.tags mc dw) → sb ∉ dw.ownedList →
    HeapBlocksFreshFromLib m0 os0 dw.ownedList → Zlib.Spec.DisjointByteRanges db doff 112 sb soff 112 → db ∉ dw.ownedList →
    mc.blocks cBid = none → mc.nextBlock ≤ cBid → mc.nextBlock ≤ mcp.nextBlock →
    (∀ x, x ≠ cBid → mcp.blocks x = mc.blocks x) →
    mcp.blocks cBid = some cblk → cblk.kind = .heap → cblk.perm = .rw → 5968 ≤ cblk.size →
    cblk.align = 16 → cblk.baseAddr.toNat % 16 = 0 →
    (∀ stblk, mc.blocks dw.stBid = some stblk → ∀ i < 5968, cblk.bytes i = stblk.bytes i) →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some lit →
    ZcallocPost mcp (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvW a1 →
    MemMutRange a1 m1 cBid ((0 : Int64).toInt.toNat + (dcFd "window").off)
      ((0 : Int64).toInt.toNat + (dcFd "window").off + (dcFd "window").sz) →
    ZcallocPost m1 (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvP a2 →
    MemMutRange a2 m2 cBid ((0 : Int64).toInt.toNat + (dcFd "prev").off)
      ((0 : Int64).toInt.toNat + (dcFd "prev").off + (dcFd "prev").sz) →
    ZcallocPost m2 (BitVec.ofNat 32 hsize) (BitVec.ofNat 32 2) rvH a3 →
    MemMutRange a3 m3 cBid ((0 : Int64).toInt.toNat + (dcFd "head").off)
      ((0 : Int64).toInt.toNat + (dcFd "head").off + (dcFd "head").sz) →
    ZcallocPost m3 (BitVec.ofNat 32 lit) (BitVec.ofNat 32 4) rvB a4 →
    MemMutRange a4 m4 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off + (dcFd "pending_buf").sz) →
    StructAt prog.tags m4 cBid 0 internalStateSchema true (dcAllocVals wsize hsize lit rvW rvP rvH rvB) →
    rvW ≠ .null → rvP ≠ .null → rvH ≠ .null → rvB ≠ .null →
    m4.nextBlock ≤ m5.nextBlock → (∀ x, x ≠ db → m5.blocks x = m4.blocks x) →
    (∃ dblk dblk5 bytes, m4.blocks db = some dblk ∧ m4.readBytes sb soff 112 = some bytes ∧
      m5.blocks db = some dblk5 ∧ BlockWrittenAt dblk dblk5 doff bytes) →
    MemMutRange m5 m6 db (doff.toInt.toNat + 56) (doff.toInt.toNat + 56 + 8) →
    StructAt prog.tags m6 db doff zStreamSchema true (FieldVals.empty.set "state" (.ptr cBid 0)) →
    MemMutRange m6 m7 cBid ((0 : Int64).toInt.toNat + (dcFd "strm").off)
      ((0 : Int64).toInt.toNat + (dcFd "strm").off + (dcFd "strm").sz) →
    StructAt prog.tags m7 cBid 0 internalStateSchema true
      ((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)) →
    rvW = .ptr bW 0 → m7.nextBlock ≤ m8.nextBlock → (∀ x, x ≠ bW → m8.blocks x = m7.blocks x) →
    (∃ hw blkW blkW8 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "high_water" = some hw ∧
      m7.blocks bW = some blkW ∧ m7.readBytes dw.winBid 0 hw = some bytes ∧
      m8.blocks bW = some blkW8 ∧ BlockWrittenAt blkW blkW8 0 bytes) →
    rvP = .ptr bP 0 → m8.nextBlock ≤ m9.nextBlock → (∀ x, x ≠ bP → m9.blocks x = m8.blocks x) →
    (∃ ss ins, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
      (cnt = wsize ∨ (ss - ins ≤ wsize ∧ cnt = ss - ins))) →
    (∃ blkP blkP9 bytes, m8.blocks bP = some blkP ∧ m8.readBytes dw.prevBid 0 (2 * cnt) = some bytes ∧
      m9.blocks bP = some blkP9 ∧ BlockWrittenAt blkP blkP9 0 bytes) →
    rvH = .ptr bH 0 → m9.nextBlock ≤ m10.nextBlock → (∀ x, x ≠ bH → m10.blocks x = m9.blocks x) →
    (∃ blkH blkH10 bytes, m9.blocks bH = some blkH ∧ m9.readBytes dw.headBid 0 (2 * hsize) = some bytes ∧
      m10.blocks bH = some blkH10 ∧ BlockWrittenAt blkH blkH10 0 bytes) →
    rvB = .ptr bB 0 →
    readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending_out" =
      some (.ptr dw.pbufBid (Int64.ofNat pOutOff)) →
    MemMutRange m10 m11 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_out").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_out").off + (dcFd "pending_out").sz) →
    StructAt prog.tags m11 cBid 0 internalStateSchema true
      (((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))) →
    m11.nextBlock ≤ m12.nextBlock → (∀ x, x ≠ bB → m12.blocks x = m11.blocks x) →
    (∃ pend blkB blkB12 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending" = some pend ∧
      m11.blocks bB = some blkB ∧ m11.readBytes dw.pbufBid (Int64.ofNat pOutOff) pend = some bytes ∧
      m12.blocks bB = some blkB12 ∧ BlockWrittenAt blkB blkB12 (Int64.ofNat pOutOff) bytes) →
    MemMutRange m12 m13 cBid ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off + (dcFd "sym_buf").sz) →
    StructAt prog.tags m13 cBid 0 internalStateSchema true
      ((((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))).set "sym_buf" (.ptr bB (Int64.ofNat lit))) →
    m13.nextBlock ≤ m14.nextBlock → (∀ x, x ≠ bB → m14.blocks x = m13.blocks x) →
    (∃ sn blkB13 blkB14 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn ∧
      m13.blocks bB = some blkB13 ∧ m13.readBytes dw.pbufBid (Int64.ofNat lit) sn = some bytes ∧
      m14.blocks bB = some blkB14 ∧ BlockWrittenAt blkB13 blkB14 (Int64.ofNat lit) bytes) →
    Zlib.Proof.TreesBuild.BlkMut m14 m15 cBid (fun i => 2904 ≤ i ∧ i < 2904 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m15 cBid (Int64.ofNat 2904) tyr = some (.ptr cBid (Int64.ofNat 212))) →
    Zlib.Proof.TreesBuild.BlkMut m15 m16 cBid (fun i => 2928 ≤ i ∧ i < 2928 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m16 cBid (Int64.ofNat 2928) tyr = some (.ptr cBid (Int64.ofNat 2504))) →
    Zlib.Proof.TreesBuild.BlkMut m16 m17 cBid (fun i => 2952 ≤ i ∧ i < 2952 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m17 cBid (Int64.ofNat 2952) tyr = some (.ptr cBid (Int64.ofNat 2748))) →
    dapiCoreHeap prog.tags gEnv m17 (.ptr db doff) ⟨cBid, bW, bP, bH, bB⟩

def DCopyCoreChain {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (_userExt : ExtHandler) : Prop :=
  ∀ (mc : Mem) (os : OSState) (db : BlockId) (doff : Int64) (sb : BlockId) (soff : Int64)
    (dw : DeflateWitness) (cBid : BlockId) (cblk : Block) (mcp : Mem) (wsize hsize lit : Nat)
    (rvW rvP rvH rvB : Val) (a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 : Mem) (bW bP bH bB : BlockId) (cnt pOutOff : Nat),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    TypedCell prog.tags mc (.ptr db doff) (.structTy "z_stream_s") →
    (m0.blocks db).isNone = true → db ≠ os0.errnoBlk →
    TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw →
    ((∃ dt, readIntField? prog.tags mc (.ptr sb soff) "z_stream_s" "data_type" = some dt) ∧
      DeflateRestSlack prog.tags mc dw) → sb ∉ dw.ownedList →
    HeapBlocksFreshFromLib m0 os0 dw.ownedList → Zlib.Spec.DisjointByteRanges db doff 112 sb soff 112 → db ∉ dw.ownedList →
    mc.blocks cBid = none → mc.nextBlock ≤ cBid → mc.nextBlock ≤ mcp.nextBlock →
    (∀ x, x ≠ cBid → mcp.blocks x = mc.blocks x) →
    mcp.blocks cBid = some cblk → cblk.kind = .heap → cblk.perm = .rw → 5968 ≤ cblk.size →
    cblk.align = 16 → cblk.baseAddr.toNat % 16 = 0 →
    (∀ stblk, mc.blocks dw.stBid = some stblk → ∀ i < 5968, cblk.bytes i = stblk.bytes i) →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some lit →
    ZcallocPost mcp (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvW a1 →
    MemMutRange a1 m1 cBid ((0 : Int64).toInt.toNat + (dcFd "window").off)
      ((0 : Int64).toInt.toNat + (dcFd "window").off + (dcFd "window").sz) →
    ZcallocPost m1 (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvP a2 →
    MemMutRange a2 m2 cBid ((0 : Int64).toInt.toNat + (dcFd "prev").off)
      ((0 : Int64).toInt.toNat + (dcFd "prev").off + (dcFd "prev").sz) →
    ZcallocPost m2 (BitVec.ofNat 32 hsize) (BitVec.ofNat 32 2) rvH a3 →
    MemMutRange a3 m3 cBid ((0 : Int64).toInt.toNat + (dcFd "head").off)
      ((0 : Int64).toInt.toNat + (dcFd "head").off + (dcFd "head").sz) →
    ZcallocPost m3 (BitVec.ofNat 32 lit) (BitVec.ofNat 32 4) rvB a4 →
    MemMutRange a4 m4 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off + (dcFd "pending_buf").sz) →
    StructAt prog.tags m4 cBid 0 internalStateSchema true (dcAllocVals wsize hsize lit rvW rvP rvH rvB) →
    rvW ≠ .null → rvP ≠ .null → rvH ≠ .null → rvB ≠ .null →
    m4.nextBlock ≤ m5.nextBlock → (∀ x, x ≠ db → m5.blocks x = m4.blocks x) →
    (∃ dblk dblk5 bytes, m4.blocks db = some dblk ∧ m4.readBytes sb soff 112 = some bytes ∧
      m5.blocks db = some dblk5 ∧ BlockWrittenAt dblk dblk5 doff bytes) →
    MemMutRange m5 m6 db (doff.toInt.toNat + 56) (doff.toInt.toNat + 56 + 8) →
    StructAt prog.tags m6 db doff zStreamSchema true (FieldVals.empty.set "state" (.ptr cBid 0)) →
    MemMutRange m6 m7 cBid ((0 : Int64).toInt.toNat + (dcFd "strm").off)
      ((0 : Int64).toInt.toNat + (dcFd "strm").off + (dcFd "strm").sz) →
    StructAt prog.tags m7 cBid 0 internalStateSchema true
      ((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)) →
    rvW = .ptr bW 0 → m7.nextBlock ≤ m8.nextBlock → (∀ x, x ≠ bW → m8.blocks x = m7.blocks x) →
    (∃ hw blkW blkW8 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "high_water" = some hw ∧
      m7.blocks bW = some blkW ∧ m7.readBytes dw.winBid 0 hw = some bytes ∧
      m8.blocks bW = some blkW8 ∧ BlockWrittenAt blkW blkW8 0 bytes) →
    rvP = .ptr bP 0 → m8.nextBlock ≤ m9.nextBlock → (∀ x, x ≠ bP → m9.blocks x = m8.blocks x) →
    (∃ ss ins, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
      (cnt = wsize ∨ (ss - ins ≤ wsize ∧ cnt = ss - ins))) →
    (∃ blkP blkP9 bytes, m8.blocks bP = some blkP ∧ m8.readBytes dw.prevBid 0 (2 * cnt) = some bytes ∧
      m9.blocks bP = some blkP9 ∧ BlockWrittenAt blkP blkP9 0 bytes) →
    rvH = .ptr bH 0 → m9.nextBlock ≤ m10.nextBlock → (∀ x, x ≠ bH → m10.blocks x = m9.blocks x) →
    (∃ blkH blkH10 bytes, m9.blocks bH = some blkH ∧ m9.readBytes dw.headBid 0 (2 * hsize) = some bytes ∧
      m10.blocks bH = some blkH10 ∧ BlockWrittenAt blkH blkH10 0 bytes) →
    rvB = .ptr bB 0 →
    readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending_out" =
      some (.ptr dw.pbufBid (Int64.ofNat pOutOff)) →
    MemMutRange m10 m11 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_out").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_out").off + (dcFd "pending_out").sz) →
    StructAt prog.tags m11 cBid 0 internalStateSchema true
      (((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))) →
    m11.nextBlock ≤ m12.nextBlock → (∀ x, x ≠ bB → m12.blocks x = m11.blocks x) →
    (∃ pend blkB blkB12 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending" = some pend ∧
      m11.blocks bB = some blkB ∧ m11.readBytes dw.pbufBid (Int64.ofNat pOutOff) pend = some bytes ∧
      m12.blocks bB = some blkB12 ∧ BlockWrittenAt blkB blkB12 (Int64.ofNat pOutOff) bytes) →
    MemMutRange m12 m13 cBid ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off + (dcFd "sym_buf").sz) →
    StructAt prog.tags m13 cBid 0 internalStateSchema true
      ((((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))).set "sym_buf" (.ptr bB (Int64.ofNat lit))) →
    m13.nextBlock ≤ m14.nextBlock → (∀ x, x ≠ bB → m14.blocks x = m13.blocks x) →
    (∃ sn blkB13 blkB14 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn ∧
      m13.blocks bB = some blkB13 ∧ m13.readBytes dw.pbufBid (Int64.ofNat lit) sn = some bytes ∧
      m14.blocks bB = some blkB14 ∧ BlockWrittenAt blkB13 blkB14 (Int64.ofNat lit) bytes) →
    Zlib.Proof.TreesBuild.BlkMut m14 m15 cBid (fun i => 2904 ≤ i ∧ i < 2904 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m15 cBid (Int64.ofNat 2904) tyr = some (.ptr cBid (Int64.ofNat 212))) →
    Zlib.Proof.TreesBuild.BlkMut m15 m16 cBid (fun i => 2928 ≤ i ∧ i < 2928 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m16 cBid (Int64.ofNat 2928) tyr = some (.ptr cBid (Int64.ofNat 2504))) →
    Zlib.Proof.TreesBuild.BlkMut m16 m17 cBid (fun i => 2952 ≤ i ∧ i < 2952 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m17 cBid (Int64.ofNat 2952) tyr = some (.ptr cBid (Int64.ofNat 2748))) →
    dapiCoreChain prog.tags gEnv m17 (.ptr db doff) ⟨cBid, bW, bP, bH, bB⟩

def DCopyCoreSym {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (_userExt : ExtHandler) : Prop :=
  ∀ (mc : Mem) (os : OSState) (db : BlockId) (doff : Int64) (sb : BlockId) (soff : Int64)
    (dw : DeflateWitness) (cBid : BlockId) (cblk : Block) (mcp : Mem) (wsize hsize lit : Nat)
    (rvW rvP rvH rvB : Val) (a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 : Mem) (bW bP bH bB : BlockId) (cnt pOutOff : Nat),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    TypedCell prog.tags mc (.ptr db doff) (.structTy "z_stream_s") →
    (m0.blocks db).isNone = true → db ≠ os0.errnoBlk →
    TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw →
    ((∃ dt, readIntField? prog.tags mc (.ptr sb soff) "z_stream_s" "data_type" = some dt) ∧
      DeflateRestSlack prog.tags mc dw) → sb ∉ dw.ownedList →
    HeapBlocksFreshFromLib m0 os0 dw.ownedList → Zlib.Spec.DisjointByteRanges db doff 112 sb soff 112 → db ∉ dw.ownedList →
    mc.blocks cBid = none → mc.nextBlock ≤ cBid → mc.nextBlock ≤ mcp.nextBlock →
    (∀ x, x ≠ cBid → mcp.blocks x = mc.blocks x) →
    mcp.blocks cBid = some cblk → cblk.kind = .heap → cblk.perm = .rw → 5968 ≤ cblk.size →
    cblk.align = 16 → cblk.baseAddr.toNat % 16 = 0 →
    (∀ stblk, mc.blocks dw.stBid = some stblk → ∀ i < 5968, cblk.bytes i = stblk.bytes i) →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some lit →
    ZcallocPost mcp (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvW a1 →
    MemMutRange a1 m1 cBid ((0 : Int64).toInt.toNat + (dcFd "window").off)
      ((0 : Int64).toInt.toNat + (dcFd "window").off + (dcFd "window").sz) →
    ZcallocPost m1 (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvP a2 →
    MemMutRange a2 m2 cBid ((0 : Int64).toInt.toNat + (dcFd "prev").off)
      ((0 : Int64).toInt.toNat + (dcFd "prev").off + (dcFd "prev").sz) →
    ZcallocPost m2 (BitVec.ofNat 32 hsize) (BitVec.ofNat 32 2) rvH a3 →
    MemMutRange a3 m3 cBid ((0 : Int64).toInt.toNat + (dcFd "head").off)
      ((0 : Int64).toInt.toNat + (dcFd "head").off + (dcFd "head").sz) →
    ZcallocPost m3 (BitVec.ofNat 32 lit) (BitVec.ofNat 32 4) rvB a4 →
    MemMutRange a4 m4 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off + (dcFd "pending_buf").sz) →
    StructAt prog.tags m4 cBid 0 internalStateSchema true (dcAllocVals wsize hsize lit rvW rvP rvH rvB) →
    rvW ≠ .null → rvP ≠ .null → rvH ≠ .null → rvB ≠ .null →
    m4.nextBlock ≤ m5.nextBlock → (∀ x, x ≠ db → m5.blocks x = m4.blocks x) →
    (∃ dblk dblk5 bytes, m4.blocks db = some dblk ∧ m4.readBytes sb soff 112 = some bytes ∧
      m5.blocks db = some dblk5 ∧ BlockWrittenAt dblk dblk5 doff bytes) →
    MemMutRange m5 m6 db (doff.toInt.toNat + 56) (doff.toInt.toNat + 56 + 8) →
    StructAt prog.tags m6 db doff zStreamSchema true (FieldVals.empty.set "state" (.ptr cBid 0)) →
    MemMutRange m6 m7 cBid ((0 : Int64).toInt.toNat + (dcFd "strm").off)
      ((0 : Int64).toInt.toNat + (dcFd "strm").off + (dcFd "strm").sz) →
    StructAt prog.tags m7 cBid 0 internalStateSchema true
      ((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)) →
    rvW = .ptr bW 0 → m7.nextBlock ≤ m8.nextBlock → (∀ x, x ≠ bW → m8.blocks x = m7.blocks x) →
    (∃ hw blkW blkW8 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "high_water" = some hw ∧
      m7.blocks bW = some blkW ∧ m7.readBytes dw.winBid 0 hw = some bytes ∧
      m8.blocks bW = some blkW8 ∧ BlockWrittenAt blkW blkW8 0 bytes) →
    rvP = .ptr bP 0 → m8.nextBlock ≤ m9.nextBlock → (∀ x, x ≠ bP → m9.blocks x = m8.blocks x) →
    (∃ ss ins, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
      (cnt = wsize ∨ (ss - ins ≤ wsize ∧ cnt = ss - ins))) →
    (∃ blkP blkP9 bytes, m8.blocks bP = some blkP ∧ m8.readBytes dw.prevBid 0 (2 * cnt) = some bytes ∧
      m9.blocks bP = some blkP9 ∧ BlockWrittenAt blkP blkP9 0 bytes) →
    rvH = .ptr bH 0 → m9.nextBlock ≤ m10.nextBlock → (∀ x, x ≠ bH → m10.blocks x = m9.blocks x) →
    (∃ blkH blkH10 bytes, m9.blocks bH = some blkH ∧ m9.readBytes dw.headBid 0 (2 * hsize) = some bytes ∧
      m10.blocks bH = some blkH10 ∧ BlockWrittenAt blkH blkH10 0 bytes) →
    rvB = .ptr bB 0 →
    readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending_out" =
      some (.ptr dw.pbufBid (Int64.ofNat pOutOff)) →
    MemMutRange m10 m11 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_out").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_out").off + (dcFd "pending_out").sz) →
    StructAt prog.tags m11 cBid 0 internalStateSchema true
      (((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))) →
    m11.nextBlock ≤ m12.nextBlock → (∀ x, x ≠ bB → m12.blocks x = m11.blocks x) →
    (∃ pend blkB blkB12 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending" = some pend ∧
      m11.blocks bB = some blkB ∧ m11.readBytes dw.pbufBid (Int64.ofNat pOutOff) pend = some bytes ∧
      m12.blocks bB = some blkB12 ∧ BlockWrittenAt blkB blkB12 (Int64.ofNat pOutOff) bytes) →
    MemMutRange m12 m13 cBid ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off + (dcFd "sym_buf").sz) →
    StructAt prog.tags m13 cBid 0 internalStateSchema true
      ((((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))).set "sym_buf" (.ptr bB (Int64.ofNat lit))) →
    m13.nextBlock ≤ m14.nextBlock → (∀ x, x ≠ bB → m14.blocks x = m13.blocks x) →
    (∃ sn blkB13 blkB14 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn ∧
      m13.blocks bB = some blkB13 ∧ m13.readBytes dw.pbufBid (Int64.ofNat lit) sn = some bytes ∧
      m14.blocks bB = some blkB14 ∧ BlockWrittenAt blkB13 blkB14 (Int64.ofNat lit) bytes) →
    Zlib.Proof.TreesBuild.BlkMut m14 m15 cBid (fun i => 2904 ≤ i ∧ i < 2904 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m15 cBid (Int64.ofNat 2904) tyr = some (.ptr cBid (Int64.ofNat 212))) →
    Zlib.Proof.TreesBuild.BlkMut m15 m16 cBid (fun i => 2928 ≤ i ∧ i < 2928 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m16 cBid (Int64.ofNat 2928) tyr = some (.ptr cBid (Int64.ofNat 2504))) →
    Zlib.Proof.TreesBuild.BlkMut m16 m17 cBid (fun i => 2952 ≤ i ∧ i < 2952 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m17 cBid (Int64.ofNat 2952) tyr = some (.ptr cBid (Int64.ofNat 2748))) →
    dapiCoreSym prog.tags gEnv m17 (.ptr db doff) ⟨cBid, bW, bP, bH, bB⟩

set_option maxHeartbeats 40000000 in
theorem dCopyFinalCore_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (gZ : DCopyCoreZ h userExt) (gStrm : DCopyCoreStrm h userExt) (gW : DCopyCoreW h userExt) (gPend : DCopyCorePend h userExt) (gDesc : DCopyCoreDesc h userExt) (gHeap : DCopyCoreHeap h userExt) (gChain : DCopyCoreChain h userExt) (gSym : DCopyCoreSym h userExt) :
    DCopyFinalCore h userExt := by
  intro mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  have hfe := dCopyFieldEq_holds h userExt mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  have hcbx := dCopyCb_holds h userExt mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  have hZ' := gZ mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  have hStrm' := gStrm mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  have hW' := gW mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  have hPend' := gPend mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  have hDesc' := gDesc mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  have hHeap' := gHeap mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  have hChain' := gChain mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  have hSym' := gSym mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  subst hbW hbP hbH hbB
  have hok := internalStateLayoutOK_of_init h
  have hok_s := zStreamLayoutOK_of_init h
  obtain ⟨stblk, hstb, _⟩ := hdw.1.2.1
  obtain ⟨cb17, hcb17, hm17, hby17⟩ := hcbx stblk hstb
  have hsA := Zlib.Proof.TreesCore.DeflateStateInvCore.to_structAt_empty h hdw.1
  obtain ⟨blk', hb', _, hin', hal'⟩ := hsA.cell
  rw [hstb] at hb'; cases hb'
  have hba1 : stblk.baseAddr.toNat % 8 = 0 := by
    have := hal'; simp [Mem.isAligned, show internalStateSchema.align = 8 from rfl] at this; omega
  have hsz1 : 5968 ≤ stblk.size := by
    have := (inBounds_iff.mp hin').2; simpa [show internalStateSchema.size = 5968 from rfl] using this
  have hve : ∀ (o : Nat) (k : IntKind), o + k.bytes ≤ 5968 → (∀ t < k.bytes, ¬ dapiCopyMod (o + t)) →
      Sem.readVal prog.tags m17 cBid (Int64.ofNat o) (.int k) =
        Sem.readVal prog.tags mc dw.stBid (Int64.ofNat o) (.int k) := by
    intro o k hle hnm
    have ht : (Int64.ofNat o).toInt = (o : Int) := int64_ofNat_toInt_dw (by omega)
    refine readVal_cross_block hstb hcb17 hba1 (by rw [hm17.2.2.2.2]; omega) (by rw [ht]; omega)
      (by rw [ht, sizeofTy_int]; simp; omega) (by rw [ht, sizeofTy_int, hm17.1]; simp; omega)
      (fun e n hh => by cases hh) ?_
    intro t ht2
    rw [sizeofTy_int] at ht2
    rw [ht]; simp only [Int.toNat_natCast]
    exact hby17 _ (by omega) (hnm t ht2)
  have ri : ∀ (f : String) (o z : Nat), (dcFd f).off = o → (dcFd f).sz = z →
      internalStateSchema.field? f = some (dcFd f) → (∀ e n, (dcFd f).ty.unqual ≠ .array e n) →
      (∀ i, o ≤ i → i < o + z → i < 5968 ∧ ¬ dapiCopyMod i) →
      readIntField? prog.tags m17 (.ptr cBid 0) "internal_state" f =
        readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" f := fun f o z a b c d e => by
    unfold readIntField?; rw [hfe f o z a b c d e]
  have rn : ∀ (f : String) (o z : Nat), (dcFd f).off = o → (dcFd f).sz = z →
      internalStateSchema.field? f = some (dcFd f) → (∀ e n, (dcFd f).ty.unqual ≠ .array e n) →
      (∀ i, o ≤ i → i < o + z → i < 5968 ∧ ¬ dapiCopyMod i) →
      readNatField? prog.tags m17 (.ptr cBid 0) "internal_state" f =
        readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" f := fun f o z a b c d e => by
    unfold readNatField?; rw [hfe f o z a b c d e]
  -- distinctness of the five fresh blocks
  have hl4 : DCLive mc m4 cBid [.ptr bB 0, .ptr bH 0, .ptr bP 0, .ptr bW 0] :=
    ((((DCLive.init hc_none hoth hcb hck).alloc hca1 hmut1).alloc hca2 hmut2).alloc hca3 hmut3).alloc hca4 hmut4
  have hlv := hl4.2.2.2.1
  have hBc := (hlv _ (.head _) bB rfl).2.2
  have hHc := (hlv _ (.tail _ (.head _)) bH rfl).2.2
  have hPc := (hlv _ (.tail _ (.tail _ (.head _))) bP rfl).2.2
  have hWc := (hlv _ (.tail _ (.tail _ (.tail _ (.head _)))) bW rfl).2.2
  have hpw := hl4.2.2.2.2
  have hBH : bB ≠ bH := fun e => (List.pairwise_cons.mp hpw).1 _ (.head _) bB rfl (by rw [e])
  have hBP : bB ≠ bP := fun e => (List.pairwise_cons.mp hpw).1 _ (.tail _ (.head _)) bB rfl (by rw [e])
  have hBW : bB ≠ bW := fun e => (List.pairwise_cons.mp hpw).1 _ (.tail _ (.tail _ (.head _))) bB rfl (by rw [e])
  have hpw2 := (List.pairwise_cons.mp hpw).2
  have hHP : bH ≠ bP := fun e => (List.pairwise_cons.mp hpw2).1 _ (.head _) bH rfl (by rw [e])
  have hHW : bH ≠ bW := fun e => (List.pairwise_cons.mp hpw2).1 _ (.tail _ (.head _)) bH rfl (by rw [e])
  have hPW : bP ≠ bW := fun e =>
    (List.pairwise_cons.mp (List.pairwise_cons.mp hpw2).2).1 _ (.head _) bP rfl (by rw [e])
  refine dapiCore_intro ?_ ?_ ?_ hZ'.1 hZ'.2.1 hZ'.2.2.1 hZ'.2.2.2 hStrm' ?_ ?_ ?_ ?_ hW' hPend' hDesc' hHeap'
    ?_ ?_ ?_ ?_ ?_ hChain' hSym'
  · -- Nodup
    show [cBid, bW, bP, bH, bB].Nodup
    simp only [List.nodup_cons, List.mem_cons, or_false, not_or, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨Ne.symm hWc, Ne.symm hPc, Ne.symm hHc, Ne.symm hBc⟩, ⟨Ne.symm hPW, Ne.symm hHW, Ne.symm hBW⟩,
      ⟨Ne.symm hHP, Ne.symm hBP⟩, Ne.symm hBH⟩
  · -- HeapRw
    exact ⟨cb17, hcb17, hm17.2.2.2.1.trans hck, hm17.2.2.1.trans hcp, by rw [hm17.1]; exact hcsz,
      by rw [hm17.2.1, hcal]; decide⟩
  · -- dest->state
    obtain ⟨dblk, dblk5, bytes, _, _, hd5, _⟩ := hdbytes
    have hdC : cBid ≠ db := fun e => by
      obtain ⟨_, _, dblk0, hdp, hdb0, _⟩ := htc_d; cases hdp; rw [← e, hc_none] at hdb0; cases hdb0
    have hne_db : ∀ x, mc.blocks x = none → x ≠ db := fun x hx e => by
      obtain ⟨_, _, dblk0, hdp, hdb0, _⟩ := htc_d; cases hdp; rw [← e, hx] at hdb0; cases hdb0
    have hdW := hne_db _ (hlv _ (.tail _ (.tail _ (.tail _ (.head _)))) bW rfl).2.1
    have hdP := hne_db _ (hlv _ (.tail _ (.tail _ (.head _))) bP rfl).2.1
    have hdH := hne_db _ (hlv _ (.tail _ (.head _)) bH rfl).2.1
    have hdB := hne_db _ (hlv _ (.head _) bB rfl).2.1
    have hdb17 : m17.blocks db = m6.blocks db := by
      rw [hbm17.otherEq db (Ne.symm hdC), hbm16.otherEq db (Ne.symm hdC), hbm15.otherEq db (Ne.symm hdC),
        hoth14 db (Ne.symm hdB), hmut13.2.1 db (Ne.symm hdC), hoth12 db (Ne.symm hdB), hmut11.2.1 db (Ne.symm hdC),
        hoth10 db (Ne.symm hdH), hoth9 db (Ne.symm hdP), hoth8 db (Ne.symm hdW), hmut7.2.1 db (Ne.symm hdC)]
    have hrv := hsD6.readField (fld := "state") (fd := ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩)
      rfl rfl
    have hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "state" =
        some (56, .ptr (.structTy "internal_state")) := by
      have hf : zStreamSchema.field? "state" = some ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩ := rfl
      exact hok_s.fieldLayoutSome _ (StructSchema.field?_mem hf).1
    show readField? prog.tags m17 (.ptr db doff) "z_stream_s" "state" = some (.ptr cBid 0)
    unfold readField?; rw [hfl]; dsimp only [bind, Option.bind]
    rw [readVal_eq_of_blocks_eq prog.tags hdb17]; exact hrv
  · -- status
    obtain ⟨st, hst, hmem⟩ := hdw.1.2.2.2.2.2.2.2.2.1
    exact ⟨st, (ri "status" 8 4 rfl rfl rfl (fun e n h => by cases h)
      (by intro i a b; simp only [dapiCopyMod]; omega)).trans hst, hmem⟩
  · -- wrap
    obtain ⟨w, hw, hw1, hw2, hw3⟩ := hdw.1.2.2.2.2.2.2.2.2.2.1
    exact ⟨w, (ri "wrap" 48 4 rfl rfl rfl (fun e n h => by cases h)
      (by intro i a b; simp only [dapiCopyMod]; omega)).trans hw, hw1, hw2,
      fun hn => (ri "status" 8 4 rfl rfl rfl (fun e n h => by cases h)
        (by intro i a b; simp only [dapiCopyMod]; omega)).trans (hw3 hn)⟩
  · -- gzhead
    obtain ⟨g, hg, hg2⟩ := hdw.1.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨g, (hfe "gzhead" 56 8 rfl rfl rfl (fun e n h => by cases h)
      (by intro i a b; simp only [dapiCopyMod]; omega)).trans hg, hg2⟩
  · -- gzindex / method / last_flush / level / strategy
    obtain ⟨gi, me, lf, lv, sg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hdw.1.2.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨gi, me, lf, lv, sg,
      (rn "gzindex" 64 8 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans h1,
      (rn "method" 72 1 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans h2,
      h3,
      (ri "last_flush" 76 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans h4,
      (ri "level" 196 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans h5,
      h6, h7,
      (ri "strategy" 200 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans h8,
      h9, h10⟩
  · -- dyn_ltree
    intro i hi
    obtain ⟨fc, dl, h1, h2⟩ := hdw.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi
    exact ⟨fc, dl, (hve _ .u16 (by show _ + 2 ≤ _; omega)
      (fun t ht => by have : t < 2 := ht; simp only [dapiCopyMod]; omega)).trans h1,
      (hve _ .u16 (by show _ + 2 ≤ _; omega) (fun t ht => by have : t < 2 := ht; simp only [dapiCopyMod]; omega)).trans h2⟩
  · -- dyn_dtree
    intro i hi
    obtain ⟨fc, dl, h1, h2⟩ := hdw.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi
    exact ⟨fc, dl, (hve _ .u16 (by show _ + 2 ≤ _; omega)
      (fun t ht => by have : t < 2 := ht; simp only [dapiCopyMod]; omega)).trans h1,
      (hve _ .u16 (by show _ + 2 ≤ _; omega) (fun t ht => by have : t < 2 := ht; simp only [dapiCopyMod]; omega)).trans h2⟩
  · -- bl_tree
    intro i hi
    obtain ⟨fc, dl, h1, h2⟩ := hdw.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi
    exact ⟨fc, dl, (hve _ .u16 (by show _ + 2 ≤ _; omega)
      (fun t ht => by have : t < 2 := ht; simp only [dapiCopyMod]; omega)).trans h1,
      (hve _ .u16 (by show _ + 2 ≤ _; omega) (fun t ht => by have : t < 2 := ht; simp only [dapiCopyMod]; omega)).trans h2⟩
  · -- bl_count
    intro i hi
    obtain ⟨bv, h1⟩ := hdw.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi
    exact ⟨bv, (hve _ .u16 (by show _ + 2 ≤ _; omega)
      (fun t ht => by have : t < 2 := ht; simp only [dapiCopyMod]; omega)).trans h1⟩
  · -- depth
    intro i hi
    obtain ⟨bv, h1⟩ := hdw.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi
    exact ⟨bv, (hve _ .u8 (by show _ + 1 ≤ _; omega)
      (fun t ht => by have : t < 1 := ht; simp only [dapiCopyMod]; omega)).trans h1⟩

theorem deflateCopy_safe_of_groups {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (gZ : DCopyCoreZ h userExt) (gStrm : DCopyCoreStrm h userExt) (gW : DCopyCoreW h userExt) (gPend : DCopyCorePend h userExt) (gDesc : DCopyCoreDesc h userExt) (gHeap : DCopyCoreHeap h userExt) (gChain : DCopyCoreChain h userExt) (gSym : DCopyCoreSym h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateCopy_contract :=
  deflateCopy_safe_of_core h (dCopyFinalCore_of h userExt gZ gStrm gW gPend gDesc gHeap gChain gSym)
    (dCopyFinalHead_holds h userExt)

end Zlib.Proof.DeflateApi
