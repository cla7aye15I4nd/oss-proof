import Zlib.Proof.Trees.Flush.Block.Inv

/-!
# `_tr_flush_block` stage (vi): the final postcondition (`Zlib.Proof.TreesFlushBlockDone`)

`TfbDone m os dw sb soff mF` collects the facts about the final memory `mF` (after `init_block`
and, when `last`, `bi_windup`) relative to the entry memory `m`; `tfb_post_of_done` turns them
into `FrozenTrFlushBlockPost` (the `DeflateStateInv` of `mF` via `deflateStateInv_after_flush`).
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore

/-- `internal_state` fields that `TrFlushBlockPost` requires unchanged. -/
def tfbPostFields : List String :=
  ["level", "strategy", "wrap", "status", "gzhead", "gzindex", "method",
   "last_flush", "w_size", "w_bits", "w_mask", "window", "window_size", "strstart",
   "block_start", "lookahead", "match_available", "match_length", "prev_length",
   "match_start", "prev_match", "insert", "slid", "high_water", "pending_out",
   "pending_buf", "pending_buf_size", "sym_buf", "lit_bufsize", "sym_end", "strm",
   "head", "prev", "ins_h", "hash_size", "hash_bits", "hash_mask", "hash_shift"]

/-- `z_stream_s` fields unchanged by `_tr_flush_block` (everything but `data_type`). -/
def tfbStrmFields : List String :=
  ["state", "zalloc", "zfree", "opaque", "adler",
   "next_in", "avail_in", "total_in", "next_out", "avail_out", "total_out", "msg"]

def tfbDescOffs : List Nat := [2904, 2920, 2928, 2944, 2952, 2968]

/-- Facts about the final memory `mF` relative to the entry memory `m`. -/
def TfbDone (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (dw : DeflateWitness) (sb : BlockId) (soff : Int64) (mF : Mem) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 mF os ∧
  (∀ s0, m.blocks dw.stBid = some s0 →
    ∃ s1, mF.blocks dw.stBid = some s1 ∧
      s1.size = s0.size ∧ s1.align = s0.align ∧ s1.perm = s0.perm ∧ s1.kind = s0.kind) ∧
  mF.blocks dw.winBid = m.blocks dw.winBid ∧
  mF.blocks dw.prevBid = m.blocks dw.prevBid ∧
  mF.blocks dw.headBid = m.blocks dw.headBid ∧
  (∀ fld ∈ tfbStrmFields,
    readField? prog.tags mF (.ptr sb soff) "z_stream_s" fld = readField? prog.tags m (.ptr sb soff) "z_stream_s" fld) ∧
  (StreamAccumulatorsInit prog.tags m (.ptr sb soff) → StreamAccumulatorsInit prog.tags mF (.ptr sb soff)) ∧
  PreservesOutsideRange m mF sb soff 112 ∧
  (∀ fld ∈ tfbPostFields,
    readField? prog.tags mF (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) ∧
  (∀ fld ∈ tfbCoreFields,
    readField? prog.tags mF (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) ∧
  (∀ off ∈ tfbDescOffs, ∀ el,
    Sem.readVal prog.tags mF dw.stBid (Int64.ofNat off) (.ptr el) =
      Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) (.ptr el)) ∧
  TfbTreeRegion prog.tags mF dw ∧ TfbPbufPart prog.tags mF dw ∧ DeflateSymTreeInv prog.tags mF dw ∧
  readNatField? prog.tags mF (.ptr dw.stBid 0) "internal_state" "matches" = some 0 ∧
  readNatField? prog.tags mF (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 ∧
  FramePreserved m mF (fun b => b = sb ∨ b = dw.stBid ∨ b = dw.pbufBid) ∧
  StackPostPreserved m mF (fun b => b = sb) ∧
  NoHeapLeak m mF (fun _ => False) ∧
  LocalEffect m mF os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
    (fun b => b = dw.stBid ∨ b = dw.pbufBid) (fun _ => False) (fun _ => False)

theorem tfb_inv_of_done {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m mF : Mem} {os : OSState} {dw : DeflateWitness} {sb : BlockId} {soff : Int64}
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hstat : ∃ st, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" = some st ∧
      113 ≤ st)
    (hlvl_or : ∀ level matches0,
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some level →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "matches" = some matches0 →
      level ≠ 0 ∨ matches0 = 0)
    (hdone : TfbDone prog gEnv m0 os0 m os dw sb soff mF) :
    DeflateStateInv prog.tags gEnv mF (.ptr sb soff) dw := by
  rcases hdone with ⟨_, hmeta, hwin, hprev, hhead, hstrm, _, _, _, hcore, hdesc,
    htree, hpbuf, hsymt, hmatch0, _, _, _, _, _⟩
  exact deflateStateInv_after_flush hinv
      (fun fld hf => hstrm fld (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [tfbStrmFields]))
      hwin hprev hhead hmeta hcore hdesc htree hpbuf hsymt hmatch0 hlvl_or hstat

theorem tfb_post_of_done {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m mF : Mem} {os : OSState} {dw : DeflateWitness} {sb : BlockId} {soff : Int64}
    {bufPtr : Val} {storedLen : BV64} {last : BV32}
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hstat : ∃ st, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" = some st ∧
      113 ≤ st)
    (hlvl_or : ∀ level matches0,
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some level →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "matches" = some matches0 →
      level ≠ 0 ∨ matches0 = 0)
    (hdone : TfbDone prog gEnv m0 os0 m os dw sb soff mF) :
    FrozenTrFlushBlockPost prog gEnv m0 os0 m os
      [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] .void mF os := by
  have hinvF := tfb_inv_of_done (m0 := m0) (os0 := os0) (os := os) hinv hstat hlvl_or hdone
  rcases hdone with ⟨hlib, hmeta, hwin, hprev, hhead, hstrm, hacc, hpor, hpost, hcore, hdesc,
    htree, hpbuf, hsymt, hmatch0, hsn0, hfp, hspp, hnhl, heff⟩
  exact ⟨⟨rfl, rfl, hlib, .ptr dw.stBid 0, bufPtr, storedLen, last, .ptr sb soff, sb, soff, dw,
    rfl, rfl, rfl, hinv, hinvF, hacc, hsn0, hpost,
    fun fld hf => hstrm fld (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tfbStrmFields]),
    hpor, hfp, hspp, hnhl⟩,
    dw, sb, soff, rfl, tfb_strm_of_inv hinv, heff⟩

end Zlib.Proof.TreesFlushBlock
