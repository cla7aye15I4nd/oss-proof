import Zlib.Proof.Deflate.Main.Init.TailVC

/-!
# `deflate()` — INIT_STATE tail assembly (`Zlib.Proof.DeflateMainInitTail`)

`DMInitRest3` from the statement lemmas (`dm_init_adler`, `dm_init_status`, `dm_init_ffp`, `dm_init_pend`) and
VC-free semantic obligations over the memory chain
`m6 →(dict pair) m7 →(adler32: ROExt) m7' →(adler write) m8 →(status := BUSY) m9 →(flush_pending) m10
 →(last_flush := −1) m11`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- The tracked `z_stream` fields across the `adler` write. -/
def dmSVF : List String := ["state", "zalloc", "zfree", "opaque", "next_out", "avail_out", "total_out", "next_in",
  "avail_in", "total_in", "msg", "data_type"]

/-- The tracked `z_stream` fields across the `adler` write. -/
def dmSV (tags : TypeEnv) (m : Mem) (sb : BlockId) (soff : Int64) : FieldVals := fun f =>
  if f ∈ dmSVF then readField? tags m (.ptr sb soff) "z_stream_s" f else none

/-- The shared premises of `DMInitRest3` (everything up to the header `putShortMSB`). -/
def DMIEnv (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m mc m3 : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (st : BlockId) (lf : Int) (dw : DeflateWitness)
    (m4 m5 : Mem) (hv : BitVec IntKind.u32.bits) (m6 : Mem) : Prop :=
  DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] ∧
  DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] ∧
  0 ≤ flush.toInt ∧ flush.toInt ≤ 5 ∧
  MemBlocksUnchanged m mc ∧ LibGlobalsOk prog gEnv m0 os0 mc os ∧
  readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr st 0) ∧
  readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" ≠ some .null ∧
  readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 ∧
  readIntField? prog.tags m (.ptr st 0) "internal_state" "last_flush" = some lf ∧
  MemMutRange mc m3 st 76 80 ∧
  readField? prog.tags m3 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 flush) ∧
  dw.stBid = st ∧ DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw ∧
  DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw ∧
  DM4St prog gEnv m0 os0 m3 m4 os sb soff st flush lf ∧
  (readField? prog.tags m4 (.ptr st 0) "internal_state" "status" ≠ some (.int .i32 (BitVec.ofInt IntKind.i32.bits 666)) ∨
    readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_in" = some 0) ∧
  DM6St prog m4 m5 st ∧ DeflateStateInv prog.tags gEnv m5 (.ptr sb soff) dw ∧
  readIntField? prog.tags m5 (.ptr st 0) "internal_state" "status" = some 42 ∧
  FrozenPutShortMSBPost prog gEnv m0 os0 m5 os [.ptr st 0, .int .u32 hv] .void m6 os

/-- The memory chain of the INIT_STATE tail up to the status write. -/
def DMIChain (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m6 m7 m7' m8 m9 : Mem) (os : OSState)
    (sb : BlockId) (soff : Int64) (st : BlockId) : Prop :=
  DMDictOut prog gEnv m0 os0 m6 m7 os st ∧ ROExt m7 m7' ∧
  (∃ bv : BitVec IntKind.u64.bits,
    StructAt prog.tags m8 sb soff zStreamSchema true ((dmSV prog.tags m7 sb soff).set "adler" (.int .u64 bv))) ∧
  MemMutRange m7' m8 sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 96 + 8) ∧
  MemMutRange m8 m9 st 8 12 ∧
  readIntField? prog.tags m9 (.ptr st 0) "internal_state" "status" = some 113

/-- The block continuation of the INIT_STATE block. -/
abbrev dmIK (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (st : BlockId) (lf : Int) (dw : DeflateWitness) : ContPost :=
  dmBlkK (kJoinOf (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) (fun s' => ∃ m6,
    DMGzPre prog gEnv m0 os0 m3 m6 os sb soff flush dw lf ∧ DeflateStateInv prog.tags gEnv m6 (.ptr sb soff) dw ∧
    s' = { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m6, os := os }))

/-- Named hypothesis (semantic): the structure facts the tail statements need, and the two exits. -/
structure DMInitSem (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop where
  /-- `strm` is a `z_stream` cell after the dictionary pair. -/
  strm : ∀ m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7,
    DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6 →
    DMDictOut prog gEnv m0 os0 m6 m7 os st → StructAt prog.tags m7 sb soff zStreamSchema true (dmSV prog.tags m7 sb soff)
  /-- the state block is an `internal_state` cell after the `adler` write. -/
  stCell : ∀ m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8,
    DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6 →
    DMDictOut prog gEnv m0 os0 m6 m7 os st → ROExt m7 m7' →
    (∃ bv : BitVec IntKind.u64.bits,
      StructAt prog.tags m8 sb soff zStreamSchema true ((dmSV prog.tags m7 sb soff).set "adler" (.int .u64 bv))) →
    MemMutRange m7' m8 sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 96 + 8) →
    StructAt prog.tags m8 st 0 internalStateSchema true FieldVals.empty
  /-- `FlushPendingPre` after `status = BUSY_STATE`. -/
  ffpPre : ∀ m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9,
    DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6 →
    DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st →
    FlushPendingPre prog gEnv m0 os0 m9 os [.ptr sb soff]
  /-- `pending` and the state cell after `flush_pending`. -/
  pend : ∀ m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10,
    DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6 →
    DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st →
    FrozenFlushPendingPost prog gEnv m0 os0 m9 os [.ptr sb soff] .void m10 os →
    ∃ p, readNatField? prog.tags m10 (.ptr st 0) "internal_state" "pending" = some p ∧
      StructAt prog.tags m10 st 0 internalStateSchema true FieldVals.empty
  /-- the `pending != 0` return (`last_flush = -1; return Z_OK`). -/
  ret : ∀ m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10 m11 p,
    DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6 →
    DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st →
    FrozenFlushPendingPost prog gEnv m0 os0 m9 os [.ptr sb soff] .void m10 os →
    readNatField? prog.tags m10 (.ptr st 0) "internal_state" "pending" = some p → p ≠ 0 →
    MemMutRange m10 m11 st 76 80 →
    readField? prog.tags m11 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
    (dmIK prog gEnv m0 os0 m3 os sb soff flush st lf dw).onReturn (.int .i32 0) m11 os
  /-- the fall-through into the gzip states (`pending == 0`). -/
  fall : ∀ m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10,
    DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6 →
    DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st →
    FrozenFlushPendingPost prog gEnv m0 os0 m9 os [.ptr sb soff] .void m10 os →
    readNatField? prog.tags m10 (.ptr st 0) "internal_state" "pending" = some 0 →
    DMGzPre prog gEnv m0 os0 m3 m10 os sb soff flush dw lf ∧ DeflateStateInv prog.tags gEnv m10 (.ptr sb soff) dw

theorem dmInitRest3_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hs : DMInitSem prog gEnv m0 os0) : DMInitRest3 h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 m4 h4 hfc
    m5 h6 hinv5 hs42 hv lfv m6 hpo m7 hd
  have E : DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6 :=
    ⟨hpre, hx, f1, f2, hmu, hlibc, hst, hno, hao, hlf, hmut, hrd, hdw, hinv, hinv3, h4, hfc, h6, hinv5, hs42, hpo⟩
  rw [show dmInitStmts.drop 8 = dmAdlerStmts ++ (dmIStatusStmts ++ (dmIFfpStmts ++ dmIPendStmts)) by rfl]
  refine vcStmtListGen_append (J := fun s' => ∃ m7' m8, ∃ bv : BitVec IntKind.u64.bits, ROExt m7 m7' ∧
      StructAt prog.tags m8 sb soff zStreamSchema true ((dmSV prog.tags m7 sb soff).set "adler" (.int .u64 bv)) ∧
      MemMutRange m7' m8 sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 96 + 8) ∧
      s' = { regs := dmRegsI sb soff flush st lf hv lfv, stack := [], mem := m8, os := os })
    (fun _ => rfl) (fun _ => rfl)
    (dm_init_adler h userExt B hv lfv (hs.strm m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 E hd)
      (fun m7' m8 bv a b c => ⟨m7', m8, bv, a, b, c, rfl⟩)) ?_
  rintro s' ⟨m7', m8, bv, hro, hs8, hm8, rfl⟩
  have hsa8 := hs.stCell m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 E hd hro ⟨bv, hs8⟩ hm8
  refine vcStmtListGen_append (J := fun s' => ∃ m9, MemMutRange m8 m9 st 8 12 ∧
      readIntField? prog.tags m9 (.ptr st 0) "internal_state" "status" = some 113 ∧
      s' = { regs := dmRegsI sb soff flush st lf hv lfv, stack := [], mem := m9, os := os })
    (fun _ => rfl) (fun _ => rfl)
    (dm_init_status h userExt B hv lfv hsa8 (fun m9 a b => ⟨m9, a, b, rfl⟩)) ?_
  rintro s' ⟨m9, hm9, hst9, rfl⟩
  have C : DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st := ⟨hd, hro, ⟨bv, hs8⟩, hm8, hm9, hst9⟩
  refine vcStmtListGen_append (J := fun s' => ∃ m10,
      FrozenFlushPendingPost prog gEnv m0 os0 m9 os [.ptr sb soff] .void m10 os ∧
      s' = { regs := dmRegsI sb soff flush st lf hv lfv, stack := [], mem := m10, os := os })
    (fun _ => rfl) (fun _ => rfl)
    (dm_init_ffp h userExt B hv lfv (hs.ffpPre m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 E C)
      (fun m10 a => ⟨m10, a, rfl⟩)) ?_
  rintro s' ⟨m10, hpo10, rfl⟩
  obtain ⟨p, hpd, hsa10⟩ := hs.pend m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10 E C hpo10
  refine dm_init_pend h userExt B hv lfv hsa10 hpd
    (fun hp0 m11 hm11 hrd11 => hs.ret m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10 m11 p E C hpo10
      hpd hp0 hm11 hrd11) (fun hp0 => ?_)
  subst hp0
  obtain ⟨hgz, hinv10⟩ := hs.fall m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10 E C hpo10 hpd
  first
    | exact ⟨m10, hgz, hinv10, rfl⟩
    | exact ⟨m10, hgz, hinv10, by simp [SymState.exitBlock, freeStack_nil, dmRegs3, dmRegsI]⟩
    | (simp only [dmBlkK, kJoinOf]; exact ⟨m10, hgz, hinv10, by simp [SymState.exitBlock, freeStack_nil, dmRegs3]⟩)

end Zlib.Proof
