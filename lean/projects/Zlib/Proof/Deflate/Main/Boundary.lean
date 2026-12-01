import Zlib.Proof.Deflate.Main.Busy

/-!
# `deflate()` — boundary predicates of the body after the INIT_STATE block (`Zlib.Proof.DeflateMainBoundary`)

See `DeflateMainMid` for the split. These definitions are the interface for the gzip-state, dispatch and trailer
parts; keep them stable.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

/-- A local effect whose footprint misses the `errno` block keeps it readable. -/
theorem dm_errno_le {m m' : Mem} {os : OSState} {mr : List (BlockId × Nat × Nat)} {S : BlockId → Prop}
    (heff : LocalEffect m m' os os mr S (fun _ => False) (fun _ => False))
    (hT : ¬ TouchesBlock mr os.errnoBlk) (hS : ¬ S os.errnoBlk) :
    ErrnoReadable m os → ErrnoReadable m' os := fun h =>
  h.congr (heff.2.2.1 _ (by obtain ⟨b, hb, _⟩ := h; simp [hb]) hT hS id)

/-- The deflate state's owned blocks are heap blocks, `errno` is a global block. -/
theorem dm_owned_ne_errno {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {strm : Val} {dw : DeflateWitness} (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hinv : DeflateStateInv prog.tags gEnv m strm dw) {b : BlockId} (hb : b ∈ dw.ownedList) : b ≠ os.errnoBlk := by
  intro e; subst e
  obtain ⟨blk, h1, hk, _⟩ := hinv.owned_heap _ hb
  obtain ⟨blk', h2, _, _, _, hk'⟩ := hlib.2.2.errnoValid
  rw [h1] at h2; cases h2; rw [hk] at hk'; cases hk'

def dmS (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits) (st : BlockId) (lf : Int) (mm : Mem)
    (os : OSState) : SymState :=
  { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := mm, os := os }

/-- Accumulated-effect predicate at a boundary (see the module doc). -/
def DMMid (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 mm : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) (lf : Int) : Prop :=
  FrozenDeflatePostC prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 (-2)) mm os ∧
  DeflateProgressG prog gEnv m3 [.ptr sb soff, .int .i32 flush] mm ∧
  DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw ∧
  DMExtra prog gEnv m0 mm [.ptr sb soff, .int .i32 flush] ∧
  readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt ∧
  (readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some 0 → lf = flush.toInt →
    flush.toInt ≠ 4 → readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "pending" = some 0 → False) ∧
  (readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 666 →
    readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "status" = some 666) ∧
  (readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "status" = some 666 →
    readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some 0) ∧
  (DeflateMain.DeflateSymRestAt prog gEnv m3 [.ptr sb soff, .int .i32 flush] m3 →
    DeflateMain.DeflateSymRestAt prog gEnv m3 [.ptr sb soff, .int .i32 flush] mm) ∧
  (ErrnoReadable m3 os → ErrnoReadable mm os)

/-- `DMMid` with the progress clause relative to the entry `last_flush` (correction 33), for the trailer entry. -/
def DMMidL (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 mm : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) (lf : Int) : Prop :=
  FrozenDeflatePostC prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 (-2)) mm os ∧
  DeflateProgressGL prog gEnv m3 [.ptr sb soff, .int .i32 flush] mm lf ∧
  DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw ∧
  DMExtra prog gEnv m0 mm [.ptr sb soff, .int .i32 flush] ∧
  readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt ∧
  (readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some 0 → lf = flush.toInt →
    flush.toInt ≠ 4 → readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "pending" = some 0 → False) ∧
  (flush.toInt ≠ 4 → readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 666 →
    readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "status" = some 666) ∧
  (readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "status" = some 666 →
    readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some 0) ∧
  (DeflateMain.DeflateSymRestAt prog gEnv m3 [.ptr sb soff, .int .i32 flush] m3 →
    DeflateMain.DeflateSymRestAt prog gEnv m3 [.ptr sb soff, .int .i32 flush] mm) ∧
  (ErrnoReadable m3 os → ErrnoReadable mm os)

/-- Lexicographic `≤` on the first three components of the emit tuple. -/
def dmLex3Le (a b : Nat × Nat × Nat × Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2.1 ≤ b.2.2.1)))

/-- No-output progress since `m3` (Z3): with no header and no output, the first three components of the emit
tuple do not grow. -/
def dmLex (prog : Prog) (m3 mm : Mem) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (dw : DeflateWitness) : Prop :=
  readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
  ∀ aI aI' aO, readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
    readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
    readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
    readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
    dmLex3Le (deflateEmitTuple prog.tags mm dw aI' flush.toInt) (deflateEmitTuple prog.tags m3 dw aI flush.toInt)

/-- The leading `flush_pending`'s output accounting between `m3` and `mm`: unless the first three emit-tuple
components dropped, the output written is at most the entry `pending`. -/
def DMAcctAt (prog : Prog) (m3 mm : Mem) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (dw : DeflateWitness) : Prop :=
  ∀ aI3 aIm aO3 aOm p3,
    readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI3 →
    readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" = some aIm →
    readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO3 →
    readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aOm →
    readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "pending" = some p3 →
    readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
    aO3 ≤ aOm + p3 ∨
      Tuple5Lt ((deflateEmitTuple prog.tags mm dw aIm flush.toInt).1, (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.1,
          (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.1, 0, 0)
        ((deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).1, (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).2.1,
          (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).2.2.1, 0, 0)

/-- Z9: in a resumed `EXTRA_STATE` with NULL `extra`, or `NAME_STATE` with NULL `name`, `gzindex = 0`. -/
def dmGzIdx (prog : Prog) (mm : Mem) (dw : DeflateWitness) : Prop :=
  ∀ status gzidx hd,
    readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some status →
    readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "gzindex" = some gzidx →
    readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd →
    (status = 69 → readField? prog.tags mm hd "gz_header_s" "extra" = some .null → gzidx = 0) ∧
    (status = 73 → readField? prog.tags mm hd "gz_header_s" "name" = some .null → gzidx = 0)

/-- The gzip-header facts of `DeflatePre`, at the current memory (Z5). -/
def dmHdr (prog : Prog) (mm : Mem) (sb : BlockId) (soff : Int64) (dw : DeflateWitness) : Prop :=
  ∃ owned hd nextOut availOut,
    (∀ b ∈ dw.ownedList, owned b) ∧
    readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd ∧
    readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nextOut ∧
    readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some availOut ∧
    (∀ status, readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some status →
      status ≠ 113 → status ≠ 666 →
      Zlib.Spec.DeflateHeaderReady prog.tags owned mm hd ∧
      (hd = .null ∨
      (Zlib.Spec.HeaderDisjoint prog.tags mm hd (.ptr sb soff) ∧
       (availOut = 0 ∨ Zlib.Spec.HeaderDisjoint prog.tags mm hd nextOut) ∧
       (∀ status gzidx,
         readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some status →
         readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "gzindex" = some gzidx →
         (status = 69 → ∀ elen, readNatField? prog.tags mm hd "gz_header_s" "extra_len" = some elen →
           gzidx ≤ elen % 65536) ∧
         (status = 73 → ∀ np nb noff nlen,
           readField? prog.tags mm hd "gz_header_s" "name" = some np →
           np = .ptr nb noff → mm.strlenAt nb noff = some nlen → gzidx ≤ nlen) ∧
         (status = 91 → ∀ cp cb coff clen,
           readField? prog.tags mm hd "gz_header_s" "comment" = some cp →
           cp = .ptr cb coff → mm.strlenAt cb coff = some clen → gzidx ≤ clen)))))

def DMGzPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 mm : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) (lf : Int) : Prop :=
  DMMid prog gEnv m0 os0 m3 mm os sb soff flush dw lf ∧
  readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" ≠ some 42 ∧
  readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "pending" = some 0 ∧
  dmHdr prog mm sb soff dw ∧ dmLex prog m3 mm sb soff flush dw ∧
  (∀ s, readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some s → s < 113 →
    readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0) ∧
  DMAcctAt prog m3 mm sb soff flush dw ∧ dmGzIdx prog mm dw

def DMDispPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 mm : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) (lf : Int) : Prop :=
  DMMid prog gEnv m0 os0 m3 mm os sb soff flush dw lf ∧
  (readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 113 ∨
    readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 666) ∧
  readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "pending" = some 0 ∧
  dmLex prog m3 mm sb soff flush dw ∧ DMAcctAt prog m3 mm sb soff flush dw

def DMTrlPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 mm : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) (lf : Int) : Prop :=
  DMMidL prog gEnv m0 os0 m3 mm os sb soff flush dw lf ∧
  (readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 113 ∨
    readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 666) ∧
  (flush.toInt = 4 → readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 666) ∧
  (∀ aI aI' aO aO' wrap0,
    readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
    readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
    readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
    readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO' →
    readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "wrap" = some wrap0 → wrap0 ≠ 0 →
    readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
    flush.toInt < 4 → (0 < aI ∨ flush.toInt ≠ 0) →
    (readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666 ∨ 0 < aI) →
    aI' < aI ∨ aO' < aO) ∧
  (∀ aI' aO',
    readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
    readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO' → aO' ≠ 0 → aI' = 0) ∧
  (∀ aO' p', readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO' → aO' ≠ 0 →
    readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "pending" = some p' → p' = 0) ∧
  (flush.toInt = 4 → readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "pending" = some 0) ∧
  (flush.toInt = 4 → dmLex prog m3 mm sb soff flush dw) ∧
  (DeflateMain.DeflateSymRestAt prog gEnv m3 [.ptr sb soff, .int .i32 flush] m3 →
    DeflateMain.DeflateSymRestAt prog gEnv m3 [.ptr sb soff, .int .i32 flush] mm)

/-- Named hypothesis (pure assembly): when the INIT_STATE block is skipped (`status ≠ INIT_STATE` at `m5`), the
memory after the leading block and the BUSY write satisfies the gzip-states entry predicate. -/
def DMMidOf5 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int),
    DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] →
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr st 0) →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" ≠ some .null →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 →
    readIntField? prog.tags m (.ptr st 0) "internal_state" "last_flush" = some lf →
    MemMutRange mc m3 st 76 80 →
    readField? prog.tags m3 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 flush) →
    ∀ dw, dw.stBid = st → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw →
    ∀ m4, DM4St prog gEnv m0 os0 m3 m4 os sb soff st flush lf →
    (readField? prog.tags m4 (.ptr st 0) "internal_state" "status" ≠ some (.int .i32 (BitVec.ofInt IntKind.i32.bits 666)) ∨
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_in" = some 0) →
    ∀ m5, DM6St prog m4 m5 st → DeflateStateInv prog.tags gEnv m5 (.ptr sb soff) dw →
    readIntField? prog.tags m5 (.ptr st 0) "internal_state" "status" ≠ some 42 →
    DMGzPre prog gEnv m0 os0 m3 m5 os sb soff flush dw lf


theorem DMMid.errno {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m3 mm : Mem} {os : OSState} {sb : BlockId}
    {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness} {lf : Int}
    (h : DMMid prog gEnv m0 os0 m3 mm os sb soff flush dw lf) : ErrnoReadable m3 os → ErrnoReadable mm os :=
  h.2.2.2.2.2.2.2.2.2

theorem DMMidL.errno {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m3 mm : Mem} {os : OSState} {sb : BlockId}
    {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness} {lf : Int}
    (h : DMMidL prog gEnv m0 os0 m3 mm os sb soff flush dw lf) : ErrnoReadable m3 os → ErrnoReadable mm os :=
  h.2.2.2.2.2.2.2.2.2

theorem DMMid.toL {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m3 mm : Mem} {os : OSState} {sb : BlockId}
    {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness} {lf : Int} (f0 : 0 ≤ flush.toInt)
    (hlf3 : ∀ dw', DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw' →
      readIntField? prog.tags m3 (.ptr dw'.stBid 0) "internal_state" "last_flush" = some flush.toInt)
    (h : DMMid prog gEnv m0 os0 m3 mm os sb soff flush dw lf) : DMMidL prog gEnv m0 os0 m3 mm os sb soff flush dw lf :=
  ⟨h.1, DeflateProgressG.toL lf f0 hlf3 h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    fun _ => h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

end Zlib.Proof
