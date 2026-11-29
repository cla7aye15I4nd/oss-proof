import Zlib.Proof.DeflateMainTrlDone
import Zlib.Proof.DeflateMainXExtra

/-!
# `deflate()` trailer — the extra consumer clauses `DeflateXExtra` at the trailer returns
(`Zlib.Proof.DeflateMainTrlXE`)

Separate lemmas beside the frozen-shape return posts (`dmt_post_ret`, `dmTrlFin_of`).  Boundary facts not in
`DMTrlPre`: `DMTrlSymRest` (clause 30 at the trailer entry) and `DMTrlFinFlush` (entry check, clause 29).
-/

namespace Zlib.Proof.DeflateMainTrl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxHeartbeats 1600000

/-- Boundary fact (clause 30 at the trailer entry memory `mm`). -/
def DMTrlSymRest (prog : Prog) (mm : Mem) (dw : DeflateWitness) : Prop :=
  ∀ sn, readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn → sn ≠ 0 →
    ∃ bs ss, readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "block_start" = some bs ∧
      readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧ bs < ss

/-- Boundary fact (the entry check `status == FINISH_STATE && flush != Z_FINISH`, at `m3`). -/
def DMTrlFinFlush (prog : Prog) (m3 : Mem) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) : Prop :=
  readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "status" = some 666 → flush.toInt = 4

/-- The three clauses from facts at the returned memory. -/
theorem dmtXE_of {prog : Prog} {gEnv : Env} {m3 m' : Mem} {sb : BlockId} {soff : Int64}
    {flush r : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw)
    (hLF : ∀ aO', readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' → aO' ≠ 0 →
      readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "last_flush" ≠ some (-1))
    (hNF : flush.toInt ≠ 4 → readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666)
    (hSN : ∀ sn, readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn → sn ≠ 0 →
      ∃ bs ss, readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "block_start" = some bs ∧
        readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧ bs < ss) :
    DeflateMain.DeflateXExtra prog gEnv m3 [.ptr sb soff, .int .i32 flush] (.int .i32 r) m' := by
  refine ⟨fun sb2 soff2 fl r2 dw2 aO' ha _ _ hi h1 h2 => ?_, fun sb2 soff2 fl r2 dw2 ha _ _ hf hi => ?_,
    fun r2 _ _ sb2 soff2 fl dw2 sn ha hi h1 h2 => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    exact hLF aO' h1 h2
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    exact hNF hf
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    exact hSN sn h1 h2

/-- `return Z_OK` (`flush != Z_FINISH`) and `return Z_STREAM_END` (`wrap <= 0`): both return at the trailer entry
memory `mm` (the memory of `dmt_post_ret`). -/
theorem dmtXE_ret {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m3 mm : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness} {lf : Int}
    (r : BitVec IntKind.i32.bits)
    (hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw) (f0 : 0 ≤ flush.toInt)
    (hd : DMTrlPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf)
    (hff : DMTrlFinFlush prog m3 flush dw) (hsr : DMTrlSymRest prog mm dw) :
    DeflateMain.DeflateXExtra prog gEnv m3 [.ptr sb soff, .int .i32 flush] (.int .i32 r) mm := by
  have hmid := hd.1
  refine dmtXE_of hinv3 (fun _ _ _ => ?_) (fun hf h6 => hf (hff (hmid.2.2.2.2.2.2.1 hf h6))) hsr
  rw [hmid.2.2.2.2.1]; intro e; injection e with e; omega

def DMTrlFinXE (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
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
    ∀ mm, DMTrlPreC prog gEnv m0 os0 m3 mm os sb soff flush dw lf → DMTrlSymRest prog mm dw → flush.toInt = 4 →
    ∀ w, readIntField? prog.tags mm (.ptr st 0) "internal_state" "wrap" = some w → 0 < w →
    ∀ m7, DMTrlEmit prog gEnv m0 os0 mm m7 os sb soff dw w →
    ∀ m8, FrozenFlushPendingPost prog gEnv m0 os0 m7 os [.ptr sb soff] .void m8 os →
    ∀ m9, MemMutRange m8 m9 st 48 52 →
    readField? prog.tags m9 (.ptr st 0) "internal_state" "wrap" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits (-w))) →
    ∀ p9, readNatField? prog.tags m9 (.ptr st 0) "internal_state" "pending" = some p9 →
    DeflateMain.DeflateXExtra prog gEnv m3 [.ptr sb soff, .int .i32 flush]
      (.int .i32 (if p9 = 0 then 1 else 0)) m9


theorem dmtTrlFinXE_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DMTrlFinXE prog gEnv m0 os0 := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm hd
    hsr hf4 w hwm hwp m7 hem m8 hfp m9 hm9 hrd9 p9 hp9
  subst hdw
  have hmid := hd.1.1
  obtain ⟨_, _, _, _, _, _, _, _, _, Fne⟩ := dmt_ctxL hpre hao hmu hlibc hmut hinv hinv3 hmid
  have hinvm := hmid.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, hslm, _⟩ := dmt_mid_readsL hmid
  obtain ⟨hl1, hT7⟩ := dmt_emit_local hinvm hslm hem
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hinv7 := hl1.2.1
  obtain ⟨⟨_, _, _, sp, sbF, soffF, dwF, _, _, _, _, _, _, _, _, hargs, hpt, hinvA, hinv8, _,
    _, hstf, _⟩, _⟩ := hfp
  injection hargs with e3 _; subst e3; injection hpt with e3 e4; subst e3 e4
  have e5 := deflateStateInv_unique_de hinv7 hinvA; subst e5
  obtain ⟨st8blk, hst8, _⟩ := hinv8.owned_heap _ hstO
  have hT9 := dmt_wrap_rf h hm9 hst8 Fne
  have hTf : ∀ fld, fld ∈ (["last_flush", "strstart", "block_start", "sym_next", "status"] : List String) →
      readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;>
      exact (hT9 _ (by decide)).trans ((hstf _ (by simp)).trans (hT7 _ (by decide)))
  have hN : ∀ fld, fld ∈ (["last_flush", "strstart", "block_start", "sym_next", "status"] : List String) →
      readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hm => by unfold readNatField?; rw [hTf fld hm]
  have hI : ∀ fld, fld ∈ (["last_flush", "strstart", "block_start", "sym_next", "status"] : List String) →
      readIntField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hm => by unfold readIntField?; rw [hTf fld hm]
  refine dmtXE_of hinv3 (fun _ _ _ => ?_) (fun hf => absurd hf4 hf) (fun sn h1 h2 => ?_)
  · rw [hI _ (by simp), hmid.2.2.2.2.1]; intro e; injection e with e; omega
  · rw [hN _ (by simp)] at h1
    obtain ⟨bs, ss, h3, h4, h5⟩ := hsr sn h1 h2
    exact ⟨bs, ss, by rw [hI _ (by simp)]; exact h3, by rw [hN _ (by simp)]; exact h4, h5⟩


end Zlib.Proof.DeflateMainTrl
