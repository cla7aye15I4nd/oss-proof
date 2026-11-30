import Zlib.Proof.Deflate.Main.Mid
import Zlib.Proof.Deflate.Main.XLem

/-!
# `deflate()` trailer — corrected entry predicate and the early-return posts (`Zlib.Proof.DeflateMainTrlPost`)

`DMTrlPreC` = the shared `DMTrlPre` plus three clauses the trailer needs (findings Z1–Z3, see
`DeflateMainTrl`):

* Z2 `dmtDrain`: output space left ⇒ all input consumed, for every `flush` (the shared predicate has it
  only for `Z_NO_FLUSH`). Needed for the "no output progress ⇒ `avail_in' = 0`" clause of `DeflatePostC`
  on the `Z_OK` / `Z_STREAM_END` returns with `flush ≠ Z_NO_FLUSH`.
* Z1 `dmtPend0`: with `Z_FINISH`, `pending = 0` unconditionally (the shared predicate has it only when
  `avail_out ≠ 0`; `deflate_stored` can return `finish_done` with `avail_out = 0`). Needed for room for
  the 8 / 4 trailer bytes in `pending_buf`.
* Z3 `dmtLex`: with `Z_FINISH`, `gzhead = NULL` and no output produced since `m3`, the first three
  components of the emit tuple did not grow. Needed for `DeflateProgressG` / the emit-tuple clause after
  the trailer is flushed (the trailer drops the phase rank of `FINISH_STATE` from 2 to 1).
-/

namespace Zlib.Proof.DeflateMainTrl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

/-- Lexicographic `≤` on the first three components. -/
abbrev dmtLex3Le (a b : Nat × Nat × Nat × Nat × Nat) : Prop := dmLex3Le a b

/-- Z2. -/
def dmtDrain (prog : Prog) (mm : Mem) (sb : BlockId) (soff : Int64) : Prop :=
  ∀ aO' aI', readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO' → aO' ≠ 0 →
    readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" = some aI' → aI' = 0

/-- Z1. -/
def dmtPend0 (prog : Prog) (mm : Mem) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) : Prop :=
  flush.toInt = 4 → readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "pending" = some 0

/-- Z3. -/
def dmtLex (prog : Prog) (m3 mm : Mem) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (dw : DeflateWitness) : Prop :=
  flush.toInt = 4 → readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
  ∀ aI aI' aO, readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
    readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
    readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
    readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
    dmtLex3Le (deflateEmitTuple prog.tags mm dw aI' flush.toInt) (deflateEmitTuple prog.tags m3 dw aI flush.toInt)

/-- The corrected trailer entry predicate. -/
def DMTrlPreC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 mm : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) (lf : Int) : Prop :=
  DMTrlPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf ∧ dmtDrain prog mm sb soff ∧
    dmtPend0 prog mm flush dw ∧ dmtLex prog m3 mm sb soff flush dw

/-- The last original clause of `DMTrlPre` (robust to appended conjuncts). -/
theorem dmt_pre_lex {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m3 mm : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness} {lf : Int}
    (hd : DMTrlPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf) :
    flush.toInt = 4 → dmLex prog m3 mm sb soff flush dw := by
  first | exact hd.2.2.2.2.2.2.2 | exact hd.2.2.2.2.2.2.2.1

/-- The last-flush fact at `m3` in the form `DeflateProgressG.toL` takes. -/
theorem dmt_lf3 {prog : Prog} {gEnv : Env} {m3 : Mem} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits}
    {dw : DeflateWitness} (hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw)
    (hrd : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some (.int .i32 flush)) :
    ∀ dw', DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw' →
      readIntField? prog.tags m3 (.ptr dw'.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
  intro dw' hi
  have e := deflateStateInv_unique_de hinv3 hi; subst e
  unfold readIntField?; rw [hrd]; simp

/-- `SymRestAt` at the returned memory gives the `sym_next` consumer clause. -/
theorem dmt_symNext_of {prog : Prog} {gEnv : Env} {m3 m' : Mem} {args : List Val} {ret : Val}
    (h : DeflateMain.DeflateSymRestAt prog gEnv m3 args m') : DeflateMain.DeflateSymNextRest prog gEnv m3 args ret m' :=
  fun _ _ _ => h

/-- `DeflateXExtraC` from facts at the returned memory. -/
theorem dmtXEC_of {prog : Prog} {gEnv : Env} {m3 m' : Mem} {sb : BlockId} {soff : Int64}
    {flush r : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw)
    (hLF : ∀ aO', readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' → aO' ≠ 0 →
      readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "last_flush" ≠ some (-1))
    (hNF : DeflateMain.DeflateEntryFin prog gEnv m3 [.ptr sb soff, .int .i32 flush] → flush.toInt ≠ 4 →
      readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666)
    (hSN : DeflateMain.DeflateSymRestAt prog gEnv m3 [.ptr sb soff, .int .i32 flush] m3 →
      DeflateMain.DeflateSymRestAt prog gEnv m3 [.ptr sb soff, .int .i32 flush] m') :
    DeflateMain.DeflateXExtraC prog gEnv m3 [.ptr sb soff, .int .i32 flush] (.int .i32 r) m' := by
  refine ⟨fun sb2 soff2 fl r2 dw2 aO' ha _ _ hi h1 h2 => ?_, fun hef sb2 soff2 fl r2 dw2 ha _ _ hf hi => ?_,
    fun hsr => dmt_symNext_of (hSN hsr)⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    exact hLF aO' h1 h2
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    exact hNF hef hf

/-- `SymRestAt` holds vacuously at a memory with `sym_next = 0`. -/
theorem dmt_symRest0 {prog : Prog} {gEnv : Env} {m3 m' : Mem} {sb : BlockId} {soff : Int64}
    {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw)
    (hs : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0) :
    DeflateMain.DeflateSymRestAt prog gEnv m3 [.ptr sb soff, .int .i32 flush] m' := by
  intro sb2 soff2 fl dw2 sn ha hi h1 h2
  obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
  have e := deflateStateInv_unique_de hinv3 hi; subst e
  rw [hs] at h1; injection h1 with e; omega

/-- `SymRestAt` moves along a step that keeps `sym_next`, `block_start`, `strstart`. -/
theorem dmt_symRest_tr {prog : Prog} {gEnv : Env} {m3 mA mB : Mem} {sb : BlockId} {soff : Int64}
    {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw)
    (h : DeflateMain.DeflateSymRestAt prog gEnv m3 [.ptr sb soff, .int .i32 flush] mA)
    (e1 : readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "sym_next" =
      readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "sym_next")
    (e2 : readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "block_start" =
      readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "block_start")
    (e3 : readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "strstart" =
      readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "strstart") :
    DeflateMain.DeflateSymRestAt prog gEnv m3 [.ptr sb soff, .int .i32 flush] mB := by
  intro sb2 soff2 fl dw2 sn ha hi h1 h2
  obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
  have e := deflateStateInv_unique_de hinv3 hi; subst e
  unfold readNatField? at h1; rw [e1] at h1
  obtain ⟨bs, ss, h3, h4, h5⟩ := h sb soff flush dw sn rfl hinv3 (by unfold readNatField?; exact h1) h2
  refine ⟨bs, ss, ?_, ?_, h5⟩
  · unfold readIntField? at h3 ⊢; rw [e2]; exact h3
  · unfold readNatField? at h4 ⊢; rw [e3]; exact h4

/-- `DeflateXExtraC` at a header-state return (`flush_pending` then `last_flush = -1` with `avail_out = 0`). -/
theorem dmtXEC_hdr {prog : Prog} {gEnv : Env} {m3 mA mB mC : Mem} {sb : BlockId} {soff : Int64}
    {flush r : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw)
    (haoC : readNatField? prog.tags mC (.ptr sb soff) "z_stream_s" "avail_out" = some 0)
    (hTl : ∀ fld, fld ≠ "last_flush" → readField? prog.tags mC (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld)
    (hTB : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" fld)
    {k : Int} (hst : readIntField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "status" = some k) (hk : k ≠ 666)
    (hsym : readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0) :
    DeflateMain.DeflateXExtraC prog gEnv m3 [.ptr sb soff, .int .i32 flush] (.int .i32 r) mC := by
  refine dmtXEC_of hinv3 (fun aO2 h1 h2 => absurd (by rw [haoC] at h1; injection h1 with e; exact e.symm) h2)
    (fun _ _ => ?_) (fun _ => dmt_symRest0 hinv3 ?_)
  · unfold readIntField?
    rw [hTl _ (by decide), hTB _ (by decide)]
    unfold readIntField? at hst; rw [hst]; intro e; injection e with e; exact hk e
  · unfold readNatField? at hsym ⊢
    rw [hTl _ (by decide), hTB _ (by decide), hsym]

/-- The one constructor of the consumer clauses at a return (`DeflateXCL`), from the old progress clause. -/
theorem dmtXCL_mk {prog : Prog} {gEnv : Env} {m : Mem} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits}
    {ret : Val} {m' : Mem} {lf : Int} (f0 : 0 ≤ flush.toInt)
    (hlf3 : ∀ dw, DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt)
    (h1 : DeflateNoFlushDrainsC prog gEnv m [.ptr sb soff, .int .i32 flush] ret m')
    (h2 : DeflateProgressG prog gEnv m [.ptr sb soff, .int .i32 flush] m')
    (h3 : DeflateRepeatIdleL prog gEnv m [.ptr sb soff, .int .i32 flush] ret m' lf)
    (h4 : DeflateMain.DeflatePendingDrained prog gEnv m [.ptr sb soff, .int .i32 flush] ret m') :
    DeflateXCL prog gEnv m [.ptr sb soff, .int .i32 flush] ret m' lf :=
  ⟨h1, DeflateProgressG.toL lf f0 hlf3 h2, h3, h4⟩

/-- The one constructor of a return post (`DeflatePostWFCL`). -/
theorem dmtPostWCL_mkX {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {lf : Int} {m : Mem} {os : OSState}
    {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hF : FrozenDeflatePostC prog gEnv m0 os0 m os args ret m' os') (hX : DeflateXCL prog gEnv m args ret m' lf)
    (hE : DeflateMain.DeflateXExtraC prog gEnv m args ret m')
    (hErr : ErrnoReadable m os → ErrnoReadable m' os') :
    DeflatePostWFCL prog gEnv m0 os0 lf m os args ret m' os' :=
  ⟨⟨hF, hX⟩, hE, hErr⟩

theorem dmtPostWCL_mk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {lf : Int} {m : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {ret : Val} {m' : Mem} {os' : OSState}
    (f0 : 0 ≤ flush.toInt)
    (hlf3 : ∀ dw, DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt)
    (hE : DeflateMain.DeflateXExtraC prog gEnv m [.ptr sb soff, .int .i32 flush] ret m')
    (hF : FrozenDeflatePostC prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] ret m' os')
    (h1 : DeflateNoFlushDrainsC prog gEnv m [.ptr sb soff, .int .i32 flush] ret m')
    (h2 : DeflateProgressG prog gEnv m [.ptr sb soff, .int .i32 flush] m')
    (h3 : DeflateRepeatIdleL prog gEnv m [.ptr sb soff, .int .i32 flush] ret m' lf)
    (h4 : DeflateMain.DeflatePendingDrained prog gEnv m [.ptr sb soff, .int .i32 flush] ret m')
    (hErr : ErrnoReadable m os → ErrnoReadable m' os') :
    DeflatePostWFCL prog gEnv m0 os0 lf m os [.ptr sb soff, .int .i32 flush] ret m' os' :=
  dmtPostWCL_mkX hF (dmtXCL_mk f0 hlf3 h1 h2 h3 h4) hE hErr

/-- `dmtPostWCL_mk` with the errno clause first. -/
theorem dmtPostWCL_mk' {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {lf : Int} {m : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {ret : Val} {m' : Mem} {os' : OSState}
    (hErr : ErrnoReadable m os → ErrnoReadable m' os')
    (f0 : 0 ≤ flush.toInt)
    (hlf3 : ∀ dw, DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt)
    (hE : DeflateMain.DeflateXExtraC prog gEnv m [.ptr sb soff, .int .i32 flush] ret m')
    (hF : FrozenDeflatePostC prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] ret m' os')
    (h1 : DeflateNoFlushDrainsC prog gEnv m [.ptr sb soff, .int .i32 flush] ret m')
    (h2 : DeflateProgressG prog gEnv m [.ptr sb soff, .int .i32 flush] m')
    (h3 : DeflateRepeatIdleL prog gEnv m [.ptr sb soff, .int .i32 flush] ret m' lf)
    (h4 : DeflateMain.DeflatePendingDrained prog gEnv m [.ptr sb soff, .int .i32 flush] ret m') :
    DeflatePostWFCL prog gEnv m0 os0 lf m os [.ptr sb soff, .int .i32 flush] ret m' os' :=
  dmtPostWCL_mk f0 hlf3 hE hF h1 h2 h3 h4 hErr

/-- The appended last clause of `DMTrlPre` (sym rest at the trailer entry). -/
theorem dmt_pre_sym {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m3 mm : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness} {lf : Int}
    (hd : DMTrlPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf) :
    DeflateMain.DeflateSymRestAt prog gEnv m3 [.ptr sb soff, .int .i32 flush] m3 →
      DeflateMain.DeflateSymRestAt prog gEnv m3 [.ptr sb soff, .int .i32 flush] mm := by
  first | exact hd.2.2.2.2.2.2.2.2 | exact hd.2.2.2.2.2.2.2.2.1

/-- Z1–Z3 are now clauses of the shared `DMTrlPre`. -/
theorem dmt_extra_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m3 mm : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness} {lf : Int}
    (hd : DMTrlPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf) :
    dmtDrain prog mm sb soff ∧ dmtPend0 prog mm flush dw ∧ dmtLex prog m3 mm sb soff flush dw :=
  ⟨fun aO' aI' h1 h2 h3 => hd.2.2.2.2.1 aI' aO' h3 h1 h2, hd.2.2.2.2.2.2.1,
    fun h4 hg aI aI' aO a b c d => dmt_pre_lex hd h4 hg aI aI' aO a b c d⟩

/-- The post of `return Z_OK` (`flush ≠ Z_FINISH`) / `return Z_STREAM_END` at the trailer entry memory. -/
theorem dmt_post_ret {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m3 mm : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness} {lf : Int}
    (r : BitVec IntKind.i32.bits)
    (hd : DMTrlPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf)
    (hdr : dmtDrain prog mm sb soff)
    (hA3 : readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0)
    (hr : r.toInt = 0 → flush.toInt ≠ 4) (f0 : 0 ≤ flush.toInt) :
    DeflatePostWFCL prog gEnv m0 os0 lf m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 r) mm os := by
  have hE : DeflateMain.DeflateXExtraC prog gEnv m3 [.ptr sb soff, .int .i32 flush] (.int .i32 r) mm := by
    refine dmtXEC_of (dw := dw) ?_ (fun _ _ _ => ?_) (fun hef hf h6 => hf ?_) (dmt_pre_sym hd)
    · obtain ⟨⟨⟨_, _, sp, fl, r0, hargs, _, hor⟩, _⟩, _⟩ := hd.1
      cases hargs
      rcases hor with ⟨hbad, _⟩ | ⟨sb', soff', dw', _, _, _, _, _, _, _, _, _, _, e, hinv, hinv', _⟩
      · cases hbad
      cases e
      have e2 := deflateStateInv_unique_de hd.1.2.2.1 hinv'; subst e2; exact hinv
    · rw [hd.1.2.2.2.2.1]; intro e; injection e with e; omega
    · obtain ⟨⟨⟨_, _, sp, fl, r0, hargs, _, hor⟩, _⟩, _⟩ := hd.1
      cases hargs
      rcases hor with ⟨hbad, _⟩ | ⟨sb', soff', dw', _, _, _, _, _, _, _, _, _, _, e, hinv, hinv', _⟩
      · cases hbad
      cases e
      have e2 := deflateStateInv_unique_de hd.1.2.2.1 hinv'; subst e2
      exact hef sb soff flush dw rfl hinv (hd.1.2.2.2.2.2.2.1 hf h6)
  obtain ⟨⟨⟨hos, hlib, sp, fl, r0, hargs, _, hor⟩, hle⟩, hG, hinvm, _, _, hidle, _⟩ := hd.1
  cases hargs
  rcases hor with ⟨hbad, _⟩ | ⟨sb', soff', dw', nI, nI', nO, nO', aI, aI', aO, aO', wrap0, hd0, e, hinv, hinv',
    hacc, hwrap, hgz, hgz', hwr', hni, hai, hno, hao, hni', hai', hno', hao', hle1, hle2, h19, h20, h21, h22, _, _,
    h25, _, h27, hpor, hfp, hspp, hnhl⟩
  · cases hbad
  cases e
  have e2 := deflateStateInv_unique_de hinvm hinv'
  subst e2
  have hAO : aO ≠ 0 := fun h0 => hA3 (by rw [hao, h0])
  refine dmtPostWCL_mkX ⟨⟨hos, hlib, .ptr sb soff, flush, r, rfl, rfl, Or.inr ⟨sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO',
    wrap0, hd0, rfl, hinv, hinv', hacc, hwrap, hgz, hgz', hwr', hni, hai, hno, hao, hni', hai', hno', hao', hle1,
    hle2, h19, h20, h21, h22, fun h0 => absurd h0 hAO, ?_, h25, ?_, h27, hpor, hfp, hspp, hnhl⟩⟩, hle⟩ ?_ hE
    hd.1.errno
  · intro hw hn f0 f4 hp hr0
    have hf4 : flush.toInt < 4 := by have := hr hr0; omega
    have hgzn : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null := by
      rw [← hn]; exact hgz
    rcases hp with hp | hp | ⟨hp1, hp2⟩
    · exact hd.2.2.2.1 aI aI' aO aO' wrap0 hai hai' hao hao' hwrap hw hgzn hf4 (Or.inl hp) (Or.inr hp)
    · exact absurd hp (hr hr0)
    · exact hd.2.2.2.1 aI aI' aO aO' wrap0 hai hai' hao hao' hwrap hw hgzn hf4 (Or.inr hp1) (Or.inl hp2)
  · intro _ _ _ hpos _ heq _
    exact hdr aO' aI' hao' (by omega) hai'
  refine ⟨fun sb2 soff2 fl2 r2 aI2 aO2 ha _ _ _ _ h1 h2 h3 => ?_, hG,
    fun sb2 soff2 fl2 dw2 aO2 ha hi _ _ f4 hlf hai2 hpd _ _ => ?_,
    fun sb2 soff2 fl2 r2 dw2 aO2 p2 ha _ _ hi h1 h2 h3 => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    exact hdr _ _ h2 h3 h1
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv hi; subst e
    exact (hidle hai2 hlf f4 hpd).elim
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv hi; subst e
    exact hd.2.2.2.2.2.1 aO2 p2 h1 h2 h3


-- The `sym_next = 0` fact at a header-state memory, by the frame names the gz files use.
set_option hygiene false in
macro "dmg_sym0" : tactic => `(tactic| (unfold readNatField?; first
  | (rw [hTF "sym_next" (by decide) (by decide) (by decide)]; exact hi.2.2.2.2.1; done)
  | (rw [hTF "sym_next" (by decide) (by decide) (by decide)]; exact hi.2.2.2.2.2.1 _ hs (by decide); done)
  | (rw [hTF "sym_next" (by decide) (by decide) (by decide)]; exact hi.2.2.2.2.2.1; done)
  | (rw [hTF "sym_next" (by decide) (by decide) (by decide)]; exact ho.2.2.2.2.1; done)
  | (rw [hTF "sym_next" (by decide) (by decide) (by decide)]; exact hq.1.2.2.2.2.1; done)
  | (rw [hTF "sym_next" (by decide) (by decide) (by decide)]; exact hi.1.2.2.2.2.1; done)
  | (rw [hTs "sym_next" (by decide) (by decide)]; exact hi.2.2.2.2.1; done)
  | (rw [hTs "sym_next" (by decide) (by decide)]; exact hi.2.2.2.2.2.1 _ hs (by decide); done)
  | (rw [hTs "sym_next" (by decide) (by decide)]; exact hi.2.2.2.2.2.1; done)
  | (rw [hTs "sym_next" (by decide) (by decide)]; exact ho.2.2.2.2.1; done)
  | (rw [hTs "sym_next" (by decide) (by decide)]; exact hq.1.2.2.2.2.1; done)
  | (rw [hTs "sym_next" (by decide) (by decide)]; exact hi.1.2.2.2.2.1; done)
  | (rw [hTBm "sym_next" (by decide) (by decide)]; exact hi.2.2.2.2.1; done)
  | (rw [hTBm "sym_next" (by decide) (by decide)]; exact hi.2.2.2.2.2.1 _ hs (by decide); done)
  | (rw [hTBm "sym_next" (by decide) (by decide)]; exact hi.2.2.2.2.2.1; done)
  | (rw [hTBm "sym_next" (by decide) (by decide)]; exact ho.2.2.2.2.1; done)
  | (rw [hTBm "sym_next" (by decide) (by decide)]; exact hq.1.2.2.2.2.1; done)
  | (rw [hTBm "sym_next" (by decide) (by decide)]; exact hi.1.2.2.2.2.1; done)
  | (rw [hTB "sym_next" (by decide) (by decide)]; exact hi.2.2.2.2.1; done)
  | (rw [hTB "sym_next" (by decide) (by decide)]; exact hi.2.2.2.2.2.1 _ hs (by decide); done)
  | (rw [hTB "sym_next" (by decide) (by decide)]; exact hi.2.2.2.2.2.1; done)
  | (rw [hTB "sym_next" (by decide) (by decide)]; exact ho.2.2.2.2.1; done)
  | (rw [hTB "sym_next" (by decide) (by decide)]; exact hq.1.2.2.2.2.1; done)
  | (rw [hTB "sym_next" (by decide) (by decide)]; exact hi.1.2.2.2.2.1; done)
  | (rw [hTF "sym_next" (by decide) (by decide)]; exact hi.2.2.2.2.1; done)
  | (rw [hTF "sym_next" (by decide) (by decide)]; exact hi.2.2.2.2.2.1 _ hs (by decide); done)
  | (rw [hTF "sym_next" (by decide) (by decide)]; exact hi.2.2.2.2.2.1; done)
  | (rw [hTF "sym_next" (by decide) (by decide)]; exact ho.2.2.2.2.1; done)
  | (rw [hTF "sym_next" (by decide) (by decide)]; exact hq.1.2.2.2.2.1; done)
  | (rw [hTF "sym_next" (by decide) (by decide)]; exact hi.1.2.2.2.2.1; done)
  | (rw [hTs "sym_next" (by decide)]; exact hi.2.2.2.2.1; done)
  | (rw [hTs "sym_next" (by decide)]; exact hi.2.2.2.2.2.1 _ hs (by decide); done)
  | (rw [hTs "sym_next" (by decide)]; exact hi.2.2.2.2.2.1; done)
  | (rw [hTs "sym_next" (by decide)]; exact ho.2.2.2.2.1; done)
  | (rw [hTs "sym_next" (by decide)]; exact hq.1.2.2.2.2.1; done)
  | (rw [hTs "sym_next" (by decide)]; exact hi.1.2.2.2.2.1; done)
  | (rw [hTBm "sym_next" (by decide)]; exact hi.2.2.2.2.1; done)
  | (rw [hTBm "sym_next" (by decide)]; exact hi.2.2.2.2.2.1 _ hs (by decide); done)
  | (rw [hTBm "sym_next" (by decide)]; exact hi.2.2.2.2.2.1; done)
  | (rw [hTBm "sym_next" (by decide)]; exact ho.2.2.2.2.1; done)
  | (rw [hTBm "sym_next" (by decide)]; exact hq.1.2.2.2.2.1; done)
  | (rw [hTBm "sym_next" (by decide)]; exact hi.1.2.2.2.2.1; done)
  | (rw [hTB "sym_next" (by decide)]; exact hi.2.2.2.2.1; done)
  | (rw [hTB "sym_next" (by decide)]; exact hi.2.2.2.2.2.1 _ hs (by decide); done)
  | (rw [hTB "sym_next" (by decide)]; exact hi.2.2.2.2.2.1; done)
  | (rw [hTB "sym_next" (by decide)]; exact ho.2.2.2.2.1; done)
  | (rw [hTB "sym_next" (by decide)]; exact hq.1.2.2.2.2.1; done)
  | (rw [hTB "sym_next" (by decide)]; exact hi.1.2.2.2.2.1; done)
  | (rw [hTF "sym_next" (by decide)]; exact hi.2.2.2.2.1; done)
  | (rw [hTF "sym_next" (by decide)]; exact hi.2.2.2.2.2.1 _ hs (by decide); done)
  | (rw [hTF "sym_next" (by decide)]; exact hi.2.2.2.2.2.1; done)
  | (rw [hTF "sym_next" (by decide)]; exact ho.2.2.2.2.1; done)
  | (rw [hTF "sym_next" (by decide)]; exact hq.1.2.2.2.2.1; done)
  | (rw [hTF "sym_next" (by decide)]; exact hi.1.2.2.2.2.1; done)
  | (rw [hTs "sym_next"]; exact hi.2.2.2.2.1; done)
  | (rw [hTs "sym_next"]; exact hi.2.2.2.2.2.1 _ hs (by decide); done)
  | (rw [hTs "sym_next"]; exact hi.2.2.2.2.2.1; done)
  | (rw [hTs "sym_next"]; exact ho.2.2.2.2.1; done)
  | (rw [hTs "sym_next"]; exact hq.1.2.2.2.2.1; done)
  | (rw [hTs "sym_next"]; exact hi.1.2.2.2.2.1; done)
  | (exact hi.2.2.2.2.1)
  | (exact hi.2.2.2.2.2.1 _ hs (by decide))
  | (exact hi.2.2.2.2.2.1)
  | (exact ho.2.2.2.2.1)
  | (exact hq.1.2.2.2.2.1)
  | (exact hi.1.2.2.2.2.1)))

end Zlib.Proof.DeflateMainTrl
