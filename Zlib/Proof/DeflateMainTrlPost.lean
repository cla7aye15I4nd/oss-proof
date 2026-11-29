import Zlib.Proof.DeflateMainMid
import Zlib.Proof.DeflateMainXLem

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

/-- The one constructor of the consumer clauses at a return (`DeflateXCL`). -/
theorem dmtXCL_mk {prog : Prog} {gEnv : Env} {m : Mem} {args : List Val} {ret : Val} {m' : Mem} {lf : Int}
    (h1 : DeflateNoFlushDrainsC prog gEnv m args ret m') (h2 : DeflateProgressG prog gEnv m args m')
    (h3 : DeflateRepeatIdleL prog gEnv m args ret m' lf) (h4 : DeflateMain.DeflatePendingDrained prog gEnv m args ret m') :
    DeflateXCL prog gEnv m args ret m' lf :=
  ⟨h1, h2, h3, h4⟩

/-- The one constructor of a return post (`DeflatePostWCL`). -/
theorem dmtPostWCL_mkX {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {lf : Int} {m : Mem} {os : OSState}
    {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hF : FrozenDeflatePostC prog gEnv m0 os0 m os args ret m' os') (hX : DeflateXCL prog gEnv m args ret m' lf) :
    DeflatePostWCL prog gEnv m0 os0 lf m os args ret m' os' :=
  ⟨hF, hX⟩

theorem dmtPostWCL_mk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {lf : Int} {m : Mem} {os : OSState}
    {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hF : FrozenDeflatePostC prog gEnv m0 os0 m os args ret m' os')
    (h1 : DeflateNoFlushDrainsC prog gEnv m args ret m') (h2 : DeflateProgressG prog gEnv m args m')
    (h3 : DeflateRepeatIdleL prog gEnv m args ret m' lf) (h4 : DeflateMain.DeflatePendingDrained prog gEnv m args ret m') :
    DeflatePostWCL prog gEnv m0 os0 lf m os args ret m' os' :=
  dmtPostWCL_mkX hF (dmtXCL_mk h1 h2 h3 h4)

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
    (hr : r.toInt = 0 → flush.toInt ≠ 4) :
    DeflatePostWCL prog gEnv m0 os0 lf m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 r) mm os := by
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
    hle2, h19, h20, h21, h22, fun h0 => absurd h0 hAO, ?_, h25, ?_, h27, hpor, hfp, hspp, hnhl⟩⟩, hle⟩ ?_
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
  refine dmtXCL_mk (fun sb2 soff2 fl2 r2 aI2 aO2 ha _ _ _ _ h1 h2 h3 => ?_) hG
    (fun sb2 soff2 fl2 dw2 aO2 ha hi _ _ f4 hlf hai2 hpd _ _ => ?_)
    (fun sb2 soff2 fl2 r2 dw2 aO2 p2 ha _ _ hi h1 h2 h3 => ?_)
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    exact hdr _ _ h2 h3 h1
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv hi; subst e
    exact (hidle hai2 hlf f4 hpd).elim
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv hi; subst e
    exact hd.2.2.2.2.2.1 aO2 p2 h1 h2 h3

end Zlib.Proof.DeflateMainTrl
