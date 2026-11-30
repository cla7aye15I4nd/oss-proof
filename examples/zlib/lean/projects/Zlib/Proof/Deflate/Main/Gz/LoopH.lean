import Zlib.Proof.Deflate.Main.Gz.LoopG

/-!
# `deflate()` NAME / COMMENT — the copy-loop body split (`Zlib.Proof.DeflateMainGzLoopH`)

`DMGzBodyStep i` from `DMGzFullStep i` (`if (s->pending == s->pending_buf_size) { HCRC_UPDATE(beg);
flush_pending(strm); if (s->pending != 0) { s->last_flush = -1; return Z_OK; } beg = 0; }`: afterwards the
buffer is not full and the measure did not grow) and `DMGzRdPut i` (`val = s->gzhead->fld[s->gzindex++];
put_byte(s, val);`: the measure drops by at least 1 when `val ≠ 0`).
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

/-- Named hypothesis: the full-buffer branch of the copy loop. -/
def DMGzFullStep {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ vv bg mA, DMGzQ prog gEnv m0 os0 m3 os sb soff flush dw lf i mA bg →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { normal := fun s => ∃ bg' mB, s = dmSV vv bg' sb soff flush dw.stBid lf mB os ∧
          DMGzQ prog gEnv m0 os0 m3 os sb soff flush dw lf i mB bg' ∧
          (∃ p ps, readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some p ∧
            readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some ps ∧ p < ps) ∧
          dmgMeasV prog.tags i dw.stBid s ≤ dmgMeasV prog.tags i dw.stBid (dmSV vv bg sb soff flush dw.stBid lf mA os)
        onBreak := fun _ => False, onContinue := fun _ => False,
        onReturn := (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf).onReturn,
        onGoto := fun _ _ => False }
      (dmSV vv bg sb soff flush dw.stBid lf mA os) dmgFullIf

/-- Named hypothesis: the byte copy of the copy loop. -/
def DMGzRdPut {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ vv bg mB, DMGzQ prog gEnv m0 os0 m3 os sb soff flush dw lf i mB bg →
    (∃ p ps, readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some p ∧
      readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some ps ∧ p < ps) →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { normal := fun s2 => ∃ x : BitVec 32, ∃ bg' mC, s2 = dmSV (.int .i32 x) bg' sb soff flush dw.stBid lf mC os ∧
          (x ≠ 0 → DMGzQ prog gEnv m0 os0 m3 os sb soff flush dw lf i mC bg' ∧
            dmgMeasV prog.tags i dw.stBid s2 < dmgMeasV prog.tags i dw.stBid (dmSV vv bg sb soff flush dw.stBid lf mB os)) ∧
          (x = 0 → DMGzQx prog gEnv m0 os0 m3 os sb soff flush dw lf i mC bg')
        onBreak := fun _ => False, onContinue := fun _ => False,
        onReturn := (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf).onReturn,
        onGoto := fun _ _ => False }
      (dmSV vv bg sb soff flush dw.stBid lf mB os) [dmgRdC (dmgFld i), dmgPutV]

theorem dmg_meas_mem {tags : TypeEnv} {i : Nat} {st : BlockId} {vv vv' : Val} {bg bg' : Nat} {sb : BlockId}
    {soff : Int64} {flush : BitVec IntKind.i32.bits} {lf : Int} {m : Mem} {os : OSState} :
    dmgMeasV tags i st (dmSV vv bg sb soff flush st lf m os) = dmgMeasV tags i st (dmSV vv' bg' sb soff flush st lf m os) :=
  rfl

theorem dmGzBodyStep_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat)
    (hf : DMGzFullStep h userExt B i) (hr : DMGzRdPut h userExt B i) : DMGzBodyStep h userExt B i := by
  intro m mc m3 os sb soff flush st lf dw hc vv bg mA hq
  have hf' := hf m mc m3 os sb soff flush st lf dw hc vv bg mA hq
  have hr' := hr m mc m3 os sb soff flush st lf dw hc
  unfold dmgBodyC
  dsimp only [dmSV]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine vcStmtGen_mono ?_ hf'
  refine ⟨fun s hs => ?_, fun _ h => h.elim, fun _ h => h.elim, fun _ _ _ h => h, fun _ _ h => h.elim⟩
  obtain ⟨bg', mB, rfl, hqB, hpB, hmB⟩ := hs
  refine vcStmtListGen_mono ?_ (hr' vv bg' mB hqB hpB)
  refine ⟨fun s2 hs2 => ?_, fun _ h => h.elim, fun _ h => h.elim, fun _ _ _ h => h, fun _ _ h => h.elim⟩
  obtain ⟨x, bg'', mC, rfl, hx1, hx0⟩ := hs2
  refine ⟨x, bg'', mC, by simp [dmSV, dmRegs3, SymState.exitBlock], fun hx => ⟨(hx1 hx).1, ?_⟩, hx0⟩
  have h1 := (hx1 hx).2
  exact Nat.lt_of_lt_of_le h1 hmB

end Zlib.Proof.DeflateMainGz
