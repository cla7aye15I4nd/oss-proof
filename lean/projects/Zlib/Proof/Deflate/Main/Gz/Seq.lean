import Zlib.Proof.Deflate.Main.Gz.Basic

/-!
# `deflate()` — composition of the five gzip status blocks (`Zlib.Proof.DeflateMainGzSeq`)

`dmGzStatesC_of`: `DMGzStatesC` (the gzip states from `DMGzPreC` to `DMDispPreC` or a return) from the five
block-body hypotheses `DMGzBody i` (`i = 0 … 4`: GZIP, EXTRA, NAME, COMMENT, HCRC).
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

def dmgL : List Int := [57, 69, 73, 91, 103]

/-- Normal continuation after block `j - 1`. -/
def dmgJ (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (st : BlockId) (dw : DeflateWitness) (lf : Int) (j : Nat) :
    SymState → Prop :=
  fun s' => ∃ mm', DMGzInv prog gEnv m0 os0 m3 mm' os sb soff flush dw lf ∧ dmgNotIn prog mm' dw (dmgL.take j) ∧
    s' = dmS sb soff flush st lf mm' os

/-- The common context of the gzip-state obligations. -/
def DMGzCtx (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m mc m3 : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (st : BlockId) (lf : Int) (dw : DeflateWitness) : Prop :=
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
  DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw

/-- Named hypothesis: the body of status block `i`, entered with `status = dmgK i`. -/
def DMGzBody {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf → dmgNotIn prog mm dw (dmgL.take i) →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some (dmgK i) →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
        normal := dmgJ prog gEnv m0 os0 m3 os sb soff flush st dw lf (i + 1) }
      (dmS sb soff flush st lf mm os) (dmgThen i)

/-- `DMGzStates` against the corrected boundary predicates. -/
def DMGzStatesC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzPreC prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
        normal := fun s' => ∃ mm', DMDispPreC prog gEnv m0 os0 m3 mm' os sb soff flush dw lf ∧
          s' = dmS sb soff flush st lf mm' os }
      (dmS sb soff flush st lf mm os) dmGzStmts

theorem dmg_take_succ : ∀ i, i < 5 → ∀ sv : Int, sv ∉ dmgL.take i → sv ≠ dmgK i → sv ∉ dmgL.take (i + 1)
  | 0, _, sv, _, h2 => by simp [dmgL, dmgK] at h2 ⊢; exact h2
  | 1, _, sv, h1, h2 => by simp [dmgL, dmgK] at h1 h2 ⊢; omega
  | 2, _, sv, h1, h2 => by simp [dmgL, dmgK] at h1 h2 ⊢; omega
  | 3, _, sv, h1, h2 => by simp [dmgL, dmgK] at h1 h2 ⊢; omega
  | 4, _, sv, h1, h2 => by simp [dmgL, dmgK] at h1 h2 ⊢; omega

theorem dmg_k_mem : ∀ i, i < 5 → dmgK i ∈ ([57, 69, 73, 91, 103] : List Int)
  | 0, _ => by decide
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | 4, _ => by decide

theorem dmg_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {flush : BitVec IntKind.i32.bits} {lf : Int} {dw : DeflateWitness} (i : Nat) (hi : i < 5)
    (hb : ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf → dmgNotIn prog mm dw (dmgL.take i) →
      readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some (dmgK i) →
      vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
        { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
          normal := dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf (i + 1) }
        (dmS sb soff flush dw.stBid lf mm os) (dmgThen i))
    (mm : Mem) (hinv : DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf)
    (hnot : dmgNotIn prog mm dw (dmgL.take i)) :
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
        normal := dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf (i + 1) }
      (dmS sb soff flush dw.stBid lf mm os) [dmgBlk i] := by
  obtain ⟨sv, hsv, hsvm⟩ := hinv.1.2.2.1.1.2.2.2.2.2.2.2.2.1
  dsimp only [dmS]
  rw [vcStmtListGen_singleton_mk, dmg_blk_eq i hi]
  obtain ⟨suf, rad, sym, hl⟩ := dmg_lit i hi
  rw [hl]
  exact dmg_status_if h userExt B hsv hsvm (dmg_k_mem i hi) (fun e => hb mm hinv hnot (e ▸ hsv))
    (fun hne => ⟨mm, hinv, fun sv' hsv' => by
      rw [hsv] at hsv'; injection hsv' with e; subst e
      exact dmg_take_succ i hi sv (hnot sv hsv) hne, rfl⟩)

theorem dmGzStatesC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (b0 : DMGzBody h userExt B 0) (b1 : DMGzBody h userExt B 1) (b2 : DMGzBody h userExt B 2)
    (b3 : DMGzBody h userExt B 3) (b4 : DMGzBody h userExt B 4) : DMGzStatesC h userExt B := by
  intro m mc m3 os sb soff flush st lf dw hc mm hp
  have hdw : dw.stBid = st := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hdw
  rw [dmg_stmts, show [dmgBlk 4] = [dmgBlk 4] ++ [] from rfl]
  refine vcStmtListGen_append (J := dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf 1)
    (fun _ => rfl) (fun _ => rfl) (dmg_step h userExt B 0 (by decide) (b0 _ _ _ _ _ _ _ _ _ _ hc) mm
      (dmgInv_of_pre hp) (fun _ _ => by simp [dmgL])) ?_
  rintro s' ⟨mm1, hi1, hn1, rfl⟩
  refine vcStmtListGen_append (J := dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf 2)
    (fun _ => rfl) (fun _ => rfl) (dmg_step h userExt B 1 (by decide) (b1 _ _ _ _ _ _ _ _ _ _ hc) mm1 hi1 hn1) ?_
  rintro s' ⟨mm2, hi2, hn2, rfl⟩
  refine vcStmtListGen_append (J := dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf 3)
    (fun _ => rfl) (fun _ => rfl) (dmg_step h userExt B 2 (by decide) (b2 _ _ _ _ _ _ _ _ _ _ hc) mm2 hi2 hn2) ?_
  rintro s' ⟨mm3, hi3, hn3, rfl⟩
  refine vcStmtListGen_append (J := dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf 4)
    (fun _ => rfl) (fun _ => rfl) (dmg_step h userExt B 3 (by decide) (b3 _ _ _ _ _ _ _ _ _ _ hc) mm3 hi3 hn3) ?_
  rintro s' ⟨mm4, hi4, hn4, rfl⟩
  refine vcStmtListGen_append (J := dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf 5)
    (fun _ => rfl) (fun _ => rfl) (dmg_step h userExt B 4 (by decide) (b4 _ _ _ _ _ _ _ _ _ _ hc) mm4 hi4 hn4) ?_
  rintro s' ⟨mm5, hi5, hn5, rfl⟩
  dsimp only [dmS]
  rw [vcStmtListGen_nil_mk]
  exact ⟨mm5, dmgDisp_of_inv hi5 hn5, rfl⟩

end Zlib.Proof.DeflateMainGz
