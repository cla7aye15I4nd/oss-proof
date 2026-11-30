import Zlib.Proof.Deflate.Main.Gz.Stw

/-!
# `deflate()` — EXTRA / NAME / COMMENT / HCRC block skeletons (`Zlib.Proof.DeflateMainGzBlk`)

Each of these block bodies is `{ if (…gzhead…) { … } s->status = NEXT; … }`. Proved here: the split, the
`status` write (`dmg_status_write`) and, for HCRC, the trailing flush-and-return (`dmg_flush_ret`).
Remaining per block: the VC of the leading `if` (`DMGzIfVC i`) and a pure step (`DMGzStStep i`,
`DMGzHcrcFin`).
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

def dmgIfI (i : Nat) : AnnStmt := match dmgThen i with | .block (a :: _) => a | x => x
def dmgRestI (i : Nat) : List AnnStmt := match dmgThen i with | .block (_ :: l) => l | _ => []

theorem dmg_thenI : ∀ i, 1 ≤ i → i < 5 → dmgThen i = .block (dmgIfI i :: dmgRestI i)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl

/-- The next status written by block `i`. -/
def dmgK' : Nat → Int
  | 1 => 73 | 2 => 91 | 3 => 103 | _ => 113

theorem dmg_restI : ∀ i, 1 ≤ i → i < 4 → ∃ suf rad sym,
    dmgRestI i = [.expr (.assign .eq (.arrow (.var "s") "status") (.lit (dmgK' i) .i32 suf rad sym))]
  | 1, _, _ => ⟨_, _, _, rfl⟩
  | 2, _, _ => ⟨_, _, _, rfl⟩
  | 3, _, _ => ⟨_, _, _, rfl⟩

theorem dmg_rest4 : ∃ suf rad sym, dmgRestI 4 =
    [.expr (.assign .eq (.arrow (.var "s") "status") (.lit 113 .i32 suf rad sym)), dmgFpCall, dmgIfPend] :=
  ⟨_, _, _, rfl⟩

theorem dmg_exit (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits) (st : BlockId) (lf : Int)
    (m : Mem) (os : OSState) : (dmS sb soff flush st lf m os).exitBlock 4 0 = dmS sb soff flush st lf m os := by
  simp [dmS, dmRegs3, SymState.exitBlock]

/-- What the leading `if` of block `i` leaves (status still `dmgK i`). -/
def DMGzIfOut (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 mm' : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) (lf : Int) (i : Nat) : Prop :=
  DMMid prog gEnv m0 os0 m3 mm' os sb soff flush dw lf ∧
  readIntField? prog.tags mm' (.ptr dw.stBid 0) "internal_state" "status" = some (dmgK i) ∧
  (i < 4 → dmgHdr prog mm' sb soff dw) ∧ dmgLex prog m3 mm' sb soff flush dw ∧
  readNatField? prog.tags mm' (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 ∧
  readField? prog.tags mm' (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0)

/-- Named hypothesis: the VC of the leading `if` of block `i` (`1 ≤ i ≤ 4`). -/
def DMGzIfVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf → dmgNotIn prog mm dw (dmgL.take i) →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some (dmgK i) →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { dmBlkK { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
          normal := dmgJ prog gEnv m0 os0 m3 os sb soff flush st dw lf (i + 1) } with
        normal := fun s' => ∃ mm', DMGzIfOut prog gEnv m0 os0 m3 mm' os sb soff flush dw lf i ∧
          s' = dmS sb soff flush st lf mm' os }
      (dmS sb soff flush st lf mm os) [dmgIfI i]

/-- Named hypothesis (pure): the `status` write of block `i` (`1 ≤ i ≤ 3`) re-establishes the invariant. -/
def DMGzStStep (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (i : Nat) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm', DMGzIfOut prog gEnv m0 os0 m3 mm' os sb soff flush dw lf i →
    ∀ m', MemMutRange mm' m' dw.stBid 8 12 →
    readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "status" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (dmgK' i))) →
    DMGzInv prog gEnv m0 os0 m3 m' os sb soff flush dw lf ∧ dmgNotIn prog m' dw (dmgL.take (i + 1))

/-- Named hypothesis (pure): HCRC tail — after `status = BUSY_STATE`, the `flush_pending` precondition, the
`Z_OK` return post, and the invariant on fall-through. -/
def DMGzHcrcFin (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm', DMGzIfOut prog gEnv m0 os0 m3 mm' os sb soff flush dw lf 4 →
    ∀ m', MemMutRange mm' m' dw.stBid 8 12 →
    readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "status" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits 113)) →
    FlushPendingPre prog gEnv m0 os0 m' os [.ptr sb soff] ∧ DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw ∧
    (∀ mB, FrozenFlushPendingPost prog gEnv m0 os0 m' os [.ptr sb soff] .void mB os →
      (∀ p, readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some p → p ≠ 0 →
        ∀ mC, MemMutRange mB mC dw.stBid 76 80 →
        readField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
        DeflatePostWFCL prog gEnv m0 os0 lf m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 0) mC os) ∧
      (readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some 0 →
        DMGzInv prog gEnv m0 os0 m3 mB os sb soff flush dw lf ∧ dmgNotIn prog mB dw (dmgL.take 5)))

theorem dmGzBodyI_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) (hi1 : 1 ≤ i) (hi3 : i < 4)
    (hif : DMGzIfVC h userExt B i) (hst : DMGzStStep prog gEnv m0 os0 i) : DMGzBody h userExt B i := by
  intro m mc m3 os sb soff flush st lf dw hc mm hinv hn hs
  have hif' := hif m mc m3 os sb soff flush st lf dw hc mm hinv hn hs
  have hst' := hst m mc m3 os sb soff flush st lf dw hc
  have hdw : dw.stBid = st := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hdw
  obtain ⟨suf, rad, sym, hr⟩ := dmg_restI i hi1 hi3
  rw [dmg_thenI i hi1 (by omega)]
  dsimp only [dmS]
  rw [vcStmtGen_block_cons_mk, hr, show ∀ a b : AnnStmt, [a, b] = [a] ++ [b] from fun _ _ => rfl]
  have hlab : ∀ lbl, AnnStmt.annHasLabelList lbl [dmgIfI i] = false := by
    intro lbl
    have e : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases e with rfl | rfl | rfl <;> rfl
  refine vcStmtListGen_append (J := fun s' => ∃ mm', DMGzIfOut prog gEnv m0 os0 m3 mm' os sb soff flush dw lf i ∧
      s' = dmS sb soff flush dw.stBid lf mm' os) hlab (fun _ => rfl) hif' ?_
  rintro s' ⟨mm', ho, rfl⟩
  dsimp only [dmS]
  rw [vcStmtListGen_singleton_mk]
  refine dmg_status_write h userExt B ho.1.2.2.1 (fun m' hmut hrd => ?_)
  show dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf (i + 1)
    ((dmS sb soff flush dw.stBid lf m' os).exitBlock 4 0)
  rw [dmg_exit]
  obtain ⟨hi', hn'⟩ := hst' mm' ho m' hmut hrd
  exact ⟨m', hi', hn', rfl⟩

theorem dmGzBody4_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hif : DMGzIfVC h userExt B 4) (hfin : DMGzHcrcFin prog gEnv m0 os0) : DMGzBody h userExt B 4 := by
  intro m mc m3 os sb soff flush st lf dw hc mm hinv hn hs
  have hif' := hif m mc m3 os sb soff flush st lf dw hc mm hinv hn hs
  have hfin' := hfin m mc m3 os sb soff flush st lf dw hc
  have hdw : dw.stBid = st := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hdw
  obtain ⟨suf, rad, sym, hr⟩ := dmg_rest4
  rw [dmg_thenI 4 (by decide) (by decide)]
  dsimp only [dmS]
  rw [vcStmtGen_block_cons_mk, hr,
    show ∀ a b c d : AnnStmt, [a, b, c, d] = [a] ++ ([b] ++ [c, d]) from fun _ _ _ _ => rfl]
  refine vcStmtListGen_append (J := fun s' => ∃ mm', DMGzIfOut prog gEnv m0 os0 m3 mm' os sb soff flush dw lf 4 ∧
      s' = dmS sb soff flush dw.stBid lf mm' os) (fun _ => rfl) (fun _ => rfl) hif' ?_
  rintro s' ⟨mm', ho, rfl⟩
  refine vcStmtListGen_append (J := fun s' => ∃ m', MemMutRange mm' m' dw.stBid 8 12 ∧
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "status" =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits 113)) ∧ s' = dmS sb soff flush dw.stBid lf m' os)
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · dsimp only [dmS]
    rw [vcStmtListGen_singleton_mk]
    exact dmg_status_write h userExt B ho.1.2.2.1 (fun m' hmut hrd => ⟨m', hmut, hrd, rfl⟩)
  rintro s' ⟨m', hmut, hrd, rfl⟩
  obtain ⟨hfp, hinv', hpost⟩ := hfin' mm' ho m' hmut hrd
  refine dmg_flush_ret h userExt B hfp hinv' (fun mB hpo p hp hp0 mC hmC hrdC => (hpost mB hpo).1 p hp hp0 mC hmC hrdC)
    (fun mB hpo hp0 => ?_)
  show dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf (4 + 1)
    ((dmS sb soff flush dw.stBid lf mB os).exitBlock 4 0)
  rw [dmg_exit]
  obtain ⟨hi', hn'⟩ := (hpost mB hpo).2 hp0
  exact ⟨mB, hi', hn', rfl⟩

end Zlib.Proof.DeflateMainGz
