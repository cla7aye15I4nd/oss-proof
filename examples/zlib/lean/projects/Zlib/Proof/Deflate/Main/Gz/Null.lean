import Zlib.Proof.Deflate.Main.Gz.Gzip
import Zlib.Proof.Deflate.Main.Gz.Blk

/-!
# `deflate()` — GZIP_STATE: `if (s->gzhead == Z_NULL) { … } else { … }` (`Zlib.Proof.DeflateMainGzNull`)

`dmGzIfNull_of`: `DMGzIfNull` from the two branch hypotheses (`DMGzNullThen`, `DMGzNullElse`);
`dmGzNullThen_of`: the NULL branch (`5 × put_byte(0)`, level byte, `OS_CODE`, `status = BUSY_STATE`,
flush-and-return) from `DMGzNullBytes` (VC of the 7 bytes) and the pure tail `DMGzNullFin`.
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

def dmgNullIf : AnnStmt := (dmgG.drop 4).headD (.block [])
def dmgNullCond : CExpr := match dmgNullIf with | .ifStmt c _ _ => c | _ => .lit 0
def dmgNullThen : AnnStmt := match dmgNullIf with | .ifStmt _ t _ => t | x => x
def dmgNullElse : AnnStmt := match dmgNullIf with | .ifStmt _ _ (some f) => f | x => x

theorem dmg_null_eq : dmgG.drop 4 = [.ifStmt dmgNullCond dmgNullThen (some dmgNullElse)] := rfl

/-- Named hypothesis: the `gzhead == NULL` branch. -/
def DMGzNullThen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some 57 →
    ∀ m1, DMGzAdlerSet prog gEnv m0 os0 mm m1 os sb soff dw →
    ∀ m2, DMGzBytesOut prog gEnv m0 os0 m1 m2 os sb soff dw 3 →
    readField? prog.tags m2 (.ptr st 0) "internal_state" "gzhead" = some .null →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmgK0 prog gEnv m0 os0 m3 os sb soff flush st dw lf)
      (dmS sb soff flush st lf m2 os) dmgNullThen

/-- Named hypothesis: the `gzhead != NULL` branch. -/
def DMGzNullElse {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some 57 →
    ∀ m1, DMGzAdlerSet prog gEnv m0 os0 mm m1 os sb soff dw →
    ∀ m2, DMGzBytesOut prog gEnv m0 os0 m1 m2 os sb soff dw 3 →
    ∀ hb ho, readField? prog.tags m2 (.ptr st 0) "internal_state" "gzhead" = some (.ptr hb ho) →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmgK0 prog gEnv m0 os0 m3 os sb soff flush st dw lf)
      (dmS sb soff flush st lf m2 os) dmgNullElse

theorem dmGzIfNull_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (ht : DMGzNullThen h userExt B) (he : DMGzNullElse h userExt B) :
    DMGzIfNull h userExt B := by
  intro m mc m3 os sb soff flush st lf dw hc mm hi hs m1 ha m2 hb
  have ht' := ht m mc m3 os sb soff flush st lf dw hc mm hi hs m1 ha m2 hb
  have he' := he m mc m3 os sb soff flush st lf dw hc mm hi hs m1 ha m2 hb
  have hdw : dw.stBid = st := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hdw
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨gz, hgz, hgzs⟩ := hb.2.1.1.2.2.2.2.2.2.2.2.2.2.1
  rw [dmg_null_eq]
  dsimp only [dmS]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_some_mk]
  dsimp only [dmgNullCond, dmgNullIf, dmgG, dmgThen, dmgBlk, dmGzStmts, dmStmts, deflateMainAnn,
    deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append,
    List.nil_append]
  simp only [List.drop, List.take, List.headD, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3]
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "gzhead") (b := dw.stBid)
    (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact hgz
  rcases hgzs with rfl | ⟨gb, go, rfl⟩
  · vc_steps
    simp only [dm_one, dm_one', dm_zero, dm_zero', not_true_eq_false, not_false_eq_true, false_implies,
      true_implies, and_true, true_and]
    exact ht' hgz
  · vc_steps
    simp only [dm_one, dm_one', dm_zero, dm_zero', not_true_eq_false, not_false_eq_true, false_implies,
      true_implies, and_true, true_and]
    exact he' gb go hgz

/-- The statements of the NULL branch. -/
def dmgNT : List AnnStmt := match dmgNullThen with | .block l => l | _ => []

theorem dmg_nt_eq : dmgNullThen = .block (dmgNT.headD (.block []) :: dmgNT.drop 1) := rfl
theorem dmg_nt_split : dmgNT.headD (.block []) :: dmgNT.drop 1 = dmgNT.take 7 ++ ([dmgNT.getD 7 (.block [])] ++
    [dmgFpCall, dmgIfPend]) := rfl
theorem dmg_nt_st : ∃ suf rad sym, dmgNT.getD 7 (.block []) =
    .expr (.assign .eq (.arrow (.var "s") "status") (.lit 113 .i32 suf rad sym)) := ⟨_, _, _, rfl⟩

/-- Named hypothesis: the 7 header bytes of the NULL branch (5 zeros, the level byte, `OS_CODE`). -/
def DMGzNullBytes {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some 57 →
    ∀ m1, DMGzAdlerSet prog gEnv m0 os0 mm m1 os sb soff dw →
    ∀ m2, DMGzBytesOut prog gEnv m0 os0 m1 m2 os sb soff dw 3 →
    readField? prog.tags m2 (.ptr st 0) "internal_state" "gzhead" = some .null →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { dmBlkK (dmgK0 prog gEnv m0 os0 m3 os sb soff flush st dw lf) with
        normal := fun s' => ∃ m4, DMGzBytesOut prog gEnv m0 os0 m2 m4 os sb soff dw 7 ∧
          s' = dmS sb soff flush st lf m4 os }
      (dmS sb soff flush st lf m2 os) (dmgNT.take 7)

/-- Named hypothesis (pure): the NULL-branch tail after `status = BUSY_STATE`: the `flush_pending`
precondition, the `Z_OK` return post, and the invariant on fall-through. -/
def DMGzNullFin (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some 57 →
    ∀ m1, DMGzAdlerSet prog gEnv m0 os0 mm m1 os sb soff dw →
    ∀ m2, DMGzBytesOut prog gEnv m0 os0 m1 m2 os sb soff dw 3 →
    readField? prog.tags m2 (.ptr st 0) "internal_state" "gzhead" = some .null →
    ∀ m4, DMGzBytesOut prog gEnv m0 os0 m2 m4 os sb soff dw 7 →
    ∀ m5, MemMutRange m4 m5 dw.stBid 8 12 →
    readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "status" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits 113)) →
    FlushPendingPre prog gEnv m0 os0 m5 os [.ptr sb soff] ∧ DeflateStateInv prog.tags gEnv m5 (.ptr sb soff) dw ∧
    (∀ mB, FrozenFlushPendingPost prog gEnv m0 os0 m5 os [.ptr sb soff] .void mB os →
      (∀ p, readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some p → p ≠ 0 →
        ∀ mC, MemMutRange mB mC dw.stBid 76 80 →
        readField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
        DeflatePostWFCL prog gEnv m0 os0 lf m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 0) mC os) ∧
      (readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some 0 →
        DMGzInv prog gEnv m0 os0 m3 mB os sb soff flush dw lf ∧ dmgNotIn prog mB dw (dmgL.take 1)))

theorem dmGzNullThen_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hby : DMGzNullBytes h userExt B)
    (hfin : DMGzNullFin prog gEnv m0 os0) : DMGzNullThen h userExt B := by
  intro m mc m3 os sb soff flush st lf dw hc mm hi hs m1 ha m2 hb hgz
  have hby' := hby m mc m3 os sb soff flush st lf dw hc mm hi hs m1 ha m2 hb hgz
  have hfin' := hfin m mc m3 os sb soff flush st lf dw hc mm hi hs m1 ha m2 hb hgz
  have hdw : dw.stBid = st := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hdw
  obtain ⟨suf, rad, sym, hst⟩ := dmg_nt_st
  rw [dmg_nt_eq]
  dsimp only [dmS]
  rw [vcStmtGen_block_cons_mk, dmg_nt_split, hst]
  refine vcStmtListGen_append (J := fun s' => ∃ m4, DMGzBytesOut prog gEnv m0 os0 m2 m4 os sb soff dw 7 ∧
      s' = dmS sb soff flush dw.stBid lf m4 os) (fun _ => rfl) (fun _ => rfl) hby' ?_
  rintro s' ⟨m4, hb4, rfl⟩
  refine vcStmtListGen_append (J := fun s' => ∃ m5, MemMutRange m4 m5 dw.stBid 8 12 ∧
      readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "status" =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits 113)) ∧ s' = dmS sb soff flush dw.stBid lf m5 os)
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · dsimp only [dmS]
    rw [vcStmtListGen_singleton_mk]
    exact dmg_status_write h userExt B hb4.2.1 (fun m' hmut hrd => ⟨m', hmut, hrd, rfl⟩)
  rintro s' ⟨m5, hmut, hrd, rfl⟩
  obtain ⟨hfp, hinv5, hpost⟩ := hfin' m4 hb4 m5 hmut hrd
  refine dmg_flush_ret h userExt B hfp hinv5
    (fun mB hpo p hp hp0 mC hmC hrdC => (hpost mB hpo).1 p hp hp0 mC hmC hrdC) (fun mB hpo hp0 => ?_)
  show dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf 1
    (((dmS sb soff flush dw.stBid lf mB os).exitBlock 4 0).exitBlock 4 0)
  rw [dmg_exit, dmg_exit]
  obtain ⟨hi', hn'⟩ := (hpost mB hpo).2 hp0
  exact ⟨mB, hi', hn', rfl⟩

end Zlib.Proof.DeflateMainGz
