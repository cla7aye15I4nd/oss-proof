import Zlib.Proof.Deflate.Main.Gz.Seq
import Zlib.Proof.Deflate.Main.Init.Hdr

/-!
# `deflate()` — the GZIP_STATE block body (`Zlib.Proof.DeflateMainGzGzip`)

`dmgThen 0` = `{ strm->adler = crc32(0L, Z_NULL, 0); put_byte(s, 31); put_byte(s, 139); put_byte(s, 8);
if (s->gzhead == Z_NULL) { … } else { … } }`. `dmGzBody0_of`: `DMGzBody 0` from three sub-segments:
`DMGzCrc` (the `crc32` assignment), `DMGzMagic` (the three magic bytes), `DMGzIfNull` (the `gzhead` test
with both branches). Note: the pinned x86-64 Linux build's `OS_CODE` is 3.
-/

namespace Zlib.Proof.DeflateMainGz

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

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

/-- `strm->adler` was written (after the `crc32` call's read-only extension `mm → m7`, only bytes 96..104 of
the stream struct changed). -/
def DMGzAdlerSet (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (mm m1 : Mem) (os : OSState)
    (sb : BlockId) (soff : Int64) (dw : DeflateWitness) : Prop :=
  (∃ m7, ROExt mm m7 ∧ MemMutRange m7 m1 sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 104)) ∧
  (∃ c, readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "adler" = some c) ∧
  DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw ∧ LibGlobalsOk prog gEnv m0 os0 m1 os

/-- `k` bytes appended to `pending_buf`; nothing else changed outside the state block and `pending_buf`. -/
def DMGzBytesOut (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (mA mB : Mem) (os : OSState)
    (sb : BlockId) (soff : Int64) (dw : DeflateWitness) (k : Nat) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 mB os ∧
  DeflateStateInv prog.tags gEnv mB (.ptr sb soff) dw ∧
  (∀ p, readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "pending" = some p →
    readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some (p + k)) ∧
  (∀ fld, fld ≠ "pending" → readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld =
    readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" fld) ∧
  LocalEffect mA mB os os [] (fun b => b = dw.stBid ∨ b = dw.pbufBid) (fun _ => False) (fun _ => False) ∧
  FramePreserved mA mB (fun b => b = dw.stBid ∨ b = dw.pbufBid) ∧
  StackPostPreserved mA mB (fun _ => False) ∧ NoHeapLeak mA mB (fun _ => False)

/-- The statements of the GZIP block. -/
def dmgG : List AnnStmt := match dmgThen 0 with | .block l => l | _ => []
def dmgG0 : AnnStmt := dmgG.headD (.block [])

theorem dmg_then0 : dmgThen 0 = .block (dmgG0 :: dmgG.drop 1) := rfl
theorem dmg_g_split : dmgG0 :: dmgG.drop 1 = [dmgG0] ++ ((dmgG.drop 1).take 3 ++ dmgG.drop 4) := rfl

/-- The block continuation of the GZIP block. -/
abbrev dmgK0 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (st : BlockId) (dw : DeflateWitness) (lf : Int) : ContPost :=
  dmBlkK { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
    normal := dmgJ prog gEnv m0 os0 m3 os sb soff flush st dw lf 1 }

/-- Named hypothesis: `strm->adler = crc32(0L, Z_NULL, 0);`. -/
def DMGzCrc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some 57 →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { dmgK0 prog gEnv m0 os0 m3 os sb soff flush st dw lf with
        normal := fun s' => ∃ m1, DMGzAdlerSet prog gEnv m0 os0 mm m1 os sb soff dw ∧ s' = dmS sb soff flush st lf m1 os }
      (dmS sb soff flush st lf mm os) [dmgG0]

/-- Named hypothesis: `put_byte(s, 31); put_byte(s, 139); put_byte(s, 8);`. -/
def DMGzMagic {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some 57 →
    ∀ m1, DMGzAdlerSet prog gEnv m0 os0 mm m1 os sb soff dw →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { dmgK0 prog gEnv m0 os0 m3 os sb soff flush st dw lf with
        normal := fun s' => ∃ m2, DMGzBytesOut prog gEnv m0 os0 m1 m2 os sb soff dw 3 ∧
          s' = dmS sb soff flush st lf m2 os }
      (dmS sb soff flush st lf m1 os) ((dmgG.drop 1).take 3)

/-- Named hypothesis: `if (s->gzhead == Z_NULL) { … } else { … }` after the magic bytes. -/
def DMGzIfNull {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some 57 →
    ∀ m1, DMGzAdlerSet prog gEnv m0 os0 mm m1 os sb soff dw →
    ∀ m2, DMGzBytesOut prog gEnv m0 os0 m1 m2 os sb soff dw 3 →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmgK0 prog gEnv m0 os0 m3 os sb soff flush st dw lf)
      (dmS sb soff flush st lf m2 os) (dmgG.drop 4)

theorem dmGzBody0_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hcrc : DMGzCrc h userExt B) (hmag : DMGzMagic h userExt B)
    (hif : DMGzIfNull h userExt B) : DMGzBody h userExt B 0 := by
  intro m mc m3 os sb soff flush st lf dw hc mm hi _ hs
  rw [dmg_then0]
  dsimp only [dmS]
  rw [vcStmtGen_block_cons_mk, dmg_g_split]
  refine vcStmtListGen_append (J := fun s' => ∃ m1, DMGzAdlerSet prog gEnv m0 os0 mm m1 os sb soff dw ∧
      s' = dmS sb soff flush st lf m1 os) (fun _ => rfl) (fun _ => rfl)
    (hcrc m mc m3 os sb soff flush st lf dw hc mm hi hs) ?_
  rintro s' ⟨m1, ha, rfl⟩
  refine vcStmtListGen_append (J := fun s' => ∃ m2, DMGzBytesOut prog gEnv m0 os0 m1 m2 os sb soff dw 3 ∧
      s' = dmS sb soff flush st lf m2 os) (fun _ => rfl) (fun _ => rfl)
    (hmag m mc m3 os sb soff flush st lf dw hc mm hi hs m1 ha) ?_
  rintro s' ⟨m2, hb, rfl⟩
  exact hif m mc m3 os sb soff flush st lf dw hc mm hi hs m1 ha m2 hb

end Zlib.Proof.DeflateMainGz
