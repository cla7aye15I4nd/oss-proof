import Zlib.Proof.Deflate.Main.Gz.Z9C

/-!
# `deflate()` gzip header states against the owner's `DMGzPre2` (`Zlib.Proof.DeflateMainGzZ9D`)

`DMGzStates2E`: the owner's `DMGzStates2` (entry `DMGzPre2`, which carries Z7 `sym_next = 0` and Z9 `dmGzIdx`)
with the annotation existential. `dmGzStates2E_proved`: from the EXTRA loop obligations only
(`DMGzXBody`, `DMGzXFin`); no gap hypothesis of this development (the gaps sit in the owner's bridge
`dmGzStates_of2pre`). `dmGzStates2E_of_frozen`: the frozen form implies this one.
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

def DMGzStates2E {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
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
    ∀ mm, DMGzPre2 prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    ∃ ann : List AnnStmt, AnnStmt.eraseList ann = AnnStmt.eraseList dmGzStmts ∧
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with normal := fun s' => ∃ mm', DMDispPre prog gEnv m0 os0 m3 mm' os sb soff flush dw lf ∧ s' = dmS sb soff flush st lf mm' os }
      (dmS sb soff flush st lf mm os) ann


theorem dmGzStates2E_of_frozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hs : DMGzStates2 h userExt B) : DMGzStates2E h userExt B :=
  fun m mc m3 os sb soff flush st lf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 dw a13 a14 a15 mm a16 =>
    ⟨dmGzStmts, rfl, hs m mc m3 os sb soff flush st lf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 dw a13 a14 a15 mm a16⟩

theorem dmGzStates2E_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (b0 : DMGzBodyJI h userExt B 0) (b4 : DMGzBody h userExt B 4)
    (t1 : DMGzThenEI h userExt B 1) (t2 : DMGzThenEI h userExt B 2) (t3 : DMGzThenE h userExt B 3) :
    DMGzStates2E h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm hp
  have hc : DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw :=
    ⟨hpre, hx, f1, f2, hmu, hlibc, hst, hno, hao, hlf, hmut, hrd, hdw, hinv, hinv3⟩
  obtain ⟨L1, b1⟩ := t1 _ _ _ _ _ _ _ _ _ _ hc
  obtain ⟨L2, b2⟩ := t2 _ _ _ _ _ _ _ _ _ _ hc
  obtain ⟨L3, b3⟩ := t3 _ _ _ _ _ _ _ _ _ _ hc
  refine ⟨dmgAnn L1 L2 L3, dmg_ann_erase L1 L2 L3, ?_⟩
  subst hdw
  have hpC : DMGzPreC prog gEnv m0 os0 m3 mm os sb soff flush dw lf := ⟨hp.1, hp.2.1⟩
  rw [show dmgAnn L1 L2 L3 = [.ifStmt (.binary .eq (.arrow (.var "s") "status") (dmgLit 0)) (dmgThen 0) none] ++
    ([dmgBlkA 1 L1] ++ ([dmgBlkA 2 L2] ++ ([dmgBlkA 3 L3] ++ ([dmgBlk 4] ++ [])))) from rfl]
  refine vcStmtListGen_append (J := dmgJI prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf 1)
    (fun _ => rfl) (fun _ => rfl) (dmg_stepTI h userExt B 0 (by decide) _ (b0 _ _ _ _ _ _ _ _ _ _ hc) mm
      (dmgInv_of_pre hpC) (fun _ _ => by simp [dmgL]) hp.2.2) ?_
  rintro s' ⟨mm1, hi1, hn1, hI1, rfl⟩
  refine vcStmtListGen_append (J := dmgJI prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf 2)
    (fun _ => rfl) (fun _ => rfl) (dmg_stepTI h userExt B 1 (by decide) _ b1 mm1 hi1 hn1 hI1) ?_
  rintro s' ⟨mm2, hi2, hn2, hI2, rfl⟩
  refine vcStmtListGen_append (J := dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf 3)
    (fun _ => rfl) (fun _ => rfl) (vcStmtListGen_mono ?_ (dmg_stepTI h userExt B 2 (by decide) _ b2 mm2 hi2 hn2 hI2)) ?_
  · exact ⟨fun _ ⟨mm', hi', hn', _, e⟩ => ⟨mm', hi', hn', e⟩, fun _ h => h, fun _ h => h, fun _ _ _ h => h,
      fun _ _ h => h⟩
  rintro s' ⟨mm3, hi3, hn3, rfl⟩
  refine vcStmtListGen_append (J := dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf 4)
    (fun _ => rfl) (fun _ => rfl) (dmg_stepT h userExt B 3 (by decide) _ b3 mm3 hi3 hn3) ?_
  rintro s' ⟨mm4, hi4, hn4, rfl⟩
  refine vcStmtListGen_append (J := dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf 5)
    (fun _ => rfl) (fun _ => rfl) (dmg_step h userExt B 4 (by decide) (b4 _ _ _ _ _ _ _ _ _ _ hc) mm4 hi4 hn4) ?_
  rintro s' ⟨mm5, hi5, hn5, rfl⟩
  dsimp only [dmS]
  rw [vcStmtListGen_nil_mk]
  exact ⟨mm5, dmgDisp_of_inv hi5 hn5, rfl⟩

theorem dmGzStates2E_proved {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (xb : DMGzXBody h userExt B) (xf : DMGzXFin h userExt B) : DMGzStates2E h userExt B :=
  dmGzStates2E_of h userExt B
    (dmGzBody0I_of h userExt B (dmGzCrc_of h userExt B) (dmGzMagic_of h userExt B)
      (dmGzIfNullI_of h userExt B (dmGzNullThenI_of h userExt B (dmGzNullBytes_of h userExt B) (dmGzNullFinI_of h))
        (dmGzNullElseI_of h userExt B (dmGzElseFinI_of h))))
    (dmGzBody4_of h userExt B (dmGzIfVC4_of h userExt B (dmGzHThen_of h userExt B)) (dmGzHcrcFin_of h))
    (dmGzThenEI_of h userExt B 1 (by decide) (by decide) (dmGzIfThenE1_of h userExt B xb xf))
    (dmGzThenEI_of h userExt B 2 (by decide) (by decide)
      (dmGzIfThenE2_of h userExt B
        (dmGzBodyStep_of h userExt B 2
          (dmGzFullStep_of h userExt B 2 (by decide) (by decide) (dmGzFlushPure_of h 2 (by decide) (by decide)))
          (dmGzRdPut_of h userExt B 2 (by decide) (by decide)))
        (dmGzLoopFin2_of h userExt B)))
    (dmGzThenE_of h userExt B 3 (by decide) (by decide) (fun h3 => absurd h3 (by decide))
      (dmGzIfThenE3_of h userExt B
        (dmGzBodyStep_of h userExt B 3
          (dmGzFullStep_of h userExt B 3 (by decide) (by decide) (dmGzFlushPure_of h 3 (by decide) (by decide)))
          (dmGzRdPut_of h userExt B 3 (by decide) (by decide)))
        (dmGzLoopFin3_of h userExt B)))

/-- Bridge to the form consumed by the owner's `dm7TailS_of_parts`: the owner's entry gaps turn
`DMGzStates2E` into `DMGzStatesE` (same shape as `dmGzStates_of2pre`). -/
theorem dmGzStatesE_of_2E {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (g7 : DMGzGapZ7 prog gEnv m0 os0) (g9 : DMGzGapZ9 prog gEnv m0 os0) (hs : DMGzStates2E h userExt B) :
    DMGzStatesE h userExt B :=
  fun m mc m3 os sb soff flush st lf hpre hx f0 f5 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm hp =>
    hs m mc m3 os sb soff flush st lf hpre hx f0 f5 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm
      ⟨hp, g7 _ _ _ _ _ _ _ _ hp, g9 _ _ _ _ _ _ _ _ hp⟩

end Zlib.Proof.DeflateMainGz
