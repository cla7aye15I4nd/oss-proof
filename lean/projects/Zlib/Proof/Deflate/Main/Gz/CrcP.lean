import Zlib.Proof.Deflate.Main.Gz.HThen

/-!
# `deflate()` GZIP_STATE — `DMGzCrc` proved (`Zlib.Proof.DeflateMainGzCrcP`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxHeartbeats 1600000

theorem dmg_g0_eq : dmgG0 = dmgCrcAssign := rfl

/-- The `adler` write of a `crc32` call keeps the invariant and the library globals. -/
theorem dmg_adler_facts {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {mA m7 mC : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {sblk : Block} {bv : BitVec 64}
    (hinvA : DeflateStateInv prog.tags gEnv mA (.ptr sb soff) dw) (hlibA : LibGlobalsOk prog gEnv m0 os0 mA os)
    (hsbo : sb ∉ dw.ownedList) (hsb : mA.blocks sb = some sblk) (hne : sb ≠ os.errnoBlk)
    (hm0sb : (m0.blocks sb).isNone = true) (hs0 : 0 ≤ soff.toInt) (hs1 : soff.toInt + 112 < 2 ^ 63)
    (hro : ROExt mA m7) (hmut : MemMutRange m7 mC sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 104))
    (hrd : readField? prog.tags mC (.ptr sb soff) "z_stream_s" "adler" = some (.int .u64 bv)) :
    DeflateStateInv prog.tags gEnv mC (.ptr sb soff) dw ∧ LibGlobalsOk prog gEnv m0 os0 mC os ∧
    (∃ c, readNatField? prog.tags mC (.ptr sb soff) "z_stream_s" "adler" = some c) := by
  have hltA : ∀ b, (mA.blocks b).isSome = true → b < mA.nextBlock := fun b hb => by
    cases hm : mA.blocks b with
    | none => simp [hm] at hb
    | some _ => exact lt_nextBlock_of_some hm
  have h7 : ∀ b, (mA.blocks b).isSome = true → m7.blocks b = mA.blocks b := fun b hb => hro.2.1 b (hltA b hb)
  have h4 : ∀ b, b ≠ sb → (mA.blocks b).isSome = true → mC.blocks b = mA.blocks b :=
    fun b hb hs' => (hmut.2.1 b hb).trans (h7 b hs')
  have hsb7 : m7.blocks sb = some sblk := (h7 sb (by simp [hsb])).trans hsb
  have hzs := dmg_zs_rf h hmut hsb7 hne hs0 hs1
  have hZ : ∀ fld, fld ≠ "adler" → readField? prog.tags mC (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags mA (.ptr sb soff) "z_stream_s" fld :=
    fun fld hf => (hzs fld hf).trans (readField?_congr_block _ (h7 sb (by simp [hsb])))
  have hadl : ∃ c, readNatField? prog.tags mC (.ptr sb soff) "z_stream_s" "adler" = some c :=
    ⟨bv.toNat, by unfold readNatField?; rw [hrd]; simp [IntKind.signed]⟩
  refine ⟨dmg_inv_adler (fun b hb => ?_) ⟨hZ _ (by decide), hZ _ (by decide), hZ _ (by decide), hZ _ (by decide)⟩
      hadl hinvA, ?_, hadl⟩
  · obtain ⟨blk, hblk, _⟩ := hinvA.owned_heap b hb
    exact h4 b (fun e => hsbo (e ▸ hb)) (by simp [hblk])
  have hle := LocalEffect.trans_noAlloc (mr := [(sb, soff.toInt.toNat + 96, soff.toInt.toNat + 104)])
    (S := fun _ => False) (LocalEffect.of_roExt (os := os) hro)
    (LocalEffect.of_memMutRange (os := os) hmut (by simp [hsb7]))
    (fun _ _ h => False.elim (inMutRanges_nil _ _ h)) (fun _ _ h => h) (fun _ h => False.elim (touchesBlock_nil _ h))
    (fun _ h => h) (fun _ h => h) (fun _ h => h)
  exact LocalEffect.to_libGlobalsOk hlibA hle (fun b hb _ =>
    ⟨fun ht => by
      rcases ht with ⟨r, hr, h1⟩
      simp only [List.mem_singleton] at hr; subst hr; dsimp only at h1; subst h1
      rw [Option.isNone_iff_eq_none.mp hm0sb] at hb; simp at hb, id, id⟩)

theorem dmGzCrc_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : DMGzCrc h userExt B := by
  intro m mc m3 os sb soff flush st lf dw hc mm hi _
  obtain ⟨hpre, _, _, _, hmu, hlibc, _, _, hao, _, hmut, _, hdw, hinv, hinv3⟩ := hc
  subst hdw
  have hmid := hi.1
  obtain ⟨_, _, Ftc, ⟨sblk, hsblk, _⟩, _, _, _, Fsbo, _, _⟩ := dmt_ctx hpre hao hmu hlibc hmut hinv hinv3 hmid
  have hinvm := hmid.2.2.1
  have hlibm : LibGlobalsOk prog gEnv m0 os0 mm os := hmid.1.1.2.1
  have hs0 : 0 ≤ soff.toInt := by
    rcases Ftc with ⟨_, _, blk, hp, _, _, hin, _⟩; cases hp; exact (inBounds_iff.mp hin).1
  have hs1 : soff.toInt + 112 < 2 ^ 63 := by
    obtain ⟨blk, _, _, hin, _⟩ := (Zlib.Proof.typedCell_to_structAt_zStream h Ftc).cell
    have := (inBounds_iff.mp hin).2
    have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
    rw [show zStreamSchema.size = 112 from rfl] at this; omega
  obtain ⟨hsbne, hm0sb⟩ : sb ≠ os.errnoBlk ∧ (m0.blocks sb).isNone = true := by
    obtain ⟨hlib0, sp, fl, hargs, hstx⟩ := hpre
    injection hargs with e1 _
    rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, _, _, _, _, _, _, _, _, _, _, hm0, hne0, _⟩
    · subst hbad; cases e1
    subst hpt; injection e1 with e1 e2; subst e1 e2
    exact ⟨by rw [hlib0.2.2.errnoBlkEq]; exact hne0, hm0⟩
  rw [dmg_g0_eq]
  dsimp only [dmS]
  rw [vcStmtListGen_singleton_mk]
  refine dmg_crc_assign h userExt B hlibm Ftc hs0 hs1 (fun m7 m1 bv hro hmut' hrd => ?_)
  obtain ⟨hinv1, hlib1, hadl⟩ :=
    dmg_adler_facts h hinvm hlibm Fsbo hsblk hsbne hm0sb hs0 hs1 hro hmut' hrd
  exact ⟨m1, ⟨⟨m7, hro, hmut'⟩, hadl, hinv1, hlib1⟩, rfl⟩

end Zlib.Proof.DeflateMainGz
