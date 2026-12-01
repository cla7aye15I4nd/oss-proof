import Zlib.Proof.Deflate.Main.Gz.LoopB

/-!
# `deflate()` NAME — loop scaffolding (`Zlib.Proof.DeflateMainGzLoopC`) and the existential top theorem
-/

namespace Zlib.Proof.DeflateMainGz

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

/-- The tail after the NAME loop: `HCRC_UPDATE(beg); s->gzindex = 0;`. -/
def dmgTl2 : List AnnStmt := [dmgHcrcU, .expr (.assign .eq ((CExpr.var "s").arrow "gzindex") (.lit 0))]

theorem dmg_u2' (L : LoopAnn) : dmgU 2 L = .block ([dmgDeclBeg, dmgDeclVal, dmgLoopC "name" L] ++ dmgTl2) :=
  dmg_u2 L

theorem dmGzIfThenE2_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hbody : DMGzBodyStep h userExt B 2)
    (hfin : DMGzLoopFin h userExt B 2 dmgTl2) : DMGzIfThenE h userExt B 2 := by
  intro m mc m3 os sb soff flush st lf dw hc
  have hbody' := hbody m mc m3 os sb soff flush st lf dw hc
  have hfin' := hfin m mc m3 os sb soff flush st lf dw hc
  have hdw : dw.stBid = st := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hdw
  refine ⟨dmgLoopL prog gEnv m0 os0 m3 os sb soff flush dw lf 2, fun mm hi hn hs hb ho fb fo hgz hfp => ?_⟩
  have hok_d := internalStateLayoutOK_of_init h
  have hinvm := hi.1.2.2.1
  obtain ⟨p0, hp0⟩ : ∃ p, readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "pending" = some p := by
    rcases hinvm.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, pd1, _, _, _, _, _, _, _, _, _, _, _, _, _, r5, _⟩
    exact ⟨pd1, r5⟩
  have rP := dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl hp0
  rw [dmg_u2]
  dsimp only [dmS, dmRegs3, dmgDeclBeg, dmgDeclVal]
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "pending") (b := dw.stBid)
    (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rP
  vc_steps
  refine vcCast_of_pure (rv := .int .u64 (BitVec.ofNat 64 p0))
    (by
      simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega) ?_
  have hs8 : sizeofTy prog.tags (.typedef "ulg" (.int .u64)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u64
  have ha8 : alignofTy prog.tags (.typedef "ulg" (.int .u64)) = 8 := by
    rw [← alignofTy_unqual]; exact alignofTy_int _ .u64
  simp only [hs8, ha8, sizeofTy_int, alignofTy_int]
  refine ⟨by decide, by decide, by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, ?_⟩
  simp only [vcBindVal]
  intro _ hbv; subst hbv
  refine ⟨by decide, by decide, ?_⟩
  -- the loop
  have hkL' : dmgK 2 ∈ ([57, 69, 73, 91, 103] : List Int) := by decide
  have hhdr := hi.2.2.2.1 (fun sv hsv => by rw [hs] at hsv; injection hsv with e; subst e; exact hkL')
  have hhstrong := dmg_hdrNB_of hhdr hs (by decide) (by decide)
  have hQ0 : DMGzQ prog gEnv m0 os0 m3 os sb soff flush dw lf 2 mm p0 := by
    obtain ⟨owned, hd, _, _, _, hgzm, _, _, hphase⟩ := id hhdr
    obtain ⟨hready, hcase⟩ := hphase _ hs (by decide) (by decide)
    rw [hgz] at hgzm; injection hgzm with e; subst e
    obtain ⟨len, hlen⟩ : ∃ len, mm.strlenAt fb fo = some len := by
      rcases hready with h0 | ⟨_, _, _, _, _, _, _, ⟨cp, hcp, hcpc, _⟩, _⟩
      · cases h0
      rw [show dmgFld 2 = "name" from rfl] at hfp
      rw [hfp] at hcp; injection hcp with e; subst e
      rcases hcpc with h0 | ⟨b, o, len, hpe, hl⟩
      · cases h0
      injection hpe with e1 e2; subst e1 e2; exact ⟨len, hl⟩
    obtain ⟨g, hg⟩ := dmg_gzidx_some hinvm
    have hlen' : dmgLen prog.tags 2 mm dw.stBid = len := by
      simp [dmgLen, hgz, hfp, hlen]
    refine ⟨⟨hi.1, hs, hhstrong, hi.2.2.2.2.1, hi.2.2.2.2.2.1 _ hs (by decide), hi.2.2.2.2.2.2.1⟩,
      ⟨hb, ho, fb, fo, len, hgz, hfp, hlen⟩, ⟨g, hg, ?_⟩, ⟨p0, hp0, Nat.le_refl _⟩⟩
    rw [hlen']
    rcases hcase with h0 | ⟨_, _, hbnd⟩
    · cases h0
    exact (hbnd _ g hs hg).2.1 rfl _ fb fo len hfp rfl hlen
  dsimp only [dmgLoopC, dmgLoopL]
  rw [vcStmtGen_doWhileLoop_mk]
  dsimp only [↓reduceIte]
  refine ⟨⟨.undef, p0, mm, rfl, rfl, hQ0⟩, fun n s1 hinv1 => ?_⟩
  obtain ⟨vv, bg, mA, rfl, rfl, hQ⟩ := hinv1
  refine vcStmtGen_mono ?_ (hbody' vv bg mA hQ)
  refine ⟨fun s2 hs2 => ?_, fun _ h => h.elim, fun _ h => h.elim, fun _ _ _ h => h, fun _ _ h => h.elim⟩
  obtain ⟨x, bg', mB, rfl, hx1, hx0⟩ := hs2
  dsimp only [dmSV]
  vc_steps
  refine ⟨fun hc => Val.noConfusion hc, dm_nei ?_⟩
  simp only [vcBranch, vcTruthy]
  by_cases hx : x = 0
  · subst hx
    refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
    refine vcStmtListGen_mono ?_ (hfin' 0 bg' mB (hx0 rfl))
    refine ⟨fun s2 hs2 => ?_, fun _ h => h.elim, fun _ h => h.elim, fun _ _ _ h => h, fun _ _ h => h.elim⟩
    obtain ⟨mB', hoG, rfl⟩ := hs2
    exact ⟨mB', hoG, by simp [dmSV, dmRegs3, SymState.exitBlock]⟩
  · split
    · rename_i he; exact absurd (BitVec.eq_of_toInt_eq he) hx
    · have hQB := (hx1 hx).1
      have hMB := (hx1 hx).2
      refine ⟨fun _ => ⟨hMB, ?_⟩, fun h0 => absurd (by decide) h0⟩
      first
        | exact ⟨_, _, mB, rfl, rfl, hQB⟩
        | exact ⟨_, _, mB, rfl, hQB⟩
        | exact ⟨_, _, mB, hQB⟩

theorem dmGzStatesE_proved {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hz : DMGzSymZero prog gEnv m0 os0)
    (hz1 : DMGzIdx0 prog gEnv m0 os0 1) (hz2 : DMGzIdx0 prog gEnv m0 os0 2)
    (t1 : DMGzIfThenE h userExt B 1)
    (b2 : DMGzBodyStep h userExt B 2) (f2 : DMGzLoopFin h userExt B 2 dmgTl2)
    (b3 : DMGzBodyStep h userExt B 3) (f3 : DMGzLoopFin h userExt B 3 [dmgHcrcU]) :
    DMGzStatesE h userExt B :=
  dmGzStatesE_of_CE h userExt B
    (dmGzStatesCE_of h userExt B
      (dmGzBody0_of h userExt B (dmGzCrc_of h userExt B) (dmGzMagic_of h userExt B)
        (dmGzIfNull_of h userExt B (dmGzNullThen_of h userExt B (dmGzNullBytes_of h userExt B) (dmGzNullFin_of h))
          (dmGzNullElse_of h userExt B (dmGzElseFin_of h))))
      (dmGzBody4_of h userExt B (dmGzIfVC4_of h userExt B (dmGzHThen_of h userExt B)) (dmGzHcrcFin_of h))
      (dmGzThenE_of h userExt B 1 (by decide) (by decide) (fun _ => hz1) t1)
      (dmGzThenE_of h userExt B 2 (by decide) (by decide) (fun _ => hz2) (dmGzIfThenE2_of h userExt B b2 f2))
      (dmGzThenE_of h userExt B 3 (by decide) (by decide) (fun h3 => absurd h3 (by decide))
        (dmGzIfThenE3_of h userExt B b3 f3)))
    hz

end Zlib.Proof.DeflateMainGz
