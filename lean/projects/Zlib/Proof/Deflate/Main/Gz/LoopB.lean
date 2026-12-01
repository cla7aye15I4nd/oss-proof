import Zlib.Proof.Deflate.Main.Gz.LoopA

/-!
# `deflate()` NAME / COMMENT copy loop — annotation and loop scaffolding (`Zlib.Proof.DeflateMainGzLoopB`)

Loop annotation `dmgLoopL`: the invariant fixes the register shape (`val`, `beg` on top of the four
`deflate` registers), records the measure value, and asks for `DMGzQ` (the block-entry facts of
`DMGzIfOutN`, `gzindex ≤ len` for the header string, `beg ≤ pending`); the measure is
`2 * (len - gzindex) + (pending = pending_buf_size ? 1 : 0)` (the in-loop flush does not consume string
bytes).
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

/-- The loop state: `val`, `beg`, then the `deflate` registers. -/
def dmSV (vv : Val) (bg : Nat) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits) (st : BlockId)
    (lf : Int) (m : Mem) (os : OSState) : SymState :=
  { regs := ("val", vv, .int .i32) :: ("beg", .int .u64 (BitVec.ofNat 64 bg), .typedef "ulg" (.int .u64)) ::
      dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m, os := os }

/-- Length of the header string of block `i`. -/
def dmgLen (tags : TypeEnv) (i : Nat) (m : Mem) (st : BlockId) : Nat :=
  match readField? tags m (.ptr st 0) "internal_state" "gzhead" with
  | some (.ptr hb ho) =>
    match readField? tags m (.ptr hb ho) "gz_header_s" (dmgFld i) with
    | some (.ptr fb fo) => (m.strlenAt fb fo).getD 0
    | _ => 0
  | _ => 0

def dmgMeasV (tags : TypeEnv) (i : Nat) (st : BlockId) (s : SymState) : Nat :=
  2 * (dmgLen tags i s.mem st - (readNatField? tags s.mem (.ptr st 0) "internal_state" "gzindex").getD 0) +
    (if (readNatField? tags s.mem (.ptr st 0) "internal_state" "pending").getD 0 =
      (readNatField? tags s.mem (.ptr st 0) "internal_state" "pending_buf_size").getD 0 then 1 else 0)

/-- Loop-state facts. -/
def DMGzQ (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) (lf : Int) (i : Nat) (mc : Mem)
    (bg : Nat) : Prop :=
  DMGzIfOutN prog gEnv m0 os0 m3 mc os sb soff flush dw lf i ∧
  (∃ hb ho fb fo len, readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "gzhead" = some (.ptr hb ho) ∧
    readField? prog.tags mc (.ptr hb ho) "gz_header_s" (dmgFld i) = some (.ptr fb fo) ∧
    mc.strlenAt fb fo = some len) ∧
  (∃ g, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "gzindex" = some g ∧
    g ≤ dmgLen prog.tags i mc dw.stBid) ∧
  (∃ p, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending" = some p ∧ bg ≤ p)

/-- Exit facts (after the terminating NUL was copied). -/
def DMGzQx (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) (lf : Int) (i : Nat) (mc : Mem)
    (bg : Nat) : Prop :=
  DMGzIfOutN prog gEnv m0 os0 m3 mc os sb soff flush dw lf i ∧
  (∃ p, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending" = some p ∧ bg ≤ p)

def dmgLoopL (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) (lf : Int) (i : Nat) : LoopAnn :=
  ⟨fun _ n s => ∃ vv bg mc, s = dmSV vv bg sb soff flush dw.stBid lf mc os ∧ n = dmgMeasV prog.tags i dw.stBid s ∧
      DMGzQ prog gEnv m0 os0 m3 os sb soff flush dw lf i mc bg,
    dmgMeasV prog.tags i dw.stBid⟩

/-- Named hypothesis: one iteration of the copy-loop body. -/
def DMGzBodyStep {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ vv bg mA, DMGzQ prog gEnv m0 os0 m3 os sb soff flush dw lf i mA bg →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { normal := fun s2 => ∃ x : BitVec 32, ∃ bg' mB, s2 = dmSV (.int .i32 x) bg' sb soff flush dw.stBid lf mB os ∧
          (x ≠ 0 → DMGzQ prog gEnv m0 os0 m3 os sb soff flush dw lf i mB bg' ∧
            dmgMeasV prog.tags i dw.stBid s2 < dmgMeasV prog.tags i dw.stBid (dmSV vv bg sb soff flush dw.stBid lf mA os)) ∧
          (x = 0 → DMGzQx prog gEnv m0 os0 m3 os sb soff flush dw lf i mB bg')
        onBreak := fun _ => False, onContinue := fun _ => False,
        onReturn := (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf).onReturn,
        onGoto := fun _ _ => False }
      (dmSV vv bg sb soff flush dw.stBid lf mA os) (dmgBodyC (dmgFld i))

/-- Named hypothesis: the final `HCRC_UPDATE(beg)` (and, for NAME, `s->gzindex = 0`). -/
def DMGzLoopFin {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) (tl : List AnnStmt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ (x : BitVec 32) bg mA, DMGzQx prog gEnv m0 os0 m3 os sb soff flush dw lf i mA bg →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { normal := fun s2 => ∃ mB, DMGzIfOutG prog gEnv m0 os0 m3 mB os sb soff flush dw lf i ∧
          s2 = dmSV (.int .i32 x) bg sb soff flush dw.stBid lf mB os
        onBreak := fun _ => False, onContinue := fun _ => False,
        onReturn := (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf).onReturn,
        onGoto := fun _ _ => False }
      (dmSV (.int .i32 x) bg sb soff flush dw.stBid lf mA os) tl

theorem dmg_gzidx_some {tags : TypeEnv} {gEnv : Env} {m : Mem} {sp : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m sp dw) :
    ∃ g, readNatField? tags m (.ptr dw.stBid 0) "internal_state" "gzindex" = some g := by
  obtain ⟨_, _, _, _, _, r1, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨_, r1⟩

theorem dmGzIfThenE3_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hbody : DMGzBodyStep h userExt B 3)
    (hfin : DMGzLoopFin h userExt B 3 [dmgHcrcU]) : DMGzIfThenE h userExt B 3 := by
  intro m mc m3 os sb soff flush st lf dw hc
  have hbody' := hbody m mc m3 os sb soff flush st lf dw hc
  have hfin' := hfin m mc m3 os sb soff flush st lf dw hc
  have hdw : dw.stBid = st := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hdw
  refine ⟨dmgLoopL prog gEnv m0 os0 m3 os sb soff flush dw lf 3, fun mm hi hn hs hb ho fb fo hgz hfp => ?_⟩
  have hok_d := internalStateLayoutOK_of_init h
  have hinvm := hi.1.2.2.1
  obtain ⟨p0, hp0⟩ : ∃ p, readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "pending" = some p := by
    rcases hinvm.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, pd1, _, _, _, _, _, _, _, _, _, _, _, _, _, r5, _⟩
    exact ⟨pd1, r5⟩
  have rP := dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl hp0
  rw [dmg_u3]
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
  have hkL' : dmgK 3 ∈ ([57, 69, 73, 91, 103] : List Int) := by decide
  have hhdr := hi.2.2.2.1 (fun sv hsv => by rw [hs] at hsv; injection hsv with e; subst e; exact hkL')
  have hhstrong := dmg_hdrNB_of hhdr hs (by decide) (by decide)
  have hQ0 : DMGzQ prog gEnv m0 os0 m3 os sb soff flush dw lf 3 mm p0 := by
    obtain ⟨owned, hd, _, _, _, hgzm, _, _, hphase⟩ := id hhdr
    obtain ⟨hready, hcase⟩ := hphase _ hs (by decide) (by decide)
    rw [hgz] at hgzm; injection hgzm with e; subst e
    obtain ⟨len, hlen⟩ : ∃ len, mm.strlenAt fb fo = some len := by
      rcases hready with h0 | ⟨_, _, _, _, _, _, _, _, ⟨cp, hcp, hcpc, _⟩⟩
      · cases h0
      rw [show dmgFld 3 = "comment" from rfl] at hfp
      rw [hfp] at hcp; injection hcp with e; subst e
      rcases hcpc with h0 | ⟨b, o, len, hpe, hl⟩
      · cases h0
      injection hpe with e1 e2; subst e1 e2; exact ⟨len, hl⟩
    obtain ⟨g, hg⟩ := dmg_gzidx_some hinvm
    have hlen' : dmgLen prog.tags 3 mm dw.stBid = len := by
      simp [dmgLen, hgz, hfp, hlen]
    refine ⟨⟨hi.1, hs, hhstrong, hi.2.2.2.2.1, hi.2.2.2.2.2.1 _ hs (by decide), hi.2.2.2.2.2.2.1⟩,
      ⟨hb, ho, fb, fo, len, hgz, hfp, hlen⟩, ⟨g, hg, ?_⟩, ⟨p0, hp0, Nat.le_refl _⟩⟩
    rw [hlen']
    rcases hcase with h0 | ⟨_, _, hbnd⟩
    · cases h0
    exact (hbnd _ g hs hg).2.2 rfl _ fb fo len hfp rfl hlen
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

end Zlib.Proof.DeflateMainGz
