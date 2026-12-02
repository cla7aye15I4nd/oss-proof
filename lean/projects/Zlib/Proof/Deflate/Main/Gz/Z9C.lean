import Zlib.Proof.Deflate.Main.Gz.Z9B

/-!
# `deflate()` gzip states — EXTRA / NAME blocks and the chain keeping the Z9 clause (`Zlib.Proof.DeflateMainGzZ9C`)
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

theorem dmg_idx0_loc {prog : Prog} {gEnv : Env} {mm : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {i : Nat} {hb : BlockId} {ho : Int64}
    (hinv : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw) (hI : dmGzIdx prog mm dw) (hi1 : 1 ≤ i)
    (hi3 : i < 3) (hs : readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some (dmgK i))
    (hgz : readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "gzhead" = some (.ptr hb ho))
    (hf : readField? prog.tags mm (.ptr hb ho) "gz_header_s" (dmgFld i) = some .null) :
    readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "gzindex" = some 0 := by
  obtain ⟨g, hg⟩ := dmg_gzidx_some hinv
  have := hI _ g _ hs hg hgz
  rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
  · have e := this.1 rfl hf; subst e; exact hg
  · have e := this.2 rfl hf; subst e; exact hg

def DMGzIfVCAI {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) (L : LoopAnn)
    (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness) : Prop :=
  DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf → dmgNotIn prog mm dw (dmgL.take i) →
    dmGzIdx prog mm dw →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some (dmgK i) →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { dmBlkK { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
          normal := dmgJ prog gEnv m0 os0 m3 os sb soff flush st dw lf (i + 1) } with
        normal := fun s' => ∃ mm', DMGzIfOutG prog gEnv m0 os0 m3 mm' os sb soff flush dw lf i ∧
          s' = dmS sb soff flush st lf mm' os }
      (dmS sb soff flush st lf mm os) [dmgIfIA i L]

def DMGzBodyAI {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) (L : LoopAnn)
    (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness) : Prop :=
  DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf → dmgNotIn prog mm dw (dmgL.take i) →
    dmGzIdx prog mm dw →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some (dmgK i) →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
        normal := dmgJI prog gEnv m0 os0 m3 os sb soff flush st dw lf (i + 1) }
      (dmS sb soff flush st lf mm os) (dmgThenA i L)

def DMGzThenEI {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∃ L : LoopAnn, ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
      dmgNotIn prog mm dw (dmgL.take i) → dmGzIdx prog mm dw →
      readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some (dmgK i) →
      vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
        { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
          normal := dmgJI prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf (i + 1) }
        (dmS sb soff flush dw.stBid lf mm os) (dmgThenA i L)

theorem dmg_stepTI {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {flush : BitVec IntKind.i32.bits} {lf : Int} {dw : DeflateWitness} (i : Nat) (hi : i < 5) (T : AnnStmt)
    (hb : ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf → dmgNotIn prog mm dw (dmgL.take i) →
      dmGzIdx prog mm dw →
      readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some (dmgK i) →
      vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
        { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
          normal := dmgJI prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf (i + 1) }
        (dmS sb soff flush dw.stBid lf mm os) T)
    (mm : Mem) (hinv : DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf)
    (hnot : dmgNotIn prog mm dw (dmgL.take i)) (hI : dmGzIdx prog mm dw) :
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
        normal := dmgJI prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf (i + 1) }
      (dmS sb soff flush dw.stBid lf mm os)
      [.ifStmt (.binary .eq (.arrow (.var "s") "status") (dmgLit i)) T none] := by
  obtain ⟨sv, hsv, hsvm⟩ := hinv.1.2.2.1.1.2.2.2.2.2.2.2.2.1
  dsimp only [dmS]
  rw [vcStmtListGen_singleton_mk]
  obtain ⟨suf, rad, sym, hl⟩ := dmg_lit i hi
  rw [hl]
  exact dmg_status_if h userExt B hsv hsvm (dmg_k_mem i hi) (fun e => hb mm hinv hnot hI (e ▸ hsv))
    (fun hne => ⟨mm, hinv, fun sv' hsv' => by
      rw [hsv] at hsv'; injection hsv' with e; subst e
      exact dmg_take_succ i hi sv (hnot sv hsv) hne, hI, rfl⟩)

theorem dmGzIfVCAI_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) (hi1 : 1 ≤ i) (hi3 : i ≤ 3)
    (L : LoopAnn) {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits}
    {st : BlockId} {lf : Int} {dw : DeflateWitness}
    (ht : DMGzIfThenB h userExt B i L m mc m3 os sb soff flush st lf dw) :
    DMGzIfVCAI h userExt B i L m mc m3 os sb soff flush st lf dw := by
  intro hc mm hi hn hI hs
  have ht' := ht hc mm hi hn hs
  have hdw : dw.stBid = st := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hdw
  show vcStmtListGen _ _ _ _ _ _ _ _ [.ifStmt (.binary .ne (.arrow (.arrow (.var "s") "gzhead") (dmgFld i))
    (.lit 0)) (dmgU i L) none]
  dsimp only [dmS, dmRegs3]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
  vc_steps
  have hok_d := internalStateLayoutOK_of_init h
  have hok_h := gzHeaderLayoutOK_of_init h
  have hinvm := hi.1.2.2.1
  have hkL : dmgK i ∈ ([69, 73, 91, 103] : List Int) := by
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide
  have hkL' : dmgK i ∈ ([57, 69, 73, 91, 103] : List Int) := by
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide
  have hhdr := hi.2.2.2.1 (fun sv hsv => by rw [hs] at hsv; injection hsv with e; subst e; exact hkL')
  have hnb : dmgK i ≠ 113 := by
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide
  have hnf : dmgK i ≠ 666 := by
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide
  have hhstrong := dmg_hdrNB_of hhdr hs hnb hnf
  obtain ⟨owned, hd, _, _, hown, hgzm, hready, _, _, _⟩ := id hhstrong
  obtain ⟨hb, ho, rfl⟩ : ∃ hb ho, hd = .ptr hb ho := by
    rcases hready with h0 | ⟨htc, _⟩
    · subst h0; exact absurd (hinvm.2.1.2.1 hgzm _ hs) (fun hn => hn hkL)
    · rcases htc with ⟨b, o, _, hp, _⟩; exact ⟨b, o, hp⟩
  have hdj : DisjointFrom (.ptr hb ho) owned := by
    rcases hready with h0 | ⟨_, hdj, _⟩
    · cases h0
    · exact hdj
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hbS : hb ≠ dw.stBid := fun e => hdj hb rfl (hown _ (e ▸ hstO))
  have H := dmg_hf_of_ready hok_h hready
  have hsa := dmg_structAt h hinvm
  have hsaG := hsa.withField (fld := "gzhead") (by deflate_schema_field_tac)
      (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) hgzm)
  have M0 : ∀ p ∈ ([] : List (BlockId × Int64 × Nat)), p = (dw.stBid, Int64.ofInt 40, 8) := fun _ hp => by cases hp
  have hbk : ∃ blk, mm.blocks hb = some blk := by
    have := H.blk
    cases e : mm.blocks hb with
    | none => rw [e] at this; cases this
    | some blk => exact ⟨blk, rfl⟩
  have F : fieldLayout? prog.tags (.structTy "gz_header_s") (dmgFld i) =
      some (dmgFOff i, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) := by
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
    · exact hok_h.fieldLayoutSome ⟨"extra", 24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩
        (StructSchema.field?_mem (fld := "extra") (by rfl)).1
    · exact hok_h.fieldLayoutSome ⟨"name", 40, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩
        (StructSchema.field?_mem (fld := "name") (by rfl)).1
    · exact hok_h.fieldLayoutSome ⟨"comment", 56, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩
        (StructSchema.field?_mem (fld := "comment") (by rfl)).1
  obtain ⟨fp, hfp, hfps⟩ : ∃ fp, readField? prog.tags mm (.ptr hb ho) "gz_header_s" (dmgFld i) = some fp ∧
      (fp = .null ∨ ∃ b o, fp = .ptr b o) := by
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
    · exact H.extra
    · exact H.name
    · exact H.comment
  refine dmg_hfld M0 hsaG (by reg_lookup_tac) (by vc_field_vals_tac) hbS hbk F (Or.inr ⟨_, rfl⟩) hfp ?_
  vc_steps
  rcases hfps with rfl | ⟨fb, fo, rfl⟩
  · refine dmg_pne_null rfl (by decide) ?_
    simp only [vcBranch, vcTruthy]
    refine ⟨fun h0 => absurd h0 (by decide), fun _ => ⟨mm, ⟨⟨hi.1, hs, hhstrong, hi.2.2.2.2.1,
      (hi.2.2.2.2.2.1 _ hs (by rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide)), hi.2.2.2.2.2.2.1⟩, fun hi3' => dmg_idx0_loc hi.1.2.2.1 hI hi1 hi3' hs hgzm hfp⟩, rfl⟩⟩
  refine dmg_pne_ptr rfl (by decide) ?_
  simp only [vcBranch, vcTruthy]
  exact ⟨fun _ => ht' hb ho fb fo hgzm hfp, fun h0 => absurd (by decide) h0⟩

theorem dmGzBodyI_ofAI {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) (hi1 : 1 ≤ i) (hi3 : i < 3)
    (L : LoopAnn) {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits}
    {st : BlockId} {lf : Int} {dw : DeflateWitness}
    (hif : DMGzIfVCAI h userExt B i L m mc m3 os sb soff flush st lf dw) (hst : DMGzStStepG prog gEnv m0 os0 i) :
    DMGzBodyAI h userExt B i L m mc m3 os sb soff flush st lf dw := by
  intro hc mm hinv hn hI hs
  have hc0 := hc
  have hif' := hif hc mm hinv hn hI hs
  have hst' := hst m mc m3 os sb soff flush st lf dw hc
  have hdw : dw.stBid = st := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hdw
  obtain ⟨suf, rad, sym, hr⟩ := dmg_restI i hi1 (by omega)
  show vcStmtGen _ _ _ _ _ _ _ _ (.block (dmgIfIA i L :: dmgRestI i))
  dsimp only [dmS]
  rw [vcStmtGen_block_cons_mk, hr, show ∀ a b : AnnStmt, [a, b] = [a] ++ [b] from fun _ _ => rfl]
  have hlab : ∀ lbl, AnnStmt.annHasLabelList lbl [dmgIfIA i L] = false := by
    intro lbl
    have e : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases e with rfl | rfl | rfl <;> rfl
  refine vcStmtListGen_append (J := fun s' => ∃ mm', DMGzIfOutG prog gEnv m0 os0 m3 mm' os sb soff flush dw lf i ∧
      s' = dmS sb soff flush dw.stBid lf mm' os) hlab (fun _ => rfl) hif' ?_
  rintro s' ⟨mm', ho, rfl⟩
  dsimp only [dmS]
  rw [vcStmtListGen_singleton_mk]
  refine dmg_status_write h userExt B ho.1.1.2.2.1 (fun m' hmut hrd => ?_)
  show dmgJI prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf (i + 1)
    ((dmS sb soff flush dw.stBid lf m' os).exitBlock 4 0)
  rw [dmg_exit]
  obtain ⟨hi', hn'⟩ := hst' mm' ho m' hmut hrd
  refine ⟨m', hi', hn', ?_, rfl⟩
  rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
  · obtain ⟨hpre, _, _, _, hmu, hlibc, _, _, hao, _, hmut0, _, _, hinv0, hinv3⟩ := hc0
    obtain ⟨_, _, _, _, _, _, _, _, _, Fne⟩ := dmt_ctx hpre hao hmu hlibc hmut0 hinv0 hinv3 ho.1.1
    obtain ⟨st0, hst0, _⟩ := ho.1.1.2.2.1.owned_heap dw.stBid (by simp [DeflateWitness.ownedList])
    have hTs := dm_st_rf h hmut hst0 Fne
    apply dmg_idx_of_gz0
    have := ho.2 (by decide)
    unfold readNatField? at this ⊢; rw [hTs _ (by decide)]; exact this
  · exact dmg_idx_of_notIn (k := 3) (by decide) (by decide) hn'

theorem dmGzThenEI_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) (hi1 : 1 ≤ i) (hi3 : i < 3)
    (ht : DMGzIfThenE h userExt B i) : DMGzThenEI h userExt B i := by
  intro m mc m3 os sb soff flush st lf dw hc
  have hdw : dw.stBid = st := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨L, hL⟩ := ht m mc m3 os sb soff flush st lf dw hc
  refine ⟨L, fun mm hi hn hI hs => ?_⟩
  have hb := dmGzBodyI_ofAI h userExt B i hi1 hi3 L (m := m) (mc := mc)
    (dmGzIfVCAI_of h userExt B i hi1 (by omega) L (m := m) (mc := mc) (fun _ => hL)) (dmGzStStepG_of h i hi1 (by omega))
  subst hdw
  exact hb hc mm hi hn hI hs

end Zlib.Proof.DeflateMainGz
