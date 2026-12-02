import Zlib.Proof.Deflate.Main.Gz.Z9A
import Zlib.Proof.Deflate.Main.HdrPre2

/-!
# `deflate()` gzip states — the GZIP block keeping the Z9 clause (`Zlib.Proof.DeflateMainGzZ9B`)

`dmgJI j`: `dmgJ j` plus the owner's `dmGzIdx` (Z9) at the block boundary. `dmGzBody0I_of`: block 0 ends in
`dmgJI 1` (NULL header: `status = BUSY_STATE`; header present: `gzindex = 0`).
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
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

def dmgJI (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (st : BlockId) (dw : DeflateWitness) (lf : Int) (j : Nat) :
    SymState → Prop :=
  fun s' => ∃ mm', DMGzInv prog gEnv m0 os0 m3 mm' os sb soff flush dw lf ∧ dmgNotIn prog mm' dw (dmgL.take j) ∧
    dmGzIdx prog mm' dw ∧ s' = dmS sb soff flush st lf mm' os

abbrev dmgK0I (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (st : BlockId) (dw : DeflateWitness) (lf : Int) : ContPost :=
  dmBlkK { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
    normal := dmgJI prog gEnv m0 os0 m3 os sb soff flush st dw lf 1 }

theorem dmg_idx_of_status {prog : Prog} {mm : Mem} {dw : DeflateWitness} {s : Int}
    (hs : readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some s) (h1 : s ≠ 69)
    (h2 : s ≠ 73) : dmGzIdx prog mm dw := by
  intro status gzidx hd hs' _ _
  rw [hs] at hs'; injection hs' with e; subst e
  exact ⟨fun e => absurd e h1, fun e => absurd e h2⟩

theorem dmg_idx_of_gz0 {prog : Prog} {mm : Mem} {dw : DeflateWitness}
    (hg : readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "gzindex" = some 0) : dmGzIdx prog mm dw := by
  intro status gzidx hd _ hg' _
  rw [hg] at hg'; injection hg' with e; subst e
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem dmg_idx_of_notIn {prog : Prog} {mm : Mem} {dw : DeflateWitness} {k : Nat} (hk : 3 ≤ k) (hk5 : k ≤ 5)
    (hn : dmgNotIn prog mm dw (dmgL.take k)) : dmGzIdx prog mm dw := by
  intro status gzidx hd hs _ _
  have hn' := hn status hs
  rcases (show k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl <;>
    exact ⟨fun e => absurd (by subst e; decide) hn', fun e => absurd (by subst e; decide) hn'⟩

def DMGzNullThenI {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
      (dmgK0I prog gEnv m0 os0 m3 os sb soff flush st dw lf)
      (dmS sb soff flush st lf m2 os) dmgNullThen

/-- Named hypothesis: the `gzhead != NULL` branch. -/
def DMGzNullElseI {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
      (dmgK0I prog gEnv m0 os0 m3 os sb soff flush st dw lf)
      (dmS sb soff flush st lf m2 os) dmgNullElse

def DMGzIfNullI {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
      (dmgK0I prog gEnv m0 os0 m3 os sb soff flush st dw lf)
      (dmS sb soff flush st lf m2 os) (dmgG.drop 4)

def DMGzBodyJI {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf → dmgNotIn prog mm dw (dmgL.take i) →
    dmGzIdx prog mm dw →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some (dmgK i) →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
        normal := dmgJI prog gEnv m0 os0 m3 os sb soff flush st dw lf (i + 1) }
      (dmS sb soff flush st lf mm os) (dmgThen i)

theorem dmGzIfNullI_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (ht : DMGzNullThenI h userExt B) (he : DMGzNullElseI h userExt B) :
    DMGzIfNullI h userExt B := by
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

theorem dmGzNullThenI_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hby : DMGzNullBytes h userExt B)
    (hfin : DMGzNullFinI prog gEnv m0 os0) : DMGzNullThenI h userExt B := by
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
  show dmgJI prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf 1
    (((dmS sb soff flush dw.stBid lf mB os).exitBlock 4 0).exitBlock 4 0)
  rw [dmg_exit, dmg_exit]
  obtain ⟨hi', hn', hs'⟩ := (hpost mB hpo).2 hp0
  exact ⟨mB, hi', hn', dmg_idx_of_status hs' (by decide) (by decide), rfl⟩

theorem dmGzNullElseI_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hfin : DMGzElseFinI prog gEnv m0 os0) :
    DMGzNullElseI h userExt B := by
  intro m mc m3 os sb soff flush st lf dw hc mm hi hs m1 ha m2 hbo hb ho hgz2
  have hfin' := hfin m mc m3 os sb soff flush st lf dw hc mm hi hs m1 ha m2 hbo hb ho hgz2
  have hdw : dw.stBid = st := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hdw
  obtain ⟨hpre, _, _, _, hmu, hlibc, _, _, hao, _, hmut, _, _, hinv, hinv3⟩ := hc
  have hok_h := gzHeaderLayoutOK_of_init h
  have hmid := hi.1
  obtain ⟨_, _, Ftc, ⟨sblk, hsblk, hsbp⟩, _, _, _, Fsbo, _, Fne⟩ := dmt_ctx hpre hao hmu hlibc hmut hinv hinv3 hmid
  have hinvm := hmid.2.2.1
  have hxm := hmid.2.2.2.1
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbst : sb ≠ dw.stBid := fun e => Fsbo (e ▸ hstO)
  have hsbpb : sb ≠ dw.pbufBid := fun e => Fsbo (e ▸ hpbO)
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
    rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, _, _, _, _, _, _, _, _, _, hm0, hne0, _⟩
    · subst hbad; cases e1
    subst hpt; injection e1 with e1 e2; subst e1 e2
    exact ⟨by rw [hlib0.2.2.errnoBlkEq]; exact hne0, hm0⟩
  obtain ⟨⟨m7, hro, hmut1⟩, hadl1, hinv1, hlib1⟩ := ha
  have hltm : ∀ b, (mm.blocks b).isSome = true → b < mm.nextBlock := fun b hb' => by
    cases hm : mm.blocks b with
    | none => simp [hm] at hb'
    | some _ => exact lt_nextBlock_of_some hm
  have h71 : ∀ b, (mm.blocks b).isSome = true → m7.blocks b = mm.blocks b := fun b hb' => hro.2.1 b (hltm b hb')
  have h1m : ∀ b, b ≠ sb → (mm.blocks b).isSome = true → m1.blocks b = mm.blocks b :=
    fun b hb' hs' => (hmut1.2.1 b hb').trans (h71 b hs')
  have hsb7 : m7.blocks sb = some sblk := (h71 sb (by simp [hsblk])).trans hsblk
  obtain ⟨sblk1, hsb1, hmeta1, _⟩ := hmut1.2.2 _ hsb7
  have htc1 : TypedCell prog.tags m1 (.ptr sb soff) (.structTy "z_stream_s") :=
    typedCell_of_meta_dr (fun blk hb' => by
      rw [hsblk] at hb'; cases hb'
      exact ⟨sblk1, hsb1, hmeta1.1, hmeta1.2.1, hmeta1.2.2.1, hmeta1.2.2.2.1, hmeta1.2.2.2.2⟩) Ftc
  obtain ⟨stblk, hstb, _⟩ := hinvm.owned_heap _ hstO
  have hS1 : m1.blocks dw.stBid = mm.blocks dw.stBid := h1m _ (Ne.symm hsbst) (by simp [hstb])
  have hT2 : ∀ fld, fld ≠ "pending" → readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => (hbo.2.2.2.1 fld hf).trans (readField?_congr_block _ hS1)
  have hN2 : ∀ fld, fld ≠ "pending" → readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hT2 fld hf]
  have hpdm : readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "pending" = some 0 :=
    hi.2.2.1 (Or.inl hs)
  have hpd1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "pending" = some 0 := by
    rw [readNatField?_congr_block _ hS1]; exact hpdm
  have hpd2 := hbo.2.2.1 0 hpd1
  obtain ⟨bv, hbvm, hbv8⟩ := dmg_bv8 h hxm hinvm
  have hbv2 := (hN2 _ (by decide)).trans hbvm
  have hpo2 := (hT2 "pending_out" (by decide)).trans hi.2.2.2.2.2.2.1
  have hsym2 := (hN2 "sym_next" (by decide)).trans (hi.2.2.2.2.2.1 _ hs (by decide))
  -- the header
  obtain ⟨owned, hd, _, _, hown, hgzm, _, _, hphase⟩ :=
    hi.2.2.2.1 (fun sv hsv => by rw [hs] at hsv; injection hsv with e; subst e; simp)
  obtain ⟨hready, hcase⟩ := hphase _ hs (by decide) (by decide)
  have hgzm2 := (hT2 "gzhead" (by decide)).trans hgzm
  rw [hgzm2] at hgz2; injection hgz2 with e; subst e
  rcases hcase with h0 | ⟨hdS, _, _⟩
  · cases h0
  have hdj : DisjointFrom (.ptr hb ho) owned := by
    rcases hready with h0 | ⟨_, hdj, _⟩
    · cases h0
    · exact hdj
  have hbS : hb ≠ dw.stBid := fun e => hdj hb rfl (hown _ (e ▸ hstO))
  have hbP : hb ≠ dw.pbufBid := fun e => hdj hb rfl (hown _ (e ▸ hpbO))
  have hbSb : hb ≠ sb := fun e => hdS.1 hb rfl (by rw [e]; rfl)
  have HFm := dmg_hf_of_ready hok_h hready
  have hHm2 : m2.blocks hb = mm.blocks hb :=
    (dmg_bo_blk hbo (by rw [h1m hb hbSb HFm.blk]; exact HFm.blk) hbS hbP).trans (h1m hb hbSb HFm.blk)
  have H2 := HFm.congr hHm2
  have hgz2 : readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "gzhead" = some (.ptr hb ho) := hgzm2
  rw [dmg_else_eq]
  dsimp only [dmS]
  rw [vcStmtGen_block_cons_mk, dmg_else_split]
  obtain ⟨s1, r1, y1, s2', r2', y2, htl⟩ := dmg_else_tl
  rw [htl]
  refine vcStmtListGen_append (J := fun s' => ∃ m4, DMGzBytesOut prog gEnv m0 os0 m2 m4 os sb soff dw 7 ∧
      s' = dmS sb soff flush dw.stBid lf m4 os) (fun _ => rfl) (fun _ => rfl)
    (dmg_else_bytes h userExt B hbo.1 hbo.2.1 Fsbo hpo2 hpd2 (by omega) hsym2 hbv2 hbv8 hgz2 hbS hbP H2 Fne
      (fun m4 h4 => ⟨m4, h4, rfl⟩)) ?_
  rintro s' ⟨m4, hb4, rfl⟩
  have hT4 : ∀ fld, fld ≠ "pending" → readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld := hb4.2.2.2.1
  have hN4 : ∀ fld, fld ≠ "pending" → readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hT4 fld hf]
  have H4 := H2.congr (dmg_bo_blk hb4 H2.blk hbS hbP)
  refine vcStmtListGen_append (J := fun s' => ∃ m5, (m5 = m4 ∨ DMGzBytesOut prog gEnv m0 os0 m4 m5 os sb soff dw 2) ∧
      s' = dmS sb soff flush dw.stBid lf m5 os) (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · rw [vcStmtListGen_singleton_mk]
    exact dmg_else_extra h userExt B hb4.1 hb4.2.1 Fsbo ((hT4 _ (by decide)).trans hpo2) (hb4.2.2.1 _ hpd2)
      (by omega) ((hN4 _ (by decide)).trans hsym2) ((hN4 _ (by decide)).trans hbv2) hbv8
      ((hT4 _ (by decide)).trans hgz2) hbS hbP H4 Fne (fun m5 h5 => ⟨m5, h5, rfl⟩)
  rintro s' ⟨m5, h5, rfl⟩
  obtain ⟨p5, hlib5, hinv5, hT5, hpd5, hS5, H5⟩ : ∃ p5, LibGlobalsOk prog gEnv m0 os0 m5 os ∧
      DeflateStateInv prog.tags gEnv m5 (.ptr sb soff) dw ∧
      (∀ fld, fld ≠ "pending" → readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld) ∧
      readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "pending" = some p5 ∧
      m5.blocks sb = m1.blocks sb ∧ DMGzHF prog m5 hb ho := by
    have hS4 : m4.blocks sb = m1.blocks sb :=
      (dmg_bo_blk hb4 (by rw [dmg_bo_blk hbo (by simp [hsb1]) hsbst hsbpb]; simp [hsb1]) hsbst hsbpb).trans
        (dmg_bo_blk hbo (by simp [hsb1]) hsbst hsbpb)
    rcases h5 with rfl | h5
    · exact ⟨_, hb4.1, hb4.2.1, hT4, hb4.2.2.1 _ hpd2, hS4, H4⟩
    · exact ⟨_, h5.1, h5.2.1, fun fld hf => (h5.2.2.2.1 fld hf).trans (hT4 fld hf), h5.2.2.1 _ (hb4.2.2.1 _ hpd2),
        (dmg_bo_blk h5 (by rw [hS4]; simp [hsb1]) hsbst hsbpb).trans hS4, H4.congr (dmg_bo_blk h5 H4.blk hbS hbP)⟩
  have htc5 : TypedCell prog.tags m5 (.ptr sb soff) (.structTy "z_stream_s") := by
    rcases htc1 with ⟨_, _, blk, hinj, hb', hp, hin, hal⟩; cases hinj
    exact ⟨_, _, blk, rfl, hS5.trans hb', hp, hin, hal⟩
  obtain ⟨a1, ha1⟩ := hadl1
  refine vcStmtListGen_append (J := fun s' => ∃ m6, (m6 = m5 ∨ DMGzAdlerSet prog gEnv m0 os0 m5 m6 os sb soff dw) ∧
      s' = dmS sb soff flush dw.stBid lf m6 os) (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · rw [vcStmtListGen_singleton_mk]
    refine dmg_else_hcrc h userExt B hlib5 hinv5 htc5 hs0 hs1 ((hT5 _ (by decide)).trans hpo2) hpd5
      ((readNatField?_congr_block _ hS5).trans ha1) ((hT5 _ (by decide)).trans hgz2) hbS H5
      (fun m6 h6 => ⟨m6, ?_, rfl⟩)
    rcases h6 with rfl | ⟨⟨m7', hro', hmut'⟩, bv', hrd'⟩
    · exact Or.inl rfl
    · obtain ⟨i6, l6, a6⟩ := dmg_adler_facts h hinv5 hlib5 Fsbo (hS5.trans hsb1) hsbne hm0sb hs0 hs1 hro' hmut' hrd'
      exact Or.inr ⟨⟨m7', hro', hmut'⟩, a6, i6, l6⟩
  rintro s' ⟨m6, h6, rfl⟩
  have hinv6 : DeflateStateInv prog.tags gEnv m6 (.ptr sb soff) dw := by
    rcases h6 with rfl | h6
    · exact hinv5
    · exact h6.2.2.1
  dsimp only [dmS]
  rw [vcStmtListGen_cons_mk]
  refine dmg_gzidx_write h userExt B hinv6 (fun m8 hm8 hr8 => ?_)
  dsimp only [dmS]
  rw [vcStmtListGen_singleton_mk]
  have hinv8 := dmg_inv_after_gzidx h hinv6 Fsbo Fne hm8 (g := 0) (by unfold readNatField?; rw [hr8]; rfl)
  refine dmg_status_write (k := 69) h userExt B hinv8 (fun m9 hm9 hr9 => ?_)
  obtain ⟨hi', hn', hg'⟩ := hfin' m4 hb4 m5 h5 m6 h6 m8 hm8 hr8 m9 hm9 hr9
  show dmgJI prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf 1
    ((((dmS sb soff flush dw.stBid lf m9 os)).exitBlock (List.length (dmRegs3 sb soff flush dw.stBid
      (BitVec.ofInt IntKind.i32.bits lf))) [].length).exitBlock 4 0)
  exact ⟨m9, hi', hn', dmg_idx_of_gz0 hg', by simp [dmS, dmRegs3, SymState.exitBlock]⟩

theorem dmGzBody0I_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hcrc : DMGzCrc h userExt B) (hmag : DMGzMagic h userExt B)
    (hif : DMGzIfNullI h userExt B) : DMGzBodyJI h userExt B 0 := by
  intro m mc m3 os sb soff flush st lf dw hc mm hi _ _ hs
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
