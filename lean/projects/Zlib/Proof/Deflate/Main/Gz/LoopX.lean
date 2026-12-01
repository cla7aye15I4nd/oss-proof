import Zlib.Proof.Deflate.Main.Gz.LoopH

/-!
# `deflate()` EXTRA — the re-annotated then-branch and the copy-loop scaffolding (`Zlib.Proof.DeflateMainGzLoopX`)

Loop annotation `dmgXLoopL`: register shape `left`, `beg` on top of the `deflate` registers; measure `left`;
`DMGzXQ`: `DMGzIfOutN … 1`, `gzindex + left = extra_len & 0xffff`, `beg ≤ pending`.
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

def dmgXParts : AnnStmt × AnnStmt × CExpr × AnnStmt × List AnnStmt :=
  match dmgU 1 dmgTrivLoop with
  | .block (d1 :: d2 :: .whileLoop c b _ _ :: t) => (d1, d2, c, b, t)
  | _ => (.nop, .nop, .lit 0, .nop, [])

def dmgXD1 : AnnStmt := dmgXParts.1
def dmgXD2 : AnnStmt := dmgXParts.2.1
def dmgXCond : CExpr := dmgXParts.2.2.1
def dmgXBody : AnnStmt := dmgXParts.2.2.2.1
def dmgXTail : List AnnStmt := dmgXParts.2.2.2.2

theorem dmg_u1 (L : LoopAnn) :
    dmgU 1 L = .block (dmgXD1 :: dmgXD2 :: .whileLoop dmgXCond dmgXBody L.inv L.meas :: dmgXTail) := by
  simp only [dmgXD1, dmgXD2, dmgXCond, dmgXBody, dmgXTail, dmgXParts]
  unfold dmgU
  dsimp only [dmgIfTC, dmgCStmts, deflateTU_fn_deflate]
  simp only [List.drop, List.take, List.headD]
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, dmgCfg, List.contains_nil, Bool.false_eq_true,
    ↓reduceIte, List.any_nil, List.any_cons]
  simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true]

theorem dmg_xcond : dmgXCond = .binary .gt (.binary .add ((CExpr.var "s").arrow "pending") (.var "left"))
    ((CExpr.var "s").arrow "pending_buf_size") := rfl

/-- The EXTRA loop state: `left`, `beg`, then the `deflate` registers. -/
def dmSX (lv bg : Nat) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits) (st : BlockId)
    (lf : Int) (m : Mem) (os : OSState) : SymState :=
  { regs := ("left", .int .u64 (BitVec.ofNat 64 lv), .typedef "ulg" (.int .u64)) ::
      ("beg", .int .u64 (BitVec.ofNat 64 bg), .typedef "ulg" (.int .u64)) ::
      dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m, os := os }

def dmgXMeas (tags : TypeEnv) (st : BlockId) (s : SymState) : Nat :=
  2 * (match s.regs.lookup "left" with
    | some (.int _ v, _) => v.toNat
    | _ => 0) +
  (if (readNatField? tags s.mem (.ptr st 0) "internal_state" "pending").getD 0 =
      (readNatField? tags s.mem (.ptr st 0) "internal_state" "pending_buf_size").getD 0 then 1 else 0)

def DMGzXQ (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) (lf : Int) (mc : Mem)
    (bg lv : Nat) : Prop :=
  DMGzIfOutN prog gEnv m0 os0 m3 mc os sb soff flush dw lf 1 ∧
  (∃ hb ho ep elen g, readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "gzhead" = some (.ptr hb ho) ∧
    readField? prog.tags mc (.ptr hb ho) "gz_header_s" "extra" = some ep ∧ ep ≠ .null ∧
    readNatField? prog.tags mc (.ptr hb ho) "gz_header_s" "extra_len" = some elen ∧
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "gzindex" = some g ∧ g + lv = elen % 65536) ∧
  (∃ p, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending" = some p ∧ bg ≤ p)

def dmgXLoopL (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) (lf : Int) : LoopAnn :=
  ⟨fun _ n s => ∃ lv bg mc, s = dmSX lv bg sb soff flush dw.stBid lf mc os ∧ n = dmgXMeas prog.tags dw.stBid s ∧
      DMGzXQ prog gEnv m0 os0 m3 os sb soff flush dw lf mc bg lv, dmgXMeas prog.tags dw.stBid⟩

/-- Named hypothesis: one iteration of the EXTRA copy loop (buffer would overflow: copy a chunk, update the
header CRC, flush, return or continue with `beg = 0`). -/
def DMGzXBody {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ lv bg mA, DMGzXQ prog gEnv m0 os0 m3 os sb soff flush dw lf mA bg lv →
    (∃ p ps, readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "pending" = some p ∧
      readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some ps ∧ ps < p + lv) →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { normal := fun s => ∃ lv' bg' mB, s = dmSX lv' bg' sb soff flush dw.stBid lf mB os ∧
          dmgXMeas prog.tags dw.stBid s < dmgXMeas prog.tags dw.stBid (dmSX lv bg sb soff flush dw.stBid lf mA os) ∧
          DMGzXQ prog gEnv m0 os0 m3 os sb soff flush dw lf mB bg' lv'
        onBreak := fun _ => False, onContinue := fun _ => False,
        onReturn := (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf).onReturn,
        onGoto := fun _ _ => False }
      (dmSX lv bg sb soff flush dw.stBid lf mA os) dmgXBody

/-- Named hypothesis: the EXTRA tail (`zmemcpy(…, left); s->pending += left; HCRC_UPDATE(beg); s->gzindex = 0;`). -/
def DMGzXFin {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ lv bg mA, DMGzXQ prog gEnv m0 os0 m3 os sb soff flush dw lf mA bg lv →
    (∃ p ps, readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "pending" = some p ∧
      readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some ps ∧ p + lv ≤ ps) →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { normal := fun s => ∃ mB, DMGzIfOutG prog gEnv m0 os0 m3 mB os sb soff flush dw lf 1 ∧
          s = dmSX lv bg sb soff flush dw.stBid lf mB os
        onBreak := fun _ => False, onContinue := fun _ => False,
        onReturn := (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf).onReturn,
        onGoto := fun _ _ => False }
      (dmSX lv bg sb soff flush dw.stBid lf mA os) dmgXTail

theorem dmg_band_ffff {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec IntKind.u32.bits} {t1 : CTy}
    (ht1 : t1.intKind? = some .u32) {K : Val → CTy → Prop}
    (hk : ∀ r : BitVec IntKind.u32.bits, r.toNat = a.toNat % 65536 → K (.int .u32 r) (.int .u32)) :
    vcBinary cfg tags m .bitAnd (.int .u32 a) t1 (.int .i32 (BitVec.ofInt IntKind.i32.bits 65535)) (.int .i32) K := by
  unfold vcBinary vcIntBinOp
  rw [ht1]
  simp only [CTy.intKind?]
  refine ⟨trivial, hk _ ?_⟩
  change (BitVec.ofInt 32 (a.toNat : Int) &&& BitVec.ofInt 32 65535).toNat = a.toNat % 65536
  rw [BitVec.toNat_and]
  have h1 : (BitVec.ofInt 32 (a.toNat : Int)).toNat = a.toNat := by
    have := a.isLt; simp [BitVec.toNat_ofInt]; omega
  have h2 : (BitVec.ofInt 32 65535).toNat = 2 ^ 16 - 1 := by decide
  rw [h1, h2, Nat.and_two_pow_sub_one_eq_mod]

theorem dmg_sub_u32_u64 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {r : BitVec IntKind.u32.bits} {g : Nat}
    (hg : g ≤ r.toNat) {t1 t2 : CTy} (ht1 : t1.intKind? = some .u32) (ht2 : t2.intKind? = some .u64)
    {K : Val → CTy → Prop} (hk : ∀ v : BitVec IntKind.u64.bits, v.toNat = r.toNat - g → K (.int .u64 v) (.int .u64)) :
    vcBinary cfg tags m .sub (.int .u32 r) t1 (.int .u64 (BitVec.ofNat 64 g)) t2 K := by
  unfold vcBinary vcIntBinOp
  rw [ht1, ht2]
  refine ⟨fun h => absurd h (by decide), hk _ ?_⟩
  have hr : r.toNat < 2 ^ 32 := r.isLt
  change (BitVec.ofInt 64 (r.toNat : Int) - BitVec.ofInt 64 ((BitVec.ofNat 64 g).toNat : Int)).toNat = r.toNat - g
  have hg64 : g < 2 ^ 64 := by omega
  have h1 : (BitVec.ofInt 64 (r.toNat : Int)).toNat = r.toNat := by
    simp [BitVec.toNat_ofInt] <;> omega
  have h2 : (BitVec.ofInt 64 ((BitVec.ofNat 64 g).toNat : Int)).toNat = g := by
    simp [BitVec.toNat_ofInt, Nat.mod_eq_of_lt hg64] <;> omega
  rw [BitVec.toNat_sub, h1, h2]
  omega

theorem dmg_add_u64 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : Nat} (hab : a + b < 2 ^ 64)
    {t1 t2 : CTy} (ht1 : t1.intKind? = some .u64) (ht2 : t2.intKind? = some .u64) {K : Val → CTy → Prop}
    (hk : ∀ r : BitVec IntKind.u64.bits, r.toNat = a + b → K (.int .u64 r) (.int .u64)) :
    vcBinary cfg tags m .add (.int .u64 (BitVec.ofNat 64 a)) t1 (.int .u64 (BitVec.ofNat 64 b)) t2 K := by
  unfold vcBinary vcIntBinOp
  rw [ht1, ht2]
  refine ⟨fun h => absurd h (by decide), hk _ ?_⟩
  change (BitVec.ofInt 64 ((BitVec.ofNat 64 a).toNat : Int) + BitVec.ofInt 64 ((BitVec.ofNat 64 b).toNat : Int)).toNat
    = a + b
  rw [BitVec.toNat_add]
  simp [BitVec.toNat_ofInt, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
    <;> omega

theorem dmGzIfThenE1_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hxb : DMGzXBody h userExt B) (hxf : DMGzXFin h userExt B) :
    DMGzIfThenE h userExt B 1 := by
  intro m mc m3 os sb soff flush st lf dw hc
  have hxb' := hxb m mc m3 os sb soff flush st lf dw hc
  have hxf' := hxf m mc m3 os sb soff flush st lf dw hc
  have hdw : dw.stBid = st := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hdw
  refine ⟨dmgXLoopL prog gEnv m0 os0 m3 os sb soff flush dw lf, fun mm hi hn hs hb ho fb fo hgz hfp => ?_⟩
  have hok_d := internalStateLayoutOK_of_init h
  have hok_h := gzHeaderLayoutOK_of_init h
  have hinvm := hi.1.2.2.1
  rcases hinvm.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po1, p0, _, _, _, _, _, _, _, _, pblk,
      r1, r2, r3, r4, hp0, _, _, _, _, _, _, _, _, _,
      k1, k2, k3, k4, k5, _⟩
  have rP := dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl hp0
  have hkL' : dmgK 1 ∈ ([57, 69, 73, 91, 103] : List Int) := by decide
  have hhdr := hi.2.2.2.1 (fun sv hsv => by rw [hs] at hsv; injection hsv with e; subst e; exact hkL')
  obtain ⟨owned, hd, _, _, hown, hgzm, _, _, hphase⟩ := id hhdr
  obtain ⟨hready, hcase⟩ := hphase _ hs (by decide) (by decide)
  rw [hgz] at hgzm; injection hgzm with e; subst e
  obtain ⟨elen, hel⟩ : ∃ elen, readNatField? prog.tags mm (.ptr hb ho) "gz_header_s" "extra_len" = some elen := by
    rcases hready with h0 | ⟨_, _, _, _, _, _, ⟨ep, elen, hep, hel, _⟩, _⟩
    · cases h0
    have he : ep = .ptr fb fo := Option.some.inj (hep.symm.trans hfp)
    exact ⟨elen, hel (by simp [he])⟩
  have hdj : DisjointFrom (.ptr hb ho) owned := by
    rcases hready with h0 | ⟨_, hdj, _⟩
    · cases h0
    · exact hdj
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hbS : hb ≠ dw.stBid := fun e => hdj hb rfl (hown _ (e ▸ hstO))
  have H := dmg_hf_of_ready hok_h hready
  obtain ⟨g, hg⟩ := dmg_gzidx_some hinvm
  have hgle : g ≤ elen % 65536 := by
    rcases hcase with h0 | ⟨_, _, hbnd⟩
    · cases h0
    exact (hbnd _ g hs hg).1 rfl elen hel
  have hQ0 : DMGzXQ prog gEnv m0 os0 m3 os sb soff flush dw lf mm p0 (elen % 65536 - g) :=
    ⟨⟨hi.1, hs, dmg_hdrNB_of hhdr hs (by decide) (by decide), hi.2.2.2.2.1, hi.2.2.2.2.2.1 _ hs (by decide), hi.2.2.2.2.2.2.1⟩,
      ⟨hb, ho, _, elen, g, hgz, hfp, fun e => Val.noConfusion e, hel, hg, by omega⟩, ⟨p0, hp0, Nat.le_refl _⟩⟩
  have hsa := dmg_structAt h hinvm
  have hsaG := hsa.withField (fld := "gzhead") (by deflate_schema_field_tac)
      (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) hgz)
  have M0 : ∀ p ∈ ([] : List (BlockId × Int64 × Nat)), p = (dw.stBid, Int64.ofInt 40, 8) := fun _ hp => by cases hp
  have hbk : ∃ blk, mm.blocks hb = some blk := by
    have := H.blk
    cases e : mm.blocks hb with
    | none => rw [e] at this; cases this
    | some blk => exact ⟨blk, rfl⟩
  have F6 : fieldLayout? prog.tags (.structTy "gz_header_s") "extra_len" = some (32, .typedef "uInt" (.int .u32)) :=
    hok_h.fieldLayoutSome ⟨"extra_len", 32, .typedef "uInt" (.int .u32), 4, 4⟩
      (StructSchema.field?_mem (fld := "extra_len") (by rfl)).1
  have hxl := dm_rf_u32 (fd := ⟨"extra_len", 32, .typedef "uInt" (.int .u32), 4, 4⟩) hok_h rfl (by rfl) rfl hel
  have rG := dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl hg
  rw [dmg_u1]
  simp only [dmgXD1, dmgXD2, dmgXParts]
  dsimp only [dmS, dmRegs3]
  dsimp only [dmgU, dmgIfTC, dmgCStmts, deflateTU_fn_deflate]
  simp only [List.drop, List.take, List.headD]
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, dmgCfg, List.contains_nil, Bool.false_eq_true,
    ↓reduceIte, List.any_nil, List.any_cons]
  simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true]
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "pending") (b := dw.stBid)
    (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rP
  vc_steps
  have hs8 : sizeofTy prog.tags (.typedef "ulg" (.int .u64)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u64
  have ha8 : alignofTy prog.tags (.typedef "ulg" (.int .u64)) = 8 := by
    rw [← alignofTy_unqual]; exact alignofTy_int _ .u64
  refine vcCast_of_pure (rv := .int .u64 (BitVec.ofNat 64 p0))
    (by
      simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega) ?_
  simp only [hs8, ha8]
  refine ⟨by decide, by decide, by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, ?_⟩
  simp only [vcBindVal]
  intro _ hbv; subst hbv
  refine dmg_hfld M0 hsaG (by reg_lookup_tac) (by vc_field_vals_tac) hbS hbk F6 (Or.inl ⟨_, rfl⟩) hxl ?_
  vc_steps
  refine dmg_band_ffff rfl (fun r hr => ?_)
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "gzindex") (b := dw.stBid)
    (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rG
  have hr2 : r.toNat = elen % 65536 := by
    rw [hr]; exact (BitVec.toNat_ofNat elen 32) ▸ Nat.mod_mod_of_dvd elen (by decide : 65536 ∣ 2 ^ 32)
  refine dmg_sub_u32_u64 (by rw [hr2]; exact hgle) rfl rfl (fun v hv => ?_)
  have hve : v = BitVec.ofNat 64 (elen % 65536 - g) := by
    apply BitVec.eq_of_toNat_eq
    rw [hv, hr2]
    have : elen % 65536 - g < 2 ^ 64 := by omega
    simp [Nat.mod_eq_of_lt this]
  subst hve
  refine vcCast_of_pure (rv := .int .u64 (BitVec.ofNat 64 (elen % 65536 - g)))
    (by
      simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega) ?_
  try simp only [hs8, ha8]
  iterate 4 (first
    | refine ⟨by decide, ?_⟩
    | refine ⟨rfl, ?_⟩
    | refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, ?_⟩)
  try simp only [vcBindVal]
  try (intro _ hbv; subst hbv)
  rw [show ∀ (a : AnnStmt) (l : List AnnStmt), a :: l = [a] ++ l from fun _ _ => rfl]
  refine vcStmtListGen_append (J := fun s => ∃ lv bg mA, s = dmSX lv bg sb soff flush dw.stBid lf mA os ∧
      DMGzXQ prog gEnv m0 os0 m3 os sb soff flush dw lf mA bg lv ∧
      (∃ p ps, readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "pending" = some p ∧
        readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some ps ∧ p + lv ≤ ps))
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  rotate_left
  · rintro s' ⟨lv, bg, mA, rfl, hq, hpp⟩
    refine vcStmtListGen_mono ?_ (hxf' lv bg mA hq hpp)
    refine ⟨fun s2 hs2 => ?_, fun _ h => h.elim, fun _ h => h.elim, fun _ _ _ h => h, fun _ _ h => h.elim⟩
    obtain ⟨mB, hoG, rfl⟩ := hs2
    exact ⟨mB, hoG, by simp [dmSX, dmRegs3, SymState.exitBlock]⟩
  rw [vcStmtListGen_singleton_mk, vcStmtGen_whileLoop_mk]
  dsimp only [↓reduceIte, dmgXLoopL]
  refine ⟨?_, fun n s1 hinv1 => ?_⟩
  · exact ⟨_, _, mm, rfl, rfl, hQ0⟩
  obtain ⟨lv, bg, mA, rfl, hn, hq⟩ := hinv1
  have hinvA := hq.1.1.2.2.1
  obtain ⟨_, _, _, _, _, gA, _, _, _, hgA, hsum⟩ := hq.2.1
  obtain ⟨pA, hpA, hbgA⟩ := hq.2.2
  rcases hinvA.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lbA, pbsA, po1A, pdA, _, _, _, _, _, _, _, _, pblkA,
      r1A, r2A, r3A, r4A, r5A, _, _, _, _, _, _, _, _, _,
      k1A, k2A, k3A, k4A, k5A, _⟩
  have epA : pdA = pA := Option.some.inj (r5A.symm.trans hpA)
  subst epA
  have rPA := dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl hpA
  have rSA := dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl r2A
  have hlv : lv < 65536 := by omega
  dsimp only [dmSX, dmRegs3]
  rw [dmg_xcond]
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "pending") (b := dw.stBid)
    (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rPA
  vc_steps
  refine ⟨fun hc => Val.noConfusion hc, dmg_add_u64 (by omega) rfl rfl (fun r hr => ?_)⟩
  have hre : r = BitVec.ofNat 64 (pdA + lv) := by
    apply BitVec.eq_of_toNat_eq; rw [hr]; simp; omega
  subst hre
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "pending_buf_size")
    (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rSA
  vc_steps
  refine dmg_gt_u64 (by omega) (by omega) ?_
  by_cases hlt : pbsA < pdA + lv
  · simp only [hlt, ↓reduceIte]
    refine dmg_vcbr (k := .i32) (fun _ => ?_) (fun h0 => absurd (by decide) h0)
    refine vcStmtGen_mono ?_ (hxb' lv bg mA hq ⟨pdA, pbsA, hpA, r2A, hlt⟩)
    refine ⟨fun s3 hs3 => ?_, fun _ h => h.elim, fun _ h => h.elim, fun _ _ _ h => h, fun _ _ h => h.elim⟩
    obtain ⟨lv', bg', mB, rfl, hlt', hq'⟩ := hs3
    refine ⟨by rw [hn]; exact hlt', ?_⟩
    first
      | exact ⟨lv', bg', mB, rfl, rfl, hq'⟩
      | exact ⟨lv', bg', mB, rfl, hq'⟩
  · simp only [hlt, ↓reduceIte]
    refine dmg_vcbr (k := .i32) (fun h0 => absurd h0 (by decide)) (fun _ => ?_)
    exact ⟨lv, bg, mA, rfl, hq, pdA, pbsA, hpA, r2A, by omega⟩

end Zlib.Proof.DeflateMainGz
