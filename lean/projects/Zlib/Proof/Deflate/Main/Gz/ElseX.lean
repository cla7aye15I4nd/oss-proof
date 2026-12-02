import Zlib.Proof.Deflate.Main.Gz.ElseB

/-!
# `deflate()` GZIP_STATE with a header — the extra-length bytes (`Zlib.Proof.DeflateMainGzElseX`)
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

theorem dmg_pne_null {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {t1 t2 : CTy} {z : BitVec IntKind.i32.bits}
    {K : Val → CTy → Prop} (ht1 : t1.isPtr = true) (hz : z = 0) (hk : K (.int .i32 0) (.int .i32)) :
    vcBinary cfg tags m .ne .null t1 (.int .i32 z) t2 K := by
  subst hz
  unfold vcBinary
  simp only [ht1, Bool.true_or, Bool.true_and]
  simp [vcPtrEqBool?]
  exact hk

theorem dmg_pne_ptr {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {t1 t2 : CTy} {z : BitVec IntKind.i32.bits}
    {b : BlockId} {o : Int64}
    {K : Val → CTy → Prop} (ht1 : t1.isPtr = true) (hz : z = 0) (hk : K (.int .i32 1) (.int .i32)) :
    vcBinary cfg tags m .ne (.ptr b o) t1 (.int .i32 z) t2 K := by
  subst hz
  unfold vcBinary
  simp only [ht1, Bool.true_or, Bool.true_and]
  simp [vcPtrEqBool?]
  exact hk

theorem dmg_else_extra {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {m2 : Mem} {os : OSState} {sb : BlockId}
    {soff : Int64} {flush : BitVec IntKind.i32.bits} {lf : Int} {dw : DeflateWitness} {hb : BlockId} {ho : Int64}
    {pend bv : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m2 os)
    (hinv2 : DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw) (hsbo : sb ∉ dw.ownedList)
    (hpo2 : readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0))
    (hpd2 : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "pending" = some pend)
    (hpl : pend ≤ 10)
    (hsym2 : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)
    (hbv2 : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv) (hbv8 : bv < 8)
    (hgz : readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "gzhead" = some (.ptr hb ho))
    (hbS : hb ≠ dw.stBid) (hbP : hb ≠ dw.pbufBid) (H : DMGzHF prog m2 hb ho) (Fne : dw.stBid ≠ os.errnoBlk)
    (hK : ∀ m4, (m4 = m2 ∨ DMGzBytesOut prog gEnv m0 os0 m2 m4 os sb soff dw 2) →
      K.normal (dmS sb soff flush dw.stBid lf m4 os)) :
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      (dmS sb soff flush dw.stBid lf m2 os) (dmgElse.getD 7 (.block [])) := by
  have hok_d := internalStateLayoutOK_of_init h
  have hok_h := gzHeaderLayoutOK_of_init h
  have hcomp := internalStateSchemaComplete_of_init h
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsa := dmg_structAt h hinv2
  have hsaG := hsa.withField (fld := "gzhead") (by deflate_schema_field_tac)
      (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) hgz)
  have F3 := hok_h.fieldLayoutSome ⟨"extra", 24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩
    (StructSchema.field?_mem (fld := "extra") (by rfl)).1
  dsimp only at F3
  have M0 : ∀ p ∈ ([] : List (BlockId × Int64 × Nat)), p = (dw.stBid, Int64.ofInt 40, 8) := fun _ hp => by cases hp
  have hbk2 : ∃ blk, m2.blocks hb = some blk := by
    have := H.blk
    cases e : m2.blocks hb with
    | none => rw [e] at this; cases this
    | some blk => exact ⟨blk, rfl⟩
  rw [show dmgElse.getD 7 (.block []) = .ifStmt (.binary .ne (.arrow (.arrow (.var "s") "gzhead") "extra") (.lit 0))
    (.block [dmgPBS (dmgPB dmgEx 0), dmgPBS (dmgPB dmgEx 1)]) none from rfl]
  dsimp only [dmS, dmRegs3]
  rw [vcStmtGen_ifStmt_none_mk]
  vc_steps
  obtain ⟨ep, hex, hep⟩ := H.extra
  refine dmg_hfld M0 hsaG (by reg_lookup_tac) (by vc_field_vals_tac) hbS hbk2 F3 (Or.inr ⟨_, rfl⟩) hex ?_
  vc_steps
  rcases hep with rfl | ⟨eb, eo, rfl⟩
  · refine dmg_pne_null rfl (by decide) ?_
    simp only [vcBranch, vcTruthy]
    refine ⟨fun h0 => absurd h0 (by decide), fun _ => hK m2 (Or.inl rfl)⟩
  refine dmg_pne_ptr rfl (by decide) ?_
  simp only [vcBranch, vcTruthy]
  refine ⟨fun _ => ?_, fun h0 => absurd (by decide) h0⟩
  vc_steps
  obtain ⟨lb, pbs, _, _, _, _, _, _, _, _, _, _, _, r1, r2, _, _, _, _, _, _, _, _, _, _, _, _, k1, _, k3, _,
    _, _, _, _, _, _⟩ := hinv2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨biBuf, pblk, hne, hstAt, hpb_rv, hpend_rv, hbb_rv, hbv_rv, hpblk, hprw, hpsz, hple, hbv16, _⟩ :=
    Zlib.Proof.TreesCore.deflateCore_bitStream_setup h hinv2.1 hpd2 hbv2 r2
  have sh := Zlib.Proof.TreesCore.BitStreamHeap.init (os := os) hne hstAt hpb_rv hpend_rv hbb_rv hbv_rv
    ⟨pblk, hpblk, hprw, hpsz⟩ hple hbv16
  obtain ⟨lv, hlv, _⟩ : ∃ lv, readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "level" = some lv ∧ True := by
    obtain ⟨_, _, _, _, _, _, _, _, _, r4, _⟩ := hinv2.1.2.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨_, r4, trivial⟩
  obtain ⟨sg, hsg, _⟩ : ∃ sg, readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "strategy" = some sg ∧
      True := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, r5, _⟩ := hinv2.1.2.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨_, r5, trivial⟩
  have rL2 := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hlv
  have rS2 := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hsg
  obtain ⟨st2, hst2, _⟩ := hinv2.owned_heap _ hstO
  have hne2 : dw.stBid ≠ dw.pbufBid := hne
  -- the header block is untouched by the byte writes
  have hHB : ∀ (mk m1' : Mem) p W, Zlib.Proof.TreesCore.BitStreamHeap prog.tags m2 os mk os dw.stBid dw.pbufBid
      pbs pend p biBuf bv W → MemMutRange mk m1' dw.stBid 40 48 → m1'.blocks hb = m2.blocks hb := by
    intro mk m1' p W shk hm
    exact (hm.2.1 hb hbS).trans (dmt_bsh_sb shk H.blk hbS hbP)
  have hvG : ∀ (mk m1' : Mem) p W (blk : Block) (vals : FieldVals),
      Zlib.Proof.TreesCore.BitStreamHeap prog.tags m2 os mk os dw.stBid dw.pbufBid pbs pend p biBuf bv W →
      (∀ w ∈ W, w = "pending") → mk.blocks dw.stBid = some blk → MemMutRange mk m1' dw.stBid 40 48 →
      StructAt prog.tags m1' dw.stBid 0 internalStateSchema true vals →
      StructAt prog.tags m1' dw.stBid 0 internalStateSchema true
        (((vals.set "level" (.int .i32 (BitVec.ofInt IntKind.i32.bits lv))).set "strategy"
          (.int .i32 (BitVec.ofInt IntKind.i32.bits sg))).set "gzhead" (.ptr hb ho)) := by
    intro mk m1' p W blk vals shk hW hb' hm1 hs1
    have hR := dmg_pend_rf h hm1 hb' Fne
    have u : ∀ fld, fld ≠ "pending" → readField? prog.tags mk (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld :=
      fun fld hf => shk.readField?_unchanged hcomp hst2 (fun hm => hf (hW _ hm))
    have rL : readField? prog.tags m1' (.ptr dw.stBid 0) "internal_state" "level" =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits lv)) := (hR _ (by decide)).trans ((u _ (by decide)).trans rL2)
    have rS : readField? prog.tags m1' (.ptr dw.stBid 0) "internal_state" "strategy" =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits sg)) := (hR _ (by decide)).trans ((u _ (by decide)).trans rS2)
    have rG : readField? prog.tags m1' (.ptr dw.stBid 0) "internal_state" "gzhead" = some (.ptr hb ho) :=
      (hR _ (by decide)).trans ((u _ (by decide)).trans hgz)
    exact ((hs1.withField (fld := "level") (by deflate_schema_field_tac)
      (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) rL)).withField (fld := "strategy")
      (by deflate_schema_field_tac) (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) rS)).withField
      (fld := "gzhead") (by deflate_schema_field_tac)
      (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) rG)
  have hHF : ∀ (mk m1' : Mem) p W, Zlib.Proof.TreesCore.BitStreamHeap prog.tags m2 os mk os dw.stBid dw.pbufBid
      pbs pend p biBuf bv W → MemMutRange mk m1' dw.stBid 40 48 → DMGzHF prog m1' hb ho :=
    fun mk m1' p W shk hm => H.congr (hHB mk m1' p W shk hm)
  obtain ⟨xv, hxl⟩ := H.xlen (by simp [hex])
  have rH : ∀ (mk m1' : Mem) p W, Zlib.Proof.TreesCore.BitStreamHeap prog.tags m2 os mk os dw.stBid dw.pbufBid
      pbs pend p biBuf bv W → MemMutRange mk m1' dw.stBid 40 48 → ∀ fld,
      readField? prog.tags m1' (.ptr hb ho) "gz_header_s" fld = readField? prog.tags m2 (.ptr hb ho) "gz_header_s" fld :=
    fun mk m1' p W shk hm _ => readField?_congr_block _ (hHB mk m1' p W shk hm)
  have hbk : ∀ (mk m1' : Mem) p W, Zlib.Proof.TreesCore.BitStreamHeap prog.tags m2 os mk os dw.stBid dw.pbufBid
      pbs pend p biBuf bv W → MemMutRange mk m1' dw.stBid 40 48 → ∃ blk, m1'.blocks hb = some blk := by
    intro mk m1' p W shk hm
    have := H.blk; rw [← hHB mk m1' p W shk hm] at this
    cases e : m1'.blocks hb with
    | none => rw [e] at this; cases this
    | some blk => exact ⟨blk, rfl⟩
  have hWs : ∀ w ∈ (["pending"] : List String), w = "pending" := fun w hw => by simpa using hw
  have hWs2 : ∀ w ∈ (["pending", "pending"] : List String), w = "pending" := fun w hw => by simp at hw; exact hw
  refine sh.vc_put_byte (by reg_lookup_tac) (by omega) (fun m1' hm1 hs1 => ?_) (fun ma sha => ?_)
  · obtain ⟨sb0, hsb0⟩ := sh.sAt.blk_some
    exact dmg_val_xlen hok_h (hvG _ m1' _ _ _ _ sh (fun _ hw => by cases hw) hsb0 hm1 hs1) (by reg_lookup_tac)
      (by vc_field_vals_tac) hbS hne2 (hbk _ m1' _ _ sh hm1) (Or.inl rfl) ((rH _ m1' _ _ sh hm1 _).trans hxl)
  vc_steps
  refine sha.vc_put_byte (by reg_lookup_tac) (by omega) (fun m1' hm1 hs1 => ?_) (fun mb shb => ?_)
  · obtain ⟨sb0, hsb0⟩ := sha.sAt.blk_some
    exact dmg_val_xlen hok_h (hvG _ m1' _ _ _ _ sha (fun w hw => by simp at hw; exact hw) hsb0 hm1 hs1)
      (by reg_lookup_tac) (by vc_field_vals_tac) hbS hne2 (hbk _ m1' _ _ sha hm1) (Or.inr rfl)
      ((rH _ m1' _ _ sha hm1 _).trans hxl)
  vc_steps
  exact hK mb (Or.inr (dmg_bytesOut_of_bsh (k := 2) h hlib hinv2 hsbo hpo2 hpd2 r2 hbv8 (Or.inl hsym2)
    (fun w hw => by simp at hw ⊢; try exact hw) shb))

end Zlib.Proof.DeflateMainGz
