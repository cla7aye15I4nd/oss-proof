import Zlib.Proof.Deflate.Main.Gz.ElseV

/-!
# `deflate()` GZIP_STATE with a header — the 7 header bytes (`Zlib.Proof.DeflateMainGzElseB`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

/-- A `put_byte(s, e)` statement. -/
def dmgPBS (e : CExpr) : AnnStmt :=
  .block [.expr (.assign .eq (.index (.arrow (.var "s") "pending_buf")
      (.incDec .postInc (.arrow (.var "s") "pending"))) (.cast (.typedef "Bytef" (.typedef "Byte" (.int .u8))) e))]

theorem dmg_else_take7 : dmgElse.take 7 = [dmgPBS (dmgPB dmgElse 0), dmgPBS (dmgPB dmgElse 1),
    dmgPBS (dmgPB dmgElse 2), dmgPBS (dmgPB dmgElse 3), dmgPBS (dmgPB dmgElse 4), dmgPBS (dmgPB dmgElse 5),
    dmgPBS (dmgPB dmgElse 6)] := rfl

/-- The header-field facts the header bytes read. -/
structure DMGzHF (prog : Prog) (m : Mem) (hb : BlockId) (ho : Int64) : Prop where
  blk : (m.blocks hb).isSome = true
  text : ∃ t : BitVec 32, readField? prog.tags m (.ptr hb ho) "gz_header_s" "text" = some (.int .i32 t)
  hcrc : ∃ c : BitVec 32, readField? prog.tags m (.ptr hb ho) "gz_header_s" "hcrc" = some (.int .i32 c)
  time : ∃ v : BitVec 64, readField? prog.tags m (.ptr hb ho) "gz_header_s" "time" = some (.int .u64 v)
  os : ∃ v : BitVec 32, readField? prog.tags m (.ptr hb ho) "gz_header_s" "os" = some (.int .i32 v)
  xlen : readField? prog.tags m (.ptr hb ho) "gz_header_s" "extra" ≠ some .null →
    ∃ v : BitVec 32, readField? prog.tags m (.ptr hb ho) "gz_header_s" "extra_len" = some (.int .u32 v)
  extra : ∃ ep, readField? prog.tags m (.ptr hb ho) "gz_header_s" "extra" = some ep ∧
    (ep = .null ∨ ∃ b o, ep = .ptr b o)
  name : ∃ np, readField? prog.tags m (.ptr hb ho) "gz_header_s" "name" = some np ∧
    (np = .null ∨ ∃ b o, np = .ptr b o)
  comment : ∃ cp, readField? prog.tags m (.ptr hb ho) "gz_header_s" "comment" = some cp ∧
    (cp = .null ∨ ∃ b o, cp = .ptr b o)

theorem DMGzHF.congr {prog : Prog} {m m' : Mem} {hb : BlockId} {ho : Int64} (H : DMGzHF prog m hb ho)
    (he : m'.blocks hb = m.blocks hb) : DMGzHF prog m' hb ho := by
  have r : ∀ fld, readField? prog.tags m' (.ptr hb ho) "gz_header_s" fld =
      readField? prog.tags m (.ptr hb ho) "gz_header_s" fld := fun _ => readField?_congr_block _ he
  obtain ⟨h1, ⟨t, h2⟩, ⟨c, h3⟩, ⟨v, h4⟩, ⟨o, h5⟩, h6, ⟨e, h7, h7'⟩, ⟨n, h8, h8'⟩, ⟨k, h9, h9'⟩⟩ := H
  refine ⟨by rw [he]; exact h1, ⟨t, (r _).trans h2⟩, ⟨c, (r _).trans h3⟩, ⟨v, (r _).trans h4⟩, ⟨o, (r _).trans h5⟩,
    ?_, ⟨e, (r _).trans h7, h7'⟩, ⟨n, (r _).trans h8, h8'⟩, ⟨k, (r _).trans h9, h9'⟩⟩
  intro hne
  obtain ⟨x, hx⟩ := h6 (fun hnull => hne ((r _).trans hnull))
  exact ⟨x, (r _).trans hx⟩

theorem dmg_else_bytes {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {m2 : Mem} {os : OSState} {sb : BlockId}
    {soff : Int64} {flush : BitVec IntKind.i32.bits} {lf : Int} {dw : DeflateWitness} {hb : BlockId} {ho : Int64}
    {pend bv : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m2 os)
    (hinv2 : DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw) (hsbo : sb ∉ dw.ownedList)
    (hpo2 : readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0))
    (hpd2 : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "pending" = some pend)
    (hpl : pend ≤ 3)
    (hsym2 : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)
    (hbv2 : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv) (hbv8 : bv < 8)
    (hgz : readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "gzhead" = some (.ptr hb ho))
    (hbS : hb ≠ dw.stBid) (hbP : hb ≠ dw.pbufBid) (H : DMGzHF prog m2 hb ho) (Fne : dw.stBid ≠ os.errnoBlk)
    (hK : ∀ m4, DMGzBytesOut prog gEnv m0 os0 m2 m4 os sb soff dw 7 →
      K.normal (dmS sb soff flush dw.stBid lf m4 os)) :
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      (dmS sb soff flush dw.stBid lf m2 os) (dmgElse.take 7) := by
  have hok_d := internalStateLayoutOK_of_init h
  have hok_h := gzHeaderLayoutOK_of_init h
  have hcomp := internalStateSchemaComplete_of_init h
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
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
  obtain ⟨t, htx⟩ := H.text
  obtain ⟨c, hhc⟩ := H.hcrc
  obtain ⟨tv, htm⟩ := H.time
  obtain ⟨ov, hos⟩ := H.os
  obtain ⟨ep, hex, hep⟩ := H.extra
  obtain ⟨np, hnm, hnp⟩ := H.name
  obtain ⟨cp, hcm, hcp⟩ := H.comment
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
  dsimp only [dmS, dmRegs3]
  rw [dmg_else_take7]
  have hp0 : pend < pbs := by omega
  rw [vcStmtListGen_cons_mk]
  refine sh.vc_put_byte (by reg_lookup_tac) (by omega) (fun m1' hm1 hs1 => ?_) (fun ma sha => ?_)
  · obtain ⟨sb0, hsb0⟩ := sh.sAt.blk_some
    exact dmg_val_flag hok_h (hvG _ m1' _ _ _ _ sh (fun _ hw => by cases hw) hsb0 hm1 hs1) (by reg_lookup_tac)
      (by vc_field_vals_tac) hbS (hbk _ m1' _ _ sh hm1) ((rH _ m1' _ _ sh hm1 _).trans htx)
      ((rH _ m1' _ _ sh hm1 _).trans hhc) ((rH _ m1' _ _ sh hm1 _).trans hex) ((rH _ m1' _ _ sh hm1 _).trans hnm)
      ((rH _ m1' _ _ sh hm1 _).trans hcm) hep hnp hcp
  dsimp only; rw [vcStmtListGen_cons_mk]
  refine sha.vc_put_byte (by reg_lookup_tac) (by omega) (fun m1' hm1 hs1 => ?_) (fun mb shb => ?_)
  · obtain ⟨sb0, hsb0⟩ := sha.sAt.blk_some
    exact dmg_val_time0 hok_h (hvG _ m1' _ _ _ _ sha hWs hsb0 hm1 hs1) (by reg_lookup_tac)
      (by vc_field_vals_tac) hbS hne2 (hbk _ m1' _ _ sha hm1) ((rH _ m1' _ _ sha hm1 _).trans htm)
  dsimp only; rw [vcStmtListGen_cons_mk]
  refine shb.vc_put_byte (by reg_lookup_tac) (by omega) (fun m1' hm1 hs1 => ?_) (fun mc' shc => ?_)
  · obtain ⟨sb0, hsb0⟩ := shb.sAt.blk_some
    exact dmg_val_timek hok_h (hvG _ m1' _ _ _ _ shb hWs2 hsb0 hm1 hs1) (by reg_lookup_tac)
      (by vc_field_vals_tac) hbS hne2 (hbk _ m1' _ _ shb hm1) (Or.inl rfl) ((rH _ m1' _ _ shb hm1 _).trans htm)
  dsimp only; rw [vcStmtListGen_cons_mk]
  refine shc.vc_put_byte (by reg_lookup_tac) (by omega) (fun m1' hm1 hs1 => ?_) (fun md shd => ?_)
  · obtain ⟨sb0, hsb0⟩ := shc.sAt.blk_some
    exact dmg_val_timek hok_h (hvG _ m1' _ _ _ _ shc (fun w hw => by simp at hw; exact hw) hsb0 hm1 hs1)
      (by reg_lookup_tac) (by vc_field_vals_tac) hbS hne2 (hbk _ m1' _ _ shc hm1) (Or.inr (Or.inl rfl))
      ((rH _ m1' _ _ shc hm1 _).trans htm)
  dsimp only; rw [vcStmtListGen_cons_mk]
  refine shd.vc_put_byte (by reg_lookup_tac) (by omega) (fun m1' hm1 hs1 => ?_) (fun me she => ?_)
  · obtain ⟨sb0, hsb0⟩ := shd.sAt.blk_some
    exact dmg_val_timek hok_h (hvG _ m1' _ _ _ _ shd (fun w hw => by simp at hw; exact hw) hsb0 hm1 hs1)
      (by reg_lookup_tac) (by vc_field_vals_tac) hbS hne2 (hbk _ m1' _ _ shd hm1) (Or.inr (Or.inr rfl))
      ((rH _ m1' _ _ shd hm1 _).trans htm)
  dsimp only; rw [vcStmtListGen_cons_mk, dmg_pb5]
  refine she.vc_put_byte (by reg_lookup_tac) (by omega) (fun m1' hm1 hs1 => ?_) (fun mf shf => ?_)
  · obtain ⟨sb0, hsb0⟩ := she.sAt.blk_some
    exact dmg_val_level (by reg_lookup_tac)
      (hvG _ m1' _ _ _ _ she (fun w hw => by simp at hw; exact hw) hsb0 hm1 hs1)
      (by vc_field_vals_tac) (by vc_field_vals_tac)
  dsimp only; rw [vcStmtListGen_singleton_mk]
  refine shf.vc_put_byte (by reg_lookup_tac) (by omega) (fun m1' hm1 hs1 => ?_) (fun mg shg => ?_)
  · obtain ⟨sb0, hsb0⟩ := shf.sAt.blk_some
    exact dmg_val_os hok_h (hvG _ m1' _ _ _ _ shf (fun w hw => by simp at hw; exact hw) hsb0 hm1 hs1)
      (by reg_lookup_tac) (by vc_field_vals_tac) hbS hne2 (hbk _ m1' _ _ shf hm1) ((rH _ m1' _ _ shf hm1 _).trans hos)
  exact hK mg (dmg_bytesOut_of_bsh (k := 7) h hlib hinv2 hsbo hpo2 hpd2 r2 hbv8 (Or.inl hsym2)
    (fun w hw => by simp at hw ⊢; try exact hw) shg)

end Zlib.Proof.DeflateMainGz
