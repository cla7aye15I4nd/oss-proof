import Zlib.Proof.Deflate.Main.Gz.CrcP
import Zlib.Proof.Deflate.Main.Gz.NullB

/-!
# `deflate()` GZIP_STATE NULL branch — `DMGzNullBytes` proved (`Zlib.Proof.DeflateMainGzNullBP`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

theorem dmg_pend_rf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {mc m3 : Mem} {os : OSState} {st : BlockId} {stblk : Block}
    (hmut : MemMutRange mc m3 st 40 48) (hstc : mc.blocks st = some stblk) (hne : st ≠ os.errnoBlk) :
    ∀ fld, fld ≠ "pending" → readField? prog.tags m3 (.ptr st 0) "internal_state" fld =
      readField? prog.tags mc (.ptr st 0) "internal_state" fld := by
  have hok := internalStateLayoutOK_of_init h
  have hcomp := internalStateSchemaComplete_of_init h
  intro fld hfld
  unfold readField?
  cases hfl : fieldLayout? prog.tags (.structTy "internal_state") fld with
  | none => rfl
  | some p =>
    obtain ⟨foff, fty⟩ := p
    simp only [bind, Option.bind]
    obtain ⟨fd, hmem, hname, hoff, hty⟩ := hcomp fld foff fty hfl
    have hlf_mem := (StructSchema.field?_mem (fld := "pending") (s := internalStateSchema)
      (fd := ⟨"pending", 40, .typedef "ulg" (.int .u64), 8, 8⟩) (by deflate_schema_field_tac)).1
    have hdisj := hok.pairwise_disjoint hmem hlf_mem (by rw [hname]; exact hfld)
    have hsz := (hok.fieldSizesAligns fd hmem).1
    have hlt := (hok.fieldMeta hmem).2.1
    have hsize : internalStateSchema.size = 5968 := rfl
    subst hoff hty
    refine GzlibCore.readVal_eq_of_memMutRange hmut hstc hne (d7_off_nonneg _ (by omega)) ?_
    rw [d7_off _ (by omega), hsz]
    dsimp only at hdisj
    omega

theorem dmGzNullBytes_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : DMGzNullBytes h userExt B := by
  intro m mc m3 os sb soff flush st lf dw hc mm hi hs m1 ha m2 hb hgz
  obtain ⟨hpre, _, _, _, hmu, hlibc, _, _, hao, _, hmut, _, hdw, hinv, hinv3⟩ := hc
  subst hdw
  have hok_d := internalStateLayoutOK_of_init h
  have hmid := hi.1
  obtain ⟨_, _, _, _, _, _, _, Fsbo, _, Fne⟩ := dmt_ctx hpre hao hmu hlibc hmut hinv hinv3 hmid
  have hinvm := hmid.2.2.1
  have hxm := hmid.2.2.2.1
  obtain ⟨⟨m7, hro, hmut1⟩, _, hinv1, _⟩ := ha
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbst : sb ≠ dw.stBid := fun e => Fsbo (e ▸ hstO)
  obtain ⟨stblk, hstb, _⟩ := hinvm.owned_heap _ hstO
  have hS1 : m1.blocks dw.stBid = mm.blocks dw.stBid :=
    (hmut1.2.1 _ (Ne.symm hsbst)).trans (hro.2.1 _ (lt_nextBlock_of_some hstb))
  have hT2 : ∀ fld, fld ≠ "pending" → readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => (hb.2.2.2.1 fld hf).trans (readField?_congr_block _ hS1)
  have hN2 : ∀ fld, fld ≠ "pending" → readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hT2 fld hf]
  have hpdm : readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "pending" = some 0 :=
    hi.2.2.1 (Or.inl hs)
  have hpd1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "pending" = some 0 := by
    rw [readNatField?_congr_block _ hS1]; exact hpdm
  have hpd2 := hb.2.2.1 0 hpd1
  obtain ⟨bv, hbvm, hbv8⟩ := dmg_bv8 h hxm hinvm
  have hbv2 := (hN2 _ (by decide)).trans hbvm
  have hinv2 := hb.2.1
  obtain ⟨lb, pbs, _, _, _, _, _, _, _, _, _, _, _, r1, r2, _, _, _, _, _, _, _, _, _, _, _, _, k1, _, k3, _,
    _, _, _, _, _, _⟩ := hinv2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨biBuf, pblk, hne, hstAt, hpb_rv, hpend_rv, hbb_rv, hbv_rv, hpblk, hprw, hpsz, hple, hbv16, _⟩ :=
    Zlib.Proof.TreesCore.deflateCore_bitStream_setup h hinv2.1 hpd2 hbv2 r2
  have sh := Zlib.Proof.TreesCore.BitStreamHeap.init (os := os) hne hstAt hpb_rv hpend_rv hbb_rv hbv_rv
    ⟨pblk, hpblk, hprw, hpsz⟩ hple hbv16
  obtain ⟨lv, hlv, _⟩ : ∃ lv, readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "level" = some lv ∧ True := by
    obtain ⟨_, _, _, _, _, _, _, _, _, r4, _⟩ := hinvm.1.2.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨_, r4, trivial⟩
  obtain ⟨sg, hsg, _⟩ : ∃ sg, readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "strategy" = some sg ∧
      True := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, r5, _⟩ := hinvm.1.2.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨_, r5, trivial⟩
  have hcomp := internalStateSchemaComplete_of_init h
  have hlv2 : readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "level" = some lv := by
    unfold readIntField? at hlv ⊢; rw [hT2 _ (by decide)]; exact hlv
  have hsg2 : readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "strategy" = some sg := by
    unfold readIntField? at hsg ⊢; rw [hT2 _ (by decide)]; exact hsg
  have rL2 := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hlv2
  have rS2 := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hsg2
  obtain ⟨st2, hst2, _⟩ := hinv2.owned_heap _ hstO
  have hval : ∀ (mk m1' : Mem) (blk : Block) (vals : FieldVals), mk.blocks dw.stBid = some blk →
      MemMutRange mk m1' dw.stBid 40 48 →
      readField? prog.tags mk (.ptr dw.stBid 0) "internal_state" "level" =
        readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "level" →
      readField? prog.tags mk (.ptr dw.stBid 0) "internal_state" "strategy" =
        readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "strategy" →
      StructAt prog.tags m1' dw.stBid 0 internalStateSchema true vals →
      StructAt prog.tags m1' dw.stBid 0 internalStateSchema true
        ((vals.set "level" (.int .i32 (BitVec.ofInt IntKind.i32.bits lv))).set "strategy"
          (.int .i32 (BitVec.ofInt IntKind.i32.bits sg))) := by
    intro mk m1' blk vals hb' hm1 hL hS hs1
    have hR := dmg_pend_rf h hm1 hb' Fne
    have rL : readField? prog.tags m1' (.ptr dw.stBid 0) "internal_state" "level" =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits lv)) := (hR _ (by decide)).trans (hL.trans rL2)
    have rS : readField? prog.tags m1' (.ptr dw.stBid 0) "internal_state" "strategy" =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits sg)) := (hR _ (by decide)).trans (hS.trans rS2)
    exact (hs1.withField (fld := "level") (by deflate_schema_field_tac)
      (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) rL)).withField (fld := "strategy")
      (by deflate_schema_field_tac) (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) rS)
  dsimp only [dmS, dmRegs3, dmgNT, dmgNullThen, dmgNullIf, dmgG, dmgThen, dmgBlk, dmGzStmts, dmStmts, deflateMainAnn,
    deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append,
    List.nil_append]
  simp only [List.drop, List.take, List.headD, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtListGen_cons_mk]
  refine sh.vc_put_byte (by reg_lookup_tac) (by omega) (fun _ _ _ => dmg_val_lit hne) (fun ma sha => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk]
  refine sha.vc_put_byte (by reg_lookup_tac) (by omega) (fun _ _ _ => dmg_val_lit hne) (fun mb shb => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk]
  refine shb.vc_put_byte (by reg_lookup_tac) (by omega) (fun _ _ _ => dmg_val_lit hne) (fun mc' shc => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk]
  refine shc.vc_put_byte (by reg_lookup_tac) (by omega) (fun _ _ _ => dmg_val_lit hne) (fun md shd => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk]
  refine shd.vc_put_byte (by reg_lookup_tac) (by omega) (fun _ _ _ => dmg_val_lit hne) (fun me she => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk]
  obtain ⟨sbe, hsbe⟩ := she.sAt.blk_some
  refine she.vc_put_byte (by reg_lookup_tac) (by omega)
    (fun m1' hm1 hs1 => dmg_val_level (by reg_lookup_tac)
      (hval me m1' sbe _ hsbe hm1 (she.readField?_unchanged hcomp hst2 (by decide))
        (she.readField?_unchanged hcomp hst2 (by decide)) hs1) (by vc_field_vals_tac) (by vc_field_vals_tac))
    (fun mf shf => ?_)
  dsimp only; rw [vcStmtListGen_singleton_mk]
  refine shf.vc_put_byte (by reg_lookup_tac) (by omega) (fun _ _ _ => dmg_val_lit hne) (fun mg shg => ?_)
  have hpo2 : readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) :=
    (hT2 _ (by decide)).trans hi.2.2.2.2.2.2.1
  have hsym2 := (hN2 _ (by decide)).trans (hi.2.2.2.2.2.1 _ hs (by decide))
  exact ⟨mg, dmg_bytesOut_of_bsh (k := 7) h hb.1 hinv2 Fsbo hpo2 hpd2 r2 hbv8 (Or.inl hsym2)
    (fun w hw => by simp at hw; omega) shg, rfl⟩
