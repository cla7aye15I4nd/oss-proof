import Zlib.Proof.Deflate.Main.Gz.HOut

/-!
# `deflate()` HCRC_STATE — the two CRC bytes and the `crc32` reset (`Zlib.Proof.DeflateMainGzHBytes`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

theorem dmg_hbytes {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {m1 : Mem} {os : OSState} {sb : BlockId}
    {soff : Int64} {flush : BitVec IntKind.i32.bits} {lf : Int} {dw : DeflateWitness} {p1 q bv : Nat}
    (hinv1 : DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw) (hlib1 : LibGlobalsOk prog gEnv m0 os0 m1 os)
    (hsbo : sb ∉ dw.ownedList)
    (hpd1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "pending" = some p1)
    (hpbs : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some q)
    (hroom : p1 + 2 ≤ q)
    (hpo1 : readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0))
    (hbv1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv) (hbv8 : bv < 8)
    (hsym1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)
    (htc1 : TypedCell prog.tags m1 (.ptr sb soff) (.structTy "z_stream_s"))
    (hs0 : 0 ≤ soff.toInt) (hs1 : soff.toInt + 112 < 2 ^ 63)
    (hK : ∀ m2 m7 m4 (bv' : BitVec 64), DMGzBytesOut prog gEnv m0 os0 m1 m2 os sb soff dw 2 → ROExt m2 m7 →
      MemMutRange m7 m4 sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 104) →
      readField? prog.tags m4 (.ptr sb soff) "z_stream_s" "adler" = some (.int .u64 bv') →
      K.normal (dmS sb soff flush dw.stBid lf m4 os)) :
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      (dmS sb soff flush dw.stBid lf m1 os) (dmgHT.drop 1) := by
  have hok_s := zStreamLayoutOK_of_init h
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbst : sb ≠ dw.stBid := fun e => hsbo (e ▸ hstO)
  have hsbpb : sb ≠ dw.pbufBid := fun e => hsbo (e ▸ hpbO)
  obtain ⟨biBuf, pblk, hne, hstAt, hpb_rv, hpend_rv, hbb_rv, hbv_rv, hpblk, hprw, hpsz, hple, hbv16, _⟩ :=
    Zlib.Proof.TreesCore.deflateCore_bitStream_setup h hinv1.1 hpd1 hbv1 hpbs
  have sh := Zlib.Proof.TreesCore.BitStreamHeap.init (os := os) hne hstAt hpb_rv hpend_rv hbb_rv hbv_rv
    ⟨pblk, hpblk, hprw, hpsz⟩ hple hbv16
  have hsbS : (m1.blocks sb).isSome = true := by rcases htc1 with ⟨b, o, blk, hp, hb, _⟩; cases hp; simp [hb]
  obtain ⟨ad, had⟩ := hinv1.1.2.2.2.2.2.2.1
  have rAD := dm_rf_u64 hok_s rfl (by deflate_schema_field_tac) rfl had
  have hsS := (Zlib.Proof.typedCell_to_structAt_zStream h htc1).withField (fld := "adler")
    (by deflate_schema_field_tac) (readVal_of_readField?_schema hok_s rfl (by deflate_schema_field_tac) rAD)
  have hvA : (FieldVals.empty.set "adler" (.int .u64 (BitVec.ofNat 64 ad))) "adler" =
      some (.int .u64 (BitVec.ofNat 64 ad)) := FieldVals.set_self _ _ _
  have hS : ∀ mk m1', mk.blocks sb = m1.blocks sb → MemMutRange mk m1' dw.stBid 40 48 →
      m1'.blocks sb = m1.blocks sb := fun mk m1' h1 h2 => (h2.2.1 sb hsbst).trans h1
  have hne1 : dw.stBid ≠ sb := fun e => hsbst e.symm
  dsimp only [dmS, dmRegs3, dmgHT, dmgHThen, dmgIfI, dmgThen, dmgBlk, dmGzStmts, dmStmts, deflateMainAnn,
    deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append,
    List.nil_append]
  simp only [List.drop, List.take, List.headD, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtListGen_cons_mk]
  refine sh.vc_put_byte (by reg_lookup_tac) (by omega)
    (fun m1' hm1 _ => dmt_val_b0 (by reg_lookup_tac) (hsS.of_blocks_eq (hS _ _ rfl hm1)) (by deflate_schema_field_tac)
      rfl hvA hne1 hne) (fun ma sha => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk]
  have ea := dmt_bsh_sb sha hsbS hsbst hsbpb
  refine sha.vc_put_byte (by reg_lookup_tac) (by omega)
    (fun m1' hm1 _ => dmt_val_bk (by decide) (by reg_lookup_tac) (hsS.of_blocks_eq (hS _ _ ea hm1))
      (by deflate_schema_field_tac) rfl hvA hne1 hne) (fun mb shb => ?_)
  dsimp only; rw [vcStmtListGen_singleton_mk]
  have eb := dmt_bsh_sb shb hsbS hsbst hsbpb
  have hbo := dmg_bytesOut_of_bsh (k := 2) h hlib1 hinv1 hsbo hpo1 hpd1 hpbs hbv8 (Or.inl hsym1)
    (fun w hw => by simp at hw; omega) shb
  have htc2 : TypedCell prog.tags mb (.ptr sb soff) (.structTy "z_stream_s") := by
    rcases htc1 with ⟨b, o, blk, hp, hb, h1', h2', h3'⟩; cases hp; exact ⟨_, _, blk, rfl, eb.trans hb, h1', h2', h3'⟩
  exact dmg_crc_assign h userExt B hbo.1 htc2 hs0 hs1 (fun m7 m4 bv' hro hmut hrd => hK mb m7 m4 bv' hbo hro hmut hrd)

end Zlib.Proof.DeflateMainGz
