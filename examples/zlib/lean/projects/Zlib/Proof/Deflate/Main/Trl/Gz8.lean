import Zlib.Proof.Deflate.Main.Trl.Fin

/-!
# `deflate()` gzip trailer — the eight `put_byte`s (`Zlib.Proof.DeflateMainTrlGz8`)
-/

namespace Zlib.Proof.DeflateMainTrl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

/-- `(Byte)((strm->fld >> k) & 0xff)` as the value of a `put_byte`. -/
def dmtByteExpr (fld : String) (k : Nat) : CExpr :=
  (CExpr.cast (CTy.typedef "Byte" (CTy.int IntKind.u8))
    (CExpr.binary BinOp.bitAnd
      (CExpr.binary BinOp.shr ((CExpr.var "strm").arrow fld) (CExpr.lit k)).paren
      (CExpr.lit 255 IntKind.i32 LitSuffix.none LitRadix.hex)).paren).paren.paren

def dmtByteExpr0 (fld : String) : CExpr :=
  (CExpr.cast (CTy.typedef "Byte" (CTy.int IntKind.u8))
    (CExpr.binary BinOp.bitAnd ((CExpr.var "strm").arrow fld)
      (CExpr.lit 255 IntKind.i32 LitSuffix.none LitRadix.hex)).paren).paren.paren

theorem dmt_val_b0 {prog : Prog} {contracts : ContractEnv} {gEnv : Env} {s : SymState} {sb pb stB : BlockId}
    {soff : Int64} {vals : FieldVals} {fld : String} {fd : FieldDesc} {v : BitVec 64}
    (hx : s.regs.lookup "strm" =
      some (.ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr))
    (hs : StructAt prog.tags s.mem sb soff zStreamSchema true vals)
    (hf : zStreamSchema.field? fld = some fd) (hty : fd.ty = .typedef "uLong" (.int .u64))
    (hv : vals fld = some (.int .u64 v)) (hne : stB ≠ sb) (hne2 : stB ≠ pb) :
    vcExprR prog zlibPointerConfig contracts gEnv s [] [(stB, Int64.ofInt 40, 8)] (dmtByteExpr0 fld)
      (fun rv _ s2 _ mh2 => s2 = s ∧ (∀ p ∈ mh2, p.1 ≠ pb) ∧
        ∃ (ik : IntKind) (bv : BitVec ik.bits), rv = .int ik bv) := by
  cases s
  dsimp only [dmtByteExpr0]
  vc_steps
  refine sh1_vcExprR_arrow (fd := fd) hs hx (by decide) (by decide) rfl rfl hf (by rw [hty]; decide)
    (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact Or.inl hne) hv ?_
  rw [vcExprR_lit_mk]
  simp only [Sem.ofIntCast]
  refine dm_u64_and_i (by rw [hty]; rfl) (fun r => ?_)
  simp only [vcCast, vcPureCast?, valIntNum, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.ofIntCast,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hne2, _, _, rfl⟩

theorem dmt_u64_shr {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec IntKind.u64.bits} {k : Nat}
    {t1 : CTy} (ht : t1.intKind? = some .u64) (hk64 : k = 8 ∨ k = 16 ∨ k = 24)
    {K : Val → CTy → Prop} (hk : ∀ r : BitVec IntKind.u64.bits, K (.int .u64 r) (.int .u64)) :
    vcBinary cfg tags m .shr (.int .u64 a) t1 (.int .i32 (BitVec.ofInt IntKind.i32.bits k)) (.int .i32) K := by
  unfold vcBinary vcIntBinOp
  rw [ht]
  refine ⟨?_, hk _⟩
  rcases hk64 with rfl | rfl | rfl <;> simp [valIntNum, IntKind.signed, IntKind.bits, IntKind.promote, IntKind.rank]

theorem dmt_val_bk {prog : Prog} {contracts : ContractEnv} {gEnv : Env} {s : SymState} {sb pb stB : BlockId}
    {soff : Int64} {vals : FieldVals} {fld : String} {fd : FieldDesc} {v : BitVec 64} {k : Nat} (hk64 : k = 8 ∨ k = 16 ∨ k = 24)
    (hx : s.regs.lookup "strm" =
      some (.ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr))
    (hs : StructAt prog.tags s.mem sb soff zStreamSchema true vals)
    (hf : zStreamSchema.field? fld = some fd) (hty : fd.ty = .typedef "uLong" (.int .u64))
    (hv : vals fld = some (.int .u64 v)) (hne : stB ≠ sb) (hne2 : stB ≠ pb) :
    vcExprR prog zlibPointerConfig contracts gEnv s [] [(stB, Int64.ofInt 40, 8)] (dmtByteExpr fld k)
      (fun rv _ s2 _ mh2 => s2 = s ∧ (∀ p ∈ mh2, p.1 ≠ pb) ∧
        ∃ (ik : IntKind) (bv : BitVec ik.bits), rv = .int ik bv) := by
  cases s
  dsimp only [dmtByteExpr]
  vc_steps
  refine sh1_vcExprR_arrow (fd := fd) hs hx (by decide) (by decide) rfl rfl hf (by rw [hty]; decide)
    (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact Or.inl hne) hv ?_
  rw [vcExprR_lit_mk]
  simp only [Sem.ofIntCast]
  refine dmt_u64_shr (by rw [hty]; rfl) hk64 (fun r => ?_)
  vc_steps
  exact ⟨fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hne2, _, _, rfl⟩

theorem dmt_bsh_sb {tags : TypeEnv} {mm mk : Mem} {os : OSState} {st pb sb : BlockId} {pbsz p0 p : Nat}
    {bb : Zlib.Proof.TreesCore.BV16} {bv : Nat} {W : List String}
    (sh : Zlib.Proof.TreesCore.BitStreamHeap tags mm os mk os st pb pbsz p0 p bb bv W)
    (hs : (mm.blocks sb).isSome = true) (h1 : sb ≠ st) (h2 : sb ≠ pb) : mk.blocks sb = mm.blocks sb :=
  sh.eff_blocks_both.2.2.1 sb hs (touchesBlock_nil _) (by rintro (h | h) <;> contradiction) id

theorem dmtTrlGz8_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : DMTrlGz8 h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm hd
    hf4 hw2
  subst hdw
  have hok_s := zStreamLayoutOK_of_init h
  have hmid := hd.1.1
  obtain ⟨_, _, Ftc, ⟨sblk, hsblk, _⟩, _, ⟨ti, hti⟩, _, Fsbo, _, _⟩ := dmt_ctxL hpre hao hmu hlibc hmut hinv hinv3 hmid
  have hinvm := hmid.2.2.1
  have hxm := hmid.2.2.2.1
  have hlibm : LibGlobalsOk prog gEnv m0 os0 mm os := hmid.1.1.2.1
  have hpdm : readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "pending" = some 0 :=
    hd.1.2.2.2.2.2.2.1 hf4
  obtain ⟨bv, hbvm, hbv8⟩ := Zlib.Proof.DeflateMainGz.dmg_bv8 h hxm hinvm
  obtain ⟨lb, pbs, pOut, pd, _, _, _, _, _, _, _, _, _, r1, r2, _, r4', r5, _, _, _, _, _, _, _, _, _, k1, _, k3, _,
    _, _, _, _, k9, _⟩ := hinvm.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have epd : pd = 0 := by rw [hpdm] at r5; exact (Option.some.inj r5).symm
  have epo : pOut = 0 := k9 epd
  subst epd epo
  obtain ⟨biBuf, pblk, hne, hstAt, hpb_rv, hpend_rv, hbb_rv, hbv_rv, hpblk, hprw, hpsz, hple, hbv16, _⟩ :=
    Zlib.Proof.TreesCore.deflateCore_bitStream_setup h hinvm.1 hpdm hbvm r2
  have sh := Zlib.Proof.TreesCore.BitStreamHeap.init (os := os) hne hstAt hpb_rv hpend_rv hbb_rv hbv_rv
    ⟨pblk, hpblk, hprw, hpsz⟩ hple hbv16
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbst : sb ≠ dw.stBid := fun e => Fsbo (e ▸ hstO)
  have hsbpb : sb ≠ dw.pbufBid := fun e => Fsbo (e ▸ hpbO)
  have hsbS : (mm.blocks sb).isSome = true := by simp [hsblk]
  -- the stream struct with `adler` and `total_in`
  obtain ⟨ad, had⟩ := hinvm.1.2.2.2.2.2.2.1
  have rAD := dm_rf_u64 hok_s rfl (by deflate_schema_field_tac) rfl had
  have rTI := dm_rf_u64 hok_s rfl (by deflate_schema_field_tac) rfl hti
  have hsS := ((Zlib.Proof.typedCell_to_structAt_zStream h Ftc).withField (fld := "adler")
    (by deflate_schema_field_tac) (readVal_of_readField?_schema hok_s rfl (by deflate_schema_field_tac) rAD)).withField
    (fld := "total_in") (by deflate_schema_field_tac)
    (readVal_of_readField?_schema hok_s rfl (by deflate_schema_field_tac) rTI)
  have hvA : ((FieldVals.empty.set "adler" (.int .u64 (BitVec.ofNat 64 ad))).set "total_in"
      (.int .u64 (BitVec.ofNat 64 ti))) "adler" = some (.int .u64 (BitVec.ofNat 64 ad)) := by vc_field_vals_tac
  have hvT : ((FieldVals.empty.set "adler" (.int .u64 (BitVec.ofNat 64 ad))).set "total_in"
      (.int .u64 (BitVec.ofNat 64 ti))) "total_in" = some (.int .u64 (BitVec.ofNat 64 ti)) := by vc_field_vals_tac
  have hS : ∀ mk m1', mk.blocks sb = mm.blocks sb → MemMutRange mk m1' dw.stBid 40 48 →
      m1'.blocks sb = mm.blocks sb := fun mk m1' h1 h2 => (h2.2.1 sb hsbst).trans h1
  have hne1 : dw.stBid ≠ sb := fun e => hsbst e.symm
  dsimp only [dmS, dmRegs3, dmtThenW, dmtIfW, dmTrlStmts, dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.take, List.headD, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine sh.vc_put_byte (by reg_lookup_tac) (by omega)
    (fun m1' hm1 _ => dmt_val_b0 (by reg_lookup_tac) (hsS.of_blocks_eq (hS _ _ rfl hm1)) (by deflate_schema_field_tac)
      rfl hvA hne1 hne) (fun ma sha => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk]
  have ea := dmt_bsh_sb sha hsbS hsbst hsbpb
  refine sha.vc_put_byte (by reg_lookup_tac) (by omega)
    (fun m1' hm1 _ => dmt_val_bk (by decide) (by reg_lookup_tac) (hsS.of_blocks_eq (hS _ _ ea hm1))
      (by deflate_schema_field_tac) rfl hvA hne1 hne) (fun mb shb => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk]
  have eb := dmt_bsh_sb shb hsbS hsbst hsbpb
  refine shb.vc_put_byte (by reg_lookup_tac) (by omega)
    (fun m1' hm1 _ => dmt_val_bk (by decide) (by reg_lookup_tac) (hsS.of_blocks_eq (hS _ _ eb hm1))
      (by deflate_schema_field_tac) rfl hvA hne1 hne) (fun mc' shc => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk]
  have ec := dmt_bsh_sb shc hsbS hsbst hsbpb
  refine shc.vc_put_byte (by reg_lookup_tac) (by omega)
    (fun m1' hm1 _ => dmt_val_bk (by decide) (by reg_lookup_tac) (hsS.of_blocks_eq (hS _ _ ec hm1))
      (by deflate_schema_field_tac) rfl hvA hne1 hne) (fun md shd => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk]
  have ed := dmt_bsh_sb shd hsbS hsbst hsbpb
  refine shd.vc_put_byte (by reg_lookup_tac) (by omega)
    (fun m1' hm1 _ => dmt_val_b0 (by reg_lookup_tac) (hsS.of_blocks_eq (hS _ _ ed hm1)) (by deflate_schema_field_tac)
      rfl hvT hne1 hne) (fun me she => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk]
  have ee := dmt_bsh_sb she hsbS hsbst hsbpb
  refine she.vc_put_byte (by reg_lookup_tac) (by omega)
    (fun m1' hm1 _ => dmt_val_bk (by decide) (by reg_lookup_tac) (hsS.of_blocks_eq (hS _ _ ee hm1))
      (by deflate_schema_field_tac) rfl hvT hne1 hne) (fun mf shf => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk]
  have ef := dmt_bsh_sb shf hsbS hsbst hsbpb
  refine shf.vc_put_byte (by reg_lookup_tac) (by omega)
    (fun m1' hm1 _ => dmt_val_bk (by decide) (by reg_lookup_tac) (hsS.of_blocks_eq (hS _ _ ef hm1))
      (by deflate_schema_field_tac) rfl hvT hne1 hne) (fun mg shg => ?_)
  dsimp only; rw [vcStmtListGen_singleton_mk]
  have eg := dmt_bsh_sb shg hsbS hsbst hsbpb
  refine shg.vc_put_byte (by reg_lookup_tac) (by omega)
    (fun m1' hm1 _ => dmt_val_bk (by decide) (by reg_lookup_tac) (hsS.of_blocks_eq (hS _ _ eg hm1))
      (by deflate_schema_field_tac) rfl hvT hne1 hne) (fun mh shh => ?_)
  have hbo := Zlib.Proof.DeflateMainGz.dmg_bytesOut_of_bsh (k := 8) h hlibm hinvm Fsbo (by simpa using r4') hpdm r2
    hbv8 (Or.inr ⟨lb, r1, by omega⟩) (fun w hw => by simp at hw; omega) shh
  refine ⟨mh, Or.inr ⟨rfl, hbo.1, hbo.2.1, hbo.2.2.1 0 hpdm, hbo.2.2.2.1, hbo.2.2.2.2⟩, ?_⟩
  simp [SymState.exitBlock, dmS, dmRegs3]

end Zlib.Proof.DeflateMainTrl
