import Zlib.Proof.Deflate.Main.Gz.LoopJ

/-!
# `deflate()` NAME / COMMENT — `val = s->gzhead->fld[s->gzindex++];` (`Zlib.Proof.DeflateMainGzLoopK`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

theorem dmg_add1_u64 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : Nat} (ha : a + 1 < 2 ^ 64)
    {t1 : CTy} (ht1 : t1.intKind? = some .u64) {K : Val → CTy → Prop}
    (hk : ∀ r : BitVec IntKind.u64.bits, r.toNat = a + 1 → K (.int .u64 r) (.int .u64)) :
    vcBinary cfg tags m .add (.int .u64 (BitVec.ofNat 64 a)) t1 (.int .i32 (BitVec.ofInt IntKind.i32.bits 1))
      (.int .i32) K := by
  unfold vcBinary vcIntBinOp
  rw [ht1]
  simp only [CTy.intKind?]
  refine ⟨fun h => absurd h (by decide), hk _ ?_⟩
  change (BitVec.ofInt 64 ((BitVec.ofNat 64 a).toNat : Int) + BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat = a + 1
  rw [BitVec.toNat_add]
  have h1 : (BitVec.ofInt 32 1).toInt = 1 := by decide
  rw [h1]
  simp [BitVec.toNat_ofInt, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)] <;> omega

theorem dmg_rd_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {vv : Val} {bg : Nat} {mB : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {lf : Int} {dw : DeflateWitness}
    {hb : BlockId} {ho : Int64} {fb : BlockId} {fo : Int64} {fld : String} {foff : Nat} {len g : Nat}
    (hF : fieldLayout? prog.tags (.structTy "gz_header_s") fld =
      some (foff, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))))
    (hinv : DeflateStateInv prog.tags gEnv mB (.ptr sb soff) dw)
    (hgz : readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "gzhead" = some (.ptr hb ho))
    (hbS : hb ≠ dw.stBid) (hbk : ∃ blk, mB.blocks hb = some blk)
    (hfp : readField? prog.tags mB (.ptr hb ho) "gz_header_s" fld = some (.ptr fb fo)) (hfbS : fb ≠ dw.stBid)
    (hlen : mB.strlenAt fb fo = some len)
    (hg : readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "gzindex" = some g) (hgl : g ≤ len)
    (hK : ∀ m' (x : BitVec 32), MemMutRange mB m' dw.stBid 64 72 →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "gzindex" =
        some (.int .u64 (BitVec.ofNat 64 (g + 1))) →
      (x = 0 ↔ g = len) →
      K.normal (dmSV (.int .i32 x) bg sb soff flush dw.stBid lf m' os)) :
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      (dmSV vv bg sb soff flush dw.stBid lf mB os) (dmgRdC fld) := by
  have hok_d := internalStateLayoutOK_of_init h
  have hsa := dmg_structAt h hinv
  have hsaG := hsa.withField (fld := "gzhead") (by deflate_schema_field_tac)
      (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) hgz)
  have M0 : ∀ p ∈ ([] : List (BlockId × Int64 × Nat)), p = (dw.stBid, Int64.ofInt 40, 8) := fun _ hp => by cases hp
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨st0, hst0, _⟩ := hinv.owned_heap _ hstO
  have rG := dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl hg
  obtain ⟨blkF, hbF, hF0, hFlt, _⟩ := strlenAt_spec hlen
  have hglt : g < 2 ^ 63 := by have := blkF.sizeLt; rw [ptrDiffLimit_val] at this; omega
  unfold dmgRdC
  dsimp only [dmSV, dmRegs3]
  vc_steps
  refine dmg_hfld M0 hsaG (by reg_lookup_tac) (by vc_field_vals_tac) hbS hbk hF (Or.inr ⟨_, rfl⟩) hfp ?_
  vc_steps
  rw [hok_d.fieldLayout?_some (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) rfl
    (fd := ⟨"gzindex", 64, .typedef "ulg" (.int .u64), 8, 8⟩) (by deflate_schema_field_tac)]
  dsimp only
  refine ⟨⟨_, hst0⟩, ?_⟩
  have hrv : Sem.readVal prog.tags mB dw.stBid (Int64.ofInt ((0 : Int64).toInt + ((64 : Nat) : Int)))
      (.typedef "ulg" (.int .u64)) = some (.int .u64 (BitVec.ofNat 64 g)) := by
    have := rG; unfold readField? at this
    rw [hok_d.fieldLayout?_some (sty := CTy.structTy "internal_state") rfl
      (fd := ⟨"gzindex", 64, .typedef "ulg" (.int .u64), 8, 8⟩) (by deflate_schema_field_tac)] at this
    simpa [bind, Option.bind] using this
  rw [hrv]
  dsimp only
  refine dmg_add1_u64 (by omega) rfl (fun r hr => ?_)
  have hre : r = BitVec.ofNat 64 (g + 1) := by
    apply BitVec.eq_of_toNat_eq; rw [hr]; simp; omega
  subst hre
  obtain ⟨m', hw, hsa', hmut⟩ := hsa.writeField_some (fld := "gzindex")
    (fd := ⟨"gzindex", 64, .typedef "ulg" (.int .u64), 8, 8⟩) (v := .int .u64 (BitVec.ofNat 64 (g + 1)))
    (by deflate_schema_field_tac) rfl (by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩)
  rw [hw]
  dsimp only
  have hgn : (BitVec.ofNat 64 g).toNat = g := by simp; omega
  simp only [Bool.false_eq_true, ↓reduceIte, hgn]
  have hbF' : m'.blocks fb = some blkF := (hmut.2.1 fb hfbS).trans hbF
  rw [Zlib.Proof.DeflateApi.evalPtrAdd_u8' (t := fo.toInt + g) (Zlib.Proof.DeflateApi.sizeofTy_bytef _) hbF'
    (by simp; omega) (by omega) (by omega)]
  dsimp only
  have hlen' : m'.strlenAt fb fo = some len := strlenAt_congr_block (hmut.2.1 fb hfbS) hlen
  obtain ⟨_, u, _, _, _, hrd, hiff, _⟩ :=
    Zlib.Proof.DeflateApi.strlenAt_step_bytef (tags := prog.tags) (dmg_strlen_adv hlen' g hgl)
  unfold vcReadHeapPlace
  simp only [CTy.unqual]
  refine ⟨by simp [isNonAggRvalTy, CTy.unqual], ⟨blkF, hbF'⟩, fun p hp => ?_, ?_⟩
  · simp only [List.mem_singleton] at hp; subst hp; exact Or.inl (Ne.symm hfbS)
  rw [hrd]
  dsimp only
  vc_steps
  have hu256 : u.toNat < 256 := u.toNat_lt
  refine vcCast_of_pure (rv := .int .i32 (BitVec.ofNat 32 u.toNat))
    (by
      simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
      first | rfl | (apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega)) ?_
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, ?_⟩
  simp only [vcBindVal]
  intro _ hbv; subst hbv
  have hm' : MemMutRange mB m' dw.stBid 64 72 := by simpa using hmut
  have hrd' : readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "gzindex" =
      some (.int .u64 (BitVec.ofNat 64 (g + 1))) :=
    structAt_readField?_eq hsa' rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
  refine hK m' _ hm' hrd' ?_
  constructor
  · intro hx
    have : u.toNat = 0 := by
      have := congrArg BitVec.toNat hx; simp at this; omega
    have hu0 : u = 0 := by
      apply UInt8.toNat_inj.mp; simpa using this
    have := hiff.mpr hu0; omega
  · intro hgl'
    have hu0 := hiff.mp (by omega)
    subst hu0; rfl

theorem dmg_put_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {x : BitVec 32} {bg : Nat} {m2 : Mem}
    {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {lf : Int} {dw : DeflateWitness}
    {pend bv ps : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m2 os)
    (hinv2 : DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw) (hsbo : sb ∉ dw.ownedList)
    (hpo2 : readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0))
    (hpd2 : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "pending" = some pend)
    (hps : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some ps)
    (hpl : pend < ps)
    (hsym2 : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)
    (hbv2 : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv) (hbv8 : bv < 8)
    (hK : ∀ m4, DMGzBytesOut prog gEnv m0 os0 m2 m4 os sb soff dw 1 →
      K.normal (dmSV (.int .i32 x) bg sb soff flush dw.stBid lf m4 os)) :
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      (dmSV (.int .i32 x) bg sb soff flush dw.stBid lf m2 os) dmgPutV := by
  obtain ⟨lb, pbs, _, _, _, _, _, _, _, _, _, _, _, r1, r2, _, _, _, _, _, _, _, _, _, _, _, _, k1, _, k3, _,
    _, _, _, _, _, _⟩ := hinv2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have eps : pbs = ps := Option.some.inj (r2.symm.trans hps)
  subst eps
  obtain ⟨biBuf, pblk, hne, hstAt, hpb_rv, hpend_rv, hbb_rv, hbv_rv, hpblk, hprw, hpsz, hple, hbv16, _⟩ :=
    Zlib.Proof.TreesCore.deflateCore_bitStream_setup h hinv2.1 hpd2 hbv2 r2
  have sh := Zlib.Proof.TreesCore.BitStreamHeap.init (os := os) hne hstAt hpb_rv hpend_rv hbb_rv hbv_rv
    ⟨pblk, hpblk, hprw, hpsz⟩ hple hbv16
  have hne2 : dw.stBid ≠ dw.pbufBid := hne
  dsimp only [dmSV, dmRegs3, dmgPutV]
  refine sh.vc_put_byte (by reg_lookup_tac) hpl (fun m1' hm1 hs1 => ?_) (fun mg shg => ?_)
  · vc_steps
    first
      | exact ⟨fun hc => Val.noConfusion hc, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hne2,
          _, _, rfl⟩
      | exact ⟨fun hc => Val.noConfusion hc, _, _, rfl⟩
      | exact ⟨fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hne2, _, _, rfl⟩
  exact hK mg (dmg_bytesOut_of_bsh (k := 1) h hlib hinv2 hsbo hpo2 hpd2 r2 hbv8 (Or.inl hsym2)
    (fun w hw => by simp at hw ⊢; try exact hw) shg)

end Zlib.Proof.DeflateMainGz
