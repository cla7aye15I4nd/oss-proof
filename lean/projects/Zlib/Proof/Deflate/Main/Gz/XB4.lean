import Zlib.Proof.Deflate.Main.Gz.XB3

/-!
# `deflate()` EXTRA — one iteration of the copy loop (`Zlib.Proof.DeflateMainGzXB4`)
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

theorem dmGzXBody_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : DMGzXBody h userExt B := by
  intro m mc m3 os sb soff flush st lf dw hc lv bg mA hq hpp
  have hfp' := dmGzXFlushPure_of h m mc m3 os sb soff flush st lf dw hc
  have hc0 := hc
  obtain ⟨hpre, _, _, _, hmu, hlibc, _, _, hao, _, hmut0, _, hdw, hinv0, hinv3⟩ := hc
  subst hdw
  obtain ⟨hoN, ⟨hb, ho, ep, elen, g, hgz, hex, hepn, hel, hgi, hsum⟩, ⟨p, hp, hbgp⟩⟩ := hq
  obtain ⟨p', ps, hp', hps, hle⟩ := hpp
  have ep' : p' = p := Option.some.inj (hp'.symm.trans hp)
  subst p'
  have hmid := hoN.1
  obtain ⟨_, _, _, _, _, _, _, Fsbo, _, Fne⟩ := dmt_ctx hpre hao hmu hlibc hmut0 hinv0 hinv3 hmid
  have hinvA := hmid.2.2.1
  have hlibA : LibGlobalsOk prog gEnv m0 os0 mA os := hmid.1.1.2.1
  have hok_d := internalStateLayoutOK_of_init h
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  -- the header and the extra field
  obtain ⟨owned, hd, _, _, hown, hgzm, hready, _, _, _⟩ := id hoN.2.2.1
  rw [hgz] at hgzm; injection hgzm with e; subst e
  rcases hready with h0 | ⟨htc, hdj, _, _, _, _, ⟨ep2, elen2, hep2, hel2, hepr⟩, _, _⟩
  · cases h0
  have e2 : ep2 = ep := Option.some.inj (hep2.symm.trans hex)
  subst ep2
  have e3 : elen2 = elen := Option.some.inj ((hel2 hepn).symm.trans hel)
  subst elen2
  rcases hepr with h0 | ⟨hrd, hepd⟩
  · exact absurd h0 hepn
  have hbS : hb ≠ dw.stBid := fun e => hdj hb rfl (hown _ (e ▸ hstO))
  have hbk : ∃ blk, mA.blocks hb = some blk := by
    rcases htc with ⟨b, o, blk, hp0, hb', _⟩; cases hp0; exact ⟨blk, hb'⟩
  have hrd0 := hrd
  obtain ⟨eb, eo, eblk, rfl, hebk, hein, _⟩ := hrd
  obtain ⟨heo0, heosz⟩ := inBounds_iff.mp hein
  have hreadA := readable_advance (m' := mA) (lenN := g) hrd0 (by omega) rfl
  rw [show elen % 65536 - g = lv by omega] at hreadA
  have hebP : eb ≠ dw.pbufBid := fun e => hepd eb rfl (hown _ (e ▸ hpbO))
  -- the pending buffer
  rcases hinvA.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po1, pd1, _, _, _, _, _, _, _, _, pblk0,
      r1, r2, r3, r4, r5, _, _, _, _, _, _, _, _, _, k1, k2, k3, k4, k5, _⟩
  have epd : pd1 = p := Option.some.inj (r5.symm.trans hp)
  subst pd1
  have epb : pbs = ps := Option.some.inj (r2.symm.trans hps)
  subst epb
  obtain ⟨bv, hbvm, hbv8⟩ := dmg_bv8 h hmid.2.2.2.1 hinvA
  obtain ⟨biBuf, pblk, hne, hstAt, hpb_rv, hpend_rv, hbb_rv, hbv_rv, hpblk, hprw, hpsz, hple, hbv16, _⟩ :=
    Zlib.Proof.TreesCore.deflateCore_bitStream_setup h hinvA.1 hp hbvm r2
  have sh := Zlib.Proof.TreesCore.BitStreamHeap.init (os := os) hne hstAt hpb_rv hpend_rv hbb_rv hbv_rv
    ⟨pblk, hpblk, hprw, hpsz⟩ hple hbv16
  have hsa := dmg_structAt h hinvA
  have hsaG := hsa.withField (fld := "gzhead") (by deflate_schema_field_tac)
      (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) hgz)
  have rP := dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl hp
  have rS := dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl hps
  have hpsl : pbs < 2 ^ 64 := by omega
  have hppb : p ≤ pbs := by omega
  rw [dmg_xbody]
  dsimp only [dmSX, dmRegs3, dmgXDeclCopy]
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "pending_buf_size")
    (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rS
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "pending") (b := dw.stBid)
    (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rP
  vc_steps
  refine dmg_sub_u64 hpsl hppb rfl rfl (fun r hr => ?_)
  have hre : r = BitVec.ofNat 64 (pbs - p) := by
    apply BitVec.eq_of_toNat_eq; rw [hr]; simp; omega
  subst hre
  have hs8 : sizeofTy prog.tags (.typedef "ulg" (.int .u64)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u64
  have ha8 : alignofTy prog.tags (.typedef "ulg" (.int .u64)) = 8 := by
    rw [← alignofTy_unqual]; exact alignofTy_int _ .u64
  refine vcCast_of_pure (rv := .int .u64 (BitVec.ofNat 64 (pbs - p)))
    (by
      simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega) ?_
  simp only [hs8, ha8]
  refine ⟨by decide, by decide, by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, ?_⟩
  simp only [vcBindVal]
  intro _ hbv; subst hbv
  -- the copy
  have hcl : pbs - p < lv := by omega
  have hstP : dw.stBid ≠ dw.pbufBid := sh.hne
  have hbP : hb ≠ dw.pbufBid := fun e => hdj hb rfl (hown _ (e ▸ hpbO))
  have hreadC : Readable mA (.ptr eb (Int64.ofInt (eo.toInt + g))) (pbs - p) := by
    obtain ⟨b1, o1, blk1, hp1, hb1, hin1, hby1⟩ := hreadA
    obtain ⟨h0, hsz⟩ := inBounds_iff.mp hin1
    exact ⟨b1, o1, blk1, hp1, hb1, inBounds_iff.mpr ⟨h0, by omega⟩, fun i hi => hby1 i (by omega)⟩
  refine dmg_cpy_vc (lenVar := "copy") (n := pbs - p) h userExt B hsaG (by vc_field_vals_tac) (by reg_lookup_tac)
    (by reg_lookup_tac) (by reg_lookup_tac) r3 hp hgi (by omega) hbS hbk hex hebk (by omega) (by omega) hreadC hpblk
    hprw (by omega) hebP (fun m2 pb2 hmut2 hpb2 hinit2 => ?_)
  have hcvl : pbs - p < 2 ^ IntKind.u64.bits := by show pbs - p < 2 ^ 64; omega
  have hcv : (BitVec.ofNat IntKind.u64.bits (pbs - p)).toNat = pbs - p := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hcvl
  dsimp only
  rw [vcStmtListGen_cons_mk]
  obtain ⟨pb2', hpb2', hmeta2, _⟩ := hmut2.2.2 pblk hpblk
  rw [hpb2] at hpb2'; injection hpb2' with e; subst e
  have hS2 : m2.blocks dw.stBid = mA.blocks dw.stBid := hmut2.2.1 _ hstP
  refine dmg_bs_assign_pending_pbsz (storedLen := BitVec.ofNat IntKind.u64.bits (pbs - p)) sh (by reg_lookup_tac)
    hok_d (by
      rw [readField?_congr_block _ hS2, hcv, show p + (pbs - p) = pbs by omega]; exact rS) rfl
    (by rw [hcv]; omega)
    (by rw [hcv]; exact dmg_le_of_mmr (os := os) hmut2 (by simp [hpblk]))
    ⟨pb2, hpb2, hmeta2.2.2.1.trans hprw, by rw [hmeta2.1]; exact hpsz,
      fun i h1 h2 => hinit2 i h1 (by rw [hcv] at h2; exact h2)⟩
    (fun m' sh' => ?_)
  rw [hcv] at sh'
  have hbo := dmg_bytesOut_of_bsh (k := pbs - p) (W := ["pending"]) h hlibA hinvA Fsbo hoN.2.2.2.2.2 hp hps hbv8
    (Or.inl hoN.2.2.2.2.1) (fun w hw => by simpa using hw) sh'
  have hoN' := dmg_ifoutN_bytes1 h 1 (by decide) (by decide) hc0 hoN hbo
  have hpM : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending" = some pbs := by
    rw [hbo.2.2.1 p hp]; congr 1; omega
  have hbkS : ∀ b, (mA.blocks b).isSome = true → (m'.blocks b).isSome = true := by
    intro b hb'
    by_cases h1 : b = dw.stBid
    · subst h1; obtain ⟨x, hx, _⟩ := hbo.2.1.owned_heap _ hstO; simp [hx]
    by_cases h2 : b = dw.pbufBid
    · subst h2; obtain ⟨x, hx, _⟩ := hbo.2.1.owned_heap _ hpbO; simp [hx]
    rw [dmg_bo_blk hbo hb' h1 h2]; exact hb'
  have hH' : m'.blocks hb = mA.blocks hb := dmg_bo_blk hbo (by obtain ⟨_, hh⟩ := hbk; simp [hh]) hbS hbP
  dsimp only
  rw [vcStmtListGen_cons_mk]
  refine dmg_hcrcU_stepXC h userExt B 1 (by decide) (by decide) hc0 (c := pbs - p) (lv := lv) (bg := bg) hoN'
    ⟨pbs, hpM, by omega⟩ (fun m6 hoN6 hgi6 hblk6 => ?_)
  obtain ⟨_, hd', _, _, _, hgz', _, _, _, hsbH⟩ := id hoN.2.2.1
  rw [hgz] at hgz'; injection hgz' with e; subst e
  rcases hsbH with h0 | ⟨hdS, _⟩
  · cases h0
  have hbsb : hb ≠ sb := fun e => hdS.1 hb rfl (by rw [e]; rfl)
  have hsbst : sb ≠ dw.stBid := fun e => Fsbo (e ▸ hstO)
  obtain ⟨st0, hst0, _⟩ := hbo.2.1.owned_heap _ hstO
  have hS6 : m6.blocks dw.stBid = m'.blocks dw.stBid := hblk6 _ (Ne.symm hsbst) (by simp [hst0])
  have hH6 : m6.blocks hb = m'.blocks hb := hblk6 _ hbsb (by rw [hH']; obtain ⟨_, hh⟩ := hbk; simp [hh])
  have rT6 : ∀ fld, fld ≠ "pending" → readField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => (readField?_congr_block _ hS6).trans (hbo.2.2.2.1 fld hf)
  have hg6 : readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "gzindex" = some g := by
    unfold readNatField? at hgi ⊢; rw [rT6 _ (by decide)]; exact hgi
  have hp6 : readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "pending" = some pbs := by
    unfold readNatField? at hpM ⊢; rw [readField?_congr_block _ hS6]; exact hpM
  dsimp only
  rw [vcStmtListGen_cons_mk]
  refine dmg_gzidx_add (cv := BitVec.ofNat IntKind.u64.bits (pbs - p)) (dmg_structAt h hoN6.1.2.2.1) hok_d
    (by reg_lookup_tac) (by reg_lookup_tac) hg6 (by rw [hcv]; omega) (fun m7 hm7 hr7 => ?_)
  rw [hcv] at hr7
  obtain ⟨hoN7, hgi7⟩ := dmg_ifoutN_gziV1 h 1 (by decide) (by decide) hc0 hoN6 hm7 (by omega) hr7
  obtain ⟨st6, hst6, _⟩ := hoN6.1.2.2.1.owned_heap _ hstO
  have hT7 := dmg_gzi_rf h hm7 hst6 Fne
  have hH7 : m7.blocks hb = mA.blocks hb := (hm7.2.1 hb hbS).trans (hH6.trans hH')
  have rT7 : ∀ fld, fld ≠ "pending" → fld ≠ "gzindex" → readField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld h1 h2 => (hT7 fld h2).trans (rT6 fld h1)
  have hgz7 := (rT7 "gzhead" (by decide) (by decide)).trans hgz
  have hex7 : readField? prog.tags m7 (.ptr hb ho) "gz_header_s" "extra" = some (.ptr eb eo) :=
    (readField?_congr_block _ hH7).trans hex
  have hel7 : readNatField? prog.tags m7 (.ptr hb ho) "gz_header_s" "extra_len" = some elen :=
    (readNatField?_congr_block _ hH7).trans hel
  have hp7 : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "pending" = some pbs := by
    unfold readNatField? at hp6 ⊢; rw [hT7 _ (by decide)]; exact hp6
  have hps7 : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbs := by
    unfold readNatField? at hps ⊢; rw [rT7 _ (by decide) (by decide)]; exact hps
  have hXQ7 : DMGzXQ prog gEnv m0 os0 m3 os sb soff flush dw lf m7 bg (lv - (pbs - p)) :=
    ⟨hoN7, ⟨hb, ho, _, elen, g + (pbs - p), hgz7, hex7, hepn, hel7, hgi7, by omega⟩, ⟨pbs, hp7, by omega⟩⟩
  obtain ⟨hfpre, hinv7, hpost⟩ := hfp' bg (lv - (pbs - p)) m7 hXQ7 ⟨pbs, hp7, hps7⟩
  dsimp only
  rw [show ∀ a b c d : AnnStmt, [a, b, c, d] = [a, b] ++ [c, d] from fun _ _ _ _ => rfl]
  refine vcStmtListGen_append (J := fun s => ∃ mB, s = dmSXC (pbs - p) lv bg sb soff flush dw.stBid lf mB os ∧
        FrozenFlushPendingPost prog gEnv m0 os0 m7 os [.ptr sb soff] .void mB os ∧
        readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some 0)
      (fun _ => rfl) (fun _ => rfl)
      (dmg_flush_retXC h userExt B hfpre hinv7
        (fun mB hpo p hp' hp0 mC hmC hrdC => (hpost mB hpo).1 p hp' hp0 mC hmC hrdC)
        (fun mB hpo hp0 => ⟨mB, rfl, hpo, hp0⟩)) ?_
  rintro s' ⟨mB, rfl, hpo, hp0⟩
  obtain ⟨hQB, ⟨psB, hpsB, hpsB0⟩, hgiB⟩ := (hpost mB hpo).2 hp0
  dsimp only [dmSXC, dmRegs3]
  vc_steps
  simp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, Sem.assignOpToBin?]
  first | refine ⟨rfl, ?_⟩ | refine ⟨trivial, ?_⟩ | skip
  refine vcCast_of_pure (rv := .int .u64 (BitVec.ofNat 64 0))
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]) ?_
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, ?_⟩
  simp only [vcBindVal]
  intro _ hbv; subst hbv
  vc_steps
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine ⟨List.not_mem_nil, ?_⟩
  simp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, Sem.assignOpToBin?]
  first | refine ⟨rfl, ?_⟩ | refine ⟨trivial, ?_⟩ | skip
  refine ⟨Val.noConfusion, dmg_sub_u64 (a := lv) (b := pbs - p) (by omega) (by omega) rfl rfl (fun r hr => ?_)⟩
  have hre : r = BitVec.ofNat 64 (lv - (pbs - p)) := by
    apply BitVec.eq_of_toNat_eq; rw [hr]; simp; omega
  subst hre
  refine vcCast_of_pure (rv := .int .u64 (BitVec.ofNat 64 (lv - (pbs - p))))
    (by
      simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega) ?_
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, ?_⟩
  simp only [vcBindVal]
  intro _ hbv; subst hbv
  have e1 : lv % 2 ^ 64 = lv := Nat.mod_eq_of_lt (by omega)
  have e2 : (lv - (pbs - p)) % 2 ^ 64 = lv - (pbs - p) := Nat.mod_eq_of_lt (by omega)
  refine ⟨lv - (pbs - p), 0, mB, by simp [RegEnv.set, SymState.exitBlock], ?_, hQB⟩
  simp [dmgXMeas, RegEnv.set, SymState.exitBlock, hp0, hpsB, hp, hps, e1, e2]
  (try split) <;> (try split) <;> omega

end Zlib.Proof.DeflateMainGz
