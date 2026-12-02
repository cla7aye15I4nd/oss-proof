import Zlib.Proof.Deflate.Main.Gz.XGen

/-!
# `deflate()` EXTRA — the loop tail proved (`Zlib.Proof.DeflateMainGzXFin`)

`zmemcpy(s->pending_buf + s->pending, s->gzhead->extra + s->gzindex, left); s->pending += left;
HCRC_UPDATE(beg); s->gzindex = 0;`
-/

namespace Zlib.Proof.DeflateMainGz

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

theorem dmg_xtail : dmgXTail = [dmgCpyCall "left",
    .expr (.assign .addEq ((CExpr.var "s").arrow "pending") (.var "left")), dmgHcrcU,
    .expr (.assign .eq ((CExpr.var "s").arrow "gzindex") (.lit 0))] := rfl

theorem dmg_block_eq_mb {blk blk' : Block} (hm : BlockMetaEq blk blk') (hb : ∀ i, blk'.bytes i = blk.bytes i) :
    blk' = blk := by
  cases blk; cases blk'
  obtain ⟨h1, h2, h3, h4, h5⟩ := hm
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  congr 1
  funext i; exact hb i

theorem dmg_le_of_mmr {m m2 : Mem} {os : OSState} {b : BlockId} {lo n : Nat}
    (hmr : MemMutRange m m2 b lo (lo + n)) (hblk : (m.blocks b).isSome = true) :
    LocalEffect m m2 os os (if n = 0 then [] else [(b, lo, lo + n)]) (fun _ => False) (fun _ => False)
      (fun _ => False) := by
  by_cases hz : n = 0
  · subst hz
    simp only [↓reduceIte]
    have hall : ∀ x, m2.blocks x = m.blocks x := by
      intro x
      by_cases hx : x = b
      · subst hx
        cases e : m.blocks x with
        | none => rw [e] at hblk; cases hblk
        | some blk =>
          obtain ⟨blk', hb', hmeta, hby⟩ := hmr.2.2 blk e
          rw [hb', dmg_block_eq_mb hmeta (fun i => hby i (by omega))]
      · exact hmr.2.1 x hx
    refine ⟨hmr.1, rfl, fun x _ _ _ _ => hall x, fun x blk _ ht _ => ?_, fun _ hf => hf.elim,
      fun x blk h1 h2 => by rw [hall x, h1] at h2; cases h2⟩
    rcases ht with ⟨r, hr, _⟩ | hf
    · cases hr
    · exact hf.elim
  · simp only [hz, ↓reduceIte]
    exact LocalEffect.of_memMutRange hmr hblk

theorem dmGzXFin_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : DMGzXFin h userExt B := by
  intro m mc m3 os sb soff flush st lf dw hc lv bg mA hq hpp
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
  rw [dmg_xtail]
  dsimp only [dmSX, dmRegs3]
  rw [vcStmtListGen_cons_mk]
  refine dmg_cpy_vc h userExt B hsaG (by vc_field_vals_tac) (by reg_lookup_tac) (by reg_lookup_tac)
    (by reg_lookup_tac) r3 hp hgi (by omega) hbS hbk hex hebk (by omega) (by omega) hreadA hpblk hprw (by omega) hebP
    (fun m2 pb2 hmut2 hpb2 hinit2 => ?_)
  have hlvlt : lv < 2 ^ IntKind.u64.bits := by show lv < 2 ^ 64; omega
  have hlv64 : (BitVec.ofNat IntKind.u64.bits lv).toNat = lv := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlvlt
  dsimp only
  rw [vcStmtListGen_cons_mk]
  obtain ⟨pb2', hpb2', hmeta2, _⟩ := hmut2.2.2 pblk hpblk
  rw [hpb2] at hpb2'; injection hpb2' with e; subst e
  refine dmg_bs_addEq_pending_copy (storedLen := BitVec.ofNat IntKind.u64.bits lv) sh (by reg_lookup_tac)
    (by reg_lookup_tac) rfl
    (by rw [hlv64]; omega)
    (by rw [hlv64]; exact dmg_le_of_mmr (os := os) hmut2 (by simp [hpblk]))
    ⟨pb2, hpb2, hmeta2.2.2.1.trans hprw, by rw [hmeta2.1]; exact hpsz,
      fun i h1 h2 => hinit2 i h1 (by rw [hlv64] at h2; exact h2)⟩
    (fun m' sh' => ?_)
  rw [hlv64] at sh'
  have hbo := dmg_bytesOut_of_bsh (k := lv) (W := ["pending"]) h hlibA hinvA Fsbo hoN.2.2.2.2.2 hp hps hbv8 (Or.inl hoN.2.2.2.2.1)
    (fun w hw => by simpa using hw) sh'
  have hoN' := dmg_ifoutN_bytes1 h 1 (by decide) (by decide) hc0 hoN hbo
  dsimp only
  rw [vcStmtListGen_cons_mk]
  refine dmg_hcrcU_stepX h userExt B 1 (by decide) (by decide) hc0 (lv := lv) (bg := bg) hoN'
    ⟨p + lv, hbo.2.2.1 p hp, by omega⟩ (fun m6 hoN6 _ _ => ?_)
  dsimp only [dmSX, dmRegs3]
  rw [vcStmtListGen_singleton_mk]
  refine dmg_gzidx_writeX h userExt B (lv := lv) (bg := bg) hoN6.1.2.2.1 (fun m9 hm9 hr9 => ?_)
  obtain ⟨hoN9, hg9⟩ := dmg_ifoutN_gzi1 h 1 (by decide) (by decide) hc0 hoN6 hm9 hr9
  exact ⟨m9, ⟨hoN9, fun _ => hg9⟩, rfl⟩

end Zlib.Proof.DeflateMainGz
