import Zlib.Proof.Deflate.Main.Gz.Top3
import Zlib.Proof.Deflate.Main.Trl.Local2

/-!
# `deflate()` EXTRA / NAME / COMMENT blocks — corrected block interface (`Zlib.Proof.DeflateMainGzBlk2`)

Finding Z8: `DMGzStStep 1` and `DMGzStStep 2` are not provable from `DMGzIfOut`: after `status = NAME_STATE`
(resp. `COMMENT_STATE`) the header clause of `dmHdr` bounds `gzindex` by the name (resp. comment) length, and
`DMGzIfOut` does not record that the preceding `if` leaves `gzindex = 0` (zlib resets it at the end of each
of the three `if` bodies and the GZIP_STATE header branch sets it to 0). `DMGzIfOutG` adds `gzindex = 0` for
EXTRA and NAME (`i < 3`);
`DMGzIfVCG` / `DMGzStStepG` / `dmGzBodyI_ofG` are the corrected versions. `dmGzStStepG_of` proves the status
step for all three blocks.
-/

namespace Zlib.Proof.DeflateMainGz

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

/-- `dmHdr` without the `gzindex` bound (Z11: after the COMMENT loop `gzindex = clen + 1`). -/
def dmgHdrNB (prog : Prog) (mm : Mem) (sb : BlockId) (soff : Int64) (dw : DeflateWitness) : Prop :=
  ∃ owned hd nextOut availOut,
    (∀ b ∈ dw.ownedList, owned b) ∧
    readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd ∧
    Zlib.Spec.DeflateHeaderReady prog.tags owned mm hd ∧
    readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nextOut ∧
    readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some availOut ∧
    (hd = .null ∨
      (Zlib.Spec.HeaderDisjoint prog.tags mm hd (.ptr sb soff) ∧
       (availOut = 0 ∨ Zlib.Spec.HeaderDisjoint prog.tags mm hd nextOut)))

theorem dmg_hdrNB_of {prog : Prog} {mm : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {status : Int} (h : dmHdr prog mm sb soff dw)
    (hs : readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some status)
    (hb : status ≠ 113) (hf : status ≠ 666) : dmgHdrNB prog mm sb soff dw := by
  obtain ⟨o, hd, n, a, h1, h2, h4, h5, hphase⟩ := h
  obtain ⟨h3, h6⟩ := hphase status hs hb hf
  exact ⟨o, hd, n, a, h1, h2, h3, h4, h5, h6.imp id (fun x => ⟨x.1, x.2.1⟩)⟩

theorem dmg_hdr_trNB {prog : Prog} {mA mB : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hA : dmgHdrNB prog mA sb soff dw)
    (hgz : readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "gzhead" =
      readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "gzhead")
    (hno : readField? prog.tags mB (.ptr sb soff) "z_stream_s" "next_out" =
      readField? prog.tags mA (.ptr sb soff) "z_stream_s" "next_out")
    (hao : readNatField? prog.tags mB (.ptr sb soff) "z_stream_s" "avail_out" =
      readNatField? prog.tags mA (.ptr sb soff) "z_stream_s" "avail_out")
    (hblk : ∀ (owned : BlockSet) b, (∀ x ∈ dw.ownedList, owned x) → ¬ owned b → b ≠ sb →
      (mA.blocks b).isSome = true → mB.blocks b = mA.blocks b)
    (hbound : ∀ hb ho, readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "gzhead" = some (.ptr hb ho) →
      ∀ status gzidx,
        readIntField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "status" = some status →
        readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "gzindex" = some gzidx →
        (status = 69 → ∀ elen, readNatField? prog.tags mA (.ptr hb ho) "gz_header_s" "extra_len" = some elen →
          gzidx ≤ elen % 65536) ∧
        (status = 73 → ∀ np nb noff nlen,
          readField? prog.tags mA (.ptr hb ho) "gz_header_s" "name" = some np →
          np = .ptr nb noff → mA.strlenAt nb noff = some nlen → gzidx ≤ nlen) ∧
        (status = 91 → ∀ cp cb coff clen,
          readField? prog.tags mA (.ptr hb ho) "gz_header_s" "comment" = some cp →
          cp = .ptr cb coff → mA.strlenAt cb coff = some clen → gzidx ≤ clen)) :
    dmHdr prog mB sb soff dw := by
  obtain ⟨owned, hd, nO, aO, hown, hgzA, hready, hnoA, haoA, hcase⟩ := hA
  rcases hready with rfl | ⟨htc, hdj, ⟨tv, htv⟩, ⟨tmv, htm⟩, ⟨osv, hosv⟩, ⟨hcv, hhc⟩, ⟨ep, elen, hep, hel, hepr⟩,
    ⟨np, hnp, hnpc, hnpd⟩, ⟨cp, hcp, hcpc, hcpd⟩⟩
  · exact ⟨owned, .null, nO, aO, hown, hgz.trans hgzA, hno.trans hnoA, hao.trans haoA,
      fun _ _ _ _ => ⟨Or.inl rfl, Or.inl rfl⟩⟩
  rcases hcase with h0 | ⟨hdS, hdO⟩
  · subst h0; rcases htc with ⟨_, _, _, hp, _⟩; cases hp
  obtain ⟨hb, ho, rfl⟩ : ∃ hb ho, hd = .ptr hb ho := by
    rcases htc with ⟨b, o, _, hp, _⟩; exact ⟨b, o, hp⟩
  have hbS : hb ≠ sb := fun e => hdS.1 hb rfl (by rw [e]; rfl)
  have hbO : ¬ owned hb := hdj hb rfl
  have hHB : mB.blocks hb = mA.blocks hb := hblk owned hb hown hbO hbS (by
    rcases htc with ⟨b, o, blk, hp, hb', _⟩; cases hp; simp [hb'])
  have rF : ∀ fld, readField? prog.tags mB (.ptr hb ho) "gz_header_s" fld =
      readField? prog.tags mA (.ptr hb ho) "gz_header_s" fld := fun _ => readField?_congr_block _ hHB
  have rN : ∀ fld, readNatField? prog.tags mB (.ptr hb ho) "gz_header_s" fld =
      readNatField? prog.tags mA (.ptr hb ho) "gz_header_s" fld := fun _ => readNatField?_congr_block _ hHB
  have hcs : ∀ p, (p = .null ∨ CString mA p) → DisjointFrom p owned →
      PtrDisjoint p (.ptr sb soff) → (p = .null ∨ CString mB p) := by
    intro p hpc hpd hps
    rcases hpc with h0 | ⟨b, o, len, rfl, hl⟩
    · exact Or.inl h0
    · refine Or.inr ⟨b, o, len, rfl, strlenAt_congr_block (hblk owned b hown (hpd b rfl) ?_ (dmg_strlen_some hl)) hl⟩
      exact fun e => hps b rfl (by rw [e]; rfl)
  refine ⟨owned, .ptr hb ho, nO, aO, hown, hgz.trans hgzA, hno.trans hnoA, hao.trans haoA, ?_⟩
  intro _ _ _ _
  refine ⟨Or.inr ⟨?_, hdj, ⟨tv, (rF _).trans htv⟩,
    ⟨tmv, (rF _).trans htm⟩, ⟨osv, (rF _).trans hosv⟩, ⟨hcv, (rF _).trans hhc⟩,
    ⟨ep, elen, (rF _).trans hep, fun hne => (rN _).trans (hel hne), ?_⟩, ⟨np, (rF _).trans hnp,
      hcs np hnpc hnpd (hdS.2.2.1 np hnp), hnpd⟩,
    ⟨cp, (rF _).trans hcp, hcs cp hcpc hcpd (hdS.2.2.2 cp hcp), hcpd⟩⟩,
    Or.inr ⟨?_, ?_, fun status gzidx h1 h2 => ?_⟩⟩
  · rcases htc with ⟨b, o, blk, hp, hb', h1', h2', h3'⟩; cases hp; exact ⟨_, _, blk, rfl, hHB.trans hb', h1', h2', h3'⟩
  · rcases hepr with h0 | ⟨hr, hd'⟩
    · exact Or.inl h0
    · refine Or.inr ⟨?_, hd'⟩
      rcases hr with ⟨b, o, blk, hp, hb', hin, hby⟩
      subst hp
      exact ⟨b, o, blk, rfl, (hblk owned b hown (hd' b rfl) (fun e => hdS.2.1 _ hep b rfl (by rw [e]; rfl))
        (by simp [hb'])).trans hb', hin, hby⟩
  · exact ⟨fun b hb' => hdS.1 b hb', fun ep' h => hdS.2.1 ep' ((rF _).symm.trans h),
      fun np' h => hdS.2.2.1 np' ((rF _).symm.trans h), fun cp' h => hdS.2.2.2 cp' ((rF _).symm.trans h)⟩
  · rcases hdO with h0 | ⟨d1, d2, d3, d4⟩
    · exact Or.inl h0
    · exact Or.inr ⟨d1, fun ep' h => d2 ep' ((rF _).symm.trans h), fun np' h => d3 np' ((rF _).symm.trans h),
        fun cp' h => d4 cp' ((rF _).symm.trans h)⟩
  · obtain ⟨b1, b2, b3⟩ := hbound hb ho hgzA status gzidx h1 h2
    refine ⟨fun hs elen' he => b1 hs elen' ((rN _).symm.trans he), fun hs np' nb noff nlen hn hnp' hl => ?_,
      fun hs cp' cb coff clen hc hcp' hl => ?_⟩
    · have hn' := (rF _).symm.trans hn
      rw [hnp] at hn'; injection hn' with e; subst e; subst hnp'
      rcases hnpc with h0 | ⟨b, o, len, hpe, hl0⟩
      · cases h0
      injection hpe with e1 e2; subst e1 e2
      have := strlenAt_congr_block (hblk owned nb hown (hnpd nb rfl) (fun e => hdS.2.2.1 _ hnp nb rfl (by rw [e]; rfl))
        (dmg_strlen_some hl0)) hl0
      rw [this] at hl; injection hl with e; subst e
      exact b2 hs _ _ _ _ hnp rfl hl0
    · have hc' := (rF _).symm.trans hc
      rw [hcp] at hc'; injection hc' with e; subst e; subst hcp'
      rcases hcpc with h0 | ⟨b, o, len, hpe, hl0⟩
      · cases h0
      injection hpe with e1 e2; subst e1 e2
      have := strlenAt_congr_block (hblk owned cb hown (hcpd cb rfl) (fun e => hdS.2.2.2 _ hcp cb rfl (by rw [e]; rfl))
        (dmg_strlen_some hl0)) hl0
      rw [this] at hl; injection hl with e; subst e
      exact b3 hs _ _ _ _ hcp rfl hl0

/-- `DMGzIfOut` with the header clause in the bound-free form. -/
def DMGzIfOutN (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 mm' : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) (lf : Int) (i : Nat) : Prop :=
  DMMid prog gEnv m0 os0 m3 mm' os sb soff flush dw lf ∧
  readIntField? prog.tags mm' (.ptr dw.stBid 0) "internal_state" "status" = some (dmgK i) ∧
  dmgHdrNB prog mm' sb soff dw ∧ dmgLex prog m3 mm' sb soff flush dw ∧
  readNatField? prog.tags mm' (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 ∧
  readField? prog.tags mm' (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0)

def DMGzIfOutG (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 mm' : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) (lf : Int) (i : Nat) : Prop :=
  DMGzIfOutN prog gEnv m0 os0 m3 mm' os sb soff flush dw lf i ∧
  (i < 3 → readNatField? prog.tags mm' (.ptr dw.stBid 0) "internal_state" "gzindex" = some 0)

/-- Named hypothesis: the VC of the leading `if` of block `i` (`1 ≤ i ≤ 3`), ending with `gzindex = 0`. -/
def DMGzIfVCG {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf → dmgNotIn prog mm dw (dmgL.take i) →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some (dmgK i) →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { dmBlkK { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
          normal := dmgJ prog gEnv m0 os0 m3 os sb soff flush st dw lf (i + 1) } with
        normal := fun s' => ∃ mm', DMGzIfOutG prog gEnv m0 os0 m3 mm' os sb soff flush dw lf i ∧
          s' = dmS sb soff flush st lf mm' os }
      (dmS sb soff flush st lf mm os) [dmgIfI i]

def DMGzStStepG (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (i : Nat) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm', DMGzIfOutG prog gEnv m0 os0 m3 mm' os sb soff flush dw lf i →
    ∀ m', MemMutRange mm' m' dw.stBid 8 12 →
    readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "status" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (dmgK' i))) →
    DMGzInv prog gEnv m0 os0 m3 m' os sb soff flush dw lf ∧ dmgNotIn prog m' dw (dmgL.take (i + 1))

theorem dmGzBodyI_ofG {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) (hi1 : 1 ≤ i) (hi3 : i < 4)
    (hif : DMGzIfVCG h userExt B i) (hst : DMGzStStepG prog gEnv m0 os0 i) : DMGzBody h userExt B i := by
  intro m mc m3 os sb soff flush st lf dw hc mm hinv hn hs
  have hif' := hif m mc m3 os sb soff flush st lf dw hc mm hinv hn hs
  have hst' := hst m mc m3 os sb soff flush st lf dw hc
  have hdw : dw.stBid = st := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hdw
  obtain ⟨suf, rad, sym, hr⟩ := dmg_restI i hi1 hi3
  rw [dmg_thenI i hi1 (by omega)]
  dsimp only [dmS]
  rw [vcStmtGen_block_cons_mk, hr, show ∀ a b : AnnStmt, [a, b] = [a] ++ [b] from fun _ _ => rfl]
  have hlab : ∀ lbl, AnnStmt.annHasLabelList lbl [dmgIfI i] = false := by
    intro lbl
    have e : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases e with rfl | rfl | rfl <;> rfl
  refine vcStmtListGen_append (J := fun s' => ∃ mm', DMGzIfOutG prog gEnv m0 os0 m3 mm' os sb soff flush dw lf i ∧
      s' = dmS sb soff flush dw.stBid lf mm' os) hlab (fun _ => rfl) hif' ?_
  rintro s' ⟨mm', ho, rfl⟩
  dsimp only [dmS]
  rw [vcStmtListGen_singleton_mk]
  refine dmg_status_write h userExt B ho.1.1.2.2.1 (fun m' hmut hrd => ?_)
  show dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf (i + 1)
    ((dmS sb soff flush dw.stBid lf m' os).exitBlock 4 0)
  rw [dmg_exit]
  obtain ⟨hi', hn'⟩ := hst' mm' ho m' hmut hrd
  exact ⟨m', hi', hn', rfl⟩

theorem dmGzStStepG_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (i : Nat) (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    DMGzStStepG prog gEnv m0 os0 i := by
  intro m mc m3 os sb soff flush st lf dw hc mm hoG m9 hm9 hr9
  have hi := hoG.1
  have hgi := hoG.2
  obtain ⟨hpre, hx, f1, f2, hmu, hlibc, hst, hno, hao, hlf, hmut, hrd, hdw, hinv, hinv3⟩ := hc
  subst hdw
  have hmid := hi.1
  obtain ⟨Fwr3, Fin3, Ftc, ⟨sblk, hsblk, hsbp⟩, ⟨to_, hto⟩, _, Fout, Fsbo, Ffresh, Fne⟩ :=
    dmt_ctx hpre hao hmu hlibc hmut hinv hinv3 hmid
  have hinvm := hmid.2.2.1
  have hxm := hmid.2.2.2.1
  have hlibm : LibGlobalsOk prog gEnv m0 os0 mm os := hmid.1.1.2.1
  obtain ⟨nOm, aOm, aIm, aO3, s_nom, s_aom, s_aim, s_ao3, haOm, hslm, hgzeq⟩ := dmt_mid_reads hmid
  have hA3 : ∀ aO, readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 :=
    fun aO h1 h0 => dmt_ao3 hpre hmu hmut hinv hao (by rw [h1, h0])
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hhdO : dw.headBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbst : sb ≠ dw.stBid := fun e => Fsbo (e ▸ hstO)
  have hsbpb : sb ≠ dw.pbufBid := fun e => Fsbo (e ▸ hpbO)
  have hnd := hinvm.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨_, _, hsthd, _⟩, _⟩ := hnd
  have hpbst : dw.headBid ≠ dw.pbufBid := by
    intro e; have hn := hinvm.1.1; simp [DeflateWitness.ownedList, e] at hn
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
  have hwrA : ∀ nO aO, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 →
      Writable mm nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) := by
    intro nO aO h1 h2 h3
    obtain ⟨hd', hw⟩ := Fout nO aO h1 h2
    exact ⟨hw.resolve_left h3, hd'⟩
  have hsm := hi.2.1
  obtain ⟨owned, hd, _, _, hown, hgzm, hready, _, _, hcase⟩ := id hi.2.2.1
  have hkL : dmgK i ∈ ([69, 73, 91, 103] : List Int) := by
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide
  have hnn : hd ≠ .null := fun e => by subst e; exact hinvm.2.1.2.1 hgzm _ hsm hkL
  have hgz3 : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd := by
    rw [hgzeq]; exact hgzm
  obtain ⟨st0, hst0, _⟩ := hinvm.owned_heap _ hstO
  have hTs := dm_st_rf h hm9 hst0 Fne
  have hs9 : readIntField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "status" = some (dmgK' i) := by
    unfold readIntField?; rw [hr9]
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> rfl
  obtain ⟨bv, hbvm, hbv8⟩ := dmg_bv8 h hxm hinvm
  have hbv9 : readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv := by
    unfold readNatField? at hbvm ⊢; rw [hTs _ (by decide)]; exact hbvm
  have hgz9 : readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd :=
    (hTs _ (by decide)).trans hgzm
  have hinv9 := dmg_inv_after_statusK h hinvm Fsbo Fne hm9 hs9
    (by rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide)
    (fun _ z hz => by
      have := dm_int_le_nat hz hbv9
      omega)
    (fun hg => by rw [hgz9] at hg; injection hg with e; exact absurd e hnn)
    (fun _ => by
      rw [hsm]; intro e; injection e with e
      rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> revert e <;> decide)
  have hl := dmt_local_mut_st hlibm hinvm hslm Ffresh hm9 hinv9 hTs hs9 (fun _ => hi.2.2.2.2.1)
    (by rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide) (fun w hw hw0 => ⟨w, by unfold readIntField? at hw ⊢; rw [hTs _ (by decide)]; exact hw, hw0⟩)
  have hst09 := dmg_step_local hinvm Fsbo hsblk s_nom s_aom hl
  have hpost := dmt_compose (-2) hmid.1 hinv3 Fwr3 Fin3 hst09 (by
    intro aI aI' aO aO'' wrap0 hd0 _ _ _ _ _ h6'
    have hnn' : hd0 ≠ .null := fun hn => by rw [hn, hgz3] at h6'; injection h6' with e; exact hnn e
    exact ⟨fun _ => by decide, fun _ _ _ _ _ hr => absurd hr (by decide), fun hn => absurd hn hnn',
      fun hn => absurd hn hnn'⟩)
  have hhd9 : m9.blocks dw.headBid = mm.blocks dw.headBid := hm9.2.1 _ (Ne.symm hsthd)
  have hpo9 : readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) :=
    (hTs _ (by decide)).trans hi.2.2.2.2.2
  have hxB : DMExtra prog gEnv m0 m9 [.ptr sb soff, .int .i32 flush] := by
    refine dmg_extra_tr hxm hinvm hinv9 (fun fld hm => ?_) (fun z hz => ?_) hhd9 (fun _ => hpo9)
    · simp only [dmgXFields, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hTs _ (by decide)
    · have := dm_int_le_nat hz hbv9
      omega
  have hlf9 : readIntField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    have := hmid.2.2.2.2.1
    unfold readIntField? at this ⊢; rw [hTs "last_flush" (by decide)]; exact this
  have hgi9 : i < 3 → readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "gzindex" = some 0 := by
    intro hi3'; have hgi' := hgi hi3'
    unfold readNatField? at hgi' ⊢; rw [hTs _ (by decide)]; exact hgi'
  have hsl9 : m9.blocks sb = mm.blocks sb := hm9.2.1 _ hsbst
  have hK3 : dmgK' i = 73 ∨ dmgK' i = 91 ∨ dmgK' i = 103 := by
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide
  have h42 : readIntField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "status" ≠ some 42 := by
    rw [hs9]; intro e; injection e with e; omega
  have hpimp : (readIntField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "status" = some 57 ∨
      readIntField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "status" = some 113 ∨
      readIntField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "status" = some 666) →
      readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "pending" = some 0 := by
    intro hh; rw [hs9] at hh
    rcases hh with e | e | e <;> (injection e with e; omega)
  refine ⟨⟨⟨hpost, fun sb2 soff2 dw2 fl aI0 aI9 aO0 aO9 ha' hi' hg _ _ _ _ _ _ _ _ => ?_, hinv9, hxB, hlf9,
      hmid.2.2.2.2.2.1, fun h6' => ?_, hmid.2.2.2.2.2.2.2.1, fun _ => dmt_symRest0 hinv3 (by dmg_sym0), fun he => hst09.errno (hmid.errno he)⟩, h42, hpimp,
      fun _ => dmg_hdr_trNB hi.2.2.1 (hTs _ (by decide)) (readField?_congr_block _ hsl9)
        (readNatField?_congr_block _ hsl9) (fun owned' b hown' hnb hbs _ => hm9.2.1 b (fun e => hnb (hown' _ (e ▸ hstO))))
        (fun hb' ho' hg' sv gzidx h1 h2 => ?_),
      fun hg _ _ _ _ _ _ _ => (by rw [hgz3] at hg; injection hg with e; exact absurd e hnn),
      fun _ _ _ => by unfold readNatField?; rw [hTs "sym_next" (by decide)]; exact hi.2.2.2.2.1,
      hpo9, dmg_acct_vac (fun hg => by rw [hgz3] at hg; injection hg with e; exact hnn e)⟩, fun sv hsv => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
    have e := deflateStateInv_unique_de hinv3 hi'; subst e
    rw [hgz3] at hg; injection hg with e; exact absurd e hnn
  · rw [hs9] at h6'; injection h6' with e; omega
  · rw [hs9] at h1; injection h1 with e1
    by_cases hi3' : i < 3
    · rw [hgi9 hi3'] at h2; injection h2 with e; subst e
      exact ⟨fun _ _ _ => Nat.zero_le _, fun _ _ _ _ _ _ _ _ => Nat.zero_le _, fun _ _ _ _ _ _ _ _ => Nat.zero_le _⟩
    · have e3 : i = 3 := by omega
      subst e3
      refine ⟨fun hs' => ?_, fun hs' => ?_, fun hs' => ?_⟩ <;> (subst hs'; exact absurd e1 (by decide))
  · rw [hs9] at hsv; injection hsv with e; subst e
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide

theorem dmGzStatesC_of4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (if1 : DMGzIfVCG h userExt B 1) (if2 : DMGzIfVCG h userExt B 2) (if3 : DMGzIfVCG h userExt B 3) :
    DMGzStatesC h userExt B :=
  dmGzStatesC_of h userExt B
    (dmGzBody0_of h userExt B (dmGzCrc_of h userExt B) (dmGzMagic_of h userExt B)
      (dmGzIfNull_of h userExt B (dmGzNullThen_of h userExt B (dmGzNullBytes_of h userExt B) (dmGzNullFin_of h))
        (dmGzNullElse_of h userExt B (dmGzElseFin_of h))))
    (dmGzBodyI_ofG h userExt B 1 (by decide) (by decide) if1 (dmGzStStepG_of h 1 (by decide) (by decide)))
    (dmGzBodyI_ofG h userExt B 2 (by decide) (by decide) if2 (dmGzStStepG_of h 2 (by decide) (by decide)))
    (dmGzBodyI_ofG h userExt B 3 (by decide) (by decide) if3 (dmGzStStepG_of h 3 (by decide) (by decide)))
    (dmGzBody4_of h userExt B (dmGzIfVC4_of h userExt B (dmGzHThen_of h userExt B)) (dmGzHcrcFin_of h))

theorem dmGzStates_of4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hz : DMGzSymZero prog gEnv m0 os0)
    (if1 : DMGzIfVCG h userExt B 1) (if2 : DMGzIfVCG h userExt B 2) (if3 : DMGzIfVCG h userExt B 3) :
    DMGzStates h userExt B :=
  dmGzStates_of_C h userExt B (dmGzStatesC_of4 h userExt B if1 if2 if3) hz

end Zlib.Proof.DeflateMainGz
