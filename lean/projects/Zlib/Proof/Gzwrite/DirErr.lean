import Zlib.Proof.Gzwrite.Comp.ErrExit
import Zlib.Proof.Gzwrite.Comp.MainC2

/-! # The direct-mode `Z_ERRNO` exit (`Zlib.Proof.GzwriteDirErr`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_readable_suffix {m : Mem} {b : BlockId} {xo1 a1 k : Nat}
    (hR : Readable m (.ptr b (Int64.ofNat xo1)) a1) (hk : k ≤ a1) (hsm : xo1 + a1 < 2 ^ 63) :
    Readable m (.ptr b (Int64.ofNat (xo1 + k))) (a1 - k) := by
  obtain ⟨b', off, blk, hp, hb, hbnd, hby⟩ := hR
  injection hp with e1 e2
  subst e1 e2
  have h1 := gzw_int64_ofNat_toInt (a := xo1) (by omega)
  have h2 := gzw_int64_ofNat_toInt (a := xo1 + k) (by omega)
  simp only [Mem.inBounds, Bool.and_eq_true, decide_eq_true_eq, h1, Int.toNat_natCast] at hbnd
  refine ⟨_, _, blk, rfl, hb, ?_, fun i hi => ?_⟩
  · simp only [Mem.inBounds, Bool.and_eq_true, decide_eq_true_eq, h2, Int.toNat_natCast]; omega
  · rw [h2, Int.toNat_natCast]
    have := hby (k + i) (by omega)
    rw [h1, Int.toNat_natCast, ← Nat.add_assoc] at this; exact this

theorem gzw_readable_congr {m m' : Mem} {b : BlockId} {off : Int64} {n : Nat}
    (heq : m'.blocks b = m.blocks b) (hR : Readable m (.ptr b off) n) : Readable m' (.ptr b off) n := by
  obtain ⟨b', off', blk, hp, hb, hbnd, hby⟩ := hR
  injection hp with e1 e2; subst e1 e2
  exact ⟨_, _, blk, rfl, by rw [heq]; exact hb, hbnd, hby⟩

theorem gzw_dir_errExit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (userExt : ExtHandler)
    {m : Mem} {os : OSState} {gw : GzWitness} {flush : BitVec 32} {sz : Nat} {m1 : Mem} {os1 : OSState}
    (hpre : GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush])
    (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz)
    (hc1 : (sz ≠ 0 ∧ m1 = m ∧ os1 = os) ∨
        (sz = 0 ∧ ∃ rv, FrozenGzInitPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m1 os1 ∧
          rv ≠ .int .i32 (BitVec.ofInt 32 (-1))))
    (ha1 : ∃ a1, readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a1 ∧ a1 ≠ 0) :
    GzDirErrExit prog os0 (gz_errorCoreSpec h userExt).spec.toCallContract
      (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostC prog gEnv m0 os0) m os [.ptr gw.gzBid 0, .int .i32 flush]).onReturn
      gw.gzBid m1 os1 := by
  obtain ⟨a1, hav1, ha1'⟩ := ha1
  intro m3 os3 m4 e sb m' os' fd ib xo a hAt hos3 hm4 hsp
  have hpe : (gz_errorCoreSpec h userExt).spec.toCallContract.pre = GzErrorCorePre prog gEnv m0 os0 :=
    (gz_errorCoreSpec h userExt).pre_eq
  have hpo : (gz_errorCoreSpec h userExt).spec.toCallContract.post = GzErrorCorePost prog gEnv m0 os0 :=
    (gz_errorCoreSpec h userExt).post_eq
  rw [hpe, hpo]
  rcases hc1 with ⟨hne, hm1, hos1e⟩ | ⟨h0, rv, hpoI, hrv⟩
  · subst hm1 hos1e hos3
    have hpre0 := hpre
    obtain ⟨gwP, flP, hargsP, hpP, _, _, hcaseP⟩ := hpre0
    have hgP : gwP.gzBid = gw.gzBid := by
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsP; exact hargsP.1.symm
    have hflP : flP = flush := by
      have e := hargsP; simp only [List.cons.injEq] at e; obtain ⟨_, e2, _⟩ := e; cases e2; rfl
    subst hflP
    rw [← hgP] at hAt hav1 hsz hm4 hpre ⊢
    obtain ⟨_, vz, iblk, _, _, _, hsz', hvn, hva, halt, hib, hle, hibg, hibe, hne', _, _, _, _, _, _, _, hfr, hnb, hgzF,
      herrF, hagA, ⟨xo1, a1', hr1, hr2, hr3, hr4⟩⟩ := hAt
    rw [hav1] at hr2; cases hr2
    have hP0 := hpP
    obtain ⟨hlib, inv, hmode, hfresh, _, _⟩ := hP0
    obtain ⟨gzb, hgzb, _⟩ := inv.2.1
    obtain ⟨eb, heb, _⟩ := hlib.2.2.errnoValid
    have heq := hlib.2.2.errnoBlkEq
    rw [heq] at heb
    have E3 := gzw_osLE_of_dirframe (os := os3) hnb hfr hgzF herrF (by rw [hgzb]; rfl) (by rw [heb]; rfl) heq
    obtain ⟨gzb3, hgzb3, _⟩ := hgzF gzb hgzb
    have hne_err : gwP.gzBid ≠ os3.errnoBlk := fun e => hne' (e.trans heq)
    have hni3 : readField? prog.tags m3 (.ptr gwP.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat xo)) :=
      structAt_readField?_eq_i hsz' rfl (by gz_schema_field_tac) hvn
    have hav3 : readNatField? prog.tags m3 (.ptr gwP.gzBid 136) "z_stream_s" "avail_in" = some a :=
      gzw_readNat_of_vals hsz' ⟨_, by gz_schema_field_tac⟩ hva halt
    have hstep : ∃ (E4 : OSLocalEffect m1 m4 os3 os3 [(gwP.gzBid, 76, 80), (gwP.gzBid, 136, 152)] (fun _ => False)
        (fun _ => False) (fun _ => False)),
        (∃ v, readIntField? prog.tags m4 (.ptr gwP.gzBid 0) "gz_state" "again" = some v) ∧
        readField? prog.tags m4 (.ptr gwP.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat xo)) ∧
        readNatField? prog.tags m4 (.ptr gwP.gzBid 136) "z_stream_s" "avail_in" = some a ∧
        m4.blocks ib = m3.blocks ib := by
      rcases hm4 with rfl | ⟨hmut4, hag4⟩
      · exact ⟨E3, hagA, hni3, hav3, rfl⟩
      · have E34 : OSLocalEffect m3 m4 os3 os3 [(gwP.gzBid, 76, 80)] (fun _ => False) (fun _ => False) (fun _ => False) :=
          (OSLocalEffect.refl_mr m3 os3 _).step_range_mem hmut4 (by rw [hgzb3]; rfl) (.head _) (Nat.le_refl _) (Nat.le_refl _)
        have hZ34 : ∀ fld fd, zStreamSchema.field? fld = some fd →
            readField? prog.tags m4 (.ptr gwP.gzBid 136) "z_stream_s" fld = readField? prog.tags m3 (.ptr gwP.gzBid 136) "z_stream_s" fld :=
          fun fld fd hf => readField?_strm_of_osLocalEffect h E34 hgzb3 hne_err id (fun _ => rfl) hf (fun r hr _ => by
            simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
        refine ⟨E3.step_range_mem hmut4 (by rw [hgzb3]; rfl) (.head _) (Nat.le_refl _) (Nat.le_refl _), ⟨1, hag4⟩,
          by rw [hZ34 "next_in" _ (by gz_schema_field_tac)]; exact hni3,
          by unfold readNatField? at hav3 ⊢; rw [hZ34 "avail_in" _ (by gz_schema_field_tac)]; exact hav3,
          hmut4.2.1 ib hibg⟩
    obtain ⟨E4, hag4, hni4, hav4, hib4⟩ := hstep
    have hmr : ∀ r ∈ [(gwP.gzBid, 76, 80), (gwP.gzBid, 136, 152)], r.1 = gwP.gzBid ∧ ((76 ≤ r.2.1 ∧ r.2.2 ≤ 80) ∨ 136 ≤ r.2.1) :=
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨rfl, Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
        · exact ⟨rfl, Or.inr (Nat.le_refl _)⟩
    have G : ∀ fld fd, gzStateSchema.field? fld = some fd → fld ≠ "again" → fd.off + fd.sz ≤ 136 →
        readField? prog.tags m4 (.ptr gwP.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gwP.gzBid 0) "gz_state" fld :=
      fun fld fd hf hna _ => readField?_gz_of_osLocalEffect h E4 hgzb hne_err id (fun _ => rfl) hf (fun r hr _ => by
        have ha := gzw_gzstate_field_again hf hna
        obtain ⟨_, h1 | h1⟩ := hmr r hr <;> omega)
    have Z : ∀ fld fd, zStreamSchema.field? fld = some fd → 16 ≤ fd.off →
        readField? prog.tags m4 (.ptr gwP.gzBid 136) "z_stream_s" fld = readField? prog.tags m1 (.ptr gwP.gzBid 136) "z_stream_s" fld :=
      fun fld fd hf h16 => readField?_strm_of_osLocalEffect h E4 hgzb hne_err id (fun _ => rfl) hf (fun r hr _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> (dsimp only; omega))
    obtain ⟨X1, X2⟩ := gzw_readField_x_of_eff h E4 hgzb hne_err
    have hd : ∀ r ∈ [(gwP.gzBid, 76, 80), (gwP.gzBid, 136, 152)], r.1 = gwP.gzBid → 24 ≤ r.2.1 := fun r hr _ => by
      obtain ⟨_, h1 | h1⟩ := hmr r hr <;> omega
    have hd16 : ∀ r ∈ [(gwP.gzBid, 76, 80), (gwP.gzBid, 136, 152)], r.1 = gwP.gzBid → 16 ≤ r.2.1 :=
      fun r hr hrb => Nat.le_trans (by decide) (hd r hr hrb)
    have hpos : 0 < sz := Nat.pos_of_ne_zero hne
    obtain ⟨inb, hinw, hinf⟩ := gzw_in_exists inv hmode hsz hpos
    have hinb_ne : inb ≠ gwP.gzBid := fun e => gzw_ne_in inv.1 hinw (b := gwP.gzBid) (by simp [GzWitness.ownedList]) e.symm
    have hinb_own : inb ∈ gwP.ownedList := by simp [GzWitness.ownedList, hinw]
    have hinb_err : inb ≠ os0.errnoBlk := fun e => (hfresh _ hinb_own).2 e
    have hpres4 : ∀ b, b ≠ gwP.gzBid → b ≠ os0.errnoBlk → m4.blocks b = m1.blocks b := fun b hg he => by
      have h3 := hfr b hg he
      rcases hm4 with rfl | ⟨hmut4, _⟩
      · exact h3
      · rw [hmut4.2.1 b hg]; exact h3
    have hinv4 : GzStateInvBase true true false prog.tags gEnv m4 gwP :=
      gzwInv_transfer_again inv hmode hsz hpos hinf (fun fld fd hf _ hle' _ hna => G fld fd hf hna hle')
        (X1 hd16)
        (fun s p hs hp => ⟨s, p, by
            unfold readIntField? at hs ⊢; rw [G "skip" _ (by gz_schema_field_tac) (by decide) (by decide)]; exact hs,
          by unfold readIntField? at hp ⊢; rw [X2 hd]; exact hp, rfl, gzw_skip_nonneg inv s hs, Int.le_refl _⟩)
        Z (gzw_heapRw_of_meta inv.2.1 (fun blk hb => by
          obtain ⟨gzbx, hgzbx, hmex, _⟩ := E4.2.2.2.2.2.1 gwP.gzBid blk hb hne_err (Or.inl ⟨_, .head _, rfl⟩) id (fun _ => rfl)
          exact ⟨gzbx, hgzbx, hmex⟩))
        (fun b hb hg _ => hpres4 b hg (fun e => (hfresh _ hb).2 e))
        (fun blk1 hb1 => ⟨blk1, by rw [hpres4 inb hinb_ne hinb_err]; exact hb1, BlockMetaEq.refl _,
          fun hc => by cases hc⟩) hag4
    have hxo := block_size_lt_2_63 iblk
    refine gzw_comp_errExit h hpre hpP hsz hpos E4 hmr hinv4 (fun nI aI hni hav => ?_) hsp
    rw [hr1] at hni; cases hni
    rw [hav1] at hav; cases hav
    refine ⟨_, a, hni4, hav4, hr4, fun heqa => by subst heqa; congr 2; omega, fun hlt => ⟨ib, Int64.ofNat xo1, rfl, ?_, Or.inr ?_⟩⟩
    · congr 1; rw [gzw_int64_ofNat_toInt (by omega), gzw_int64_ofNat_eq_ofInt]; congr 1; omega
    · rcases hcaseP with h00 | ⟨sz0, nI0, aI0, _, _, hni0, hav0, hrd, _⟩
      · rw [hgP, ← hgP, hsz] at h00; cases h00; omega
      rw [hgP, ← hgP, hr1] at hni0; cases hni0
      rw [hgP, ← hgP, hav1] at hav0; cases hav0
      rcases hrd with h00 | hR
      · exact absurd h00 ha1'
      have hR' := gzw_readable_suffix hR (show a1 - a ≤ a1 by omega) (by omega)
      have e1 : xo1 + (a1 - a) = xo := by omega
      have e2 : a1 - (a1 - a) = a := by omega
      rw [e1, e2] at hR'
      exact gzw_readable_congr ((hib4.trans (hfr ib hibg hibe))) hR'
  · exfalso
    obtain ⟨⟨gwa, r, gwa', hargsa, hrva, hr, hsta, _, _, _, hok⟩, _⟩ := hpoI
    have hga : gwa.gzBid = gw.gzBid := by
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsa; exact hargsa.symm
    have hr0 : r.toInt = 0 := by
      rcases hr with e | e
      · exact e
      · exact absurd (by rw [hrva]; congr 1; exact BitVec.eq_of_toInt_eq (e.trans (by decide))) hrv
    obtain ⟨hav0, _⟩ := hok hr0
    rw [hsta.2.2.2.1.trans hga, hav1] at hav0; cases hav0; exact ha1' rfl

end Zlib.Proof
