import Zlib.Proof.Gzwrite.DirExit
import Zlib.Proof.Gzwrite.Zero.Steps

/-! # The direct-mode normal exit establishes `GzCompPostC` (`Zlib.Proof.GzwriteDirExit2`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_in_exists {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {sz : Nat}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmode : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (hsz : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz) :
    ∃ inb, gw.in? = some inb ∧ readField? tags m (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr inb 0) := by
  rcases hinv with ⟨_, _, _, _, mode, fd, size, want, direct, again, past, level,
    strat, skip, err, xHave, xPos, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _, _, _, _, hwrite⟩
  rw [hmode] at f1; cases f1
  rw [hsz] at f3; cases f3
  obtain ⟨_, _, inBid, _, hinw, _, _, _, _, _, hin_f, _⟩ := hwrite ⟨hpos, rfl⟩
  exact ⟨inBid, hinw, hin_f⟩

theorem gzw_dir_exit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} {flush : BitVec 32} {sz : Nat} {m1 : Mem} {os1 : OSState}
    (hpre : GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush])
    (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz)
    (hc1 : (sz ≠ 0 ∧ m1 = m ∧ os1 = os) ∨
        (sz = 0 ∧ ∃ rv, FrozenGzInitPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m1 os1 ∧
          rv ≠ .int .i32 (BitVec.ofInt 32 (-1))))
    {m' : Mem} {os' : OSState} (hI : GzDirInvE prog os0 gw.gzBid flush m1 os1 m' os')
    (hav' : readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0) :
    GzCompPostC prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush] (.int .i32 0) m' os' := by
  rcases hI with ⟨hI, a1, hav1, ha1⟩ | ⟨e1, e2, _, hav0⟩
  · rcases hc1 with ⟨hne, hm1, hos1⟩ | ⟨h0, rv, hpo, hrv⟩
    · subst hm1 hos1
      obtain ⟨fd, ib, xo, a, hAt, hos⟩ := hI
      subst hos
      have ha0 := gzDirInv_availIn hAt hav'
      subst ha0
      have hpre0 := hpre
      obtain ⟨gwP, flP, hargsP, hpP, _, _, _⟩ := hpre0
      have hgP : gwP.gzBid = gw.gzBid := by
        simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsP; exact hargsP.1.symm
      have hflP : flP = flush := by
        have e := hargsP; simp only [List.cons.injEq] at e; obtain ⟨_, e2, _⟩ := e; cases e2; rfl
      subst hflP
      rw [← hgP] at hAt hav' hav1 hsz ⊢
      obtain ⟨_, _, iblk, _, _, _, hsz', hvn, _, _, hib, hle, hibg, hibe, hne', _, _, _, _, _, _, _, hfr, hnb, hgzF,
        herrF, hagA, ⟨xo1, a1', hr1, hr2, hr3, _⟩⟩ := hAt
      rw [hav1] at hr2; cases hr2
      have hpP0 := hpP
      obtain ⟨hlib, inv, hmode, hfresh, _, _⟩ := hpP
      obtain ⟨gzb, hgzb, _⟩ := inv.2.1
      obtain ⟨eb, heb, _⟩ := hlib.2.2.errnoValid
      have heq := hlib.2.2.errnoBlkEq
      rw [heq] at heb
      have E := gzw_osLE_of_dirframe (os := os') hnb hfr hgzF herrF (by rw [hgzb]; rfl) (by rw [heb]; rfl) heq
      have hne_err : gwP.gzBid ≠ os'.errnoBlk := fun e => hne' (e.trans heq)
      have G : ∀ fld fd, gzStateSchema.field? fld = some fd → fld ≠ "again" → fd.off + fd.sz ≤ 136 →
          readField? prog.tags m' (.ptr gwP.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gwP.gzBid 0) "gz_state" fld :=
        fun fld fd hf hna _ => readField?_gz_of_osLocalEffect h E hgzb hne_err id (fun _ => rfl) hf (fun r hr _ => by
          have ha := gzw_gzstate_field_again hf hna
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> (dsimp only; omega))
      have Z : ∀ fld fd, zStreamSchema.field? fld = some fd → 16 ≤ fd.off →
          readField? prog.tags m' (.ptr gwP.gzBid 136) "z_stream_s" fld = readField? prog.tags m1 (.ptr gwP.gzBid 136) "z_stream_s" fld :=
        fun fld fd hf h16 => readField?_strm_of_osLocalEffect h E hgzb hne_err id (fun _ => rfl) hf (fun r hr _ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> (dsimp only; omega))
      obtain ⟨X1, X2⟩ := gzw_readField_x_of_eff h E hgzb hne_err
      have hd : ∀ r ∈ [(gwP.gzBid, 76, 80), (gwP.gzBid, 136, 152)], r.1 = gwP.gzBid → 24 ≤ r.2.1 := fun r hr _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> (dsimp only; omega)
      have hd16 : ∀ r ∈ [(gwP.gzBid, 76, 80), (gwP.gzBid, 136, 152)], r.1 = gwP.gzBid → 16 ≤ r.2.1 :=
        fun r hr hrb => Nat.le_trans (by decide) (hd r hr hrb)
      have hpos : 0 < sz := Nat.pos_of_ne_zero hne
      obtain ⟨inb, hinw, hinf⟩ := gzw_in_exists inv hmode hsz hpos
      have hinb_ne : inb ≠ gwP.gzBid := fun e => gzw_ne_in inv.1 hinw (b := gwP.gzBid)
        (by simp [GzWitness.ownedList]) e.symm
      have hinb_own : inb ∈ gwP.ownedList := by simp [GzWitness.ownedList, hinw]
      have hinb_err : inb ≠ os0.errnoBlk := fun e => (hfresh _ hinb_own).2 e
      have hinb_eq : m'.blocks inb = m1.blocks inb := hfr inb hinb_ne hinb_err
      have hmode' : readIntField? prog.tags m' (.ptr gwP.gzBid 0) "gz_state" "mode" = some 31153 := by
        unfold readIntField? at hmode ⊢; rw [G "mode" _ (by gz_schema_field_tac) (by decide) (by decide)]; exact hmode
      have hinv' : GzStateInvBase true true false prog.tags gEnv m' gwP :=
        gzwInv_transfer_again inv hmode hsz hpos hinf (fun fld fd hf _ hle' _ hna => G fld fd hf hna hle')
          (X1 hd16)
          (fun s p hs hp => ⟨s, p, by
              unfold readIntField? at hs ⊢; rw [G "skip" _ (by gz_schema_field_tac) (by decide) (by decide)]; exact hs,
            by unfold readIntField? at hp ⊢; rw [X2 hd]; exact hp, rfl, gzw_skip_nonneg inv s hs, Int.le_refl _⟩)
          Z (gzw_heapRw_of_meta inv.2.1 (fun blk hb => let ⟨b1, h1, h2, _⟩ := hgzF blk hb; ⟨b1, h1, h2⟩))
          (fun b hb hg _ => hfr b hg (fun e => (hfresh _ hb).2 e))
          (fun blk1 hb1 => ⟨blk1, by rw [hinb_eq]; exact hb1, BlockMetaEq.refl _, fun hc => by cases hc⟩) hagA
      have F := gzw_frozenStep_local hpP0 E
        (fun b ht => by
          obtain ⟨r, hr, hrb⟩ := ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> (rw [← hrb]; simp [GzWitness.ownedList]))
        hinv' hmode' (gzStrmMsgSafe_of_write hmode')
      have hni' : readField? prog.tags m' (.ptr gwP.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat xo)) :=
        structAt_readField?_eq_i hsz' rfl (by gz_schema_field_tac) hvn
      have hxo := block_size_lt_2_63 iblk
      refine ⟨⟨⟨⟨gwP, flP, 0, gwP, rfl, rfl, Or.inl (by decide), ?_, fun fld hf => ?_, fun h => absurd h (by decide),
        fun h0 => ?_, fun sz' nI aI hs _ hni hav => ?_, F.1⟩, gwP, flP, gwP, rfl, F⟩, fun gz' sz' hh _ _ => ?_⟩,
        gzw_compCoh_of_own rfl hpP0 rfl rfl (fun ib' hi => by rw [hinw] at hi; cases hi; exact hinb_eq) F⟩
      · unfold readIntField?; rw [X2 hd]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact G _ _ (by gz_schema_field_tac) (by decide) (by decide)
      · rw [hsz] at h0; cases h0; exact absurd rfl hne
      · rw [hsz] at hs; cases hs
        rw [hr1] at hni; cases hni
        rw [hav1] at hav; cases hav
        refine ⟨rfl, by unfold readNatField? at hsz ⊢; rw [G "size" _ (by gz_schema_field_tac) (by decide) (by decide)]; exact hsz,
          fun ib' hi => by rw [hinw] at hi; cases hi; exact hinb_eq, _, 0, hni', hav', Nat.zero_le _,
          fun h => absurd h.symm ha1, fun _ => ⟨ib, Int64.ofNat xo1, rfl, ?_, Or.inl rfl⟩, fun _ _ => rfl⟩
        congr 1
        rw [gzw_int64_ofNat_toInt (by omega), gzw_int64_ofNat_eq_ofInt]; congr 1; omega
      · simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at hh
        subst hh; exact G "in" _ (by gz_schema_field_tac) (by decide) (by decide)
    · exfalso
      obtain ⟨⟨gwa, r, gwa', hargsa, hrva, hr, hsta, _, _, _, hok⟩, _⟩ := hpo
      have hga : gwa.gzBid = gw.gzBid := by
        simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsa; exact hargsa.symm
      have hr0 : r.toInt = 0 := by
        rcases hr with e | e
        · exact e
        · exact absurd (by rw [hrva]; congr 1; exact BitVec.eq_of_toInt_eq (e.trans (by decide))) hrv
      obtain ⟨hav0, _⟩ := hok hr0
      rw [hsta.2.2.2.1.trans hga, hav1] at hav0; cases hav0; exact ha1 rfl
  · subst e1 e2; exact gzw_compPostC_early hpre hsz hc1 hav0

end Zlib.Proof
