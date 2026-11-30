import Zlib.Proof.Gzwrite.Api.Setp6
import Zlib.Proof.Gzwrite.Api.DpInv
import Zlib.Proof.Gzwrite.Comp.DeflStep

/-! # `deflateParams` as a write step (`Zlib.Proof.GzwriteApiSetp7`)

`gzwa_setp_dpPost : GzwaSetpDPPostHyp`: after `FrozenDeflateParamsPost` on the handle's own stream the gz invariant
holds again (`gzwa_inv_dp`: the deflate facts from the post, the output window advanced inside `state->out`, the
input consumed from the front of `state->in`) and the effect is local to the handle's blocks
(`gzw_frozenStep_localMB`).  The proof follows `gzw_cli_deflStep`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr

/-- The write-mode input clause after consuming `aI - aI'` bytes from the front. -/
theorem gzwa_inclause_step {nI nI' : Val} {aI aI' sz : Nat} {ib : BlockId} {blk : Block}
    (hbsz : 2 * sz ≤ blk.size)
    (hcl : (aI = 0 ∧ (nI = .null ∨ ∃ o ≤ 2 * sz, nI = .ptr ib (Int64.ofNat o))) ∨
      (∃ o : Nat, nI = .ptr ib (Int64.ofNat o) ∧ o + aI ≤ 2 * sz ∧ ∀ j < aI, ∃ u : UInt8, blk.bytes (o + j) = .byte u))
    (hle : aI' ≤ aI) (h19 : aI' = aI → nI' = nI)
    (h20 : aI' < aI → ∃ ib2 ioff, nI = .ptr ib2 ioff ∧ nI' = .ptr ib2 (Int64.ofInt (ioff.toInt + (aI - aI')))) :
    (aI' = 0 ∧ (nI' = .null ∨ ∃ o ≤ 2 * sz, nI' = .ptr ib (Int64.ofNat o))) ∨
      (∃ o : Nat, nI' = .ptr ib (Int64.ofNat o) ∧ o + aI' ≤ 2 * sz ∧ ∀ j < aI', ∃ u : UInt8, blk.bytes (o + j) = .byte u) := by
  by_cases heq : aI' = aI
  · rw [h19 heq, heq]; exact hcl
  have hlt : aI' < aI := Nat.lt_of_le_of_ne hle heq
  obtain ⟨ib2, ioff, hp, hp'⟩ := h20 hlt
  rcases hcl with ⟨ha0, _⟩ | ⟨o, ho, hoa, hby⟩
  · exact absurd ha0 (by omega)
  rw [ho] at hp
  simp only [Val.ptr.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  have hblt := block_size_lt_2_63 blk
  have hoo : (Int64.ofNat o).toInt = (o : Int) := gzw_int64_ofNat_toInt (by omega)
  have key : Int64.ofInt ((o : Int) + ((aI : Int) - (aI' : Int))) = Int64.ofNat (o + (aI - aI')) := by
    rw [gzw_int64_ofNat_eq_ofInt]; congr 1; omega
  have hp2 : nI' = .ptr ib (Int64.ofNat (o + (aI - aI'))) := by
    rw [hp', hoo, ← key]
  by_cases ha' : aI' = 0
  · exact Or.inl ⟨ha', Or.inr ⟨o + (aI - aI'), by omega, hp2⟩⟩
  · refine Or.inr ⟨o + (aI - aI'), hp2, by omega, fun j hj => ?_⟩
    have := hby (aI - aI' + j) (by omega)
    rwa [show o + (aI - aI' + j) = o + (aI - aI') + j by omega] at this

theorem gzwa_setp_dpPost {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) :
    GzwaSetpDPPostHyp prog gEnv m0 os0 := by
  intro m5 os5 gw lv st sz hpre hsz hpos hdir rv m6 os6 hpo
  obtain ⟨hlib, inv, hmode, hfresh, hsv, hms⟩ := hpre
  have hnd := inv.1
  have inv0 := inv
  obtain ⟨_, ⟨gzb, hgzb, hgzk, hgzp, hgzsz, hgzal⟩, ⟨plen, ⟨pblk, hpb, _⟩, _⟩, hmsg, mode, fd, size, want, direct,
    again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := inv0
  have hss : size = sz := Option.some.inj (f3.symm.trans hsz)
  have hm : mode = 31153 := by rw [f1] at hmode; exact Option.some.inj hmode
  have hd0' : direct = 0 := by rw [f5] at hdir; exact Option.some.inj hdir
  subst hss
  obtain ⟨_, _, inBid, inBlk, hinw, hin_m, _, _, hin_sz, _, hin_f0, hinC, _, hD⟩ := b15 ⟨hpos, hm⟩
  obtain ⟨outBid, dw, outBlk, xOff, outOff, avOut, ho, hs, hob, hok, hop, hosz, _, hof, hdsi, hgzh, ⟨w0, hw0, hw0nz⟩,
    hacc, hxn, hno, hao, hxo, hoa, _, hrs⟩ := hD hd0'
  obtain ⟨⟨hos', _, strm, lv', st', r', hargs, hret, hor⟩, strmPtr, mr, mb, hhead, hLE, _, htch⟩ := hpo
  have hstrm : strm = .ptr gw.gzBid 136 := by
    simp only [List.cons.injEq] at hargs; exact hargs.1.symm
  subst hstrm
  subst hos'
  simp only [List.head?_cons, Option.some.injEq] at hhead
  subst hhead
  rcases hor with ⟨hnull, _⟩ | ⟨sb, soff, dw', nI, nI', nO, nO', aI, aI', aO, aO', hstr, hinvD, hinvD',
      haccI, hgzE, hwr', hni, hai, hno0, hao0, hni', hai', hno', hao', hle1, hle2, h19, h20, h21, h22,
      hporG, hfp, _, _, hrs'⟩
  · cases hnull
  cases hstr
  have edw : dw' = dw := gzw_dw_unique0 hinvD.1 hdsi.1 (by
    have h1 := hinvD.1.2.2.1; have h2 := hdsi.1.2.2.1; rw [h1] at h2; exact (Val.ptr.inj (Option.some.inj h2)).1)
  subst dw'
  have e1 : Val.ptr outBid (Int64.ofNat outOff) = nO := Option.some.inj (hno.symm.trans hno0)
  subst e1
  have e2 : avOut = aO := Option.some.inj (hao.symm.trans hao0)
  subst avOut
  have hnd' := hnd
  dsimp only [GzWitness.ownedList] at hnd'
  have htl : ∀ b, b ∈ (gw.pathBid :: (gw.msg?.toList ++ gw.in?.toList ++ gw.out?.toList ++
      GzWitness.streamOwnedList gw.stream?)) → b ≠ gw.gzBid := fun b hb e =>
    (List.nodup_cons.mp hnd').1 (by rw [← e]; simpa using hb)
  have hdwo : ∀ b ∈ dw.ownedList, b ∈ gw.ownedList := fun b hb => by
    simp [GzWitness.ownedList, hs, GzWitness.streamOwnedList, hb]
  have hgz_own : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hr2 := (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).2
  have hstr_dis : ∀ b, b ∈ gw.msg?.toList ++ gw.in?.toList ++ gw.out?.toList → b ∉ dw.ownedList := by
    intro b hb hm'
    exact (List.nodup_append.mp hr2).2.2 b hb b (by rw [hs]; exact hm') rfl
  have hout_dw : outBid ∉ dw.ownedList := hstr_dis outBid (by simp [ho])
  have hout_gz : outBid ≠ gw.gzBid := htl outBid (by simp [ho])
  have hin_dw : inBid ∉ dw.ownedList := hstr_dis inBid (by simp [hinw])
  have hin_gz : inBid ≠ gw.gzBid := htl inBid (by simp [hinw])
  have hin_out : inBid ≠ outBid := fun e => gzw_ne_in hnd hinw (b := outBid) (by simp [GzWitness.ownedList, ho]) e.symm
  have hfr : ∀ b, (m5.blocks b).isSome = true → b ≠ gw.gzBid → b ∉ dw.ownedList → b ≠ outBid →
      m6.blocks b = m5.blocks b := fun b hsm h1 h2 h3 => hfp.1 b hsm (by
    rintro (e | e | ⟨_, e⟩)
    · exact h1 e
    · exact h2 e
    · simp only [PtrBlock, Option.some.injEq] at e; exact h3 e.symm)
  have hblt := block_size_lt_2_63 outBlk
  have hoo : (Int64.ofNat outOff).toInt = (outOff : Int) := gzw_int64_ofNat_toInt (by omega)
  have hG : ∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 136 →
      readField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" fld :=
    fun fld fd hf hle => gzw_gzfield_of_por h hporG hgzb hf hle
  have hX := gzw_xfield_of_por h hporG hgzb
  have hmode' : readIntField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 := by
    unfold readIntField? at hmode ⊢; rw [hG "mode" _ (by gz_schema_field_tac) (by decide)]; exact hmode
  have hOUT : ∀ ob blk1 (oo ao xo : Nat), gw.out? = some ob → m5.blocks ob = some blk1 →
      readField? prog.tags m5 (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some (.ptr ob (Int64.ofNat oo)) →
      readNatField? prog.tags m5 (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some ao →
      xo ≤ oo → oo + ao = size → (∀ j < oo - xo, ∃ u : UInt8, blk1.bytes (xo + j) = .byte u) →
      ∃ (blk' : Block) (oo' ao' : Nat), m6.blocks ob = some blk' ∧ BlockMetaEq blk1 blk' ∧
        readField? prog.tags m6 (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some (.ptr ob (Int64.ofNat oo')) ∧
        readNatField? prog.tags m6 (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some ao' ∧
        xo ≤ oo' ∧ oo' + ao' = oo + ao ∧ (∀ j < oo' - xo, ∃ u : UInt8, blk'.bytes (xo + j) = .byte u) := by
    intro ob blk1 oo ao xo hob1 hblk1 hno1 hao1 hle1' hle2' hby1
    have f1' : outBid = ob := Option.some.inj (ho.symm.trans hob1)
    subst f1'
    have f2' : outBlk = blk1 := Option.some.inj (hob.symm.trans hblk1)
    subst f2'
    have f3' : Int64.ofNat outOff = Int64.ofNat oo := by
      have := hno.symm.trans hno1; simp only [Option.some.injEq, Val.ptr.injEq, true_and] at this; exact this
    have f4' : outOff = oo := gzw_int64_ofNat_inj_lt (by omega) (by omega) f3'
    subst f4'
    have f5' : aO = ao := Option.some.inj (hao.symm.trans hao1)
    subst f5'
    rcases Nat.lt_or_ge aO' aO with hlt | hge
    · obtain ⟨ob2, ooff, hnO, hnO', hRd, hpor, _⟩ := h22 hlt
      simp only [Val.ptr.injEq] at hnO
      obtain ⟨rfl, rfl⟩ := hnO
      obtain ⟨blk', hb', hbyt⟩ := hpor.2 outBlk hob
      obtain ⟨blk'', hb'', hms', hma, hmp, hmk, hmb⟩ := hpor.1 outBlk hob
      rw [hb'] at hb''; cases hb''
      refine ⟨blk', outOff + (aO - aO'), aO', hb', ⟨hms', hma, hmp, hmk, hmb⟩, ?_, hao', by omega, by omega,
        fun j hj => ?_⟩
      · have key : Int64.ofInt ((outOff : Int) + ((aO : Int) - (aO' : Int))) = Int64.ofNat (outOff + (aO - aO')) := by
          rw [gzw_int64_ofNat_eq_ofInt]; congr 1; omega
        rw [hno', hnO', hoo, key]
      · by_cases hj2 : xo + j < outOff
        · rw [hbyt (xo + j) (Or.inl (by rw [hoo]; omega))]; exact hby1 j (by omega)
        · obtain ⟨b3, off3, blk3, hp3, hb3, _, hby3⟩ := hRd
          simp only [Val.ptr.injEq] at hp3
          obtain ⟨rfl, rfl⟩ := hp3
          rw [hb'] at hb3; cases hb3
          have := hby3 (xo + j - outOff) (by omega)
          rw [hoo] at this
          rwa [show (outOff : Int).toNat + (xo + j - outOff) = xo + j by omega] at this
    · have e : aO' = aO := Nat.le_antisymm hle2 hge
      refine ⟨outBlk, outOff, aO, ?_, BlockMetaEq.refl _, by rw [hno', h21 e], by rw [hao', e], hle1', rfl, hby1⟩
      exact hfp.1 outBid (by rw [hob]; rfl) (by
        rintro (e' | e' | ⟨hl, _⟩)
        · exact hout_gz e'
        · exact hout_dw e'
        · omega) |>.trans hob
  have hpn := (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1
  have hp_ndw : gw.pathBid ∉ dw.ownedList := fun hm' => hpn (by simp [hs, GzWitness.streamOwnedList, hm'])
  have hp_nout : gw.pathBid ≠ outBid := fun e => hpn (by simp [ho, e])
  have hmo : ∀ mb, gw.msg? = some mb → mb ≠ outBid := fun mb hmg e => by
    subst e
    exact (gw_owned_other_ne hnd (b := mb) (by simp [ho])).2.2 hmg
  obtain ⟨nI0, aI0, hni0, hai0, hcl0⟩ := hinC rfl
  have e3 : nI0 = nI := Option.some.inj (hni0.symm.trans hni)
  have e4 : aI0 = aI := Option.some.inj (hai0.symm.trans hai)
  subst e3 e4
  have inv6 : GzStateInv prog.tags gEnv m6 gw :=
    gzwa_inv_dp inv hmode hsz hpos hdir hG hX
      (by
        obtain ⟨b', hb', s', a', p', k', _⟩ := hporG.1 gzb hgzb
        exact ⟨b', hb', k'.trans hgzk, p'.trans hgzp, by rw [s']; exact hgzsz, by rw [a']; exact hgzal⟩)
      (hfr _ (by rw [hpb]; rfl) (htl _ (.head _)) hp_ndw hp_nout)
      (fun mb hmg => by
        have hmsg' := hmsg; rw [hmg] at hmsg'
        obtain ⟨_, ⟨mblk, hmb, _⟩, _⟩ := hmsg'
        exact hfr mb (by rw [hmb]; rfl) (htl mb (by simp [hmg])) (hstr_dis mb (by simp [hmg])) (hmo mb hmg))
      (fun dw2 hst => by
        rw [hs] at hst; injection hst with hst; injection hst with hst; subst hst
        exact ⟨hinvD', by rw [hgzE]; exact hgzh, hwr' w0 hw0 hw0nz, haccI hacc, hrs'⟩)
      (fun ib blk1 hib hblk1 => by
        rw [hinw] at hib; cases hib
        rw [hin_m] at hblk1; cases hblk1
        exact ⟨inBlk, by rw [hfr inBid (by rw [hin_m]; rfl) hin_gz hin_dw hin_out]; exact hin_m, BlockMetaEq.refl _,
          nI', aI', hni', hai', gzwa_inclause_step hin_sz hcl0 hle1 h19
            (fun hl => let ⟨ib2, ioff, h4, h5, _⟩ := h20 hl; ⟨ib2, ioff, h4, h5⟩)⟩)
      (fun ob blk1 oo ao xo hob1 hblk1 hno1 hao1 hle1' hle2' hby1 => hOUT ob blk1 oo ao xo hob1 hblk1 hno1 hao1 hle1' hle2' hby1)
  have E := hLE.to_osLocalEffect
  have T3 := gzw_frozenStep_localMB ⟨hlib, inv, hmode, hfresh, hsv, hms⟩ E (fun b hb => by
      rcases htch gw.gzBid 136 dw (.ptr outBid (Int64.ofNat outOff)) aO aO' rfl hdsi hno hao hao' b hb with
        e | e | ⟨_, e⟩
      · rw [e]; exact hgz_own
      · exact hdwo b e
      · simp only [PtrBlock, Option.some.injEq] at e; rw [← e]; simp [GzWitness.ownedList, ho])
    inv6 hmode' (gzStrmMsgSafe_of_write hmode')
  have hsz_lt := readNatField?_u32_lt (gzStateLayoutOK_of_init h) rfl (by gz_schema_field_tac) rfl hsz
  refine ⟨gw, T3, fun hr => ?_⟩
  intro size' hsz' hpos' hmode2 inBid' hin' nI2 aI2 hniA haA
  have hsz6 : readNatField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" "size" = some size := by
    unfold readNatField? at hsz ⊢; rw [hG "size" _ (by gz_schema_field_tac) (by decide)]; exact hsz
  rw [hsz6] at hsz'; cases hsz'
  have hin6 : readField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr inBid 0) := by
    rw [hG "in" _ (by gz_schema_field_tac) (by decide)]; exact hin_f0
  rw [hin6] at hin'; cases hin'
  rw [hni'] at hniA; cases hniA
  rw [hai'] at haA; cases haA
  exact gzwa_restclause_step (by omega) (hr size hsz hpos hmode inBid hin_f0 nI0 aI0 hni hai) hle1 h19
    (fun hl => let ⟨ib2, ioff, h4, h5, _⟩ := h20 hl; ⟨ib2, ioff, h4, h5⟩)

end Zlib.Proof.GzwriteApi
