import Zlib.Proof.GzwriteCompDeflPre
import Zlib.Proof.GzwriteI64

/-! # The loop invariant after `ret = deflate(strm, flush)` (`Zlib.Proof.GzwriteCompDeflStep`)

`gzw_cli_deflStep`: a `deflate` call that does not return `Z_STREAM_ERROR` keeps `GzwCLI`: the deflate witness
stays (the new deflate state inside the gz invariant), the output window advances inside `state->out`
(`x.next ≤ next_out`, `next_out + avail_out = out + size`, the produced bytes initialized), input is consumed from
the front (`next_in − in + avail_in` unchanged), and the frame / step compose with the invariant's step. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_readable_keep {m m' : Mem} {p : Val} {n : Nat} {P : BlockId → Prop}
    (hfr : ∀ b, (m.blocks b).isSome = true → ¬ P b → m'.blocks b = m.blocks b) (hd : DisjointFrom p P)
    (hr : Readable m p n) : Readable m' p n := by
  obtain ⟨b, off, blk, hp, hb, hin, hby⟩ := hr
  exact ⟨b, off, blk, hp, (hfr b (by rw [hb]; rfl) (hd b (by rw [hp]; rfl))).trans hb, hin, hby⟩

theorem gzw_cli_deflStep {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {gz : BlockId} {flush : BitVec 32} {mm : Mem} {osm : OSState} {mp : Mem} {osp : OSState}
    {r : BitVec 32} {m' : Mem} {os' : OSState}
    (hli : GzwCLI prog gEnv m0 os0 gz flush mm osm mp osp)
    (hpo : DeflatePostW prog gEnv m0 os0 mp osp [.ptr gz 136, .int .i32 flush] (.int .i32 r) m' os') :
    GzwCLI prog gEnv m0 os0 gz flush mm osm m' os' := by
  obtain ⟨hf0, hf5, gwM, gwY, sz, hgM, hgY, hpM, T2, hinY, hibY, hszmm, hsz, h8, hinF, hrel, hpos, hfl, hdir, hrd, hrds⟩ := hli
  subst hgY
  have inv := T2.1.2.2.2.2.2.1
  have hmode := T2.1.2.2.2.2.2.2.1
  have hfresh := T2.1.2.2.2.2.2.2.2.1
  have hnd := inv.1
  have inv0 := inv
  obtain ⟨_, ⟨gzb, hgzb, hgzk, hgzp, hgzsz, hgzal⟩, ⟨plen, ⟨pblk, hpb, _⟩, _⟩, hmsg, mode, fd, size, want, direct,
    again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := inv0
  have hss : size = sz := Option.some.inj (f3.symm.trans hsz)
  have hm : mode = 31153 := by rw [f1] at hmode; exact Option.some.inj hmode
  have hd0' : direct = 0 := by rw [f5] at hdir; exact Option.some.inj hdir
  obtain ⟨_, _, inBid, inBlk, hinw, hin_m, _, _, _, _, hin_f, _, _, hD⟩ := b15 ⟨by omega, hm⟩
  obtain ⟨outBid, dw, outBlk, xOff, outOff, avOut, ho, hs, hob, hok, hop, hosz, _, hof, hdsi, hgzh, ⟨w0, hw0, hw0nz⟩,
    hacc, hxn, hno, hao, hxo, hoa, _, hrs⟩ := hD hd0'
  -- the deflate post
  obtain ⟨⟨hos', _, strm, fl, r', hargs, hret, hor⟩, strmPtr, mr, mb, hhead, hLE, _, htch⟩ := hpo.1
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨rfl, hfl'⟩ := hargs
  cases hfl'
  subst hos'
  simp only [List.head?_cons, Option.some.injEq] at hhead
  subst hhead
  rcases hor with ⟨hnull, _⟩ | ⟨sb, soff, dw', nI, nI', nO, nO', aI, aI', aO, aO', wrap0, hd0, hstr, hinvD, hinvD',
      haccI, hwrap, hgz, hgz', hwr', hni, hai, hno0, hao0, hni', hai', hno', hao', hle1, hle2, h19, h20, h21, h22,
      _, _, _, _, _, hporG, hfp, _, _, hrs'⟩
  · cases hnull
  cases hstr
  have edw : dw' = dw := gzw_dw_unique0 hinvD.1 hdsi.1 (by
    have h1 := hinvD.1.2.2.1; have h2 := hdsi.1.2.2.1; rw [h1] at h2; exact (Val.ptr.inj (Option.some.inj h2)).1)
  subst dw'
  have e1 : Val.ptr outBid (Int64.ofNat outOff) = nO := Option.some.inj (hno.symm.trans hno0)
  subst e1
  have e2 : avOut = aO := Option.some.inj (hao.symm.trans hao0)
  subst avOut
  have hhd0 : hd0 = .null := Option.some.inj (hgz.symm.trans hgzh)
  subst hhd0
  have hnd' := hnd
  dsimp only [GzWitness.ownedList] at hnd'
  have htl : ∀ b, b ∈ (gwY.pathBid :: (gwY.msg?.toList ++ gwY.in?.toList ++ gwY.out?.toList ++
      GzWitness.streamOwnedList gwY.stream?)) → b ≠ gwY.gzBid := fun b hb e =>
    (List.nodup_cons.mp hnd').1 (by rw [← e]; simpa using hb)
  have hdwo : ∀ b ∈ dw.ownedList, b ∈ gwY.ownedList := fun b hb => by
    simp [GzWitness.ownedList, hs, GzWitness.streamOwnedList, hb]
  have hgz_own : gwY.gzBid ∈ gwY.ownedList := by simp [GzWitness.ownedList]
  have hr2 := (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).2
  have hstr_dis : ∀ b, b ∈ gwY.msg?.toList ++ gwY.in?.toList ++ gwY.out?.toList → b ∉ dw.ownedList := by
    intro b hb hm
    exact (List.nodup_append.mp hr2).2.2 b hb b (by rw [hs]; exact hm) rfl
  have hout_dw : outBid ∉ dw.ownedList := hstr_dis outBid (by simp [ho])
  have hout_gz : outBid ≠ gwY.gzBid := htl outBid (by simp [ho])
  have hin_dw : inBid ∉ dw.ownedList := hstr_dis inBid (by simp [hinw])
  have hin_gz : inBid ≠ gwY.gzBid := htl inBid (by simp [hinw])
  have hin_out : inBid ≠ outBid := fun e => gzw_ne_in hnd hinw (b := outBid) (by simp [GzWitness.ownedList, ho]) e.symm
  have hfr : ∀ b, (mp.blocks b).isSome = true → b ≠ gwY.gzBid → b ∉ dw.ownedList → b ≠ outBid →
      m'.blocks b = mp.blocks b := fun b hsm h1 h2 h3 => hfp.1 b hsm (by
    rintro (e | e | ⟨_, e⟩)
    · exact h1 e
    · exact h2 e
    · simp only [PtrBlock, Option.some.injEq] at e; exact h3 e.symm)
  have hblt := block_size_lt_2_63 outBlk
  have hoo : (Int64.ofNat outOff).toInt = (outOff : Int) := gzw_int64_ofNat_toInt (by omega)
  have hG : ∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 136 →
      readField? prog.tags m' (.ptr gwY.gzBid 0) "gz_state" fld = readField? prog.tags mp (.ptr gwY.gzBid 0) "gz_state" fld :=
    fun fld fd hf hle => gzw_gzfield_of_por h hporG hgzb hf hle
  have hX := gzw_xfield_of_por h hporG hgzb
  have hmode' : readIntField? prog.tags m' (.ptr gwY.gzBid 0) "gz_state" "mode" = some 31153 := by
    unfold readIntField? at hmode ⊢; rw [hG "mode" _ (by gz_schema_field_tac) (by decide)]; exact hmode
  -- the out window after the call
  have hOUT : ∀ ob blk1 (xo oo ao : Nat), gwY.out? = some ob → mp.blocks ob = some blk1 →
      readField? prog.tags mp (.ptr gwY.gzBid 136) "z_stream_s" "next_out" = some (.ptr ob (Int64.ofNat oo)) →
      readNatField? prog.tags mp (.ptr gwY.gzBid 136) "z_stream_s" "avail_out" = some ao →
      xo ≤ oo → oo + ao = sz → (∀ j < oo - xo, ∃ u : UInt8, blk1.bytes (xo + j) = .byte u) →
      ∃ (blk' : Block) (oo' ao' : Nat), m'.blocks ob = some blk' ∧ BlockMetaEq blk1 blk' ∧
        readField? prog.tags m' (.ptr gwY.gzBid 136) "z_stream_s" "next_out" = some (.ptr ob (Int64.ofNat oo')) ∧
        readNatField? prog.tags m' (.ptr gwY.gzBid 136) "z_stream_s" "avail_out" = some ao' ∧
        xo ≤ oo' ∧ oo' + ao' = sz ∧ (∀ j < oo' - xo, ∃ u : UInt8, blk'.bytes (xo + j) = .byte u) := by
    intro ob blk1 xo oo ao hob1 hblk1 hno1 hao1 hle1' hle2' hby1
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
      obtain ⟨blk'', hb'', hms, hma, hmp, hmk, hmb⟩ := hpor.1 outBlk hob
      rw [hb'] at hb''; cases hb''
      refine ⟨blk', outOff + (aO - aO'), aO', hb', ⟨hms, hma, hmp, hmk, hmb⟩, ?_, hao', by omega, by omega,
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
      refine ⟨outBlk, outOff, aO, ?_, BlockMetaEq.refl _, by rw [hno', h21 e], by rw [hao', e], hle1', hle2', hby1⟩
      exact hfp.1 outBid (by rw [hob]; rfl) (by
        rintro (e' | e' | ⟨hl, _⟩)
        · exact hout_gz e'
        · exact hout_dw e'
        · omega) |>.trans hob
  have hpn := (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1
  have hp_ndw : gwY.pathBid ∉ dw.ownedList := fun hm' => hpn (by simp [hs, GzWitness.streamOwnedList, hm'])
  have hp_nout : gwY.pathBid ≠ outBid := fun e => hpn (by simp [ho, e])
  have hmo : ∀ mb, gwY.msg? = some mb → mb ≠ outBid := fun mb hmg e => by
    subst e
    exact (gw_owned_other_ne hnd (b := mb) (by simp [ho])).2.2 hmg
  have hrst := b12 hm
  obtain ⟨rv0, hrv0⟩ := hrst
  have inv' : GzStateInvBase true true false prog.tags gEnv m' gwY :=
    gzwInv_transfer_defl (cI' := false) inv hmode hsz (by omega) hin_f
      (fun fld fd hf _ hle _ _ => hG fld fd hf hle)
      (fun fld hf => hX fld (hf.elim Or.inl (fun h => Or.inr (Or.inl h))))
      (fun s p hs' hp => ⟨s, p, by
          unfold readIntField? at hs' ⊢; rw [hG "skip" _ (by gz_schema_field_tac) (by decide)]; exact hs',
        by unfold readIntField? at hp ⊢; rw [hX "pos" (Or.inr (Or.inr rfl))]; exact hp, rfl,
        gzw_skip_nonneg inv s hs', Int.le_refl _⟩)
      (fun dw2 hst => by
        rw [hs] at hst; injection hst with hst; injection hst with hst; subst hst
        have hwe : wrap0 = w0 := Option.some.inj (hwrap.symm.trans hw0)
        subst hwe
        exact ⟨hinvD', hgz', hwr' hw0nz, haccI hacc, hrs'⟩)
      hOUT
      (by
        obtain ⟨b', hb', s', a', p', k', _⟩ := hporG.1 gzb hgzb
        exact ⟨b', hb', k'.trans hgzk, p'.trans hgzp, by rw [s']; exact hgzsz, by rw [a']; exact hgzal⟩)
      (hfr _ (by rw [hpb]; rfl) (htl _ (.head _)) hp_ndw hp_nout)
      (fun mb hmg => by
        have hmsg' := hmsg; rw [hmg] at hmsg'
        obtain ⟨_, ⟨mblk, hmb, _⟩, _⟩ := hmsg'
        exact hfr mb (by rw [hmb]; rfl) (htl mb (by simp [hmg])) (hstr_dis mb (by simp [hmg])) (hmo mb hmg))
      (fun blk1 hb1 => ⟨blk1, by rw [hfr inBid (by rw [hb1]; rfl) hin_gz hin_dw hin_out]; exact hb1,
        BlockMetaEq.refl _, fun h => by cases h⟩)
      ⟨rv0, by unfold readIntField? at hrv0 ⊢; rw [hG "reset" _ (by gz_schema_field_tac) (by decide)]; exact hrv0⟩
  have E := hLE.to_osLocalEffect
  have T3 := gzw_frozenStep_localMB (gzw_pre_of_post T2.1) E (fun b hb => by
      rcases htch gwY.gzBid 136 dw (.ptr outBid (Int64.ofNat outOff)) aO aO' rfl hdsi hno hao hao' b hb with
        e | e | ⟨_, e⟩
      · rw [e]; exact hgz_own
      · exact hdwo b e
      · simp only [PtrBlock, Option.some.injEq] at e; rw [← e]; simp [GzWitness.ownedList, ho])
    inv' hmode' (gzStrmMsgSafe_of_write hmode')
  have T := gzw_frozenStepPost_trans T2 T3
  have hD3 : ∀ b, (mp.blocks b).isSome = true →
      ¬ (b = gwY.gzBid ∨ b = os0.errnoBlk ∨ gwY.out? = some b ∨ b ∈ GzWitness.streamOwnedList gwY.stream? ∨
        gwY.msg? = some b) →
      m'.blocks b = mp.blocks b := fun b hsm hn =>
    hfr b hsm (fun e => hn (Or.inl e)) (fun e => hn (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hs]; exact e))))))
      (fun e => hn (Or.inr (Or.inr (Or.inl (by rw [ho, e])))))
  obtain ⟨_, hrdc⟩ := hrd
  refine ⟨hf0, hf5, gwM, gwY, sz, hgM, rfl, hpM, T, hinY, fun ib hi => ?_, hszmm, ?_, h8, ?_,
    fun nI0 aI0 hni0 hai0 => ?_, ?_, fun fld hf => ?_, ?_, ⟨⟨nI', aI', hni', hai'⟩, fun nI2 aI2 h1 h2 => ?_⟩, fun nI3 aI3 h1 h2 => ?_⟩
  · have hiY : gwY.in? = some ib := hinY.trans hi
    rw [hinw] at hiY; cases hiY
    exact (hfr inBid (by rw [hin_m]; rfl) hin_gz hin_dw hin_out).trans (hibY inBid hi)
  · unfold readNatField? at hsz ⊢; rw [hG "size" _ (by gz_schema_field_tac) (by decide)]; exact hsz
  · rw [hG "in" _ (by gz_schema_field_tac) (by decide)]; exact hinF
  · obtain ⟨nI1, aI1, hni1, hai1, hle, heq, hlt⟩ := hrel nI0 aI0 hni0 hai0
    have e3 : nI1 = nI := Option.some.inj (hni1.symm.trans hni)
    have e4 : aI1 = aI := Option.some.inj (hai1.symm.trans hai)
    subst e3 e4
    refine ⟨nI', aI', hni', hai', by omega, fun e => ?_, fun hl => ?_⟩
    · have ea : aI1 = aI0 := by omega
      rw [h19 (by omega), heq ea]
    · have hdisj : aI' < aI1 → DisjointFrom nI1
          (fun b => b = gwY.gzBid ∨ b = os0.errnoBlk ∨ gwY.out? = some b ∨ b ∈ GzWitness.streamOwnedList gwY.stream? ∨
            gwY.msg? = some b) ∧
          Readable mp nI1 aI1 := fun hl2 => by
        rcases hrdc nI1 aI1 hni1 hai1 with h0 | ⟨hR, hDj⟩
        · omega
        · exact ⟨hDj, hR⟩
      by_cases hc : aI1 < aI0
      · obtain ⟨ib, ioff, hh1, hib, hh2, hh3⟩ := hlt hc
        rcases Nat.lt_or_ge aI' aI1 with hl2 | hge
        · obtain ⟨ib2, ioff2, h4, h5, h6⟩ := h20 hl2
          rw [hh2] at h4; simp only [Val.ptr.injEq] at h4; obtain ⟨rfl, rfl⟩ := h4
          refine ⟨ib, ioff, hh1, hib, ?_, h6⟩
          rw [h5, gzw_i64_ofInt_add]; congr 2; omega
        · have ea : aI' = aI1 := Nat.le_antisymm hle1 hge
          refine ⟨ib, ioff, hh1, hib, by rw [h19 ea, hh2, ea], ?_⟩
          rcases hh3 with h0 | hR
          · exact Or.inl (by omega)
          · rw [h19 ea, ea]
            rcases hrdc nI1 aI1 hni1 hai1 with h0' | ⟨_, hDj⟩
            · exact Or.inl (by omega)
            · exact Or.inr (gzw_readable_keep hD3 hDj hR)
      · have ea : aI1 = aI0 := by omega
        have hl2 : aI' < aI1 := by omega
        obtain ⟨ib2, ioff2, h4, h5, h6⟩ := h20 hl2
        obtain ⟨hDj, _⟩ := hdisj hl2
        have hb2 := hDj ib2 (by rw [h4]; rfl)
        refine ⟨ib2, ioff2, by rw [← heq ea]; exact h4, ⟨fun e => hb2 (Or.inl e), fun e => hb2 (Or.inr (Or.inl e))⟩,
          by rw [h5]; congr 3; omega, h6⟩
  · unfold readIntField?; rw [hX "pos" (Or.inr (Or.inr rfl))]; exact hpos
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;>
      exact (hG _ _ (by gz_schema_field_tac) (by decide)).trans (hfl _ (by simp))
  · unfold readIntField? at hdir ⊢; rw [hG "direct" _ (by gz_schema_field_tac) (by decide)]; exact hdir
  · rw [hni'] at h1; cases h1
    rw [hai'] at h2; cases h2
    by_cases hz : aI' = 0
    · exact Or.inl hz
    · right
      rcases hrdc nI aI hni hai with h0 | ⟨hR, hDj⟩
      · omega
      · rcases Nat.lt_or_ge aI' aI with hl2 | hge
        · obtain ⟨ib2, ioff2, h4, h5, h6⟩ := h20 hl2
          rcases h6 with h0 | hR'
          · exact absurd h0 hz
          · refine ⟨hR', fun b hb => ?_⟩
            rw [h5] at hb; simp only [PtrBlock, Option.some.injEq] at hb; subst hb
            exact hDj ib2 (by rw [h4]; rfl)
        · have ea : aI' = aI := Nat.le_antisymm hle1 hge
          rw [h19 ea, ea]
          exact ⟨gzw_readable_keep hD3 hDj hR, hDj⟩
  · rw [hni'] at h1; cases h1
    rw [hai'] at h2; cases h2
    rcases hrds nI aI hni hai with h0 | hS
    · exact Or.inl (by omega)
    · right; intro b hb
      rcases Nat.lt_or_ge aI' aI with hl2 | hge
      · obtain ⟨ib2, ioff2, h4, h5, _⟩ := h20 hl2
        rw [h5] at hb; simp only [PtrBlock, Option.some.injEq] at hb; subst hb
        exact hS ib2 (by rw [h4]; rfl)
      · rw [h19 (Nat.le_antisymm hle1 hge)] at hb; exact hS b hb

theorem gzw_cl_deflStep {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) :
    GzwCLDeflStepHyp prog gEnv m0 os0 :=
  fun _ _ _ _ _ _ _ _ _ _ hli _ _ _ hpo _ => gzw_cli_deflStep h hli hpo

/-- **`gz_comp` against `GzCompPostC`**: remaining the pending-output segment `HF` (a+b), the `Z_STREAM_ERROR`
exit `HE` (part of d), and the two `deflate` facts. -/
noncomputable def gzCompSpec10 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (hLFO : GzwLFOHyp prog gEnv m0 os0) (hFin : GzwFinHyp prog gEnv m0 os0)
    (HF : GzwCLFlushHyp prog gEnv m0 os0 (gzwCompCfgC prog gEnv m0 os0 hLFO)
      (gzCompSpecs h userExt (gzInitSpecC h userExt hInit2) D R).toContracts)
    (HE : GzwCLCorruptHyp prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0) :=
  gzCompSpec9 h userExt hInit2 D R hLFO hFin HF (gzw_cl_defl h (gzw_cl_deflPre h) HE (gzw_cl_deflStep h) _ _)

end Zlib.Proof
