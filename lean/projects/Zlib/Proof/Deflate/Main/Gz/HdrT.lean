import Zlib.Proof.Deflate.Main.Gz.Top2

/-!
# `deflate()` gzip states — the header facts across a step that leaves the header blocks alone
(`Zlib.Proof.DeflateMainGzHdrT`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

theorem dmg_strlen_some {m : Mem} {b : BlockId} {o : Int64} {n : Nat} (h : m.strlenAt b o = some n) :
    (m.blocks b).isSome = true := by
  unfold Mem.strlenAt at h
  cases hb : m.blocks b with
  | none => simp [hb] at h
  | some _ => rfl

theorem dmg_hdr_tr {prog : Prog} {mA mB : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hA : dmHdr prog mA sb soff dw)
    (hsource : ∃ status, readIntField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "status" = some status ∧
      status ≠ 113 ∧ status ≠ 666)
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
  obtain ⟨owned, hd, nO, aO, hown, hgzA, hnoA, haoA, hphase⟩ := hA
  obtain ⟨status, hs, hnBusy, hnFinish⟩ := hsource
  obtain ⟨hready, hcase⟩ := hphase status hs hnBusy hnFinish
  rcases hready with rfl | ⟨htc, hdj, ⟨tv, htv⟩, ⟨tmv, htm⟩, ⟨osv, hosv⟩, ⟨hcv, hhc⟩, ⟨ep, elen, hep, hel, hepr⟩,
    ⟨np, hnp, hnpc, hnpd⟩, ⟨cp, hcp, hcpc, hcpd⟩⟩
  · exact ⟨owned, .null, nO, aO, hown, hgz.trans hgzA, hno.trans hnoA, hao.trans haoA,
      fun _ _ _ _ => ⟨Or.inl rfl, Or.inl rfl⟩⟩
  rcases hcase with h0 | ⟨hdS, hdO, hbnd⟩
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

end Zlib.Proof.DeflateMainGz
