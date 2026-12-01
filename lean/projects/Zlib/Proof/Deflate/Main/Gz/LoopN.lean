import Zlib.Proof.Deflate.Main.Gz.LoopM

/-!
# `deflate()` NAME / COMMENT — the header facts across `flush_pending` (`Zlib.Proof.DeflateMainGzLoopN`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

theorem dmg_hdrNB_out {prog : Prog} {mA mB : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hA : dmgHdrNB prog mA sb soff dw)
    (hgz : readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "gzhead" =
      readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "gzhead")
    {nO' : Val} {aO' : Nat}
    (hno : readField? prog.tags mB (.ptr sb soff) "z_stream_s" "next_out" = some nO')
    (hao : readNatField? prog.tags mB (.ptr sb soff) "z_stream_s" "avail_out" = some aO')
    (hrel : ∀ nO aO, readField? prog.tags mA (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags mA (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      aO' = 0 ∨ (aO ≠ 0 ∧ ∀ b, PtrBlock nO' = some b → PtrBlock nO = some b))
    (hblk : ∀ (owned : BlockSet) b, (∀ x ∈ dw.ownedList, owned x) → ¬ owned b → b ≠ sb →
      (∀ nO aO, readField? prog.tags mA (.ptr sb soff) "z_stream_s" "next_out" = some nO →
        readNatField? prog.tags mA (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO = 0 ∨ PtrBlock nO ≠ some b) →
      (mA.blocks b).isSome = true → mB.blocks b = mA.blocks b) :
    dmgHdrNB prog mB sb soff dw := by
  obtain ⟨owned, hd, nO, aO, hown, hgzA, hready, hnoA, haoA, hcase⟩ := hA
  rcases hready with rfl | ⟨htc, hdj, ⟨tv, htv⟩, ⟨tmv, htm⟩, ⟨osv, hosv⟩, ⟨hcv, hhc⟩, ⟨ep, elen, hep, hel, hepr⟩,
    ⟨np, hnp, hnpc, hnpd⟩, ⟨cp, hcp, hcpc, hcpd⟩⟩
  · exact ⟨owned, .null, nO', aO', hown, hgz.trans hgzA, Or.inl rfl, hno, hao, Or.inl rfl⟩
  rcases hcase with h0 | ⟨hdS, hdO⟩
  · subst h0; rcases htc with ⟨_, _, _, hp, _⟩; cases hp
  obtain ⟨hb, ho, rfl⟩ : ∃ hb ho, hd = .ptr hb ho := by
    rcases htc with ⟨b, o, _, hp, _⟩; exact ⟨b, o, hp⟩
  have hoc : ∀ (x : Val) b, PtrBlock x = some b → (aO = 0 ∨ PtrDisjoint x nO) →
      ∀ nO2 aO2, readField? prog.tags mA (.ptr sb soff) "z_stream_s" "next_out" = some nO2 →
        readNatField? prog.tags mA (.ptr sb soff) "z_stream_s" "avail_out" = some aO2 → aO2 = 0 ∨ PtrBlock nO2 ≠ some b := by
    intro x b hx hdx nO2 aO2 h1 h2
    rw [hnoA] at h1; rw [haoA] at h2
    injection h1 with e1; injection h2 with e2; subst e1 e2
    rcases hdx with h0 | hdx
    · exact Or.inl h0
    · exact Or.inr (hdx b hx)
  have hbS : hb ≠ sb := fun e => hdS.1 hb rfl (by rw [e]; rfl)
  have hbO : ¬ owned hb := hdj hb rfl
  have hHB : mB.blocks hb = mA.blocks hb := hblk owned hb hown hbO hbS
    (hoc _ hb rfl (hdO.imp id (fun d => d.1))) (by
    rcases htc with ⟨b, o, blk, hp, hb', _⟩; cases hp; simp [hb'])
  have rF : ∀ fld, readField? prog.tags mB (.ptr hb ho) "gz_header_s" fld =
      readField? prog.tags mA (.ptr hb ho) "gz_header_s" fld := fun _ => readField?_congr_block _ hHB
  have rN : ∀ fld, readNatField? prog.tags mB (.ptr hb ho) "gz_header_s" fld =
      readNatField? prog.tags mA (.ptr hb ho) "gz_header_s" fld := fun _ => readNatField?_congr_block _ hHB
  have hcs : ∀ p, (p = .null ∨ CString mA p) → DisjointFrom p owned →
      PtrDisjoint p (.ptr sb soff) → (aO = 0 ∨ PtrDisjoint p nO) → (p = .null ∨ CString mB p) := by
    intro p hpc hpd hps hpo
    rcases hpc with h0 | ⟨b, o, len, rfl, hl⟩
    · exact Or.inl h0
    · refine Or.inr ⟨b, o, len, rfl, strlenAt_congr_block (hblk owned b hown (hpd b rfl) ?_
        (hoc _ b rfl hpo) (dmg_strlen_some hl)) hl⟩
      exact fun e => hps b rfl (by rw [e]; rfl)
  refine ⟨owned, .ptr hb ho, nO', aO', hown, hgz.trans hgzA, Or.inr ⟨?_, hdj, ⟨tv, (rF _).trans htv⟩,
    ⟨tmv, (rF _).trans htm⟩, ⟨osv, (rF _).trans hosv⟩, ⟨hcv, (rF _).trans hhc⟩,
    ⟨ep, elen, (rF _).trans hep, fun hne => (rN _).trans (hel hne), ?_⟩, ⟨np, (rF _).trans hnp,
      hcs np hnpc hnpd (hdS.2.2.1 np hnp) (hdO.imp id (fun d => d.2.2.1 np hnp)), hnpd⟩,
    ⟨cp, (rF _).trans hcp, hcs cp hcpc hcpd (hdS.2.2.2 cp hcp) (hdO.imp id (fun d => d.2.2.2 cp hcp)), hcpd⟩⟩,
    hno, hao, Or.inr ⟨?_, ?_⟩⟩
  · rcases htc with ⟨b, o, blk, hp, hb', h1', h2', h3'⟩; cases hp; exact ⟨_, _, blk, rfl, hHB.trans hb', h1', h2', h3'⟩
  · rcases hepr with h0 | ⟨hr, hd'⟩
    · exact Or.inl h0
    · refine Or.inr ⟨?_, hd'⟩
      rcases hr with ⟨b, o, blk, hp, hb', hin, hby⟩
      subst hp
      exact ⟨b, o, blk, rfl, (hblk owned b hown (hd' b rfl) (fun e => hdS.2.1 _ hep b rfl (by rw [e]; rfl))
        (hoc _ b rfl (hdO.imp id (fun d => d.2.1 _ hep))) (by simp [hb'])).trans hb', hin, hby⟩
  · exact ⟨fun b hb' => hdS.1 b hb', fun ep' h => hdS.2.1 ep' ((rF _).symm.trans h),
      fun np' h => hdS.2.2.1 np' ((rF _).symm.trans h), fun cp' h => hdS.2.2.2 cp' ((rF _).symm.trans h)⟩
  · rcases hrel nO aO hnoA haoA with h0 | ⟨haO, hsub⟩
    · exact Or.inl h0
    rcases hdO with h0 | ⟨d1, d2, d3, d4⟩
    · exact absurd h0 haO
    have pd : ∀ x : Val, PtrDisjoint x nO → PtrDisjoint x nO' :=
      fun x hx b hb hb' => hx b hb (hsub b hb')
    exact Or.inr ⟨pd _ d1, fun ep' h => pd _ (d2 ep' ((rF _).symm.trans h)),
      fun np' h => pd _ (d3 np' ((rF _).symm.trans h)), fun cp' h => pd _ (d4 cp' ((rF _).symm.trans h))⟩

end Zlib.Proof.DeflateMainGz
