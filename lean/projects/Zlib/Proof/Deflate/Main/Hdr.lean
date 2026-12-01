import Zlib.Proof.Deflate.Main.Boundary

/-!
# `deflate()` — transport of the gzip-header facts `dmHdr` (`Zlib.Proof.DeflateMainHdr`)

`dm_hdr_transport`: `dmHdr` survives a step that keeps every block outside the state's own blocks, the stream
block and (when `avail_out ≠ 0`) the output block, keeps `gzhead` / `gzindex`, and changes `status` at most to
`BUSY_STATE`.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

theorem dm_strlen_some {m : Mem} {b : BlockId} {off : Int64} {n : Nat} (h : m.strlenAt b off = some n) :
    (m.blocks b).isSome = true := by
  unfold Mem.strlenAt at h
  cases hb : m.blocks b with
  | none => simp [hb] at h
  | some _ => rfl

theorem dm_tc_some {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {ty : CTy}
    (h : TypedCell tags m (.ptr b off) ty) : (m.blocks b).isSome = true := by
  obtain ⟨b', off', blk, e, hb, _⟩ := h
  injection e with e1 _; subst e1; simp [hb]

theorem dm_tc_blk {tags : TypeEnv} {m m' : Mem} {p : Val} {ty : CTy}
    (hB : ∀ x, PtrBlock p = some x → (m.blocks x).isSome = true → m'.blocks x = m.blocks x)
    (h : TypedCell tags m p ty) : TypedCell tags m' p ty := by
  obtain ⟨b, off, blk, rfl, hb, h1, h2, h3⟩ := h
  exact ⟨b, off, blk, rfl, (hB b rfl (by simp [hb])).trans hb, h1, h2, h3⟩

theorem dm_rd_blk {m m' : Mem} {p : Val} {n : Nat}
    (hB : ∀ x, PtrBlock p = some x → (m.blocks x).isSome = true → m'.blocks x = m.blocks x)
    (h : Readable m p n) : Readable m' p n := by
  obtain ⟨b, off, blk, rfl, hb, h1, h2⟩ := h
  exact ⟨b, off, blk, rfl, (hB b rfl (by simp [hb])).trans hb, h1, h2⟩

theorem dm_ocs_blk {m m' : Mem} {p : Val}
    (hB : ∀ x, PtrBlock p = some x → (m.blocks x).isSome = true → m'.blocks x = m.blocks x)
    (h : OptCString m p) : OptCString m' p := by
  rcases h with h | ⟨b, off, len, rfl, hs⟩
  · exact Or.inl h
  · exact Or.inr ⟨b, off, len, rfl, by rw [strlenAt_of_blocks_eq (hB b rfl (dm_strlen_some hs))]; exact hs⟩

theorem dm_hdr_transport {prog : Prog} {m m' : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hH : dmHdr prog m sb soff dw)
    (hgz : readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "gzhead" =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzhead")
    (hgi : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "gzindex" =
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzindex")
    (hst : ∀ s, readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "status" = some s →
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" = some s ∨ s = 113)
    (hno : ∀ nO, readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      ∃ nO', readField? prog.tags m' (.ptr sb soff) "z_stream_s" "next_out" = some nO' ∧ PtrBlock nO' = PtrBlock nO)
    (hao : ∀ aO, readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      ∃ aO', readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' ∧ (aO' = 0 ∨ aO ≠ 0))
    (hB : ∀ x, (m.blocks x).isSome = true → x ∉ dw.ownedList → x ≠ sb →
      (∀ aO nO, readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
        readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nO → aO ≠ 0 → PtrBlock nO ≠ some x) →
      m'.blocks x = m.blocks x) :
    dmHdr prog m' sb soff dw := by
  obtain ⟨owned, hd, nO, aO, hown, hgzm, hnom, haom, hphase⟩ := hH
  obtain ⟨nO', hno', hpb⟩ := hno nO hnom
  obtain ⟨aO', hao', haoc⟩ := hao aO haom
  refine ⟨owned, hd, nO', aO', hown, hgz.trans hgzm, hno', hao', ?_⟩
  intro status hs hnBusy hnFinish
  have hsold : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" = some status := by
    rcases hst status hs with h | h
    · exact h
    · exact False.elim (hnBusy h)
  obtain ⟨hready, hdis⟩ := hphase status hsold hnBusy hnFinish
  constructor
  · rcases hdis with rfl | ⟨hdS, hdO, _⟩
    · exact Or.inl rfl
    rcases hready with h0 | ⟨htc, hdj, ⟨v1, r1⟩, ⟨v2, r2⟩, ⟨v3, r3⟩, ⟨v4, r4⟩, ⟨ep, elen, hep, helen, hepr⟩,
      ⟨np, hnp, hnpC, hnpd⟩, ⟨cp, hcp, hcpC, hcpd⟩⟩
    · exact Or.inl h0
    -- every header block is kept
    have keep : ∀ q x, PtrBlock q = some x → (m.blocks x).isSome = true → DisjointFrom q owned →
        PtrDisjoint q (.ptr sb soff) → (aO = 0 ∨ PtrDisjoint q nO) → m'.blocks x = m.blocks x := by
      intro q x hq hsm hdq hps hpo
      refine hB x hsm (fun hm => hdq x hq (hown x hm)) (fun e => hps x hq (by rw [e]; rfl)) ?_
      intro a n ha hn ha0
      rw [haom] at ha; injection ha with ha; subst ha
      rw [hnom] at hn; injection hn with hn; subst hn
      rcases hpo with h0 | hpo
      · exact absurd h0 ha0
      · exact hpo x hq
    obtain ⟨hb, hoff, rfl⟩ : ∃ hb hoff, hd = .ptr hb hoff := by
      obtain ⟨b, off, _, e, _⟩ := htc; exact ⟨b, off, e⟩
    have hHB : m'.blocks hb = m.blocks hb :=
      keep (.ptr hb hoff) hb rfl (dm_tc_some htc) hdj hdS.1 (hdO.imp id fun h => h.1)
    have rf : ∀ fld, readField? prog.tags m' (.ptr hb hoff) "gz_header_s" fld =
        readField? prog.tags m (.ptr hb hoff) "gz_header_s" fld := fun _ => readField?_congr_block _ hHB
    have rn : ∀ fld, readNatField? prog.tags m' (.ptr hb hoff) "gz_header_s" fld =
        readNatField? prog.tags m (.ptr hb hoff) "gz_header_s" fld := fun _ => readNatField?_congr_block _ hHB
    refine Or.inr ⟨dm_tc_blk (fun x hx _ => by cases hx; exact hHB) htc, hdj, ⟨v1, (rf _).trans r1⟩,
      ⟨v2, (rf _).trans r2⟩, ⟨v3, (rf _).trans r3⟩, ⟨v4, (rf _).trans r4⟩,
      ⟨ep, elen, (rf _).trans hep, fun hne => (rn _).trans (helen hne), ?_⟩, ⟨np, (rf _).trans hnp, ?_, hnpd⟩,
      ⟨cp, (rf _).trans hcp, ?_, hcpd⟩⟩
    · rcases hepr with h0 | ⟨hr, hd'⟩
      · exact Or.inl h0
      · exact Or.inr ⟨dm_rd_blk (fun x hx hs => keep ep x hx hs hd' (hdS.2.1 ep hep)
          (hdO.imp id fun h => h.2.1 ep hep)) hr, hd'⟩
    · exact dm_ocs_blk (fun x hx hs => keep np x hx hs hnpd (hdS.2.2.1 np hnp) (hdO.imp id fun h => h.2.2.1 np hnp)) hnpC
    · exact dm_ocs_blk (fun x hx hs => keep cp x hx hs hcpd (hdS.2.2.2 cp hcp) (hdO.imp id fun h => h.2.2.2 cp hcp)) hcpC
  · rcases hdis with h0 | ⟨hdS, hdO, hgi'⟩
    · exact Or.inl h0
    rcases hready with h0 | hready'
    · exact Or.inl h0
    have hready : Zlib.Spec.DeflateHeaderReady prog.tags owned m hd := Or.inr hready'
    right
    obtain ⟨hb, hoff, rfl⟩ : ∃ hb hoff, hd = .ptr hb hoff := by
      obtain ⟨b, off, _, e, _⟩ := hready'.1; exact ⟨b, off, e⟩
    have hdj : DisjointFrom (.ptr hb hoff) owned := by
      rcases hready with h0 | ⟨_, hdj, _⟩
      · cases h0
      · exact hdj
    have hHB : m'.blocks hb = m.blocks hb := by
      refine hB hb (dm_tc_some hready'.1) (fun hm => hdj hb rfl (hown hb hm)) (fun e => hdS.1 hb rfl (by rw [e]; rfl)) ?_
      intro a n ha hn ha0
      rw [haom] at ha; injection ha with ha; subst ha
      rw [hnom] at hn; injection hn with hn; subst hn
      rcases hdO with h0 | hdO
      · exact absurd h0 ha0
      · exact hdO.1 hb rfl
    have rf : ∀ fld, readField? prog.tags m' (.ptr hb hoff) "gz_header_s" fld =
        readField? prog.tags m (.ptr hb hoff) "gz_header_s" fld := fun _ => readField?_congr_block _ hHB
    have rn : ∀ fld, readNatField? prog.tags m' (.ptr hb hoff) "gz_header_s" fld =
        readNatField? prog.tags m (.ptr hb hoff) "gz_header_s" fld := fun _ => readNatField?_congr_block _ hHB
    have hdis' : ∀ q, HeaderDisjoint prog.tags m (.ptr hb hoff) q → HeaderDisjoint prog.tags m' (.ptr hb hoff) q :=
      fun q h => ⟨h.1, fun ep hep => h.2.1 ep ((rf _).symm.trans hep), fun np hnp => h.2.2.1 np ((rf _).symm.trans hnp),
        fun cp hcp => h.2.2.2 cp ((rf _).symm.trans hcp)⟩
    refine ⟨hdis' _ hdS, ?_, ?_⟩
    · rcases haoc with h0 | ha0
      · exact Or.inl h0
      · rcases hdO with h0 | hdO
        · exact absurd h0 ha0
        · right
          have h' := hdis' _ hdO
          refine ⟨fun b hb' => by rw [hpb]; exact h'.1 b hb', fun ep hep b hb' => by rw [hpb]; exact h'.2.1 ep hep b hb',
            fun np hnp b hb' => by rw [hpb]; exact h'.2.2.1 np hnp b hb',
            fun cp hcp b hb' => by rw [hpb]; exact h'.2.2.2 cp hcp b hb'⟩
    · intro s gzidx hs hg
      rcases hst s hs with hs' | rfl
      · obtain ⟨c1, c2, c3⟩ := hgi' s gzidx hs' (hgi.symm.trans hg)
        refine ⟨fun h69 elen he => c1 h69 elen ((rn _).symm.trans he),
          fun h73 np nb noff nlen hnp hnpe hl => c2 h73 np nb noff nlen ((rf _).symm.trans hnp) hnpe ?_,
          fun h91 cp cb coff clen hcp hcpe hl => c3 h91 cp cb coff clen ((rf _).symm.trans hcp) hcpe ?_⟩
        · subst hnpe
          rcases hready with h0 | ⟨_, _, _, _, _, _, _, ⟨np', hnp', hnpC', hnpd⟩, _⟩
          · cases h0
          · rw [(rf _).symm.trans hnp] at hnp'; injection hnp' with e; subst e
            have hsm : (m.blocks nb).isSome = true := by
              rcases hnpC' with h0 | ⟨b, off, len, e, hs⟩
              · cases h0
              · injection e with e1 _; subst e1; exact dm_strlen_some hs
            rw [← strlenAt_of_blocks_eq (m1 := m) (m2 := m')
              (hB nb hsm (fun hm => hnpd nb rfl (hown nb hm)) (fun e => hdS.2.2.1 _ ((rf _).symm.trans hnp) nb rfl
                (by rw [e]; rfl)) (fun a n ha hn ha0 => by
                rw [haom] at ha; injection ha with ha; subst ha
                rw [hnom] at hn; injection hn with hn; subst hn
                rcases hdO with h0 | hdO
                · exact absurd h0 ha0
                · exact hdO.2.2.1 _ ((rf _).symm.trans hnp) nb rfl))]
            exact hl
        · subst hcpe
          rcases hready with h0 | ⟨_, _, _, _, _, _, _, _, ⟨cp', hcp', hcpC', hcpd⟩⟩
          · cases h0
          · rw [(rf _).symm.trans hcp] at hcp'; injection hcp' with e; subst e
            have hsm : (m.blocks cb).isSome = true := by
              rcases hcpC' with h0 | ⟨b, off, len, e, hs⟩
              · cases h0
              · injection e with e1 _; subst e1; exact dm_strlen_some hs
            rw [← strlenAt_of_blocks_eq (m1 := m) (m2 := m')
              (hB cb hsm (fun hm => hcpd cb rfl (hown cb hm)) (fun e => hdS.2.2.2 _ ((rf _).symm.trans hcp) cb rfl
                (by rw [e]; rfl)) (fun a n ha hn ha0 => by
                rw [haom] at ha; injection ha with ha; subst ha
                rw [hnom] at hn; injection hn with hn; subst hn
                rcases hdO with h0 | hdO
                · exact absurd h0 ha0
                · exact hdO.2.2.2 _ ((rf _).symm.trans hcp) cb rfl))]
            exact hl
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-- `dm_hdr_transport` together with the transport of the Z9 clauses (`dmGzIdx`). -/
theorem dm_hdr_transport2 {prog : Prog} {m m' : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hH : dmHdr prog m sb soff dw)
    (hgz : readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "gzhead" =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzhead")
    (hgi : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "gzindex" =
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzindex")
    (hst : ∀ s, readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "status" = some s →
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" = some s ∨ s = 113)
    (hno : ∀ nO, readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      ∃ nO', readField? prog.tags m' (.ptr sb soff) "z_stream_s" "next_out" = some nO' ∧ PtrBlock nO' = PtrBlock nO)
    (hao : ∀ aO, readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      ∃ aO', readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' ∧ (aO' = 0 ∨ aO ≠ 0))
    (hB : ∀ x, (m.blocks x).isSome = true → x ∉ dw.ownedList → x ≠ sb →
      (∀ aO nO, readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
        readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nO → aO ≠ 0 → PtrBlock nO ≠ some x) →
      m'.blocks x = m.blocks x) :
    dmHdr prog m' sb soff dw ∧ (dmGzIdx prog m dw → dmGzIdx prog m' dw) := by
  refine ⟨dm_hdr_transport hH hgz hgi hst hno hao hB, fun hz => ?_⟩
  obtain ⟨owned, hd, nO, aO, hown, hgzm, hnom, haom, hphase⟩ := hH
  intro status gzidx hd' hs hg hgd
  rw [hgz, hgzm] at hgd; injection hgd with hgd; subst hgd
  rcases hst status hs with hs0 | h113
  · rw [hgi] at hg
    obtain ⟨z1, z2⟩ := hz status gzidx hd hs0 hg hgzm
    by_cases hp : status = 69 ∨ status = 73
    · have hnBusy : status ≠ 113 := by omega
      have hnFinish : status ≠ 666 := by omega
      obtain ⟨hready, hdis⟩ := hphase status hs0 hnBusy hnFinish
      rcases hdis with rfl | ⟨hdS, hdO, _⟩
      · exact ⟨fun _ h => by simp [readField?] at h, fun _ h => by simp [readField?] at h⟩
      rcases hready with h0 | hready'
      · subst h0; exact ⟨fun _ h => by simp [readField?] at h, fun _ h => by simp [readField?] at h⟩
      obtain ⟨hb, hoff, rfl⟩ : ∃ hb hoff, hd = .ptr hb hoff := by
        obtain ⟨b, off, _, e, _⟩ := hready'.1; exact ⟨b, off, e⟩
      have hdj : DisjointFrom (.ptr hb hoff) owned := hready'.2.1
      have hHB : m'.blocks hb = m.blocks hb := by
        refine hB hb (dm_tc_some hready'.1) (fun hm => hdj hb rfl (hown hb hm)) (fun e => hdS.1 hb rfl (by rw [e]; rfl)) ?_
        intro a n ha hn ha0
        rw [haom] at ha; injection ha with ha; subst ha
        rw [hnom] at hn; injection hn with hn; subst hn
        rcases hdO with h0 | hdO
        · exact absurd h0 ha0
        · exact hdO.1 hb rfl
      have rf : ∀ fld, readField? prog.tags m' (.ptr hb hoff) "gz_header_s" fld =
          readField? prog.tags m (.ptr hb hoff) "gz_header_s" fld := fun _ => readField?_congr_block _ hHB
      exact ⟨fun h69 he => z1 h69 ((rf _).symm.trans he), fun h73 he => z2 h73 ((rf _).symm.trans he)⟩
    · exact ⟨fun h => False.elim (hp (Or.inl h)), fun h => False.elim (hp (Or.inr h))⟩
  · subst h113; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-- The Z9 clauses at the entry, from the frozen `DeflatePre`. -/
theorem dm_gzidx_of_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (hpre : DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush])
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw) : dmGzIdx prog m dw := by
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hd, hpt, _, hinv0, _, _, _, hown, hgz, hphase,
    _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have e := deflateStateInv_unique_de hinv0 hinv; subst e
  intro status gzidx hd' hs hg hgd
  rw [hgz] at hgd; injection hgd with hgd; subst hgd
  rcases hphase with ⟨s, hstatus, hphase⟩ | ⟨hhr, hgzc⟩
  · rw [hs] at hstatus; injection hstatus with heq; subst heq
    rcases hphase with h | h <;> subst h <;>
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  rcases hgzc with rfl | ⟨_, _, hc⟩
  · exact ⟨fun _ h => by simp [readField?] at h, fun _ h => by simp [readField?] at h⟩
  obtain ⟨_, _, _, z1, z2⟩ := hc status gzidx hs hg
  exact ⟨z1, z2⟩

theorem dm_hdr_of_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (hpre : DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush])
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw) : dmHdr prog m sb soff dw := by
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hd, hpt, _, hinv0, _, _, _, hown, hgz, hphase,
    _, _, _, _, _, _, hno, hao, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have e := deflateStateInv_unique_de hinv0 hinv; subst e
  refine ⟨owned, hd, nO, aO, hown, hgz, hno, hao, ?_⟩
  intro status hs hnBusy hnFinish
  rcases hphase with ⟨s, hstatus, hphase⟩ | ⟨hhr, hgzc⟩
  · rw [hs] at hstatus; injection hstatus with heq; subst heq
    rcases hphase with h | h
    · exact False.elim (hnBusy h)
    · exact False.elim (hnFinish h)
  · exact ⟨hhr, hgzc.imp id (fun ⟨a, b, c⟩ =>
      ⟨a, b, fun s g h1 h2 => let ⟨x, y, z, _, _⟩ := c s g h1 h2; ⟨x, y, z⟩⟩)⟩

theorem dm_lex_same {tags : TypeEnv} {m3 m5 : Mem} {dw : DeflateWitness} {aI : Nat} {fl : Int}
    (hN : ∀ fld, fld ≠ "status" → readNatField? tags m5 (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? tags m3 (.ptr dw.stBid 0) "internal_state" fld)
    (hI : ∀ fld, fld ≠ "status" → readIntField? tags m5 (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? tags m3 (.ptr dw.stBid 0) "internal_state" fld)
    (hs : readIntField? tags m5 (.ptr dw.stBid 0) "internal_state" "status" =
        readIntField? tags m3 (.ptr dw.stBid 0) "internal_state" "status" ∨
      (readIntField? tags m3 (.ptr dw.stBid 0) "internal_state" "status" = some 42 ∧
        readIntField? tags m5 (.ptr dw.stBid 0) "internal_state" "status" = some 113)) :
    dmLex3Le (deflateEmitTuple tags m5 dw aI fl) (deflateEmitTuple tags m3 dw aI fl) := by
  have hr : ∀ w, deflatePhaseRank ((readIntField? tags m5 (.ptr dw.stBid 0) "internal_state" "status").getD 0) w ≤
      deflatePhaseRank ((readIntField? tags m3 (.ptr dw.stBid 0) "internal_state" "status").getD 0) w := by
    intro w
    rcases hs with e | ⟨e1, e2⟩
    · rw [e]; exact Nat.le_refl _
    · rw [e1, e2]; simp [deflatePhaseRank]
  unfold dmLex3Le deflateEmitTuple
  simp only [hN "lookahead" (by decide), hN "match_available" (by decide), hI "level" (by decide),
    hN "strstart" (by decide), hI "block_start" (by decide), hN "sym_next" (by decide), hI "wrap" (by decide)]
  right
  exact ⟨trivial, Or.inr ⟨trivial, hr _⟩⟩

end Zlib.Proof
