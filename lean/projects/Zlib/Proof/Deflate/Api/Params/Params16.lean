import Zlib.Proof.Deflate.Api.Params.Params15

/-!
# `deflateParams` segment 4g, post composition (`Zlib.Proof.DeflateApiParams16`)

`dap_post_comp`: a `deflateParams` post up to the memory after S6 (`m1`), followed by a change confined to the
`internal_state`, `head` and `prev` blocks (S7–S8) that keeps the invariant, the slack, `gzhead`, `wrap` and the
`z_stream` block, is a `deflateParams` post up to the final memory.
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

theorem dap_le_freed {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (h : LocalEffect m m' os os' mr mb a f) (hf : ∀ b, ¬ f b) :
    LocalEffect m m' os os' mr mb a (fun _ => False) := by
  rcases h with ⟨hn, hos, hp, hm, _, ha⟩
  exact ⟨hn, hos, fun b hs ht hmb _ => hp b hs ht hmb (hf b), fun b blk hb ht _ => hm b blk hb ht (hf b),
    fun b hb => hb.elim, ha⟩

theorem dap_por_post {mI m m' : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (h : PreservesOutsideRange mI m b off len) (heq : m'.blocks b = m.blocks b) :
    PreservesOutsideRange mI m' b off len :=
  ⟨fun blk0 hb0 => let ⟨blk1, hb1, r⟩ := h.1 blk0 hb0; ⟨blk1, heq.trans hb1, r⟩,
   fun blk0 hb0 => let ⟨blk1, hb1, r⟩ := h.2 blk0 hb0; ⟨blk1, heq.trans hb1, r⟩⟩

theorem dap_post_comp0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {lv st r : BitVec 32} {dw : DeflateWitness}
    (hpre : DeflateParamsPre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st])
    (hpo : FrozenDeflateParamsPost prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st]
      (.int .i32 r) m1 os)
    (hinv1 : DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw)
    (heff : LocalEffect m1 m3 os os [] (fun b => b = dw.stBid ∨ b = dw.headBid ∨ b = dw.prevBid)
      (fun _ => False) (fun _ => False))
    (hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw) (hslk3 : DeflateRestSlack prog.tags m3 dw)
    (hgz : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" =
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "gzhead")
    (hwrap : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "wrap" =
      readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "wrap")
    (hlib3 : LibGlobalsOk prog gEnv m0 os0 m3 os) (r' : BitVec 32) :
    FrozenDeflateParamsPost prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st] (.int .i32 r') m3 os := by
  have hown : ∀ b, (m1.blocks b).isSome = true → b ∉ dw.ownedList → m3.blocks b = m1.blocks b := fun b hs hb =>
    heff.2.2.1 b hs (touchesBlock_nil b)
      (by rintro (rfl | rfl | rfl) <;> exact hb (by simp [DeflateWitness.ownedList])) id
  have hnew : ∀ b blk, m1.blocks b = none → m3.blocks b = some blk → blk.kind = .global ∧ blk.perm = .ro :=
    fun b blk h1 h3 => by
      obtain ⟨_, _, h⟩ := heff.2.2.2.2.2 b blk h1 h3
      rcases h with h | ⟨h, _⟩
      · exact h
      · exact h.elim
  obtain ⟨_, sp0, lv0, st0, ea, hst⟩ := hpre
  injection ea with ea1 _; subst ea1
  rcases hst with hbad | ⟨sb0, soff0, dw0, nI0, nO0, aI0, aO0, owned, hd, hpt0, htc, hinvm, _, _, _, _, _, _, _,
    hsbo, _, _, _, hni0, hai0, hno0, hao0, hrdi, hwro, _⟩
  · cases hbad
  injection hpt0 with e1 e2; subst e1 e2
  rcases hpo with ⟨⟨hos, hlib, strm, lv1, st1, r0, hargs, _, hor⟩, strm1, mr, mb, hhd, heff1, hnull, hfoot⟩
  injection hargs with eh _; subst eh
  simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
  rcases hor with ⟨hbad, _⟩ | ⟨sb', soff', dw', nI, nI', nO, nO', aI, aI', aO, aO', e, hinv0, hinv', hacc,
    hgz', hwr', hni, hai, hno, hao, hni', hai', hno', hao', hle1, hle2, h19, h20, h21, h22, hpor, hfp, hspp,
    hnhl, _⟩
  · cases hbad
  injection e with e1 e2; subst e1 e2
  have e3 := deflateStateInv_unique_de hinv' hinv1; subst e3
  have e4 := deflateStateInv_unique_de hinvm hinv0; subst e4
  have eI : nI = nI0 := Option.some.inj (hni.symm.trans hni0)
  have eAI : aI = aI0 := Option.some.inj (hai.symm.trans hai0)
  have eO : nO = nO0 := Option.some.inj (hno.symm.trans hno0)
  have eAO : aO = aO0 := Option.some.inj (hao.symm.trans hao0)
  subst eI eAI eO eAO
  obtain ⟨_, _, sblk, hpt, hsbm, _⟩ := htc; cases hpt
  obtain ⟨sblk1, hsb1, _⟩ := hpor.1 sblk hsbm
  have hS3 : m3.blocks sb = m1.blocks sb := hown sb (by simp [hsb1]) hsbo
  have rS : ∀ fld, readField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hS3
  have rN : ∀ fld, readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readNatField?_congr_block _ hS3
  have hrd3 : ∀ p n b, PtrBlock p = some b → b ∉ dw0.ownedList → Readable m1 p n → Readable m3 p n := by
    rintro p n b hpb hb ⟨b1, o1, blk1, rfl, hb1, hin, hby⟩
    simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
    exact ⟨b1, o1, blk1, rfl, (hown b1 (by simp [hb1]) hb).trans hb1, hin, hby⟩
  have hwr3 : ∀ p n b, PtrBlock p = some b → b ∉ dw0.ownedList → Writable m1 p n → Writable m3 p n := by
    rintro p n b hpb hb ⟨b1, o1, blk1, rfl, hb1, hp, hin⟩
    simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
    exact ⟨b1, o1, blk1, rfl, (hown b1 (by simp [hb1]) hb).trans hb1, hp, hin⟩
  have hleT := (heff1.trans heff)
  have hle3 : LocalEffect m m3 os os mr
      (fun b => mb b ∨ (b = dw0.stBid ∨ b = dw0.headBid ∨ b = dw0.prevBid)) (fun _ => False) (fun _ => False) := by
    have h1 := dap_le_freed hleT (fun b hb => by rcases hb with h | ⟨h, _⟩ <;> exact h.elim)
    refine LocalEffect.mono (fun b i hi => by simpa using hi) (fun b hb => by simpa using hb)
      (fun b hb => ?_) (fun b hb => by rcases hb with ⟨h, _⟩ | h <;> exact h.elim) h1
    rcases hb with h | h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact h.elim
  refine ⟨⟨hos, hlib3, .ptr sb soff, lv, st, r', rfl, rfl, Or.inr ⟨sb, soff, dw0, nI, nI', nO, nO', aI, aI', aO,
    aO', rfl, hinv0, hinv3, fun ha => (hacc ha).congr_block hS3, hgz.trans hgz',
    fun w0 hw0 hne => (hwr' w0 hw0 hne).imp fun w ⟨a, b⟩ => ⟨hwrap.trans a, b⟩,
    hni, hai, hno, hao, (rS _).trans hni', (rN _).trans hai', (rS _).trans hno', (rN _).trans hao',
    hle1, hle2, h19, ?_, h21, ?_, dap_por_post hpor hS3, ?_, ?_, ?_, hslk3⟩⟩,
    .ptr sb soff, mr, (fun b => mb b ∨ (b = dw0.stBid ∨ b = dw0.headBid ∨ b = dw0.prevBid)), rfl, hle3,
    fun hc => Val.noConfusion hc, ?_⟩
  · intro hl
    obtain ⟨ib, ioff, a, b, c⟩ := h20 hl
    refine ⟨ib, ioff, a, b, c.imp id fun hr => ?_⟩
    rcases hrdi with h0 | ⟨_, hdj⟩
    · omega
    exact hrd3 _ _ ib (by rw [b]; rfl) (fun hm => hdj ib (by rw [a]; rfl) (Or.inl hm)) hr
  · intro hl
    obtain ⟨ob, ooff, a, b, c, d, e⟩ := h22 hl
    rcases hwro with h0 | ⟨⟨b0, o0, blk0, hp0, hb0, _⟩, hdj⟩
    · omega
    have hob : ob ∉ dw0.ownedList := fun hm => hdj ob (by rw [a]; rfl) (Or.inl hm)
    rw [a] at hp0; injection hp0 with e5 _; subst e5
    obtain ⟨blk1, hb1, _⟩ := d.1 blk0 hb0
    refine ⟨ob, ooff, a, b, hrd3 _ _ ob (by rw [a]; rfl) hob c,
      dap_por_post d (hown ob (by simp [hb1]) hob), e.imp id fun hw => hwr3 _ _ ob (by rw [b]; rfl) hob hw⟩
  · refine ⟨fun b hs hnS => ?_, fun b blk hn h3 hnS => ?_⟩
    · have hb1 := hfp.1 b hs hnS
      have hnown : b ∉ dw0.ownedList := fun hm => hnS (Or.inr (Or.inl hm))
      rw [← hb1]; exact hown b (by rw [hb1]; exact hs) hnown
    · cases hb1 : m1.blocks b with
      | none => exact hnew b blk hb1 h3
      | some blk1 =>
        have hnown : b ∉ dw0.ownedList := fun hm => hnS (Or.inr (Or.inl hm))
        have := (hown b (by simp [hb1]) hnown).symm.trans h3
        rw [hb1] at this; injection this with this; subst this
        exact hfp.2 b blk1 hn hb1 hnS
  · refine ⟨Nat.le_trans hspp.1 heff.1, fun b blk hb hk => ?_⟩
    obtain ⟨h1, blk', hb', hk'⟩ := hspp.2 b blk hb hk
    have hnown : b ∉ dw0.ownedList := fun hm => by
      obtain ⟨blk2, hb2, hk2, _⟩ := hinvm.owned_heap b hm
      rw [hb] at hb2; injection hb2 with hb2; subst hb2; rw [hk] at hk2; cases hk2
    have h31 := hown b (by simp [hb']) hnown
    exact ⟨fun hn => h31.trans (h1 hn), blk', h31.trans hb', hk'⟩
  · intro b blk h3 hk
    cases hb1 : m1.blocks b with
    | none =>
      have := (hnew b blk hb1 h3).1; rw [hk] at this; cases this
    | some blk1 =>
      by_cases hm : b ∈ dw0.ownedList
      · exact Or.inr hm
      · have := (hown b (by simp [hb1]) hm).symm.trans h3
        rw [hb1] at this; injection this with this; subst this
        exact hnhl b blk1 hb1 hk
  · intro sb2 soff2 dw2 nO2 aO2 aO2' hp2 hinv2 hno2 hao2 hao2' b hb
    injection hp2 with e1 e2; subst e1 e2
    have e5 := deflateStateInv_unique_de hinv2 hinvm; subst e5
    rcases hb with ht | hm | hm
    · exact hfoot _ _ dw2 nO2 aO2 aO2' rfl hinv2 hno2 hao2 ((rN _).symm.trans hao2') b (Or.inl ht)
    · exact hfoot _ _ dw2 nO2 aO2 aO2' rfl hinv2 hno2 hao2 ((rN _).symm.trans hao2') b (Or.inr hm)
    · right; left; rcases hm with rfl | rfl | rfl <;> simp [DeflateWitness.ownedList]

/-- The `errno` block is not an owned (heap) block of the deflate state. -/
theorem dap_errno_ne_owned {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {strm : Val} {dw : DeflateWitness} (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hinv : DeflateStateInv prog.tags gEnv m strm dw) {b : BlockId} (hb : b ∈ dw.ownedList) :
    b ≠ os.errnoBlk := by
  intro he
  subst he
  obtain ⟨blk, h1, hk, _⟩ := hinv.owned_heap _ hb
  obtain ⟨e, h2, _, _, _, hk2⟩ := hlib.2.2.errnoValid
  rw [h1] at h2; cases h2; rw [hk] at hk2; cases hk2

/-- `dap_post_comp0` for `DapPostE`: the change `m1 → m3` touches only owned blocks, never the errno block. -/
theorem dap_post_comp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {lv st r : BitVec 32} {dw : DeflateWitness}
    (hpre : DeflateParamsPre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st])
    (hpo : DapPostE prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st]
      (.int .i32 r) m1 os)
    (hinv1 : DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw)
    (heff : LocalEffect m1 m3 os os [] (fun b => b = dw.stBid ∨ b = dw.headBid ∨ b = dw.prevBid)
      (fun _ => False) (fun _ => False))
    (hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw) (hslk3 : DeflateRestSlack prog.tags m3 dw)
    (hgz : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" =
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "gzhead")
    (hwrap : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "wrap" =
      readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "wrap")
    (hlib3 : LibGlobalsOk prog gEnv m0 os0 m3 os) (r' : BitVec 32) :
    DapPostE prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st] (.int .i32 r') m3 os := by
  refine ⟨dap_post_comp0 hpre hpo.1 hinv1 heff hinv3 hslk3 hgz hwrap hlib3 r', fun he => ?_⟩
  have hlib1 : LibGlobalsOk prog gEnv m0 os0 m1 os := hpo.1.1.2.1
  have hne : ∀ b ∈ dw.ownedList, b ≠ os.errnoBlk := fun b hb => dap_errno_ne_owned hlib1 hinv1 hb
  refine ErrnoReadable.of_osLocalEffect (hpo.2 he) (LocalEffect.to_osLocalEffect heff) (touchesBlock_nil _)
    ?_ id (fun _ => rfl)
  rintro (h | h | h)
  · exact hne _ (by simp [DeflateWitness.ownedList]) h.symm
  · exact hne _ (by simp [DeflateWitness.ownedList]) h.symm
  · exact hne _ (by simp [DeflateWitness.ownedList]) h.symm

end Zlib.Proof.DeflateApiParams
