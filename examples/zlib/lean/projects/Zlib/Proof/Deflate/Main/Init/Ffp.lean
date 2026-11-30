import Zlib.Proof.Deflate.Main.Init.Sem

/-!
# `deflate()` — INIT_STATE tail: `FlushPendingPre` before the second `flush_pending`
(`Zlib.Proof.DeflateMainInitFfp`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- `FlushPendingPre` transports along steps that keep the out-cursor fields, `bi_valid` / `sym_next`, and every
block outside the stream and the state's own blocks. -/
theorem dm_ffpPre_transport {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m' : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hpre : FlushPendingPre prog gEnv m0 os0 m os [.ptr sb soff])
    (hlib' : LibGlobalsOk prog gEnv m0 os0 m' os)
    (htc' : TypedCell prog.tags m' (.ptr sb soff) (.structTy "z_stream_s"))
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hinv' : DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw)
    (hS : ∀ fld, fld ∈ (["total_out", "next_out", "avail_out"] : List String) →
      readField? prog.tags m' (.ptr sb soff) "z_stream_s" fld = readField? prog.tags m (.ptr sb soff) "z_stream_s" fld)
    (hB : ∀ b blk, m.blocks b = some blk → b ∉ dw.ownedList → b ≠ sb → m'.blocks b = some blk)
    (hT : ∀ fld, fld ∈ (["bi_valid", "sym_next"] : List String) →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) :
    FlushPendingPre prog gEnv m0 os0 m' os [.ptr sb soff] := by
  obtain ⟨_, sp, sb2, soff2, dw2, nO, aO, hargs, hpt, _, hinv2, ⟨to_, hto⟩, hsbo, hno, hao, hwr, hbv⟩ := hpre
  injection hargs with e1 _; subst e1
  injection hpt with e2 e3; subst e2 e3
  have e := deflateStateInv_unique_de hinv2 hinv; subst e
  refine ⟨hlib', .ptr sb soff, sb, soff, dw2, nO, aO, rfl, rfl, htc', hinv', ⟨to_, ?_⟩, hsbo,
    (hS _ (by simp)).trans hno, ?_, ?_, ?_⟩
  · unfold readNatField? at hto ⊢; rw [hS _ (by simp)]; exact hto
  · unfold readNatField? at hao ⊢; rw [hS _ (by simp)]; exact hao
  · rcases hwr with h0 | ⟨⟨b, o, blk, hp, hb, hpm, hin⟩, hdj⟩
    · exact Or.inl h0
    · subst hp
      have h1 : b ∉ dw2.ownedList := fun hm => hdj b rfl (Or.inl hm)
      have h2 : b ≠ sb := fun e => hdj b rfl (Or.inr e)
      exact Or.inr ⟨⟨b, o, blk, rfl, hB b blk hb h1 h2, hpm, hin⟩, hdj⟩
  · intro bv hb h8
    have := hbv bv (by unfold readNatField? at hb ⊢; rw [← hT _ (by simp)]; exact hb) h8
    unfold readNatField? at this ⊢; rw [hT _ (by simp)]; exact this

/-- `FlushPendingPre` again after a `flush_pending` call (with `bi_valid < 8` before it). -/
theorem dm_ffpPre_after {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m' : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64}
    (hpre : FlushPendingPre prog gEnv m0 os0 m os [.ptr sb soff])
    (hsai : StreamAccumulatorsInit prog.tags m (.ptr sb soff))
    (hbv8 : ∀ dw bv, DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv → bv < 8)
    (hfp : FrozenFlushPendingPost prog gEnv m0 os0 m os [.ptr sb soff] .void m' os) :
    FlushPendingPre prog gEnv m0 os0 m' os [.ptr sb soff] ∧ StreamAccumulatorsInit prog.tags m' (.ptr sb soff) := by
  obtain ⟨_, sp, sb2, soff2, dw, nO, aO, hargs, hpt, htc, hinv, _, hsbo, hno, hao, hwr, _⟩ := hpre
  injection hargs with e1 _; subst e1
  injection hpt with e2 e3; subst e2 e3
  obtain ⟨⟨_, _, hlib', sp4, sb4, soff4, dw4, nO3, nO4, aO3, aO4, pend, pend', bv, bv', hargs4, hpt4, hinvA, hinv4,
    hacc4, _, _, hno3, hao3, hno4, hao4', _, _, hbv3, hbv4, hbvE, _, hlenA, _, _, hlen0, hlenP, _, hfp4, _, _⟩,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hleF, _⟩ := hfp
  injection hargs4 with e3 _; subst e3; injection hpt4 with e4 e5; subst e4 e5
  have e6 := deflateStateInv_unique_de hinvA hinv; subst e6
  rw [hno] at hno3; injection hno3 with e7; subst e7
  rw [hao] at hao3; injection hao3 with e8; subst e8
  have hb8 := hbv8 _ _ hinv hbv3
  have h16 : ¬ bv = 16 := by omega
  have h8 : ¬ 8 ≤ bv := by omega
  simp only [h16, h8, ↓reduceIte, Nat.add_zero] at hbvE hlenA hlen0 hlenP hfp4
  have hsai' := hacc4 hsai
  refine ⟨⟨hlib', .ptr sb soff, sb, soff, dw4, nO4, aO4, rfl, rfl, dm_tc_le hleF htc, hinv4, hsai'.2.1, hsbo, hno4,
    hao4', ?_, fun b hb h8' => ?_⟩, hsai'⟩
  · by_cases hl : min pend aO = 0
    · have eN := hlen0 hl
      have eA : aO4 = aO := by omega
      subst eN eA
      rcases hwr with h0 | ⟨⟨b, o, blk, hp, hb, hpm, hin⟩, hdj⟩
      · exact Or.inl h0
      · subst hp
        refine Or.inr ⟨⟨b, o, blk, rfl, ?_, hpm, hin⟩, hdj⟩
        refine (hfp4.1 b (by simp [hb]) ?_).trans hb
        rintro (e | e | ⟨hf, _⟩ | ⟨hl', _⟩)
        · exact hdj b rfl (Or.inr e)
        · exact hdj b rfl (Or.inl (by rw [e]; simp [DeflateWitness.ownedList]))
        · exact hf.elim
        · exact absurd hl' (by omega)
    · obtain ⟨ob, ooff, hnOb, hnO4, _, _, hw4⟩ := hlenP (by omega)
      rcases hw4 with h0 | hw
      · exact Or.inl h0
      · refine Or.inr ⟨hw, ?_⟩
        rcases hwr with h0 | ⟨_, hdj⟩
        · exact absurd h0 (by omega)
        · intro b hb'
          rw [hnO4] at hb'
          exact hdj b (by rw [hnOb]; exact hb')
  · rw [hbv4] at hb; injection hb with hb; omega

theorem dm_lib_mut {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m' : Mem} {os : OSState}
    {b : BlockId} {lo hi : Nat} (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hmr : MemMutRange m m' b lo hi)
    (hs : (m.blocks b).isSome = true) (h0 : (m0.blocks b).isNone = true) :
    LibGlobalsOk prog gEnv m0 os0 m' os :=
  LocalEffect.to_libGlobalsOk hlib (LocalEffect.of_memMutRange (os := os) hmr hs) (fun x hx _ => ⟨fun ht => (by
    rcases ht with ⟨r, hr, h1⟩
    simp only [List.mem_singleton] at hr; subst hr; dsimp only at h1; subst h1
    rw [Option.isNone_iff_eq_none.mp h0] at hx; simp at hx), id, id⟩)

theorem dm_rf_some_nat {tags : TypeEnv} {m : Mem} {p : Val} {st fld : String} {n : Nat}
    (h : readNatField? tags m p st fld = some n) : ∃ v, readField? tags m p st fld = some v := by
  unfold readNatField? at h
  cases hr : readField? tags m p st fld with
  | none => rw [hr] at h; simp [bind, Option.bind] at h
  | some v => exact ⟨v, rfl⟩

theorem dm_ffpPre_facts {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} (hpre : FlushPendingPre prog gEnv m0 os0 m os [.ptr sb soff]) :
    TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s") ∧
    (∃ to_, readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "total_out" = some to_) ∧
    (∃ nO, readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nO) ∧
    (∃ aO, readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO) := by
  obtain ⟨_, sp, sb2, soff2, dw, nO, aO, hargs, hpt, htc, _, hto, _, hno, hao, _⟩ := hpre
  injection hargs with e1 _; subst e1
  injection hpt with e2 e3; subst e2 e3
  exact ⟨htc, hto, ⟨nO, hno⟩, ⟨aO, hao⟩⟩

theorem dmIFfpPre_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    ∀ m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9,
    DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6 →
    DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st →
    FlushPendingPre prog gEnv m0 os0 m9 os [.ptr sb soff] := by
  intro m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 E C
  have hok_d := internalStateLayoutOK_of_init h
  have tc7 := dmITc_of h m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 E C.1
  have hinv9 := dmI_inv9 h E C
  obtain ⟨_, hsbo', hne, hinv7⟩ := dmI_inv8 E C.1 C.2.1 C.2.2.1 C.2.2.2.1
  have E' := E
  obtain ⟨hpre, hx, f1, f2, hmu, hlibc, hst, hno, hao, hlf, hmut, hrd, hdw, hinv, hinv3, h4, hfc, h6, hinv5, hs42,
    hpo⟩ := E'
  obtain ⟨hd, hro, ⟨bv, hs8⟩, hm8, hm9, hst9⟩ := C
  subst hdw
  obtain ⟨hlib, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hdd, hpt, htc, hinv0, ⟨ti, hti⟩, ⟨to_, hto⟩,
    ⟨dt, hdt⟩, _, _, _, _, hsbo, hfr, hm0, _, _, _, hno0, hao0, _, hwro, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst hdw0
  have hstO : dw0.stBid ∈ dw0.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw0.pbufBid ∈ dw0.ownedList := by simp [DeflateWitness.ownedList]
  have hob : ∀ x, x ≠ dw0.stBid → m3.blocks x = m.blocks x := fun x hxn => (hmut.2.1 x hxn).trans (hmu.2 x)
  have hsbne : sb ≠ dw0.stBid := fun e => hsbo (by rw [e]; exact hstO)
  have hsbnp : sb ≠ dw0.pbufBid := fun e => hsbo (by rw [e]; exact hpbO)
  have hS := hob sb hsbne
  obtain ⟨stblk, hstb, _⟩ := hinv.owned_heap dw0.stBid hstO
  have hstc : mc.blocks dw0.stBid = some stblk := (hmu.2 _).trans hstb
  have hle3 := LocalEffect.of_memMutRange (os := os) hmut (by simp [hstc])
  have hlib3 : LibGlobalsOk prog gEnv m0 os0 m3 os := dm_lib_mut hlibc hmut (by simp [hstc]) (hfr _ hstO).1
  -- `bi_valid < 8` at `m3`
  have hbv8 : ∀ bv, readNatField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "bi_valid" = some bv → bv < 8 := by
    intro bv hbv
    obtain ⟨_, _, _, _, _, _, _, _, _, r4, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _⟩ := hpos
    obtain ⟨_, _, _, _, sn, se, _, _, _, _, bvI, _, _, _, _, _, _, _, _, r7, r8, _, _, _, _, r13, _⟩ :=
      hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hlt := hx.biValid rfl hinv r7 r8 q5 q1 r4 r13
    have heq : readField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "bi_valid" =
        readField? prog.tags m (.ptr dw0.stBid 0) "internal_state" "bi_valid" :=
      (dm_lf_rf h hmut hstc hne _ (by decide)).trans (readField?_congr_block _ (hmu.2 _))
    have hrf := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl r13
    have hnat : readNatField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "bi_valid" = some bvI.toNat := by
      unfold readNatField?; rw [heq, hrf]
      obtain ⟨k, rfl⟩ : ∃ k : Nat, bvI = k := ⟨bvI.toNat, by omega⟩
      simp [IntKind.signed, dm_toInt_small' k (by omega)]
    rw [hnat] at hbv; injection hbv with hbv; omega
  have htc3 : TypedCell prog.tags m3 (.ptr sb soff) (.structTy "z_stream_s") := by
    rcases htc with ⟨b, o, blk, hp, hb, h1, h2, h3⟩; cases hp; exact ⟨_, _, blk, rfl, hS.trans hb, h1, h2, h3⟩
  have hwr3 : aO = 0 ∨ (Writable m3 nO aO ∧ DisjointFrom nO (fun b => b ∈ dw0.ownedList ∨ b = sb)) := by
    refine hwro.imp id fun ⟨hw, hd'⟩ => ⟨?_, hd'⟩
    rcases hw with ⟨b, o, blk, rfl, hb, hp, hin⟩
    have hbne : b ≠ dw0.stBid := fun e => hd' b rfl (Or.inl (by rw [e]; exact hstO))
    exact ⟨b, o, blk, rfl, (hob b hbne).trans hb, hp, hin⟩
  have hpre3 : FlushPendingPre prog gEnv m0 os0 m3 os [.ptr sb soff] :=
    ⟨hlib3, .ptr sb soff, sb, soff, dw0, nO, aO, rfl, rfl, htc3, hinv3,
      ⟨to_, (readNatField?_congr_block _ hS).trans hto⟩, hsbo, (readField?_congr_block _ hS).trans hno0,
      (readNatField?_congr_block _ hS).trans hao0, hwr3, fun bv hbv h8 => absurd (hbv8 bv hbv) (by omega)⟩
  have hsai3 : StreamAccumulatorsInit prog.tags m3 (.ptr sb soff) := by
    obtain ⟨ad, had⟩ := hinv3.1.2.2.2.2.2.2.1
    exact ⟨⟨ti, (readNatField?_congr_block _ hS).trans hti⟩, ⟨to_, (readNatField?_congr_block _ hS).trans hto⟩,
      ⟨ad, had⟩, ⟨dt, (readIntField?_congr_block _ hS).trans hdt⟩⟩
  have hpre4 : FlushPendingPre prog gEnv m0 os0 m4 os [.ptr sb soff] := by
    rcases h4 with ⟨rfl, _⟩ | ⟨_, _, _, hfp, _⟩
    · exact hpre3
    · refine (dm_ffpPre_after hpre3 hsai3 (fun dw' bv hi hb => ?_) hfp).1
      have e := deflateStateInv_unique_de hi hinv3; subst e; exact hbv8 bv hb
  have hinv4 := dm4St_inv h4 hinv3
  obtain ⟨st4blk, hst4, _⟩ := hinv4.owned_heap dw0.stBid hstO
  have hlib4 := hpre4.1
  -- `m4 → m5`
  have k5 : LibGlobalsOk prog gEnv m0 os0 m5 os ∧
      (∀ b blk, m4.blocks b = some blk → b ≠ dw0.stBid → m5.blocks b = some blk) ∧
      (∀ fld, fld ≠ "status" → readField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" fld =
        readField? prog.tags m4 (.ptr dw0.stBid 0) "internal_state" fld) := by
    rcases h6 with rfl | ⟨_, _, hm, _⟩
    · exact ⟨hlib4, fun _ _ hb _ => hb, fun _ _ => rfl⟩
    · exact ⟨dm_lib_mut hlib4 hm (by simp [hst4]) (hfr _ hstO).1, fun b blk hb hbn => (hm.2.1 b hbn).trans hb,
        dm_st_rf h hm hst4 hne⟩
  obtain ⟨hlib5, hB5, hT5⟩ := k5
  -- `m5 → m6 → m7`
  obtain ⟨hinv6, hT6, _, hB6⟩ := dm_psm_inv hpo hinv5
  obtain ⟨_, hB7, hT7⟩ := dm_dict_inv hd hinv6
  have hlib6 : LibGlobalsOk prog gEnv m0 os0 m6 os := hpo.1.2.2.1
  have hlib7 : LibGlobalsOk prog gEnv m0 os0 m7 os := by
    rcases hd with ⟨_, rfl⟩ | ⟨_, _, _, a, b, m6', p1, p2⟩
    · exact hlib6
    · exact p2.1.2.2.1
  have hB57 : ∀ b blk, m5.blocks b = some blk → b ≠ dw0.stBid → b ≠ dw0.pbufBid → m7.blocks b = some blk :=
    fun b blk hb h1 h2 => by
      have e6 := hB6 b (by simp [hb]) h1 h2
      rw [hB7 b (by rw [e6]; simp [hb]) h1 h2, e6]; exact hb
  -- `m7 → m7' → m8 → m9`
  obtain ⟨sblk7, hsb7⟩ : ∃ blk, m7.blocks sb = some blk := by
    rcases tc7 with ⟨b, o, blk, hp, hb, _⟩; cases hp; exact ⟨blk, hb⟩
  have hsb7' : m7'.blocks sb = m7.blocks sb := hro.2.1 sb (lt_nextBlock_of_some hsb7)
  have hlib7' := LibGlobalsOk.roExt hlib7 hro
  have hlib8 := dm_lib_mut hlib7' hm8 (by rw [hsb7']; simp [hsb7]) hm0
  obtain ⟨st8blk, hst8, _⟩ := (dmI_inv8 E hd hro ⟨bv, hs8⟩ hm8).1.owned_heap dw0.stBid hstO
  have hlib9 := dm_lib_mut hlib8 hm9 (by simp [hst8]) (hfr _ hstO).1
  have tc9 : TypedCell prog.tags m9 (.ptr sb soff) (.structTy "z_stream_s") := by
    have tc7' : TypedCell prog.tags m7' (.ptr sb soff) (.structTy "z_stream_s") := by
      rcases tc7 with ⟨b, o, blk, hp, hb, h1, h2, h3⟩; cases hp; exact ⟨_, _, blk, rfl, hsb7'.trans hb, h1, h2, h3⟩
    have tc8 := dm_tc_le (LocalEffect.of_memMutRange (os := os) hm8 (by rw [hsb7']; simp [hsb7])) tc7'
    exact dm_tc_le (LocalEffect.of_memMutRange (os := os) hm9 (by simp [hst8])) tc8
  -- stream block from `m4` to `m7`
  obtain ⟨htc4, ⟨to4, hto4⟩, ⟨nO4, hno4⟩, ⟨aO4, hao4⟩⟩ := dm_ffpPre_facts hpre4
  obtain ⟨sblk4, hsb4⟩ : ∃ blk, m4.blocks sb = some blk := by
    rcases htc4 with ⟨b, o, blk, hp, hb, _⟩; cases hp; exact ⟨blk, hb⟩
  have hsb47 : m7.blocks sb = m4.blocks sb := by
    rw [hB57 sb sblk4 (hB5 sb sblk4 hsb4 hsbne) hsbne hsbnp, hsb4]
  refine dm_ffpPre_transport hpre4 hlib9 tc9 hinv4 hinv9 ?_ ?_ ?_
  · intro fld hf
    have hsome : ∃ v, readField? prog.tags m4 (.ptr sb soff) "z_stream_s" fld = some v := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact dm_rf_some_nat hto4
      · exact ⟨_, hno4⟩
      · exact dm_rf_some_nat hao4
    obtain ⟨v, hv⟩ := hsome
    have hv7 : readField? prog.tags m7 (.ptr sb soff) "z_stream_s" fld = some v :=
      (readField?_congr_block _ hsb47).trans hv
    have hf' : fld ∈ dmSVF := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp [dmSVF]
    rw [readField?_congr_block _ (hm9.2.1 sb hsbne), dm_sv_rd hs8 hf' hv7, hv]
  · intro b blk hb hbo hbs
    have hbst : b ≠ dw0.stBid := fun e => hbo (e ▸ hstO)
    have hbpb : b ≠ dw0.pbufBid := fun e => hbo (e ▸ hpbO)
    have h7 := hB57 b blk (hB5 b blk hb hbst) hbst hbpb
    rw [hm9.2.1 b hbst, hm8.2.1 b hbs, hro.2.1 b (lt_nextBlock_of_some h7)]; exact h7
  · intro fld hf
    have hfs : fld ≠ "status" := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl <;> decide
    have hfp : fld ≠ "pending" := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl <;> decide
    have hst7' : m7'.blocks dw0.stBid = m7.blocks dw0.stBid := by
      obtain ⟨b7, hb7, _⟩ := hinv7.owned_heap dw0.stBid hstO
      exact hro.2.1 _ (lt_nextBlock_of_some hb7)
    rw [dm_st_rf h hm9 hst8 hne fld hfs, readField?_congr_block _ (hm8.2.1 _ (Ne.symm hsbne)),
      readField?_congr_block _ hst7', hT7 fld hfp, hT6 fld hfp, hT5 fld hfs]

/-- The two exits of the INIT_STATE tail (all other `DMInitSem` fields are proved). -/
structure DMInitExits (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop where
  ret : ∀ m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10 m11 p,
    DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6 →
    DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st →
    FrozenFlushPendingPost prog gEnv m0 os0 m9 os [.ptr sb soff] .void m10 os →
    readNatField? prog.tags m10 (.ptr st 0) "internal_state" "pending" = some p → p ≠ 0 →
    MemMutRange m10 m11 st 76 80 →
    readField? prog.tags m11 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
    (dmIK prog gEnv m0 os0 m3 os sb soff flush st lf dw).onReturn (.int .i32 0) m11 os
  fall : ∀ m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10,
    DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6 →
    DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st →
    FrozenFlushPendingPost prog gEnv m0 os0 m9 os [.ptr sb soff] .void m10 os →
    readNatField? prog.tags m10 (.ptr st 0) "internal_state" "pending" = some 0 →
    DMGzPre prog gEnv m0 os0 m3 m10 os sb soff flush dw lf ∧ DeflateStateInv prog.tags gEnv m10 (.ptr sb soff) dw

theorem dmInitSemR_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (x : DMInitExits prog gEnv m0 os0) : DMInitSemR prog gEnv m0 os0 :=
  ⟨dmIFfpPre_of h, x.ret, x.fall⟩

end Zlib.Proof
