import Zlib.Proof.Deflate.Main.Init.Ffp
import Zlib.Proof.Deflate.Main.Lift
import Zlib.Proof.Deflate.Main.Hdr

/-!
# `deflate()` — INIT_STATE tail: the frame from `m5` to `m9` (`Zlib.Proof.DeflateMainInitFrame`)

From the memory `m5` (INIT_STATE entry) to `m9` (after `status = BUSY_STATE`, before the second `flush_pending`)
only the state block, `pending_buf` and the `adler` field of the stream change (plus read-only global blocks
created by the `adler32` call).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem dm_le_trans0 {m1 m2 m3 : Mem} {os : OSState} {mr1 mr2 : List (BlockId × Nat × Nat)} {mb1 mb2 : BlockId → Prop}
    (h1 : LocalEffect m1 m2 os os mr1 mb1 (fun _ => False) (fun _ => False))
    (h2 : LocalEffect m2 m3 os os mr2 mb2 (fun _ => False) (fun _ => False)) :
    LocalEffect m1 m3 os os (mr1 ++ mr2) (fun b => mb1 b ∨ mb2 b) (fun _ => False) (fun _ => False) :=
  dm_le_norm (h1.trans h2) (fun b => by simp) (fun b hb => by simp at hb) (fun b => by simp)

/-- Shrink a local effect to the blocks a `FramePreserved` allows. -/
theorem dm_le_shrink {m m' : Mem} {os : OSState} {mr : List (BlockId × Nat × Nat)} {mb S : BlockId → Prop}
    (L : LocalEffect m m' os os mr mb (fun _ => False) (fun _ => False)) (F : FramePreserved m m' S) :
    LocalEffect m m' os os [] S (fun _ => False) (fun _ => False) := by
  rcases L with ⟨hn, hos, hp, hm, _, hal⟩
  refine ⟨hn, hos, fun b hs _ hnS _ => F.1 b hs hnS, fun b blk hb hS _ => ?_, fun _ hf => hf.elim, hal⟩
  have hS' : S b := by
    rcases hS with ⟨r, hr, _⟩ | hS
    · cases hr
    · exact hS
  by_cases hT : TouchesBlock mr b ∨ mb b
  · obtain ⟨blk', h1, h2, _⟩ := hm b blk hb hT id
    exact ⟨blk', h1, h2, fun hn' => absurd hS' hn'⟩
  · have e := hp b (by simp [hb]) (fun h => hT (Or.inl h)) (fun h => hT (Or.inr h)) id
    exact ⟨blk, e.trans hb, BlockMetaEq.refl _, fun hn' => absurd hS' hn'⟩

/-- The local effect of a `putShortMSB` call, footprint `{state, pending_buf}`. -/
theorem dm_psm_le {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m' : Mem} {os : OSState}
    {v : BitVec IntKind.u32.bits} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hpo : FrozenPutShortMSBPost prog gEnv m0 os0 m os [.ptr dw.stBid 0, .int .u32 v] .void m' os)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw) :
    LocalEffect m m' os os [] (fun b => b = dw.stBid ∨ b = dw.pbufBid) (fun _ => False) (fun _ => False) := by
  obtain ⟨⟨_, _, _, sPtr', bval', strmPtr', dw', pend', hargs', hsp', hinvA, _, _, _, _, hfp, _⟩, dwp, _, L⟩ := hpo
  injection hargs' with e3 _; subst e3
  injection hsp' with e4 _
  have hs1 := dm_inv_strm hinv
  have hs2 := dm_inv_strm hinvA
  rw [← e4] at hs2
  rw [hs1] at hs2; injection hs2 with e5; subst e5
  have e6 := deflateStateInv_unique_de hinv hinvA; subst e6
  exact dm_le_shrink L hfp

theorem dm_sb_some {prog : Prog} {gEnv : Env} {m : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (h : StructLayoutOK prog.tags zStreamSchema) (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw) :
    (m.blocks sb).isSome = true := by
  obtain ⟨ad, had⟩ := hinv.1.2.2.2.2.2.2.1
  obtain ⟨_, hrv⟩ := readVal_u64_of_readNatField?_dw h rfl (by deflate_schema_field_tac) rfl had
  exact dm_blk_of_readVal_int rfl hrv

/-- The frame of the INIT_STATE tail before the second `flush_pending`. -/
theorem dmI_frame {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId}
    {lf : Int} {dw : DeflateWitness} {m4 m5 : Mem} {hv : BitVec IntKind.u32.bits} {m6 m7 m7' m8 m9 : Mem}
    (E : DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6)
    (C : DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st) :
    (∀ x, (m5.blocks x).isSome = true → x ≠ dw.stBid → x ≠ dw.pbufBid → x ≠ sb → m9.blocks x = m5.blocks x) ∧
    (∀ fld v, fld ∈ dmSVF → readField? prog.tags m5 (.ptr sb soff) "z_stream_s" fld = some v →
      readField? prog.tags m9 (.ptr sb soff) "z_stream_s" fld = some v) ∧
    (∀ fld, fld ≠ "pending" → fld ≠ "status" → readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld) ∧
    (∃ mr mb, LocalEffect m5 m9 os os mr mb (fun _ => False) (fun _ => False) ∧
      ∀ b, (TouchesBlock mr b ∨ mb b) → b = sb ∨ b = dw.stBid ∨ b = dw.pbufBid) ∧
    DeflateStateInv prog.tags gEnv m9 (.ptr sb soff) dw := by
  have hok_s := zStreamLayoutOK_of_init h
  have hinv9 := dmI_inv9 h E C
  obtain ⟨_, hsbo, hne, _⟩ := dmI_inv8 E C.1 C.2.1 C.2.2.1 C.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hdw, _, _, _, _, _, hinv5, _, hpo⟩ := E
  obtain ⟨hd, hro, ⟨bv, hs8⟩, hm8, hm9, _⟩ := C
  subst hdw
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbne : sb ≠ dw.stBid := fun e => hsbo (by rw [e]; exact hstO)
  have hsbnp : sb ≠ dw.pbufBid := fun e => hsbo (by rw [e]; exact hpbO)
  obtain ⟨hinv6, hT6, _, hB6⟩ := dm_psm_inv hpo hinv5
  obtain ⟨hinv7, hB7, hT7⟩ := dm_dict_inv hd hinv6
  obtain ⟨b7, hb7, _⟩ := hinv7.owned_heap dw.stBid hstO
  have hst7' : m7'.blocks dw.stBid = m7.blocks dw.stBid := hro.2.1 _ (lt_nextBlock_of_some hb7)
  obtain ⟨st8blk, hst8, _⟩ := (dm_inv8 hinv7 hsbo hro hs8 hm8).owned_heap dw.stBid hstO
  have hB57 : ∀ x, (m5.blocks x).isSome = true → x ≠ dw.stBid → x ≠ dw.pbufBid → m7.blocks x = m5.blocks x :=
    fun x hx h1 h2 => by
      have e6 := hB6 x hx h1 h2
      rw [hB7 x (by rw [e6]; exact hx) h1 h2, e6]
  have hsb5 := dm_sb_some hok_s hinv5
  have hsb75 : m7.blocks sb = m5.blocks sb := hB57 sb hsb5 hsbne hsbnp
  refine ⟨fun x hx h1 h2 h3 => ?_, fun fld v hf hv => ?_, fun fld h1 h2 => ?_, ?_, hinv9⟩
  · have e7 := hB57 x hx h1 h2
    rw [hm9.2.1 x h1, hm8.2.1 x h3, hro.2.1 x (by
      obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp hx
      exact lt_nextBlock_of_some (e7.trans hblk)), e7]
  · rw [readField?_congr_block _ (hm9.2.1 sb hsbne)]
    exact dm_sv_rd hs8 hf ((readField?_congr_block _ hsb75).trans hv)
  · rw [dm_st_rf h hm9 hst8 hne fld h2, readField?_congr_block _ (hm8.2.1 _ (Ne.symm hsbne)),
      readField?_congr_block _ hst7', hT7 fld h1, hT6 fld h1]
  · have L1 := dm_psm_le hpo hinv5
    have L2 : ∃ mb2, LocalEffect m6 m7 os os [] mb2 (fun _ => False) (fun _ => False) ∧
        ∀ b, mb2 b → b = dw.stBid ∨ b = dw.pbufBid := by
      rcases hd with ⟨_, rfl⟩ | ⟨_, _, _, a, b, m6', p1, p2⟩
      · exact ⟨fun _ => False, LocalEffect.refl _ _, fun _ hf => hf.elim⟩
      · have i6' := (dm_psm_inv p1 hinv6).1
        refine ⟨_, dm_le_trans0 (dm_psm_le p1 hinv6) (dm_psm_le p2 i6'), fun b hb => ?_⟩
        rcases hb with hb | hb <;> exact hb
    obtain ⟨mb2, L2, hf2⟩ := L2
    have hsb7 := dm_sb_some hok_s hinv7
    have hsb7' : (m7'.blocks sb).isSome = true := by
      obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp hsb7
      rw [hro.2.1 sb (lt_nextBlock_of_some hblk), hblk]; rfl
    have L45 := dm_le_trans0 (dm_le_trans0 (dm_le_trans0 (dm_le_trans0 L1 L2) (LocalEffect.of_roExt (os := os) hro))
      (LocalEffect.of_memMutRange (os := os) hm8 hsb7'))
      (LocalEffect.of_memMutRange (os := os) hm9 (by simp [hst8]))
    refine ⟨_, _, L45, fun b hb => ?_⟩
    rcases hb with ⟨r, hr, e⟩ | hb
    · simp only [List.append_nil, List.nil_append, List.mem_append, List.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact Or.inl e.symm
      · exact Or.inr (Or.inl e.symm)
    · rcases hb with (((hb | hb) | hb) | hb) | hb
      · exact Or.inr hb
      · exact Or.inr (hf2 b hb)
      · exact hb.elim
      · exact hb.elim
      · exact hb.elim

/-- `pending` grows over the INIT_STATE header bytes. -/
theorem dmI_pend9 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId}
    {lf : Int} {dw : DeflateWitness} {m4 m5 : Mem} {hv : BitVec IntKind.u32.bits} {m6 m7 m7' m8 m9 : Mem}
    (E : DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6)
    (C : DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st) {p : Nat}
    (hp : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "pending" = some p) :
    ∃ q, readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "pending" = some q ∧ p < q := by
  obtain ⟨_, hsbo, hne, hinv7⟩ := dmI_inv8 E C.1 C.2.1 C.2.2.1 C.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hdw, _, _, _, _, _, hinv5, _, hpo⟩ := E
  obtain ⟨hd, hro, ⟨bv, hs8⟩, hm8, hm9, _⟩ := C
  subst hdw
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbne : sb ≠ dw.stBid := fun e => hsbo (by rw [e]; exact hstO)
  obtain ⟨hinv6, _, hP6, _⟩ := dm_psm_inv hpo hinv5
  have hp6 := hP6 p hp
  have k7 : ∃ q, readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "pending" = some q ∧ p < q := by
    rcases hd with ⟨_, rfl⟩ | ⟨_, _, _, a, b, m6', p1, p2⟩
    · exact ⟨_, hp6, by omega⟩
    · obtain ⟨i1, _, P1, _⟩ := dm_psm_inv p1 hinv6
      obtain ⟨_, _, P2, _⟩ := dm_psm_inv p2 i1
      exact ⟨_, P2 _ (P1 _ hp6), by omega⟩
  obtain ⟨q, hq, hpq⟩ := k7
  obtain ⟨b7, hb7, _⟩ := hinv7.owned_heap dw.stBid hstO
  have hst7' : m7'.blocks dw.stBid = m7.blocks dw.stBid := hro.2.1 _ (lt_nextBlock_of_some hb7)
  obtain ⟨st8blk, hst8, _⟩ := (dm_inv8 hinv7 hsbo hro hs8 hm8).owned_heap dw.stBid hstO
  refine ⟨q, ?_, hpq⟩
  unfold readNatField? at hq ⊢
  rw [dm_st_rf h hm9 hst8 hne _ (by decide), readField?_congr_block _ (hm8.2.1 _ (Ne.symm hsbne)),
    readField?_congr_block _ hst7']
  exact hq

theorem dm_por_mmr {m m' : Mem} {b : BlockId} {off : Int64} {len lo hi : Nat} (hm : MemMutRange m m' b lo hi)
    (h1 : off.toInt ≤ (lo : Int)) (h2 : (hi : Int) ≤ off.toInt + len) : PreservesOutsideRange m m' b off len := by
  refine ⟨fun blk hb => ?_, fun blk hb => ?_⟩
  · obtain ⟨blk', hb', hmeta, _⟩ := hm.2.2 blk hb
    exact ⟨blk', hb', hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2.1, hmeta.2.2.2.2⟩
  · obtain ⟨blk', hb', _, hby⟩ := hm.2.2 blk hb
    exact ⟨blk', hb', fun i hi' => hby i (by omega)⟩

theorem dm_t5_lt3 (a b : Nat × Nat × Nat × Nat × Nat) (e1 : a.1 = b.1) (e2 : a.2.1 = b.2.1)
    (h3 : a.2.2.1 < b.2.2.1) : Tuple5Lt a b := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  simp only at e1 e2 h3
  simp only [Tuple5Lt]
  omega

/-- The stream block changes only in its `adler` field. -/
theorem dmI_por9 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId}
    {lf : Int} {dw : DeflateWitness} {m4 m5 : Mem} {hv : BitVec IntKind.u32.bits} {m6 m7 m7' m8 m9 : Mem}
    (E : DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6)
    (C : DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st) :
    PreservesOutsideRange m5 m9 sb soff 112 := by
  have hok_s := zStreamLayoutOK_of_init h
  have tc7 := dmITc_of h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E C.1
  obtain ⟨_, hsbo, _, _⟩ := dmI_inv8 E C.1 C.2.1 C.2.2.1 C.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hdw, _, _, _, _, _, hinv5, _, hpo⟩ := E
  obtain ⟨hd, hro, _, hm8, hm9, _⟩ := C
  subst hdw
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbne : sb ≠ dw.stBid := fun e => hsbo (by rw [e]; exact hstO)
  have hsbnp : sb ≠ dw.pbufBid := fun e => hsbo (by rw [e]; exact hpbO)
  obtain ⟨hinv6, _, _, hB6⟩ := dm_psm_inv hpo hinv5
  obtain ⟨_, hB7, _⟩ := dm_dict_inv hd hinv6
  have hsb5 := dm_sb_some hok_s hinv5
  have e6 := hB6 sb hsb5 hsbne hsbnp
  have e7 : m7.blocks sb = m5.blocks sb := by rw [hB7 sb (by rw [e6]; exact hsb5) hsbne hsbnp, e6]
  obtain ⟨blk7, hblk7, soff0⟩ : ∃ blk, m7.blocks sb = some blk ∧ 0 ≤ soff.toInt := by
    rcases tc7 with ⟨b, o, blk, hp, hb, _, hin, _⟩; cases hp; exact ⟨blk, hb, (inBounds_iff.mp hin).1⟩
  have e7' : m7'.blocks sb = m5.blocks sb := (hro.2.1 sb (lt_nextBlock_of_some hblk7)).trans e7
  exact ((PreservesOutsideRange.of_blocks_eq e7').trans (dm_por_mmr hm8 (by omega) (by omega))).trans
    (PreservesOutsideRange.of_blocks_eq (hm9.2.1 sb hsbne))

end Zlib.Proof
