import Zlib.Proof.Deflate.Main.FrameC
import Zlib.Proof.Deflate.Init.Init2FP

/-!
# `deflate()` — the consumer clauses `DeflateX` / `DeflateXC` (`Zlib.Proof.DeflateMainXLem`)

Per-path producers (`dmX_noOut`, `dmXC_noOut`: no output, `Z_BUF_ERROR`/`Z_STREAM_ERROR`), the lift over
the `last_flush` write (`dmXC_lift_lf`), and the frame congruences (`dmX_ext`, `dmX_drop`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem dm_args_inj {a a' : BlockId} {b b' : Int64} {f f' : BitVec IntKind.i32.bits}
    (h : [Val.ptr a b, Val.int IntKind.i32 f] = [Val.ptr a' b', Val.int IntKind.i32 f']) :
    a = a' ∧ b = b' ∧ f = f' := by
  injection h with e1 e2; injection e1 with e3 e4; injection e2 with e5 _; injection e5 with _ e6
  exact ⟨e3, e4, e6⟩

theorem dm_ret_inj {r r' : BitVec IntKind.i32.bits} (h : Val.int IntKind.i32 r = Val.int IntKind.i32 r') :
    r = r' := by
  injection h

theorem dm_t5' (a b c : Nat × Nat × Nat × Nat × Nat) (e1 : b.1 = c.1) (e2 : b.2.1 = c.2.1)
    (e3 : b.2.2.1 = c.2.2.1) (e4 : b.2.2.2.1 ≤ c.2.2.2.1) (e5 : b.2.2.2.1 = c.2.2.2.1 → b.2.2.2.2 ≤ c.2.2.2.2) :
    Tuple5Lt a b → Tuple5Lt a c := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  obtain ⟨c1, c2, c3, c4, c5⟩ := c
  simp only at e1 e2 e3 e4 e5
  simp only [Tuple5Lt]
  intro hh
  by_cases h4 : b4 = c4
  · have := e5 h4; omega
  · omega

/-- No output, `Z_BUF_ERROR` / `Z_STREAM_ERROR`. -/
theorem dmX_noOut {prog : Prog} {gEnv : Env} {m m' : Mem} {args : List Val} {ret : Val}
    {sb : BlockId} {soff : Int64} {flush r : BitVec IntKind.i32.bits}
    (ha : args = [.ptr sb soff, .int .i32 flush]) (hr : ret = .int .i32 r) (hr2 : r.toInt = -5 ∨ r.toInt = -2)
    (hao : readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" =
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out")
    (hdr : flush.toInt = 0 → r.toInt ≠ -2 → ∀ aI' aO',
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' → aO' ≠ 0 → aI' = 0)
    (hpdr : r.toInt ≠ -2 → ∀ dw aO' p', DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' → aO' ≠ 0 →
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending" = some p' → p' = 0) :
    DeflateX prog gEnv m args ret m' := by
  subst ha hr
  refine ⟨fun sb' soff' fl r' aI' aO' ha' hr' hf hr2' h1 h2 h3 => ?_,
    fun sb' soff' dw fl aI aI' aO aO' ha' _ _ _ _ _ _ h3 h4 hlt _ => ?_,
    fun sb' soff' fl dw aO ha' _ _ _ _ _ _ _ hao' _ => ?_,
    fun sb' soff' fl r' dw aO' p' ha' hr' hr2' hi h1 h2 h3 => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'; have := dm_ret_inj hr'; subst this
    exact hdr hf hr2' aI' aO' h1 h2 h3
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
    rw [hao, h3] at h4; injection h4 with e; omega
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
    exact ⟨⟨r, rfl, hr2⟩, hao.trans hao'⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'; have := dm_ret_inj hr'; subst this
    exact hpdr hr2' dw aO' p' hi h1 h2 h3

/-- `dmX_noOut` for the corrected-post continuation. -/
theorem dmXC_noOut {prog : Prog} {gEnv : Env} {m m' : Mem} {args : List Val} {ret : Val}
    {sb : BlockId} {soff : Int64} {flush r : BitVec IntKind.i32.bits}
    (ha : args = [.ptr sb soff, .int .i32 flush]) (hr : ret = .int .i32 r) (hr2 : r.toInt = -5 ∨ r.toInt = -2)
    (hao : readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" =
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out")
    (hdr : flush.toInt = 0 → r.toInt ≠ -2 →
      (∀ dw, DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666) → ∀ aI' aO',
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' → aO' ≠ 0 → aI' = 0)
    (hpdr : r.toInt ≠ -2 → ∀ dw aO' p', DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' → aO' ≠ 0 →
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending" = some p' → p' = 0) :
    DeflateXC prog gEnv m args ret m' := by
  subst ha hr
  refine ⟨fun sb' soff' fl r' aI' aO' ha' hr' hf hr2' hst h1 h2 h3 => ?_,
    fun sb' soff' dw fl aI aI' aO aO' ha' _ _ _ _ _ _ h3 h4 hlt _ => ?_,
    fun sb' soff' fl dw aO ha' _ _ _ _ _ _ _ hao' _ => ?_,
    fun sb' soff' fl r' dw aO' p' ha' hr' hr2' hi h1 h2 h3 => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'; have := dm_ret_inj hr'; subst this
    exact hdr hf hr2' hst aI' aO' h1 h2 h3
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
    rw [hao, h3] at h4; injection h4 with e; omega
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
    exact ⟨⟨r, rfl, hr2⟩, hao.trans hao'⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'; have := dm_ret_inj hr'; subst this
    exact hpdr hr2' dw aO' p' hi h1 h2 h3

/-- `dmXC_noOut` after the `last_flush` write. -/
theorem dmXCL_noOut {prog : Prog} {gEnv : Env} {m m' : Mem} {args : List Val} {ret : Val}
    {sb : BlockId} {soff : Int64} {flush r : BitVec IntKind.i32.bits} {lf : Int}
    (ha : args = [.ptr sb soff, .int .i32 flush]) (hr : ret = .int .i32 r) (hr2 : r.toInt = -5 ∨ r.toInt = -2)
    (hao : readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" =
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out")
    (hdr : flush.toInt = 0 → r.toInt ≠ -2 →
      (∀ dw, DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666) → ∀ aI' aO',
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' → aO' ≠ 0 → aI' = 0)
    (hpdr : r.toInt ≠ -2 → ∀ dw aO' p', DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' → aO' ≠ 0 →
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending" = some p' → p' = 0) :
    DeflateXCL prog gEnv m args ret m' lf := by
  subst ha hr
  refine ⟨fun sb' soff' fl r' aI' aO' ha' hr' hf hr2' hst h1 h2 h3 => ?_,
    fun sb' soff' dw fl aI aI' aO aO' ha' _ _ _ _ _ _ h3 h4 hlt _ => ?_,
    fun sb' soff' fl dw aO ha' _ _ _ _ _ _ _ hao' _ => ?_,
    fun sb' soff' fl r' dw aO' p' ha' hr' hr2' hi h1 h2 h3 => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'; have := dm_ret_inj hr'; subst this
    exact hdr hf hr2' hst aI' aO' h1 h2 h3
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
    rw [hao, h3] at h4; injection h4 with e; omega
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
    exact ⟨⟨r, rfl, hr2⟩, hao.trans hao'⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'; have := dm_ret_inj hr'; subst this
    exact hpdr hr2' dw aO' p' hi h1 h2 h3

theorem dm_meas_congr {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness} {a : Nat} {f : Int}
    (h : m2.blocks dw.stBid = m1.blocks dw.stBid) :
    deflateFlushMeasure tags m2 dw a f = deflateFlushMeasure tags m1 dw a f := by
  unfold deflateFlushMeasure
  rw [dm_tuple_congr h]
  simp only [readNatField?_congr_block tags h, readIntField?_congr_block tags h]

/-- `DeflateX` only reads the stream and state blocks of the post memory. -/
theorem dmX_post_congr {prog : Prog} {gEnv : Env} {m m1 m2 : Mem} {args : List Val} {ret : Val}
    (hb : ∀ sb soff (flush : BitVec IntKind.i32.bits) dw, args = [.ptr sb soff, .int .i32 flush] →
      DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      m2.blocks sb = m1.blocks sb ∧ m2.blocks dw.stBid = m1.blocks dw.stBid)
    (hsb : ∀ sb soff (flush : BitVec IntKind.i32.bits), args = [.ptr sb soff, .int .i32 flush] →
      m2.blocks sb = m1.blocks sb)
    (hx : DeflateX prog gEnv m args ret m1) : DeflateX prog gEnv m args ret m2 := by
  refine ⟨fun sb soff fl r aI' aO' ha hr hf hr2 h1 h2 h3 => ?_,
    fun sb soff dw fl aI aI' aO aO' ha hi hg f0 f5 h1 h2 h3 h4 hlt hgd => ?_,
    fun sb soff fl dw aO ha hi f0 f5 f4 hlf hai hpd hao hpos => ?_,
    fun sb soff fl r dw aO' p' ha hr hr2 hi h1 h2 h3 => ?_⟩
  · have e := hsb sb soff fl ha
    exact hx.1 sb soff fl r aI' aO' ha hr hf hr2 ((readNatField?_congr_block _ e).symm.trans h1)
      ((readNatField?_congr_block _ e).symm.trans h2) h3
  · obtain ⟨e, eT⟩ := hb sb soff fl dw ha hi
    have := hx.2.1 sb soff dw fl aI aI' aO aO' ha hi hg f0 f5 h1 ((readNatField?_congr_block _ e).symm.trans h2) h3
      ((readNatField?_congr_block _ e).symm.trans h4) hlt hgd
    rwa [dm_meas_congr eT]
  · have e := hsb sb soff fl ha
    obtain ⟨h1, h2⟩ := hx.2.2.1 sb soff fl dw aO ha hi f0 f5 f4 hlf hai hpd hao hpos
    exact ⟨h1, (readNatField?_congr_block _ e).trans h2⟩
  · obtain ⟨e, eT⟩ := hb sb soff fl dw ha hi
    exact hx.2.2.2 sb soff fl r dw aO' p' ha hr hr2 hi ((readNatField?_congr_block _ e).symm.trans h1) h2
      ((readNatField?_congr_block _ eT).symm.trans h3)

theorem dmX_ext {prog : Prog} {gEnv : Env} {m m1 m2 : Mem} {args : List Val} {ret : Val}
    (hblks : ∀ b, m2.blocks b = m1.blocks b) (hx : DeflateX prog gEnv m args ret m1) :
    DeflateX prog gEnv m args ret m2 :=
  dmX_post_congr (fun _ _ _ _ _ _ => ⟨hblks _, hblks _⟩) (fun _ _ _ _ => hblks _) hx

/-- `DeflateX` under the stack-slot drop of `FrozenCallSpec.of_vcFn_localEffect`. -/
theorem dmX_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hpre : DeflatePre prog gEnv m0 os0 m_clean os args)
    (hx : DeflateX prog gEnv m args rv m_after) : DeflateX prog gEnv m_clean args rv (dropBlks m_after bs) := by
  obtain ⟨_, sp, fl, rfl, hst⟩ := hpre
  rcases hst with rfl | ⟨sb, soff, dw0, _, _, _, _, _, _, rfl, htc, hinv0, _⟩
  · refine ⟨fun _ _ _ _ _ _ ha => ?_, fun _ _ _ _ _ _ _ _ ha => ?_, fun _ _ _ _ _ ha => ?_, fun _ _ _ _ _ _ _ ha => ?_⟩ <;> cases ha
  obtain ⟨_, _, sblk, hpt2, hsb, _⟩ := htc; cases hpt2
  have hsbn := hslot.not_mem_of_some hsb
  have hS : m.blocks sb = m_clean.blocks sb := hslot.agree sb hsbn
  have hSd := dropBlks_blocks_not_mem m_after bs hsbn
  have hnot_own : ∀ b ∈ dw0.ownedList, b ∉ bs := fun b hb => by
    obtain ⟨blk, hblk, _⟩ := hinv0.owned_heap b hb; exact hslot.not_mem_of_some hblk
  have hstn := hnot_own _ (by simp [DeflateWitness.ownedList] : dw0.stBid ∈ dw0.ownedList)
  have hT : m.blocks dw0.stBid = m_clean.blocks dw0.stBid := hslot.agree _ hstn
  have hTd := dropBlks_blocks_not_mem m_after bs hstn
  have hinvm := DeflateApi.DeflateStateInv.slot hslot ⟨sblk, hsb⟩ hinv0
  refine ⟨fun sb' soff' fl' r aI' aO' ha hr hf hr2 h1 h2 h3 => ?_,
    fun sb' soff' dw fl' aI aI' aO aO' ha hi hg f0 f5 h1 h2 h3 h4 hlt hgd hgd2 => ?_,
    fun sb' soff' fl' dw aO ha hi f0 f5 f4 hlf hai hpd hao hpos => ?_,
    fun sb' soff' fl' r dw aO' p' ha hr hr2 hi h1 h2 h3 => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    exact hx.1 _ _ _ r aI' aO' rfl hr hf hr2 ((readNatField?_congr_block _ hSd).symm.trans h1)
      ((readNatField?_congr_block _ hSd).symm.trans h2) h3
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv0 hi; subst e
    have := hx.2.1 _ _ dw0 _ aI aI' aO aO' rfl hinvm ((readField?_congr_block _ hT).trans hg) f0 f5
      ((readNatField?_congr_block _ hS).trans h1) ((readNatField?_congr_block _ hSd).symm.trans h2)
      ((readNatField?_congr_block _ hS).trans h3) ((readNatField?_congr_block _ hSd).symm.trans h4) hlt
      (fun hl => hgd ((readIntField?_congr_block _ hT).symm.trans hl))
      (fun hl f1 f4 p hp hp0 => hgd2 ((readIntField?_congr_block _ hT).symm.trans hl) f1 f4 p
        ((readNatField?_congr_block _ hT).symm.trans hp) hp0)
    rw [dm_meas_congr hTd, ← dm_meas_congr (m2 := m) (m1 := m_clean) hT]; exact this
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv0 hi; subst e
    obtain ⟨h1, h2⟩ := hx.2.2.1 _ _ _ dw0 aO rfl hinvm f0 f5 f4 ((readIntField?_congr_block _ hT).trans hlf)
      ((readNatField?_congr_block _ hS).trans hai) ((readNatField?_congr_block _ hT).trans hpd)
      ((readNatField?_congr_block _ hS).trans hao) hpos
    exact ⟨h1, (readNatField?_congr_block _ hSd).trans h2⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv0 hi; subst e
    exact hx.2.2.2 _ _ _ r dw0 aO' p' rfl hr hr2 hinvm ((readNatField?_congr_block _ hSd).symm.trans h1) h2
      ((readNatField?_congr_block _ hTd).symm.trans h3)

/-- `DeflateXExtraTail` only reads the stream and state blocks of the post memory. -/
theorem dmXETail_post_congr {prog : Prog} {gEnv : Env} {m m1 m2 : Mem} {args : List Val} {ret : Val}
    (hb : ∀ sb soff (flush : BitVec IntKind.i32.bits) dw, args = [.ptr sb soff, .int .i32 flush] →
      DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      m2.blocks sb = m1.blocks sb ∧ m2.blocks dw.stBid = m1.blocks dw.stBid)
    (hx : DeflateMain.DeflateXExtraTail prog gEnv m args ret m1) : DeflateMain.DeflateXExtraTail prog gEnv m args ret m2 := by
  refine ⟨fun sb soff fl r dw aO' ha hr hr2 hi h1 h2 => ?_, fun sb soff fl r dw ha hr hr2 hf hi => ?_,
    fun hs r hr hr2 sb soff fl dw sn ha hi h1 h2 => ?_⟩
  · obtain ⟨e, eT⟩ := hb sb soff fl dw ha hi
    rw [readIntField?_congr_block _ eT]
    exact hx.1 sb soff fl r dw aO' ha hr hr2 hi ((readNatField?_congr_block _ e).symm.trans h1) h2
  · obtain ⟨_, eT⟩ := hb sb soff fl dw ha hi
    rw [readIntField?_congr_block _ eT]
    exact hx.2.1 sb soff fl r dw ha hr hr2 hf hi
  · obtain ⟨_, eT⟩ := hb sb soff fl dw ha hi
    rw [readNatField?_congr_block _ eT] at h1
    obtain ⟨bs, ss, b1, b2, b3⟩ := hx.2.2 hs r hr hr2 sb soff fl dw sn ha hi h1 h2
    exact ⟨bs, ss, (readIntField?_congr_block _ eT).trans b1, (readNatField?_congr_block _ eT).trans b2, b3⟩

theorem dmXETail_ext {prog : Prog} {gEnv : Env} {m m1 m2 : Mem} {args : List Val} {ret : Val}
    (hblks : ∀ b, m2.blocks b = m1.blocks b) (hx : DeflateMain.DeflateXExtraTail prog gEnv m args ret m1) :
    DeflateMain.DeflateXExtraTail prog gEnv m args ret m2 :=
  dmXETail_post_congr (fun _ _ _ _ _ _ => ⟨hblks _, hblks _⟩) hx

/-- `DeflateXExtraTail` under the stack-slot drop. -/
theorem dmXETail_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hpre : DeflatePre prog gEnv m0 os0 m_clean os args)
    (hx : DeflateMain.DeflateXExtraTail prog gEnv m args rv m_after) :
    DeflateMain.DeflateXExtraTail prog gEnv m_clean args rv (dropBlks m_after bs) := by
  obtain ⟨_, sp, fl, rfl, hst⟩ := hpre
  rcases hst with rfl | ⟨sb, soff, dw0, _, _, _, _, _, _, rfl, htc, hinv0, _⟩
  · refine ⟨fun _ _ _ _ _ _ ha => ?_, fun _ _ _ _ _ ha => ?_, fun _ _ _ _ _ _ _ _ _ ha => ?_⟩ <;> cases ha
  obtain ⟨_, _, sblk, hpt2, hsb, _⟩ := htc; cases hpt2
  have hsbn := hslot.not_mem_of_some hsb
  have hS : m.blocks sb = m_clean.blocks sb := hslot.agree sb hsbn
  have hSd := dropBlks_blocks_not_mem m_after bs hsbn
  have hnot_own : ∀ b ∈ dw0.ownedList, b ∉ bs := fun b hb => by
    obtain ⟨blk, hblk, _⟩ := hinv0.owned_heap b hb; exact hslot.not_mem_of_some hblk
  have hstn := hnot_own _ (by simp [DeflateWitness.ownedList] : dw0.stBid ∈ dw0.ownedList)
  have hT : m.blocks dw0.stBid = m_clean.blocks dw0.stBid := hslot.agree _ hstn
  have hTd := dropBlks_blocks_not_mem m_after bs hstn
  have hinvm := DeflateApi.DeflateStateInv.slot hslot ⟨sblk, hsb⟩ hinv0
  refine ⟨fun sb' soff' fl' r dw aO' ha hr hr2 hi h1 h2 => ?_, fun sb' soff' fl' r dw ha hr hr2 hf hi => ?_,
    fun hs r hr hr2 sb' soff' fl' dw sn ha hi h1 h2 => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv0 hi; subst e
    rw [readIntField?_congr_block _ hTd]
    exact hx.1 _ _ _ r dw0 aO' rfl hr hr2 hinvm ((readNatField?_congr_block _ hSd).symm.trans h1) h2
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv0 hi; subst e
    rw [readIntField?_congr_block _ hTd]
    exact hx.2.1 _ _ _ r dw0 rfl hr hr2 hf hinvm
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv0 hi; subst e
    have hs' : DeflateMain.DeflateSymRestAt prog gEnv m [.ptr sb soff, .int .i32 fl] m := by
      intro sb2 soff2 fl2 dw sn2 ha2 hi2 g1 g2
      obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha2
      have e := deflateStateInv_unique_de hinvm hi2; subst e
      rw [readNatField?_congr_block _ hT] at g1
      obtain ⟨bs', ss', b1, b2, b3⟩ := hs _ _ _ dw0 sn2 rfl hinv0 g1 g2
      exact ⟨bs', ss', (readIntField?_congr_block _ hT).trans b1, (readNatField?_congr_block _ hT).trans b2, b3⟩
    rw [readNatField?_congr_block _ hTd] at h1
    obtain ⟨bs', ss', b1, b2, b3⟩ := hx.2.2 hs' r hr hr2 _ _ _ dw0 sn rfl hinvm h1 h2
    exact ⟨bs', ss', (readIntField?_congr_block _ hTd).trans b1, (readNatField?_congr_block _ hTd).trans b2, b3⟩

theorem dmEntryFin_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hpre : DeflatePre prog gEnv m0 os0 m_clean os args)
    (hf : DeflateMain.DeflateNotFinishState prog gEnv m args rv m) :
    DeflateMain.DeflateNotFinishState prog gEnv m_clean args rv m_clean := by
  intro sb soff fl r dw ha hr hr2 hfl hi hstatus
  subst args
  obtain ⟨_, sp, _, hargs, hbranch⟩ := hpre
  obtain rfl := (List.cons.inj hargs).1.symm
  obtain hnil | ⟨_, _, _, _, _, _, _, _, _, _, ht, _⟩ := hbranch
  · cases hnil
  obtain ⟨_, _, stream, ep, hb, _⟩ := ht
  cases ep
  have hm := DeflateApi.DeflateStateInv.slot hslot ⟨stream, hb⟩ hi
  obtain ⟨blk, hblk, _⟩ := hi.owned_heap dw.stBid (by simp [DeflateWitness.ownedList])
  exact hf sb soff fl r dw rfl hr hr2 hfl hm
    ((readIntField?_congr_block _ (hslot.agree _ (hslot.not_mem_of_some hblk))).trans hstatus)

/-- The errno clause of a post across a block-table extension. -/
theorem dmErr_ext {m m1 m2 : Mem} {os os' : OSState} (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (h : ErrnoReadable m os → ErrnoReadable m1 os') : ErrnoReadable m os → ErrnoReadable m2 os' :=
  fun h0 => (h h0).congr (hblks _)

/-- The errno clause of a post across the stack-slot drop. -/
theorem dmErr_drop {m_clean m m_after : Mem} {os os' : OSState} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hos : os' = os)
    (h : ErrnoReadable m os → ErrnoReadable m_after os') :
    ErrnoReadable m_clean os → ErrnoReadable (dropBlks m_after bs) os' := fun h0 => by
  have hnot : os.errnoBlk ∉ bs := hslot.not_mem_of_isSome (by obtain ⟨b, hb, _⟩ := h0; simp [hb])
  have hA := h (h0.congr (hslot.agree _ hnot))
  subst hos
  exact hA.congr (dropBlks_blocks_not_mem _ _ hnot)

/-- `DeflatePostW` frame obligations. -/
theorem dm_frameW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : DeflateMainFrameW prog gEnv m0 os0 :=
  ⟨fun hs hp hpo => dm_heffC hs hp hpo.1.1,
   fun hle hb hpo => ⟨⟨frozenDeflatePostC_ext hle hb hpo.1.1, dmX_ext hb hpo.1.2⟩,
     ⟨dmXETail_ext hb hpo.2.1.1, hpo.2.1.2⟩, dmErr_ext hb hpo.2.2⟩,
   fun hs hk hp hpo => ⟨⟨dm_dropC hs hk hp hpo.1.1, dmX_drop hs hp hpo.1.2⟩,
     ⟨dmXETail_drop hs hp hpo.2.1.1, dmEntryFin_drop hs hp hpo.2.1.2⟩, dmErr_drop hs hpo.1.1.1.1 hpo.2.2⟩⟩

/-- Reads of `avail_in` / `avail_out` survive the `ERR_RETURN` `msg` write. -/
theorem dm_msgw_nat {tags : TypeEnv} {m mc m1 : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {vals : FieldVals} (hmu : MemBlocksUnchanged m mc)
    (sh : SymHeap1 tags mc os m1 os sb soff zStreamSchema vals ["msg"] (fun _ => False))
    (hcomp : StructSchemaComplete tags zStreamSchema) (fld : String) (hne : fld ≠ "msg") :
    readNatField? tags m1 (.ptr sb soff) "z_stream_s" fld = readNatField? tags m (.ptr sb soff) "z_stream_s" fld := by
  unfold readNatField?
  rw [(d7_rf_eq fun _ _ hfl => sh.readVal_unchanged hcomp hfl (by simpa using hne)).trans
    (readField?_congr_block _ (hmu.2 sb))]

theorem dmX_null {prog : Prog} {gEnv : Env} {m m' : Mem} {ret : Val} {flush : BitVec IntKind.i32.bits} :
    DeflateX prog gEnv m [.null, .int .i32 flush] ret m' :=
  ⟨fun _ _ _ _ _ _ ha => (by cases ha), fun _ _ _ _ _ _ _ _ ha => (by cases ha), fun _ _ _ _ _ ha => (by cases ha),
    fun _ _ _ _ _ _ _ ha => (by cases ha)⟩

/-- `DeflateXC` over the `last_flush = flush` write: the measure only drops at `m3`. -/
theorem dmXC_lift_lf {prog : Prog} {gEnv : Env} {m m3 m' : Mem} {ret : Val} {sb : BlockId} {soff : Int64}
    {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness} (_f0 : 0 ≤ flush.toInt)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw)
    (hS : m3.blocks sb = m.blocks sb)
    (hTF : ∀ fld, fld ≠ "last_flush" → readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld)
    (_hlf3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt)
    {lf : Int} (hlf : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf)
    (hx : DeflateXCL prog gEnv m3 [.ptr sb soff, .int .i32 flush] ret m' lf) :
    DeflateXC prog gEnv m [.ptr sb soff, .int .i32 flush] ret m' := by
  have hTN : ∀ fld, fld ≠ "last_flush" → readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hTF fld hf]
  have hTI : ∀ fld, fld ≠ "last_flush" → readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hTF fld hf]
  refine ⟨fun sb' soff' fl r aI' aO' ha hr hf hr2 hst h1 h2 h3 => ?_,
    fun sb' soff' dw' fl aI aI' aO aO' ha hi hg f0' f5 h1 h2 h3 h4 hlt hguard hg34 => ?_,
    fun sb' soff' fl dw' aO ha hi f0' f5 f4 hlf' hai hpd hao hpos => ?_,
    fun sb' soff' fl r dw' aO' p' ha hr hr2 hi h1 h2 h3 => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    refine hx.1 _ _ _ r aI' aO' rfl hr hf hr2 (fun dw' hi' => ?_) h1 h2 h3
    have e := deflateStateInv_unique_de hinv3 hi'; subst e
    rw [hTI _ (by decide)]; exact hst _ hinv
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv hi; subst e
    have hlt3 := hx.2.1 _ _ dw _ aI aI' aO aO' rfl hinv3 ((hTF _ (by decide)).trans hg) f0' f5
      ((readNatField?_congr_block _ hS).trans h1) h2 ((readNatField?_congr_block _ hS).trans h3) h4 hlt
      (fun hl => hguard (by rw [hlf, hl]))
      (fun hl f1 f4 p hp hp0 => hg34 (by rw [hlf, hl]) f1 f4 p ((hTN _ (by decide)).symm.trans hp) hp0)
    have heq : deflateFlushMeasureL prog.tags m3 dw aI flush.toInt lf =
        deflateFlushMeasure prog.tags m dw aI flush.toInt := by
      unfold deflateFlushMeasureL deflateFlushMeasure deflateEmitTuple
      simp only [hTN "lookahead" (by decide), hTN "match_available" (by decide), hTI "level" (by decide),
        hTN "strstart" (by decide), hTI "block_start" (by decide), hTN "sym_next" (by decide),
        hTI "status" (by decide), hTI "wrap" (by decide), hTN "pending" (by decide), hlf, Option.getD_some]
    rwa [heq] at hlt3
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv hi; subst e
    exact hx.2.2.1 _ _ _ dw aO rfl hinv3 f0' f5 f4 (by rw [hlf] at hlf'; exact Option.some.inj hlf')
      ((readNatField?_congr_block _ hS).trans hai)
      ((hTN _ (by decide)).trans hpd) ((readNatField?_congr_block _ hS).trans hao) hpos
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv hi; subst e
    exact hx.2.2.2 _ _ _ r dw aO' p' rfl hr hr2 hinv3 h1 h2 h3

theorem dm_msgw_blk {tags : TypeEnv} {mc m1 : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {vals : FieldVals} (sh : SymHeap1 tags mc os m1 os sb soff zStreamSchema vals ["msg"] (fun _ => False))
    {b : BlockId} (hb : b ≠ sb) (hs : (mc.blocks b).isSome) : m1.blocks b = mc.blocks b :=
  sh.eff.2.2.1 b hs (fun ⟨r, hr, h1⟩ => by simp only [List.mem_singleton] at hr; subst hr; exact hb h1.symm) id id


/-- Correction 33: the `m3`-relative clause implies the `lf`-relative one when `last_flush = flush` is stored. -/
theorem DeflateProgressG.toL {prog : Prog} {gEnv : Env} {m3 m' : Mem} {sb : BlockId} {soff : Int64}
    {flush : BitVec IntKind.i32.bits} (lf : Int) (f0 : 0 ≤ flush.toInt)
    (hlf3 : ∀ dw, DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw →
      readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt)
    (h : DeflateProgressG prog gEnv m3 [.ptr sb soff, .int .i32 flush] m') :
    DeflateProgressGL prog gEnv m3 [.ptr sb soff, .int .i32 flush] m' lf := by
  intro sb' soff' dw fl aI aI' aO aO' ha hi hg f0' f5 h1 h2 h3 h4 hlt _ _
  obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
  have hl3 := hlf3 dw hi
  have hlt3 := h _ _ dw _ aI aI' aO aO' rfl hi hg f0' f5 h1 h2 h3 h4 hlt
    (fun hl => by rw [hl3] at hl; injection hl with e; omega)
  refine dm_t5' _ _ _ ?_ ?_ ?_ ?_ ?_ hlt3 <;> unfold deflateFlushMeasureL deflateFlushMeasure <;>
    simp only [hl3, Option.getD_some, true_or, ↓reduceIte, Nat.add_zero]
  · exact Nat.le_add_right _ _
  · intro _; have : ¬ flush.toInt = -1 := by omega
    simp only [this, ↓reduceIte]; exact Nat.zero_le _


/-- `DeflateXExtraC` lifted over the `last_flush` store (`m → m3`), as `dmXC_lift_lf`. -/
theorem dmXEC_lift {prog : Prog} {gEnv : Env} {m m3 m' : Mem} {ret : Val} {sb : BlockId} {soff : Int64}
    {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw)
    (hTF : ∀ fld, fld ≠ "last_flush" → readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hx : DeflateMain.DeflateXExtraC prog gEnv m3 [.ptr sb soff, .int .i32 flush] ret m') :
    DeflateMain.DeflateXExtraC prog gEnv m [.ptr sb soff, .int .i32 flush] ret m' := by
  have hTN : ∀ fld, fld ≠ "last_flush" → readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hTF fld hf]
  have hTI : ∀ fld, fld ≠ "last_flush" → readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hTF fld hf]
  have hS3 : ∀ m'', DeflateMain.DeflateSymRestAt prog gEnv m3 [.ptr sb soff, .int .i32 flush] m'' →
      DeflateMain.DeflateSymRestAt prog gEnv m [.ptr sb soff, .int .i32 flush] m'' := by
    intro m'' h sb' soff' fl dw' sn ha hi
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv hi; subst e
    exact h _ _ _ dw sn rfl hinv3
  refine ⟨fun sb' soff' fl r dw' aO' ha hr hr2 hi h1 h2 => ?_, fun hf => ?_, fun hs => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv hi; subst e
    exact hx.1 _ _ _ r dw aO' rfl hr hr2 hinv3 h1 h2
  · have hf3 : DeflateMain.DeflateEntryFin prog gEnv m3 [.ptr sb soff, .int .i32 flush] := by
      intro sb' soff' fl dw' ha hi h6
      obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv3 hi; subst e
      exact hf _ _ _ dw rfl hinv (by rw [← hTI _ (by decide)]; exact h6)
    intro sb' soff' fl r dw' ha hr hr2 hf4 hi
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv hi; subst e
    exact hx.2.1 hf3 _ _ _ r dw rfl hr hr2 hf4 hinv3
  · have hs3 : DeflateMain.DeflateSymRestAt prog gEnv m3 [.ptr sb soff, .int .i32 flush] m3 := by
      intro sb' soff' fl dw' sn ha hi h1 h2
      obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv3 hi; subst e
      rw [hTN _ (by decide)] at h1
      obtain ⟨bs, ss, b1, b2, b3⟩ := hs _ _ _ dw sn rfl hinv h1 h2
      exact ⟨bs, ss, (hTI _ (by decide)).trans b1, (hTN _ (by decide)).trans b2, b3⟩
    intro r hr hr2
    exact hS3 _ (hx.2.2 hs3 r hr hr2)


/-- `Z_STREAM_ERROR` returns owe no extra clause. -/
theorem dmXET_r2 {prog : Prog} {gEnv : Env} {m m' : Mem} {args : List Val} {r : BitVec IntKind.i32.bits}
    (hr : r.toInt = -2) : DeflateMain.DeflateXExtraT prog gEnv m args (.int .i32 r) m' :=
  ⟨⟨fun _ _ _ r' _ _ _ he hne => absurd (by injection he with _ e; subst e; exact hr) hne,
   fun _ _ _ r' _ _ he hne => absurd (by injection he with _ e; subst e; exact hr) hne,
   fun _ r' he hne => absurd (by injection he with _ e; subst e; exact hr) hne⟩,
   fun _ _ _ r' _ _ he hne => absurd (by injection he with _ e; subst e; exact hr) hne⟩

theorem dmXEC_r2 {prog : Prog} {gEnv : Env} {m m' : Mem} {args : List Val} {r : BitVec IntKind.i32.bits}
    (hr : r.toInt = -2) : DeflateMain.DeflateXExtraC prog gEnv m args (.int .i32 r) m' :=
  ⟨fun _ _ _ r' _ _ _ he hne => absurd (by injection he with _ e; subst e; exact hr) hne,
   fun _ _ _ _ r' _ _ he hne => absurd (by injection he with _ e; subst e; exact hr) hne,
   fun _ r' he hne => absurd (by injection he with _ e; subst e; exact hr) hne⟩


/-- The `sym_next` rest clause is carried by an unchanged state block. -/
theorem dm_symRest_stEq {prog : Prog} {gEnv : Env} {m m1 m' : Mem} {args : List Val}
    (hst : ∀ sb soff (flush : BitVec IntKind.i32.bits) dw, args = [.ptr sb soff, .int .i32 flush] →
      DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw → m'.blocks dw.stBid = m1.blocks dw.stBid)
    (hs : DeflateMain.DeflateSymRestAt prog gEnv m args m1) : DeflateMain.DeflateSymRestAt prog gEnv m args m' := by
  intro sb soff fl dw sn ha hi h1 h2
  have e := hst sb soff fl dw ha hi
  rw [readNatField?_congr_block _ e] at h1
  obtain ⟨bs, ss, b1, b2, b3⟩ := hs sb soff fl dw sn ha hi h1 h2
  exact ⟨bs, ss, (readIntField?_congr_block _ e).trans b1, (readNatField?_congr_block _ e).trans b2, b3⟩

/-- The not-finish clause when `status` did not change. -/
theorem dm_notFin_stEq {prog : Prog} {gEnv : Env} {m m' : Mem} {args : List Val} {ret : Val}
    (hst : ∀ sb soff (flush : BitVec IntKind.i32.bits) dw, args = [.ptr sb soff, .int .i32 flush] →
      DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "status" =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status")
    (hfin : DeflateMain.DeflateEntryFin prog gEnv m args) :
    DeflateMain.DeflateNotFinishState prog gEnv m args ret m' := by
  intro sb soff fl r dw ha hr hr2 hf4 hi
  rw [hst sb soff fl dw ha hi]
  intro h6; exact hf4 (hfin sb soff fl dw ha hi h6)

theorem dmXEC_stEq {prog : Prog} {gEnv : Env} {m m' : Mem} {args : List Val} {ret : Val}
    (hst : ∀ sb soff (flush : BitVec IntKind.i32.bits) dw, args = [.ptr sb soff, .int .i32 flush] →
      DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw → m'.blocks dw.stBid = m.blocks dw.stBid)
    (hlo : DeflateMain.DeflateLastFlushOut prog gEnv m args ret m') :
    DeflateMain.DeflateXExtraC prog gEnv m args ret m' :=
  ⟨hlo, fun hf => dm_notFin_stEq (fun sb soff fl dw ha hi => readIntField?_congr_block _ (hst sb soff fl dw ha hi)) hf,
   fun hs _ _ _ => dm_symRest_stEq hst hs⟩

theorem dmXET_stEq {prog : Prog} {gEnv : Env} {m m' : Mem} {args : List Val} {ret : Val}
    (hst : ∀ sb soff (flush : BitVec IntKind.i32.bits) dw, args = [.ptr sb soff, .int .i32 flush] →
      DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw → m'.blocks dw.stBid = m.blocks dw.stBid)
    (hfin : DeflateMain.DeflateEntryFin prog gEnv m args)
    (hlo : DeflateMain.DeflateLastFlushOut prog gEnv m args ret m') :
    DeflateMain.DeflateXExtraT prog gEnv m args ret m' :=
  (dmXEC_stEq hst hlo).toT hfin


theorem dm_pre_sbo {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (hpre : DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush])
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw) : sb ∉ dw.ownedList := by
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, hinv0, _, _, _, _, _, _, _, hsbo, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have e' := deflateStateInv_unique_de hinv0 hinv; subst e'
  exact hsbo


/-- `DeflateXExtraC` when `status` and the `sym_next` fields did not change. -/
theorem dmXEC_fld {prog : Prog} {gEnv : Env} {m m' : Mem} {args : List Val} {ret : Val}
    (hF : ∀ sb soff (flush : BitVec IntKind.i32.bits) dw, args = [.ptr sb soff, .int .i32 flush] →
      DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      ∀ fld ∈ (["status", "sym_next", "block_start", "strstart"] : List String),
        readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
          readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hlo : DeflateMain.DeflateLastFlushOut prog gEnv m args ret m') :
    DeflateMain.DeflateXExtraC prog gEnv m args ret m' := by
  refine ⟨hlo, fun hf sb soff fl r dw ha hr hr2 hf4 hi => ?_, fun hs r hr hr2 sb soff fl dw sn ha hi h1 h2 => ?_⟩
  · have e : readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "status" =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" := by
      unfold readIntField?; rw [hF sb soff fl dw ha hi "status" (by decide)]
    rw [e]; intro h6; exact hf4 (hf sb soff fl dw ha hi h6)
  · have eN : ∀ f ∈ (["sym_next", "strstart"] : List String),
        readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" f =
          readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" f := fun f hf => by
      unfold readNatField?; rw [hF sb soff fl dw ha hi f (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)]
    have eB : readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "block_start" =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" := by
      unfold readIntField?; rw [hF sb soff fl dw ha hi "block_start" (by decide)]
    rw [eN _ (by decide)] at h1
    obtain ⟨bs, ss, b1, b2, b3⟩ := hs sb soff fl dw sn ha hi h1 h2
    exact ⟨bs, ss, eB.trans b1, (eN _ (by decide)).trans b2, b3⟩

theorem dm_pre_stne {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m mc : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (hpre : DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush])
    (hlibc : LibGlobalsOk prog gEnv m0 os0 mc os)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw) : dw.stBid ≠ os.errnoBlk := by
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, hinv0, _, _, _, _, _, _, _, _, hfr, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have e' := deflateStateInv_unique_de hinv0 hinv; subst e'
  rw [hlibc.2.2.errnoBlkEq]; exact (hfr dw0.stBid (by simp [DeflateWitness.ownedList])).2



/-- The consumer clauses after the `last_flush` store with the `m3`-relative progress clause (before
correction 33); `DeflateXCL0.toL` converts. -/
def DeflateXCL0 (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (ret : Val) (m' : Mem) (lf : Int) : Prop :=
  DeflateNoFlushDrainsC prog gEnv m args ret m' ∧ DeflateProgressG prog gEnv m args m' ∧
    DeflateRepeatIdleL prog gEnv m args ret m' lf ∧ DeflateMain.DeflatePendingDrained prog gEnv m args ret m'

theorem DeflateXCL0.toL {prog : Prog} {gEnv : Env} {m3 m' : Mem} {ret : Val} {sb : BlockId} {soff : Int64}
    {flush : BitVec IntKind.i32.bits} {lf : Int} (f0 : 0 ≤ flush.toInt)
    (hlf3 : ∀ dw, DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw →
      readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt)
    (h : DeflateXCL0 prog gEnv m3 [.ptr sb soff, .int .i32 flush] ret m' lf) :
    DeflateXCL prog gEnv m3 [.ptr sb soff, .int .i32 flush] ret m' lf :=
  ⟨h.1, DeflateProgressG.toL lf f0 hlf3 h.2.1, h.2.2.1, h.2.2.2⟩

end Zlib.Proof
