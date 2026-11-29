import Zlib.Proof.DeflateFillWindowMid2HW

/-!
# `fill_window`: tail-entry predicate after the insertion loop (`Zlib.Proof.DeflateFillWindowMid2Tail`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 6400000

/-- Relaxed window invariant after the insertion loop: the shadow memory `mV` satisfies
`DeflateWindowInv`; the real memory may differ in `lookahead`, `insert`, `ins_h` and the `head` / `prev`
entries, for which the hash-chain facts are stated directly (`FwHashState`). -/
def FwMidW2 (prog : Prog) (gEnv : Env) (dw : DeflateWitness) (sb : BlockId) (soff : Int64) (m' : Mem) : Prop :=
  let sPtr : Val := .ptr dw.stBid 0
  ∃ (mV : Mem) (stb1 : Block) (lV look s hw wz : Nat) (wblk : Block) (ins1 ih1 hsize1 wsize1 mt1 : Nat) (lv1 : Int),
    DeflateWindowInv prog.tags gEnv mV (.ptr sb soff) dw ∧
    (∀ x, x ≠ dw.stBid → x ≠ dw.prevBid → x ≠ dw.headBid → (mV.blocks x).isSome → m'.blocks x = mV.blocks x) ∧
    (mV.blocks sb).isSome ∧
    (∀ pblk, mV.blocks dw.prevBid = some pblk → ∃ pblk', m'.blocks dw.prevBid = some pblk' ∧
      BlockMetaEq pblk pblk') ∧
    (∀ hblk, mV.blocks dw.headBid = some hblk → ∃ hblk', m'.blocks dw.headBid = some hblk' ∧
      BlockMetaEq hblk hblk') ∧
    StBytesOutside mV m' dw.stBid 0 internalStateSchema ["lookahead", "insert", "ins_h"] ∧
    m'.blocks dw.stBid = some stb1 ∧
    readNatField? prog.tags mV sPtr "internal_state" "lookahead" = some lV ∧ lV ≤ look ∧
    readNatField? prog.tags m' sPtr "internal_state" "lookahead" = some look ∧
    readNatField? prog.tags m' sPtr "internal_state" "strstart" = some s ∧
    readNatField? prog.tags m' sPtr "internal_state" "high_water" = some hw ∧
    readNatField? prog.tags m' sPtr "internal_state" "window_size" = some wz ∧
    s + look ≤ wz ∧ hw ≤ wz ∧ wz ≤ 65536 ∧
    m'.blocks dw.winBid = some wblk ∧ wblk.perm = .rw ∧ wz ≤ wblk.size ∧ dw.stBid ≠ dw.winBid ∧
    (∀ j < max hw (s + look), ∃ u : UInt8, wblk.bytes j = .byte u) ∧
    readNatField? prog.tags m' sPtr "internal_state" "insert" = some ins1 ∧
    readNatField? prog.tags m' sPtr "internal_state" "ins_h" = some ih1 ∧
    readNatField? prog.tags m' sPtr "internal_state" "hash_size" = some hsize1 ∧
    readNatField? prog.tags m' sPtr "internal_state" "w_size" = some wsize1 ∧
    readIntField? prog.tags m' sPtr "internal_state" "level" = some lv1 ∧
    readNatField? prog.tags m' sPtr "internal_state" "matches" = some mt1 ∧
    ins1 ≤ s ∧ ih1 < hsize1 ∧ (3 ≤ look → ins1 = 0) ∧
    NonPtrBytes m' dw.prevBid (2 * wsize1) ∧
    FwHashState prog.tags m' dw.headBid dw.prevBid hsize1 wsize1 s ins1 (lv1 ≠ 0 ∨ mt1 = 0) (lv1 = 0 ∧ mt1 = 1) ∧
    FwHorizon prog.tags m' dw.headBid hsize1 wsize1 (s + look) (lv1 ≠ 0 ∨ mt1 = 0) (lv1 = 0 ∧ mt1 = 1)

/-- `FwPost0L` with `FwMidW2`. -/
def FwPost0L2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (dw : DeflateWitness) (m' : Mem) (os' : OSState) : Prop :=
  let sPtr : Val := .ptr dw.stBid 0
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ sb soff nextIn nextIn' availIn availIn' look look',
    readField? prog.tags m sPtr "internal_state" "strm" = some (.ptr sb soff) ∧ sb ∉ dw.ownedList ∧
    DeflateWindowInv prog.tags gEnv m (.ptr sb soff) dw ∧
    FwMidW2 prog gEnv dw sb soff m' ∧
    (∀ lvl,
      readIntField? prog.tags m sPtr "internal_state" "level" = some lvl → lvl ≠ 0 →
      ((∃ lf, readIntField? prog.tags m sPtr "internal_state" "last_flush" = some lf ∧ lf ≠ -2) ∨
       (look' = 0 ∧ DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)) →
      DeflateIdleLookExtra prog.tags m' dw) ∧
    (StreamAccumulatorsInit prog.tags m (.ptr sb soff) → StreamAccumulatorsInit prog.tags m' (.ptr sb soff)) ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nextIn ∧
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some availIn ∧
    readField? prog.tags m' (.ptr sb soff) "z_stream_s" "next_in" = some nextIn' ∧
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some availIn' ∧
    readNatField? prog.tags m sPtr "internal_state" "lookahead" = some look ∧
    readNatField? prog.tags m' sPtr "internal_state" "lookahead" = some look' ∧
    availIn' ≤ availIn ∧ availIn' + look' = availIn + look ∧
    (availIn' = availIn → nextIn' = nextIn) ∧
    (availIn' < availIn → ∃ ib ioff, nextIn = .ptr ib ioff ∧
      nextIn' = .ptr ib (Int64.ofInt (ioff.toInt + (availIn - availIn'))) ∧
      (availIn' = 0 ∨ (Readable m' nextIn' availIn' ∧
        DisjointFrom nextIn' (fun b => b = sb ∨ b ∈ dw.ownedList)))) ∧
    (∀ fld, fld ∈ (["next_out", "avail_out", "total_out", "data_type", "msg"] : List String) →
      readField? prog.tags m' (.ptr sb soff) "z_stream_s" fld =
        readField? prog.tags m (.ptr sb soff) "z_stream_s" fld) ∧
    (∀ fld, fld ∈ (["sym_next", "status", "wrap", "pending", "pending_out", "pending_buf",
        "pending_buf_size", "last_flush", "match_available", "level", "strategy",
        "gzhead", "gzindex", "method", "w_size", "w_bits", "w_mask", "bi_buf",
        "bi_valid", "bi_used"] : List String) →
      readField? prog.tags m' sPtr "internal_state" fld =
        readField? prog.tags m sPtr "internal_state" fld) ∧
    (∀ str0 bks0,
      readNatField? prog.tags m sPtr "internal_state" "strstart" = some str0 →
      readIntField? prog.tags m sPtr "internal_state" "block_start" = some bks0 →
      ∃ str1 bks1,
        readNatField? prog.tags m' sPtr "internal_state" "strstart" = some str1 ∧
        readIntField? prog.tags m' sPtr "internal_state" "block_start" = some bks1 ∧
        (str1 : Int) - bks1 = (str0 : Int) - bks0) ∧
    (∃ str1 winSize,
      readNatField? prog.tags m' sPtr "internal_state" "strstart" = some str1 ∧
      readNatField? prog.tags m' sPtr "internal_state" "window_size" = some winSize ∧
      str1 + 263 ≤ winSize) ∧
    PreservesOutsideRange m m' sb soff 112 ∧
    (m'.blocks sb).isSome ∧
    (262 ≤ look' ∨ availIn' = 0) ∧
    (∀ fld, fld ∉ fwChanged →
      readField? prog.tags m' sPtr "internal_state" fld = readField? prog.tags m sPtr "internal_state" fld) ∧
    LocalEffect m m' os os' [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun b => b = dw.stBid ∨ b = dw.winBid ∨ b = dw.prevBid ∨ b = dw.headBid)
      (fun _ => False) (fun _ => False)

theorem fw_post0L2_hw {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {dw : DeflateWitness} {m1 m2 m3 : Mem} {os1 : OSState}
    {s look hw winSize : Nat} {wblk wblk2 : Block} {vals : FieldVals}
    (hp : FwPost0L2 prog gEnv m0 os0 m os dw m1 os1)
    (r_ss : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some s)
    (r_lk : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (r_hw : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "high_water" = some hw)
    (r_wz : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "window_size" = some winSize)
    (hwb : m1.blocks dw.winBid = some wblk)
    (hnext : m1.nextBlock ≤ m2.nextBlock)
    (e2 : ∀ x, x ≠ dw.winBid → m2.blocks x = m1.blocks x)
    (hwb2 : m2.blocks dw.winBid = some wblk2)
    (hbw : BlockWrittenAt wblk wblk2 (Int64.ofInt ((fwZeroRange winSize (s + look) hw).1 : Int))
      (List.replicate (fwZeroRange winSize (s + look) hw).2 (.byte 0)))
    (shb : SymHeap1B prog.tags m2 os1 m3 os1 dw.stBid 0 internalStateSchema vals ["high_water"])
    (hv : vals "high_water" = some (.int .u64 (BitVec.ofNat 64 (fwHighWater winSize (s + look) hw)))) :
    FwPost0 prog gEnv m0 os0 m os dw m3 os1 ∧
    readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "high_water" =
      some (fwHighWater winSize (s + look) hw) ∧
    (∀ g, g ≠ "high_water" →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" g =
        readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" g) := by
  obtain ⟨hos, hlib1, sb, soff, nextIn, nextIn', availIn, availIn', look0, look', r_strm, hsbn, hwin, hwin1, hsi,
    hacc, r_ni, r_ai, r_ni', r_ai', r_lk0, r_lk', a1, a2, a3, a4, a5, a6, a7, ⟨str1, wz1, r_s1, r_w1, h263⟩,
    hpor, hsbS, hm4, hm5, heff⟩ := hp
  subst hos
  obtain ⟨mV, stb1, lV, lkM, sM, hwM, wzM, wblkM, ins1, ih1, hsize1, wsize1, mt1, lv1, hwinV, hrel, hsbSV, hpmeta1,
    hhmeta1, hboV, hst1, r_lkV, hlV, r_lkM, r_ssM, r_hwM, r_wzM, hfitM, _, _, hwbM, hwpM, _, _, hinitM, r_ins1, r_ih1,
    r_hs1, r_ws1, r_lv1, r_mt1, hins1, hih1, h3M, hnp1, hhs1, hhz1⟩ := hwin1
  have e_s : sM = s := Option.some.inj (r_ssM.symm.trans r_ss)
  have e_l : lkM = look := Option.some.inj (r_lkM.symm.trans r_lk)
  have e_h : hwM = hw := Option.some.inj (r_hwM.symm.trans r_hw)
  have e_w : wzM = winSize := Option.some.inj (r_wzM.symm.trans r_wz)
  have e_b : wblkM = wblk := Option.some.inj (hwbM.symm.trans hwb)
  subst e_s e_l e_h e_w e_b
  have hsbne : sb ≠ dw.stBid := fun e => hsbn (e ▸ by simp [DeflateWitness.ownedList])
  obtain ⟨hwin3, hframe, r3_hw, hF, heff13⟩ :=
    fw_hw_winL2 h hwinV hrel hpmeta1 hhmeta1 hboV hst1 r_lkV hlV hfitM hinitM r_ins1 r_ih1 r_hs1 r_ws1 r_lv1 r_mt1
      hins1 hih1 h3M hnp1 hhs1 hhz1 hsbn hsbSV r_ss r_lk r_hw r_wz hwb hnext e2 hwb2 hbw shb hv
  have hown : ∀ x, x ∉ dw.ownedList → x ≠ dw.winBid ∧ x ≠ dw.stBid := fun x hx =>
    ⟨fun e => hx (e ▸ by simp [DeflateWitness.ownedList]), fun e => hx (e ▸ by simp [DeflateWitness.ownedList])⟩
  have hsb3 : m3.blocks sb = m1.blocks sb := hframe sb (hown sb hsbn).1 (hown sb hsbn).2 hsbS
  have hN : ∀ g, g ≠ "high_water" → readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" g =
      readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" g := fun g hg => fw_readNat_congr (hF g hg)
  have hI : ∀ g, g ≠ "high_water" → readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" g =
      readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" g := fun g hg => fw_readInt_congr (hF g hg)
  -- `LibGlobalsOk` at `m3`
  have hlib3 : LibGlobalsOk prog gEnv m0 os0 m3 os1 := by
    refine LocalEffect.to_libGlobalsOk hlib1 heff13 (fun x hm0x hne => ⟨touchesBlock_nil x, ?_, id⟩)
    rcases hwinV.1 with ⟨_, hst_rw, _⟩
    rcases hst_rw with ⟨stbV, hstbV, _, hstpV, _⟩
    obtain ⟨hmeta, _⟩ := hboV stbV stb1 hstbV hst1
    rintro (rfl | rfl)
    · obtain ⟨blk0, hblk0_g⟩ := Option.isSome_iff_exists.mp hm0x
      have hro := hlib1.2.1.1 _ blk0 hblk0_g hne
      have hm_g := (hlib1.2.2.roGlobals _ hm0x hne).trans hblk0_g
      rw [hm_g] at hwb; cases hwb; rw [hwpM] at hro; cases hro.1
    · obtain ⟨blk0, hblk0_g⟩ := Option.isSome_iff_exists.mp hm0x
      have hro := hlib1.2.1.1 _ blk0 hblk0_g hne
      have hm_g := (hlib1.2.2.roGlobals _ hm0x hne).trans hblk0_g
      rw [hm_g] at hst1; cases hst1; rw [hmeta.2.2.1, hstpV] at hro; cases hro.1
  have hsi3 : ∀ lvl,
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl → lvl ≠ 0 →
      ((∃ lf, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) ∨
       (look' = 0 ∧ DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)) →
      DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw := by
    intro lvl e1 e2 e3
    have hidle := hsi lvl e1 e2 e3
    refine ⟨hwin3.1, hwin3.2.1, hwin3.2.2, ?_⟩
    intro la lv lf bs ss f1 f2 f3 f4 f5
    rw [hN _ (by decide)] at f1 f5
    rw [hI _ (by decide)] at f2 f3 f4
    exact hidle la lv lf bs ss f1 f2 f3 f4 f5
  refine ⟨⟨rfl, hlib3, sb, soff, nextIn, nextIn', availIn, availIn', look0, look', r_strm, hsbn, hwin, hwin3, hsi3,
    fun ha => (hacc ha).congr_block hsb3, r_ni, r_ai, (readField?_congr_block _ hsb3).trans r_ni',
    (readNatField?_congr_block _ hsb3).trans r_ai', r_lk0, (hN _ (by decide)).trans r_lk', a1, a2, a3, ?_,
    fun fld hm => (readField?_congr_block _ hsb3).trans (a5 fld hm),
    fun fld hm => (hF fld (by rintro rfl; exact absurd hm (by decide))).trans (a6 fld hm),
    fun s0 b0 f1 f2 => by
      obtain ⟨s1, b1, g1, g2, g3⟩ := a7 s0 b0 f1 f2
      exact ⟨s1, b1, (hN _ (by decide)).trans g1, (hI _ (by decide)).trans g2, g3⟩,
    ⟨str1, wz1, (hN _ (by decide)).trans r_s1, (hN _ (by decide)).trans r_w1, h263⟩,
    fw_por_congr hsb3 hpor, by rw [hsb3]; exact hsbS, hm4,
    fun fld hm => (hF fld (by rintro rfl; exact hm (by decide))).trans (hm5 fld hm),
    fw_eff_trans heff heff13 (fun b hb => hb.elim (fun e => Or.inr (Or.inl e)) Or.inl)⟩, r3_hw, hF⟩
  intro hlt
  obtain ⟨ib, ioff, e1, e2', hr⟩ := a4 hlt
  refine ⟨ib, ioff, e1, e2', hr.imp id fun ⟨hrd, hd⟩ => ⟨fw_readable_congr (fun b hb => ?_) hrd, hd⟩⟩
  have hx : b ∉ dw.ownedList := fun hm => hd b hb (Or.inr hm)
  exact hframe b (hown b hx).1 (hown b hx).2 (fw_readable_isSome hrd hb)


theorem fw_tailLeaves_of_post0L2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {dw : DeflateWitness} {m1 : Mem} {os1 : OSState} {vws vmore vn : Val}
    {vals : FieldVals} {s look hw wz : Nat}
    (hp : FwPost0L2 prog gEnv m0 os0 m os dw m1 os1)
    (hs : StructAt prog.tags m1 dw.stBid 0 internalStateSchema true vals)
    (hv_hw : vals "high_water" = some (.int .u64 (BitVec.ofNat 64 hw)))
    (hv_wz : vals "window_size" = some (.int .u64 (BitVec.ofNat 64 wz)))
    (hv_ss : vals "strstart" = some (.int .u32 (BitVec.ofNat 32 s)))
    (hv_lk : vals "lookahead" = some (.int .u32 (BitVec.ofNat 32 look)))
    (hv_win : vals "window" = some (.ptr dw.winBid 0))
    (h32 : s < 2 ^ 32 ∧ look < 2 ^ 32 ∧ hw < 2 ^ 64 ∧ wz < 2 ^ 64) :
    FwTailLeaves h m os dw vws vmore vn m1 os1 := by
  have hp' := hp
  obtain ⟨_, _, sb, soff, _, _, _, _, _, _, _, _, _, hmid, _⟩ := hp'
  obtain ⟨mV, stb1, lV, lkM, sM, hwM, wzM, wblk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_lkM, r_ssM, r_hwM,
    r_wzM, hfit, hhw, hwz, hwb, hwperm, hwsz, hne, _⟩ := hmid
  have r_ss := hs.readNatField?_u32 (fld := "strstart") rfl (by deflate_schema_field_tac) hv_ss
    ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt h32.1))
  have r_lk := hs.readNatField?_u32 (fld := "lookahead") rfl (by deflate_schema_field_tac) hv_lk
    ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt h32.2.1))
  have r_hw := hs.readNatField?_u64 (fld := "high_water") rfl (by deflate_schema_field_tac) hv_hw
    ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt h32.2.2.1))
  have r_wz := hs.readNatField?_u64 (fld := "window_size") rfl (by deflate_schema_field_tac) hv_wz
    ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt h32.2.2.2))
  have e1 : sM = s := Option.some.inj (r_ssM.symm.trans r_ss)
  have e2 : lkM = look := Option.some.inj (r_lkM.symm.trans r_lk)
  have e3 : hwM = hw := Option.some.inj (r_hwM.symm.trans r_hw)
  have e4 : wzM = wz := Option.some.inj (r_wzM.symm.trans r_wz)
  subst e1 e2 e3 e4
  have hspec := fwHighWater_spec hfit hhw
  have hmin : ∀ m' : Mem, (∀ g, g ≠ "high_water" →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" g =
        readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" g) →
      ∀ str1 look' wz',
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "strstart" = some str1 →
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "lookahead" = some look' →
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "window_size" = some wz' →
      min wz' (str1 + look' + 258) ≤ fwHighWater wzM (sM + lkM) hwM := by
    intro m' hF str1 look' wz' f1 f2 f3
    rw [fw_readNat_congr (hF _ (by decide))] at f1 f2 f3
    have e1 : str1 = sM := Option.some.inj (f1.symm.trans r_ss)
    have e2 : look' = lkM := Option.some.inj (f2.symm.trans r_lk)
    have e3 : wz' = wzM := Option.some.inj (f3.symm.trans r_wz)
    subst e1 e2 e3
    exact Nat.le_trans (by omega) hspec.1
  refine ⟨vals, sM, lkM, hwM, wzM, wblk, hs, hv_hw, hv_wz, hv_ss, hv_lk, hv_win, hfit, hhw, hwz, hwb, hwperm,
    hwsz, hne, fun heq => ?_, fun _ _ m2 m3 wblk2 hnext e2 hwb2 hbw shb => ?_⟩
  · show FillWindowPostStrong prog gEnv m0 os0 m os [.ptr dw.stBid 0] .void _ _
    rw [(fw_exit_mk _ _ _).1, (fw_exit_mk _ _ _).2]
    obtain ⟨hp3, r3, hF3⟩ := fw_post0L2_hw (m2 := m1) (m3 := m1) (vals := vals) h hp r_ss r_lk r_hw r_wz hwb
      (Nat.le_refl _) (fun _ _ => rfl) hwb (fw_bwa_nil (fw_zero_len heq)) (fw_shb_refl hs) (by rw [heq]; exact hv_hw)
    exact fw_postStrong_of_post0 hp3 r3 (hmin m1 hF3)
  · show FillWindowPostStrong prog gEnv m0 os0 m os [.ptr dw.stBid 0] .void _ _
    rw [(fw_exit_mk _ _ _).1, (fw_exit_mk _ _ _).2]
    obtain ⟨hp3, r3, hF3⟩ := fw_post0L2_hw h hp r_ss r_lk r_hw r_wz hwb hnext e2 hwb2 hbw shb
      (by rw [FieldVals.set_self])
    exact fw_postStrong_of_post0 hp3 r3 (hmin m3 hF3)

end Zlib.Proof
