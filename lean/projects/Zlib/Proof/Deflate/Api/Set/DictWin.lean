import Zlib.Proof.Deflate.Fill.WindowWinXfer
import Zlib.Proof.Deflate.Api.Copy.Copy23

/-!
# `deflateSetDictionary`: `FillWindowPre` at the first `fill_window` call
(`Zlib.Proof.DeflateApiSetDictWin`)

Decoupled from the `DeflateApiSetDict*` chain: `dapiW_SDGuardOK`, `dapiW_SDClearPost`, `dapiW_SDOverPost`
are verbatim copies of `SDGuardOK` (SetDict4), `SDClearPost`, `SDOverPost` (SetDict6).
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

theorem dapiW_dmCore_congr_adler {tags : TypeEnv} {gEnv : Env}
    {m1 m2 : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (hpres : ∀ b, b ∈ dw.ownedList → m2.blocks b = m1.blocks b)
    (hsa : readField? tags m2 strmPtr "z_stream_s" "state" = readField? tags m1 strmPtr "z_stream_s" "state" ∧
           readField? tags m2 strmPtr "z_stream_s" "zalloc" = readField? tags m1 strmPtr "z_stream_s" "zalloc" ∧
           readField? tags m2 strmPtr "z_stream_s" "zfree" = readField? tags m1 strmPtr "z_stream_s" "zfree" ∧
           readField? tags m2 strmPtr "z_stream_s" "opaque" = readField? tags m1 strmPtr "z_stream_s" "opaque" ∧
           ∃ ad, readNatField? tags m2 strmPtr "z_stream_s" "adler" = some ad)
    (h : DeflateStateInvCore tags gEnv m1 strmPtr dw) :
    DeflateStateInvCore tags gEnv m2 strmPtr dw := by
  have hst : m2.blocks dw.stBid = m1.blocks dw.stBid := hpres dw.stBid (by simp [DeflateWitness.ownedList])
  have hwin : m2.blocks dw.winBid = m1.blocks dw.winBid := hpres dw.winBid (by simp [DeflateWitness.ownedList])
  have hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid := hpres dw.prevBid (by simp [DeflateWitness.ownedList])
  have hhd : m2.blocks dw.headBid = m1.blocks dw.headBid := hpres dw.headBid (by simp [DeflateWitness.ownedList])
  have hpbf : m2.blocks dw.pbufBid = m1.blocks dw.pbufBid := hpres dw.pbufBid (by simp [DeflateWitness.ownedList])
  rcases h with ⟨hnodup, hh, hs_st, hs_za, hs_zf, hs_op, _, hstrm, hstatus, hwrap, hgzhd, hsc,
    hwinf, hpbuf, hdescs, htrees, hlt, hdt, hblt, hblc, hdep, hchain, htreeSym⟩
  refine ⟨hnodup, hh.congr_blocks hst, ?_, ?_, ?_, ?_, hsa.2.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsa.1]; exact hs_st
  · rw [hsa.2.1]; exact hs_za
  · rw [hsa.2.2.1]; exact hs_zf
  · rw [hsa.2.2.2.1]; exact hs_op
  · rw [readField?_congr_block tags hst]; exact hstrm
  · simpa [readIntField?_congr_block tags hst] using hstatus
  · simpa [readIntField?_congr_block tags hst] using hwrap
  · simpa [readField?_congr_block tags hst] using hgzhd
  · rcases hsc with ⟨a1, a2, a3, a4, a5, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩
    refine ⟨a1, a2, a3, a4, a5, ?_, ?_, r3, ?_, ?_, r6, r7, ?_, r9⟩ <;>
      simp only [readNatField?_congr_block tags hst, readIntField?_congr_block tags hst] <;>
      assumption
  · rcases hwinf with ⟨wb, ws, wm, wz, h1, h2, h3, h4, b1, b2, b3, b4, b5, hw_ptr, hw_blk, hp_ptr, hp_blk, hp_ba, hp_np, hhash, hpos⟩
    refine ⟨wb, ws, wm, wz, ?_, ?_, ?_, ?_, b1, b2, b3, b4, b5, ?_, hw_blk.congr_blocks hwin,
      ?_, hp_blk.congr_blocks hprv, fun blk hb => hp_ba blk (hprv ▸ hb), hp_np.congr_block hprv, ?_, ?_⟩
    · rw [readNatField?_congr_block tags hst]; exact h1
    · rw [readNatField?_congr_block tags hst]; exact h2
    · rw [readNatField?_congr_block tags hst]; exact h3
    · rw [readNatField?_congr_block tags hst]; exact h4
    · rw [readField?_congr_block tags hst]; exact hw_ptr
    · rw [readField?_congr_block tags hst]; exact hp_ptr
    · rcases hhash with ⟨ih, hb, hs, hm, hsh, hbl, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7, f13, f14, f15, f16, f17, f18, f18a, f19⟩
      refine ⟨ih, hb, hs, hm, hsh, hbl, ?_, ?_, ?_, ?_, ?_, g1, g2, g3, g4, g5, g6, g7, ?_, hhd ▸ f14, f15, f16, f17, f18, f18a, ?_⟩
      · rw [readNatField?_congr_block tags hst]; exact f1
      · rw [readNatField?_congr_block tags hst]; exact f2
      · rw [readNatField?_congr_block tags hst]; exact f3
      · rw [readNatField?_congr_block tags hst]; exact f4
      · rw [readNatField?_congr_block tags hst]; exact f5
      · rw [readField?_congr_block tags hst]; exact f13
      · intro i hi
        rcases f19 i hi with ⟨hv, hrv, hlt⟩
        exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hrv, hlt⟩
    · rcases hpos with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wbl,
        q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
        c1, c2, c3, c4, c5, c6, d1, d2, d3, d4, d5, d6, qblk, qbytes⟩
      refine ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wbl,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        c1, c2, c3, c4, c5, c6, d1, d2, d3, d4, d5, d6, hwin ▸ qblk, qbytes⟩ <;>
        simp only [readNatField?_congr_block tags hst, readIntField?_congr_block tags hst] <;>
        assumption
  · rcases hpbuf with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
      q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14,
      c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, qblk, qkind, qperm, qsz, qal, qb1, qb2⟩
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hpbf ▸ qblk, qkind, qperm, qsz, qal, qb1, qb2⟩ <;>
      simp only [readField?_congr_block tags hst, readNatField?_congr_block tags hst, readIntField?_congr_block tags hst] <;>
      assumption
  · rcases hdescs with ⟨b1, b2, b3, l1, l2, l3, r1, r2, r3, r4, r5, r6⟩
    refine ⟨b1, b2, b3, l1, l2, l3, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [readVal_eq_of_blocks_eq tags hst] <;>
      assumption
  · rcases htrees with ⟨a1, a2, a3, a4, a5, r1, r2, r3, r4, r5, c1, c2, c3, c4⟩
    refine ⟨a1, a2, a3, a4, a5, ?_, ?_, ?_, ?_, ?_, c1, c2, c3, c4⟩ <;>
      simp only [readVal_eq_of_blocks_eq tags hst, readIntField?_congr_block tags hst] <;>
      assumption
  · intro i hi; rcases hlt i hi with ⟨fc, dl, h1, h2⟩
    exact ⟨fc, dl, by rw [readVal_eq_of_blocks_eq tags hst]; exact h1, by rw [readVal_eq_of_blocks_eq tags hst]; exact h2⟩
  · intro i hi; rcases hdt i hi with ⟨fc, dl, h1, h2⟩
    exact ⟨fc, dl, by rw [readVal_eq_of_blocks_eq tags hst]; exact h1, by rw [readVal_eq_of_blocks_eq tags hst]; exact h2⟩
  · intro i hi; rcases hblt i hi with ⟨fc, dl, h1, h2⟩
    exact ⟨fc, dl, by rw [readVal_eq_of_blocks_eq tags hst]; exact h1, by rw [readVal_eq_of_blocks_eq tags hst]; exact h2⟩
  · intro i hi; rcases hblc i hi with ⟨bv, h1⟩
    exact ⟨bv, by rw [readVal_eq_of_blocks_eq tags hst]; exact h1⟩
  · intro i hi; rcases hdep i hi with ⟨bv, h1⟩
    exact ⟨bv, by rw [readVal_eq_of_blocks_eq tags hst]; exact h1⟩
  · intro lvl mt ws hs str ins h1 h2 h3 h4 h5 h6
    simp only [readIntField?_congr_block tags hst, readNatField?_congr_block tags hst] at h1 h2 h3 h4 h5 h6
    obtain ⟨hc3, hc4⟩ := hchain lvl mt ws hs str ins h1 h2 h3 h4 h5 h6
    exact ⟨fun ho => (hc3 ho).congr_blocks hhd hprv, fun ha => (hc4 ha).congr_blocks hhd hprv⟩
  · exact htreeSym.congr_blocks hst hpbf

def dapiW_SDGuardOK (tags : TypeEnv) (m : Mem) (stBid : BlockId) (w : Int) : Prop :=
  w ≠ 2 ∧ (w = 1 → readIntField? tags m (.ptr stBid 0) "internal_state" "status" = some 42) ∧
  readNatField? tags m (.ptr stBid 0) "internal_state" "lookahead" = some 0 ∧
  (w = 0 → ∃ ss : Nat, readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
    readIntField? tags m (.ptr stBid 0) "internal_state" "block_start" = some ss)

def dapiW_SDClearPost (tags : TypeEnv) (m2 m3 : Mem) (dw : DeflateWitness) (hsize : Nat) : Prop :=
  m2.nextBlock ≤ m3.nextBlock ∧
  (∀ b, (m2.blocks b).isSome = true → b ≠ dw.stBid → b ≠ dw.headBid → m3.blocks b = m2.blocks b) ∧
  (∀ blk, m2.blocks dw.headBid = some blk → ∃ blk', m3.blocks dw.headBid = some blk' ∧ BlockMetaEq blk blk') ∧
  (∀ i < hsize, Sem.readVal tags m3 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 0#16)) ∧
  (∀ blk2, m2.blocks dw.stBid = some blk2 → ∃ blk3, m3.blocks dw.stBid = some blk3 ∧ BlockMetaEq blk2 blk3 ∧
    ∀ i, ¬ (5960 ≤ i ∧ i < 5964) → ¬ (172 ≤ i ∧ i < 176) → ¬ (152 ≤ i ∧ i < 160) → ¬ (5932 ≤ i ∧ i < 5936) →
      blk3.bytes i = blk2.bytes i) ∧
  readIntField? tags m3 (.ptr dw.stBid 0) "internal_state" "slid" = some 0 ∧
  readNatField? tags m3 (.ptr dw.stBid 0) "internal_state" "strstart" = some 0 ∧
  readIntField? tags m3 (.ptr dw.stBid 0) "internal_state" "block_start" = some 0 ∧
  readNatField? tags m3 (.ptr dw.stBid 0) "internal_state" "insert" = some 0 ∧
  (∀ b blk, m2.blocks b = none → m3.blocks b = some blk →
    m2.nextBlock ≤ b ∧ b < m3.nextBlock ∧ blk.kind = .global ∧ blk.perm = .ro)

def dapiW_SDOverPost (tags : TypeEnv) (m2 m3 : Mem) (dw : DeflateWitness) (dictOff dictOff' : Int64)
    (dlen dlen' : BitVec IntKind.u32.bits) (w : Int) (wsize hsize : Nat) : Prop :=
  (dlen.toNat < wsize ∧ m3 = m2 ∧ dictOff' = dictOff ∧ dlen' = dlen) ∨
  (wsize ≤ dlen.toNat ∧ dlen' = BitVec.ofNat 32 wsize ∧
    dictOff' = Int64.ofInt (dictOff.toInt + ((dlen.toNat - wsize : Nat) : Int)) ∧
    ((w ≠ 0 ∧ m3 = m2) ∨ (w = 0 ∧ dapiW_SDClearPost tags m2 m3 dw hsize)))

/-- `fwChanged` plus `wrap`. -/
def dapiWChanged : List String :=
  ["ins_h", "block_start", "strstart", "match_start", "lookahead", "insert", "high_water", "slid", "wrap"]

theorem dapiW_changed_ranges : ∀ f ∈ internalStateSchema.fields, f.name ∈ dapiWChanged →
    (f.off + f.sz ≤ 184 ∨ 5932 ≤ f.off) := by
  decide

theorem dapiW_fields_disjoint : ∀ g ∈ internalStateSchema.fields, g.name ∉ dapiWChanged →
    ∀ f ∈ internalStateSchema.fields, f.name ∈ dapiWChanged → g.off + g.sz ≤ f.off ∨ f.off + f.sz ≤ g.off := by
  decide

theorem dapiW_stFrame {tags : TypeEnv} {m m' : Mem} {st : BlockId} {w : List String} {blk0 blk : Block}
    (hok : StructLayoutOK tags internalStateSchema) (hcomp : StructSchemaComplete tags internalStateSchema)
    (hbo : StBytesOutside m m' st 0 internalStateSchema w) (hw : ∀ x ∈ w, x ∈ dapiWChanged)
    (hb0 : m.blocks st = some blk0) (hb : m'.blocks st = some blk) :
    (∀ g, g ∉ dapiWChanged →
      readField? tags m' (.ptr st 0) "internal_state" g = readField? tags m (.ptr st 0) "internal_state" g) ∧
    (∀ (offN : Nat) (ty : CTy), 184 ≤ offN → offN + sizeofTy tags ty ≤ 5932 →
      Sem.readVal tags m' st (Int64.ofNat offN) ty = Sem.readVal tags m st (Int64.ofNat offN) ty) := by
  refine ⟨fun g hg => ?_, fun offN ty h1 h2 => ?_⟩
  · unfold readField?
    rw [show (CTy.structTy "internal_state") = internalStateSchema.ty from rfl]
    cases hfl : fieldLayout? tags internalStateSchema.ty g with
    | none => rfl
    | some p =>
      obtain ⟨foff, fty⟩ := p
      obtain ⟨fd, hmem, hname, hoff, hty⟩ := hcomp g foff fty hfl
      subst hoff hty
      dsimp only [bind, Option.bind]
      rw [fw_int64_ofInt_nat]
      have hsz := (hok.fieldSizesAligns fd hmem).1
      refine StBytesOutside.readVal_disjoint_zero hb0 hb hbo (by have := fw_fields_off_lt fd hmem; omega) ?_
      intro f hf hfw
      rw [hsz]
      exact dapiW_fields_disjoint fd hmem (hname ▸ hg) f hf (hw _ hfw)
  · refine StBytesOutside.readVal_disjoint_zero hb0 hb hbo (by omega) ?_
    intro f hf hfw
    have := dapiW_changed_ranges f hf (hw _ hfw)
    omega

theorem dapiW_transfer {tags : TypeEnv} {gEnv : Env} {m m' : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {w : List String} {wsize hsize : Nat}
    (hok : StructLayoutOK tags internalStateSchema) (hcomp : StructSchemaComplete tags internalStateSchema)
    (hwin : DeflateWindowInv' tags gEnv m (.ptr sb soff) dw)
    (hbo : StBytesOutside m m' dw.stBid 0 internalStateSchema w) (hw : ∀ x ∈ w, x ∈ dapiWChanged)
    (hst' : ∃ blk, m'.blocks dw.stBid = some blk)
    (hsb : m'.blocks sb = m.blocks sb) (hpbf : m'.blocks dw.pbufBid = m.blocks dw.pbufBid)
    (hwmeta : ∀ wblk, m.blocks dw.winBid = some wblk → ∃ wblk', m'.blocks dw.winBid = some wblk' ∧
      BlockMetaEq wblk wblk')
    (hpmeta : ∀ pblk, m.blocks dw.prevBid = some pblk → ∃ pblk', m'.blocks dw.prevBid = some pblk' ∧
      BlockMetaEq pblk pblk')
    (hhmeta : ∀ hblk, m.blocks dw.headBid = some hblk → ∃ hblk', m'.blocks dw.headBid = some hblk' ∧
      BlockMetaEq hblk hblk')
    (r_ws : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize)
    (r_hs : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize)
    (hnp' : NonPtrBytes m' dw.prevBid (2 * wsize))
    (hhd' : ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m' dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      hv.toNat < 2 * wsize)
    (hnew : FwNewVals tags m m' dw wsize hsize)
    (hchain' : ∀ level matches_ wsize hsize strstart insert,
      readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "level" = some level →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "matches" = some matches_ →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "insert" = some insert →
      ((level ≠ 0 ∨ matches_ = 0) →
        ValidPrevChain tags m' dw.headBid dw.prevBid hsize wsize strstart) ∧
      (level = 0 ∧ matches_ = 1 →
        SlidOnceValid tags m' dw.headBid dw.prevBid hsize wsize strstart insert))
    (hstrict' : DeflateStrictHeadExtra' tags m' dw)
    (hwrap' : ∃ wr, readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "wrap" = some wr ∧ -2 ≤ wr ∧ wr ≤ 2 ∧
      (wr < 0 → readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "status" = some 666)) :
    DeflateWindowInv' tags gEnv m' (.ptr sb soff) dw := by
  obtain ⟨hcore, hbase, _⟩ := hwin
  have hst0 := hcore.2.1
  obtain ⟨stblk0, hstb0, _⟩ := hst0
  obtain ⟨stblk', hstb'⟩ := hst'
  obtain ⟨hF, hR⟩ := dapiW_stFrame hok hcomp hbo hw hstb0 hstb'
  have hN : ∀ g, g ∉ dapiWChanged →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" g = readNatField? tags m (.ptr dw.stBid 0) "internal_state" g :=
    fun g hg => by unfold readNatField?; rw [hF g hg]
  have hI : ∀ g, g ∉ dapiWChanged →
      readIntField? tags m' (.ptr dw.stBid 0) "internal_state" g = readIntField? tags m (.ptr dw.stBid 0) "internal_state" g :=
    fun g hg => by unfold readIntField?; rw [hF g hg]
  have hSF : ∀ g, readField? tags m' (.ptr sb soff) "z_stream_s" g = readField? tags m (.ptr sb soff) "z_stream_s" g :=
    fun g => readField?_congr_block tags hsb
  have hSN : ∀ g, readNatField? tags m' (.ptr sb soff) "z_stream_s" g = readNatField? tags m (.ptr sb soff) "z_stream_s" g :=
    fun g => readNatField?_congr_block tags hsb
  have hR16 : ∀ offN, 184 ≤ offN → offN + 2 ≤ 5932 →
      Sem.readVal tags m' dw.stBid (Int64.ofNat offN) (.int .u16) = Sem.readVal tags m dw.stBid (Int64.ofNat offN) (.int .u16) :=
    fun offN h1 h2 => hR offN _ h1 (by rw [sizeofTy_int]; exact h2)
  have hR8 : ∀ offN, 184 ≤ offN → offN + 1 ≤ 5932 →
      Sem.readVal tags m' dw.stBid (Int64.ofNat offN) (.int .u8) = Sem.readVal tags m dw.stBid (Int64.ofNat offN) (.int .u8) :=
    fun offN h1 h2 => hR offN _ h1 (by rw [sizeofTy_int]; exact h2)
  have hR32 : ∀ offN, 184 ≤ offN → offN + 4 ≤ 5932 →
      Sem.readVal tags m' dw.stBid (Int64.ofNat offN) (.int .i32) = Sem.readVal tags m dw.stBid (Int64.ofNat offN) (.int .i32) :=
    fun offN h1 h2 => hR offN _ h1 (by rw [sizeofTy_int]; exact h2)
  have hRp : ∀ offN (el : CTy), 184 ≤ offN → offN + 8 ≤ 5932 →
      Sem.readVal tags m' dw.stBid (Int64.ofNat offN) (.ptr el) = Sem.readVal tags m dw.stBid (Int64.ofNat offN) (.ptr el) :=
    fun offN el h1 h2 => hR offN _ h1 (by rw [sizeofTy_ptr]; exact h2)
  rcases hcore with ⟨hnd, hst_rw, r_state, r_zalloc, r_zfree, ⟨op, r_op, hop⟩, ⟨ad, r_ad⟩, r_strm,
    ⟨status, r_status, hstatus⟩, ⟨wrap, r_wrap, hwr1, hwr2⟩, ⟨gzhd, r_gzhd, hgz⟩,
    ⟨gzidx, method, lastFlush, level, strategy, r_gzidx, r_method, hmeth, r_lf, r_lvl, hl1, hl2, r_strat, hs1, hs2⟩,
    hwg, hpg, hsd, hlmc, harr1, harr2, harr3, harr4, harr5, _, hsym⟩
  rcases hwg with ⟨wbits, wsize0, wmask, winSize, r_wb, r_ws0, r_wm, r_wsz, h9, h15, hws_eq, hwm_eq, hwinsz, r_win,
    hwin_rw, r_prev, hprev_rw, hpev, _, hhash, hgrp⟩
  have e_ws : wsize = wsize0 := Option.some.inj (r_ws.symm.trans r_ws0)
  subst e_ws
  rcases hhash with ⟨insH, hbits, hsize0, hmask, hshift, hblk, _, r_hb, r_hs0, r_hm, r_hsh, h8, h16, hhs_eq, hhm_eq,
    hsh1, hsh2, _, r_head, hhb, hhk, hhp, hhsz, hhal, hhev, _⟩
  have e_hs : hsize = hsize0 := Option.some.inj (r_hs.symm.trans r_hs0)
  subst e_hs
  rcases hgrp with ⟨blockStart, matchLen, prevMatch, matchAvail, strstart, matchStart, lookahead, prevLen,
    maxChain, maxLazy, goodMatch, niceMatch, insert, slid, highWater, wblk, _, r_ml, r_pm, r_ma, _, _, _, r_pl,
    r_mc, r_mlz, r_gm, r_nm, _, _, _, _, _, _, _, _, _, hma01, _, hpl, hml, _, _, hwb, _⟩
  obtain ⟨s', l', i', hw', ih', ms', bs', sl', wblk2, r_ss', r_lk', r_ins', r_hw', r_ih', r_ms', r_bs', r_sl',
    n1, n2, n3, n4, n5, n6, n7, n8, nma, n3l, hwb2, hinit2⟩ := hnew
  rcases hst_rw with ⟨stw, hstw, hstk, hstp, hstsz, hstal⟩
  rw [hstb0] at hstw; cases hstw
  obtain ⟨stm, _⟩ := hbo stblk0 stblk' hstb0 hstb'
  rcases hwin_rw with ⟨wb0, hwb0, hwk, hwp, hwsz, hwal⟩
  obtain ⟨wb1, hwb1, hwm⟩ := hwmeta wb0 hwb0
  have hwbe : wb1 = wblk2 := Option.some.inj (hwb1.symm.trans hwb2)
  subst hwbe
  rcases hprev_rw with ⟨pb0, hpb0, hpk, hpp, hpsz, hpal⟩
  obtain ⟨pb1, hpb1, hpm⟩ := hpmeta pb0 hpb0
  obtain ⟨hb1, hhb1, hhm⟩ := hhmeta hblk hhb
  rcases hpg with ⟨litBuf, pbufSize, pOutOff, pending, symNext, symEnd, optLen, staticLen, matches_, biBuf, biValid,
    biUsed, pblk, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
    c11, c12, hpb, hpbk, hpbp, hpbsz, hpbal, hpend, hsymb⟩
  rcases hsd with ⟨b1, b2, b3, g1, g2, g3, v1, v2, v3, v4, v5, v6⟩
  rcases hlmc with ⟨lmc, dmc, blmc, heapLen, heapMax, l1, l2, l3, l4, l5, l6, l7, l8, l9⟩
  rcases hsym with ⟨sLit, sNext, sOpt, sStat, spblk, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12⟩
  refine ⟨⟨hnd,
    ⟨stblk', hstb', stm.2.2.2.1.trans hstk, stm.2.2.1.trans hstp, by rw [stm.1]; exact hstsz,
      by rw [stm.2.1]; exact hstal⟩,
    (hSF _).trans r_state, (hSF _).trans r_zalloc, (hSF _).trans r_zfree, ⟨op, (hSF _).trans r_op, hop⟩,
    ⟨ad, (hSN _).trans r_ad⟩, (hF _ (by decide)).trans r_strm,
    ⟨status, (hI _ (by decide)).trans r_status, hstatus⟩, hwrap',
    ⟨gzhd, (hF _ (by decide)).trans r_gzhd, hgz⟩,
    ⟨gzidx, method, lastFlush, level, strategy, (hN _ (by decide)).trans r_gzidx, (hN _ (by decide)).trans r_method,
      hmeth, (hI _ (by decide)).trans r_lf, (hI _ (by decide)).trans r_lvl, hl1, hl2,
      (hI _ (by decide)).trans r_strat, hs1, hs2⟩,
    ⟨wbits, wsize, wmask, winSize, (hN _ (by decide)).trans r_wb, (hN _ (by decide)).trans r_ws0,
      (hN _ (by decide)).trans r_wm, (hN _ (by decide)).trans r_wsz, h9, h15, hws_eq, hwm_eq, hwinsz,
      (hF _ (by decide)).trans r_win,
      ⟨wb1, hwb1, hwm.2.2.2.1.trans hwk, hwm.2.2.1.trans hwp, by rw [hwm.1]; exact hwsz, by rw [hwm.2.1]; exact hwal⟩,
      (hF _ (by decide)).trans r_prev,
      ⟨pb1, hpb1, hpm.2.2.2.1.trans hpk, hpm.2.2.1.trans hpp, by rw [hpm.1]; exact hpsz, by rw [hpm.2.1]; exact hpal⟩,
      fun pblk' hp => by rw [hpb1] at hp; cases hp; rw [hpm.2.2.2.2]; exact hpev pb0 hpb0,
      hnp',
      ⟨ih', hbits, hsize, hmask, hshift, hb1, r_ih', (hN _ (by decide)).trans r_hb, (hN _ (by decide)).trans r_hs0,
        (hN _ (by decide)).trans r_hm, (hN _ (by decide)).trans r_hsh, h8, h16, hhs_eq, hhm_eq, hsh1, hsh2, n8,
        (hF _ (by decide)).trans r_head, hhb1, hhm.2.2.2.1.trans hhk, hhm.2.2.1.trans hhp,
        by rw [hhm.1]; exact hhsz, by rw [hhm.2.1]; exact hhal, by rw [hhm.2.2.2.2]; exact hhev, hhd'⟩,
      ⟨bs', matchLen, prevMatch, matchAvail, s', ms', l', prevLen, maxChain, maxLazy, goodMatch, niceMatch, i', sl',
        hw', wb1, r_bs', (hN _ (by decide)).trans r_ml, (hN _ (by decide)).trans r_pm, (hI _ (by decide)).trans r_ma,
        r_ss', r_ms', r_lk', (hN _ (by decide)).trans r_pl, (hN _ (by decide)).trans r_mc,
        (hN _ (by decide)).trans r_mlz, (hN _ (by decide)).trans r_gm, (hI _ (by decide)).trans r_nm, r_ins', r_sl',
        r_hw', n1, by rw [hwinsz]; exact n2, by rw [hwinsz]; exact n3, n4, n5, n6, hma01,
        (nma matchAvail matchLen r_ma r_ml).1, hpl, hml, n7, (nma matchAvail matchLen r_ma r_ml).2.1, hwb1,
        hinit2⟩⟩,
    ⟨litBuf, pbufSize, pOutOff, pending, symNext, symEnd, optLen, staticLen, matches_, biBuf, biValid, biUsed, pblk,
      (hN _ (by decide)).trans q1, (hN _ (by decide)).trans q2, (hF _ (by decide)).trans q3,
      (hF _ (by decide)).trans q4, (hN _ (by decide)).trans q5, (hF _ (by decide)).trans q6,
      (hN _ (by decide)).trans q7, (hN _ (by decide)).trans q8, (hN _ (by decide)).trans q9,
      (hN _ (by decide)).trans q10, (hN _ (by decide)).trans q11, (hN _ (by decide)).trans q12,
      (hI _ (by decide)).trans q13, (hI _ (by decide)).trans q14, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
      hpbf.trans hpb, hpbk, hpbp, hpbsz, hpbal, hpend, hsymb⟩,
    ⟨b1, b2, b3, g1, g2, g3, (hRp 2904 _ (by decide) (by decide)).trans v1, (hRp 2920 _ (by decide) (by decide)).trans v2,
      (hRp 2928 _ (by decide) (by decide)).trans v3, (hRp 2944 _ (by decide) (by decide)).trans v4,
      (hRp 2952 _ (by decide) (by decide)).trans v5, (hRp 2968 _ (by decide) (by decide)).trans v6⟩,
    ⟨lmc, dmc, blmc, heapLen, heapMax, (hR32 2912 (by decide) (by decide)).trans l1,
      (hR32 2936 (by decide) (by decide)).trans l2, (hR32 2960 (by decide) (by decide)).trans l3,
      (hI _ (by decide)).trans l4, (hI _ (by decide)).trans l5, l6, l7, l8, l9⟩,
    fun i hi => let ⟨fc, dl, e1, e2⟩ := harr1 i hi
      ⟨fc, dl, (hR16 _ (by omega) (by omega)).trans e1, (hR16 _ (by omega) (by omega)).trans e2⟩,
    fun i hi => let ⟨fc, dl, e1, e2⟩ := harr2 i hi
      ⟨fc, dl, (hR16 _ (by omega) (by omega)).trans e1, (hR16 _ (by omega) (by omega)).trans e2⟩,
    fun i hi => let ⟨fc, dl, e1, e2⟩ := harr3 i hi
      ⟨fc, dl, (hR16 _ (by omega) (by omega)).trans e1, (hR16 _ (by omega) (by omega)).trans e2⟩,
    fun i hi => let ⟨bv, e1⟩ := harr4 i hi; ⟨bv, (hR16 _ (by omega) (by omega)).trans e1⟩,
    fun i hi => let ⟨bv, e1⟩ := harr5 i hi; ⟨bv, (hR8 _ (by omega) (by omega)).trans e1⟩,
    hchain',
    ⟨sLit, sNext, sOpt, sStat, spblk, (hN _ (by decide)).trans y1, (hN _ (by decide)).trans y2,
      (hN _ (by decide)).trans y3, (hN _ (by decide)).trans y4, hpbf.trans y5, y6, y7, y8, y9,
      fun i hi => (hR16 _ (by omega) (by omega)).trans (y10 i hi),
      fun i hi => (hR16 _ (by omega) (by omega)).trans (y11 i hi),
      fun i hi => (hR16 _ (by omega) (by omega)).trans (y12 i hi)⟩⟩,
    ⟨fun st bv e1 e2 => hbase.1 st bv ((hI _ (by decide)).symm.trans e1) ((hI _ (by decide)).symm.trans e2),
     fun hg st e1 => hbase.2.1 ((hF _ (by decide)).symm.trans hg) st ((hI _ (by decide)).symm.trans e1),
     fun ml ma la lv strat lf bsv ssv insv e1 e2 e3 e4 e5 e6 e7 e8 e9 => ?_⟩, hstrict'⟩
  have ela : la = l' := Option.some.inj (e3.symm.trans r_lk')
  have ebs : bsv = bs' := Option.some.inj (e7.symm.trans r_bs')
  have ess : ssv = s' := Option.some.inj (e8.symm.trans r_ss')
  have eins : insv = i' := Option.some.inj (e9.symm.trans r_ins')
  subst ela ebs ess eins
  obtain ⟨_, _, k3, k4⟩ := nma ma ml ((hI _ (by decide)).symm.trans e2) ((hN _ (by decide)).symm.trans e1)
  exact ⟨k3, fun hma => k4 hma lv strat lf ((hI _ (by decide)).symm.trans e4) ((hI _ (by decide)).symm.trans e5)
    ((hI _ (by decide)).symm.trans e6), n3l⟩

/-! ## Generic helpers -/

theorem dapiW_lib_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m1 m2 : Mem} {os : OSState}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m1 os) (S : BlockId → Prop)
    (heq : ∀ b, ¬ S b → (m1.blocks b).isSome = true → m2.blocks b = m1.blocks b)
    (hS : ∀ b, S b → ∃ blk blk', m1.blocks b = some blk ∧ blk.perm = .rw ∧ m2.blocks b = some blk' ∧
      BlockMetaEq blk blk') :
    LibGlobalsOk prog gEnv m0 os0 m2 os := by
  rcases hlib with ⟨hall, hnon, hbase⟩
  refine ⟨hall, hnon, ⟨fun b hm0 hne => ?_, hbase.errnoBlkEq, ?_, fun _ hf => False.elim hf,
    fun _ _ hf => False.elim hf, fun _ _ hf => nomatch hf⟩⟩
  · by_cases hs : S b
    · exfalso
      obtain ⟨blk, _, hb1, hp, _, _⟩ := hS b hs
      have e := hbase.roGlobals b hm0 hne
      obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp hm0
      have e2 : some blk = some b0 := hb1.symm.trans (e.trans hb0)
      cases e2
      have := (hnon.1 b blk hb0 hne).1
      rw [hp] at this; cases this
    · rw [heq b hs (by rw [hbase.roGlobals b hm0 hne]; exact hm0)]; exact hbase.roGlobals b hm0 hne
  · obtain ⟨eb, heb, h1, h2, h3, h4⟩ := hbase.errnoValid
    by_cases hs : S os.errnoBlk
    · obtain ⟨blk, blk', hb1, _, hb2, hm⟩ := hS _ hs
      rw [heb] at hb1; cases hb1
      exact ⟨blk', hb2, hm.1.trans h1, hm.2.1.trans h2, hm.2.2.1.trans h3, hm.2.2.2.1.trans h4⟩
    · exact ⟨eb, (heq _ hs (by rw [heb]; rfl)).trans heb, h1, h2, h3, h4⟩

theorem dapiW_lib_mut {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m1 m2 : Mem} {os : OSState}
    {b : BlockId} {lo hi : Nat} {blk : Block}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m1 os) (hmut : MemMutRange m1 m2 b lo hi)
    (hb : m1.blocks b = some blk) (hp : blk.perm = .rw) :
    LibGlobalsOk prog gEnv m0 os0 m2 os := by
  refine dapiW_lib_step hlib (· = b) (fun x hx _ => hmut.2.1 x hx) (fun x hx => ?_)
  subst hx
  obtain ⟨blk', hb', hm, _⟩ := hmut.2.2 blk hb
  exact ⟨blk, blk', hb, hp, hb', hm⟩

def dapiW_isArr : CTy → Bool
  | .array _ _ => true
  | _ => false

theorem dapiW_nonarr {t : CTy} (h : dapiW_isArr t.unqual = false) : ∀ e n, t.unqual ≠ .array e n := by
  intro e n hh; rw [hh] at h; cases h

/-- `z_stream` field read across a byte-range mutation of the stream block that misses the field. -/
theorem dapiW_rdZ {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {ma mb : Mem} {sb : BlockId} {soff : Int64} {lo hi : Nat}
    (htc : TypedCell prog.tags ma (.ptr sb soff) (.structTy "z_stream_s"))
    (hmut : MemMutRange ma mb sb lo hi)
    (fld : String) (fd : FieldDesc) (hf : zStreamSchema.field? fld = some fd)
    (hna : dapiW_isArr fd.ty.unqual = false) (hlt : fd.off + fd.sz ≤ 112)
    (hd : soff.toInt.toNat + fd.off + fd.sz ≤ lo ∨ hi ≤ soff.toInt.toNat + fd.off) :
    readField? prog.tags mb (.ptr sb soff) "z_stream_s" fld = readField? prog.tags ma (.ptr sb soff) "z_stream_s" fld := by
  have hok_s := zStreamLayoutOK_of_init h
  obtain ⟨_, _, sblk, hsp, hsb0, _, hsin, _⟩ := htc
  cases hsp
  obtain ⟨blk1, hb1, hm1, hby1⟩ := hmut.2.2 sblk hsb0
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl := hok_s.fieldLayoutSome fd hmem
  rw [hname] at hfl
  have hsz_fd := (hok_s.fieldSizesAligns fd hmem).1
  have hzs : sizeofTy prog.tags (CTy.structTy "z_stream_s") = 112 := hok_s.sizeEq
  rw [hzs] at hsin
  obtain ⟨hs0, hssz⟩ := inBounds_iff.mp hsin
  have hslt := sblk.sizeLt
  rw [ptrDiffLimit_val] at hslt
  unfold readField?
  rw [show (CTy.structTy "z_stream_s") = zStreamSchema.ty from rfl, hfl]
  dsimp only [bind, Option.bind]
  have es : (Int64.ofInt (soff.toInt + (fd.off : Int))).toInt = soff.toInt + fd.off :=
    int64_ofInt_toInt (by omega) (by omega)
  refine dapi_readVal_cross2 hsb0 hb1 (fun al _ => by simp only [Mem.isAligned, hm1.2.2.2.2])
    (by rw [es]; omega) (by rw [es]; omega) (by rw [es, hsz_fd]; omega) (by rw [es, hsz_fd, hm1.1]; omega)
    (dapiW_nonarr hna) ?_
  intro i hi
  rw [hsz_fd] at hi
  exact hby1 _ (by rw [es]; omega)

theorem dapiW_nat_of_eq {tags : TypeEnv} {m1 m2 : Mem} {p : Val} {st f : String}
    (e : readField? tags m2 p st f = readField? tags m1 p st f) :
    readNatField? tags m2 p st f = readNatField? tags m1 p st f := by
  unfold readNatField?; rw [e]

theorem dapiW_int_of_eq {tags : TypeEnv} {m1 m2 : Mem} {p : Val} {st f : String}
    (e : readField? tags m2 p st f = readField? tags m1 p st f) :
    readIntField? tags m2 p st f = readIntField? tags m1 p st f := by
  unfold readIntField?; rw [e]

/-- Fields outside `w` are pairwise byte-disjoint from the fields in `w`. -/
def dapiW_Disj (w : List String) : Prop :=
  ∀ gd ∈ internalStateSchema.fields, gd.name ∉ w →
    ∀ f ∈ internalStateSchema.fields, f.name ∈ w → gd.off + gd.sz ≤ f.off ∨ f.off + f.sz ≤ gd.off

theorem dapiW_disj_wrap : dapiW_Disj ["wrap"] := by unfold dapiW_Disj; decide

theorem dapiW_disj_clr : dapiW_Disj ["slid", "strstart", "block_start", "insert"] := by unfold dapiW_Disj; decide

theorem dapiW_disj_both : dapiW_Disj (["wrap"] ++ ["slid", "strstart", "block_start", "insert"]) := by
  unfold dapiW_Disj; decide

theorem dapiW_stFrameW {tags : TypeEnv} {m m' : Mem} {st : BlockId} {w : List String} {blk0 blk : Block}
    (hok : StructLayoutOK tags internalStateSchema) (hcomp : StructSchemaComplete tags internalStateSchema)
    (hbo : StBytesOutside m m' st 0 internalStateSchema w) (hD : dapiW_Disj w)
    (hb0 : m.blocks st = some blk0) (hb : m'.blocks st = some blk) :
    ∀ g, g ∉ w →
      readField? tags m' (.ptr st 0) "internal_state" g = readField? tags m (.ptr st 0) "internal_state" g := by
  intro g hg
  unfold readField?
  rw [show (CTy.structTy "internal_state") = internalStateSchema.ty from rfl]
  cases hfl : fieldLayout? tags internalStateSchema.ty g with
  | none => rfl
  | some p =>
    obtain ⟨foff, fty⟩ := p
    obtain ⟨fd, hmem, hname, hoff, hty⟩ := hcomp g foff fty hfl
    subst hoff hty
    dsimp only [bind, Option.bind]
    rw [fw_int64_ofInt_nat]
    have hsz := (hok.fieldSizesAligns fd hmem).1
    refine StBytesOutside.readVal_disjoint_zero hb0 hb hbo (by have := fw_fields_off_lt fd hmem; omega) ?_
    intro f hf hfw
    rw [hsz]
    exact hD fd hmem (by rw [hname]; exact hg) f hf hfw

/-- Facts of the window invariant at `m` read back in the shape of `FwNewVals` (with `m' = m`). -/
theorem dapiW_self {tags : TypeEnv} {gEnv : Env} {m : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {wsize hsize : Nat}
    (hwin : DeflateWindowInv' tags gEnv m (.ptr sb soff) dw)
    (r_ws : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize)
    (r_hs : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize) :
    FwNewVals tags m m dw wsize hsize ∧ NonPtrBytes m dw.prevBid (2 * wsize) ∧
    (∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      hv.toNat < 2 * wsize) ∧
    (∀ level matches_ wsize hsize strstart insert,
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some level →
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "matches" = some matches_ →
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart →
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "insert" = some insert →
      ((level ≠ 0 ∨ matches_ = 0) →
        ValidPrevChain tags m dw.headBid dw.prevBid hsize wsize strstart) ∧
      (level = 0 ∧ matches_ = 1 →
        SlidOnceValid tags m dw.headBid dw.prevBid hsize wsize strstart insert)) ∧
    (∃ lv st lf, readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some lv ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "strategy" = some st ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf) ∧
    512 ≤ wsize ∧ wsize ≤ 32768 := by
  obtain ⟨hcore, hbase, _⟩ := hwin
  rcases hcore with ⟨_, _, _, _, _, _, _, _, _, _, _,
    ⟨gzidx, method, lastFlush, level, strategy, _, _, _, r_lf, r_lvl, _, _, r_strat, _, _⟩,
    hwg, _, _, _, _, _, _, _, _, hch, _⟩
  rcases hwg with ⟨wbits, wsize0, wmask, winSize, _, r_ws0, _, _, h9, h15, hws_eq, _, hwinsz, _, _, _, _, _, hnp,
    hhash, hgrp⟩
  have e_ws : wsize = wsize0 := Option.some.inj (r_ws.symm.trans r_ws0)
  subst e_ws
  rcases hhash with ⟨insH, hbits, hsize0, _, _, hblk, r_ih, _, r_hs0, _, _, _, _, _, _, _, _, hih, _, _, _, _, _, _, _,
    hhv⟩
  have e_hs : hsize = hsize0 := Option.some.inj (r_hs.symm.trans r_hs0)
  subst e_hs
  rcases hgrp with ⟨blockStart, matchLen, prevMatch, matchAvail, strstart, matchStart, lookahead, prevLen,
    maxChain, maxLazy, goodMatch, niceMatch, insert, slid, highWater, wblk, r_bs, r_ml, _, r_ma, r_ss, r_ms, r_lk, _,
    _, _, _, _, r_ins, r_sl, r_hw, g1, g2, g3, g4, g5, g6, _, hma1, _, _, hsl01, hdist, hwb, hinit⟩
  have hb3 := hbase.2.2 matchLen matchAvail lookahead level strategy lastFlush blockStart strstart insert
    r_ml r_ma r_lk r_lvl r_strat r_lf r_bs r_ss r_ins
  have hw1 : 2 ^ 9 ≤ wsize := hws_eq ▸ Nat.pow_le_pow_right (by decide) h9
  have hw2 : wsize ≤ 2 ^ 15 := hws_eq ▸ Nat.pow_le_pow_right (by decide) h15
  refine ⟨⟨strstart, lookahead, insert, highWater, insH, matchStart, blockStart, slid, wblk, r_ss, r_lk, r_ins, r_hw,
    r_ih, r_ms, r_bs, r_sl, g1, by rw [← hwinsz]; exact g2, by rw [← hwinsz]; exact g3, g4, g5, g6, hsl01, hih,
    fun ma ml e_ma e_ml => ?_, hb3.2.2, hwb, hinit⟩, hnp, hhv, hch, ⟨level, strategy, lastFlush, r_lvl, r_strat, r_lf⟩,
    by simpa using hw1, by simpa using hw2⟩
  have e1 : ma = matchAvail := Option.some.inj (e_ma.symm.trans r_ma)
  have e2 : ml = matchLen := Option.some.inj (e_ml.symm.trans r_ml)
  subst e1 e2
  refine ⟨hma1, hdist, hb3.1, fun hma lv st lf f1 f2 f3 => ?_⟩
  have el : lv = level := Option.some.inj (f1.symm.trans r_lvl)
  have es : st = strategy := Option.some.inj (f2.symm.trans r_strat)
  have ef : lf = lastFlush := Option.some.inj (f3.symm.trans r_lf)
  subst el es ef
  exact hb3.2.1 hma

theorem dapiW_fwNewVals_congr {tags : TypeEnv} {m m' : Mem} {dw : DeflateWitness} {wsize hsize : Nat}
    (hnv : FwNewVals tags m m dw wsize hsize)
    (heq : ∀ g ∈ fwChanged, readField? tags m' (.ptr dw.stBid 0) "internal_state" g =
      readField? tags m (.ptr dw.stBid 0) "internal_state" g)
    (hwb : m'.blocks dw.winBid = m.blocks dw.winBid) :
    FwNewVals tags m m' dw wsize hsize := by
  obtain ⟨ss, lk, ins, hw, ih, ms, bs, sl, wblk, r_ss, r_lk, r_ins, r_hw, r_ih, r_ms, r_bs, r_sl,
    n1, n2, n3, n4, n5, n6, n7, n8, nma, n3l, hwb0, hinit⟩ := hnv
  exact ⟨ss, lk, ins, hw, ih, ms, bs, sl, wblk,
    (dapiW_nat_of_eq (heq _ (by decide))).trans r_ss, (dapiW_nat_of_eq (heq _ (by decide))).trans r_lk,
    (dapiW_nat_of_eq (heq _ (by decide))).trans r_ins, (dapiW_nat_of_eq (heq _ (by decide))).trans r_hw,
    (dapiW_nat_of_eq (heq _ (by decide))).trans r_ih, (dapiW_nat_of_eq (heq _ (by decide))).trans r_ms,
    (dapiW_int_of_eq (heq _ (by decide))).trans r_bs, (dapiW_int_of_eq (heq _ (by decide))).trans r_sl,
    n1, n2, n3, n4, n5, n6, n7, n8, nma, n3l, hwb.trans hwb0, hinit⟩

/-- The eleven reads of the rest predicate from the core invariant. -/
theorem dapiW_core_reads {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (h : DeflateStateInvCore tags gEnv m strmPtr dw) :
    ∃ (sn se ss : Nat) (bs lv bv ma : Int) (pl ml : Nat) (st lf : Int),
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_end" = some se ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bs ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some lv ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some ma ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "prev_length" = some pl ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "match_length" = some ml ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "status" = some st ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf := by
  rcases h with ⟨_, _, _, _, _, _, _, _, ⟨st, hst, _⟩, _, _, ⟨_, _, lf, lv, _, _, _, _, hlf, hlv, _, _, _, _, _⟩,
    hwinf, hpend, _⟩
  rcases hwinf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩
  rcases hpos with ⟨bs, ml, _, ma, ss, _, _, pl, _, _, _, _, _, _, _, _, hbs, hml, _, hma, hss, _, _, hpl, _⟩
  rcases hpend with ⟨_, _, _, _, sn, se, _, _, _, _, bv, _, _, _, _, _, _, _, _, hsn, hse, _, _, _, _, hbv, _⟩
  exact ⟨sn, se, ss, bs, lv, bv, ma, pl, ml, st, lf, hsn, hse, hss, hbs, hlv, hbv, hma, hpl, hml, hst, hlf⟩

theorem dapiW_fwNewVals_clear {tags : TypeEnv} {gEnv : Env} {m m' : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {wsize hsize : Nat}
    (hwin : DeflateWindowInv' tags gEnv m (.ptr sb soff) dw)
    (r_ws : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize)
    (r_hs : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize)
    (hlk0 : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0)
    (hss : ∃ ss : Nat, readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some ss)
    (heq : ∀ g ∈ ["lookahead", "high_water", "ins_h", "match_start"],
      readField? tags m' (.ptr dw.stBid 0) "internal_state" g = readField? tags m (.ptr dw.stBid 0) "internal_state" g)
    (hwb : m'.blocks dw.winBid = m.blocks dw.winBid)
    (z_ss : readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "strstart" = some 0)
    (z_bs : readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "block_start" = some 0)
    (z_ins : readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "insert" = some 0)
    (z_sl : readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "slid" = some 0)
    (hslk : DeflateRestSlack tags m dw) :
    FwNewVals tags m m' dw wsize hsize := by
  obtain ⟨⟨strstart, look, ins, hw, insH, ms, bs, sl, wblk, r_ss, r_lk, r_ins, r_hw, r_ih, r_ms, r_bs, r_sl,
    n1, n2, n3, n4, n5, n6, n7, n8, nma, n3l, hwb0, hinit⟩, _, _, _, ⟨lv, st, lf, f1, f2, f3⟩, _, _⟩ :=
    dapiW_self hwin r_ws r_hs
  have elk : look = 0 := Option.some.inj (r_lk.symm.trans hlk0)
  subst elk
  obtain ⟨ss, e1, e2⟩ := hss
  have ess : ss = strstart := Option.some.inj (e1.symm.trans r_ss)
  subst ess
  have ebs : (ss : Int) = bs := Option.some.inj (e2.symm.trans r_bs)
  refine ⟨0, 0, 0, hw, insH, ms, 0, 0, wblk, z_ss, (dapiW_nat_of_eq (heq _ (by decide))).trans r_lk, z_ins,
    (dapiW_nat_of_eq (heq _ (by decide))).trans r_hw, (dapiW_nat_of_eq (heq _ (by decide))).trans r_ih,
    (dapiW_nat_of_eq (heq _ (by decide))).trans r_ms, z_bs, z_sl, Nat.le_refl 0, by omega, n3, Nat.zero_le _,
    by omega, by omega, Or.inl rfl, n8, fun ma ml e_ma e_ml => ?_, fun h3 => absurd h3 (by decide),
    hwb.trans hwb0, hinit⟩
  obtain ⟨_, _, h3, h4⟩ := nma ma ml e_ma e_ml
  have hne : ma ≠ 1 := fun hma => by
    obtain ⟨sn', se', ss', bs', lv', bv', ma', pl', ml', st', lf', r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ :=
      dapiW_core_reads hwin.1
    have hI6 := (hslk sn' se' ss' bs' lv' bv' ma' pl' ml' st' lf' r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11).2.2.2.2.2.1
    have e7 : ma' = ma := Option.some.inj (r7.symm.trans e_ma)
    have e3 : ss' = ss := Option.some.inj (r3.symm.trans r_ss)
    have e4 : bs' = bs := Option.some.inj (r4.symm.trans r_bs)
    subst e7 e3 e4
    have := hI6 hma
    omega
  exact ⟨fun hma => absurd hma hne, fun hma => absurd hma.1 hne, fun h3m => absurd (h3 h3m).1 hne,
    fun hma => absurd hma hne⟩

theorem dapiW_noReach {tags : TypeEnv} {m : Mem} {hb pb : BlockId} {hsize wsize bound p : Nat}
    (hz : ∀ i < hsize, Sem.readVal tags m hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 0#16))
    (hr : PrevReachable tags m hb pb hsize wsize bound p) : False := by
  induction hr with
  | head hi hpos _ _ hrv =>
    rw [hz _ hi] at hrv
    have e := eq_of_heq (Val.int.inj (Option.some.inj hrv)).2
    subst e; simp at hpos
  | step _ _ _ _ _ ih => exact ih

theorem dapiW_noSlidReach {tags : TypeEnv} {m : Mem} {hb pb : BlockId} {hsize wsize bound p : Nat}
    (hz : ∀ i < hsize, Sem.readVal tags m hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 0#16))
    (hr : SlidPrevReachable tags m hb pb hsize wsize bound p) : False := by
  induction hr with
  | head hi hpos _ _ hrv =>
    rw [hz _ hi] at hrv
    have e := eq_of_heq (Val.int.inj (Option.some.inj hrv)).2
    subst e; simp at hpos
  | step _ _ _ _ _ ih => exact ih

theorem dapiW_chain_zero {tags : TypeEnv} {m : Mem} {hb pb : BlockId} {hsize wsize ss ins : Nat}
    (hz : ∀ i < hsize, Sem.readVal tags m hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 0#16)) :
    ValidPrevChain tags m hb pb hsize wsize ss ∧ SlidOnceValid tags m hb pb hsize wsize ss ins :=
  ⟨⟨fun i hi => ⟨0#16, hz i hi, by simp⟩, fun _ hp => (dapiW_noReach hz hp).elim⟩,
   ⟨fun i hi => ⟨0#16, hz i hi, Or.inl (by simp)⟩, fun _ hp => (dapiW_noSlidReach hz hp).elim⟩⟩

def dapiW_zFd (n : String) : FieldDesc := (zStreamSchema.field? n).getD ⟨"", 0, .void, 0, 0⟩

set_option maxHeartbeats 8000000 in
/-- `FillWindowPre` at the first `fill_window(s)` of `deflateSetDictionary` (the body of `SDWinInv`, plus the
premise that `strm->adler` holds an initialised `uLong` after the `adler32` update). -/
theorem dapiW_sdWinInv2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
  ∀ (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (dictB : BlockId) (dictOff : Int64) (dlen : BitVec IntKind.u32.bits) (w : Int) (mR m1 m2 m3 : Mem) (dictOff' : Int64)
    (dlen' : BitVec IntKind.u32.bits) (wsize hsize : Nat),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw →
    ((∃ dt, readIntField? prog.tags mc (.ptr sb soff) "z_stream_s" "data_type" = some dt) ∧
      DeflateRestSlack prog.tags mc dw) → sb ∉ dw.ownedList →
    (∃ v, readField? prog.tags mc (.ptr sb soff) "z_stream_s" "next_in" = some v) →
    (∃ n, readNatField? prog.tags mc (.ptr sb soff) "z_stream_s" "avail_in" = some n) →
    (∃ n, readNatField? prog.tags mc (.ptr sb soff) "z_stream_s" "total_in" = some n) →
    Readable mc (.ptr dictB dictOff) dlen.toNat →
    DisjointFrom (.ptr dictB dictOff) (fun b => b ∈ dw.ownedList ∨ b = sb) →
    readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "wrap" = some w →
    dapiW_SDGuardOK prog.tags mc dw.stBid w →
    ROExt mc mR → MemMutRange mR m1 sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 96 + 8) →
    (∃ ad, readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "adler" = some ad) →
    MemMutRange m1 m2 dw.stBid ((0 : Int64).toInt.toNat + (dcFd "wrap").off)
      ((0 : Int64).toInt.toNat + (dcFd "wrap").off + (dcFd "wrap").sz) →
    StructAt prog.tags m2 dw.stBid 0 internalStateSchema true (FieldVals.empty.set "wrap" (.int .i32 0)) →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    dapiW_SDOverPost prog.tags m2 m3 dw dictOff dictOff' dlen dlen' w wsize hsize →
    ∀ (mA m4 : Mem), MemMutRange m3 mA sb (soff.toInt.toNat + 8) (soff.toInt.toNat + 8 + 4) →
    MemMutRange mA m4 sb (soff.toInt.toNat + 0) (soff.toInt.toNat + 0 + 8) →
    StructAt prog.tags m4 sb soff zStreamSchema true
      ((FieldVals.empty.set "avail_in" (.int .u32 dlen')).set "next_in" (.ptr dictB dictOff')) →
    FillWindowPre prog gEnv m0 os0 m4 os [.ptr dw.stBid 0] ∧
      DeflateWindowInv prog.tags gEnv m4 (.ptr sb soff) dw ∧
      TypedCell prog.tags m4 (.ptr sb soff) (.structTy "z_stream_s") ∧
      readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0 ∧
      (∃ n, readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "total_in" = some n) ∧
      readField? prog.tags m4 (.ptr sb soff) "z_stream_s" "next_in" = some (.ptr dictB dictOff') ∧
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_in" = some dlen'.toNat ∧
      Readable m4 (.ptr dictB dictOff') dlen'.toNat ∧
      DisjointFrom (.ptr dictB dictOff') (fun b => b = sb ∨ b ∈ dw.ownedList) ∧
      readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "match_available" = readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "match_available" ∧
      ((readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "strstart" = readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "strstart" ∧
        readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "block_start" = readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "block_start") ∨
       (readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "strstart" = some 0 ∧
        readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "block_start" = some 0)) ∧
      (∀ g ∈ (["sym_next", "bi_valid", "last_flush", "status"] : List String), readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" g = readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" g) ∧
      readField? prog.tags m4 (.ptr sb soff) "z_stream_s" "data_type" = readField? prog.tags mc (.ptr sb soff) "z_stream_s" "data_type" := by
  intro mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize hlib htc hdw hent hsb_not _ _
    hti hrd hdisj hw hg hro hmut1 hadl1 hmut2 hsS2 hws hhs hover mA m4 hmA hm4 hs4
  have hok_s := zStreamLayoutOK_of_init h
  have hok_d := internalStateLayoutOK_of_init h
  have hcomp : StructSchemaComplete prog.tags internalStateSchema :=
    h.base.prog_tags_eq ▸ internalStateSchemaComplete
  have hown := DeflateStateInvCore'.owned_heap hdw.1
  have hnd : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hdw.1.1
  have mst : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have mwin : dw.winBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have mprv : dw.prevBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have mhd : dw.headBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have mpb : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hst_hd : dw.headBid ≠ dw.stBid := fun e => by rw [e] at hnd; simp at hnd
  have hwin_st : dw.winBid ≠ dw.stBid := fun e => by rw [e] at hnd; simp at hnd
  have hwin_hd : dw.winBid ≠ dw.headBid := fun e => by rw [e] at hnd; simp at hnd
  have hprv_st : dw.prevBid ≠ dw.stBid := fun e => by rw [e] at hnd; simp at hnd
  have hprv_hd : dw.prevBid ≠ dw.headBid := fun e => by rw [e] at hnd; simp at hnd
  have hpb_st : dw.pbufBid ≠ dw.stBid := fun e => by rw [e] at hnd; simp at hnd
  have hpb_hd : dw.pbufBid ≠ dw.headBid := fun e => by rw [e] at hnd; simp at hnd
  have hne_sb : ∀ b ∈ dw.ownedList, b ≠ sb := fun b hb e => hsb_not (by rw [← e]; exact hb)
  have hsb_st : sb ≠ dw.stBid := fun e => hsb_not (by rw [e]; exact mst)
  have hsb_hd : sb ≠ dw.headBid := fun e => hsb_not (by rw [e]; exact mhd)
  obtain ⟨_, _, sblk, hsp, hsb0, hsrw, _, _⟩ := id htc
  cases hsp
  have hR_eq : ∀ b blk, mc.blocks b = some blk → mR.blocks b = some blk :=
    fun b blk hb => (hro.2.1 _ (mem_lt_nextBlock hb)).trans hb
  have hsbR := hR_eq _ _ hsb0
  obtain ⟨blk1, hsb1, hm1, _⟩ := hmut1.2.2 sblk hsbR
  have hown1 : ∀ b ∈ dw.ownedList, m1.blocks b = mc.blocks b := fun b hb => by
    obtain ⟨blk, hblk, _⟩ := hown b hb
    rw [hmut1.2.1 b (hne_sb b hb), hR_eq _ _ hblk, hblk]
  have hst1 := hown1 _ mst
  have htcR : TypedCell prog.tags mR (.ptr sb soff) (.structTy "z_stream_s") :=
    dc_typedCell_of_metaEq htc hsb0 hsbR (BlockMetaEq.refl _)
  have hsbRc : mR.blocks sb = mc.blocks sb := hsbR.trans hsb0.symm
  have rd1 : ∀ fld fd, zStreamSchema.field? fld = some fd → dapiW_isArr fd.ty.unqual = false →
      fd.off + fd.sz ≤ 96 →
      readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld = readField? prog.tags mc (.ptr sb soff) "z_stream_s" fld :=
    fun fld fd hf hna hlt => (dapiW_rdZ h htcR hmut1 fld fd hf hna (by omega) (Or.inl (by omega))).trans
      (readField?_congr_block prog.tags hsbRc)
  have hcore1 : DeflateStateInvCore prog.tags gEnv m1 (.ptr sb soff) dw :=
    dapiW_dmCore_congr_adler hown1 ⟨rd1 "state" (dapiW_zFd "state") rfl rfl (by decide),
      rd1 "zalloc" (dapiW_zFd "zalloc") rfl rfl (by decide), rd1 "zfree" (dapiW_zFd "zfree") rfl rfl (by decide),
      rd1 "opaque" (dapiW_zFd "opaque") rfl rfl (by decide), hadl1⟩ hdw.1
  have hwin1 : DeflateWindowInv' prog.tags gEnv m1 (.ptr sb soff) dw :=
    ⟨hcore1, hdw.2.1.congr_block hst1,
      DeflateStrictHeadExtra'.congr_blocks hst1 (hown1 _ mhd) (hown1 _ mprv) hdw.2.2.1⟩
  have r_ws1 := (readNatField?_congr_block prog.tags hst1).trans hws
  have r_hs1 := (readNatField?_congr_block prog.tags hst1).trans hhs
  have r_lk1 := (readNatField?_congr_block prog.tags hst1).trans hg.2.2.1
  obtain ⟨hself, hnp1, hhv1, hch1, _, hw512, hw32k⟩ := dapiW_self hwin1 r_ws1 r_hs1
  obtain ⟨stblk1, hstb1, _, hstp1, _⟩ := hcore1.2.1
  obtain ⟨stblk2, hstb2, hmst2, hby2⟩ := hmut2.2.2 stblk1 hstb1
  have hm2o : ∀ b, b ≠ dw.stBid → m2.blocks b = m1.blocks b := hmut2.2.1
  have hbo12 : StBytesOutside m1 m2 dw.stBid 0 internalStateSchema ["wrap"] := by
    intro b0 b hb0 hb
    rw [hstb1] at hb0; cases hb0; rw [hstb2] at hb; cases hb
    refine ⟨hmst2, fun idx hidx => hby2 idx ?_⟩
    have := hidx (dcFd "wrap")
      (StructSchema.field?_mem (show internalStateSchema.field? "wrap" = some (dcFd "wrap") from rfl)).1 (by decide)
    omega
  have hwr2 : readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "wrap" = some 0 := by
    have hrv := hsS2.readField (fld := "wrap") (fd := dcFd "wrap") rfl (by vc_field_vals_tac)
    have hfl : fieldLayout? prog.tags (.structTy "internal_state") "wrap" = some ((dcFd "wrap").off, (dcFd "wrap").ty) :=
      hok_d.fieldLayoutSome _
        (StructSchema.field?_mem (show internalStateSchema.field? "wrap" = some (dcFd "wrap") from rfl)).1
    unfold readIntField? readField?; rw [hfl]; dsimp only [bind, Option.bind]; rw [hrv]; rfl
  have hlib1 := dapiW_lib_mut (hlib.roExt hro) hmut1 hsbR hsrw
  have hlib2 := dapiW_lib_mut hlib1 hmut2 hstb1 hstp1
  have hhd2 : m2.blocks dw.headBid = m1.blocks dw.headBid := hm2o _ hst_hd
  have hprv2 : m2.blocks dw.prevBid = m1.blocks dw.prevBid := hm2o _ hprv_st
  have hcase : m3 = m2 ∨ (w = 0 ∧ dapiW_SDClearPost prog.tags m2 m3 dw hsize) := by
    rcases id hover with ⟨_, e, _, _⟩ | ⟨_, _, _, ⟨_, e⟩ | hc⟩
    · exact Or.inl e
    · exact Or.inl e
    · exact Or.inr hc
  have key : DeflateWindowInv' prog.tags gEnv m3 (.ptr sb soff) dw ∧
      (∀ b, b ≠ dw.stBid → b ≠ dw.headBid → (m1.blocks b).isSome = true → m3.blocks b = m1.blocks b) ∧
      readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0 ∧
      LibGlobalsOk prog gEnv m0 os0 m3 os ∧ readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "match_available" = readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "match_available" ∧
      ((readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "strstart" = readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "strstart" ∧
        readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "block_start" = readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "block_start") ∨
       (readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "strstart" = some 0 ∧
        readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "block_start" = some 0)) ∧
      (∀ g ∈ (["sym_next", "bi_valid", "last_flush", "status"] : List String), readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" g = readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" g) := by
    rcases hcase with e3 | ⟨hw0, _, hc1, hc2, hc4, hc5, z_sl, z_ss, z_bs, z_ins, _⟩
    · subst e3
      have hN3 := dapiW_stFrameW hok_d hcomp hbo12 dapiW_disj_wrap hstb1 hstb2
      refine ⟨?_, fun b h1 _ _ => hm2o b h1, (dapiW_nat_of_eq (hN3 "lookahead" (by decide))).trans r_lk1, hlib2,
        (dapiW_int_of_eq (hN3 "match_available" (by decide))).trans (readIntField?_congr_block prog.tags hst1),
        Or.inl ⟨(dapiW_nat_of_eq (hN3 "strstart" (by decide))).trans (readNatField?_congr_block prog.tags hst1),
          (dapiW_int_of_eq (hN3 "block_start" (by decide))).trans (readIntField?_congr_block prog.tags hst1)⟩,
        fun g hg => (hN3 g (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl | rfl | rfl <;> decide)).trans (readField?_congr_block prog.tags hst1)⟩
      refine dapiW_transfer hok_d hcomp hwin1 hbo12 (by decide) ⟨_, hstb2⟩ (hm2o _ hsb_st) (hm2o _ hpb_st)
        (fun wb hwb => ⟨wb, (hm2o _ hwin_st).trans hwb, BlockMetaEq.refl _⟩)
        (fun pb hpb => ⟨pb, hprv2.trans hpb, BlockMetaEq.refl _⟩)
        (fun hb hhb => ⟨hb, hhd2.trans hhb, BlockMetaEq.refl _⟩) r_ws1 r_hs1
        (NonPtrBytes.congr_block hprv2 hnp1)
        (fun i hi => let ⟨hv, e, lt⟩ := hhv1 i hi
          ⟨hv, (readVal_eq_of_blocks_eq prog.tags hhd2 _ _).trans e, lt⟩)
        (dapiW_fwNewVals_congr hself (fun g hg => hN3 g (by
          intro hm; simp only [List.mem_singleton] at hm; subst hm; exact absurd hg (by decide)))
          (hm2o _ hwin_st)) ?_ ?_ ⟨0, hwr2, by decide, by decide, fun h => absurd h (by decide)⟩
      · intro lv mt ws hs ss ins f1 f2 f3 f4 f5 f6
        rw [dapiW_int_of_eq (hN3 _ (by decide))] at f1
        rw [dapiW_nat_of_eq (hN3 _ (by decide))] at f2 f3 f4 f5 f6
        obtain ⟨c1, c2⟩ := hch1 lv mt ws hs ss ins f1 f2 f3 f4 f5 f6
        exact ⟨fun ho => (c1 ho).congr_blocks hhd2 hprv2, fun ha => (c2 ha).congr_blocks hhd2 hprv2⟩
      · refine ⟨?_, DeflateHeadHorizon.of_reads (dapiW_int_of_eq (hN3 "level" (by decide)))
          (dapiW_nat_of_eq (hN3 "matches" (by decide))) (dapiW_nat_of_eq (hN3 "hash_size" (by decide)))
          (dapiW_nat_of_eq (hN3 "w_size" (by decide))) (dapiW_nat_of_eq (hN3 "strstart" (by decide)))
          (dapiW_nat_of_eq (hN3 "lookahead" (by decide))) hhd2 hwin1.2.2.2⟩
        intro lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
        rw [dapiW_int_of_eq (hN3 _ (by decide))] at f1
        rw [dapiW_nat_of_eq (hN3 _ (by decide))] at f2 f3 f4 f5 f6
        obtain ⟨hh1, hh2⟩ := hwin1.2.2.1 lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
        refine ⟨fun ho i hi => ?_, fun ha => (hh2 ha).congr_blocks hhd2 hprv2⟩
        obtain ⟨hv, hrv, hlt⟩ := hh1 ho i hi
        exact ⟨hv, by rw [readVal_eq_of_blocks_eq prog.tags hhd2]; exact hrv, hlt⟩
    · subst hw0
      obtain ⟨stblk3, hstb3, hmst3, hby3⟩ := hc5 stblk2 hstb2
      have hbo23 : StBytesOutside m2 m3 dw.stBid 0 internalStateSchema ["slid", "strstart", "block_start", "insert"] := by
        intro b0 b hb0 hb
        rw [hstb2] at hb0; cases hb0; rw [hstb3] at hb; cases hb
        refine ⟨hmst3, fun idx hidx => ?_⟩
        have e0 : (0 : Int64).toInt.toNat = 0 := rfl
        have t1 := hidx (dcFd "slid")
          (StructSchema.field?_mem (show internalStateSchema.field? "slid" = some (dcFd "slid") from rfl)).1 (by decide)
        have t2 := hidx (dcFd "strstart")
          (StructSchema.field?_mem (show internalStateSchema.field? "strstart" = some (dcFd "strstart") from rfl)).1
          (by decide)
        have t3 := hidx (dcFd "block_start")
          (StructSchema.field?_mem (show internalStateSchema.field? "block_start" = some (dcFd "block_start") from rfl)).1
          (by decide)
        have t4 := hidx (dcFd "insert")
          (StructSchema.field?_mem (show internalStateSchema.field? "insert" = some (dcFd "insert") from rfl)).1
          (by decide)
        have o1 : (dcFd "slid").off = 5960 := rfl
        have o2 : (dcFd "strstart").off = 172 := rfl
        have o3 : (dcFd "block_start").off = 152 := rfl
        have o4 : (dcFd "insert").off = 5932 := rfl
        have s1 : (dcFd "slid").sz = 4 := rfl
        have s2 : (dcFd "strstart").sz = 4 := rfl
        have s3 : (dcFd "block_start").sz = 8 := rfl
        have s4 : (dcFd "insert").sz = 4 := rfl
        rw [e0, o1, s1] at t1; rw [e0, o2, s2] at t2; rw [e0, o3, s3] at t3; rw [e0, o4, s4] at t4
        exact hby3 idx (by omega) (by omega) (by omega) (by omega)
      have hbo13 := StBytesOutside.trans ⟨_, hstb2⟩ hbo12 hbo23
      have hN3 := dapiW_stFrameW hok_d hcomp hbo13 dapiW_disj_both hstb1 hstb3
      have hother : ∀ b, b ≠ dw.stBid → b ≠ dw.headBid → (m1.blocks b).isSome = true → m3.blocks b = m1.blocks b :=
        fun b h1 h2 hs => (hc1 b (by rw [hm2o b h1]; exact hs) h1 h2).trans (hm2o b h1)
      have hisw : (m1.blocks dw.winBid).isSome = true := by
        obtain ⟨blk, hb, _⟩ := hown _ mwin; rw [hown1 _ mwin, hb]; rfl
      have hisp : (m1.blocks dw.prevBid).isSome = true := by
        obtain ⟨blk, hb, _⟩ := hown _ mprv; rw [hown1 _ mprv, hb]; rfl
      have hispb : (m1.blocks dw.pbufBid).isSome = true := by
        obtain ⟨blk, hb, _⟩ := hown _ mpb; rw [hown1 _ mpb, hb]; rfl
      have hprv3 := hother _ hprv_st hprv_hd hisp
      have hss1 : ∃ ss : Nat, readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
          readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "block_start" = some ss := by
        obtain ⟨ss, e1, e2⟩ := hg.2.2.2 rfl
        exact ⟨ss, (readNatField?_congr_block prog.tags hst1).trans e1, (readIntField?_congr_block prog.tags hst1).trans e2⟩
      have hwr3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "wrap" = some 0 :=
        (dapiW_int_of_eq (dapiW_stFrameW hok_d hcomp hbo23 dapiW_disj_clr hstb2 hstb3 "wrap" (by decide))).trans hwr2
      have hlib3 : LibGlobalsOk prog gEnv m0 os0 m3 os := by
        refine dapiW_lib_step hlib2 (fun b => b = dw.stBid ∨ b = dw.headBid)
          (fun b hb hs => hc1 b hs (fun e => hb (Or.inl e)) (fun e => hb (Or.inr e))) ?_
        rintro b (rfl | rfl)
        · exact ⟨stblk2, stblk3, hstb2, hmst2.2.2.1.trans hstp1, hstb3, hmst3⟩
        · obtain ⟨hblk, hhb, _, hhp⟩ := hown _ mhd
          have hhb2 : m2.blocks dw.headBid = some hblk := hhd2.trans ((hown1 _ mhd).trans hhb)
          obtain ⟨hblk', hhb3, hhm⟩ := hc2 hblk hhb2
          exact ⟨hblk, hblk', hhb2, hhp, hhb3, hhm⟩
      refine ⟨?_, hother, (dapiW_nat_of_eq (hN3 "lookahead" (by decide))).trans r_lk1, hlib3,
        (dapiW_int_of_eq (hN3 "match_available" (by decide))).trans (readIntField?_congr_block prog.tags hst1),
        Or.inr ⟨z_ss, z_bs⟩,
        fun g hg => (hN3 g (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl | rfl | rfl <;> decide)).trans (readField?_congr_block prog.tags hst1)⟩
      refine dapiW_transfer hok_d hcomp hwin1 hbo13 (by decide) ⟨_, hstb3⟩
        (hother _ hsb_st hsb_hd (by rw [hsb1]; rfl)) (hother _ hpb_st hpb_hd hispb)
        (fun wb hwb => ⟨wb, (hother _ hwin_st hwin_hd hisw).trans hwb, BlockMetaEq.refl _⟩)
        (fun pb hpb => ⟨pb, hprv3.trans hpb, BlockMetaEq.refl _⟩)
        (fun hb hhb => hc2 hb (hhd2.trans hhb)) r_ws1 r_hs1
        (NonPtrBytes.congr_block hprv3 hnp1)
        (fun i hi => ⟨0#16, hc4 i hi, by simp; omega⟩)
        (dapiW_fwNewVals_clear hwin1 r_ws1 r_hs1 r_lk1 hss1 (fun g hg => hN3 g (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl <;> decide))
          (hother _ hwin_st hwin_hd hisw) z_ss z_bs z_ins z_sl (DeflateRestSlack.congr_block hst1 hent.2)) ?_ ?_ ⟨0, hwr3, by decide, by decide, fun h => absurd h (by decide)⟩
      · intro lv mt ws hs ss ins _ _ _ f4 _ _
        have e := Option.some.inj (((dapiW_nat_of_eq (hN3 "hash_size" (by decide))).symm.trans f4).symm.trans r_hs1)
        subst e
        exact ⟨fun _ => (dapiW_chain_zero (pb := dw.prevBid) (ss := ss) (ins := ins) hc4).1,
          fun _ => (dapiW_chain_zero (pb := dw.prevBid) (ss := ss) (ins := ins) hc4).2⟩
      · refine ⟨?_, ?_⟩
        · intro lv mt hs ws ss ins _ _ f3 _ _ _
          have e := Option.some.inj (((dapiW_nat_of_eq (hN3 "hash_size" (by decide))).symm.trans f3).symm.trans r_hs1)
          subst e
          exact ⟨fun _ i hi => ⟨0#16, hc4 i hi, Or.inl (by simp)⟩,
            fun _ => (dapiW_chain_zero (pb := dw.prevBid) (ss := ss) (ins := ins) hc4).2⟩
        · intro lv mt hs ws ss lk _ _ f3 _ _ _
          have e := Option.some.inj (((dapiW_nat_of_eq (hN3 "hash_size" (by decide))).symm.trans f3).symm.trans r_hs1)
          subst e
          exact ⟨fun _ i hi => ⟨0#16, hc4 i hi, Or.inl (by simp)⟩, fun _ i hi => ⟨0#16, hc4 i hi, Or.inl (by simp)⟩⟩
  obtain ⟨hwin3, hother3, hlk3, hlib3, hma3, hssbs3, hfr3⟩ := key
  have hsb31 : m3.blocks sb = m1.blocks sb := hother3 sb hsb_st hsb_hd (by rw [hsb1]; rfl)
  have hsb3 : m3.blocks sb = some blk1 := hsb31.trans hsb1
  obtain ⟨blkA, hsbA, hmA', _⟩ := hmA.2.2 blk1 hsb3
  obtain ⟨blk4, hsb4, hm4', _⟩ := hm4.2.2 blkA hsbA
  have htc3 := dc_typedCell_of_metaEq htc hsb0 hsb3 hm1
  have htcA := dc_typedCell_of_metaEq htc hsb0 hsbA (hm1.trans hmA')
  have htc4 := dc_typedCell_of_metaEq htc hsb0 hsb4 ((hm1.trans hmA').trans hm4')
  have rd4 : ∀ fld fd, zStreamSchema.field? fld = some fd → dapiW_isArr fd.ty.unqual = false → 12 ≤ fd.off →
      fd.off + fd.sz ≤ 112 →
      readField? prog.tags m4 (.ptr sb soff) "z_stream_s" fld = readField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld :=
    fun fld fd hf hna h12 hlt => (dapiW_rdZ h htcA hm4 fld fd hf hna hlt (Or.inr (by omega))).trans
      (dapiW_rdZ h htc3 hmA fld fd hf hna hlt (Or.inr (by omega)))
  have hown4 : ∀ b ∈ dw.ownedList, m4.blocks b = m3.blocks b :=
    fun b hb => (hm4.2.1 b (hne_sb b hb)).trans (hmA.2.1 b (hne_sb b hb))
  have hst43 := hown4 _ mst
  have hwin4 : DeflateWindowInv prog.tags gEnv m4 (.ptr sb soff) dw :=
    ⟨DeflateStateInvCore'.congr_blocks hown4
      ⟨rd4 "state" (dapiW_zFd "state") rfl rfl (by decide) (by decide),
       rd4 "zalloc" (dapiW_zFd "zalloc") rfl rfl (by decide) (by decide),
       rd4 "zfree" (dapiW_zFd "zfree") rfl rfl (by decide) (by decide),
       rd4 "opaque" (dapiW_zFd "opaque") rfl rfl (by decide) (by decide),
       dapiW_nat_of_eq (rd4 "adler" (dapiW_zFd "adler") rfl rfl (by decide) (by decide))⟩ hwin3.1,
     hwin3.2.1.congr_block hst43,
     DeflateStrictHeadExtra'.congr_blocks hst43 (hown4 _ mhd) (hown4 _ mprv) hwin3.2.2⟩
  have hti4 : ∃ n, readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "total_in" = some n := by
    obtain ⟨n, hn⟩ := hti
    exact ⟨n, (dapiW_nat_of_eq ((rd4 "total_in" (dapiW_zFd "total_in") rfl rfl (by decide) (by decide)).trans
      ((readField?_congr_block prog.tags hsb31).trans
        (rd1 "total_in" (dapiW_zFd "total_in") rfl rfl (by decide))))).trans hn⟩
  have hlk4 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0 :=
    (readNatField?_congr_block prog.tags hst43).trans hlk3
  have hfl_ni : fieldLayout? prog.tags (.structTy "z_stream_s") "next_in" =
      some ((dapiW_zFd "next_in").off, (dapiW_zFd "next_in").ty) :=
    hok_s.fieldLayoutSome _
      (StructSchema.field?_mem (show zStreamSchema.field? "next_in" = some (dapiW_zFd "next_in") from rfl)).1
  have hfl_ai : fieldLayout? prog.tags (.structTy "z_stream_s") "avail_in" =
      some ((dapiW_zFd "avail_in").off, (dapiW_zFd "avail_in").ty) :=
    hok_s.fieldLayoutSome _
      (StructSchema.field?_mem (show zStreamSchema.field? "avail_in" = some (dapiW_zFd "avail_in") from rfl)).1
  have hni4 : readField? prog.tags m4 (.ptr sb soff) "z_stream_s" "next_in" = some (.ptr dictB dictOff') := by
    have hrv := hs4.readField (fld := "next_in") (fd := dapiW_zFd "next_in") rfl (by vc_field_vals_tac)
    unfold readField?; rw [hfl_ni]; dsimp only [bind, Option.bind]; exact hrv
  have hai4 : readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_in" = some dlen'.toNat := by
    have hrv := hs4.readField (fld := "avail_in") (fd := dapiW_zFd "avail_in") rfl (by vc_field_vals_tac)
    unfold readNatField? readField?; rw [hfl_ai]; dsimp only [bind, Option.bind]; rw [hrv]; rfl
  have hdB : ¬ (dictB ∈ dw.ownedList ∨ dictB = sb) := hdisj dictB rfl
  obtain ⟨_, _, dblk, hdp, hdb0, hdin, hdby⟩ := id hrd
  cases hdp
  have hdst : dictB ≠ dw.stBid := fun e => hdB (Or.inl (by rw [e]; exact mst))
  have hdhd : dictB ≠ dw.headBid := fun e => hdB (Or.inl (by rw [e]; exact mhd))
  have hdsb : dictB ≠ sb := fun e => hdB (Or.inr e)
  have hd1 : m1.blocks dictB = mc.blocks dictB := by
    rw [hmut1.2.1 _ hdsb, hR_eq _ _ hdb0, hdb0]
  have hd4 : m4.blocks dictB = mc.blocks dictB := by
    rw [hm4.2.1 _ hdsb, hmA.2.1 _ hdsb, hother3 _ hdst hdhd (by rw [hd1, hdb0]; rfl), hd1]
  have hrd4 : Readable m4 (.ptr dictB dictOff') dlen'.toNat := by
    rcases id hover with ⟨_, _, e1, e2⟩ | ⟨hle, e2, e1, _⟩
    · subst e1 e2
      exact ⟨dictB, _, dblk, rfl, hd4.trans hdb0, hdin, hdby⟩
    · subst e1 e2
      have hr := readable_advance hrd (Nat.sub_le dlen.toNat wsize) hd4
      have hlen : (BitVec.ofNat 32 wsize).toNat = dlen.toNat - (dlen.toNat - wsize) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      show Readable m4 _ (BitVec.toNat (BitVec.ofNat 32 wsize))
      rw [hlen]
      exact hr
  have hdisj4 : DisjointFrom (.ptr dictB dictOff') (fun b => b = sb ∨ b ∈ dw.ownedList) :=
    fun b hb hP => hdisj b hb (hP.elim Or.inr Or.inl)
  have hlibA := dapiW_lib_mut hlib3 hmA hsb3 (hm1.2.2.1.trans hsrw)
  have hlib4 := dapiW_lib_mut hlibA hm4 hsbA (hmA'.2.2.1.trans (hm1.2.2.1.trans hsrw))
  exact ⟨⟨hlib4, .ptr dw.stBid 0, .ptr sb soff, sb, soff, dw, .ptr dictB dictOff', dlen'.toNat, 0, rfl, rfl, rfl,
    htc4, hwin4, hti4, hsb_not, hlk4, by decide, hni4, hai4, Or.inr ⟨hrd4, hdisj4⟩⟩, hwin4, htc4, hlk4, hti4, hni4, hai4, hrd4, hdisj4,
    (readIntField?_congr_block prog.tags hst43).trans hma3,
    hssbs3.imp (fun ⟨a, b⟩ => ⟨(readNatField?_congr_block prog.tags hst43).trans a,
      (readIntField?_congr_block prog.tags hst43).trans b⟩)
      (fun ⟨a, b⟩ => ⟨(readNatField?_congr_block prog.tags hst43).trans a,
      (readIntField?_congr_block prog.tags hst43).trans b⟩),
    fun g hg => (readField?_congr_block prog.tags hst43).trans (hfr3 g hg),
    (rd4 "data_type" (dapiW_zFd "data_type") rfl rfl (by decide) (by decide)).trans
      ((readField?_congr_block prog.tags hsb31).trans (rd1 "data_type" (dapiW_zFd "data_type") rfl rfl (by decide)))⟩

theorem dapiW_sdWinInv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
  ∀ (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (dictB : BlockId) (dictOff : Int64) (dlen : BitVec IntKind.u32.bits) (w : Int) (mR m1 m2 m3 : Mem) (dictOff' : Int64)
    (dlen' : BitVec IntKind.u32.bits) (wsize hsize : Nat),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw →
    ((∃ dt, readIntField? prog.tags mc (.ptr sb soff) "z_stream_s" "data_type" = some dt) ∧
      DeflateRestSlack prog.tags mc dw) → sb ∉ dw.ownedList →
    (∃ v, readField? prog.tags mc (.ptr sb soff) "z_stream_s" "next_in" = some v) →
    (∃ n, readNatField? prog.tags mc (.ptr sb soff) "z_stream_s" "avail_in" = some n) →
    (∃ n, readNatField? prog.tags mc (.ptr sb soff) "z_stream_s" "total_in" = some n) →
    Readable mc (.ptr dictB dictOff) dlen.toNat →
    DisjointFrom (.ptr dictB dictOff) (fun b => b ∈ dw.ownedList ∨ b = sb) →
    readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "wrap" = some w →
    dapiW_SDGuardOK prog.tags mc dw.stBid w →
    ROExt mc mR → MemMutRange mR m1 sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 96 + 8) →
    (∃ ad, readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "adler" = some ad) →
    MemMutRange m1 m2 dw.stBid ((0 : Int64).toInt.toNat + (dcFd "wrap").off)
      ((0 : Int64).toInt.toNat + (dcFd "wrap").off + (dcFd "wrap").sz) →
    StructAt prog.tags m2 dw.stBid 0 internalStateSchema true (FieldVals.empty.set "wrap" (.int .i32 0)) →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    dapiW_SDOverPost prog.tags m2 m3 dw dictOff dictOff' dlen dlen' w wsize hsize →
    ∀ (mA m4 : Mem), MemMutRange m3 mA sb (soff.toInt.toNat + 8) (soff.toInt.toNat + 8 + 4) →
    MemMutRange mA m4 sb (soff.toInt.toNat + 0) (soff.toInt.toNat + 0 + 8) →
    StructAt prog.tags m4 sb soff zStreamSchema true
      ((FieldVals.empty.set "avail_in" (.int .u32 dlen')).set "next_in" (.ptr dictB dictOff')) →
    FillWindowPre prog gEnv m0 os0 m4 os [.ptr dw.stBid 0] := by
  intro mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 mA m4 b1 b2 b3
  exact (dapiW_sdWinInv2 h mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize a1 a2 a3 a4
    a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 mA m4 b1 b2 b3).1

end Zlib.Proof.DeflateApi
