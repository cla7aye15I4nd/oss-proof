import Zlib.Proof.GzwriteCompTermG

/-! # `gz_comp` termination from `deflate`'s `DeflateProgressG` and `GzwDeflateLastFlushOut`
(`Zlib.Proof.GzwriteCompTermD`)

The measure `gzwNu`: `(flag · 2^66 + t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2)` with `t` the flush measure
`gzwDeflateFlushMeasure` of the deflate state reached through `strm->state`, and
`flag = [0 < avail_out < 8 ∧ (last_flush = -1 ∨ (last_flush = flush ∉ {0, 4} ∧ pending ≠ 0))]` (the only states
in which one of `DeflateProgressG`'s two guards can fail on the next call; after any call that does not return
`Z_STREAM_ERROR` the flag is `0`: `avail_out = 0`, or `last_flush ≠ -1` by `GzwDeflateLastFlushOut` and
`pending = 0` by `DeflatePendingDrained`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

/-- The single named `deflate` hypothesis (to be added to `DeflatePostW` by its owner). -/
def GzwLFOHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m os args rv m' os', DeflatePostW prog gEnv m0 os0 m os args rv m' os' → GzwDeflateLastFlushOut prog gEnv args rv m'

def gzwStB (tags : TypeEnv) (m : Mem) (gz : BlockId) : BlockId :=
  match readField? tags m (.ptr gz 136) "z_stream_s" "state" with
  | some (.ptr b _) => b
  | _ => 0

theorem gzwStB_eq {tags : TypeEnv} {m : Mem} {gz b : BlockId} {o : Int64}
    (h : readField? tags m (.ptr gz 136) "z_stream_s" "state" = some (.ptr b o)) : gzwStB tags m gz = b := by
  unfold gzwStB; rw [h]

def gzwDW (b : BlockId) : DeflateWitness := ⟨b, b, b, b, b⟩

def gzwAO (tags : TypeEnv) (m : Mem) (gz : BlockId) : Nat :=
  (readNatField? tags m (.ptr gz 136) "z_stream_s" "avail_out").getD 0

def gzwFlag (tags : TypeEnv) (m : Mem) (gz : BlockId) (f : BitVec 32) : Nat :=
  if 0 < gzwAO tags m gz ∧ gzwAO tags m gz < 8 ∧
    (readIntField? tags m (.ptr (gzwStB tags m gz) 0) "internal_state" "last_flush" = some (-1) ∨
      (readIntField? tags m (.ptr (gzwStB tags m gz) 0) "internal_state" "last_flush" = some f.toInt ∧
        f.toInt ≠ 0 ∧ f.toInt ≠ 4 ∧
        (readNatField? tags m (.ptr (gzwStB tags m gz) 0) "internal_state" "pending").getD 0 ≠ 0)) then 1 else 0

def gzwFM (tags : TypeEnv) (m : Mem) (gz : BlockId) (f : BitVec 32) : Nat × Nat × Nat × Nat × Nat :=
  gzwDeflateFlushMeasure tags m (gzwDW (gzwStB tags m gz))
    ((readNatField? tags m (.ptr gz 136) "z_stream_s" "avail_in").getD 0) f.toInt

def gzwNu (tags : TypeEnv) (gz : BlockId) (f : BitVec 32) (m : Mem) (_os : OSState) :
    Nat × Nat × Nat × Nat × Nat :=
  let t := gzwFM tags m gz f
  (gzwFlag tags m gz f * 2 ^ 66 + t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2)

theorem gzw_rnf_lt {tags : TypeEnv} {m : Mem} {p : Val} {s f : String} :
    (readNatField? tags m p s f).getD 0 < 2 ^ 64 := by
  unfold readNatField?
  cases hr : readField? tags m p s f with
  | none => simp
  | some v =>
    rcases v with _ | _ | ⟨k, bv⟩ | _ | _ | _ | _
    · simp
    · simp
    · have hk : k.bits ≤ 64 := by cases k <;> decide
      have hb : bv.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le bv.isLt (Nat.pow_le_pow_right (by decide) hk)
      have hti : bv.toInt ≤ (bv.toNat : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
      cases hsg : k.signed
      · simp [hsg]; omega
      · simp [hsg]
        split <;> simp only [Option.getD_some, Option.getD_none] <;> omega
    all_goals simp

theorem gzw_phaseRank_le (s w : Int) : deflatePhaseRank s w ≤ 9 := by
  unfold deflatePhaseRank; split <;> (try split) <;> omega

theorem gzwFM_t1_lt (tags : TypeEnv) (m : Mem) (gz : BlockId) (f : BitVec 32) : (gzwFM tags m gz f).1 < 2 ^ 66 := by
  simp only [gzwFM, gzwDeflateFlushMeasure, deflateEmitTuple]
  have h1 := @gzw_rnf_lt tags m (.ptr gz 136) "z_stream_s" "avail_in"
  have h2 := @gzw_rnf_lt tags m (.ptr (gzwDW (gzwStB tags m gz)).stBid 0) "internal_state" "lookahead"
  have h3 := @gzw_rnf_lt tags m (.ptr (gzwDW (gzwStB tags m gz)).stBid 0) "internal_state" "match_available"
  have h4 := @gzw_rnf_lt tags m (.ptr (gzwDW (gzwStB tags m gz)).stBid 0) "internal_state" "strstart"
  split <;> omega

theorem gzwNu_bounded (tags : TypeEnv) (gz : BlockId) (f : BitVec 32) (m : Mem) (os : OSState) :
    gzwBounded5 (gzwNu tags gz f m os) := by
  simp only [gzwNu, gzwFM, gzwDeflateFlushMeasure, deflateEmitTuple, gzwBounded5]
  have h1 := @gzw_rnf_lt tags m (.ptr (gzwDW (gzwStB tags m gz)).stBid 0) "internal_state" "sym_next"
  have h2 := @gzw_rnf_lt tags m (.ptr (gzwDW (gzwStB tags m gz)).stBid 0) "internal_state" "pending"
  have h3 := gzw_phaseRank_le
    ((readIntField? tags m (.ptr (gzwDW (gzwStB tags m gz)).stBid 0) "internal_state" "status").getD 0)
    ((readIntField? tags m (.ptr (gzwDW (gzwStB tags m gz)).stBid 0) "internal_state" "wrap").getD 0)
  refine ⟨by omega, by omega, ?_, ?_⟩
  · split <;> omega
  · split <;> omega

theorem gzwFM_congr {tags : TypeEnv} {m1 m2 : Mem} {gz b : BlockId} {f : BitVec 32}
    (hs1 : gzwStB tags m1 gz = b) (hs2 : gzwStB tags m2 gz = b) (hb : m2.blocks b = m1.blocks b)
    (hai : readNatField? tags m2 (.ptr gz 136) "z_stream_s" "avail_in" =
      readNatField? tags m1 (.ptr gz 136) "z_stream_s" "avail_in") :
    gzwFM tags m2 gz f = gzwFM tags m1 gz f := by
  simp only [gzwFM, hs1, hs2, hai, gzwDeflateFlushMeasure, deflateEmitTuple, gzwDW,
    readNatField?_congr_block tags hb, readIntField?_congr_block tags hb]

/-- **`GzCompTermHypLex`** from `GzwDeflateLastFlushOut` and loop-invariant facts. -/
theorem gzw_compTermLex {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hLFO : GzwLFOHyp prog gEnv m0 os0)
    {LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop}
    (HLI : ∀ gz flush mm osm m os, LI gz flush mm osm m os →
      0 ≤ flush.toInt ∧ flush.toInt ≤ 5 ∧ ∃ sz b aom,
        readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz ∧ 8 ≤ sz ∧
        readField? prog.tags m (.ptr gz 136) "z_stream_s" "state" = some (.ptr b 0) ∧ b ≠ gz ∧ b ≠ os0.errnoBlk ∧
        readField? prog.tags m (.ptr b 0) "internal_state" "gzhead" = some .null ∧
        readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_out" = some aom) :
    GzCompTermHypLex prog gEnv m0 os0 LI := by
  refine ⟨gzwNu prog.tags, gzwNu_bounded prog.tags, ?_⟩
  intro gz flush mm osm m os m' os' hv hli hif hne
  obtain ⟨hf0, hf5, sz, b, aom, hsz, h8, hst, hbg, hbe, hgzh, haom⟩ := HLI gz flush mm osm m os hli
  obtain ⟨mp, osp, rv, ao, ao', ⟨hfo1, hfo2, hfo3, hfo4, _⟩, _, hpo, hrv, hao, hao', hhv⟩ := hif
  have hbp : mp.blocks b = m.blocks b := hfo1 b hbg hbe
  have hstp : readField? prog.tags mp (.ptr gz 136) "z_stream_s" "state" = some (.ptr b 0) := by
    rw [hfo2 "state" (by simp)]; exact hst
  have haip : readNatField? prog.tags mp (.ptr gz 136) "z_stream_s" "avail_in" =
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" := by
    unfold readNatField?; rw [hfo2 "avail_in" (by simp)]
  -- the deflate call's post
  obtain ⟨⟨_, _, strm, fl, r, hargs, hret, hor⟩, _⟩ := hpo.1
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨rfl, hfl⟩ := hargs
  cases hfl
  rcases hor with ⟨hnull, _⟩ | ⟨sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', wrap0, hd0, hstr, hinv, hinv',
      _, _, hgz, _, _, _, hai, _, haO, _, hai', _, haO', _, hleO, _⟩
  · cases hnull
  cases hstr
  have hdwb : dw.stBid = b := by
    have := hinv.1.2.2.1; rw [hstp] at this; cases this; rfl
  have e1 : aO = ao := by rw [haO] at hao; cases hao; rfl
  have e2 : aO' = ao' := by rw [haO'] at hao'; cases hao'; rfl
  subst e1 e2
  have hlt : aO' < aO := by
    rcases Nat.lt_or_ge aO' aO with h | h
    · exact h
    · exfalso; apply hne; rw [hhv, Nat.le_antisymm hleO h]; simp
  -- after the call: the flag is 0
  have hS' : gzwStB prog.tags m' gz = dw.stBid := gzwStB_eq hinv'.1.2.2.1
  have hr2 : r.toInt ≠ -2 := by
    intro h2
    have e1 : (BitVec.ofInt 32 (-2)).toInt = -2 := by decide
    have e2 : r = BitVec.ofInt 32 (-2) := BitVec.eq_of_toInt_eq (h2.trans e1.symm)
    exact hrv (by rw [hret, e2])
  have hflag' : gzwFlag prog.tags m' gz flush = 0 := by
    unfold gzwFlag
    have hA : gzwAO prog.tags m' gz = aO' := by unfold gzwAO; rw [haO']; rfl
    rw [hA, hS']
    split
    · next hc =>
      exfalso
      obtain ⟨hp, _, hc⟩ := hc
      rcases hc with hl | ⟨_, _, _, hpd⟩
      · exact hLFO _ _ _ _ _ _ hpo gz 136 dw flush aO' rfl hrv hinv' haO' (by omega) hl
      · cases hpr : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending" with
        | none => rw [hpr] at hpd; exact hpd rfl
        | some p' =>
          rw [hpr] at hpd
          exact hpd (hpo.2.2.2.2 gz 136 flush r dw aO' p' rfl hret hr2 hinv haO' (by omega) hpr)
    · rfl
  have hS : gzwStB prog.tags m gz = b := gzwStB_eq hst
  have hSp : gzwStB prog.tags mp gz = b := gzwStB_eq hstp
  have hFMp : gzwFM prog.tags mp gz flush = gzwFM prog.tags m gz flush := gzwFM_congr hS hSp hbp haip
  have hFM' : gzwFM prog.tags m' gz flush = gzwDeflateFlushMeasure prog.tags m' dw aI' flush.toInt := by
    simp only [gzwFM, hS', hai', Option.getD_some]; rfl
  have hFMp' : gzwFM prog.tags mp gz flush = gzwDeflateFlushMeasure prog.tags mp dw aI flush.toInt := by
    simp only [gzwFM, hSp, hai, Option.getD_some, ← hdwb]; rfl
  have hlfm : readIntField? prog.tags mp (.ptr dw.stBid 0) "internal_state" "last_flush" =
      readIntField? prog.tags m (.ptr b 0) "internal_state" "last_flush" := by
    rw [hdwb]; exact readIntField?_congr_block prog.tags hbp
  have hpdm : readNatField? prog.tags mp (.ptr dw.stBid 0) "internal_state" "pending" =
      readNatField? prog.tags m (.ptr b 0) "internal_state" "pending" := by
    rw [hdwb]; exact readNatField?_congr_block prog.tags hbp
  by_cases hfl : gzwFlag prog.tags m gz flush = 1
  · -- the first component drops
    left
    simp only [gzwNu, hflag', hfl, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
    have := gzwFM_t1_lt prog.tags m' gz flush
    omega
  · have hfl0 : gzwFlag prog.tags m gz flush = 0 := by unfold gzwFlag at hfl ⊢; split <;> simp_all
    -- the entry `avail_out` of the call: `size ≥ 8` after a reset, else the loop-head value
    have haOe : aO = sz ∨ (aO = aom ∧ aom ≠ 0) := by
      by_cases ha0 : aom = 0
      · subst ha0
        have := hfo4 sz haom hsz; rw [haO] at this; cases this; exact Or.inl rfl
      · have e0 := hfo3 aom haom ha0; rw [haO] at e0
        exact Or.inr ⟨Option.some.inj e0, ha0⟩
    have hA : gzwAO prog.tags m gz = aom := by unfold gzwAO; rw [haom]; rfl
    have hguard2 : readIntField? prog.tags mp (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt →
        flush.toInt ≠ 0 → flush.toInt ≠ 4 → ∀ p,
        readNatField? prog.tags mp (.ptr dw.stBid 0) "internal_state" "pending" = some p → p ≠ 0 → 8 ≤ aO := by
      intro hl hn0 hn4 p hp hp0
      rw [hlfm] at hl
      rw [hpdm] at hp
      rcases haOe with e | ⟨e, ha0⟩
      · rw [e]; exact h8
      · refine Nat.le_of_not_lt (fun hc => ?_)
        unfold gzwFlag at hfl0
        rw [hA, hS] at hfl0
        split at hfl0
        · exact absurd hfl0 (by decide)
        · next hn => exact hn ⟨by omega, by omega, Or.inr ⟨hl, hn0, hn4, by rw [hp]; exact hp0⟩⟩
    have hguard : readIntField? prog.tags mp (.ptr dw.stBid 0) "internal_state" "last_flush" = some (-1) → 8 ≤ aO := by
      intro hl
      rw [hlfm] at hl
      by_cases ha0 : aom = 0
      · subst ha0
        have := hfo4 sz haom hsz; rw [haO] at this; cases this; exact h8
      · have e0 := hfo3 aom haom ha0; rw [haO] at e0
        have e : aO = aom := Option.some.inj e0
        unfold gzwFlag at hfl0
        have hA : gzwAO prog.tags m gz = aO := by unfold gzwAO; rw [haom, e]; rfl
        rw [hA, hS] at hfl0
        refine Nat.le_of_not_lt (fun hc => ?_)
        split at hfl0
        · exact absurd hfl0 (by decide)
        · next hn => exact hn ⟨by omega, by omega, Or.inl hl⟩
    have hP := hpo.2.2.1 gz 136 dw flush aI aI' aO aO' rfl hinv
      (by rw [hdwb, readField?_congr_block prog.tags hbp]; exact hgzh)
      hf0 hf5 hai hai' haO haO' hlt hguard hguard2
    have hP' : Tuple5Lt (gzwFM prog.tags m' gz flush) (gzwFM prog.tags m gz flush) := by
      rw [hFM', ← hFMp, hFMp']; exact hP
    simp only [gzwNu, hflag', hfl0, Nat.zero_mul, Nat.zero_add]
    exact hP'

end Zlib.Proof
